/-
Marked sets with the same numbers of extensions have the same finite quotients.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Completion
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.Marking

/-!
# A common completion of marked sets

Let finitely generated groups `X` and `Y` act on marked sets `W` and `V` with finitely many orbits,
so that all finite data on the boundary have as many extensions to `W` as to `V`.  Then the
completion of `X` is a completion of `Y` too, and the finite quotients of `W` and `V` by the kernels
of the completion are identified, together with all markings, and coherently.

So a graph on which `X` acts is determined over the completion with the incidence and the groups of
its vertices and edges; and an isomorphism between subgroups of `X` and `Y` that belongs to the
markings is, up to conjugation, induced by the completion.

## Main definitions

* `UniversalPairing.OrbitQuotient N W`: the quotient of a set by a normal subgroup.
* `UniversalPairing.Marking.quotient`: its marking.
* `UniversalPairing.IsMarkedCompletion`: a common completion.

## Main results

* `UniversalPairing.exists_isMarkedCompletion`: the common completion.
-/

open Function

namespace UniversalPairing

section OrbitQuotient

variable {O Q C X W : Type*} [Group X] [MulAction X W] (N N' : Subgroup X)

variable (W) in
/-- The quotient of a set with an action of a group by a subgroup. -/
def OrbitQuotient : Type _ :=
  MulAction.orbitRel.Quotient N W

namespace OrbitQuotient

/-- The class of a point. -/
def mk (w : W) : OrbitQuotient W N :=
  Quotient.mk (MulAction.orbitRel N W) w

variable {N N'}

theorem mk_eq_mk {v w : W} : mk N v = mk N w ↔ ∃ x ∈ N, x • w = v := by
  refine Quotient.eq.trans ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, x.2, hx⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, h⟩

theorem mk_surjective : Surjective (mk N : W → OrbitQuotient W N) :=
  Quotient.mk_surjective

instance [N.Normal] : MulAction (X ⧸ N) (OrbitQuotient W N) where
  smul := Quotient.map₂ (· • ·) (by
    intro x x' hx w w' hw
    obtain ⟨n, rfl⟩ := hw
    have h : x'⁻¹ * x ∈ N := by
      simpa using N.inv_mem (QuotientGroup.leftRel_apply.1 hx)
    refine ⟨⟨x' * (x'⁻¹ * x * n) * x'⁻¹,
      (inferInstance : N.Normal).conj_mem _ (N.mul_mem h n.2) _⟩, ?_⟩
    change (x' * (x'⁻¹ * x * n) * x'⁻¹) • x' • w' = x • (n : X) • w'
    rw [smul_smul, smul_smul]
    congr 1
    group)
  one_smul w := by
    induction w using Quotient.inductionOn with
    | _ w => exact congrArg (mk N) (one_smul X w)
  mul_smul x y w := by
    induction x using QuotientGroup.induction_on with
    | _ x => induction y using QuotientGroup.induction_on with
      | _ y => induction w using Quotient.inductionOn with
        | _ w => exact congrArg (mk N) (mul_smul x y w)

theorem mk_smul [N.Normal] (x : X) (w : W) : mk N (x • w) = (x : X ⧸ N) • mk N w :=
  rfl

instance [N.Normal] [N.FiniteIndex] [Finite (MulAction.orbitRel.Quotient X W)] :
    Finite (OrbitQuotient W N) := by
  refine .of_surjective (α := (X ⧸ N) × MulAction.orbitRel.Quotient X W)
    (fun p => p.1 • mk N p.2.out) fun w => ?_
  obtain ⟨w, rfl⟩ := mk_surjective w
  obtain ⟨x, hx⟩ : ∃ x : X, x • (Quotient.mk (MulAction.orbitRel X W) w).out = w :=
    MulAction.orbitRel_apply.1 ((MulAction.orbitRel X W).symm (Quotient.mk_out w))
  exact ⟨(x, Quotient.mk (MulAction.orbitRel X W) w), congrArg (mk N) hx⟩

/-- The map to the quotient by a larger subgroup. -/
def map (h : N ≤ N') : OrbitQuotient W N → OrbitQuotient W N' :=
  Quotient.lift (mk N') fun v w hvw => by
    obtain ⟨x, hx⟩ := hvw
    exact mk_eq_mk.2 ⟨x, h x.2, hx⟩

@[simp]
theorem map_mk (h : N ≤ N') (w : W) : map h (mk N w) = mk N' w :=
  rfl

end OrbitQuotient

/-- The marking of a quotient by a normal subgroup. -/
def Marking.quotient (A : Marking O Q C X W) [N.Normal] :
    Marking O Q C (X ⧸ N) (OrbitQuotient W N) where
  op o := Quotient.map (A.op o) (by
    rintro _ w ⟨x, rfl⟩
    exact ⟨x, (A.op_smul o x w).symm⟩)
  val q := Quotient.lift (fun w => (A.val q w : X ⧸ N)) (by
    rintro _ w ⟨x, rfl⟩
    change ((A.val q ((x : X) • w) : X) : X ⧸ N) = _
    rw [A.val_smul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      (QuotientGroup.eq_one_iff _).2 x.2, one_mul, inv_one, mul_one])
  col := Quotient.lift A.col (by
    rintro _ w ⟨x, rfl⟩
    exact A.col_smul x w)
  op_smul o x w := by
    induction x using QuotientGroup.induction_on with
    | _ x => induction w using Quotient.inductionOn with
      | _ w => exact congrArg (OrbitQuotient.mk N) (A.op_smul o x w)
  val_smul q x w := by
    induction x using QuotientGroup.induction_on with
    | _ x => induction w using Quotient.inductionOn with
      | _ w => exact congrArg (QuotientGroup.mk' N) (A.val_smul q x w)
  col_smul x w := by
    induction x using QuotientGroup.induction_on with
    | _ x => induction w using Quotient.inductionOn with
      | _ w => exact A.col_smul x w

variable {N N'}

/-- The map to a quotient is a map of marked sets. -/
theorem isMarkedMap_mk (A : Marking O Q C X W) [N.Normal] :
    IsMarkedMap A (A.quotient N) (QuotientGroup.mk' N) (OrbitQuotient.mk N) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The map between the quotients by two normal subgroups is a map of marked sets. -/
theorem isMarkedMap_map (A : Marking O Q C X W) [N.Normal] [N'.Normal] (h : N ≤ N') :
    IsMarkedMap (A.quotient N) (A.quotient N') (QuotientGroup.map N N' (MonoidHom.id X) h)
      (OrbitQuotient.map h) where
  map_smul x w := by
    induction x using QuotientGroup.induction_on with
    | _ x => induction w using Quotient.inductionOn with
      | _ w => rfl
  map_op o w := by
    induction w using Quotient.inductionOn with
    | _ w => rfl
  map_val q w := by
    induction w using Quotient.inductionOn with
    | _ w => rfl
  map_col w := by
    induction w using Quotient.inductionOn with
    | _ w => rfl

end OrbitQuotient

/-- The map that a map over a homomorphism with trivial `k`-th kernel induces on the quotient. -/
theorem exists_quotient_lift {X W Y V : Type*} [Group X] [MulAction X W] [Group Y]
    [MulAction Y V] {k : ℕ} {ρ : Y →* X ⧸ permKernel X k} {φ : V → OrbitQuotient W (permKernel X k)}
    (hφ : ∀ y v, φ (y • v) = ρ y • φ v) :
    ∃ ψ : OrbitQuotient V (permKernel Y k) → OrbitQuotient W (permKernel X k),
      ∀ v, ψ (OrbitQuotient.mk _ v) = φ v :=
  ⟨Quotient.lift φ fun v w hvw => by
    obtain ⟨x, rfl⟩ := hvw
    change φ ((x : Y) • w) = _
    rw [hφ, MonoidHom.mem_ker.1 (permKernel_le_ker_quotient ρ x.2), one_smul], fun v => rfl⟩

section Completion

variable {O Q C ι : Type} [Finite ι] {L M : ι → Type*} [∀ i, Group (L i)] {X W Y V : Type} [Group X]
  [Group Y] [Group.FG X] [Group.FG Y] [MulAction X W] [MulAction Y V]
  [Finite (MulAction.orbitRel.Quotient X W)] [Finite (MulAction.orbitRel.Quotient Y V)]
  {A : Marking O Q C X W} {B : Marking O Q C Y V} {a : ∀ i, L i →* X} {b : ∀ i, L i →* Y}
  {m : ∀ i, M i → W} {n : ∀ i, M i → V}

/-- The equality of the numbers of extensions of all finite data to two marked sets. -/
def SameExtensions (A : Marking O Q C X W) (a : ∀ i, L i →* X) (m : ∀ i, M i → W)
    (B : Marking O Q C Y V) (b : ∀ i, L i →* Y) (n : ∀ i, M i → V) : Prop :=
  ∀ (G E : Type) [Group G] [Finite G] [MulAction G E] [Finite E] (D : Marking O Q C G E)
    (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E),
    Nat.card (MarkedExtensions A a m D σ μ) = Nat.card (MarkedExtensions B b n D σ μ)

theorem exists_markedExtension_surjective (h : SameExtensions A a m B b n) (k : ℕ) :
    ∃ f ∈ MarkedExtensions B b n (A.quotient (permKernel X k))
        (fun i => (QuotientGroup.mk' (permKernel X k)).comp (a i))
        fun i t => OrbitQuotient.mk (permKernel X k) (m i t),
      Surjective f.1 ∧ Surjective f.2.2 := by
  have := finite_monoidHom X (X ⧸ permKernel X k)
  have := finite_monoidHom Y (X ⧸ permKernel X k)
  let D := A.quotient (permKernel X k)
  let σ := fun i => (QuotientGroup.mk' (permKernel X k)).comp (a i)
  let μ := fun i t => OrbitQuotient.mk (permKernel X k) (m i t)
  let top : D.Sub := ⟨(⊤, Set.univ), fun _ _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ => trivial⟩
  have htop {Z U : Type} [Group Z] [MulAction Z U] {A' : Marking O Q C Z U} {a' : ∀ i, L i →* Z}
      {m' : ∀ i, M i → U} (f : MarkedExtensions A' a' m' D σ μ) :
      markedRange f = top ↔ Surjective f.1.1 ∧ Surjective f.1.2.2 := by
    rw [← MonoidHom.range_eq_top, ← Set.range_eq_univ]
    exact Subtype.ext_iff.trans Prod.ext_iff
  have key := card_markedRange_eq (A := A) (A' := B) (a := a) (b := b) (m := m) (n := n) (B := D)
    (fun s τ ν => h _ _ s.marking τ ν) σ μ top
  have := finite_markedExtensions (a := a) (m := m) (B := D) (σ := σ) (μ := μ) A
  have : Nonempty {f : MarkedExtensions A a m D σ μ // markedRange f = top} :=
    ⟨⟨⟨(QuotientGroup.mk' _, 1, OrbitQuotient.mk _),
      { toIsMarkedMap := isMarkedMap_mk A
        map_hom i c := by simp [σ]
        map_mark i t := (one_smul _ _).symm }⟩,
      (htop _).2 ⟨QuotientGroup.mk'_surjective _, OrbitQuotient.mk_surjective⟩⟩⟩
  have hpos := Nat.card_pos (α := {f : MarkedExtensions A a m D σ μ // markedRange f = top})
  rw [key] at hpos
  obtain ⟨⟨f, hf⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨f.1, f.2, (htop f).1 hf⟩

/-- A map of `Y` to the completion of `X` which makes it the completion of `Y`, with coherent maps
of marked sets that identify the finite quotients of `V` and `W`. -/
structure IsMarkedCompletion (A : Marking O Q C X W) (a : ∀ i, L i →* X) (m : ∀ i, M i → W)
    (B : Marking O Q C Y V) (b : ∀ i, L i →* Y) (n : ∀ i, M i → V) (j : Y →* permLimit X)
    (q : ι → permLimit X) (β : ∀ k, V → OrbitQuotient W (permKernel X k)) : Prop where
  isCompletionMap : IsCompletionMap j
  isMarkedExtension k : IsMarkedExtension B b n (A.quotient (permKernel X k))
    (fun i => (QuotientGroup.mk' (permKernel X k)).comp (a i))
    (fun i t => OrbitQuotient.mk (permKernel X k) (m i t))
    ((permProj X k).comp j, fun i => permProj X k (q i), β k)
  map_succ k v : OrbitQuotient.map (permKernel_antitone k.le_succ) (β (k + 1) v) = β k v
  surjective k : Surjective (β k)
  eq_iff k v v' : β k v = β k v' ↔ ∃ y ∈ permKernel Y k, y • v' = v

/-- **Marked sets with the same numbers of extensions have the same completion**, over the boundary
groups and the marked points. -/
theorem exists_isMarkedCompletion (h : SameExtensions A a m B b n) :
    ∃ (j : Y →* permLimit X) (q : ι → permLimit X)
      (β : ∀ k, V → OrbitQuotient W (permKernel X k)), IsMarkedCompletion A a m B b n j q β := by
  let F : ℕ → Type := fun k =>
    {f : (Y →* X ⧸ permKernel X k) × (ι → X ⧸ permKernel X k) ×
        (V → OrbitQuotient W (permKernel X k)) //
      f ∈ MarkedExtensions B b n (A.quotient (permKernel X k))
          (fun i => (QuotientGroup.mk' (permKernel X k)).comp (a i))
          (fun i t => OrbitQuotient.mk (permKernel X k) (m i t)) ∧
        Surjective f.1 ∧ Surjective f.2.2}
  have : ∀ k, Nonempty (F k) := fun k => by
    obtain ⟨f, hf⟩ := exists_markedExtension_surjective h k
    exact ⟨⟨f, hf⟩⟩
  have : ∀ k, Finite (F k) := fun k => by
    have := finite_monoidHom Y (X ⧸ permKernel X k)
    have := finite_markedExtensions (a := b) (m := n) (B := A.quotient (permKernel X k))
      (σ := fun i => (QuotientGroup.mk' (permKernel X k)).comp (a i))
      (μ := fun i t => OrbitQuotient.mk (permKernel X k) (m i t)) B
    exact .of_injective (fun f : F k => (⟨f.1, f.2.1⟩ : MarkedExtensions B b n _ _ _))
      fun f g hfg => Subtype.ext (by simpa using hfg)
  have hstep : ∀ k, Surjective (permStep X k) := fun k x => by
    induction x using QuotientGroup.induction_on with
    | _ x => exact ⟨x, rfl⟩
  have hmap : ∀ k : ℕ, Surjective
      (OrbitQuotient.map (W := W) (permKernel_antitone (X := X) k.le_succ)) := fun k w => by
    obtain ⟨w, rfl⟩ := OrbitQuotient.mk_surjective w
    exact ⟨OrbitQuotient.mk _ w, rfl⟩
  obtain ⟨u, hu⟩ := exists_coherent (F := F) fun k f =>
    ⟨((permStep X k).comp f.1.1, fun i => permStep X k (f.1.2.1 i),
        fun v => OrbitQuotient.map (permKernel_antitone k.le_succ) (f.1.2.2 v)),
      { toIsMarkedMap := (isMarkedMap_map A (permKernel_antitone k.le_succ)).comp
          f.2.1.toIsMarkedMap
        map_hom i c := (congrArg (permStep X k) (f.2.1.map_hom i c)).trans <| by
          rw [map_mul, map_mul, map_inv]
          rfl
        map_mark i t := (congrArg (OrbitQuotient.map _) (f.2.1.map_mark i t)).trans
          ((isMarkedMap_map A (permKernel_antitone k.le_succ)).map_smul _ _) },
      (hstep k).comp f.2.2.1, (hmap k).comp f.2.2.2⟩
  let j : Y →* permLimit X :=
    { toFun y := ⟨fun k => (u k).1.1 y, fun k =>
        DFunLike.congr_fun (congrArg (fun f : F k => f.1.1) (hu k)) y⟩
      map_one' := Subtype.ext (funext fun k => map_one _)
      map_mul' y z := Subtype.ext (funext fun k => map_mul _ _ _) }
  refine ⟨j, fun i => ⟨fun k => (u k).1.2.1 i, fun k =>
      congrFun (congrArg (fun f : F k => f.1.2.1) (hu k)) i⟩, fun k => (u k).1.2.2,
    ⟨fun k => (u k).2.2.1, fun k => ?_⟩, fun k => (u k).2.1, fun k v =>
      congrFun (congrArg (fun f : F k => f.1.2.2) (hu k)) v, fun k => (u k).2.2.2, fun k v v' => ?_⟩
  · by_contra hne
    obtain ⟨f, -, hf, -⟩ := exists_markedExtension_surjective
      (fun G E _ _ _ _ D σ μ => (h G E D σ μ).symm) k
    exact ((index_permKernel_le_of_surjective (u k).2.2.1).2 hne).not_ge
      (index_permKernel_le_of_surjective hf).1
  · obtain ⟨f, hf, -, hf'⟩ := exists_markedExtension_surjective
      (fun G E _ _ _ _ D σ μ => (h G E D σ μ).symm) k
    obtain ⟨ψ, hψ⟩ := exists_quotient_lift (u k).2.1.map_smul
    obtain ⟨χ, hχ⟩ := exists_quotient_lift hf.map_smul
    have hψs : Surjective ψ := fun w => by
      obtain ⟨v, rfl⟩ := (u k).2.2.2 w
      exact ⟨_, hψ v⟩
    have hχs : Surjective χ := fun w => by
      obtain ⟨v, rfl⟩ := hf' w
      exact ⟨_, hχ v⟩
    have hinj := (hψs.bijective_of_nat_card_le (Nat.card_le_card_of_surjective χ hχs)).1
    rw [← hψ, ← hψ, hinj.eq_iff, OrbitQuotient.mk_eq_mk]

end Completion

end UniversalPairing
