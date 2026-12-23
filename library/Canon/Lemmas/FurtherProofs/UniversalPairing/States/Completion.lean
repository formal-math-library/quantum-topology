/-
Surjections to deep finite quotients of a marked set agree with completions on a given quotient.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.Completion

/-!
# Completions with given boundary data

Let the marked sets `W` over `X` and `V` over `Y` have the same completion, over boundary groups and
marked points.  A surjective map of `V` to a deep finite quotient of `W` which respects the boundary
data need not come from a common completion; but its image in a given quotient does, by compactness.

## Main definitions

* `UniversalPairing.permMap`: the maps between the quotients by the kernels.

## Main results

* `UniversalPairing.IsMarkedCompletion.eventually_exists`: the statement above.
-/

open Function Filter

namespace UniversalPairing

section PermMap

variable (X : Type*) [Group X]

/-- The map from a quotient by a kernel to an earlier one. -/
def permMap {l k : ℕ} (h : l ≤ k) : X ⧸ permKernel X k →* X ⧸ permKernel X l :=
  QuotientGroup.map _ _ (MonoidHom.id X) (permKernel_antitone h)

variable {X}

theorem permMap_surjective {l k : ℕ} (h : l ≤ k) : Surjective (permMap X h) := fun x => by
  induction x using QuotientGroup.induction_on with
  | _ x => exact ⟨x, rfl⟩

theorem permMap_permMap {i l k : ℕ} (h : i ≤ l) (h' : l ≤ k) (x : X ⧸ permKernel X k) :
    permMap X h (permMap X h' x) = permMap X (h.trans h') x := by
  induction x using QuotientGroup.induction_on with
  | _ x => rfl

theorem permMap_permProj {l k : ℕ} (h : l ≤ k) (p : permLimit X) :
    permMap X h (permProj X k p) = permProj X l p := by
  induction k, h using Nat.le_induction with
  | base =>
    induction permProj X l p using QuotientGroup.induction_on with
    | _ x => rfl
  | succ k h ih =>
    rw [← ih, ← permStep_permProj k]
    exact (permMap_permMap h k.le_succ _).symm

theorem OrbitQuotient.map_surjective {W : Type*} [MulAction X W] {N N' : Subgroup X} (h : N ≤ N') :
    Surjective (OrbitQuotient.map (W := W) h) := fun w => by
  obtain ⟨w, rfl⟩ := mk_surjective w
  exact ⟨mk _ w, rfl⟩

theorem OrbitQuotient.map_map {W : Type*} [MulAction X W] {N N' N'' : Subgroup X} (h : N ≤ N')
    (h' : N' ≤ N'') (w : OrbitQuotient W N) : map h' (map h w) = map (h.trans h') w := by
  obtain ⟨w, rfl⟩ := mk_surjective w
  rfl

end PermMap

/-- When `X` and `Y` have the same completion, surjections from `Y` to a quotient of `X` by a kernel
have the corresponding kernel. -/
theorem IsCompletionMap.ker_eq_of_surjective {X Y : Type*} [Group X] [Group Y] [Group.FG Y]
    {j : Y →* permLimit X} (hj : IsCompletionMap j) {k : ℕ} {ρ : Y →* X ⧸ permKernel X k}
    (hρ : Surjective ρ) : ρ.ker = permKernel Y k := by
  by_contra hne
  refine ((index_permKernel_le_of_surjective hρ).2 hne).ne ?_
  rw [← hj.ker_eq k, Subgroup.index_ker, MonoidHom.range_eq_top.2 (hj.surjective k),
    Subgroup.index_eq_card]
  exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm

section Marked

/-- A homomorphism to the `k`-th quotient of a group `X`, with elements of the quotient and a map of
sets to the quotient of `W`. -/
abbrev QuotientData (ι X W Y V : Type*) [Group X] [MulAction X W] [Group Y] (k : ℕ) : Type _ :=
  (Y →* X ⧸ permKernel X k) × (ι → X ⧸ permKernel X k) × (V → OrbitQuotient W (permKernel X k))

namespace QuotientData

variable {ι X W Y V : Type*} [Group X] [MulAction X W] [Group Y]

/-- The map to an earlier quotient. -/
def reduce {l k : ℕ} (h : l ≤ k) (f : QuotientData ι X W Y V k) : QuotientData ι X W Y V l :=
  ((permMap X h).comp f.1, fun i => permMap X h (f.2.1 i),
    fun v => OrbitQuotient.map (permKernel_antitone h) (f.2.2 v))

theorem reduce_reduce {i l k : ℕ} (h : i ≤ l) (h' : l ≤ k) (f : QuotientData ι X W Y V k) :
    reduce h (reduce h' f) = reduce (h.trans h') f :=
  Prod.ext (MonoidHom.ext fun _ => permMap_permMap h h' _)
    (Prod.ext (funext fun _ => permMap_permMap h h' _)
      (funext fun _ => OrbitQuotient.map_map (permKernel_antitone h') (permKernel_antitone h) _))

theorem reduce_self {k : ℕ} (f : QuotientData ι X W Y V k) : reduce le_rfl f = f := by
  have h : ∀ x : X ⧸ permKernel X k, permMap X le_rfl x = x := fun x => by
    induction x using QuotientGroup.induction_on with
    | _ x => rfl
  refine Prod.ext (MonoidHom.ext fun y => h _) (Prod.ext (funext fun i => h _) (funext fun v => ?_))
  change OrbitQuotient.map le_rfl (f.2.2 v) = _
  obtain ⟨w, hw⟩ := OrbitQuotient.mk_surjective (f.2.2 v)
  rw [← hw]
  rfl

theorem surjective_reduce {l k : ℕ} (h : l ≤ k) {f : QuotientData ι X W Y V k}
    (hf : Surjective f.1 ∧ Surjective f.2.2) :
    Surjective (reduce h f).1 ∧ Surjective (reduce h f).2.2 :=
  ⟨(permMap_surjective h).comp hf.1,
    (OrbitQuotient.map_surjective (permKernel_antitone h)).comp hf.2⟩

end QuotientData

open QuotientData

variable {O Q C ι : Type} {L M : ι → Type*} [∀ i, Group (L i)] {X W Y V : Type} [Group X] [Group Y]
  [MulAction X W] [MulAction Y V] {A : Marking O Q C X W} {B : Marking O Q C Y V}
  {a : ∀ i, L i →* X} {b : ∀ i, L i →* Y} {m : ∀ i, M i → W} {n : ∀ i, M i → V}
  {j : Y →* permLimit X} {q : ι → permLimit X} {β : ∀ k, V → OrbitQuotient W (permKernel X k)}

/-- The maps of a marked set `V` to the `k`-th quotient of another one over the boundary data. -/
abbrev quotientExtensions (A : Marking O Q C X W) (a : ∀ i, L i →* X) (m : ∀ i, M i → W)
    (B : Marking O Q C Y V) (b : ∀ i, L i →* Y) (n : ∀ i, M i → V) (k : ℕ) :
    Set (QuotientData ι X W Y V k) :=
  MarkedExtensions B b n (A.quotient (permKernel X k))
    (fun i => (QuotientGroup.mk' (permKernel X k)).comp (a i))
    fun i t => OrbitQuotient.mk (permKernel X k) (m i t)

theorem reduce_mem {l k : ℕ} (h : l ≤ k) {f : QuotientData ι X W Y V k}
    (hf : f ∈ quotientExtensions A a m B b n k) :
    reduce h f ∈ quotientExtensions A a m B b n l where
  toIsMarkedMap := (isMarkedMap_map A (permKernel_antitone h)).comp hf.toIsMarkedMap
  map_hom i c := (congrArg (permMap X h) (hf.map_hom i c)).trans <| by
    rw [map_mul, map_mul, map_inv]
    rfl
  map_mark i t := (congrArg (OrbitQuotient.map _) (hf.map_mark i t)).trans
    ((isMarkedMap_map A (permKernel_antitone h)).map_smul _ _)

variable [Group.FG X] [Group.FG Y] [Finite (MulAction.orbitRel.Quotient X W)]
  [Finite (MulAction.orbitRel.Quotient Y V)]

/-- When `W` and `V` have the same completion, surjections from `V` to a quotient of `W` have the
orbits of the kernel as fibres. -/
theorem IsMarkedCompletion.eq_iff_of_surjective (h : IsMarkedCompletion A a m B b n j q β) {k : ℕ}
    {ρ : Y →* X ⧸ permKernel X k} {φ : V → OrbitQuotient W (permKernel X k)}
    (hφ : ∀ y v, φ (y • v) = ρ y • φ v) (hs : Surjective φ) (v v' : V) :
    φ v = φ v' ↔ ∃ y ∈ permKernel Y k, y • v' = v := by
  obtain ⟨ψ, hψ⟩ := exists_quotient_lift hφ
  obtain ⟨χ, hχ⟩ := exists_quotient_lift (h.isMarkedExtension k).map_smul
  have hψs : Surjective ψ := fun w => by
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨_, hψ v⟩
  have hχi : Injective χ := fun u u' huu' => by
    obtain ⟨v, rfl⟩ := OrbitQuotient.mk_surjective u
    obtain ⟨v', rfl⟩ := OrbitQuotient.mk_surjective u'
    rw [hχ, hχ] at huu'
    exact OrbitQuotient.mk_eq_mk.2 ((h.eq_iff k v v').1 huu')
  have hinj := (hψs.bijective_of_nat_card_le (Nat.card_le_card_of_injective χ hχi)).1
  rw [← hψ, ← hψ, hinj.eq_iff, OrbitQuotient.mk_eq_mk]

/-- **Surjections to deep quotients agree with completions on a given quotient.** -/
theorem IsMarkedCompletion.eventually_exists [Finite ι] (h : IsMarkedCompletion A a m B b n j q β)
    (l : ℕ) : ∀ᶠ k in atTop, ∀ hk : l ≤ k, ∀ f ∈ quotientExtensions A a m B b n k,
      Surjective f.1 ∧ Surjective f.2.2 → ∃ j' q' β', IsMarkedCompletion A a m B b n j' q' β' ∧
        ((permProj X l).comp j', fun i => permProj X l (q' i), β' l) = reduce hk f := by
  by_contra hbad
  rw [not_eventually, frequently_atTop] at hbad
  let Good : QuotientData ι X W Y V l → Prop := fun f =>
    ∃ j' q' β', IsMarkedCompletion A a m B b n j' q' β' ∧
      ((permProj X l).comp j', fun i => permProj X l (q' i), β' l) = f
  let F : ℕ → Type := fun k => {f : QuotientData ι X W Y V k //
    f ∈ quotientExtensions A a m B b n k ∧ (Surjective f.1 ∧ Surjective f.2.2) ∧
      ∀ hk : l ≤ k, ¬ Good (reduce hk f)}
  have : ∀ k, Finite (F k) := fun k => by
    have := finite_monoidHom Y (X ⧸ permKernel X k)
    have := finite_markedExtensions (a := b) (m := n) (B := A.quotient (permKernel X k))
      (σ := fun i => (QuotientGroup.mk' (permKernel X k)).comp (a i))
      (μ := fun i t => OrbitQuotient.mk (permKernel X k) (m i t)) B
    exact .of_injective (fun f : F k => (⟨f.1, f.2.1⟩ : MarkedExtensions B b n _ _ _))
      fun f g hfg => Subtype.ext (by simpa using hfg)
  have : ∀ k, Nonempty (F k) := fun k => by
    obtain ⟨k', hk', h⟩ := hbad k
    push Not at h
    obtain ⟨hl, f, hf, hs, h⟩ := h
    refine ⟨⟨reduce hk' f, reduce_mem hk' hf, surjective_reduce hk' hs, fun hk => ?_⟩⟩
    rw [reduce_reduce]
    rintro ⟨j', q', β', h', h''⟩
    exact h j' q' β' h' h''
  obtain ⟨u, hu⟩ := exists_coherent (F := F) fun k f =>
    ⟨reduce k.le_succ f.1, reduce_mem _ f.2.1, surjective_reduce k.le_succ f.2.2.1, fun h => by
      rw [reduce_reduce]
      exact f.2.2.2 (h.trans k.le_succ)⟩
  let j' : Y →* permLimit X :=
    { toFun y := ⟨fun k => (u k).1.1 y, fun k =>
        DFunLike.congr_fun (congrArg (fun f : F k => f.1.1) (hu k)) y⟩
      map_one' := Subtype.ext (funext fun k => map_one _)
      map_mul' y z := Subtype.ext (funext fun k => map_mul _ _ _) }
  let q' : ι → permLimit X := fun i => ⟨fun k => (u k).1.2.1 i, fun k =>
    congrFun (congrArg (fun f : F k => f.1.2.1) (hu k)) i⟩
  exact (u l).2.2.2 le_rfl ⟨j', q', fun k => (u k).1.2.2,
    { isCompletionMap := ⟨fun k => (u k).2.2.1.1, fun k =>
        h.isCompletionMap.ker_eq_of_surjective (u k).2.2.1.1⟩
      isMarkedExtension := fun k => (u k).2.1
      map_succ := fun k v => congrFun (congrArg (fun f : F k => f.1.2.2) (hu k)) v
      surjective := fun k => (u k).2.2.1.2
      eq_iff := fun k => h.eq_iff_of_surjective (u k).2.1.map_smul (u k).2.2.1.2 },
    (reduce_self (u l).1).symm⟩

end Marked

end UniversalPairing
