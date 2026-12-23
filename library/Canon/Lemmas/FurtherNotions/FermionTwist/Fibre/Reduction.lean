import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Fock

/-!
# Gluing Fock spaces

Gluing ends of a bordism to each other restricts the spinors to those that match at the ends.  The
map of Fock spaces is the exponential of a contraction, followed by the restriction.

## Main definitions

* `FurtherNotions.Reduction D D'`: the spinors and boundary values of a glued bordism.
* `FurtherNotions.Reduction.map f`: the map of the Fock spaces.
* `FurtherNotions.Reduction.comp f g`: gluing in two steps.

## Main results

* `FurtherNotions.Reduction.map_comp`: the composite of two such maps.
* `FurtherNotions.Reduction.map_act`: compatibility with the action of the boundary values.
* `FurtherNotions.Reduction.ker_map`: the kernel.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (contractLeft involute)
open LinearMap (BilinForm)
open Module (Dual)

variable {K : Type*} [Field K] {V P V' P' V'' P'' : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] [AddCommGroup V'] [Module K V'] [AddCommGroup P'] [Module K P']
  [AddCommGroup V''] [Module K V''] [AddCommGroup P''] [Module K P''] {Q : QuadraticForm K V}
  {Q' : QuadraticForm K V'} {Q'' : QuadraticForm K V''}

/-- The spinors on a bordism that is made from another one by gluing ends to each other: those that
match at the glued ends, and the boundary values at the other ends. -/
structure Reduction (D : Filling Q P) (D' : Filling Q' P') where
  /-- The restriction of functionals. -/
  restrict : P →ₗ[K] P'
  /-- The boundary values that match at the glued ends, with their part at the other ends. -/
  rel : Submodule K (V × V')
  surjective : Function.Surjective restrict
  quadratic : ∀ x ∈ rel, Q x.1 = Q' x.2
  restrict_pair : ∀ x ∈ rel, restrict (D.pair x.1) = D'.pair x.2
  exists_mem_rel : ∀ v', ∃ v, (v, v') ∈ rel
  exists_pair_eq : ∀ p, restrict p = 0 → ∃ v, (v, (0 : V')) ∈ rel ∧ D.pair v = p

namespace Reduction

variable {D : Filling Q P} {D' : Filling Q' P'} {D'' : Filling Q'' P''} (f : Reduction D D')
  (g : Reduction D' D'')

/-- The functionals that restrict to boundary values. -/
def boundary : Submodule K P :=
  (LinearMap.range D'.pair).comap f.restrict

theorem exists_of_mem_boundary {p : P} (hp : p ∈ f.boundary) : ∃ x ∈ f.rel, D.pair x.1 = p := by
  obtain ⟨v', hv'⟩ := hp
  obtain ⟨v, hv⟩ := f.exists_mem_rel v'
  obtain ⟨w, hw, hwp⟩ := f.exists_pair_eq (p - D.pair v) (by
    rw [map_sub, f.restrict_pair _ hv, ← hv', sub_self])
  exact ⟨_, add_mem hv hw, by rw [Prod.fst_add, map_add, hwp, add_sub_cancel]⟩

theorem pair_mem_boundary {x : V × V'} (hx : x ∈ f.rel) : D.pair x.1 ∈ f.boundary :=
  ⟨x.2, (f.restrict_pair x hx).symm⟩

/-- Contractions with functionals that vanish on the boundary values vanish in the Fock space of
the glued bordism. -/
theorem mk_map_eq_zero {x : ExteriorAlgebra K P} (hx : x ∈ contractions f.boundary) :
    Fock.mk D' (ExteriorAlgebra.map f.restrict x) = 0 := by
  have : contractions f.boundary ≤
      LinearMap.ker (Fock.mk D' ∘ₗ (ExteriorAlgebra.map f.restrict).toLinearMap) :=
    contractions_le fun d hd x => by
      have hd' : d ∈ LinearMap.range f.restrict.dualMap := by
        rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
        exact fun p hp => hd p ⟨0, (map_zero _).trans (LinearMap.mem_ker.1 hp).symm⟩
      obtain ⟨d', rfl⟩ := hd'
      have e := contractLeft_map f.restrict d' x
      refine LinearMap.mem_ker.2 ((congrArg (Fock.mk D') e.symm).trans
        (Fock.mk_contractLeft (fun v' => ?_) _))
      obtain ⟨v, hv⟩ := f.exists_mem_rel v'
      rw [← f.restrict_pair _ hv]
      exact hd _ (f.pair_mem_boundary hv)
  exact this hx

/-- An alternating form that measures how the extensions of boundary values change by gluing. -/
def IsPropagator (B : BilinForm K P) : Prop :=
  ∀ x ∈ f.rel, ∀ y ∈ f.rel, B (D.pair x.1) (D.pair y.1) =
    D.extend x.1 (D.pair y.1) - D'.extend x.2 (D'.pair y.2)

theorem exists_isPropagator : ∃ B : BilinForm K P, B.IsAlt ∧ f.IsPropagator B := by
  let C : BilinForm K f.rel :=
    (D.extend.compl₂ D.pair).compl₁₂ (.fst K V V' ∘ₗ f.rel.subtype) (.fst K V V' ∘ₗ f.rel.subtype) -
      (D'.extend.compl₂ D'.pair).compl₁₂ (.snd K V V' ∘ₗ f.rel.subtype)
        (.snd K V V' ∘ₗ f.rel.subtype)
  have hC : ∀ x y : f.rel, C x y =
      D.extend x.1.1 (D.pair y.1.1) - D'.extend x.1.2 (D'.pair y.1.2) := fun _ _ => rfl
  have hC' : C.IsAlt := fun x => by
    rw [hC, D.extend_pair, D'.extend_pair, f.quadratic _ x.2, sub_self]
  let φ : f.rel →ₗ[K] P := D.pair ∘ₗ .fst K V V' ∘ₗ f.rel.subtype
  obtain ⟨s, hs⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend s
  have hφ : ∀ x, φ (π (φ x)) = φ x := fun x =>
    (congrArg φ (LinearMap.congr_fun hπ (φ.rangeRestrict x))).trans
      (congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict x)))
  have h0 : ∀ x y z : f.rel, φ x = φ y → C x z = C y z := fun x y z h => by
    have h' : D.pair (x - y).1.1 = 0 := (map_sub φ x y).trans (sub_eq_zero.2 h)
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, ← hC'.neg, hC, h', map_zero, zero_sub,
      ← f.restrict_pair _ (x - y).2, h', map_zero, map_zero, neg_zero, neg_zero]
  have h1 : ∀ x y z : f.rel, φ x = φ y → C z x = C z y := fun x y z h => by
    rw [← hC'.neg, h0 x y z h, hC'.neg]
  exact ⟨C.compl₁₂ π π, isAlt_comp hC' π, fun x hx y hy =>
    (h0 _ ⟨x, hx⟩ _ (hφ ⟨x, hx⟩)).trans (h1 _ ⟨y, hy⟩ _ (hφ ⟨y, hy⟩))⟩

variable [FiniteDimensional K P]

/-- The map of the Fock spaces. -/
def map : Fock D →ₗ[K] Fock D' :=
  Fock.lift D (Fock.mk D' ∘ₗ (ExteriorAlgebra.map f.restrict).toLinearMap ∘ₗ
    wick _ f.exists_isPropagator.choose_spec.1) fun d hd x => by
      refine f.mk_map_eq_zero (wick_mem_contractions _ (contractLeft_mem_contractions ?_ x))
      intro p hp
      obtain ⟨x, -, rfl⟩ := f.exists_of_mem_boundary hp
      exact hd x.1

variable {f} in
theorem map_mk {B : BilinForm K P} (hB : B.IsAlt) (h : f.IsPropagator B)
    (x : ExteriorAlgebra K P) :
    f.map (Fock.mk D x) = Fock.mk D' (ExteriorAlgebra.map f.restrict (wick B hB x)) := by
  let C := f.exists_isPropagator.choose
  have hC : C.IsAlt := f.exists_isPropagator.choose_spec.1
  have hC' : f.IsPropagator C := f.exists_isPropagator.choose_spec.2
  have hBC : LinearMap.IsAlt (C - B) := fun p =>
    (congrArg₂ (· - ·) (hC p) (hB p)).trans (sub_self 0)
  have e : wick C hC x = wick (C - B) hBC (wick B hB x) := by
    rw [wick_wick]
    exact wick_congr _ _ (add_sub_cancel B C).symm x
  change Fock.mk D' (ExteriorAlgebra.map f.restrict (wick C hC x)) = _
  rw [e, ← sub_eq_zero, ← map_sub, ← map_sub]
  refine f.mk_map_eq_zero (wick_sub_self_mem hBC ?_ _)
  intro p hp p' hp'
  obtain ⟨x, hx, rfl⟩ := f.exists_of_mem_boundary hp
  obtain ⟨y, hy, rfl⟩ := f.exists_of_mem_boundary hp'
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hC' x hx y hy, h x hx y hy, sub_self]

/-- The map of the Fock spaces is surjective. -/
theorem map_surjective : Function.Surjective f.map := fun x => by
  obtain ⟨B, hB, hB'⟩ := f.exists_isPropagator
  obtain ⟨x, rfl⟩ := Fock.mk_surjective D' x
  obtain ⟨y, rfl⟩ := ExteriorAlgebra.map_surjective_iff.2 f.surjective x
  obtain ⟨z, rfl⟩ := wick_surjective hB y
  exact ⟨Fock.mk D z, map_mk hB hB' z⟩

/-- The map of the Fock spaces depends only on the restriction of functionals and the boundary
values that match. -/
theorem map_congr {f f' : Reduction D D'} (hr : f.restrict = f'.restrict) (hx : f.rel ≤ f'.rel)
    (x : Fock D) : f.map x = f'.map x := by
  obtain ⟨x, rfl⟩ := Fock.mk_surjective D x
  obtain ⟨B, hB, hB'⟩ := f'.exists_isPropagator
  rw [map_mk hB hB', map_mk hB fun x hx' y hy' => hB' x (hx hx') y (hx hy'), hr]

omit [FiniteDimensional K P] in
/-- Gluing in two steps. -/
def comp : Reduction D D'' where
  restrict := g.restrict ∘ₗ f.restrict
  rel :=
    { carrier := {x | ∃ v', (x.1, v') ∈ f.rel ∧ (v', x.2) ∈ g.rel}
      add_mem' := fun ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩ => ⟨v + w, add_mem hv hw, add_mem hv' hw'⟩
      zero_mem' := ⟨0, zero_mem _, zero_mem _⟩
      smul_mem' := fun r _ ⟨v, hv, hv'⟩ =>
        ⟨r • v, Submodule.smul_mem _ r hv, Submodule.smul_mem _ r hv'⟩ }
  surjective := g.surjective.comp f.surjective
  quadratic _ := fun ⟨_, hv, hv'⟩ => (f.quadratic _ hv).trans (g.quadratic _ hv')
  restrict_pair _ := fun ⟨_, hv, hv'⟩ =>
    (congrArg g.restrict (f.restrict_pair _ hv)).trans (g.restrict_pair _ hv')
  exists_mem_rel v'' := by
    obtain ⟨v', hv'⟩ := g.exists_mem_rel v''
    obtain ⟨v, hv⟩ := f.exists_mem_rel v'
    exact ⟨v, v', hv, hv'⟩
  exists_pair_eq p hp := by
    obtain ⟨v', hv', hp'⟩ := g.exists_pair_eq _ hp
    obtain ⟨v, hv⟩ := f.exists_mem_rel v'
    obtain ⟨w, hw, hwp⟩ := f.exists_pair_eq (p - D.pair v) (by
      rw [map_sub, f.restrict_pair _ hv, ← hp', sub_self])
    refine ⟨v + w, ⟨v', ?_, hv'⟩, by rw [map_add, hwp, add_sub_cancel]⟩
    simpa using add_mem hv hw

theorem map_comp [FiniteDimensional K P'] (x : Fock D) : (f.comp g).map x = g.map (f.map x) := by
  obtain ⟨x, rfl⟩ := Fock.mk_surjective D x
  obtain ⟨B, hB, hB'⟩ := f.exists_isPropagator
  obtain ⟨C, hC, hC'⟩ := g.exists_isPropagator
  have hp : (f.comp g).IsPropagator (B + C.compl₁₂ f.restrict f.restrict) :=
    fun x ⟨v, hv, hv'⟩ y ⟨w, hw, hw'⟩ => by
      have e := hB' _ hv _ hw
      have e' := hC' _ hv' _ hw'
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.compl₁₂_apply]
      dsimp only at e e'
      rw [e, f.restrict_pair _ hv, f.restrict_pair _ hw, e', sub_add_sub_cancel]
  rw [map_mk hB hB', map_mk hC hC', wick_map, wick_wick, map_mk (isAlt_add hB (isAlt_comp hC _)) hp]
  exact congrArg (Fock.mk D'')
    (DFunLike.congr_fun (ExteriorAlgebra.map_comp_map f.restrict g.restrict) _).symm

/-- The map of the Fock spaces is compatible with the action of the boundary values. -/
theorem map_act {x : V × V'} (hx : x ∈ f.rel) (y : Fock D) :
    f.map (Fock.act D x.1 y) = Fock.act D' x.2 (f.map y) := by
  obtain ⟨y, rfl⟩ := Fock.mk_surjective D y
  obtain ⟨B, hB, hB'⟩ := f.exists_isPropagator
  have h0 := f.mk_map_eq_zero (contractLeft_mem_contractions
    (d := D.extend x.1 - B (D.pair x.1) - D'.extend x.2 ∘ₗ f.restrict) (fun p hp => by
      obtain ⟨y, hy, rfl⟩ := f.exists_of_mem_boundary hp
      rw [LinearMap.sub_apply, LinearMap.sub_apply, hB' x hx y hy, LinearMap.comp_apply,
        f.restrict_pair y hy]
      ring) (wick B hB y))
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub,
    ← contractLeft_map, map_sub, map_sub, sub_eq_zero] at h0
  rw [Fock.act_mk, map_mk hB hB', map_mk hB hB', Fock.act_mk, Fock.preAct_apply,
    Fock.preAct_apply, map_add (Fock.mk D'), ← h0, map_add (wick B hB), wick_ι_mul,
    wick_contractLeft, map_add (ExteriorAlgebra.map _), map_sub (ExteriorAlgebra.map _),
    map_mul (ExteriorAlgebra.map _), ExteriorAlgebra.map_apply_ι, f.restrict_pair _ hx,
    map_add (Fock.mk D'), map_sub (Fock.mk D')]
  abel

/-- The map of the Fock spaces is even. -/
theorem map_parity (x : Fock D) : f.map (Fock.parity D x) = Fock.parity D' (f.map x) := by
  obtain ⟨x, rfl⟩ := Fock.mk_surjective D x
  obtain ⟨B, hB, hB'⟩ := f.exists_isPropagator
  rw [Fock.parity_mk, map_mk hB hB', map_mk hB hB', Fock.parity_mk, ← involute_wick,
    involute_map]

/-- The map of Fock spaces identifies the Fock space of the glued bordism with the coinvariants of
the boundary values that match with zero, if these are all that are orthogonal to the boundary
values that match. -/
theorem ker_map (hQ : ∀ d : Dual K V, ∃ a, ∀ v, QuadraticMap.polar Q a v = d v)
    (hf : ∀ v, (∀ x ∈ f.rel, QuadraticMap.polar Q v x.1 = 0) → (v, 0) ∈ f.rel) :
    LinearMap.ker f.map = Submodule.map₂ (Fock.act D) (f.rel.comap (.inl K V V')) ⊤ := by
  apply le_antisymm
  · set J := Submodule.map₂ (Fock.act D) (f.rel.comap (.inl K V V')) ⊤
    obtain ⟨B, hB, hB'⟩ := f.exists_isPropagator
    have h1 : ∀ n : Dual K P, (∀ p ∈ f.boundary, n p = 0) →
        ∀ z, Fock.mk D (contractLeft n z) ∈ J := by
      intro n hn z
      obtain ⟨a, ha⟩ := hQ (n ∘ₗ D.pair)
      have ha0 : D.pair a = 0 := D.pair_eq_zero a fun w hw => by
        rw [ha, LinearMap.comp_apply, hw, map_zero]
      have ha' : (a, 0) ∈ f.rel := hf a fun x hx => (ha x.1).trans
        (hn _ (f.pair_mem_boundary hx))
      have e : Fock.mk D (contractLeft n z) = Fock.act D a (Fock.mk D z) := by
        rw [Fock.act_mk, Fock.preAct_apply, ha0, map_zero, zero_mul, zero_add, ← sub_eq_zero,
          ← map_sub, ← LinearMap.sub_apply, ← map_sub]
        refine Fock.mk_contractLeft (fun v => ?_) z
        have := D.extend_add_extend a v
        rw [ha0, map_zero, add_zero, ha] at this
        rw [LinearMap.sub_apply, this]
        exact sub_self _
      rw [e]
      exact Submodule.apply_mem_map₂ _ ha' trivial
    have h1' : contractions f.boundary ≤ J.comap (Fock.mk D) := contractions_le h1
    have h2 : Submodule.map₂ (LinearMap.mul K (ExteriorAlgebra K P) ∘ₗ ExteriorAlgebra.ι K)
        (LinearMap.ker f.restrict) ⊤ ≤ J.comap (Fock.mk D ∘ₗ wick (-B) (isAlt_neg hB)) :=
      Submodule.map₂_le.2 fun m hm y _ => by
        obtain ⟨a, ha, rfl⟩ := f.exists_pair_eq m (LinearMap.mem_ker.1 hm)
        set z := wick (-B) (isAlt_neg hB) y
        have e : wick (-B) (isAlt_neg hB) (ExteriorAlgebra.ι K (D.pair a) * y) =
            Fock.preAct D a z + contractLeft (B (D.pair a) - D.extend a) z := by
          rw [wick_ι_mul, Fock.preAct_apply, LinearMap.neg_apply, map_neg, map_sub,
            LinearMap.neg_apply, LinearMap.sub_apply]
          abel
        have h0 : Fock.act D a (Fock.mk D z) ∈ J := Submodule.apply_mem_map₂ _ ha trivial
        refine (congrArg (· ∈ J) ((congrArg (Fock.mk D) e).trans (map_add _ _ _))).mpr
          (add_mem h0 (h1 _ (fun p hp => ?_) z))
        obtain ⟨x, hx, rfl⟩ := f.exists_of_mem_boundary hp
        rw [LinearMap.sub_apply, hB' (a, 0) ha x hx, map_zero, LinearMap.zero_apply, sub_zero,
          sub_self]
    have h3 : contractions (LinearMap.range D'.pair) ≤
        (contractions f.boundary).map (ExteriorAlgebra.map f.restrict).toLinearMap :=
      contractions_le fun d hd x => by
        obtain ⟨y, rfl⟩ := ExteriorAlgebra.map_surjective_iff.2 f.surjective x
        exact ⟨_, contractLeft_mem_contractions (d := d ∘ₗ f.restrict) (fun p hp => hd _ hp) y,
          (contractLeft_map _ _ _).symm⟩
    intro x hx
    obtain ⟨x, rfl⟩ := Fock.mk_surjective D x
    rw [LinearMap.mem_ker, map_mk hB hB', Fock.mk_eq_zero] at hx
    obtain ⟨y, hy, hxy⟩ := h3 hx
    have h4 := h2 (mem_map₂_of_map_eq_zero (x := wick B hB x - y) f.surjective (by
      rw [map_sub, sub_eq_zero]
      exact hxy.symm))
    have h5 := h1' (wick_mem_contractions (isAlt_neg hB) hy)
    rw [Submodule.mem_comap, LinearMap.comp_apply, map_sub, wick_neg_wick, map_sub] at h4
    exact (sub_add_cancel (Fock.mk D x) _) ▸ add_mem h4 h5
  · refine Submodule.map₂_le.2 fun a ha x _ => ?_
    refine LinearMap.mem_ker.2 ((f.map_act (x := (a, 0)) ha x).trans ?_)
    rw [map_zero, LinearMap.zero_apply]

end Reduction

end FurtherNotions

end
