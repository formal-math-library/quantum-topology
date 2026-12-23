import Canon.Lemmas.Lie.Cabling.BaseChange
import Canon.Lemmas.Lie.RationalForm.Main
import Canon.Lemmas.Lie.Split.Block

/-!
# Block projections of a split semisimple Lie algebra over a `ℚ`-algebra

Let `k` be a commutative `ℚ`-algebra and `g` a Lie algebra over `k`, finitely
generated as a module, with Chevalley generators `b : LieAlgebra.Basis I H` for a Cartan datum
of finite type and with an invariant bilinear form `B` such that `B x = 0` only for `x = 0`.  For
a colouring `κ` of the nodes that is constant on adjacent nodes, the block family of the rational
form of `g` (`LieAlgebra.Basis.exists_isBlockFamily_of_field`) extends to a block family of `g`:
endomorphisms `π a` of `g`, one for each colour, that fix the generators of colour `a`, kill the
others, add up to the identity and have commuting images.

## Main results

* `LieAlgebra.Basis.exists_isBlockFamily`: the block family of a colouring.
* `LieAlgebra.Basis.mem_span_range_lie`: `g` is spanned by brackets.
* `LieAlgebra.IsBlockFamily.bilin_apply_apply_eq_zero`: the images of two different members of
  a block family of a Lie algebra spanned by brackets are orthogonal for every invariant form.
-/

open scoped TensorProduct

namespace LieAlgebra

section Orthogonal

variable {k g A : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] [Fintype A] [DecidableEq A]

/-- For a Lie algebra spanned by brackets, the images of two different members of a block
family are orthogonal for every invariant bilinear form. -/
theorem IsBlockFamily.bilin_apply_apply_eq_zero {π : A → g →ₗ⁅k⁆ g} (hπ : IsBlockFamily π)
    (hg : ∀ x : g, x ∈ Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆))
    {B : LinearMap.BilinForm k g} (hinv : B.lieInvariant g) {a b : A} (hab : a ≠ b) (x y : g) :
    B (π a x) (π b y) = 0 := by
  have hx := hg x
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨p, rfl⟩ := hu
    have h := hinv (π a p.1) (π a p.2) (π b y)
    rw [hπ.lie_eq_zero a b hab, map_zero, neg_zero] at h
    rw [LieHom.map_lie]
    exact h
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, LinearMap.add_apply, hu, hv, add_zero]
  | smul c u _ hu => rw [map_smul, map_smul, LinearMap.smul_apply, hu, smul_zero]

/-- For a Lie algebra spanned by brackets, the members of a block family are self-adjoint for
every invariant bilinear form. -/
theorem IsBlockFamily.bilin_apply_left {π : A → g →ₗ⁅k⁆ g} (hπ : IsBlockFamily π)
    (hg : ∀ x : g, x ∈ Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆))
    {B : LinearMap.BilinForm k g} (hinv : B.lieInvariant g) (a : A) (x y : g) :
    B (π a x) y = B (π a x) (π a y) := by
  conv_lhs => rw [← hπ.sum_apply y, map_sum]
  exact Finset.sum_eq_single a
    (fun b _ hba => hπ.bilin_apply_apply_eq_zero hg hinv (Ne.symm hba) x y)
    (fun h => absurd (Finset.mem_univ a) h)

/-- For a Lie algebra spanned by brackets and a symmetric invariant form, `B (π a x) y` is
`B x (π a y)`. -/
theorem IsBlockFamily.bilin_apply_comm {π : A → g →ₗ⁅k⁆ g} (hπ : IsBlockFamily π)
    (hg : ∀ x : g, x ∈ Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆))
    {B : LinearMap.BilinForm k g} (hsymm : B.IsSymm) (hinv : B.lieInvariant g) (a : A)
    (x y : g) : B (π a x) y = B x (π a y) := by
  rw [hπ.bilin_apply_left hg hinv, hsymm.eq (π a x), ← hπ.bilin_apply_left hg hinv, hsymm.eq]

end Orthogonal

namespace Basis

section Perfect

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Finite I]
  {g : Type*} [LieRing g] [LieAlgebra k g] {H : LieSubalgebra k g}

/-- A Lie algebra with Chevalley generators over a commutative `ℚ`-algebra is spanned by
brackets. -/
theorem mem_span_range_lie (b : Basis I H) (x : g) :
    x ∈ Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆) := by
  have hx : x ∈ LieSubalgebra.lieSpan k g (Set.range b.e ∪ Set.range b.f) := by
    rw [b.span_ef]
    exact LieSubalgebra.mem_top x
  have h2 : (algebraMap ℚ k (1 / 2)) * (2 : k) = 1 := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
    norm_num
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem u hu =>
    rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have h : b.e i = algebraMap ℚ k (1 / 2) • ⁅b.h i, b.e i⁆ := by
        rw [(b.sl2 i).lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul k, smul_smul, Nat.cast_ofNat, h2,
          one_smul]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b.h i, b.e i), rfl⟩)
    · have h : b.f i = algebraMap ℚ k (1 / 2) • ⁅b.f i, b.h i⁆ := by
        rw [← lie_skew, (b.sl2 i).lie_h_f_nsmul, neg_neg, ← Nat.cast_smul_eq_nsmul k, smul_smul,
          Nat.cast_ofNat, h2, one_smul]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b.f i, b.h i), rfl⟩)
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul t u _ hu => exact Submodule.smul_mem _ t hu
  | lie u v _ _ _ _ => exact Submodule.subset_span ⟨(u, v), rfl⟩

end Perfect

section Block

open QuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I]
  {g : Type*} [LieRing g] [LieAlgebra k g] [Module.Finite k g] {H : LieSubalgebra k g}
  {A : Type*} [Fintype A] [DecidableEq A]

/-- **The block family of a colouring.**  Let `g` be a Lie algebra over a commutative
`ℚ`-algebra, finitely generated as a module, with Chevalley generators for a Cartan datum of
finite type and an invariant form `B` with `B x = 0` only for `x = 0`, and let `κ` be a colouring
of the nodes that is constant on adjacent nodes.  Then there is a block family `π` of
endomorphisms of `g`, indexed by the colours, such that `π a` fixes the generators `e i`, `f i`,
`h i` with `κ i = a` and kills the others.  (Over the zero ring `g` is zero.) -/
theorem exists_isBlockFamily (b : Basis I H) (C : CartanDatum I)
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (B : LinearMap.BilinForm k g)
    (hB : ∀ x, (∀ y, B x y = 0) → x = 0) (hinv : B.lieInvariant g) (κ : I → A)
    (hκ : ∀ i j, b.A i j ≠ 0 → κ i = κ j) :
    ∃ π : A → g →ₗ⁅k⁆ g, IsBlockFamily π ∧
      (∀ a i, π a (b.e i) = if κ i = a then b.e i else 0) ∧
      (∀ a i, π a (b.f i) = if κ i = a then b.f i else 0) ∧
      ∀ a i, π a (b.h i) = if κ i = a then b.h i else 0 := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · have : Subsingleton g := Module.subsingleton k g
    exact ⟨fun _ => 0, ⟨fun _ => Subsingleton.elim _ _, fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _,
      fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  -- the structure of a Lie algebra over `ℚ` on `g`
  let _ : Module ℚ g := Module.compHom g (algebraMap ℚ k)
  have : IsScalarTower ℚ k g := ⟨fun a r x => by
    rw [Algebra.smul_def (A := k) a r, mul_smul]
    rfl⟩
  let _ : LieAlgebra ℚ g :=
    { lie_smul := fun r x y => lie_smul (algebraMap ℚ k r) x y }
  have := b.finite_ratForm B hB hinv
  obtain ⟨π₀, hπ₀, he₀, hf₀, hh₀⟩ :=
    b.ratBasis.exists_isBlockFamily_of_field C hb hC κ hκ
  let E := b.ratFormTensorEquiv B hB hinv
  let π : A → g →ₗ⁅k⁆ g := fun a =>
    (E : k ⊗[ℚ] b.ratForm →ₗ⁅k⁆ g).comp
      ((LieAlgebra.extendScalarsHom ℚ k (π₀ a)).comp (E.symm : g →ₗ⁅k⁆ k ⊗[ℚ] b.ratForm))
  -- on the rational form the new maps are the old ones
  have key : ∀ (a : A) (x : b.ratForm), π a (x : g) = (π₀ a x : g) := by
    intro a x
    have h1 : E.symm (x : g) = (1 : k) ⊗ₜ[ℚ] x := by
      rw [LieEquiv.symm_apply_eq, ratFormTensorEquiv_tmul, one_smul]
    change E (LieAlgebra.extendScalarsHom ℚ k (π₀ a) (E.symm (x : g))) = _
    rw [h1, LieAlgebra.extendScalarsHom_tmul, ratFormTensorEquiv_tmul, one_smul]
  have hspan : ∀ x : g, x ∈ Submodule.span k (b.ratForm : Set g) := fun x => by
    rw [b.span_ratForm]
    exact Submodule.mem_top
  refine ⟨π, ⟨fun x => ?_, fun a a' haa' x y => ?_, fun a a' x => ?_⟩, fun a i => ?_,
    fun a i => ?_, fun a i => ?_⟩
  · have hx := hspan x
    induction hx using Submodule.span_induction with
    | mem u hu =>
      have h : ((∑ a, π₀ a ⟨u, hu⟩ : b.ratForm) : g) = u :=
        congrArg (Subtype.val : b.ratForm → g) (hπ₀.sum_apply ⟨u, hu⟩)
      have hcoe : ((∑ a, π₀ a ⟨u, hu⟩ : b.ratForm) : g) = ∑ a, (π₀ a ⟨u, hu⟩ : g) :=
        map_sum b.ratForm.toSubmodule.subtype _ Finset.univ
      rw [hcoe] at h
      conv_rhs => rw [← h]
      exact Finset.sum_congr rfl fun a _ => key a ⟨u, hu⟩
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, Finset.sum_add_distrib, hu, hv]
    | smul t u _ hu => simp only [map_smul, ← Finset.smul_sum, hu]
  · have hx := hspan x
    have hy := hspan y
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem u v hu hv =>
      have h := congrArg (Subtype.val : b.ratForm → g)
        (hπ₀.lie_eq_zero a a' haa' ⟨u, hu⟩ ⟨v, hv⟩)
      rw [key a ⟨u, hu⟩, key a' ⟨v, hv⟩]
      exact h
    | zero_left v _ => rw [map_zero, zero_lie]
    | zero_right u _ => rw [map_zero, lie_zero]
    | add_left u u' v _ _ _ hu hu' => rw [map_add, add_lie, hu, hu', add_zero]
    | add_right u v v' _ _ _ hv hv' => rw [map_add, lie_add, hv, hv', add_zero]
    | smul_left t u v _ _ h => rw [map_smul, smul_lie, h, smul_zero]
    | smul_right t u v _ _ h => rw [map_smul, lie_smul, h, smul_zero]
  · have hx := hspan x
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rw [key a' ⟨u, hu⟩, key a, hπ₀.comp_apply]
      by_cases haa' : a = a'
      · rw [if_pos haa', if_pos haa', key a ⟨u, hu⟩]
      · rw [if_neg haa', if_neg haa']
        rfl
    | zero => simp
    | add u v _ _ hu hv =>
      rw [map_add, map_add, hu, hv]
      by_cases haa' : a = a' <;> simp [haa']
    | smul t u _ hu =>
      rw [map_smul, map_smul, hu]
      by_cases haa' : a = a' <;> simp [haa']
  · have h := key a (b.ratBasis.e i)
    rw [he₀] at h
    rw [← b.coe_ratBasis_e, h]
    by_cases hi : κ i = a <;> simp [hi]
  · have h := key a (b.ratBasis.f i)
    rw [hf₀] at h
    rw [← b.coe_ratBasis_f, h]
    by_cases hi : κ i = a <;> simp [hi]
  · have h := key a (b.ratBasis.h i)
    rw [hh₀] at h
    rw [← b.coe_ratBasis_h, h]
    by_cases hi : κ i = a <;> simp [hi]

end Block

end Basis

end LieAlgebra
