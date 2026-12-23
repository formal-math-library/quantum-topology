import Canon.Lemmas.Lie.ReductiveDecomposition
import Canon.Published2.SplitReductive
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# The Cartan subalgebra of a split reductive Lie algebra

A splitting Cartan subalgebra of a reductive Lie algebra is abelian, is its own centraliser, and
acts by diagonalizable endomorphisms.  These are the known statements for the semisimple Lie algebra
`ad g`, the quotient by the centre.
-/

open LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2

variable {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g] {h : LieSubalgebra k g}

/-- An element that commutes with a Cartan subalgebra lies in it. -/
theorem mem_of_forall_lie_eq_zero (hh : h.IsCartanSubalgebra) {x : g}
    (hx : ∀ y ∈ h, ⁅x, y⁆ = 0) : x ∈ h := by
  rw [← hh.self_normalizing, LieSubalgebra.mem_normalizer_iff]
  exact fun y hy => hx y hy ▸ h.zero_mem

/-- The centre lies in every Cartan subalgebra. -/
theorem mem_of_mem_center (hh : h.IsCartanSubalgebra) {x : g} (hx : x ∈ center k g) : x ∈ h :=
  mem_of_forall_lie_eq_zero hh fun y _ => by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k g g x).1 hx y, neg_zero]

/-- The image of a Cartan subalgebra in the Lie algebra of inner derivations is a Cartan
subalgebra. -/
theorem isCartanSubalgebra_map_ad (hh : h.IsCartanSubalgebra) :
    (h.map (ad k g).rangeRestrict).IsCartanSubalgebra := by
  have e : h.map (ad k g).rangeRestrict = ((ad k g).rangeRestrict.comp h.incl).range := by
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => ⟨⟨y, hy⟩, e⟩, fun ⟨y, e⟩ => ⟨y, y.2, e⟩⟩
  refine ⟨?_, le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)⟩
  · have := hh.nilpotent
    rw [e]
    exact LieHom.isNilpotent_range _
  · obtain ⟨x, rfl⟩ := (ad k g).surjective_rangeRestrict x
    refine ⟨x, ?_, rfl⟩
    change x ∈ h
    rw [← hh.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro y hy
    obtain ⟨z, hz, e⟩ := (LieSubalgebra.mem_normalizer_iff _ _).1 hx _
      (show (ad k g).rangeRestrict y ∈ _ from ⟨y, hy, rfl⟩)
    have h1 : ⁅x, y⁆ - z ∈ center k g := by
      rw [← rangeRestrict_ad_eq_zero_iff, map_sub, sub_eq_zero, LieHom.map_lie]
      exact e.symm
    have h2 := add_mem (mem_of_mem_center hh h1) (show z ∈ h from hz)
    rwa [sub_add_cancel] at h2

/-- The map to the inner derivations takes powers of `ad x - μ` to such powers. -/
theorem rangeRestrict_ad_pow (x : g) (μ : k) (v : g) (n : ℕ) :
    (ad k g).rangeRestrict (((ad k g x - μ • (1 : Module.End k g)) ^ n) v) =
      ((ad k (ad k g).range ((ad k g).rangeRestrict x) -
        μ • (1 : Module.End k (ad k g).range)) ^ n) ((ad k g).rangeRestrict v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    congr 1
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, LinearMap.smul_apply,
      LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply, map_smul, ad_apply, ad_apply,
      LieHom.map_lie]

/-- The image of a splitting subalgebra acts by triangularizable endomorphisms. -/
theorem isTriangularizable_map_ad (hh : LieModule.IsTriangularizable k h g) :
    LieModule.IsTriangularizable k (h.map (ad k g).rangeRestrict) (ad k g).range := by
  refine ⟨?_⟩
  rintro ⟨-, x, hx, rfl⟩
  refine eq_top_iff.2 fun w _ => ?_
  obtain ⟨v, rfl⟩ := (ad k g).surjective_rangeRestrict w
  have hv : v ∈ ⨆ φ, (LieModule.toEnd k h g ⟨x, hx⟩).maxGenEigenspace φ := by
    rw [hh.maxGenEigenspace_eq_top]
    trivial
  induction hv using Submodule.iSup_induction' with
  | mem μ v hv =>
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
    refine Submodule.mem_iSup_of_mem μ ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, ?_⟩)
    exact (rangeRestrict_ad_pow x μ v n).symm.trans ((congrArg _ hn).trans (map_zero _))
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact add_mem (hv trivial) (hw trivial)

namespace IsSplitReductive

variable [CharZero k]

/-- The Lie algebra of inner derivations of a reductive Lie algebra has a nondegenerate Killing
form. -/
theorem isKilling_range_ad (S : IsSplitReductive h) : IsKilling k (ad k g).range := by
  have := S.isReductive.1
  have := hasTrivialRadical_range_ad_of_radical_eq_center S.isReductive.2
  have : Module.Finite k (ad k g).range :=
    inferInstanceAs (Module.Finite k ((ad k g).range : Submodule k (Module.End k g)))
  infer_instance

/-- A central bracket is zero. -/
theorem lie_eq_zero_of_mem_center (S : IsSplitReductive h) {x y : g} (hxy : ⁅x, y⁆ ∈ center k g) :
    ⁅x, y⁆ = 0 := by
  have := S.isReductive.1
  have h1 : ⁅x, y⁆ ∈ derivedSeries k g 1 := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  exact (LieSubmodule.mem_bot _).1 ((isCompl_center_derivedSeries_of_radical_eq_center
    S.isReductive.2).inf_eq_bot ▸ (LieSubmodule.mem_inf _ _ _).2 ⟨hxy, h1⟩)

/-- The Cartan subalgebra is abelian. -/
theorem lie_eq_zero (S : IsSplitReductive h) {x y : g} (hx : x ∈ h) (hy : y ∈ h) : ⁅x, y⁆ = 0 := by
  have := S.isReductive.1
  have := S.isKilling_range_ad
  have := isCartanSubalgebra_map_ad S.isCartanSubalgebra
  have : Module.Finite k (ad k g).range :=
    inferInstanceAs (Module.Finite k ((ad k g).range : Submodule k (Module.End k g)))
  have hab : IsLieAbelian (h.map (ad k g).rangeRestrict) := inferInstance
  refine S.lie_eq_zero_of_mem_center ?_
  rw [← rangeRestrict_ad_eq_zero_iff, LieHom.map_lie]
  exact congrArg Subtype.val (hab.trivial ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩)

/-- An element of the Cartan subalgebra has no generalised eigenvectors other than eigenvectors. -/
theorem maxGenEigenspace_eq_eigenspace (S : IsSplitReductive h) {x : g} (hx : x ∈ h) (μ : k) :
    (ad k g x).maxGenEigenspace μ = (ad k g x).eigenspace μ := by
  have := S.isReductive.1
  have := S.isKilling_range_ad
  have := isCartanSubalgebra_map_ad S.isCartanSubalgebra
  have := isTriangularizable_map_ad S.isTriangularizable
  have : Module.Finite k (ad k g).range :=
    inferInstanceAs (Module.Finite k ((ad k g).range : Submodule k (Module.End k g)))
  have hss : (ad k (ad k g).range ((ad k g).rangeRestrict x)).IsSemisimple :=
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra
      (H := h.map (ad k g).rangeRestrict) ⟨x, hx, rfl⟩
  refine le_antisymm (fun v hv => ?_) (Module.End.genEigenspace _ _ |>.mono le_top)
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
  set N := ad k g x - μ • (1 : Module.End k g) with hN
  -- the image in the inner derivations is an eigenvector
  have h1 : (ad k g).rangeRestrict v ∈
      (ad k (ad k g).range ((ad k g).rangeRestrict x)).eigenspace μ := by
    rw [← hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
    exact (Module.End.mem_maxGenEigenspace _ _ _).2
      ⟨n, (rangeRestrict_ad_pow x μ v n).symm.trans ((congrArg _ hn).trans (map_zero _))⟩
  have h2 : N v ∈ center k g := by
    rw [← rangeRestrict_ad_eq_zero_iff]
    have := rangeRestrict_ad_pow x μ v 1
    rw [pow_one, pow_one] at this
    rw [this, LinearMap.sub_apply, Module.End.mem_eigenspace_iff.1 h1]
    exact sub_self _
  have h3 : N v = 0 := by
    rcases eq_or_ne μ 0 with rfl | hμ
    · have e : N v = ⁅x, v⁆ := by
        rw [hN, zero_smul, sub_zero, ad_apply]
      rw [e] at h2 ⊢
      exact S.lie_eq_zero_of_mem_center h2
    · have h4 (m : ℕ) : (N ^ m) (N v) = (-μ) ^ m • N v := by
        induction m with
        | zero => simp
        | succ m ih =>
          have h5 : N (N v) = (-μ) • N v := by
            conv_lhs => rw [hN]
            rw [LinearMap.sub_apply, ad_apply, (LieModule.mem_maxTrivSubmodule k g g _).1 h2 x,
              LinearMap.smul_apply, Module.End.one_apply, zero_sub, neg_smul]
          rw [pow_succ', Module.End.mul_apply, ih, map_smul, h5, smul_smul, pow_succ]
      have h6 : (N ^ n) (N v) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hn, map_zero]
      exact (smul_eq_zero.1 ((h4 n).symm.trans h6)).resolve_left (pow_ne_zero _ (neg_ne_zero.2 hμ))
  exact Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 h3)

/-- The elements of the Cartan subalgebra act by diagonalizable endomorphisms. -/
theorem iSup_eigenspace_eq_top (S : IsSplitReductive h) {x : g} (hx : x ∈ h) :
    ⨆ μ, (ad k g x).eigenspace μ = ⊤ := by
  simp only [← S.maxGenEigenspace_eq_eigenspace hx]
  exact S.isTriangularizable.maxGenEigenspace_eq_top ⟨x, hx⟩

/-- The vectors of a root space are eigenvectors of the Cartan subalgebra. -/
theorem lie_eq_smul_of_mem_rootSpace [h.IsCartanSubalgebra] (S : IsSplitReductive h) {α : h → k}
    {v : g} (hv : v ∈ rootSpace h α) (y : h) : ⁅(y : g), v⁆ = α y • v := by
  have h1 : v ∈ (ad k g (y : g)).maxGenEigenspace (α y) :=
    LieModule.genWeightSpace_le_genWeightSpaceOf g y α hv
  rw [S.maxGenEigenspace_eq_eigenspace y.2] at h1
  exact Module.End.mem_eigenspace_iff.1 h1

end IsSplitReductive

end Published2
