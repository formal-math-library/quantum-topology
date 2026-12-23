import Canon.Lemmas.Lie.Cohomology.Whitehead
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.Projection

/-!
# Reductive Lie algebras: the centre and the derived algebra

Let `g` be a finite-dimensional Lie algebra over a field of characteristic zero whose radical is
its centre.  Then `g` is the direct sum of its centre and its derived algebra `⁅g, g⁆`, and the
derived algebra has trivial radical.

The proof goes through the image `ad g` of the adjoint action, a Lie algebra of endomorphisms
of `g`: it has trivial radical, so its Killing form is non-degenerate by Cartan's criterion, and
the first Whitehead lemma gives Weyl's theorem on complete reducibility for its
finite-dimensional representations.  Applied to `g` itself, this gives an ideal complementary to
the centre.

## Main statements

* `LieAlgebra.IsKilling.exists_isCompl_lieSubmodule`: Weyl's theorem, in the form that every Lie
  submodule of a finite-dimensional representation has a complementary Lie submodule.
* `LieAlgebra.hasTrivialRadical_range_ad_of_radical_eq_center`: the image of the adjoint action
  has trivial radical.
* `LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center`: the centre and the derived
  algebra are complementary ideals.
* `LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center`: the derived algebra has
  trivial radical.
-/

open LieModule LieModule.Cohomology

namespace LieAlgebra

namespace IsKilling

variable (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
  [LieAlgebra.IsKilling K L]

/-- **Weyl's theorem on complete reducibility**: over a field of characteristic zero, every Lie
submodule `W` of a finite-dimensional representation `V` of a finite-dimensional Lie algebra
with non-degenerate Killing form has a complementary Lie submodule.

For a linear projection `p₀` of `V` onto `W`, the map `x ↦ ⁅x, p₀⁆` is a 1-cocycle with values
in the linear maps `V → W` that vanish on `W`.  By the first Whitehead lemma it is `x ↦ ⁅x, f₀⁆`
for such a map `f₀`, and the kernel of the equivariant projection `p₀ - f₀` is the complement. -/
theorem exists_isCompl_lieSubmodule {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [Module.Finite K V] (W : LieSubmodule K L V) :
    ∃ W' : LieSubmodule K L V, IsCompl W W' := by
  -- a linear projection onto `W`
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : V →ₗ[K] W, ∀ w : W, p₀ (w : V) = w := by
    obtain ⟨p, hp⟩ := (W : Submodule K V).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    exact ⟨p, fun w => LinearMap.congr_fun hp w⟩
  -- the linear maps `V → W` that vanish on `W`
  let U : LieSubmodule K L (V →ₗ[K] W) :=
    { carrier := {f | ∀ w : W, f (w : V) = 0}
      add_mem' := fun {f g} hf hg w => by simp [hf w, hg w]
      zero_mem' := fun w => rfl
      smul_mem' := fun c f hf w => by simp [hf w]
      lie_mem := fun {x f} hf w => by
        have h1 : f ((⁅x, w⁆ : W) : V) = 0 := hf ⁅x, w⁆
        rw [LieHom.lie_apply, hf w, lie_zero, zero_sub, neg_eq_zero]
        simpa using h1 }
  have hU : ∀ f : V →ₗ[K] W, f ∈ U ↔ ∀ w : W, f (w : V) = 0 := fun f => Iff.rfl
  have : Module.Finite K U := inferInstanceAs (Module.Finite K (U : Submodule K (V →ₗ[K] W)))
  -- the cocycle `x ↦ ⁅x, p₀⁆` with values in `U`
  have hδ : ∀ x : L, ⁅x, p₀⁆ ∈ U := fun x w => by
    rw [LieHom.lie_apply, hp₀ w, sub_eq_zero]
    exact (hp₀ ⁅x, w⁆).symm
  let δ : L →ₗ[K] U :=
    { toFun := fun x => ⟨⁅x, p₀⁆, hδ x⟩
      map_add' := fun x y => Subtype.ext (add_lie x y p₀)
      map_smul' := fun c x => Subtype.ext (smul_lie c x p₀) }
  have hcoc : d₁₂ K L U δ = 0 := by
    rw [d₁₂_eq_zero_iff]
    intro x y
    apply Subtype.ext
    show ⁅⁅x, y⁆, p₀⁆ = ⁅x, ⁅y, p₀⁆⁆ - ⁅y, ⁅x, p₀⁆⁆
    rw [lie_lie]
  obtain ⟨f₀, hf₀⟩ := h1Vanishes K L U δ hcoc
  -- the projection `p₀ - f₀` commutes with the action
  have hp : ∀ (x : L) (v : V),
      (p₀ - (f₀ : V →ₗ[K] W)) ⁅x, v⁆ = ⁅x, (p₀ - (f₀ : V →ₗ[K] W)) v⁆ := by
    intro x v
    have h1 : ⁅x, p₀⁆ = ⁅x, (f₀ : V →ₗ[K] W)⁆ := congrArg Subtype.val (hf₀ x)
    have h2 := LinearMap.congr_fun h1 v
    rw [LieHom.lie_apply, LieHom.lie_apply, sub_eq_sub_iff_sub_eq_sub] at h2
    simp only [LinearMap.sub_apply, lie_sub]
    exact h2.symm
  have hpW : ∀ w : W, (p₀ - (f₀ : V →ₗ[K] W)) (w : V) = w := fun w => by
    rw [LinearMap.sub_apply, hp₀ w, (hU _).1 f₀.2 w, sub_zero]
  refine ⟨{ LinearMap.ker (p₀ - (f₀ : V →ₗ[K] W)) with
      lie_mem := fun {x v} hv => by
        have hv' : (p₀ - (f₀ : V →ₗ[K] W)) v = 0 := hv
        show (p₀ - (f₀ : V →ₗ[K] W)) ⁅x, v⁆ = 0
        rw [hp, hv', lie_zero] }, ?_⟩
  rw [← LieSubmodule.isCompl_toSubmodule]
  exact LinearMap.isCompl_of_proj hpW

end IsKilling

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g] [LieAlgebra k g]
  [Module.Finite k g]

omit [CharZero k] [Module.Finite k g] in
/-- An element of a Lie algebra has zero adjoint action if and only if it lies in the centre. -/
theorem rangeRestrict_ad_eq_zero_iff (x : g) :
    (ad k g).rangeRestrict x = 0 ↔ x ∈ center k g := by
  rw [← self_module_ker_eq_center, ← ad_ker_eq_self_module_ker, LieHom.mem_ker,
    LieHom.rangeRestrict_apply, ← Subtype.coe_inj]
  rfl

omit [CharZero k] in
/-- If the radical of a finite-dimensional Lie algebra `g` is its centre, then the Lie algebra
`ad g` of inner derivations of `g` has trivial radical: the preimage in `g` of an abelian ideal
of `ad g` is a solvable ideal, hence central. -/
theorem hasTrivialRadical_range_ad_of_radical_eq_center (h : radical k g = center k g) :
    HasTrivialRadical k (ad k g).range := by
  rw [hasTrivialRadical_iff_no_abelian_ideals]
  intro I hI
  have hJ : ∀ x, x ∈ I.comap (ad k g).rangeRestrict ↔ (ad k g).rangeRestrict x ∈ I :=
    fun x => LieIdeal.mem_comap
  -- the bracket of two elements of the preimage of `I` lies in the centre
  have h1 : ∀ x ∈ I.comap (ad k g).rangeRestrict, ∀ y ∈ I.comap (ad k g).rangeRestrict,
      ⁅x, y⁆ ∈ center k g := by
    intro x hx y hy
    rw [← rangeRestrict_ad_eq_zero_iff, LieHom.map_lie]
    have := trivial_lie_zero I I ⟨_, (hJ x).1 hx⟩ ⟨_, (hJ y).1 hy⟩
    exact congrArg Subtype.val this
  -- so the preimage is solvable
  have h2 : IsSolvable (I.comap (ad k g).rangeRestrict) := by
    refine IsSolvable.mk (k := 2) ((LieIdeal.derivedSeries_eq_bot_iff _ 2).mpr ?_)
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieSubmodule.lie_eq_bot_iff]
    intro x hx y _
    have hx' : x ∈ center k g := ((LieSubmodule.lie_le_iff _ _ _).2 h1 : _ ≤ center k g) hx
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k g g x).1 hx' y, neg_zero]
  have h3 : I.comap (ad k g).rangeRestrict ≤ center k g :=
    h ▸ (LieIdeal.solvable_iff_le_radical k g _).1 h2
  rw [LieSubmodule.eq_bot_iff]
  intro a ha
  obtain ⟨x, rfl⟩ := (ad k g).surjective_rangeRestrict a
  exact (rangeRestrict_ad_eq_zero_iff x).2 (h3 ((hJ x).2 ha))

/-- A finite-dimensional Lie algebra over a field of characteristic zero whose radical is its
centre has an ideal complementary to the centre: a complement of the centre that is stable
under the inner derivations, which exists by Weyl's theorem. -/
theorem exists_lieIdeal_isCompl_center_of_radical_eq_center (h : radical k g = center k g) :
    ∃ m : LieIdeal k g, IsCompl (center k g) m := by
  have hfin : Module.Finite k (ad k g).range :=
    inferInstanceAs (Module.Finite k ((ad k g).range : Submodule k (Module.End k g)))
  have htriv : HasTrivialRadical k (ad k g).range :=
    hasTrivialRadical_range_ad_of_radical_eq_center h
  -- the centre, as a submodule for the action of the inner derivations
  let W : LieSubmodule k (ad k g).range g :=
    { (center k g : Submodule k g) with
      lie_mem := fun {x v} hv => by
        obtain ⟨y, rfl⟩ := (ad k g).surjective_rangeRestrict x
        exact (center k g).lie_mem (x := y) hv }
  obtain ⟨W', hW'⟩ := IsKilling.exists_isCompl_lieSubmodule k (ad k g).range W
  refine ⟨{ (W' : Submodule k g) with
    lie_mem := fun {x v} hv => W'.lie_mem (x := (ad k g).rangeRestrict x) hv }, ?_⟩
  rw [← LieSubmodule.isCompl_toSubmodule] at hW' ⊢
  exact hW'

/-- **Structure of reductive Lie algebras**: a finite-dimensional Lie algebra `g` over a field
of characteristic zero whose radical is its centre is the direct sum of its centre and its
derived algebra `⁅g, g⁆`. -/
theorem isCompl_center_derivedSeries_of_radical_eq_center (h : radical k g = center k g) :
    IsCompl (center k g) (derivedSeries k g 1) := by
  obtain ⟨m, hm⟩ := exists_lieIdeal_isCompl_center_of_radical_eq_center h
  -- the derived algebra lies in the complementary ideal
  have hle : derivedSeries k g 1 ≤ m := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieSubmodule.lie_le_iff]
    intro x _ y _
    obtain ⟨c, hc, v, hv, rfl⟩ := (LieSubmodule.mem_sup _ _ y).1
      (hm.sup_eq_top ▸ LieSubmodule.mem_top y)
    rw [lie_add, (LieModule.mem_maxTrivSubmodule k g g c).1 hc x, zero_add]
    exact m.lie_mem hv
  refine ⟨hm.disjoint.mono_right hle, ?_⟩
  -- the Lie algebra of inner derivations is perfect
  have hfin : Module.Finite k (ad k g).range :=
    inferInstanceAs (Module.Finite k ((ad k g).range : Submodule k (Module.End k g)))
  have htriv : HasTrivialRadical k (ad k g).range :=
    hasTrivialRadical_range_ad_of_radical_eq_center h
  have hperf : (derivedSeries k g 1).map (ad k g).rangeRestrict = ⊤ := by
    rw [LieIdeal.derivedSeries_map_eq 1 (ad k g).surjective_rangeRestrict]
    exact IsKilling.derivedSeries_one_eq_top k _
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  obtain ⟨d, hd⟩ := LieIdeal.mem_map_of_surjective (ad k g).surjective_rangeRestrict
    (hperf ▸ LieSubmodule.mem_top ((ad k g).rangeRestrict x) :
      (ad k g).rangeRestrict x ∈ (derivedSeries k g 1).map (ad k g).rangeRestrict)
  rw [LieSubmodule.mem_sup]
  refine ⟨x - d, ?_, d, d.2, sub_add_cancel x (d : g)⟩
  rw [← rangeRestrict_ad_eq_zero_iff, map_sub, hd, sub_self]

/-- The derived algebra of a finite-dimensional Lie algebra `g` over a field of characteristic
zero whose radical is its centre has trivial radical: an abelian ideal of `⁅g, g⁆` is an ideal
of `g`, since `g` is the sum of `⁅g, g⁆` and the centre, so it lies in the centre and in
`⁅g, g⁆`. -/
theorem hasTrivialRadical_derivedSeries_of_radical_eq_center (h : radical k g = center k g) :
    HasTrivialRadical k (derivedSeries k g 1) := by
  have hc := isCompl_center_derivedSeries_of_radical_eq_center h
  rw [hasTrivialRadical_iff_no_abelian_ideals]
  intro A hA
  -- the image of `A` in `g` is an ideal of `g`
  let A' : LieIdeal k g :=
    { (A : Submodule k (derivedSeries k g 1)).map
        ((derivedSeries k g 1).incl : derivedSeries k g 1 →ₗ[k] g) with
      lie_mem := by
        rintro x _ ⟨a, ha, rfl⟩
        obtain ⟨c, hc', d, hd, rfl⟩ := (LieSubmodule.mem_sup _ _ x).1
          (hc.sup_eq_top ▸ LieSubmodule.mem_top x)
        refine ⟨⁅(⟨d, hd⟩ : derivedSeries k g 1), a⁆, A.lie_mem ha, ?_⟩
        have h0 : ⁅c, (a : g)⁆ = 0 := by
          rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k g g c).1 hc' a, neg_zero]
        show ⁅d, (a : g)⁆ = ⁅c + d, (a : g)⁆
        rw [add_lie, h0, zero_add] }
  have hA' : ∀ y : g, y ∈ A' ↔ ∃ a ∈ A, (a : g) = y := fun y => Iff.rfl
  -- it is abelian, hence central
  have hab : IsLieAbelian A' := by
    rw [LieSubmodule.lie_abelian_iff_lie_self_eq_bot, LieSubmodule.lie_eq_bot_iff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have := trivial_lie_zero A A ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg (fun t : A => ((t : derivedSeries k g 1) : g)) this
  have hcen : A' ≤ center k g := h ▸ (LieIdeal.solvable_iff_le_radical k g A').1 inferInstance
  rw [LieSubmodule.eq_bot_iff]
  intro a ha
  have h1 : (a : g) ∈ center k g ⊓ derivedSeries k g 1 :=
    ⟨hcen ((hA' _).2 ⟨a, ha, rfl⟩), a.2⟩
  rw [hc.inf_eq_bot, LieSubmodule.mem_bot] at h1
  exact Subtype.ext h1

end LieAlgebra
