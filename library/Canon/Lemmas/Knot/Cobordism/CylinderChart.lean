/-
Parametrizations of the cylinder over a link by (parameter of a component, height).
-/
import Canon.Knot.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Algebra.Field.Periodic

/-!
# Parametrizations of the cylinder over a link

For a link `L` of a normed space `F`, the cylinder over `L` is the set of the points `(x, t)` of
`F × ℝ` with `x` on `L`.  The map `(s, τ) ↦ (L i s, τ)`, restricted to the parameters `s` in an
open interval of length at most `2π`, is smooth and injective and maps open sets onto relatively
open subsets of the cylinder.  These statements do not mention link cobordisms, so that they can
be used to test the definition of a link cobordism.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Two parameters of a component of a link that are less than a full period apart have the same
image only if they are equal. -/
theorem eq_of_apply_eq_of_abs_sub_lt (L : Link 𝓘(ℝ, F) F n) {i j : Fin n} {s s' : ℝ}
    (h : L i s = L j s') (hlt : |s - s'| < 2 * Real.pi) : i = j ∧ s = s' := by
  obtain ⟨hij, k, hk⟩ := L.injective h
  refine ⟨hij, ?_⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [hk, abs_mul, abs_of_pos hpi] at hlt
  have hk1 : |(k : ℝ)| < 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    exact hlt.not_ge (le_mul_of_one_le_left hpi.le hcon)
  have hk0 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk1
    exact Int.abs_lt_one_iff.1 this
  rw [hk0] at hk
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

/-- The map `(s, τ) ↦ (L i s, τ)` into the cylinder over a link is smooth. -/
theorem contDiff_cylinderMap (L : Link 𝓘(ℝ, F) F n) (i : Fin n) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => (L i q.1, q.2)) :=
  ((L.contDiff i).comp contDiff_fst).prodMk contDiff_snd

/-- The derivative of `(s, τ) ↦ (L i s, τ)`. -/
theorem hasFDerivAt_cylinderMap (L : Link 𝓘(ℝ, F) F n) (i : Fin n) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (L i q.1, q.2))
      ((((1 : ℝ →L[ℝ] ℝ).smulRight (deriv (L i) q.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  have h1 : HasDerivAt (L i) (deriv (L i) q.1) q.1 :=
    ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
  exact (h1.hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd

/-- The derivative of `(s, τ) ↦ (L i s, τ)` in the direction of the parameter of the link is the
velocity of the link. -/
theorem fderiv_cylinderMap_fst (L : Link 𝓘(ℝ, F) F n) (i : Fin n) (q : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (L i q.1, q.2)) q (1, 0) = (deriv (L i) q.1, 0) := by
  rw [(L.hasFDerivAt_cylinderMap i q).fderiv]
  simp

/-- The derivative of `(s, τ) ↦ (L i s, τ)` in the direction of the height is the upward unit
vector. -/
theorem fderiv_cylinderMap_snd (L : Link 𝓘(ℝ, F) F n) (i : Fin n) (q : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (L i q.1, q.2)) q (0, 1) = (0, 1) := by
  rw [(L.hasFDerivAt_cylinderMap i q).fderiv]
  simp

/-- The map `(s, τ) ↦ (L i s, τ)` is injective on parameters `s` in an open interval of length
at most `2π`. -/
theorem injOn_cylinderMap (L : Link 𝓘(ℝ, F) F n) (i : Fin n) (J : Set ℝ) (s₀ : ℝ) {δ : ℝ}
    (hδ : δ ≤ Real.pi) :
    Set.InjOn (fun q : ℝ × ℝ => (L i q.1, q.2)) (Set.Ioo (s₀ - δ) (s₀ + δ) ×ˢ J) := by
  rintro ⟨s, τ⟩ ⟨hs, -⟩ ⟨s', τ'⟩ ⟨hs', -⟩ h
  simp only [Prod.mk.injEq] at h
  have hlt : |s - s'| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  rw [(L.eq_of_apply_eq_of_abs_sub_lt h.1 hlt).2, h.2]

/-- The map `(s, τ) ↦ (L i s, τ)` sends every open set of parameters with `s` in an open interval
of length at most `2π` onto a relatively open subset of the cylinder over the link. -/
theorem exists_isOpen_image_cylinderMap (L : Link 𝓘(ℝ, F) F n) (i : Fin n) (s₀ : ℝ) {δ : ℝ}
    (hδ : δ ≤ Real.pi) {V' : Set (ℝ × ℝ)} (hV' : IsOpen V')
    (hsub : V' ⊆ Set.Ioo (s₀ - δ) (s₀ + δ) ×ˢ Set.univ) :
    ∃ U : Set (F × ℝ), IsOpen U ∧
      (fun q : ℝ × ℝ => (L i q.1, q.2)) '' V' = {p : F × ℝ | p.1 ∈ L.carrier} ∩ U := by
  classical
  -- the proper parametrization of the whole cylinder
  let X : Type := Fin n × Set.Icc (s₀ - Real.pi) (s₀ + Real.pi)
  let f : X → F := fun x => L x.1 x.2
  have hf : Continuous f := by
    have : Continuous (fun x : Fin n × ℝ => L x.1 x.2) :=
      continuous_prod_of_discrete_left.2 fun j => (L.contDiff j).continuous
    exact this.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let g : X × ℝ → F × ℝ := Prod.map f id
  have hg : IsClosedMap g := (hf.isProperMap.prodMap isProperMap_id).isClosedMap
  let C : Set (X × ℝ) := {x | x.1.1 = i ∧ ((x.1.2 : ℝ), x.2) ∈ V'}ᶜ
  have hC : IsClosed C := by
    refine IsOpen.isClosed_compl ?_
    have h1 : IsOpen {x : X × ℝ | x.1.1 = i} :=
      (isOpen_discrete {i}).preimage (continuous_fst.comp continuous_fst)
    have h2 : IsOpen {x : X × ℝ | ((x.1.2 : ℝ), x.2) ∈ V'} :=
      hV'.preimage ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)
    exact h1.inter h2
  refine ⟨(g '' C)ᶜ, (hg C hC).isOpen_compl, ?_⟩
  ext p
  constructor
  · rintro ⟨⟨s, τ⟩, hq, rfl⟩
    refine ⟨Set.mem_iUnion.2 ⟨i, s, rfl⟩, ?_⟩
    rintro ⟨x, hxC, hx⟩
    apply hxC
    have hx1 : L x.1.1 x.1.2 = L i s := congrArg Prod.fst hx
    have hx2 : x.2 = τ := congrArg Prod.snd hx
    have hs := (hsub hq).1
    have hxI := x.1.2.2
    have hlt : |(x.1.2 : ℝ) - s| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, hxI.1, hxI.2]
    obtain ⟨h1, h2⟩ := L.eq_of_apply_eq_of_abs_sub_lt hx1 hlt
    refine ⟨h1, ?_⟩
    rw [hx2, h2]
    exact hq
  · rintro ⟨hp1, hp2⟩
    obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1 hp1
    have hpi : 0 < 2 * Real.pi := by positivity
    obtain ⟨s', hs', hss'⟩ := (L.periodic j).exists_mem_Ico hpi s (s₀ - Real.pi)
    have hs'I : s' ∈ Set.Icc (s₀ - Real.pi) (s₀ + Real.pi) :=
      ⟨hs'.1, by linarith [hs'.2]⟩
    let x : X × ℝ := ((j, ⟨s', hs'I⟩), p.2)
    have hgx : g x = p := by
      refine Prod.ext ?_ rfl
      show L j s' = p.1
      rw [← hss', hs]
    have hxC : x ∉ C := fun hxC => hp2 ⟨x, hxC, hgx⟩
    have hxC' : j = i ∧ (s', p.2) ∈ V' := by
      simpa [C, x] using hxC
    refine ⟨(s', p.2), hxC'.2, ?_⟩
    rw [← hgx]
    refine Prod.ext ?_ rfl
    show L i s' = L j s'
    rw [hxC'.1]

/-- The velocity of a link at a point of its image does not depend on the parameter chosen for
that point. -/
theorem deriv_eq_of_apply_eq (L : Link 𝓘(ℝ, F) F n) {i j : Fin n} {s s' : ℝ}
    (h : L i s = L j s') : deriv (L i) s = deriv (L j) s' := by
  obtain ⟨hij, k, hk⟩ := L.injective h
  subst hij
  have hper : Function.Periodic (deriv (L i)) (2 * Real.pi) := by
    intro t
    have h : (fun x => L i (x + 2 * Real.pi)) = L i := funext (L.periodic i)
    rw [← deriv_comp_add_const, h]
  have hs : s = s' + k * (2 * Real.pi) := by linarith
  rw [hs]
  exact hper.int_mul k s'

/-- The velocities of a link form a vector field along its image: some function on the ambient
space takes at every point of the link the value of the velocity there. -/
theorem exists_velocity_field (L : Link 𝓘(ℝ, F) F n) :
    ∃ v : F → F, ∀ i s, v (L i s) = deriv (L i) s := by
  classical
  refine ⟨fun x => if h : ∃ i s, L i s = x then deriv (L h.choose) h.choose_spec.choose else 0,
    fun i s => ?_⟩
  have h : ∃ j s', L j s' = L i s := ⟨i, s, rfl⟩
  show (if h : ∃ j s', L j s' = L i s then deriv (L h.choose) h.choose_spec.choose else 0) = _
  rw [dif_pos h]
  exact L.deriv_eq_of_apply_eq h.choose_spec.choose_spec

end Link

end Knot
