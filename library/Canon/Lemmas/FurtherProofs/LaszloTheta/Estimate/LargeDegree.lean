/-
Spaces of functions with bounded poles on a compact Riemann surface, in large degree.
-/
import Canon.Geometry.Manifold.RiemannSurface.Divisor
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries
import Mathlib.Data.Finsupp.Weight

/-!
# Functions with bounded poles in large degree

Suppose that on a compact connected Riemann surface every divisor of degree at least `c` allows a
function of exactly the order allowed at any given point.  Then the dimension of the space of
functions allowed by a divisor, less the degree, is the same for all divisors of degree at least
`c - 1`.

## Main results

* `RiemannSurface.finiteDimensional_riemannRochSpace`: the spaces are finite-dimensional.
* `RiemannSurface.finrank_riemannRochSpace_sub_degree`: the dimension in large degree.
-/

noncomputable section

open Filter Finsupp Module Set StableMappingClass.Moduli
open scoped Manifold Topology

/-- Of two functions with the same lower bound for the orders, the first of exactly that order,
some combination has greater order. -/
theorem exists_lt_meromorphicOrderAt_sub {f u : ℂ → ℂ} {z : ℂ} {m : ℤ} (hf : MeromorphicAt f z)
    (hu : MeromorphicAt u z) (hfm : meromorphicOrderAt f z = m)
    (hum : (m : WithTop ℤ) ≤ meromorphicOrderAt u z) :
    ∃ a : ℂ, (m : WithTop ℤ) < meromorphicOrderAt (u - a • f) z := by
  have h0 : 0 ≤ meromorphicOrderAt (u * f⁻¹) z := by
    rw [meromorphicOrderAt_mul hu hf.inv, meromorphicOrderAt_inv, hfm]
    cases h : meromorphicOrderAt u z with
    | top => simp
    | coe k =>
      rw [h] at hum
      norm_cast at hum ⊢
      omega
  obtain ⟨a, ha⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hu.mul hf.inv) h0
  have hv := (hu.mul hf.inv).sub (MeromorphicAt.const a z)
  have h1 : 0 < meromorphicOrderAt (u * f⁻¹ - fun _ => a) z := by
    refine (tendsto_zero_iff_meromorphicOrderAt_pos hv).1 ?_
    have := ha.sub_const a
    rwa [sub_self] at this
  have h2 : (u - a • f) =ᶠ[𝓝[≠] z] (u * f⁻¹ - fun _ => a) * f := by
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).1 (by simp [hfm])]
      with w hw
    simp [sub_mul, hw]
  refine ⟨a, ?_⟩
  rw [meromorphicOrderAt_congr h2, meromorphicOrderAt_mul hv hf, hfm]
  cases h : meromorphicOrderAt (u * f⁻¹ - fun _ => a) z with
  | top => simp
  | coe k =>
    rw [h] at h1
    norm_cast at h1 ⊢
    omega

/-- A property of divisors that passes on when a point is added holds for all larger divisors. -/
theorem Finsupp.int_induction_of_le {α : Type*} {Q : (α →₀ ℤ) → Prop} {D D' : α →₀ ℤ}
    (h : D ≤ D') (h0 : Q D) (h1 : ∀ D'' x, D ≤ D'' → Q D'' → Q (D'' + single x 1)) : Q D' := by
  let ι : (α →₀ ℕ) →+ α →₀ ℤ := mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
  have hι : ∀ E y, ι E y = E y := fun E y => rfl
  have hle : ∀ (E : α →₀ ℕ) {D'' : α →₀ ℤ}, D ≤ D'' → D ≤ D'' + ι E := fun E D'' hD =>
    hD.trans (le_add_of_nonneg_right fun y => by simp [hι])
  have key : ∀ (E : α →₀ ℕ) (D'' : α →₀ ℤ), D ≤ D'' → Q D'' → Q (D'' + ι E) := by
    intro E
    induction E using Finsupp.induction_linear with
    | zero => simp
    | add E E' hE hE' =>
      intro D'' hD hQ
      rw [map_add, ← add_assoc]
      exact hE' _ (hle E hD) (hE D'' hD hQ)
    | single x n =>
      induction n with
      | zero => simp
      | succ n ih =>
        intro D'' hD hQ
        have := h1 _ x (hle _ hD) (ih D'' hD hQ)
        rwa [single_add, map_add, ← add_assoc, show ι (single x 1) = single x 1 by simp [ι]]
  have := key ((D' - D).mapRange Int.toNat rfl) D le_rfl h0
  rwa [show D + _ = D' from Finsupp.ext fun y => by
    have := h y
    rw [Finsupp.add_apply, hι, mapRange_apply, Finsupp.sub_apply]
    omega] at this

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- Functions equal off a discrete set have the same orders. -/
theorem order_congr {f f' : X → ℂ} (h : f =ᶠ[codiscrete X] f') (x : X) :
    order f x = order f' x := by
  have h1 := mem_codiscrete.1 h x
  rw [disjoint_principal_right, compl_compl] at h1
  exact meromorphicOrderAt_congr ((tendsto_chartAt_symm_punctured x).eventually h1)

/-- A function that vanishes identically near every point vanishes off a discrete set. -/
theorem eventuallyEq_zero_of_order_eq_top {f : X → ℂ} (h : ∀ x, order f x = ⊤) :
    f =ᶠ[codiscrete X] 0 := by
  refine mem_codiscrete.2 fun x => ?_
  rw [disjoint_principal_right, compl_compl]
  filter_upwards [(tendsto_chartAt_punctured x).eventually (meromorphicOrderAt_eq_top_iff.1 (h x)),
    mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))]
    with y hy hys
  rwa [Function.comp_apply, (chartAt ℂ x).left_inv hys] at hy

/-- The functions allowed by a divisor are those of at least the opposite orders. -/
theorem coe_mem_riemannRochSpace {D : X →₀ ℤ} {f : X → ℂ} (hf : MeromorphicOn f univ) :
    (f : Germ (codiscrete X) ℂ) ∈ riemannRochSpace D ↔
      ∀ x, ((-D x : ℤ) : WithTop ℤ) ≤ order f x := by
  have hiff : ∀ (a : WithTop ℤ) (n : ℤ), 0 ≤ a + n ↔ ((-n : ℤ) : WithTop ℤ) ≤ a := fun a n => by
    cases a with
    | top => simp
    | coe k =>
      norm_cast
      omega
  simp only [← hiff]
  refine ⟨?_, fun h => ⟨f, rfl, hf, h⟩⟩
  rintro ⟨u, hu, -, hD⟩ x
  exact order_congr (Germ.coe_eq.1 hu) x ▸ hD x

/-- A larger divisor allows more functions. -/
theorem riemannRochSpace_mono {D D' : X →₀ ℤ} (h : D ≤ D') :
    riemannRochSpace D ≤ riemannRochSpace D' := by
  rintro _ ⟨f, rfl, hf, hfD⟩
  exact ⟨f, rfl, hf, fun P => (hfD P).trans (add_le_add_right (WithTop.coe_le_coe.2 (h P)) _)⟩

/-- The functions allowed by a divisor raised at a point are those allowed by the divisor and the
multiples of one more. -/
theorem exists_riemannRochSpace_add_single_le (D : X →₀ ℤ) (x : X) :
    ∃ φ, riemannRochSpace (D + single x 1) ≤ riemannRochSpace D ⊔ ℂ ∙ φ := by
  classical
  by_cases h : riemannRochSpace (D + single x 1) ≤ riemannRochSpace D
  · exact ⟨0, h.trans le_sup_left⟩
  have hiff : ∀ {u : X → ℂ}, MeromorphicOn u univ →
      (u : Germ (codiscrete X) ℂ) ∈ riemannRochSpace (D + single x 1) →
      ((u : Germ (codiscrete X) ℂ) ∈ riemannRochSpace D ↔
        ((-D x - 1 : ℤ) : WithTop ℤ) < order u x) := fun {u} hu huD => by
    rw [coe_mem_riemannRochSpace hu] at huD ⊢
    refine ⟨fun h => lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by omega)) (h x), fun h y => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      cases h' : order u x with
      | top => simp
      | coe k =>
        rw [h'] at h
        norm_cast at h ⊢
        omega
    · simpa [hxy] using huD y
  obtain ⟨_, hfD, hfn⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨f, rfl, hf, -⟩ := id hfD
  rw [hiff hf hfD, not_lt] at hfn
  have hle : ∀ {u : X → ℂ}, MeromorphicOn u univ →
      (u : Germ (codiscrete X) ℂ) ∈ riemannRochSpace (D + single x 1) →
      ((-D x - 1 : ℤ) : WithTop ℤ) ≤ order u x := fun {u} hu huD => by
    have := (coe_mem_riemannRochSpace hu).1 huD x
    rwa [Finsupp.add_apply, single_eq_same, neg_add'] at this
  refine ⟨f, fun φ hφ => ?_⟩
  obtain ⟨u, rfl, hu, -⟩ := id hφ
  obtain ⟨a, ha⟩ := exists_lt_meromorphicOrderAt_sub (hf x trivial) (hu x trivial)
    (hfn.antisymm (hle hf hfD)) (hle hu hφ)
  have hv : MeromorphicOn (u - a • f) univ := fun y hy =>
    MeromorphicAt.sub (hu y hy) ((hf y hy).const_smul a)
  exact Submodule.mem_sup.2 ⟨(u : Germ (codiscrete X) ℂ) - a • (f : Germ (codiscrete X) ℂ),
    (hiff hv (sub_mem hφ (Submodule.smul_mem _ a hfD))).2 ha, a • (f : Germ (codiscrete X) ℂ),
    Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- On a connected surface the degree on a component is the degree. -/
theorem componentDegree_eq_degree [ConnectedSpace X] (x : X) (D : X →₀ ℤ) :
    componentDegree x D = D.degree := by
  rw [componentDegree, PreconnectedSpace.connectedComponent_eq_univ, indicator_univ,
    linearCombination_apply, degree_apply, Finsupp.sum]
  simp

variable [CompactSpace X] [ConnectedSpace X]

/-- A divisor that allows no pole and asks for a zero allows only the function zero. -/
theorem riemannRochSpace_eq_bot {D : X →₀ ℤ} (hD : D ≤ 0) {x : X} (hx : D x < 0) :
    riemannRochSpace D = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  obtain ⟨f, rfl, hf, -⟩ := id hφ
  rw [coe_mem_riemannRochSpace hf] at hφ
  obtain ⟨u, hu, -, hua, -⟩ := exists_holomorphic_representative hf
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u := fun y =>
    hua y ((WithTop.coe_le_coe.2 (neg_nonneg.2 (hD y))).trans (hφ y))
  have hux : 0 < order u x :=
    hu x ▸ lt_of_lt_of_le (WithTop.coe_lt_coe.2 (neg_pos.2 hx)) (hφ x)
  have hu0 : u = 0 := funext fun y => by
    rw [hmd.apply_eq_of_compactSpace y x, apply_eq_zero_of_order_pos (hmd x) hux]
    rfl
  exact Germ.coe_eq.2 (eventuallyEq_zero_of_order_eq_top fun y => by
    rw [← hu y, hu0]
    exact meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => rfl))

/-- The spaces of functions allowed by a divisor are finite-dimensional. -/
theorem finiteDimensional_riemannRochSpace (D : X →₀ ℤ) :
    FiniteDimensional ℂ (riemannRochSpace D) := by
  classical
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hx : (0 : X →₀ ℤ) ≤ single x 1 := by simp
  refine int_induction_of_le (D := D ⊓ 0 - single x 1)
    (Q := fun D => FiniteDimensional ℂ (riemannRochSpace D))
    ((sub_le_self _ hx).trans inf_le_left) ?_ fun D'' y _ h => ?_
  · rw [riemannRochSpace_eq_bot (x := x) ((sub_le_self _ hx).trans inf_le_right) (by simp)]
    infer_instance
  · obtain ⟨φ, hφ⟩ := exists_riemannRochSpace_add_single_le D'' y
    exact Submodule.finiteDimensional_of_le hφ

/-- In large degree raising a divisor at a point allows one more function. -/
theorem finrank_riemannRochSpace_add_single {c : ℤ} (hX : HasSharpSeries X c) {D : X →₀ ℤ}
    (hD : c ≤ D.degree + 1) (x : X) :
    finrank ℂ (riemannRochSpace (D + single x 1)) = finrank ℂ (riemannRochSpace D) + 1 := by
  have := finiteDimensional_riemannRochSpace D
  have := finiteDimensional_riemannRochSpace (D + single x 1)
  refine le_antisymm ?_ (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (riemannRochSpace_mono (by simp)) fun heq => ?_))
  · obtain ⟨φ, hφ⟩ := exists_riemannRochSpace_add_single_le D x
    exact (Submodule.finrank_mono hφ).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (Nat.add_le_add_left (by simpa using finrank_span_le_card ({φ} : Set _)) _))
  · obtain ⟨f, hf, hfD, hfx⟩ := hX x (D + single x 1) (by
      rwa [componentDegree_eq_degree, map_add, degree_single])
    have h1 := (coe_mem_riemannRochSpace hf).1 (heq.ge ((coe_mem_riemannRochSpace hf).2 hfD)) x
    rw [hfx, Finsupp.add_apply, single_eq_same] at h1
    norm_cast at h1
    omega

/-- **The dimension in large degree**, less the degree, does not depend on the divisor. -/
theorem finrank_riemannRochSpace_sub_degree {c : ℤ} (hX : HasSharpSeries X c) {D D' : X →₀ ℤ}
    (hD : c ≤ D.degree + 1) (hD' : c ≤ D'.degree + 1) :
    (finrank ℂ (riemannRochSpace D) : ℤ) - D.degree =
      finrank ℂ (riemannRochSpace D') - D'.degree := by
  have key : ∀ {D D' : X →₀ ℤ}, c ≤ D.degree + 1 → D ≤ D' →
      D.degree ≤ D'.degree ∧ (finrank ℂ (riemannRochSpace D') : ℤ) - D'.degree =
        finrank ℂ (riemannRochSpace D) - D.degree := fun {D D'} hD h => by
    refine int_induction_of_le (Q := fun D' => D.degree ≤ D'.degree ∧
      (finrank ℂ (riemannRochSpace D') : ℤ) - D'.degree =
        finrank ℂ (riemannRochSpace D) - D.degree) h ⟨le_rfl, rfl⟩ fun D'' x hx ih => ?_
    rw [finrank_riemannRochSpace_add_single hX (by omega), map_add, degree_single, ← ih.2]
    refine ⟨by omega, ?_⟩
    push_cast
    ring
  exact (key hD le_sup_left).2.symm.trans (key hD' le_sup_right).2

end RiemannSurface
