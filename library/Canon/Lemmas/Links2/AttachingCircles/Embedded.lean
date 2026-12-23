/-
Disjoint topologically embedded circles on a closed surface and their homology classes.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.CircleSmoothing
import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Canon.Lemmas.Links2.AttachingCircles.Rank
import Canon.Lemmas.Manifold.LevelSurfaceComplex
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Embedded circles with independent classes

The classes of disjoint circles on a closed surface are linearly independent exactly when the
circles together do not separate the surface.  Here the circles are embedded topologically; an
isotopy makes them smooth.

## Main results

* `Published2.Links.AttachingCircles.exists_riemannSurface_circles`: the smooth circles.
* `Published2.Links.AttachingCircles.linearIndependent_curveClass_iff_of_isEmbedding`: the
  criterion.
-/

open Set Function Topology
open StandardForms.Blanchfield
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.AttachingCircles

variable {X : Type} [TopologicalSpace X] {g n : ℕ}

/-- The classes of closed curves are linearly independent exactly when for each nontrivial
combination of the curves some map of the surface to the circle turns along it. -/
theorem linearIndependent_curveClass_iff_degree (hX : Surface.IsOfType X g 0 0)
    {c : Fin n → C(Circle, X)} : LinearIndependent ℤ (fun i => curveClass (c i)) ↔
      ∀ m : Fin n → ℤ, (∀ u : C(X, Circle), ∑ i, m i * Circle.degree (u.comp (c i)) = 0) →
        m = 0 := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination, injective_iff_map_eq_zero]
  simp only [linearCombination_curveClass_eq_zero_iff hX]

/-- Two embedded circles with the same points differ by a homeomorphism of the circle. -/
theorem exists_homeomorph_comp_eq {Y : Type*} [TopologicalSpace Y] {a b : Circle → Y}
    (ha : IsEmbedding a) (hb : IsEmbedding b) (h : range a = range b) :
    ∃ θ : Circle ≃ₜ Circle, ∀ z, b (θ z) = a z :=
  ⟨(ha.toHomeomorph.trans (Homeomorph.setCongr h)).trans hb.toHomeomorph.symm, fun z =>
    congrArg Subtype.val (hb.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr h (ha.toHomeomorph z)))⟩

/-- **Disjoint circles on a closed surface are smooth circles of a Riemann surface.** -/
theorem exists_riemannSurface_circles (hX : Surface.IsOfType X g 0 0) {c : Fin n → Circle → X}
    (hc : ∀ i, IsEmbedding (c i)) (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : ChartedSpace ℂ L) (_ : RiemannSurface L)
      (e : X ≃ₜ L) (c' : Fin n → Circle → L),
        (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i)) ∧
          ∀ i, range (c' i) = e '' range (c i) := by
  obtain ⟨e₀⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard hX
  obtain ⟨cs, hR, -⟩ := Manifold.exists_riemannSurface_regularLevel
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) (Surface.contDiff_defect g) isOpen_univ
    fun q _ hq => Surface.StandardModel.fderiv_defect_ne_zero
      ((Surface.isRegularLevelSet_standard g).mem_iff q |>.2 hq)
  let L := Manifold.levelSurface (Surface.StandardModel.defect g) univ
  let e : X ≃ₜ L := e₀.trans (Homeomorph.setCongr (Set.ext fun q =>
    ((Surface.isRegularLevelSet_standard g).mem_iff q).trans (and_iff_right (mem_univ q)).symm))
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  have : CompactSpace L := (e₀.symm.trans e).compactSpace
  obtain ⟨T, c', -, -, -, hc', hr⟩ := Surface.exists_isotopy_smooth_circles (X := L)
    (a := fun i => e ∘ c i) (fun i => e.isEmbedding.comp (hc i))
    (fun i j hij => by
      simpa only [range_comp] using (disjoint_image_iff e.injective).2 (hd hij))
    isClosed_empty fun _ => disjoint_empty _
  refine ⟨L, inferInstance, cs, hR, e.trans (T 1), c', hc', fun i => ?_⟩
  rw [hr i, range_comp, image_image]
  rfl

/-- A homeomorphism of closed surfaces takes embedded circles with independent classes to circles
with independent classes, whichever way these are run through. -/
theorem linearIndependent_curveClass_of_image {Y : Type} [TopologicalSpace Y]
    (hX : Surface.IsOfType X g 0 0) (hY : Surface.IsOfType Y g 0 0) {a : Fin n → C(Circle, X)}
    {b : Fin n → C(Circle, Y)} (ha : ∀ i, IsEmbedding (a i)) (hb : ∀ i, IsEmbedding (b i))
    (e : X ≃ₜ Y) (h : ∀ i, range (b i) = e '' range (a i))
    (hli : LinearIndependent ℤ fun i => curveClass (a i)) :
    LinearIndependent ℤ fun i => curveClass (b i) := by
  choose θ hθ using fun i => exists_homeomorph_comp_eq (e.isEmbedding.comp (ha i)) (hb i)
    ((range_comp _ _).trans (h i).symm)
  have hθ' : ∀ i, Circle.degree (θ i : C(Circle, Circle)) * Circle.degree (θ i) = 1 := fun i => by
    rcases Circle.degree_homeomorph (θ i) with h1 | h1 <;> simp [h1]
  rw [linearIndependent_curveClass_iff_degree hY]
  refine fun m hm => funext fun i => ?_
  have h0 := congrFun ((linearIndependent_curveClass_iff_degree hX).1 hli
    (fun i => m i * Circle.degree (θ i : C(Circle, Circle))) fun u => ?_) i
  · have h1 := congrArg (· * Circle.degree (θ i : C(Circle, Circle))) h0
    simpa [mul_assoc, hθ' i] using h1
  · refine (Finset.sum_congr rfl fun i _ => ?_).trans (hm (u.comp (e.symm : C(Y, X))))
    have h1 : u.comp (a i) = ((u.comp (e.symm : C(Y, X))).comp (b i)).comp (θ i) := by
      ext1 z
      simp [hθ i z]
    rw [h1, Circle.degree_comp, mul_assoc, mul_left_comm (Circle.degree _), hθ' i, mul_one]

/-- **Independent circles.**  The classes of disjoint embedded circles on a closed surface are
linearly independent exactly when the circles together do not separate the surface. -/
theorem linearIndependent_curveClass_iff_of_isEmbedding (hX : Surface.IsOfType X g 0 0)
    {c : Fin n → C(Circle, X)} (hc : ∀ i, IsEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    LinearIndependent ℤ (fun i => curveClass (c i)) ↔ IsConnected (⋃ i, range (c i))ᶜ := by
  obtain ⟨L, _, _, _, e, c', hc', hr⟩ := exists_riemannSurface_circles hX hc hd
  have hL : Surface.IsOfType L g 0 0 := hX.of_homeomorph e
  let d : Fin n → C(Circle, L) := fun i => ⟨c' i, (hc' i).isEmbedding.continuous⟩
  have hde : ∀ i, IsEmbedding (d i) := fun i => (hc' i).isEmbedding
  have h := linearIndependent_curveClass_iff hL (c := d) hc' fun i j hij => by
    simpa only [d, ContinuousMap.coe_mk, hr] using (disjoint_image_iff e.injective).2 (hd hij)
  have hcompl : (⋃ i, range (d i))ᶜ = e '' (⋃ i, range (c i))ᶜ := by
    simp only [d, ContinuousMap.coe_mk, hr, ← image_iUnion, e.image_compl]
  rw [hcompl, e.isConnected_image] at h
  refine Iff.trans ⟨linearIndependent_curveClass_of_image hX hL hc hde e hr,
    linearIndependent_curveClass_of_image hL hX hde hc e.symm fun i => ?_⟩ h
  rw [show range (d i) = e '' range (c i) from hr i, ← image_comp, e.symm_comp_self, image_id]

end Published2.Links.AttachingCircles
