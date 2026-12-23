/-
Rigid strips under a diffeomorphism that carries the structures near the discs.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FloerApplications.Sutured.RepPushforward
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive
import Canon.Lemmas.HeegaardFloer.NearlySymmetricTransport

/-!
# Diffeomorphisms and rigid strips

A diffeomorphism carries a path of almost complex structures to another one on an open set that
contains all holomorphic discs between two subsets.  Then it carries the discs that are cut out
transversally to such discs of the same index, and the rigid strips of the two subsets to those of
their images.

## Main results

* `SeidelSmith.isCutOutWithIndex_comp`: discs that are cut out are carried to such discs.
* `SeidelSmith.rigidStrips_image`: rigid strips are carried to rigid strips.
-/

open Set Metric HeegaardFloer EmbeddedKahler HeegaardFloer.ModuliTransport
  HeegaardFloer.NearlySymmetricTransport FarFloer.Sutured
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']

/-- On `O` the derivative of the map `g` carries the path `J` to the path `J'`. -/
def IntertwinesOn (g : X → X') (O : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X') : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p,
    J' s (g p) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g p v) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g p (J s p v)

/-- The set `O` contains the holomorphic discs between common points of the two subsets. -/
def ContainsDiscs (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ O : Set X) : Prop :=
  ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, ∀ u : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y u →
    IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u → ∀ z, u z ∈ O

/-! ### Paths that agree near the discs -/

section Agree

variable {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {u : C(closedBall (0 : ℂ) 1, X)} {n : ℕ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Discs on which two paths agree are holomorphic for both. -/
theorem isHolomorphicDisk_congr (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, J s p = J' s p)
    (hu : ∀ z, u z ∈ O) (h : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) :
    IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J' u := by
  refine ⟨h.1, fun z hz => ?_⟩
  have hz' : diskExtension u z ∈ O := by
    unfold diskExtension
    split_ifs <;> exact hu _
  rw [← hJ _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ hz']
  exact h.2 z hz

/-- A disc near which two paths agree is cut out for both. -/
theorem isCutOutWithIndex_congr (hO : IsOpen O)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, J s p = J' s p) (hu : ∀ z, u z ∈ O)
    (h : IsCutOutWithIndex J φ u n) : IsCutOutWithIndex J' φ u n := by
  obtain ⟨r, b, hr, hm, hl, hb₁, hb₂, hb⟩ := h
  have hmap : ∀ q ∈ strip, r.map q ∈ O := fun q hq => by
    rw [hm q hq]
    unfold diskExtension
    split_ifs <;> exact hu _
  have hop : r.operator J' = r.operator J := by
    funext ξ p
    by_cases hp : p ∈ strip
    · simp only [StripRep.operator, if_pos hp, hJ p.1 hp.1 _ (hmap p hp)]
    · simp only [StripRep.operator, if_neg hp]
  refine ⟨r, b, hr, hm, fun ξ hξ p hp => ?_, hb₁, hb₂, hop ▸ hb⟩
  have hs : p.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp.1
  have hpO := hmap p ⟨hs, mem_univ _⟩
  have he : (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J' (r.map p) (p.1, z)) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p))]
      fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J (r.map p) (p.1, z) := by
    have hc := continuousAt_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) (r.map p)
    filter_upwards [hc.preimage_mem_nhds (by rw [extChartAt_to_inv]; exact hO.mem_nhds hpO)]
      with z hz
    simp only [pathInChart, hJ _ hs _ hz]
    rfl
  rw [hop, he.fderiv_eq, ← hJ _ hs _ hpO]
  exact hl ξ hξ p hp

/-- Rigid strips for a path are rigid strips for a path that agrees with it near the discs. -/
theorem rigidStrips_subset (hO : IsOpen O) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, J s p = J' s p) (h : ContainsDiscs J Tα Tβ O)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) : rigidStrips J Tα Tβ x y ⊆ rigidStrips J' Tα Tβ x y := by
  rintro A ⟨φ, hA, u, huA, hu⟩
  obtain ⟨hA', -, hw, hφ, hh⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate hA huA
  have huO := h x hx y hy u hw hh
  exact ⟨φ, ⟨u, ⟨hJ', hw, hφ, isHolomorphicDisk_congr hJ huO hh⟩, hA'⟩, u, huA,
    isCutOutWithIndex_congr hO hJ huO hu⟩

end Agree

/-! ### Paths carried by a diffeomorphism -/

section Carried

variable {g : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {x y : X} {x' y' : X'}

/-- A diffeomorphism that carries the path carries discs that are cut out to such discs. -/
theorem isCutOutWithIndex_classImage (hJ : Intertwines g J J') (hα : g '' Tα = Tα')
    (hβ : g '' Tβ = Tβ') (hx : g x = x') (hy : g y = y') {φ : WhitneyClass Tα Tβ x y}
    {u : C(closedBall (0 : ℂ) 1, X)} {n : ℕ}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) (h : IsCutOutWithIndex J φ u n) :
    IsCutOutWithIndex J' (classImage hα hβ hx hy φ) (compEquiv g u) n := by
  obtain ⟨r, b, hr, hm, hl, hb₁, hb₂, hb⟩ := h
  refine ⟨pushRep g r, b, isOver_pushRep hα hβ hx hy hr, fun q hq => ?_,
    isLinearization_pushRep hJ hu.1 hu hr hm hl, hb₁, hb₂, (operator_pushRep hJ r).symm ▸ hb⟩
  exact (congrArg g (hm q hq)).trans
    (MaslovTransport.diskExtension_comp (g.toHomeomorph : C(X, X')) u _).symm

/-- A diffeomorphism that carries the path carries rigid strips to rigid strips. -/
theorem mapsTo_rigidStrips (hJ : Intertwines g J J') (hα : g '' Tα = Tα') (hβ : g '' Tβ = Tβ')
    (hx : g x = x') (hy : g y = y') :
    MapsTo (fun A => compEquiv g '' A) (rigidStrips J Tα Tβ x y)
      (rigidStrips J' Tα' Tβ' x' y') := by
  rintro A ⟨φ, hA, u, huA, hu⟩
  obtain ⟨hA', hm⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate hA huA
  have hw := MaslovTransport.isWhitneyDisk_comp (g.toHomeomorph : C(X, X'))
    (mapsTo_iff_image_subset.2 hα.le) (mapsTo_iff_image_subset.2 hβ.le) hx hy hm.2.1
  refine ⟨classImage hα hβ hx hy φ, ⟨compEquiv g u, ⟨isAlmostComplexPath_of_intertwines hJ hm.1, hw,
    ?_, isHolomorphicDisk_comp hJ hm.2.2.2⟩, ?_⟩, compEquiv g u, mem_image_of_mem _ huA,
    isCutOutWithIndex_classImage hJ hα hβ hx hy hm hu⟩
  · obtain ⟨-, hw', rfl, -⟩ := hm
    rfl
  · exact (congrArg _ hA').trans (image_setOf_isTranslate g u)

end Carried

variable (g : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X') {O : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  {Tα Tβ : Set X} {x y : X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- On the image of `O` the path `J'` is the path `J` carried by `g`. -/
theorem IntertwinesOn.transport_eq (hJ : IntertwinesOn g O J J') :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ g '' O, transport g J s p = J' s p := by
  rintro s hs _ ⟨p, hp, rfl⟩
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := mfderiv_surjective g p v
  exact (intertwines_transport g J s p w).symm.trans (hJ s hs p hp w).symm

/-- **A diffeomorphism carries discs that are cut out to such discs.** -/
theorem isCutOutWithIndex_comp (hO : IsOpen O) (hJ : IntertwinesOn g O J J')
    {φ : WhitneyClass Tα Tβ x y} {u : C(closedBall (0 : ℂ) 1, X)} {n : ℕ} (hu : ∀ z, u z ∈ O)
    (hm : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) (h : IsCutOutWithIndex J φ u n)
    (hw : IsWhitneyDisk (g '' Tα) (g '' Tβ) (g x) (g y)
      ((⟨g, g.continuous⟩ : C(X, X')).comp u)) :
    IsCutOutWithIndex J' (Quot.mk _ ⟨(⟨g, g.continuous⟩ : C(X, X')).comp u, hw⟩)
      ((⟨g, g.continuous⟩ : C(X, X')).comp u) n := by
  have h1 := isCutOutWithIndex_congr (g.toHomeomorph.isOpenMap O hO) (hJ.transport_eq g)
    (fun z => mem_image_of_mem g (hu z))
    (isCutOutWithIndex_classImage (intertwines_transport g J) rfl rfl rfl rfl hm h)
  obtain ⟨-, hw', rfl, -⟩ := hm
  exact h1

/-- **A diffeomorphism carries rigid strips to rigid strips**, if it carries the structures to the
structures on an open set that contains the discs. -/
theorem rigidStrips_image (hO : IsOpen O) (hJ : IntertwinesOn g O J J')
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ₁ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (h : ContainsDiscs J Tα Tβ O) (h' : ContainsDiscs J' (g '' Tα) (g '' Tβ) (g '' O))
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    rigidStrips J' (g '' Tα) (g '' Tβ) (g x) (g y) =
      (fun A => compEquiv g '' A) '' rigidStrips J Tα Tβ x y := by
  have hK := intertwines_transport g J
  have hgO := g.toHomeomorph.isOpenMap O hO
  have hx' : g x ∈ g '' Tα ∩ g '' Tβ := ⟨mem_image_of_mem g hx.1, mem_image_of_mem g hx.2⟩
  have hy' : g y ∈ g '' Tα ∩ g '' Tβ := ⟨mem_image_of_mem g hy.1, mem_image_of_mem g hy.2⟩
  have hc : ContainsDiscs (transport g J) (g '' Tα) (g '' Tβ) (g '' O) := by
    rintro _ ⟨⟨a, ha, rfl⟩, ha'⟩ _ ⟨⟨b, hb, rfl⟩, hb'⟩ u hw hu z
    have hw' := MaslovTransport.isWhitneyDisk_comp (g.symm.toHomeomorph : C(X', X))
      (mapsTo_iff_image_subset.2 (image_symm_eq (Φ := g) (T := Tα) rfl).le)
      (mapsTo_iff_image_subset.2 (image_symm_eq (Φ := g) (T := Tβ) rfl).le)
      (g.symm_apply_apply a) (g.symm_apply_apply b) hw
    exact ⟨_, h a ⟨ha, g.injective.mem_set_image.1 ha'⟩ b ⟨hb, g.injective.mem_set_image.1 hb'⟩ _
      hw' (isHolomorphicDisk_comp hK.symm hu) z, g.apply_symm_apply (u z)⟩
  refine Subset.antisymm (fun A hA => ?_) ?_
  · have h1 := rigidStrips_subset hgO (isAlmostComplexPath_of_intertwines hK hJ₀)
      (fun s hs p hp => (hJ.transport_eq g s hs p hp).symm) h' hx' hy' hA
    have h2 := mapsTo_rigidStrips hK.symm (image_symm_eq (Φ := g) rfl)
      (image_symm_eq (Φ := g) rfl) (g.symm_apply_apply x) (g.symm_apply_apply y) h1
    refine ⟨_, h2, ?_⟩
    exact (compEquiv g).image_symm_image A
  · rintro _ ⟨A, hA, rfl⟩
    exact rigidStrips_subset hgO hJ₁ (hJ.transport_eq g) hc hx' hy'
      (mapsTo_rigidStrips hK rfl rfl rfl rfl hA)

/-- The rigid strips are equally many. -/
theorem ncard_rigidStrips_image (hO : IsOpen O) (hJ : IntertwinesOn g O J J')
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ₁ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (h : ContainsDiscs J Tα Tβ O) (h' : ContainsDiscs J' (g '' Tα) (g '' Tβ) (g '' O))
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    (rigidStrips J' (g '' Tα) (g '' Tβ) (g x) (g y)).ncard =
      (rigidStrips J Tα Tβ x y).ncard := by
  rw [rigidStrips_image g hO hJ hJ₀ hJ₁ h h' hx hy]
  exact ncard_image_of_injective _ (image_injective.2 (compEquiv g).injective)

end SeidelSmith
