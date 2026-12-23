/-
The second homology of a three-manifold whose boundary carries the first homology.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.HomologyBallCriterion
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.TopManifold.OrientationChains

/-!
# The second homology of homology cylinders

The second homology of a compact connected oriented three-manifold with connected boundary vanishes
if the boundary carries the first homology.  The interior has one end, whose surfaces detect the
first cohomology, so duality gives the rational vanishing, and there is no torsion.

## Main results

* `FurtherTheory.HomologyCylinders.exists_map_off_isCompact`: maps to the boundary, pushed into the
  interior off a compact part.
* `FurtherTheory.HomologyCylinders.subsingleton_homology_two`: the vanishing.
-/

open CategoryTheory AlgebraicTopology FiniteTypeFoundations Set SingularHomology TopManifold
open Topology
open scoped unitInterval

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] [CompactSpace X] {n : ℕ} [NeZero n]

/-- A map to the boundary of a compact manifold is homotopic to one to the interior that misses a
given compact part of it. -/
theorem exists_map_off_isCompact (hX : IsTopologicalManifold n X) (f : C(W, X))
    (hf : ∀ w, f w ∈ boundary n X) {L : Set ↥(boundary n X)ᶜ} (hL : IsCompact L) :
    ∃ f' : C(W, ↥(boundary n X)ᶜ), (∀ w, f' w ∉ L) ∧
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary n X)ᶜ, X)).comp f').Homotopic f := by
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hX
  have hcpt : IsCompact (k ⁻¹' (Subtype.val '' L)) :=
    hk.isProperMap.isCompact_preimage (hL.image continuous_subtype_val)
  obtain ⟨ε, hε, hε1, hεL⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ p ∈ k ⁻¹' (Subtype.val '' L), ε ≤ ((p.2 : I) : ℝ) := by
    rcases (k ⁻¹' (Subtype.val '' L)).eq_empty_or_nonempty with e | e
    · exact ⟨1, one_pos, le_rfl, fun p hp => absurd hp (by simp [e])⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := hcpt.exists_isMinOn e
        (f := fun p => ((p.2 : I) : ℝ)) (by fun_prop)
      refine ⟨p₀.2, lt_of_le_of_ne p₀.2.2.1 fun h0 => ?_, p₀.2.2.2, hmin⟩
      obtain ⟨y, -, hy⟩ := hp₀
      have e0 : k p₀ = (p₀.1 : X) := by
        rw [← hk0 p₀.1]
        exact congrArg k (Prod.ext rfl (Subtype.ext h0.symm))
      exact y.2 (hy.trans e0 ▸ p₀.1.2)
  let δ : I := ⟨ε / 2, by linarith, by linarith⟩
  have hδ : (δ : ℝ) = ε / 2 := rfl
  have hδ0 : δ ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    rw [hδ] at this
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    linarith
  refine ⟨⟨fun w => ⟨k (⟨f w, hf w⟩, δ), fun h => hδ0 (hkY _ _ h)⟩, by fun_prop⟩, fun w hw => ?_,
    ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => k (⟨f p.2, hf p.2⟩, p.1 * δ), by fun_prop⟩,
      fun w => ?_, fun w => ?_⟩⟩⟩
  · have := hεL (⟨f w, hf w⟩, δ) ⟨_, hw, rfl⟩
    linarith
  · exact (congrArg k (Prod.ext rfl (zero_mul δ) :
      ((⟨f w, hf w⟩ : boundary n X), (0 : I) * δ) = (⟨f w, hf w⟩, 0))).trans (hk0 _)
  · exact congrArg k (Prod.ext rfl (one_mul δ))

omit [CompactSpace X] in
/-- A map that is surjective on the first homology is so for either choice of the integers as
coefficients. -/
theorem surjective_map_int {f : C(W, X)} (hf : Function.Surjective (integralH1.map f)) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom := by
  let η := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
  have : Epi (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) :=
    (ModuleCat.epi_iff_surjective _).2 hf
  exact (ModuleCat.epi_iff_surjective _).1 (epi_of_epi_fac (η.hom.naturality (TopCat.ofHom f)).symm)

/-- The inclusion of the interior of a compact manifold is injective on the first homology. -/
theorem injective_map_interior (hX : IsTopologicalManifold n X) : Function.Injective
    (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary n X)ᶜ, X))) := by
  obtain ⟨G, hG0, hG1, hG⟩ := exists_push_off_boundary hX
  let i : C(↥(boundary n X)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(X, ↥(boundary n X)ᶜ) :=
    ⟨fun x => ⟨G (x, 1), hG1 x⟩, (G.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hr : (r.comp i).Homotopic (ContinuousMap.id _) := ContinuousMap.Homotopic.symm
    ⟨⟨⟨fun p => ⟨G (p.2.1, p.1), hG _ p.2.2 _⟩, (G.continuous.comp (by fun_prop)).subtype_mk _⟩,
      fun y => Subtype.ext (hG0 _), fun y => rfl⟩⟩
  refine Function.LeftInverse.injective (g := integralH1.map r) fun y => ?_
  rw [← integralH1.map_comp_apply, integralH1.map_eq_of_homotopic hr, integralH1.map_id,
    LinearMap.id_apply]

/-- **The second homology vanishes** for a compact connected oriented three-manifold with connected
boundary, if a map to the boundary carries the first homology. -/
theorem subsingleton_homology_two [ConnectedSpace X] (hX : IsTopologicalManifold 3 X)
    (o : TopManifold.Orientation 3 X) (hb : IsPathConnected (boundary 3 X)) (f : C(W, X))
    (hf : ∀ w, f w ∈ boundary 3 X) (hs : Function.Surjective (integralH1.map f)) :
    Subsingleton (singularHomology ℤ 2 X) := by
  have := hX.2.1
  have := hX.locallyPathConnectedSpace
  have := hX.pathConnectedSpace
  let Y := ↥(boundary 3 X)ᶜ
  let A := ModuleCat.of ℤ (ULift.{0} ℤ)
  obtain ⟨e⟩ := nonempty_homotopyEquiv_compl_boundary hX
  have : PreconnectedSpace Y :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_compl_boundary hX)
  have : Nonempty Y := (inferInstance : Nonempty X).map e.invFun
  have hclosed : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have : NoncompactSpace Y := ⟨fun hc => by
    have hYc : IsClosed (boundary 3 X)ᶜ :=
      (isCompact_iff_compactSpace.2 ⟨hc⟩).isClosed
    obtain ⟨b, hb'⟩ := hb.nonempty
    rcases isClopen_iff.1 ⟨hYc, hclosed.isOpen_compl⟩ with h | h
    · obtain ⟨y⟩ := (inferInstance : Nonempty Y)
      exact (Set.ext_iff.1 h y.1).1 y.2
    · exact (Set.ext_iff.1 h b).2 trivial hb'⟩
  have hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace 3),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := fun y => by
    obtain ⟨U, φ, hU, hy, hφ⟩ := exists_halfSpace_embedding hX y.1
    exact ⟨Subtype.val ⁻¹' U, fun z => φ ⟨z.1.1, z.2⟩, hU.preimage continuous_subtype_val, hy,
      hφ.comp ((hclosed.isOpen_compl.isOpenEmbedding_subtypeVal.restrictPreimage U))⟩
  have : LocallyPathConnectedSpace Y := hclosed.isOpen_compl.locallyPathConnectedSpace
  have : ConnectedSpace Y := ⟨inferInstance⟩
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨O, hO⟩ : ∃ O : singularChain Y 3 → Y → Prop, IsOrientation O := by
    obtain ⟨O, hO, -⟩ := TopManifold.Orientation.exists_isOrientation (d := 2) hX o
    have h : ∃ O : singularChain ↥(manifoldInterior 3 X) 3 → ↥(manifoldInterior 3 X) → Prop,
      IsOrientation O := ⟨O, hO⟩
    rwa [show manifoldInterior 3 X = (boundary 3 X)ᶜ from
      Set.ext fun x => ⟨fun h => h, fun h _ => h⟩] at h
  -- the pushed maps carry the first homology of the interior
  have hdet : ∀ L : Set Y, IsCompact L → ∀ φ : singularCochain Y ℚ 1,
      singularCoboundary ℚ Y ℚ 1 φ = 0 → IsVanishingOn φ Lᶜ →
        φ ∈ singularCoboundariesB ℚ Y ℚ 1 := fun L hL φ hφ h0 => by
    obtain ⟨f', hf', hh⟩ := exists_map_off_isCompact hX f hf hL
    refine mem_singularCoboundariesB_of_surjective 1 f' (surjective_map_int fun y => ?_)
      (mem_singularCocycles_iff.2 hφ) ?_
    · obtain ⟨w, hw⟩ := hs (integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ y)
      refine ⟨w, injective_map_interior hX ?_⟩
      rw [← hw, ← integralH1.map_eq_of_homotopic hh, integralH1.map_comp_apply]
    · have : singularCochainMap ℚ ℚ 1 f' φ = 0 := funext fun τ => h0 _ fun t => hf' _
      rw [this]
      exact Submodule.zero_mem _
  have := (Oriented.isPoincareDualityOn_univ hO three_ne_zero).subsingleton_singularHomology_rat
    hO (fun L hL => exists_isCompact_forall_joinedIn_of_boundary hX hb hL) hdet (k := 2) le_rfl
  -- the integral second homology has no torsion
  have hY2 : Subsingleton (singularHomology ℤ 2 Y) := by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    let c := singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ) (B := A)
      ULift.moduleEquiv.symm 2 Y
    obtain ⟨m, hm, hmz⟩ := exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero
      (z := c.symm z) (Subsingleton.elim _ _)
    have h3 : Subsingleton ((singularChainComplexB (ZMod m.natAbs) Y).homology 3) :=
      have := subsingleton_singularHomology_of_noncompactSpace (R := ZMod m.natAbs) hY
        (ModuleCat.of (ZMod m.natAbs) (ULift.{0} (ZMod m.natAbs))) ULift.moduleEquiv
      this
    refine eq_zero_of_nsmul_eq_zero_of_subsingleton_homology (Int.natAbs_ne_zero.2 hm) h3 z ?_
    have hz : m • z = 0 := c.symm.injective ((map_zsmul c.symm.toAddEquiv m z).trans
      (hmz.trans c.symm.map_zero.symm))
    rcases Int.natAbs_eq m with h | h
    · exact (congrArg (· • z) h).symm.trans hz
    · exact neg_eq_zero.1 ((neg_zsmul z _).symm.trans ((congrArg (· • z) h).symm.trans hz))
  exact @Equiv.subsingleton _ _ (singularHomologyLinearEquivOfHomotopyEquiv A 2 e).symm.toEquiv hY2

end FurtherTheory.HomologyCylinders

end
