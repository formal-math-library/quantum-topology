/-
The surgery on a twisted small tube is the sum with the two projective planes.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.TwoTubeCut
import Canon.Lemmas.Bordism.GluckCriterion.TwoTubeModels
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.SelfMap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.SummandSwap

/-!
# The two surgeries on a small circle

A sum with `S² × S²` is a surgery on a small circle whose sphere tube lies in the summand.
Replacing the summand off that sphere by the sum of the two projective planes, both being glued
from two tubes, shows that the twisted small tube gives the sum with these planes.

## Main results

* `HandleCalculus.Wall.exists_exchange_twist`: the change of summand.
* `HandleCalculus.Wall.exists_smallTube`: the two surgeries on a small circle.
-/

open Set Function Filter Topology Metric Manifold
open Manifold.CircleSurgery (circleVector norm_circleVector sphereChart toSphere planeConj
  southParam retraction_smul poleMap toPlane)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The orientation of the product of two spheres. -/
private abbrev oS : Manifold.Orientation ((𝓡 2).prod (𝓡 2)) (S2 × S2) :=
  (Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)

/-- The tubes of the product of two spheres, each reflected in its fibre, exchanged: a model for
the opposite orientation. -/
theorem isTwoTubeModel_reflected :
    IsTwoTubeModel Prod.fst (-oS)
      (Prod.map id southParam ∘ Prod.map id planeConj)
      (Prod.map id toSphere ∘ Prod.map id planeConj) := by
  have h : IsTwoTubeModel Prod.fst oS (Prod.map id toSphere) (Prod.map id southParam) :=
    isTwoTubeModel_sphereProduct
  let C : SphereModel → SphereModel := Prod.map id planeConj
  have hC : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ C := fun q =>
    ((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph q.1).prodMap
      (planeConj.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph q.2)
  have hCi : Injective C := injective_id.prodMap planeConj.injective
  have hCC : ∀ q, C (C q) = q := fun q => Prod.ext rfl (by
    show planeConj (planeConj q.2) = q.2
    ext i
    fin_cases i <;> simp [CircleSurgery.planeConj_apply])
  have hCr : range C = univ := Surjective.range_eq fun q => ⟨C q, hCC q⟩
  have hC0 : C '' (univ ×ˢ {0}) = univ ×ˢ {0} := by
    refine subset_antisymm ?_ fun q hq => ⟨C q, ?_, hCC q⟩
    · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨trivial, by simp [C, mem_singleton_iff.1 hq]⟩
    · exact ⟨trivial, by simp [C, mem_singleton_iff.1 hq.2]⟩
  have hpres : ∀ {F : SphereModel → S2 × S2}, IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2))
      ((𝓡 2).prod (𝓡 2)) ∞ F →
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves oS F →
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves (-oS)
        (F ∘ C) := fun hF ho q =>
    Manifold.Orientation.PreservesAt.comp (ho _).neg (BordismB.preservesAt_neg_prodMap_planeConj q)
      ((hF _).contMDiffAt.mdifferentiableAt (by simp))
      ((hC q).contMDiffAt.mdifferentiableAt (by simp))
  exact
    { smooth₁ := fun q => IsLocalDiffeomorphAt.comp _ _ (hC q) (h.smooth₂ _)
      smooth₂ := fun q => IsLocalDiffeomorphAt.comp _ _ (hC q) (h.smooth₁ _)
      injective₁ := h.injective₂.comp hCi
      injective₂ := h.injective₁.comp hCi
      preserves₁ := hpres h.smooth₂ h.preserves₂
      preserves₂ := hpres h.smooth₁ h.preserves₁
      compl₁ := by rw [range_comp, hCr, image_univ, h.compl₂, image_comp, hC0]
      compl₂ := by rw [range_comp, hCr, image_univ, h.compl₁, image_comp, hC0]
      glue := fun s θ t ht => by
        show Prod.map id toSphere (s, planeConj (t⁻¹ • circleVector θ⁻¹)) =
          Prod.map id southParam (s, planeConj (t • circleVector θ))
        have h2 : planeConj (circleVector θ) = circleVector θ⁻¹ := by
          have := CircleSurgery.planeConj_circleVector θ⁻¹
          rwa [inv_inv] at this
        rw [map_smul, map_smul, CircleSurgery.planeConj_circleVector, h2]
        simpa using (h.glue s θ t⁻¹ (inv_pos.2 ht)).symm }

/-- The tube of the removed sphere is the reflected south tube. -/
theorem sphereChart_eq : sphereChart = Prod.map id southParam ∘ Prod.map id planeConj := by
  funext q
  refine Prod.ext rfl ?_
  show CircleSurgery.flipSphere 2 (toSphere q.2) =
    CircleSurgery.flipSphere 2 (toSphere (planeConj (planeConj q.2)))
  congr 2
  ext i
  fin_cases i <;> simp [CircleSurgery.planeConj_apply]

/-- A sphere tube of a summand which is the standard one of a product of two spheres makes a
two-tube model with the opposite one. -/
theorem exists_model_of_sphereChart {S : ClosedFour}
    (e : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2) (q₀ : SphereModel)
    (h₀ : ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      S.orientation (e.symm ∘ sphereChart) q₀) :
    ∃ P₂, IsTwoTubeModel Prod.fst S.orientation (e.symm ∘ sphereChart) P₂ := by
  have := BordismB.connectedSpace_sphereTwo
  have h := isTwoTubeModel_reflected
  rw [← sphereChart_eq] at h
  have he : (-oS).Preserves S.orientation e.symm :=
    Manifold.Orientation.preserves_of_connected e.symm.isLocalDiffeomorph (x₀ := sphereChart q₀)
      (Manifold.Orientation.PreservesAt.of_comp_right (h.preserves₁ q₀) h₀
        (e.symm.contMDiff.mdifferentiableAt (by simp))
        ((h.smooth₁ q₀).contMDiffAt.mdifferentiableAt (by simp)))
  exact ⟨_, h.map e.symm he⟩

/-- The two-tube models for the product and for the twist have the same complement of the first
core, by a map which undoes the twist. -/
theorem exists_summandIso {S S' : ClosedFour} {P P₂ : SphereModel → S.carrier}
    {Q Q₂ : SphereModel → S'.carrier} (hS : IsTwoTubeModel Prod.fst S.orientation P P₂)
    (hS' : IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) S'.orientation Q Q₂) :
    ∃ g, IsSummandIso S S' (sphereCore P) (sphereCore Q) g ∧
      ∀ (s : S2) (θ : Circle) (t : ℝ), 0 < t →
        g (P ((BordismB.gluckTwist (s, θ)).1, t • circleVector θ)) =
          Q (s, t • circleVector θ) := by
  have : Nonempty SphereModel := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  have hset : {q : SphereModel | q.2 = 0} = univ ×ˢ {0} := by ext; simp
  have hK : (range P₂)ᶜ = sphereCore P := by rw [hS.compl₂, sphereCore, hset]
  have hK' : (range Q₂)ᶜ = sphereCore Q := by rw [hS'.compl₂, sphereCore, hset]
  set g : S.carrier → S'.carrier := fun y => Q₂ (invFun P₂ y)
  have hg : ∀ q, g (P₂ q) = Q₂ q := fun q => congrArg Q₂ (leftInverse_invFun hS.injective₂ q)
  have hmem : ∀ y, y ∉ sphereCore P → y ∈ range P₂ := fun y hy => by
    by_contra h
    exact hy (hK.subset h)
  have hclosed : ∀ {U : ClosedFour} {F : SphereModel → U.carrier},
      IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F → IsClosed (sphereCore F) := fun hF => by
    rw [sphereCore, hset]
    exact ((isCompact_univ.prod isCompact_singleton).image hF.contMDiff.continuous).isClosed
  have hev : g ∘ P₂ = Q₂ := funext hg
  refine ⟨g, ⟨hclosed hS.smooth₁, hclosed hS'.smooth₁, fun y hy => ?_, fun y hy => ?_,
    fun y hy y' hy' e => ?_, ?_⟩, fun s θ t ht => ?_⟩
  · obtain ⟨q, rfl⟩ := hmem y hy
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (hS.smooth₂ q)
      (by rw [hev]; exact hS'.smooth₂ q)
  · obtain ⟨q, rfl⟩ := hmem y hy
    have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (hS.smooth₂ q)
      (show IsLocalDiffeomorphAt _ (𝓡∂ 4) ∞ (g ∘ P₂) q by rw [hev]; exact hS'.smooth₂ q)
    exact Manifold.Orientation.PreservesAt.of_comp_right (hS.preserves₂ q)
      (by rw [hev]; exact hS'.preserves₂ q) (h2.contMDiffAt.mdifferentiableAt (by simp))
      ((hS.smooth₂ q).contMDiffAt.mdifferentiableAt (by simp))
  · obtain ⟨q, rfl⟩ := hmem y hy
    obtain ⟨q', rfl⟩ := hmem y' hy'
    rw [hg, hg] at e
    rw [hS'.injective₂ e]
  · refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨q, rfl⟩ := hmem y hy
      rw [hg, ← hK']
      exact fun h => h ⟨q, rfl⟩
    · rw [← hK', compl_compl] at hy
      obtain ⟨q, rfl⟩ := hy
      exact ⟨P₂ q, fun h => hK.symm.subset h ⟨q, rfl⟩, hg q⟩
  · rw [← hS.glue _ θ t ht, hg]
    exact hS'.glue s θ t ht

/-- The turn commutes with the radial retraction. -/
theorem retraction_axialTwist (θ : Circle) {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) :
    Schoenflies.sphereRetraction 2 (axialTwist θ a) =
      (BordismB.gluckTwist (Schoenflies.sphereRetraction 2 a, θ)).1 := by
  have hn : ‖axialTwist θ a‖ = ‖a‖ := by
    rw [axialTwist_apply, BordismB.norm_axialRotation]
  refine Subtype.ext ?_
  show ((Schoenflies.sphereRetraction 2 (axialTwist θ a) : S2) : EuclideanSpace ℝ (Fin 3)) =
    BordismB.axialRotation θ (Schoenflies.sphereRetraction 2 a : S2)
  rw [Schoenflies.coe_sphereRetraction (norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 ha)),
    Schoenflies.coe_sphereRetraction ha, hn, ← axialTwist_apply, map_smul]

/-- A compact set off the core of a sphere tube is missed by a thinner one. -/
theorem exists_thin_disjoint {S : ClosedFour} {P : SphereModel → S.carrier}
    (hP : Continuous P) {C : Set S.carrier} (hC : IsCompact C) (hd : Disjoint C (sphereCore P)) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : SphereModel, ‖q.2‖ < r → P q ∉ C := by
  obtain ⟨u, w, -, hw, hu, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := S2))
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 2))))
    (hC.isClosed.isOpen_compl.preimage hP)
    (fun q hq h => disjoint_left.1 hd h ⟨q, mem_singleton_iff.1 hq.2, rfl⟩)
  obtain ⟨r, hr, hrw⟩ := Metric.mem_nhds_iff.1 (hw.mem_nhds (hw0 (mem_singleton _)))
  exact ⟨r, hr, fun q hq => huw (mk_mem_prod (hu (mem_univ _))
    (hrw (mem_ball_zero_iff.2 hq)))⟩

variable {Z W : ClosedFour} {T : CircleModel → Z.carrier} {h : Z.carrier → W.carrier}

/-- **The change of summand.**  An exchange whose sphere tube lies in a summand glued from two
tubes by the identity gives one along a twisted thinner circle tube, into the sum with a manifold
glued by the twist. -/
theorem exists_exchange_twist {S S' : ClosedFour} {P P₂ : SphereModel → S.carrier}
    {Q Q₂ : SphereModel → S'.carrier} (hS : IsTwoTubeModel Prod.fst S.orientation P P₂)
    (hS' : IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) S'.orientation Q Q₂)
    {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))} {i₁ : R4 → Z.carrier}
    {i₂ : R4 → S.carrier} {j₁ : Z.carrier → W.carrier} {j₂ : S.carrier → W.carrier}
    (hd : BordismB.IsSumData o S Z W i₁ i₂ j₁ j₂) (hi : i₂ 0 ∉ sphereCore P)
    (e : IsExchange Z W T (j₂ ∘ P) h) :
    ∃ (W' : ClosedFour) (r : ℝ) (F' : SphereModel → W'.carrier) (h' : Z.carrier → W'.carrier),
      BordismB.IsInteriorSum S' Z W' ∧ 0 < r ∧
      IsExchange Z W' (linearTube (thinCircle r T) axialTwist) F' h' := by
  obtain ⟨g, hg, hgP⟩ := exists_summandIso hS hS'
  obtain ⟨W', a, b, j₁', j₂', Θ, C, hd', hb0, hC, hCK, hiC, hΘd, hΘi, hΘim, hΘg⟩ :=
    exists_summandSwap hd hg hi
  obtain ⟨r, hr, hrC⟩ :=
    exists_thin_disjoint (IsLocalDiffeomorph.contMDiff hS.smooth₁).continuous hC hCK
  have hQ : IsSphereTube S' Q := ⟨hS'.smooth₁, hS'.injective₁, hS'.preserves₁⟩
  have hcentre : ∀ q, thinSphere r Q q ≠ b 0 := fun q hq => by
    have hz : b 0 ∉ sphereCore Q := hb0 ▸ hg.image_eq.subset ⟨_, hi, rfl⟩
    obtain ⟨s, v⟩ := q
    rcases eq_or_ne v 0 with rfl | hv
    · exact hz ⟨_, squash_zero r, hq⟩
    · obtain ⟨θ, hθ⟩ := BordismB.exists_smul_circleVector
        (mt (squash_eq_zero_iff hr).1 hv)
      have h1 := hgP s θ ‖squash r v‖ (norm_pos_iff.2 (mt (squash_eq_zero_iff hr).1 hv))
      rw [← hθ] at h1
      have hmem : P ((BordismB.gluckTwist (s, θ)).1, squash r v) ∉ sphereCore P := fun hc =>
        mt (squash_eq_zero_iff hr).1 hv ((hS.injective₁.mem_set_image
          (s := {q : SphereModel | q.2 = 0})).1 hc)
      have h2 : g (P ((BordismB.gluckTwist (s, θ)).1, squash r v)) = g (i₂ 0) := by
        rw [h1, ← hb0]
        exact hq
      have h3 : P ((BordismB.gluckTwist (s, θ)).1, squash r v) = i₂ 0 := hg.injOn hmem hi h2
      refine hrC ((BordismB.gluckTwist (s, θ)).1, squash r v) (norm_squash_lt hr v) ?_
      rw [h3]
      exact hiC
  have hF' : IsSphereTube W' (j₂' ∘ thinSphere r Q) := by
    have ht := hQ.thin hr
    have hl : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₂' (thinSphere r Q q) := fun q =>
      hd'.smooth₂ ⟨_, hcentre q⟩
    exact ⟨fun q => IsLocalDiffeomorphAt.comp _ _ (ht.isLocalDiffeomorph q) (hl q),
      fun q q' e => ht.injective (hd'.injOn₂ (hcentre q) (hcentre q') e),
      fun q => Manifold.Orientation.PreservesAt.comp (hd'.preserves₂ _ (hcentre q))
        (ht.preserves q) ((hl q).contMDiffAt.mdifferentiableAt (by simp))
        (ht.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))⟩
  have hT : circleCore (linearTube (thinCircle r T) axialTwist) = circleCore T := by
    rw [circleCore_twist, circleCore_thinCircle T hr]
  have hF : sphereCore (j₂' ∘ thinSphere r Q) = j₂' '' sphereCore Q := by
    rw [← sphereCore_thinSphere Q hr, sphereCore, sphereCore, image_comp]
  have hcoreW : sphereCore (j₂ ∘ P) = j₂ '' sphereCore P := by
    rw [sphereCore, sphereCore, image_comp]
  have hmaps : ∀ z ∉ circleCore T, h z ∉ j₂ '' sphereCore P := fun z hz => by
    rw [← hcoreW]
    exact e.apply_notMem hz
  refine ⟨W', r, _, Θ ∘ h, hd'.isInteriorSum, hr, (e.circleTube.thin hr).twist, hF',
    fun z hz => ?_, fun z hz => ?_, ?_, ?_, fun x hx θ => ?_⟩
  · rw [hT] at hz
    exact IsLocalDiffeomorphAt.comp _ _ (e.isLocalDiffeomorphAt z hz) (hΘd _ (hmaps z hz)).1
  · rw [hT] at hz
    exact Manifold.Orientation.PreservesAt.comp (hΘd _ (hmaps z hz)).2 (e.preservesAt z hz)
      ((hΘd _ (hmaps z hz)).1.contMDiffAt.mdifferentiableAt (by simp))
      ((e.isLocalDiffeomorphAt z hz).contMDiffAt.mdifferentiableAt (by simp))
  · rw [hT]
    exact fun z hz z' hz' he => e.injOn hz hz' (hΘi (hmaps z hz) (hmaps z' hz') he)
  · rw [hT, hF, image_comp, e.image_eq, hcoreW, hΘim]
  · have hy : squash r x ≠ 0 := mt (squash_eq_zero_iff hr).1 hx
    have hRy : axialTwist θ (squash r x) ≠ 0 := by
      rw [← norm_ne_zero_iff, axialTwist_apply, BordismB.norm_axialRotation]
      exact norm_ne_zero_iff.2 hy
    show Θ (h (T (squash r (axialTwist θ x), θ))) =
      j₂' (Q (_, squash r (‖x‖ • circleVector θ)))
    have hn : ‖axialTwist θ (squash r x)‖ = ‖squash r x‖ := by
      rw [axialTwist_apply, BordismB.norm_axialRotation]
    have hv : squash r (‖x‖ • circleVector θ) = ‖squash r x‖ • circleVector θ := by
      have : ‖‖x‖ • circleVector θ‖ = ‖x‖ := by
        rw [norm_smul, norm_norm, norm_circleVector, mul_one]
      rw [squash, this, smul_smul, norm_squash hr]
    have hret : Schoenflies.sphereRetraction 2 (squash r x) = Schoenflies.sphereRetraction 2 x :=
      retraction_smul (squashFactor_pos hr x) hx
    have hlt : ‖‖squash r x‖ • circleVector θ‖ < r := by
      rw [norm_smul, norm_norm, norm_circleVector, mul_one]
      exact norm_squash_lt hr x
    let q : SphereModel :=
      ((BordismB.gluckTwist (Schoenflies.sphereRetraction 2 x, θ)).1,
        ‖squash r x‖ • circleVector θ)
    have hq2 : q.2 ≠ 0 := smul_ne_zero (norm_ne_zero_iff.2 hy)
      (by rw [← norm_ne_zero_iff, norm_circleVector]; exact one_ne_zero)
    have hqK : P q ∉ sphereCore P := fun hc =>
      hq2 ((hS.injective₁.mem_set_image (s := {q : SphereModel | q.2 = 0})).1 hc)
    have hqC : P q ∉ C := hrC q hlt
    rw [squash_axialTwist, e.map_tube _ hRy θ, retraction_axialTwist θ hy, hn, hret]
    show Θ (j₂ (P q)) = _
    rw [hΘg (P q) hqC hqK, hv]
    exact congrArg j₂' (hgP _ θ _ (norm_pos_iff.2 hy))

/-- **The two surgeries on a small circle**, which lies in a ball: one tube gives the sum with
`S² × S²`, its twist the sum with the two projective planes. -/
theorem exists_smallTube_ball (hs : BordismB.IsSphereProductSum Z W)
    {S' : ClosedFour} {Q Q₂ : SphereModel → S'.carrier}
    (hS' : IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) S'.orientation Q Q₂) :
    ∃ (T : CircleModel → Z.carrier) (F : SphereModel → W.carrier) (h : Z.carrier → W.carrier)
      (W' : ClosedFour) (F' : SphereModel → W'.carrier) (h' : Z.carrier → W'.carrier)
      (i : R4 → Z.carrier), IsExchange Z W T F h ∧ BordismB.IsInteriorSum S' Z W' ∧
      IsExchange Z W' (linearTube T axialTwist) F' h' ∧ Z.IsBall i ∧
      ∀ θ, T (0, θ) ∈ range i := by
  obtain ⟨S, ψ, -, hs⟩ := hs
  obtain ⟨b₁, b₂, c₁, c₂, hb⟩ := hs.exists_euclidean
  obtain ⟨T, F, h, hT, hF, hloc, hinj, him, htube, -, -, o, i₁, i₂, j₁, j₂, e, hd, hpole, hFP, -,
    -, -, hTb⟩ := hb.exists_surgeryMap_supported ψ
  obtain rfl : F = j₂ ∘ (e.symm ∘ sphereChart) := funext hFP
  have ex : IsExchange Z W T (j₂ ∘ (e.symm ∘ sphereChart)) h :=
    ⟨⟨hT.1, hT.2.1, hT.2.2⟩, ⟨hF.1, hF.2.1, hF.2.2⟩, fun z hz => (hloc z hz).1,
      fun z hz => (hloc z hz).2, hinj, him, htube⟩
  let q₀ : SphereModel := (⟨EuclideanSpace.single 1 1, by simp⟩, 0)
  have hq₀ : e.symm (sphereChart q₀) ≠ i₂ 0 := fun he => by
    have h1 := congrArg (fun y => ((e y).1 : EuclideanSpace ℝ (Fin 3)) 0) he
    simp only [e.apply_symm_apply, hpole, CircleSurgery.poleMap_zero.1] at h1
    simp [q₀, sphereChart] at h1
  have hj : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₂ (e.symm (sphereChart q₀)) :=
    hd.smooth₂ ⟨_, hq₀⟩
  have hP : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ (e.symm ∘ sphereChart) := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (CircleSurgery.isLocalDiffeomorph_sphereChart q)
      (e.symm.isLocalDiffeomorph _)
  obtain ⟨P₂, hS⟩ := exists_model_of_sphereChart e q₀
    (Manifold.Orientation.PreservesAt.of_comp_left (hd.preserves₂ _ hq₀) (hF.2.2 q₀)
      (hj.contMDiffAt.mdifferentiableAt (by simp))
      ((hP q₀).contMDiffAt.mdifferentiableAt (by simp)))
  have hi : i₂ 0 ∉ sphereCore (e.symm ∘ sphereChart) := by
    rintro ⟨⟨s, v⟩, rfl : v = 0, he⟩
    have h1 : sphereChart (s, 0) = poleMap 0 := by
      rw [← hpole, ← he]
      exact (e.apply_symm_apply _).symm
    have h2 := congrArg (fun y : S2 × S2 => (y.2 : EuclideanSpace ℝ (Fin 3)) 2) h1
    have h3 : ((poleMap 0).2 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      have h0 := CircleSurgery.toSphere_toPlane (v := (poleMap 0).2)
        (CircleSurgery.modelMap_mem (z := 0) (CircleSurgery.axisCoord_ne_zero (by simp))).1
      rw [CircleSurgery.poleMap_zero.2] at h0
      rw [← h0, CircleSurgery.coe_toSphere]
      simp
    rw [h3] at h2
    exact (CircleSurgery.range_sphereChart.subset ⟨(s, 0), rfl⟩ :
      sphereChart (s, 0) ∈ _) h2
  obtain ⟨W', r, F', h', hW', hr, e'⟩ := exists_exchange_twist hS hS' hd hi ex
  exact ⟨_, _, _, W', F', h', b₁, ex.thin hr, hW', e', hb.isBall, fun θ => by
    rw [thinCircle, squash_zero]
    exact image_subset_range _ _ (hTb θ)⟩

/-- **The two surgeries on a small circle**: one tube gives the sum with `S² × S²`, its twist the
sum with the two projective planes. -/
theorem exists_smallTube (hs : BordismB.IsSphereProductSum Z W)
    {S' : ClosedFour} {Q Q₂ : SphereModel → S'.carrier}
    (hS' : IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) S'.orientation Q Q₂) :
    ∃ (T : CircleModel → Z.carrier) (F : SphereModel → W.carrier) (h : Z.carrier → W.carrier)
      (W' : ClosedFour) (F' : SphereModel → W'.carrier) (h' : Z.carrier → W'.carrier),
      IsExchange Z W T F h ∧ BordismB.IsInteriorSum S' Z W' ∧
      IsExchange Z W' (linearTube T axialTwist) F' h' :=
  let ⟨T, F, h, W', F', h', _, e, hW', e', _⟩ := exists_smallTube_ball hs hS'
  ⟨T, F, h, W', F', h', e, hW', e'⟩

end HandleCalculus.Wall
