/-
Sutured pieces in an open submanifold and their copies in the manifold.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Descent
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.TautImage
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Pieces in an open submanifold

A piece in an open submanifold `W` and a piece of the manifold are copies of each other when the
side of the second is the image of the side of the first and their heights and signs agree near
it.  Spheres bound balls and discs retreat in `W` as they do in its image, a piece inside `W` has
a copy in `W`, and tautness, sutures on the edge, sheets, reaching rims and children carry over to
copies.

## Main definitions

* `FloerLinks.Detection.restrictOpens`: the piece in an open submanifold that holds its side.
* `FloerLinks.Detection.IsOpensCopy`

## Main results

* `FloerLinks.Detection.IsOpensCopy.exists_sheet`
* `FloerLinks.Detection.IsOpensCopy.exists_child`
-/

noncomputable section

open Set Metric Filter Function Topology TopologicalSpace Canon
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {W : Opens M}

/-- The differential of the inclusion of an open submanifold is onto. -/
theorem surjective_mfderiv_val (x : W) :
    Surjective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → M) x) :=
  ((W.isLocalDiffeomorph_val (I := 𝓡 3) (n := ∞) x).mfderivToContinuousLinearEquiv
    (by simp)).surjective

/-- The differential of a map in an open submanifold that agrees near a point with a map of the
manifold is the composed one. -/
theorem mfderiv_eq_comp_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F}
    {f : W → F} {x : W} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ g)
    (he : f =ᶠ[𝓝 x] g ∘ Subtype.val) :
    mfderiv (𝓡 3) 𝓘(ℝ, F) f x =
      (mfderiv (𝓡 3) 𝓘(ℝ, F) g x).comp (mfderiv (𝓡 3) (𝓡 3) Subtype.val x) := by
  rw [he.mfderiv_eq]
  exact mfderiv_comp x ((hg _).mdifferentiableAt (by simp))
    (((contMDiff_subtype_val (n := (∞ : ℕ∞ω))) x).mdifferentiableAt (by simp))

/-- A map of the manifold is a submersion at a point where one agreeing with it in an open
submanifold is, and conversely. -/
theorem surjective_mfderiv_val_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : M → F} {f : W → F} {x : W} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ g)
    (he : f =ᶠ[𝓝 x] g ∘ Subtype.val) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F) f x) ↔ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F) g x) := by
  rw [mfderiv_eq_comp_val hg he]
  exact ⟨fun h => Surjective.of_comp h, fun h => h.comp (surjective_mfderiv_val x)⟩

/-- A function of the manifold is regular at a point where one agreeing with it in an open
submanifold is, and conversely. -/
theorem mfderiv_val_ne_zero_iff {g : M → ℝ} {f : W → ℝ} {x : W}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (he : f =ᶠ[𝓝 x] g ∘ Subtype.val) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0 ↔ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 := by
  rw [mfderiv_eq_comp_val hg he]
  refine not_congr ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => by
    rw [h]; exact ContinuousLinearMap.zero_comp _⟩
  obtain ⟨w, rfl⟩ := surjective_mfderiv_val x v
  exact DFunLike.congr_fun h w

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The image of a component under the inclusion is the component of the image. -/
theorem image_val_connectedComponentIn {s : Set W} {x : W} (hx : x ∈ s) :
    Subtype.val '' connectedComponentIn s x =
      connectedComponentIn (Subtype.val '' s) (x : M) := by
  refine (continuous_subtype_val.continuousOn.image_connectedComponentIn_subset hx).antisymm
    fun y hy => ?_
  have hsub : connectedComponentIn (Subtype.val '' s) (x : M) ⊆ (W : Set M) := fun z hz => by
    obtain ⟨w, -, rfl⟩ := connectedComponentIn_subset _ _ hz
    exact w.2
  have hpre : IsPreconnected ((Subtype.val : W → M) ⁻¹'
      connectedComponentIn (Subtype.val '' s) (x : M)) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    exact (image_preimage_eq_of_subset (f := (Subtype.val : W → M))
      (hsub.trans Subtype.range_coe.ge)).symm ▸ isPreconnected_connectedComponentIn
  refine ⟨⟨y, hsub hy⟩, hpre.subset_connectedComponentIn
    (mem_connectedComponentIn (mem_image_of_mem _ hx)) (fun z hz => ?_) hy, rfl⟩
  obtain ⟨w, hw, hwz⟩ := connectedComponentIn_subset _ _ hz
  rwa [← Subtype.ext hwz]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Discs retreat in an open submanifold as they do in its image. -/
theorem discsRetreat_preimage_opens {S : Set M}
    (h : Chartwise.DiscsRetreat (W : Set M) S) (hS : S ⊆ W) :
    Chartwise.DiscsRetreat (univ : Set W) (Subtype.val ⁻¹' S) := fun f hf _ hfS => by
  obtain ⟨g, hg, hgS, he⟩ := h (fun z => (f z : M)) (continuous_subtype_val.comp_continuousOn hf)
    (fun z _ => (f z).2) fun z hz => hfS hz
  refine ⟨fun z => ⟨g (Chartwise.discRetraction z),
    hS (hgS (Chartwise.discRetraction_mem z))⟩, ?_, fun z _ => hgS (Chartwise.discRetraction_mem z),
    fun z hz => Subtype.ext ?_⟩
  · exact ((hg.comp_continuous Chartwise.continuous_discRetraction
      Chartwise.discRetraction_mem).subtype_mk _).continuousOn
  · show g (Chartwise.discRetraction z) = f z
    rw [Chartwise.discRetraction_of_mem (sphere_subset_closedBall hz)]
    exact he hz

/-- Spheres bound balls in a manifold if they do in its image as an open submanifold. -/
theorem spheresBoundBalls_univ_opens [Nonempty W]
    (h : Chartwise.SpheresBoundBalls (W : Set M)) :
    Chartwise.SpheresBoundBalls (univ : Set W) := by
  intro U f hU hf hreg _ ⟨q⟩
  let e := W.openPartialHomeomorphSubtypeCoe ‹_›
  have he : ∀ x : W, e x = (x : M) := fun _ => rfl
  have hes : ∀ x : W, e.symm (x : M) = x := fun x => e.left_inv (mem_univ x)
  have het : e.target = (W : Set M) := W.openPartialHomeomorphSubtypeCoe_target _
  have hsym : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm W := fun y hy => by
    refine (contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : W)).1 ?_).contMDiffWithinAt
    simp only [hes]
    exact contMDiffAt_id
  have hU' : IsOpen (Subtype.val '' U : Set M) := W.isOpen.isOpenMap_subtype_val U hU
  have hzero : {y | y ∈ Subtype.val '' U ∧ f (e.symm y) = 0} =
      Subtype.val '' {x | x ∈ U ∧ f x = 0} := Set.ext fun y => by
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, by rwa [hes] at hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hx, by rwa [hes]⟩
  have hf' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f ∘ e.symm) (Subtype.val '' U) := by
    refine hf.comp (hsym.mono ?_) ?_
    · rintro _ ⟨x, -, rfl⟩
      exact x.2
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_preimage, hes]
      exact hx
  have hreg' : ∀ y ∈ Subtype.val '' U, (f ∘ e.symm) y = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ e.symm) y ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩ h0
    rw [comp_apply, hes] at h0
    intro hz
    refine hreg x hx h0 ?_
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ e.symm) (x : M) :=
      (hf'.contMDiffAt (hU'.mem_nhds (mem_image_of_mem _ hx))).mdifferentiableAt (by simp)
    rw [show f = (f ∘ e.symm) ∘ Subtype.val from funext fun z => (congrArg f (hes z)).symm,
      mfderiv_comp x h1 ((contMDiff_subtype_val (n := (∞ : ℕ∞ω)) x).mdifferentiableAt (by simp)),
      hz]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨Φ, hΦ, hΦ', hΦt, hΦS, hΦB⟩ := h _ (f ∘ e.symm) hU' hf' hreg'
    (by rintro _ ⟨⟨x, -, rfl⟩, -⟩; exact x.2)
    ⟨(Homeomorph.setCongr hzero).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans q)⟩
  -- shrink the chart into the submanifold
  set V : Set (EuclideanSpace ℝ (Fin 3)) := Φ.target ∩ Φ.symm ⁻¹' (W : Set M)
  have hV : IsOpen V := Φ.isOpen_inter_preimage_symm W.isOpen
  have hKV : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ V := fun v hv =>
    ⟨hΦt ▸ mem_univ v, hΦB (mem_image_of_mem _ hv)⟩
  obtain ⟨χ, hχ, hχi, hχV, hχ1, hχd⟩ := exists_starShrink (isCompact_closedBall 0 1)
    ((convex_closedBall _ 1).starConvex (mem_closedBall_self zero_le_one))
    (mem_closedBall_self zero_le_one) hV hKV
  have hχb : ∀ v, Bijective (mfderiv (𝓡 3) (𝓡 3) χ v) := fun v => by
    obtain ⟨L, hL, hdet⟩ := hχd v
    rw [mfderiv_eq_fderiv, hL.fderiv]
    exact (L.toLinearMap.equivOfDetNeZero hdet.ne').bijective
  let T := (hχi.injOn (s := univ)).toPartialEquiv χ univ
  let Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict T hχ.continuous.continuousOn
    ((isOpenMap_iff_nhds_le.2 fun v => by
      obtain ⟨L, hL, hdet⟩ := hχd v
      exact (hχ.contDiffAt.hasStrictFDerivAt' hL (by simp)).map_nhds_eq_of_equiv
        (f' := (L.toLinearMap.equivOfDetNeZero hdet.ne').toContinuousLinearEquiv) |>.ge).domRestrict
      isOpen_univ) isOpen_univ
  have hΘ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Θ.symm Θ.target := by
    rintro _ ⟨v, -, rfl⟩
    exact ((contMDiffAt_invFunOn_of_immersion rfl isOpen_univ (hχi.injOn (s := univ))
      hχ.contMDiff.contMDiffOn (mem_univ v) (hχb v).1
      BoundarylessManifold.isInteriorPoint
        BoundarylessManifold.isInteriorPoint).1).contMDiffWithinAt
  let C := ((Θ.trans Φ.symm).trans e.symm).symm
  have hC : ∀ v, C.symm v = e.symm (Φ.symm (χ v)) := fun _ => rfl
  have hCK : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      C.symm v = e.symm (Φ.symm v) := fun v hv => by rw [hC, hχ1 v hv]
  refine ⟨C, ?_, ?_, ?_, ?_, subset_univ _⟩
  · refine ContMDiffOn.congr (f := Θ.symm ∘ Φ ∘ Subtype.val) (hΘ'.comp ?_ fun y hy => hy.2.2)
      fun _ _ => rfl
    exact hΦ.comp contMDiff_subtype_val.contMDiffOn fun y hy => hy.2.1
  · exact (hsym.comp (hΦ'.comp hχ.contMDiff.contMDiffOn fun v _ => (hχV v).1)
      fun v _ => (hχV v).2).mono (subset_univ _)
  · exact eq_univ_of_forall fun v => ⟨⟨mem_univ v, (hχV v).1⟩, het.ge (hχV v).2⟩
  · rw [image_congr fun v hv => hCK v (sphere_subset_closedBall hv),
      ← image_image (e.symm) (Φ.symm), ← hΦS]
    show {x | x ∈ U ∧ f x = 0} = e.symm '' {y | y ∈ Subtype.val '' U ∧ f (e.symm y) = 0}
    simp only [hzero, image_image, hes, image_id']

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

section Piece

open Canon.Sutured Canon.Sutured.Piece

variable {Q : Piece M}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The piece in an open submanifold that holds its side. -/
def restrictOpens (Q : Piece M) (hQ : Q.side ⊆ W) : Piece W where
  height := Q.height ∘ Subtype.val
  sign := Q.sign ∘ Subtype.val
  filled := Subtype.val ⁻¹' Q.filled
  isCompactSide :=
    { contMDiff := Q.isCompactSide.contMDiff.comp contMDiff_subtype_val
      regular := fun x hx => (mfderiv_val_ne_zero_iff Q.isCompactSide.contMDiff .rfl).2
        (Q.isCompactSide.regular x hx)
      isCompact := IsInducing.subtypeVal.isCompact_preimage'
        Q.isCompactSide.isCompact (hQ.trans Subtype.range_coe.ge) }
  contMDiff_sign := Q.contMDiff_sign.comp contMDiff_subtype_val
  transverse x hx hs := (surjective_mfderiv_val_iff (g := fun y => (Q.height y, Q.sign y))
    (Q.isCompactSide.contMDiff.prodMk_space Q.contMDiff_sign) .rfl).2 (Q.transverse x hx hs)
  isConnected := by
    have h : IsConnected (Subtype.val '' (Subtype.val ⁻¹' Q.side : Set W)) := by
      refine (image_preimage_eq_of_subset (f := (Subtype.val : W → M))
        (hQ.trans Subtype.range_coe.ge)).symm ▸ Q.isConnected
    exact ⟨h.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 h.isPreconnected⟩
  filled_subset x hx := Q.filled_subset hx
  filled_components x hx y hy := Q.filled_components x hx
    (continuous_subtype_val.continuousOn.mapsTo_connectedComponentIn
      (Q.filled_subset hx) hy |> connectedComponentIn_mono _ (image_preimage_subset _ _))

/-- The pieces are copies: the side of the one of the manifold is the image of the side of the one
in the open submanifold, near which heights and signs agree, and neither fills a suture. -/
structure IsOpensCopy (P : Piece W) (Q : Piece M) : Prop where
  side_eq : Q.side = Subtype.val '' P.side
  height_eq : ∀ x ∈ P.side, P.height =ᶠ[𝓝 x] Q.height ∘ Subtype.val
  sign_eq : ∀ x ∈ P.side, P.sign =ᶠ[𝓝 x] Q.sign ∘ Subtype.val
  filled_left : P.filled = ∅
  filled_right : Q.filled = ∅

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A piece inside an open submanifold is a copy of its restriction. -/
theorem isOpensCopy_restrictOpens (hQ : Q.side ⊆ W) (hf : Q.filled = ∅) :
    IsOpensCopy (restrictOpens Q hQ) Q where
  side_eq := (image_preimage_eq_of_subset (hQ.trans Subtype.range_coe.ge)).symm
  height_eq _ _ := .rfl
  sign_eq _ _ := .rfl
  filled_left := by simp [restrictOpens, hf]
  filled_right := hf

namespace IsOpensCopy

variable {P : Piece W} (h : IsOpensCopy P Q) {φ : W → ℂ} {φ' : M → ℂ}
include h

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The edge of a copy is the image of the edge. -/
theorem edge_eq : Q.edge = Subtype.val '' P.edge := by
  refine Set.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h.side_eq.le (show y ∈ Q.side from (Eq.ge hy : (0 : ℝ) ≤ Q.height y))
    exact ⟨x, ((h.height_eq x hx).eq_of_nhds.trans hy : P.height x = 0), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (h.height_eq x (Eq.ge hx : (0 : ℝ) ≤ P.height x)).eq_of_nhds.symm.trans hx

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The sign of a copy is that of the piece on the edge. -/
theorem sign_eq_of_mem_edge {x : W} (hx : x ∈ P.edge) : Q.sign x = P.sign x :=
  (h.sign_eq x (Eq.ge hx : (0 : ℝ) ≤ P.height x)).eq_of_nhds.symm

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The sutures of a copy are the image of the sutures. -/
theorem sutures_eq : Q.sutures = Subtype.val '' P.sutures := by
  refine Set.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h.edge_eq.le hy.1
    exact ⟨x, ⟨hx, (h.sign_eq_of_mem_edge hx).symm.trans hy.2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h.edge_eq.ge (mem_image_of_mem _ hx.1), (h.sign_eq_of_mem_edge hx.1).trans hx.2⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Sutures on every component of the edge carry over. -/
theorem hasEdgeSutures (hE : P.HasEdgeSutures) : Q.HasEdgeSutures := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := h.edge_eq.le hy
  rw [h.edge_eq, ← image_val_connectedComponentIn hx, h.sutures_eq,
    ← image_inter Subtype.val_injective]
  exact (hE x hx).image _

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Sutures on every component of the edge of a copy come from the piece. -/
theorem hasEdgeSutures_left (hE : Q.HasEdgeSutures) : P.HasEdgeSutures := fun x hx => by
  have h' := hE x (h.edge_eq.ge (mem_image_of_mem _ hx))
  rw [h.edge_eq, ← image_val_connectedComponentIn hx, h.sutures_eq,
    ← image_inter Subtype.val_injective] at h'
  exact h'.of_image

/-- Tautness of a copy gives that of the piece. -/
theorem isTaut_left [SigmaCompactSpace M] [Nonempty W] (hQ : Q.IsTaut) : P.IsTaut := by
  let e := W.openPartialHomeomorphSubtypeCoe ‹_›
  have hes : ∀ x : W, e.symm (x : M) = x := fun x => e.left_inv (mem_univ x)
  have hsym : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm W := fun y hy => by
    refine (contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : W)).1 ?_).contMDiffWithinAt
    simp only [hes]
    exact contMDiffAt_id
  refine hQ.image (ι := e.symm) W.isOpen (h.side_eq.trans_subset (by
    rintro _ ⟨x, -, rfl⟩
    exact x.2)) ?_ hsym (fun y hy => ?_) ?_ fun y hy => ?_
  · rw [show (W : Set M).domRestrict e.symm = id from funext fun x => hes x]
    exact IsOpenEmbedding.id
  · have hd : (mfderiv (𝓡 3) (𝓡 3) e.symm y).comp
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → M) ⟨y, hy⟩) = ContinuousLinearMap.id ℝ _ := by
      rw [← mfderiv_comp (⟨y, hy⟩ : W) ((hsym.contMDiffAt (W.isOpen.mem_nhds hy)).mdifferentiableAt
          (by simp)) ((contMDiff_subtype_val (n := (∞ : ℕ∞ω)) _).mdifferentiableAt (by simp)),
        show e.symm ∘ Subtype.val = id from funext hes, mfderiv_id]
    have hb := ((W.isLocalDiffeomorph_val (I := 𝓡 3) (n := ∞) ⟨y, hy⟩
      ).mfderivToContinuousLinearEquiv (by simp)).bijective
    exact (Bijective.of_comp_iff _ hb).1 (by
      have := congrArg (fun L : _ →L[ℝ] _ => Bijective L) hd
      exact this.mpr bijective_id)
  · rw [h.side_eq, image_image]
    simp [hes]
  · obtain ⟨x, hx, rfl⟩ := h.edge_eq.le hy
    rw [hes, h.sign_eq_of_mem_edge hx]
    exact ⟨.rfl, .rfl⟩

/-- Tautness carries over. -/
theorem isTaut [SigmaCompactSpace W] (hP : P.IsTaut) : Q.IsTaut :=
  hP.image isOpen_univ (subset_univ _)
    (W.isOpen.isOpenEmbedding_subtypeVal.comp
      (Homeomorph.Set.univ W).isOpenEmbedding)
    contMDiff_subtype_val.contMDiffOn
    (fun y _ => ManifoldOrientation.bijective_differential_val (I := 𝓡 3) W y)
    h.side_eq fun x hx => by rw [h.sign_eq_of_mem_edge hx]; exact ⟨.rfl, .rfl⟩

/-- A sheet of the piece has a copy, the same near the side. -/
theorem exists_sheet [SigmaCompactSpace M] (hφ : P.IsSheet φ) :
    ∃ φ' : M → ℂ, Q.IsSheet φ' ∧ ∀ x ∈ P.side, φ =ᶠ[𝓝 x] φ' ∘ Subtype.val := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have hQW : Q.side ⊆ (W : Set M) := h.side_eq.trans_subset (by
    rintro _ ⟨x, -, rfl⟩
    exact x.2)
  obtain ⟨O, hO, hQO, hOW, -⟩ :=
    exists_open_between_and_isCompact_closure Q.isCompact_side W.isOpen hQW
  obtain ⟨V, hV, hQV, hVO, -⟩ :=
    exists_open_between_and_isCompact_closure Q.isCompact_side hO hQO
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    hO.isClosed_compl isClosed_closure
    (disjoint_left.2 fun x hx hxV => hx (hVO hxV))
  let ψ : M → ℂ := fun y => if hy : y ∈ W then ρ y • (φ ⟨y, hy⟩ + 1) - 1 else -1
  have hψ : ∀ x : W, ψ x = ρ x • (φ x + 1) - 1 := fun x => dif_pos x.2
  have hev : ∀ x ∈ P.side, φ =ᶠ[𝓝 x] ψ ∘ Subtype.val := fun x hx => by
    filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds
      (hQV (h.side_eq.ge (mem_image_of_mem _ hx)))] with z hz
    rw [comp_apply, hψ, hρ1 (subset_closure hz), Pi.one_apply, one_smul, add_sub_cancel_right]
  have hψc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := fun y => by
    by_cases hy : y ∈ W
    · refine contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : W)).1 ?_
      simp only [hψ]
      exact (((ρ.contMDiff.comp contMDiff_subtype_val).smul
        (hφ.contMDiff.add contMDiff_const)).sub contMDiff_const) _
    · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun hyO => hy (hOW hyO)] with z hz
      by_cases hzW : z ∈ W
      · simp [ψ, hzW, hρ0 fun hzO => hz (subset_closure hzO)]
      · simp [ψ, hzW]
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im := Complex.imCLM.contMDiff.comp hψc
  have hQh := Q.isCompactSide.contMDiff
  refine ⟨ψ, ⟨hψc, fun y hy => ?_, fun y hy hy1 => ?_, fun y hy hy1 => ?_,
    fun y hy hy0 hy1 => ?_, by simp [h.filled_right]⟩, hev⟩
  · obtain ⟨x, hx, rfl⟩ := h.side_eq.le hy
    rw [show ψ x = φ x from (hev x hx).eq_of_nhds.symm]
    exact hφ.norm_eq_one x hx
  · obtain ⟨x, hx, rfl⟩ := h.side_eq.le hy
    exact (mfderiv_val_ne_zero_iff him ((hev x hx).mono fun z hz => congrArg Complex.im hz)).1
      (hφ.regular x hx ((hev x hx).eq_of_nhds.trans hy1))
  · obtain ⟨x, hx, rfl⟩ := h.edge_eq.le hy
    have hxs : x ∈ P.side := (Eq.ge hx : (0 : ℝ) ≤ P.height x)
    refine (surjective_mfderiv_val_iff (hQh.prodMk_space him) ?_).1
      (hφ.transverse x hx ((hev x hxs).eq_of_nhds.trans hy1))
    filter_upwards [h.height_eq x hxs, hev x hxs] with z h1 h2
    simp [h1, h2]
  · obtain ⟨x, hx, rfl⟩ := h.sutures_eq.le ⟨hy, hy0⟩
    have hxs : x ∈ P.side := (Eq.ge hx.1 : (0 : ℝ) ≤ P.height x)
    refine (surjective_mfderiv_val_iff (hQh.prodMk_space (Q.contMDiff_sign.prodMk_space him))
      ?_).1 (hφ.transverse_sutures x hx.1 hx.2 ((hev x hxs).eq_of_nhds.trans hy1))
    filter_upwards [h.height_eq x hxs, h.sign_eq x hxs, hev x hxs] with z h1 h2 h3
    simp [h1, h2, h3]

variable (hφφ' : ∀ x ∈ P.side, φ =ᶠ[𝓝 x] φ' ∘ Subtype.val)
include hφφ'

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The sheet of a copy is the image of the sheet. -/
theorem sheet_eq : Q.sheet φ' = Subtype.val '' P.sheet φ := by
  refine Set.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h.side_eq.le hy.1
    exact ⟨x, ⟨hx, (hφφ' x hx).eq_of_nhds.trans hy.2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h.side_eq.ge (mem_image_of_mem _ hx.1), (hφφ' x hx.1).eq_of_nhds.symm.trans hx.2⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The rim of a copy is the image of the rim. -/
theorem rim_eq : Q.rim φ' = Subtype.val '' P.rim φ := by
  refine Set.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h.edge_eq.le hy.1
    exact ⟨x, ⟨hx, (hφφ' x (Eq.ge hx : (0 : ℝ) ≤ P.height x)).eq_of_nhds.trans hy.2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h.edge_eq.ge (mem_image_of_mem _ hx.1),
      (hφφ' x (Eq.ge hx.1 : (0 : ℝ) ≤ P.height x)).eq_of_nhds.symm.trans hx.2⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Meeting the edge carries over. -/
theorem meetsEdge (hm : P.MeetsEdge φ) : Q.MeetsEdge φ' := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := (h.sheet_eq hφφ').le hy
  rw [h.sheet_eq hφφ', ← image_val_connectedComponentIn hx, h.edge_eq,
    ← image_inter Subtype.val_injective]
  exact (hm x hx).image _

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A reaching rim carries over. -/
theorem hasReachingRim (hr : P.HasReachingRim φ) : Q.HasReachingRim φ' := by
  intro a ha R ⟨hRr, hRc, hRd⟩ hRne hpos
  have hrim : Subtype.val ⁻¹' Q.rim φ' = P.rim φ := by
    rw [h.rim_eq hφφ', preimage_image_eq _ Subtype.val_injective]
  have hsub : ∀ x : W, (x : M) ∈ R → x ∈ P.rim φ := fun x hx => hrim.le (hRr hx)
  obtain ⟨x, hxR, hx⟩ := hr a ha (Subtype.val ⁻¹' R) ⟨hsub, hRc.preimage continuous_subtype_val,
    by rw [← hrim, ← preimage_sdiff]; exact hRd.preimage continuous_subtype_val⟩
    (by
      obtain ⟨y, hy⟩ := hRne
      obtain ⟨x, -, rfl⟩ := (h.rim_eq hφφ').le (hRr hy)
      exact ⟨x, hy⟩)
    fun x hx => by
      rw [← h.sign_eq_of_mem_edge (hsub x hx).1]
      exact hpos _ hx
  refine ⟨x, hxR, ?_⟩
  have hset : {y ∈ Q.edge | a * (φ' y).im < 0} =
      Subtype.val '' {y ∈ P.edge | a * (φ y).im < 0} := by
    refine Set.ext fun y => ⟨fun ⟨hy, hy'⟩ => ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := h.edge_eq.le hy
      exact ⟨z, ⟨hz, by rwa [(hφφ' z (Eq.ge hz : (0 : ℝ) ≤ P.height z)).eq_of_nhds]⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨h.edge_eq.ge (mem_image_of_mem _ hz),
        by rwa [← comp_apply (f := φ'), ← (hφφ' z (Eq.ge hz : (0 : ℝ) ≤ P.height z)).eq_of_nhds]⟩
  rw [hset, ← (IsEmbedding.subtypeVal (p := fun y => y ∈ W)).map_nhdsWithin_eq]
  refine eventually_map.2 (hx.mono fun y ⟨z, hz, hj⟩ =>
    ⟨z, h.sutures_eq.ge (mem_image_of_mem _ hz), (hj.map continuous_subtype_val).mono ?_⟩)
  rintro _ ⟨w, ⟨⟨hwe, hws⟩, hwR⟩, rfl⟩
  exact ⟨⟨h.edge_eq.ge (mem_image_of_mem _ hwe), by rwa [h.sign_eq_of_mem_edge hwe]⟩, hwR⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A child of a copy is the copy of a child of the same width. -/
theorem exists_child {ε : ℝ} (hε : P.IsAdmissibleWidth φ ε) {Q' : Piece M}
    (hQ : Q.IsChildOfWidth φ' ε Q') :
    ∃ P', P.IsChildOfWidth φ ε P' ∧ IsOpensCopy P' Q' := by
  have hf : Q'.filled = ∅ := IsChild.filled_eq_empty ⟨ε, hQ⟩ h.filled_right
  obtain ⟨-, ⟨y₀, hy₀, hside⟩, ⟨U, hU, hsU, hEq⟩, hsign, -⟩ := hQ
  have hsubP : {x | 0 ≤ P.cutHeight φ ε x} ⊆ P.side := fun x hx =>
    (le_of_lt (P.cutHeight_nonneg_subset hε.1 hx).1 : (0 : ℝ) ≤ P.height x)
  have hsubQ : {y | 0 ≤ Q.cutHeight φ' ε y} ⊆ Q.side := fun y hy =>
    (le_of_lt (Q.cutHeight_nonneg_subset hε.1 hy).1 : (0 : ℝ) ≤ Q.height y)
  have hcut : ∀ x ∈ P.side, P.cutHeight φ ε =ᶠ[𝓝 x] Q.cutHeight φ' ε ∘ Subtype.val ∧
      P.cutSign φ =ᶠ[𝓝 x] Q.cutSign φ' ∘ Subtype.val := fun x hx => by
    constructor <;>
      filter_upwards [h.height_eq x hx, h.sign_eq x hx, hφφ' x hx] with z h1 h2 h3 <;>
      simp [cutHeight, cutSign, cutGauge, h1, h2, h3]
  have himg : {y | 0 ≤ Q.cutHeight φ' ε y} = Subtype.val '' {x | 0 ≤ P.cutHeight φ ε x} := by
    refine Set.ext fun y => ⟨fun hy => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := h.side_eq.le (hsubQ hy)
      exact ⟨x, (hy.trans_eq (hcut x hx).1.eq_of_nhds.symm : (0 : ℝ) ≤ _), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (show (0 : ℝ) ≤ _ from hx).trans_eq (hcut x (hsubP hx)).1.eq_of_nhds
  obtain ⟨x₀, hx₀, rfl⟩ := himg.le hy₀
  rw [himg, ← image_val_connectedComponentIn hx₀] at hside
  have hQ'W : Q'.side ⊆ (W : Set M) := hside.trans_subset (by
    rintro _ ⟨x, -, rfl⟩
    exact x.2)
  refine ⟨restrictOpens Q' hQ'W, ?_, isOpensCopy_restrictOpens hQ'W hf⟩
  have hside' : (restrictOpens Q' hQ'W).side =
      connectedComponentIn {x | 0 ≤ P.cutHeight φ ε x} x₀ := by
    show Subtype.val ⁻¹' Q'.side = _
    rw [hside, preimage_image_eq _ Subtype.val_injective]
  have hsP : (restrictOpens Q' hQ'W).side ⊆ P.side :=
    hside'.trans_subset ((connectedComponentIn_subset _ _).trans hsubP)
  refine ⟨hε, ⟨x₀, hx₀, hside'⟩, ⟨interior {x | (restrictOpens Q' hQ'W).height x =
      P.cutHeight φ ε x}, isOpen_interior, fun x hx => ?_, fun x hx =>
      (interior_subset (s := {x | (restrictOpens Q' hQ'W).height x = P.cutHeight φ ε x}) hx :)⟩,
    fun x hx => ?_, fun x _ => ?_⟩
  · refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(hcut x (hsP hx)).1, (hU.preimage continuous_subtype_val).mem_nhds (hsU hx)]
      with z h1 h2
    show Q'.height z = _
    rw [h1, hEq h2]
    rfl
  · rw [(hcut x (hsP (Eq.ge hx : (0 : ℝ) ≤ Q'.height x))).2.eq_of_nhds]
    exact hsign x hx
  · simp [restrictOpens, hf, h.filled_left, IsParallelToFilled]

end IsOpensCopy

end Piece

end FloerLinks.Detection

end
