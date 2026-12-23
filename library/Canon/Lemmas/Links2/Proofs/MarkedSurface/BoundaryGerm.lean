/-
Homeomorphisms of surfaces made smooth at marked points of the boundary by an isotopy.
-/
import Canon.Lemmas.BordismPresentation.Model.CollarStraighten
import Canon.Lemmas.Links2.Proofs.MarkedSurface.LineGerm
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption

/-!
# Homeomorphisms of surfaces made smooth at points of the boundary

A homeomorphism of compact surfaces is isotopic to one that is a local diffeomorphism at finitely
many given points of the boundary, by an isotopy which fixes these points: the homeomorphism of the
boundaries is made smooth there, and then the homeomorphism is made a product near the boundary.

## Main results

* `Published2.Links.SmoothPoints.exists_isIsotopicToIdRel_collar_eq`.
* `Published2.Links.SmoothPoints.exists_isotopic_isLocalDiffeomorphAt_boundary`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Published2.Links.SmoothPoints

open Canon (IsIsotopicToIdRel)
open Manifold (halfLineCoord halfLineMk)

section Collar

variable {X B : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace B] [CompactSpace B]
  {c : EuclideanHalfSpace 1 × B → X}

/-- An isotopy of the bottom of a collar extends over the collar: its end is the isotopy's end on
every level near the bottom, and the points off the collar and those over fixed points of the bottom
stay in place. -/
theorem exists_isIsotopicToIdRel_collar (hc : IsOpenEmbedding c) {Q : Set B} {e : B ≃ₜ B}
    (he : IsIsotopicToIdRel Q e) :
    ∃ T : X ≃ₜ X, IsIsotopicToIdRel ((range c)ᶜ ∪ c '' (univ ×ˢ Q)) T ∧
      ∀ r y, halfLineCoord r ≤ 1 → T (c (r, y)) = c (r, e y) := by
  obtain ⟨F, hF, hF0, hF1, hFQ⟩ := he
  let κ : EuclideanHalfSpace 1 → I := fun r => projIcc 0 1 zero_le_one (2 - halfLineCoord r)
  have hκ : Continuous κ :=
    continuous_projIcc.comp (continuous_const.sub Manifold.continuous_halfLineCoord)
  have hκ2 : ∀ r, 2 ≤ halfLineCoord r → κ r = 0 := fun r hr =>
    projIcc_of_le_left zero_le_one (by linarith)
  have hκ1 : ∀ r, halfLineCoord r ≤ 1 → κ r = 1 := fun r hr =>
    projIcc_of_right_le zero_le_one (by linarith)
  have hF' : ∀ p, (F.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← F.apply_symm_apply p, hF]
  have h1 : ∀ s y, F.symm (s, (F (s, y)).2) = (s, y) := fun s y => by
    rw [show (s, (F (s, y)).2) = F (s, y) from Prod.ext (hF (s, y)).symm rfl, F.symm_apply_apply]
  have h2 : ∀ s y, F (s, (F.symm (s, y)).2) = (s, y) := fun s y => by
    rw [show (s, (F.symm (s, y)).2) = F.symm (s, y) from Prod.ext (hF' (s, y)).symm rfl,
      F.apply_symm_apply]
  let Φ : I × EuclideanHalfSpace 1 × B ≃ₜ I × EuclideanHalfSpace 1 × B :=
    { toFun := fun q => (q.1, q.2.1, (F (q.1 * κ q.2.1, q.2.2)).2)
      invFun := fun q => (q.1, q.2.1, (F.symm (q.1 * κ q.2.1, q.2.2)).2)
      left_inv := fun q => by simp [h1]
      right_inv := fun q => by simp [h2]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let f : EuclideanHalfSpace 1 × B ≃ₜ EuclideanHalfSpace 1 × B :=
    { toFun := fun q => (q.1, (F (κ q.1, q.2)).2)
      invFun := fun q => (q.1, (F.symm (κ q.1, q.2)).2)
      left_inv := fun q => by simp [h1]
      right_inv := fun q => by simp [h2]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hf : IsIsotopicToIdRel ({p | 2 ≤ halfLineCoord p.1} ∪ univ ×ˢ Q) f := by
    refine ⟨Φ, fun p => rfl, fun p => ?_, fun p => ?_, fun s p hp => ?_⟩
    · show (_, p.1, (F (0 * κ p.1, p.2)).2) = _
      rw [zero_mul, hF0]
    · show (_, p.1, (F (1 * κ p.1, p.2)).2) = _
      rw [one_mul]
      rfl
    · show (_, p.1, (F (s * κ p.1, p.2)).2) = _
      rcases hp with hp | hp
      · rw [hκ2 _ hp, mul_zero, hF0]
      · rw [hFQ _ _ hp.2]
  obtain ⟨T, hT, hTc, -⟩ := hf.exists_extend hc
    (D := (halfLineMk '' Icc 0 2) ×ˢ univ)
    ((isCompact_Icc.image Manifold.continuous_halfLineMk).prod isCompact_univ) fun p hp => by
      by_contra h
      exact hp ⟨⟨halfLineCoord p.1, ⟨Manifold.halfLineCoord_nonneg _,
        (not_le.1 fun h' => h (.inl h')).le⟩, Manifold.halfLineMk_coord _⟩, trivial⟩
  refine ⟨T, hT.mono ?_, fun r y hr => ?_⟩
  · exact union_subset_union (compl_subset_compl.2 (image_subset_range _ _))
      (image_mono subset_union_right)
  · rw [hTc]
    show c (r, (F (κ r, y)).2) = _
    rw [hκ1 r hr, hF1]

open BordismPresentation.Model in
/-- **Absorbing a collar with points off it at rest.**  A homeomorphism which carries the bottom of
the collar `c` to that of the collar `d` becomes the identity of the collars near the bottom after
an isotopy which fixes the bottom and the points off `c` which are carried off `d`. -/
theorem exists_isIsotopicToIdRel_collar_eq [CompactSpace X] {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {d : EuclideanHalfSpace 1 × B → Y} (hc : IsOpenEmbedding c) (hd : IsOpenEmbedding d)
    (b : X ≃ₜ Y) (h0 : ∀ y, b (c (halfLineMk 0, y)) = d (halfLineMk 0, y)) :
    ∃ T : X ≃ₜ X, IsIsotopicToIdRel
        (range (fun y => c (halfLineMk 0, y)) ∪ {x | x ∉ range c ∧ b x ∉ range d}) T ∧
      ∀ p, halfLineCoord p.1 ≤ 1 / 2 → b (T (c p)) = d p := by
  have hr0 : ∀ s : I, (0 : ℝ) ≤ (s : ℝ) / 2 := fun s => by linarith [s.2.1]
  have hr1 : ∀ s : I, (s : ℝ) / 2 < 1 := fun s => by linarith [s.2.2]
  have h0' : ∀ y, b.symm (d (halfLineMk 0, y)) = c (halfLineMk 0, y) := fun y =>
    b.symm_apply_eq.2 (h0 y).symm
  have hG : Continuous fun q : I × X => absorbMap c d b ((q.1 : ℝ) / 2) q.2 :=
    continuous_absorbMap hc hd b.continuous h0 (continuous_subtype_val.div_const 2) hr1
  have hGb : ∀ s : I, Bijective (absorbMap c d b ((s : ℝ) / 2)) := fun s =>
    bijective_iff_has_inverse.2 ⟨absorbMap d c b.symm ((s : ℝ) / 2),
      absorbMap_leftInverse hc.injective hd.injective b.toEquiv h0 (hr0 s) (hr1 s),
      absorbMap_leftInverse hd.injective hc.injective b.toEquiv.symm h0' (hr0 s) (hr1 s)⟩
  have hbij : ∀ s : I, Bijective fun x => b.symm (absorbMap c d b ((s : ℝ) / 2) x) := fun s =>
    b.symm.bijective.comp (hGb s)
  have hcont : Continuous fun q : I × X => b.symm (absorbMap c d b ((q.1 : ℝ) / 2) q.2) :=
    b.symm.continuous.comp hG
  let T : X ≃ₜ X := (show Continuous (Equiv.ofBijective _ (hbij 1)) from
    hcont.comp (Continuous.prodMk_right 1)).homeoOfEquivCompactToT2
  refine ⟨T, .of_bijective _ hcont hbij (fun x => ?_) (fun x => rfl) fun s x hx => ?_,
    fun p hp => ?_⟩
  · rw [absorbMap_apply_of_notMem d b fun ⟨p, hp, _⟩ => by
      simp only [mem_ofPred_eq, Icc.coe_zero, zero_div] at hp
      exact absurd hp (not_lt.2 (Manifold.halfLineCoord_nonneg _)), Icc.coe_zero, zero_div,
      collarMap_pullCoord_zero hc.injective, collarMap_pushCoord_zero hd.injective,
      b.symm_apply_apply]
  · rcases hx with ⟨y, rfl⟩ | ⟨hx, hbx⟩
    · rw [absorbMap_apply_of_le hc.injective hd.injective h0 (hr1 s) _ (by simp [hr0 s]), h0']
    · rw [absorbMap_apply_of_notMem d b fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩, collarMap_of_notMem _ hx,
        collarMap_of_notMem _ hbx, b.symm_apply_apply]
  · exact (b.apply_symm_apply _).trans
      (absorbMap_apply_of_le hc.injective hd.injective h0 (hr1 1) p (by simpa using hp))

end Collar

section Surface

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W]

/-- The boundary of a compact surface has a smooth collar which meets a given finite set in points
of the boundary only. -/
theorem exists_collar_inter_subset {P : Set W} (hP : P.Finite) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
      Manifold.BoundaryChart.boundaryChartedSpace 2 W
    ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary W → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ IsOpenEmbedding c ∧
      (∀ y, c (halfLineMk 0, y) = y) ∧ ∀ x ∈ P, x ∈ range c → x ∈ (𝓡∂ 2).boundary W := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 W
  obtain ⟨c, hcl, hcinj, hc0, -, -⟩ := Manifold.exists_collar_boundary (F := W)
  obtain ⟨δ, hδP, hδ⟩ := (((eventually_all_finite (hP.preimage hcinj.injOn)).2 fun q _ => show
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < halfLineCoord q.1 → δ ≤ halfLineCoord q.1 from by
      rcases (Manifold.halfLineCoord_nonneg q.1).eq_or_lt with h | h
      · exact .of_forall fun δ h' => absurd h' h.ge.not_gt
      · filter_upwards [Ioc_mem_nhdsGT h] with δ hδ _ using hδ.2).and
    self_mem_nhdsWithin).exists
  have hl := Manifold.isLocalDiffeomorph_shrunkCollar hcl hδ
  refine ⟨Manifold.shrunkCollar c δ, hl, .of_continuous_injective_isOpenMap hl.contMDiff.continuous
    (Manifold.injective_shrunkCollar hcinj hδ) hl.isOpenMap, fun y => ?_, ?_⟩
  · rw [Manifold.shrunkCollar_of_lt hδ, hc0]
    show halfLineCoord (halfLineMk 0) < δ / 4
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact div_pos hδ four_pos
  · rintro _ hx ⟨p, rfl⟩
    obtain ⟨q, hq, hqp⟩ := Manifold.shrunkCollar_mem_image c hδ p
    have hq0 : halfLineCoord q.1 = 0 := le_antisymm
      (not_lt.1 fun h => (hδP q (show c q ∈ P from hqp ▸ hx) h).not_gt hq)
      (Manifold.halfLineCoord_nonneg _)
    rw [← hqp, show q = (halfLineMk 0, q.2) from
      Prod.ext (by rw [← hq0, Manifold.halfLineMk_coord]) rfl, hc0]
    exact q.2.2

variable {W' : Type} [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
  [ChartedSpace (EuclideanHalfSpace 2) W'] [IsManifold (𝓡∂ 2) ∞ W']

/-- **Points of the boundary.**  A homeomorphism of compact surfaces becomes, after an isotopy which
fixes a given finite set, a local diffeomorphism at the points of the set on the boundary. -/
theorem exists_isotopic_isLocalDiffeomorphAt_boundary (b : W ≃ₜ W') {P : Set W} (hP : P.Finite) :
    ∃ e : W ≃ₜ W, IsIsotopicToIdRel P e ∧ ∀ p ∈ P, p ∈ (𝓡∂ 2).boundary W →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ e) p := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 W
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary W) :=
    Manifold.BoundaryChart.isManifold_boundary 2 W
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W') :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 W'
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary W') :=
    Manifold.BoundaryChart.isManifold_boundary 2 W'
  have : CompactSpace ((𝓡∂ 2).boundary W) := Manifold.compactSpace_boundary
  obtain ⟨c, hcl, hc, hc0, hcP⟩ := exists_collar_inter_subset hP
  obtain ⟨d, hdl, hd, hd0, hdP⟩ := exists_collar_inter_subset (W := W') (hP.image b)
  have hmem : ∀ x, x ∈ (𝓡∂ 2).boundary W ↔ b x ∈ (𝓡∂ 2).boundary W' := fun x => by
    rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.manifoldBoundary_eq_boundary,
      Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding b.isOpenEmbedding]
  let bC : (𝓡∂ 2).boundary W ≃ₜ (𝓡∂ 2).boundary W' := b.subtype hmem
  -- the boundary curves
  let Q : Set ((𝓡∂ 2).boundary W) := Subtype.val ⁻¹' P
  obtain ⟨f, hf, hfreg⟩ := exists_isotopic_forall_isLocalDiffeomorphAt (J := 𝓡 1) (J' := 𝓡 1)
    (hP.preimage Subtype.val_injective.injOn : Q.Finite) isClosed_empty (disjoint_empty Q)
    (fun b p _ U hU => exists_isotopic_isLocalDiffeomorphAt_curve b p hU) bC
  obtain ⟨T, hT, hTc⟩ := exists_isIsotopicToIdRel_collar hc (hf.mono subset_union_left)
  -- the collars
  let θ : (𝓡∂ 2).boundary W ≃ₜ (𝓡∂ 2).boundary W' := f.trans bC
  obtain ⟨S, hS, hSc⟩ := exists_isIsotopicToIdRel_collar_eq hc
    (hd.comp (IsOpenEmbedding.id.prodMap θ.isOpenEmbedding)) (T.trans b) fun y => by
      show b (T (c (halfLineMk 0, y))) = d (halfLineMk 0, θ y)
      rw [hTc _ _ (by simp), hc0, hd0]
      rfl
  refine ⟨S.trans T, (hS.mono fun x hx => ?_).trans (hT.mono fun x hx => ?_), fun p hp hpb => ?_⟩
  · by_cases hxb : x ∈ (𝓡∂ 2).boundary W
    · exact .inl ⟨⟨x, hxb⟩, hc0 _⟩
    · have hxc : x ∉ range c := fun h => hxb (hcP x hx h)
      refine .inr ⟨hxc, fun ⟨q, hq⟩ => hxb ((hmem x).2 (hdP _ (mem_image_of_mem b hx) ?_))⟩
      have hTx : T x = x := apply_eq_of_isIsotopicToIdRel hT (.inl hxc)
      exact ⟨_, hq.trans (congrArg b hTx)⟩
  · by_cases hxb : x ∈ (𝓡∂ 2).boundary W
    · exact .inr ⟨(halfLineMk 0, ⟨x, hxb⟩), ⟨trivial, hx⟩, hc0 _⟩
    · exact .inl fun h => hxb (hcP x hx h)
  · rw [← show c (halfLineMk 0, ⟨p, hpb⟩) = p from hc0 _]
    refine (hcl _).of_comp_right ?_
    have h : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (d ∘ Prod.map id θ)
        (halfLineMk 0, ⟨p, hpb⟩) :=
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _).prodMap
        (hfreg ⟨p, hpb⟩ hp)).comp (K := 𝓡∂ 2) (P := W') (hdl _)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (show halfLineCoord (halfLineMk 0) < 1 / 2 by simp)] with q hq
    exact hSc q (le_of_lt hq)

end Surface

end Published2.Links.SmoothPoints
