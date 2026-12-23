/-
Links over a marked surface and the edges of an ideal triangulation.
-/
import Canon.Lemmas.Links2.Proofs.FramedLink.VerticalFraming
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.CrossingArc
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.Position
import Canon.Published2.NormalCurve.Projection
import Canon.Published2.NormalCurve.ReturningArc

/-!
# The position of a link over a triangulated surface

In the proofs a framed link in `S × (0, 1)`, where `S` is a marked surface without its marked
points, is transverse to an ideal triangulation when its curves project to disjoint simple curves
in the interior of `S` which cross the edges transversally.  This file translates the parts of this
condition, the numbers of crossings and the arcs that return to an edge into the official notions
for multicurves, `Published2.NormalCurve`.

The condition of the proofs says nothing about the framing, which is assumed to be vertical where
this matters.  Officially a link projects to a multicurve only if it has the vertical framing.

## Main results

* `Published2.Links.IdealTriangulation.hasEmbeddedProjection_iff`: the projection is embedded
  exactly when the projected curves are a multicurve.
* `Published2.Links.IdealTriangulation.projectsTo_iff`: links with the vertical framing over a
  multicurve.
* `Published2.Links.IdealTriangulation.crossesTransversally_iff`,
  `Published2.Links.IdealTriangulation.isTransverseToEdges_iff`: transverse crossings.
* `Published2.Links.IdealTriangulation.edgeCount_eq`: the numbers of crossings with the edges.
* `Published2.Links.IdealTriangulation.isBackArc_iff`: returning arcs.
-/

open Filter Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.IdealTriangulation

open Surface (idealTriangle)
open Canon.IdealTriangulation (surfaceCurve)
open FramedLink (ThickensOverLine)

variable {M : Canon.MarkedSurface}

/-- The curves in the punctured surface under the components of a framed link. -/
def projection (L : Canon.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (M.punctured × Canon.openUnitInterval))
    (i : Fin L.numComponents) (t : ℝ) : M.punctured :=
  (L.curve i t).1

variable {L : Canon.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (M.punctured × Canon.openUnitInterval)}

/-- The projected curves are smooth. -/
private theorem contMDiff_projection (i : Fin L.numComponents) :
    ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (projection L i) :=
  contMDiff_fst.comp (Canon.FramedLink.contMDiff_curve L i)

/-- The velocities of the projected curves, in the surface and in the punctured surface. -/
private theorem curveVelocity_surfaceCurve (i : Fin L.numComponents) (t : ℝ) :
    Canon.curveVelocity (𝓡∂ 2) (surfaceCurve L i) t =
      mfderiv 𝓘(ℝ) (𝓡∂ 2) (projection L i) t (1 : ℝ) := by
  have h := mfderiv_comp t ((contMDiff_subtype_val (I := 𝓡∂ 2) (U := M.punctured)
    (n := 1)).mdifferentiableAt (x := projection L i t) one_ne_zero)
    ((contMDiff_projection i).mdifferentiableAt (x := t) (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h
  exact DFunLike.congr_fun h (1 : ℝ)

/-- **Embedded projections.**  A framed link over the punctured surface has an embedded projection
exactly when its projected curves are a multicurve in the official sense. -/
theorem hasEmbeddedProjection_iff : Canon.IdealTriangulation.HasEmbeddedProjection L ↔
    NormalCurve.IsCurveSystem (𝓡∂ 2) (projection L) := by
  constructor
  · intro h
    exact ⟨inferInstance, contMDiff_projection, fun i t => congrArg Prod.fst
      (Canon.FramedLink.periodic_curve L i t), fun i t h0 => h.immersed i t
        ((curveVelocity_surfaceCurve i t).trans h0), h.mem_interior,
      fun i j s t e => h.embedded i j s t (congrArg Subtype.val e)⟩
  · intro h
    exact ⟨fun i j s t e => h.eq_of_apply_eq i j s t (Subtype.ext e), fun i t h0 =>
      h.velocity_ne_zero i t ((curveVelocity_surfaceCurve i t).symm.trans h0), h.isInteriorPoint⟩

/-- **Links over a multicurve.**  Let the framed link `K` of annuli thicken a vertically framed link
`L` over the punctured surface.  Then `K` officially projects to the multicurve of the projected
curves of `L`, with the vertical framing, exactly when `L` has an embedded projection. -/
theorem projectsTo_iff {K : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (M.punctured × ℝ)}
    (h : ThickensOverLine K L) (hL : L.IsVerticallyFramed) :
    NormalCurve.ProjectsTo (𝓡∂ 2) K (projection L) ↔
      Canon.IdealTriangulation.HasEmbeddedProjection L :=
  ⟨fun h' => hasEmbeddedProjection_iff.2 h'.1, fun h' =>
    ⟨hasEmbeddedProjection_iff.1 h', h.exists_isFibreFramedOver hL⟩⟩

variable (T : Canon.IdealTriangulation M)

/-- The points of an edge, in the surface and in the punctured surface. -/
private theorem mem_edgeSet_iff {e : Fin T.numEdges} {x : M.punctured} :
    x ∈ (toOfficial T).edgeSet e ↔ (x : M.carrier) ∈ (T.edge e).inner := by
  rw [← image_edgeSet_toOfficial]
  exact (Subtype.val_injective.mem_set_image).symm

/-- **Transverse crossings agree.**  Let the curve `γ` of the punctured surface be continuously
differentiable at the time `t`, and let `γ t` be an interior point of the surface on the edge `e`.
Then `γ` crosses this edge transversally in the sense of the proofs, the velocities of the curve and
of the edge being linearly independent, exactly when it does so in the official sense, where the
edge is the zero set of a smooth function. -/
theorem crossesTransversally_iff {γ : ℝ → M.punctured} {t : ℝ} {e : Fin T.numEdges}
    (hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) 1 γ t) (hi : (𝓡∂ 2).IsInteriorPoint (γ t))
    (he : γ t ∈ (toOfficial T).edgeSet e) :
    T.CrossesTransversally (fun u => (γ u : M.carrier)) t e ↔
      Skein.IsTransverseAtB (𝓡∂ 2) ((toOfficial T).edgeSet e) γ t := by
  obtain ⟨p, rfl⟩ : ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = e := T.exists_side_eq e
  have he' := (mem_edgeSet_iff T).1 he
  obtain ⟨B, -⟩ := T.exists_sideBand ((T.edge _).isInterior_or_isBoundary.resolve_right
    fun hb => (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hi (hb he'))
    isOpen_univ (subset_univ _)
  have hγ' : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) 1 (fun u => (γ u : M.carrier)) t :=
    (contMDiff_subtype_val (γ t)).comp t hγ
  have hr : (γ t : M.carrier) ∈ range B.toFun := by
    rw [← B.range_line] at he'
    obtain ⟨s, hs⟩ := he'
    exact ⟨_, hs⟩
  have hd : HasDerivAt (fun u => B.coord (γ u)) (deriv (fun u => B.coord (γ u)) t) t :=
    (((((B.contMDiffAt_coord hr).of_le (by simp)).comp t hγ').contDiffAt).differentiableAt
      (by simp)).hasDerivAt
  refine (B.crossesTransversally_iff hγ' hr).trans ?_
  constructor
  · rintro ⟨-, h⟩
    refine ⟨_, (B.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val).mem_nhds hr,
      fun x => (B.coord x).2, fun x hx => ?_, ?_, _, h,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd⟩
    · exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff _).comp x
        ((B.contMDiffAt_coord hx).comp x (contMDiff_subtype_val x))).contMDiffWithinAt
    · ext x
      refine and_comm.trans (and_congr_right fun hx => ?_)
      rw [mem_edgeSet_iff, ← B.mem_inner_iff, B.toFun_coord hx]
  · rintro ⟨U, hU, φ, hφ, hcU, d, hd0, hφd⟩
    refine ⟨(B.mem_inner_iff _).1 ((B.toFun_coord hr).symm ▸ he'), fun h2 => hd0 ?_⟩
    set z := B.coord (γ t)
    have hz : B.toPunctured z = γ t := Subtype.ext (B.toFun_coord hr)
    have hψ : DifferentiableAt ℝ (φ ∘ B.toPunctured) z :=
      (((hz ▸ hφ.contMDiffAt hU : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ) ∞ φ (B.toPunctured z)).comp z
        (B.contMDiff_toPunctured z)).contDiffAt).differentiableAt (by simp)
    set D := fderiv ℝ (φ ∘ B.toPunctured) z
    -- the function vanishes along the edge
    have h1 : D (1, 0) = 0 := by
      have hl : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) z.1 :=
        (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      have hz' : (z.1, (0 : ℝ)) = z :=
        Prod.ext rfl ((B.mem_inner_iff _).1 ((B.toFun_coord hr).symm ▸ he')).symm
      have hψ' : HasFDerivAt (φ ∘ B.toPunctured) D (z.1, 0) := by
        rw [hz']
        exact hψ.hasFDerivAt
      refine (hψ'.comp_hasDerivAt z.1 hl).unique
        ((hasDerivAt_const z.1 (0 : ℝ)).congr_of_eventuallyEq ?_)
      have hc : ContinuousAt (fun s : ℝ => B.toPunctured (s, 0)) z.1 :=
        (B.contMDiff_toPunctured.continuous.comp (by fun_prop)).continuousAt
      filter_upwards [hc.eventually_mem (s := U) (by rw [hz', hz]; exact hU)] with s hs
      exact (hcU.subset ⟨(mem_edgeSet_iff T).2 ((B.mem_inner_iff (s, 0)).2 rfl), hs⟩).2
    have h3 : HasDerivAt (φ ∘ γ) (D (deriv (fun u => B.coord (γ u)) t)) t := by
      refine (hψ.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq ?_
      filter_upwards [B.eventually_toFun_coord hγ'.continuousAt hr] with u hu
      exact congrArg φ (Subtype.ext hu.symm)
    have h4 : deriv (fun u => B.coord (γ u)) t =
        (deriv (fun u => B.coord (γ u)) t).1 • ((1, 0) : ℝ × ℝ) :=
      Prod.ext (by simp) (h2.trans (by simp))
    rw [hφd.unique h3, h4, map_smul, h1, smul_zero]

/-- **Links transverse to the edges.**  A framed link `L` over the punctured surface is transverse
to the edges of `T` if and only if its projected curves are a multicurve and are officially
transverse to the triangulation of the punctured surface with the same edges. -/
theorem isTransverseToEdges_iff : T.IsTransverseToEdges L ↔
    NormalCurve.IsCurveSystem (𝓡∂ 2) (projection L) ∧
      ∀ i, NormalCurve.IsTransverse (𝓡∂ 2) (toOfficial T) (projection L i) := by
  have key : ∀ i t e, Canon.IdealTriangulation.HasEmbeddedProjection L →
      projection L i t ∈ (toOfficial T).edgeSet e →
      (T.CrossesTransversally (surfaceCurve L i) t e ↔ Skein.IsTransverseAtB (𝓡∂ 2)
        ((toOfficial T).edgeSet e) (projection L i) t) := fun i t e h he =>
    crossesTransversally_iff T ((contMDiff_projection i t).of_le (by simp)) (h.mem_interior i t) he
  rw [← hasEmbeddedProjection_iff]
  constructor
  · exact fun h => ⟨h.1, fun i e t he => (key i t e h.1 he).1
      (h.transverse i t e ((mem_edgeSet_iff T).1 he))⟩
  · exact fun h => ⟨h.1, fun i t e he => (key i t e h.1 ((mem_edgeSet_iff T).2 he)).2
      (h.2 i e t ((mem_edgeSet_iff T).2 he))⟩

/-- **Crossing numbers.**  For every framed link over the punctured surface and every edge, the
number of crossings of the proofs is the official number of points of the projected curves on the
edge; where the latter is infinite, the former is zero. -/
theorem edgeCount_eq
    (L : Canon.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (M.punctured × Canon.openUnitInterval))
    (e : Fin T.numEdges) :
    T.edgeCount L e = (NormalCurve.edgeNumber (toOfficial T) (projection L) e).toNat := by
  have h : T.crossingPoints L e =
      Subtype.val '' ((toOfficial T).edgeSet e ∩ ⋃ i, range (projection L i)) := by
    rw [image_inter Subtype.val_injective, image_edgeSet_toOfficial, image_iUnion, inter_comm]
    simp only [← range_comp]
    rfl
  rw [Canon.IdealTriangulation.edgeCount, h, ncard_image_of_injective _ Subtype.val_injective]
  rfl

/-- **Returning arcs agree.**  For every framed link over the punctured surface, a component runs
between the times `a` and `b` in a face from one of its sides back to it if and only if the
projected curve has an official returning arc there, that is, if it lifts to an arc of the triangle
with both ends on this side. -/
theorem isBackArc_iff (i : Fin L.numComponents) (a b : ℝ) (p : Fin T.numFaces × Fin 3) :
    T.IsBackArc L i a b p ↔
      ∃ η, NormalCurve.IsReturningArc (toOfficial T) (projection L i) p.1 p.2 a b η := by
  obtain ⟨f, k⟩ := p
  obtain ⟨E, hE, hEt, hEi, hEs, hEx, hEf⟩ := exists_faceEmbedding T f
  have hγ : Continuous (surfaceCurve L i) :=
    (Canon.IdealTriangulation.contMDiff_surfaceCurve i).continuous
  constructor
  · intro h
    have hin : ∀ t ∈ Icc a b, ∃ x, (toOfficial T).faceMap f x = projection L i t ∧
        (t ∈ Ioo a b → E x ∈ Canon.stdTriangleInterior) ∧
        (t ∉ Ioo a b → E x ∈ Canon.stdTriangleSide k) := by
      intro t ht
      obtain ⟨q, hq, e, h1, h2⟩ : ∃ q ∈ Canon.stdTriangle, T.face f q = surfaceCurve L i t ∧
          (t ∈ Ioo a b → q ∈ Canon.stdTriangleInterior) ∧
          (t ∉ Ioo a b → q ∈ Canon.stdTriangleSide k) := by
        by_cases ht' : t ∈ Ioo a b
        · obtain ⟨q, hq, e⟩ := h.mapsTo ht'
          exact ⟨q, Canon.stdTriangleInterior_subset hq, e, fun _ => hq, absurd ht'⟩
        · have h0 : surfaceCurve L i t ∈ (T.edge (T.side f k)).inner := by
            rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
            exacts [h.left_mem, h.right_mem, absurd ht ht']
          obtain ⟨q, hq, e⟩ := (T.face_side f k).surjOn h0
          exact ⟨q, Canon.stdTriangleSide_subset k hq, e, fun h => absurd h ht', fun _ => hq⟩
      obtain ⟨x, rfl⟩ := hEx q hq (e ▸ (projection L i t).2)
      exact ⟨x, Subtype.ext ((hEf x).trans e), h1, h2⟩
    have : Nonempty idealTriangle := ⟨(hin a (left_mem_Icc.2 h.lt.le)).choose⟩
    choose! η hη using hin
    have hF : ∀ t ∈ Icc a b, T.face f (E (η t)) = surfaceCurve L i t := fun t ht => by
      rw [← hEf, (hη t ht).1]
      rfl
    have hlim : ∀ t₀ ∈ Icc a b, ∀ l ≤ 𝓝 t₀, (∀ᶠ t in l, t ∈ Ioo a b) →
        Tendsto (fun t => T.face f (E (η t))) l (𝓝 (T.face f (E (η t₀)))) := by
      intro t₀ ht₀ l hl hlI
      rw [hF t₀ ht₀]
      refine ((hγ.tendsto t₀).mono_left hl).congr' ?_
      filter_upwards [hlI] with t ht using (hF t (Ioo_subset_Icc_self ht)).symm
    have hend : ∀ t₀ ∈ Icc a b, t₀ ∉ Ioo a b → ∀ l ≤ 𝓝 t₀, (∀ᶠ t in l, t ∈ Ioo a b) →
        (∀ᶠ t in l, surfaceCurve L i t ∈ T.face f '' Canon.stdTriangleSector k) →
        Tendsto (fun t => E (η t)) l (𝓝 (E (η t₀))) := fun t₀ ht₀ ht₀' l hl hlI hs => by
      refine tendsto_of_mem_sector ((hη t₀ ht₀).2.2 ht₀') ?_ (hlim t₀ ht₀ l hl hlI)
      filter_upwards [hlI, hs] with t ht ⟨z, hz, e⟩
      rwa [(T.face_injOn f) ((hη t (Ioo_subset_Icc_self ht)).2.1 ht) hz.1
        ((hF t (Ioo_subset_Icc_self ht)).trans e.symm)]
    have hc : ContinuousOn (fun t => E (η t)) (Icc a b) := fun t₀ ht₀ => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht₀ with rfl | rfl | ht
      · rw [← Ioc_insert_left h.lt.le, continuousWithinAt_insert_self, ContinuousWithinAt,
          nhdsWithin_Ioc_eq_nhdsGT h.lt]
        exact hend _ ht₀ (by simp) _ nhdsWithin_le_nhds (Ioo_mem_nhdsGT h.lt) h.left_sector
      · rw [← Ico_insert_right h.lt.le, continuousWithinAt_insert_self, ContinuousWithinAt,
          nhdsWithin_Ico_eq_nhdsLT h.lt]
        exact hend _ ht₀ (by simp) _ nhdsWithin_le_nhds (Ioo_mem_nhdsLT h.lt) h.right_sector
      · obtain ⟨g, hg, hgd⟩ := T.exists_faceInverse f
        have hgc : ContinuousAt g (surfaceCurve L i t₀) :=
          hF t₀ ht₀ ▸ (hgd _ ((hη t₀ ht₀).2.1 ht)).continuousAt
        refine ((hgc.comp hγ.continuousAt).congr ?_).continuousWithinAt
        filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht
        rw [comp_apply, ← hF t (Ioo_subset_Icc_self ht)]
        exact hg ((hη t (Ioo_subset_Icc_self ht)).2.1 ht)
    exact ⟨η, h.lt, hE.isInducing.continuousOn_iff.2 hc, fun t ht => (hη t ht).1,
      fun t ht => (hEi _).1 ((hη t (Ioo_subset_Icc_self ht)).2.1 ht),
      (hEs _ k).1 ((hη a (left_mem_Icc.2 h.lt.le)).2.2 (by simp)),
      (hEs _ k).1 ((hη b (right_mem_Icc.2 h.lt.le)).2.2 (by simp))⟩
  · rintro ⟨η, hab, hη, hmap, hpos, h0, h1⟩
    have hF : ∀ t ∈ Icc a b, surfaceCurve L i t = T.face f (E (η t)) := fun t ht => by
      rw [← hEf, hmap t ht]
      rfl
    have hI : ∀ t ∈ Ioo a b, E (η t) ∈ Canon.stdTriangleInterior := fun t ht =>
      (hEi _).2 (hpos t ht)
    have hsec : ∀ t₀ ∈ Icc a b, (η t₀ : Fin 3 → ℝ) (k + 2) = 0 →
        ∀ᶠ t in 𝓝[Ioo a b] t₀, surfaceCurve L i t ∈ T.face f '' Canon.stdTriangleSector k := by
      intro t₀ ht₀ hk
      have hlim : Tendsto (fun t => E (η t)) (𝓝[Ioo a b] t₀)
          (𝓝[Canon.stdTriangleInterior] (E (η t₀))) := tendsto_nhdsWithin_iff.2
        ⟨(hE.continuous.comp_continuousOn hη t₀ ht₀).mono Ioo_subset_Icc_self,
          eventually_nhdsWithin_of_forall hI⟩
      filter_upwards [hlim.eventually (eventually_mem_sector ((hEs _ k).2 hk)),
        self_mem_nhdsWithin] with t ht htI
      exact hF t (Ioo_subset_Icc_self htI) ▸ mem_image_of_mem _ ht
    have ha := left_mem_Icc.2 hab.le
    have hb := right_mem_Icc.2 hab.le
    exact ⟨hab, hF a ha ▸ (T.face_side f k).mapsTo ((hEs _ k).2 h0),
      hF b hb ▸ (T.face_side f k).mapsTo ((hEs _ k).2 h1),
      fun t ht => hF t (Ioo_subset_Icc_self ht) ▸ mem_image_of_mem _ (hI t ht),
      nhdsWithin_Ioo_eq_nhdsGT hab ▸ hsec a ha h0, nhdsWithin_Ioo_eq_nhdsLT hab ▸ hsec b hb h1⟩

end Published2.Links.IdealTriangulation
