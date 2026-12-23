/-
Isomorphisms of converging curves, read in the discs at the marks.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Limits
import Canon.Lemmas.GromovWitten.Functions.MarkDisc
import Canon.Lemmas.GromovWitten.Tangent.DiscMap

/-!
# Convergence at the marks

Isomorphisms between converging curves of the model families that tend to an isomorphism of the
limits off the special points do so at the marks too: read in the coordinates at a mark they
converge uniformly on a disc round it, so all their Taylor coefficients converge.

## Main definitions

* `GromovWitten.familyPatch`, `GromovWitten.familyCoord`: the disc round a mark, centred at it.
* `GromovWitten.familyMap`: an isomorphism of members of model families, read in these discs.

## Main results

* `GromovWitten.TendsToIsoBy.exists_tendstoUniformlyOn_familyMap`.
-/

open Set Metric Filter Topology StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C C' : StableNodalCurve g n} {F : CoverDiscs C} {F' : CoverDiscs C'}
  {hN : ∃ f P r, F.Normalises f P r} {hN' : ∃ f P r, F'.Normalises f P r} {i : Fin n}
  {a : Fin F.paramDim → ℂ} {a' : Fin F'.paramDim → ℂ}

variable (F hN i a) in
/-- The disc round the mark `i` of a member of a model family, centred at the mark. -/
def familyPatch (z : ℂ) : (F.curveFamily hN a).carrier :=
  discPoint F (F.familyParam a) (F.norm_familyParam_lt a) i ((F.familyParam a).2.2 i + z)

variable (F hN i a) in
/-- The coordinate of the disc round the mark `i` of a member, zero at the mark. -/
def familyCoord (P : (F.curveFamily hN a).carrier) : ℂ :=
  markCoord F (F.familyParam a) (F.norm_familyParam_lt a) i P - (F.familyParam a).2.2 i

variable (i a a') in
/-- A map of members of model families, read in the discs at the mark `i`. -/
def familyMap (e : (F.curveFamily hN a).carrier → (F'.curveFamily hN' a').carrier) (z : ℂ) : ℂ :=
  familyCoord F' hN' i a' (e (familyPatch F hN i a z))

/-- Points near the mark are in the disc. -/
theorem norm_mark_add_lt {z : ℂ} {s : ℝ} (hz : ‖z‖ < s) :
    ‖(F.familyParam a).2.2 i + z‖ < 1 / 8 + s :=
  (norm_add_le _ _).trans_lt (add_lt_add (Param.norm_mark_lt (F.norm_familyParam_lt a) i) hz)

variable (F hN i a) in
/-- The centre of the disc is the mark. -/
theorem familyPatch_zero : familyPatch F hN i a 0 = (F.curveFamily hN a).mark i := by
  rw [familyPatch, add_zero, discPoint_mark]
  rfl

/-- The coordinate of a point of the disc. -/
theorem familyCoord_familyPatch {z : ℂ} (hz : ‖z‖ < 1) :
    familyCoord F hN i a (familyPatch F hN i a z) = z := by
  rw [familyCoord, familyPatch, markCoord_discPoint _
    ((norm_mark_add_lt hz).le.trans (by norm_num)), add_sub_cancel_left]

/-- The disc is holomorphic. -/
theorem mdifferentiableAt_familyPatch {z : ℂ} (hz : ‖z‖ < 1) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (familyPatch F hN i a) z :=
  MDifferentiableAt.comp (f := fun z => (F.familyParam a).2.2 i + z) z
    (mdifferentiableAt_discPoint (F.norm_familyParam_lt a)
      ((norm_mark_add_lt hz).trans (by norm_num)))
    (differentiableAt_id.const_add _).mdifferentiableAt

/-- The coordinate is holomorphic on the disc. -/
theorem mdifferentiableAt_familyCoord {z : ℂ} (hz : ‖z‖ < 1) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (familyCoord F hN i a) (familyPatch F hN i a z) :=
  MDifferentiableAt.comp (g := fun v => v - (F.familyParam a).2.2 i) _
    (differentiableAt_id.sub_const _).mdifferentiableAt
    (mdifferentiableAt_markCoord (F.norm_familyParam_lt a)
      ((norm_mark_add_lt hz).le.trans (by norm_num)))

/-- The disc is embedded. -/
theorem isOpenEmbedding_familyPatch {s : ℝ} (hs : s ≤ 1) :
    IsOpenEmbedding ((ball 0 s).domRestrict (familyPatch F hN i a)) := by
  have hs' : ∀ z : ball (0 : ℂ) s, ‖(z : ℂ)‖ < 1 := fun z => (mem_ball_zero_iff.1 z.2).trans_le hs
  have h2 : ∀ z : ball (0 : ℂ) s, ‖(F.familyParam a).2.2 i + z‖ < 2 := fun z =>
    (norm_mark_add_lt (hs' z)).trans (by norm_num)
  refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun z =>
    (mdifferentiableAt_familyPatch (hs' z)).continuousAt.comp continuous_subtype_val.continuousAt)
    (fun z z' h => Subtype.ext (by
      rw [← familyCoord_familyPatch (hN := hN) (i := i) (a := a) (hs' z),
        ← familyCoord_familyPatch (hN := hN) (i := i) (a := a) (hs' z')]
      exact congrArg _ h))
    (isOpenMap_iff_nhds_le.2 fun z S hS => ?_)
  obtain ⟨T, hT, hTS⟩ := mem_nhds_subtype _ _ _ |>.1 (mem_map.1 hS)
  have hT' : {v | v - (F.familyParam a).2.2 i ∈ T ∩ ball 0 s} ∈ 𝓝 ((F.familyParam a).2.2 i + z) :=
    ContinuousAt.preimage_mem_nhds (f := fun v => v - (F.familyParam a).2.2 i) (by fun_prop)
      (by simpa using inter_mem hT (isOpen_ball.mem_nhds z.2))
  filter_upwards [eventually_discPoint (F.norm_familyParam_lt a) (h2 z) hT'] with P ⟨v, hv, hP⟩
  have := hTS (a := ⟨v - (F.familyParam a).2.2 i, hv.2⟩) hv.1
  rwa [mem_preimage, domRestrict_apply, familyPatch, add_sub_cancel, hP] at this

/-- A point of the disc carried to a point of the disc has its coordinate. -/
theorem familyMap_eq {e : (F.curveFamily hN a).carrier → (F'.curveFamily hN' a').carrier} {z v : ℂ}
    (hv : ‖v‖ < 1) (h : e (familyPatch F hN i a z) = familyPatch F' hN' i a' v) :
    familyMap i a a' e z = v := by
  rw [familyMap, h, familyCoord_familyPatch hv]

/-- The map read in the discs is holomorphic where it is defined. -/
theorem differentiableAt_familyMap
    {e : (F.curveFamily hN a).carrier → (F'.curveFamily hN' a').carrier} {z v : ℂ} (hz : ‖z‖ < 1)
    (he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (familyPatch F hN i a z)) (hv : ‖v‖ < 1)
    (h : e (familyPatch F hN i a z) = familyPatch F' hN' i a' v) :
    DifferentiableAt ℂ (familyMap i a a' e) z :=
  mdifferentiableAt_iff_differentiableAt.1 <| MDifferentiableAt.comp (g := familyCoord F' hN' i a')
    z (h ▸ mdifferentiableAt_familyCoord hv) (he.comp z (mdifferentiableAt_familyPatch hz))

/-- In the end the maps of a limit are the identity of the discs at the marks. -/
theorem IsModelLimit.apply_familyPatch {p : ℕ → Fin F.paramDim → ℂ}
    {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
    (H : IsModelLimit F hN a p h) : ∀ᶠ k in atTop, ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 / 8 →
      h k (familyPatch F hN i a z) = familyPatch F hN i (p k) z := by
  filter_upwards [H.apply_mark] with k hk i z hz
  refine (hk i _ ?_).trans (congrArg (discPoint F _ (F.norm_familyParam_lt (p k)) i) (by ring))
  exact (norm_add_le _ _).trans (by linarith [Param.norm_mark_lt (F.norm_familyParam_lt a) i])

/-- The disc round a mark meets the special points in the mark alone. -/
theorem familyPatch_notMem_special {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) : familyPatch F hN i a z ∉
      (F.curveFamily hN a).branchSet ∪ range (F.curveFamily hN a).mark := by
  have h2 : ‖(F.familyParam a).2.2 i + z‖ ≤ 2 :=
    (norm_mark_add_lt hz).le.trans (by norm_num)
  rw [← range_specialPoint]
  rintro ⟨q | j, h⟩
  · exact F.specialPoint_ne_ofCore _ _ _ _ (((F.branch_eq _ (F.norm_familyParam_lt a) q).symm.trans
      h).trans (discPoint_eq (F.norm_familyParam_lt a) h2)).symm
  · obtain ⟨rfl, h'⟩ := discPoint_injective (F.norm_familyParam_lt a)
      ((Param.norm_mark_lt (F.norm_familyParam_lt a) j).le.trans (by norm_num)) h2
      ((discPoint_mark (F.norm_familyParam_lt a)).trans h)
    exact hz0 (by simpa using h')

/-- **Convergence at the marks.**  Isomorphisms of converging curves that tend to an isomorphism of
the limits do so uniformly on a disc round a mark. -/
theorem TendsToIsoBy.exists_tendstoUniformlyOn_familyMap {p : ℕ → Fin F.paramDim → ℂ}
    {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
    (H : IsModelLimit F hN a p h) {p' : ℕ → Fin F'.paramDim → ℂ}
    {h' : ∀ k, (F'.curveFamily hN' a').carrier → (F'.curveFamily hN' (p' k)).carrier}
    (H' : IsModelLimit F' hN' a' p' h') {e : ∀ k, RiemannSurface.Biholomorph
      (F.curveFamily hN (p k)).carrier (F'.curveFamily hN' (p' k)).carrier}
    (he : ∀ k, IsNodalIso _ _ (e k)) {γ : RiemannSurface.Biholomorph
      (F.curveFamily hN a).carrier (F'.curveFamily hN' a').carrier} (hγ : IsNodalIso _ _ γ)
    (hl : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) :
    ∃ r, 0 < r ∧ r < 1 ∧ (∀ᶠ k in atTop, ∀ z, ‖z‖ ≤ r →
        (e k).toEquiv (familyPatch F hN i (p k) z) ∈ familyPatch F' hN' i (p' k) '' ball 0 1) ∧
      (∀ z, ‖z‖ ≤ r → γ.toEquiv (familyPatch F hN i a z) ∈ familyPatch F' hN' i a' '' ball 0 1) ∧
      TendstoUniformlyOn (fun k => familyMap i (p k) (p' k) (e k).toEquiv)
        (familyMap i a a' γ.toEquiv) atTop (closedBall 0 r) := by
  obtain ⟨hc, hi, ho⟩ := disc_spec (p := familyPatch F hN i a)
    (isOpenEmbedding_familyPatch le_rfl)
  obtain ⟨hc', hi', ho'⟩ := disc_spec (p := familyPatch F' hN' i a')
    (isOpenEmbedding_familyPatch le_rfl)
  have hγ0 : γ.toEquiv (familyPatch F hN i a 0) = familyPatch F' hN' i a' 0 := by
    rw [familyPatch_zero, familyPatch_zero, hγ.2]
  have hγc : ContinuousOn (fun z => γ.toEquiv (familyPatch F hN i a z)) (ball 0 1) :=
    γ.mdifferentiable_toFun.continuous.comp_continuousOn hc
  obtain ⟨R, hR, hR8, hRm⟩ : ∃ R, 0 < R ∧ R ≤ 1 / 8 ∧ ∀ z, ‖z‖ < R →
      γ.toEquiv (familyPatch F hN i a z) ∈ familyPatch F' hN' i a' '' ball 0 (1 / 8) := by
    have hev := (hγc.continuousAt (ball_mem_nhds 0 one_pos)).eventually_mem (s :=
      familyPatch F' hN' i a' '' ball 0 (1 / 8))
      ((ho' _ (ball_subset_ball (by norm_num)) isOpen_ball).mem_nhds
        (hγ0 ▸ ⟨0, mem_ball_self (by norm_num), rfl⟩))
    obtain ⟨s, hs, hs'⟩ := nhds_basis_ball.eventually_iff.1 hev
    exact ⟨min s (1 / 8), by positivity, min_le_right _ _, fun z hz => hs'
      (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _)))⟩
  have hR1 : R < 1 := hR8.trans_lt (by norm_num)
  have hball : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  -- the limit read in the discs
  have hf : ∀ z, ‖z‖ < R → DifferentiableAt ℂ (familyMap i a a' γ.toEquiv) z ∧
      ‖familyMap i a a' γ.toEquiv z‖ < 1 / 8 ∧ γ.toEquiv (familyPatch F hN i a z) =
        familyPatch F' hN' i a' (familyMap i a a' γ.toEquiv z) := fun z hz => by
    obtain ⟨v, hv, hvz⟩ := hRm z hz
    rw [mem_ball_zero_iff] at hv
    have hv1 : ‖v‖ < 1 := hv.trans (by norm_num)
    have h₁ : familyMap i a a' γ.toEquiv z = v := familyMap_eq hv1 hvz.symm
    exact ⟨differentiableAt_familyMap (hz.trans hR1) (γ.mdifferentiable_toFun _) hv1 hvz.symm,
      h₁ ▸ hv, by rw [h₁, hvz]⟩
  have hne : ∀ z, ‖z‖ < R → z ≠ 0 → familyMap i a a' γ.toEquiv z ≠ 0 := fun z hz hz0 h => hz0 <|
    hi (hball (mem_ball_zero_iff.2 hz)) (mem_ball_self one_pos) <| γ.toEquiv.injective <| by
      rw [(hf z hz).2.2, h, hγ0]
  have hH : ∀ z, z ≠ 0 → ‖z‖ < R → ∀ V ∈ 𝓝 (familyMap i a a' γ.toEquiv z), ∃ N ∈ 𝓝 z,
      ∀ᶠ k in atTop, ∀ v ∈ N, biholHomeomorph (e k) (familyPatch F hN i (p k) v) ∈
        familyPatch F' hN' i (p' k) '' V := by
    intro z hz0 hz V hV
    obtain ⟨hfd, hf8, hfe⟩ := hf z hz
    obtain ⟨O, hOV, hO, hzO⟩ := _root_.mem_nhds_iff.1
      (inter_mem hV (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hf8)))
    have hO1 : O ⊆ ball 0 1 := fun v hv => ball_subset_ball (by norm_num) (hOV hv).2
    have hmem : familyPatch F' hN' i a' '' O ∈ 𝓝 (γ.toEquiv (familyPatch F hN i a z)) := by
      rw [hfe]
      exact (ho' O hO1 hO).mem_nhds ⟨_, hzO, rfl⟩
    obtain ⟨N, hN', hev⟩ := hl _ (familyPatch_notMem_special (hz.trans hR1) hz0) _ hmem
    refine ⟨familyPatch F hN i a ⁻¹' N ∩ ball 0 R, inter_mem ((hc.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hz.trans hR1)))) hN')
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)), ?_⟩
    filter_upwards [hev, H.apply_familyPatch, H'.apply_familyPatch] with k hk h₁ h₂ v hv
    have h₃ := hk hv.1
    simp only [h₁ i v ((mem_ball_zero_iff.1 hv.2).le.trans hR8)] at h₃
    obtain ⟨_, ⟨u, hu, rfl⟩, hue⟩ := h₃
    rw [h₂ i u (mem_ball_zero_iff.1 (hOV hu).2).le] at hue
    exact ⟨u, (hOV hu).1, hue⟩
  have hfr : ∃ᶠ z in 𝓝 0, familyMap i a a' γ.toEquiv z ≠ 0 := by
    refine Frequently.filter_mono (f := 𝓝[≠] 0) (Eventually.frequently ?_) nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_self hR))] with z hz0 hz
    exact hne z (mem_ball_zero_iff.1 hz) hz0
  have hconv := exists_tendstoUniformlyOn (R' := 1 / 8) (l := atTop)
    (p := fun k => familyPatch F hN i (p k)) (q := fun k => familyPatch F' hN' i (p' k))
    (y := fun k => familyCoord F' hN' i (p' k)) (f := familyMap i a a' γ.toEquiv)
    (fun k => isOpenEmbedding_familyPatch hR1.le)
    (fun k => isOpenEmbedding_familyPatch (by norm_num))
    (fun k v hv => familyCoord_familyPatch (hv.trans (by norm_num)))
    (fun k => biholHomeomorph (e k)) (fun k => by
      rw [familyPatch_zero, familyPatch_zero, (he k).2]
      rfl)
    (fun k z hz ⟨v, hv, hvz⟩ => differentiableAt_familyMap (hz.trans hR1)
      ((e k).mdifferentiable_toFun _) ((mem_ball_zero_iff.1 hv).trans (by norm_num)) hvz.symm)
    (fun z hz => (hf z hz).1) (fun z hz => (hf z hz).2.1) hR
    (familyMap_eq (by simp) hγ0) hfr hH
  obtain ⟨r, hr, hrR, hev, hunif⟩ := hconv
  exact ⟨r, hr, hrR.trans hR1, hev.mono fun k hk z hz => image_mono
    (ball_subset_ball (by norm_num)) (hk z hz), fun z hz => image_mono
      (ball_subset_ball (by norm_num)) (hRm z (hz.trans_lt hrR)), hunif⟩

end GromovWitten
