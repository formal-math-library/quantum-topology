/-
Identifications of bordered diagrams that are smooth off the punctures.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Matches

/-!
# Matches off the puncture

A homeomorphism of the surfaces of two bordered diagrams that is a diffeomorphism off the punctures
and carries all curves to curves and the ends of the arcs to the ends with the same numbers.  The
angles at which the arcs end, the charts at the punctures and the complex structures may differ.

## Main definitions

* `FurtherProofs.BorderedInvariance.endRay`: the end with a given number.
* `FurtherProofs.BorderedInvariance.EndMatch`: the identifications, with `refl`, `symm`, `trans`
  and `ofSurfaceMatch`.
-/

open scoped Manifold ContDiff Topology
open Set Filter BorderedFloer FloerAnalysis FloerTheory.BorderedMoves

noncomputable section

namespace FurtherProofs.BorderedInvariance

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' H'' : AnalyticBorderedDiagram Z}

variable (H) in
/-- The end of the arcs with the number `q`. -/
def endRay (q : Fin (4 * k)) : Set H.Surface :=
  (fun r : ℝ => H.endChart.symm (r * Complex.exp (H.angle q * Complex.I))) '' Ioo 0 1

variable (H H') in
/-- An identification of two diagrams that is smooth off the punctures. -/
structure EndMatch where
  /-- The homeomorphism of the surfaces. -/
  map : H.Surface ≃ₜ H'.Surface
  /-- It is smooth off the puncture. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ map {H.puncture}ᶜ
  /-- So is its inverse. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ map.symm {H'.puncture}ᶜ
  /-- It preserves the orientation. -/
  positive : IsOrientationPreservingOn map {H.puncture}ᶜ
  /-- It carries the puncture to the puncture. -/
  map_puncture : map H.puncture = H'.puncture
  /-- Near the puncture it carries every end to the end with the same number. -/
  map_end : ∀ q, ∀ᶠ a in 𝓝 H.puncture, map a ∈ endRay H' q ↔ a ∈ endRay H q
  /-- The renumbering of the α-circles. -/
  alphaPerm : Fin H.alphaCount ≃ Fin H'.alphaCount
  /-- The renumbering of the β-circles. -/
  betaPerm : Fin H.genus ≃ Fin H'.genus
  /-- The α-circles correspond. -/
  alpha_image : ∀ i, map '' range (H.alpha i) = range (H'.alpha (alphaPerm i))
  /-- The β-circles correspond. -/
  beta_image : ∀ j, map '' range (H.beta j) = range (H'.beta (betaPerm j))
  /-- The arcs correspond with their numbers. -/
  arc_image : ∀ i, map '' range (H.arc i) = range (H'.arc i)

namespace EndMatch

variable (e : EndMatch H H')

/-- The inverse carries the puncture back. -/
theorem symm_puncture : e.map.symm H'.puncture = H.puncture := by
  rw [← e.map_puncture, Homeomorph.symm_apply_apply]

/-- Only the puncture is carried to the puncture. -/
theorem map_eq_puncture_iff {a : H.Surface} : e.map a = H'.puncture ↔ a = H.puncture := by
  rw [← e.map_puncture, e.map.injective.eq_iff]

/-- It is smooth at the other points. -/
theorem contMDiffAt {a : H.Surface} (ha : a ≠ H.puncture) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.map a :=
  e.contMDiffOn.contMDiffAt (isOpen_compl_singleton.mem_nhds ha)

/-- So is its inverse. -/
theorem contMDiffAt_symm {a : H'.Surface} (ha : a ≠ H'.puncture) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.map.symm a :=
  e.contMDiffOn_symm.contMDiffAt (isOpen_compl_singleton.mem_nhds ha)

/-- The derivatives of the homeomorphism and of its inverse are inverse to each other. -/
theorem mfderiv_symm_comp {a : H.Surface} (ha : a ≠ H.puncture) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map.symm (e.map a)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map a) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) a) := by
  have h := mfderiv_comp (f := e.map) (g := e.map.symm) a
    ((e.contMDiffAt_symm fun h => ha (e.map_eq_puncture_iff.1 h)).mdifferentiableAt (by simp))
    ((e.contMDiffAt ha).mdifferentiableAt (by simp))
  rw [← h, show e.map.symm ∘ e.map = id from funext e.map.symm_apply_apply]
  exact mfderiv_id

variable (H) in
/-- A diagram is identified with itself. -/
def refl : EndMatch H H where
  map := Homeomorph.refl _
  contMDiffOn := contMDiffOn_id
  contMDiffOn_symm := contMDiffOn_id
  positive _ _ := by
    rw [show ⇑(Homeomorph.refl H.Surface) = id from rfl, mfderiv_id]
    exact (zero_lt_one (α := ℝ)).trans_eq (LinearMap.det_id (A := ℝ) (M := ℂ)).symm
  map_puncture := rfl
  map_end _ := Eventually.of_forall fun _ => Iff.rfl
  alphaPerm := Equiv.refl _
  betaPerm := Equiv.refl _
  alpha_image _ := image_id _
  beta_image _ := image_id _
  arc_image _ := image_id _

/-- The inverse identification. -/
def symm : EndMatch H' H where
  map := e.map.symm
  contMDiffOn := e.contMDiffOn_symm
  contMDiffOn_symm := e.contMDiffOn
  positive b hb := by
    have ha : e.map.symm b ≠ H.puncture := fun h => hb (by
      rw [mem_singleton_iff, ← e.map_puncture, ← h, Homeomorph.apply_symm_apply])
    have h := congrArg (fun L : ℂ →L[ℝ] ℂ => L.det) (e.mfderiv_symm_comp ha)
    rw [Homeomorph.apply_symm_apply] at h
    have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map.symm b : ℂ →L[ℝ] ℂ).det *
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map (e.map.symm b) : ℂ →L[ℝ] ℂ).det = 1 :=
      (LinearMap.det_comp (M := ℂ) (A := ℝ) _ _).symm.trans (h.trans LinearMap.det_id)
    exact pos_of_mul_pos_left (h1 ▸ one_pos) (e.positive _ ha).le
  map_puncture := e.symm_puncture
  map_end q := by
    have h : Tendsto e.map.symm (𝓝 H'.puncture) (𝓝 H.puncture) := by
      rw [← e.symm_puncture]
      exact e.map.symm.continuous.continuousAt
    filter_upwards [h.eventually (e.map_end q)] with b hb
    rw [← hb, Homeomorph.apply_symm_apply]
  alphaPerm := e.alphaPerm.symm
  betaPerm := e.betaPerm.symm
  alpha_image i := by
    rw [← e.alphaPerm.apply_symm_apply i, ← e.alpha_image, Equiv.symm_apply_apply]
    exact e.map.toEquiv.symm_image_image _
  beta_image j := by
    rw [← e.betaPerm.apply_symm_apply j, ← e.beta_image, Equiv.symm_apply_apply]
    exact e.map.toEquiv.symm_image_image _
  arc_image i := by
    rw [← e.arc_image]
    exact e.map.toEquiv.symm_image_image _

/-- Identifications compose. -/
def trans (f : EndMatch H' H'') : EndMatch H H'' where
  map := e.map.trans f.map
  contMDiffOn := f.contMDiffOn.comp e.contMDiffOn fun _ ha h => ha (e.map_eq_puncture_iff.1 h)
  contMDiffOn_symm := e.contMDiffOn_symm.comp f.contMDiffOn_symm fun _ ha h =>
    ha (f.symm.map_eq_puncture_iff.1 h)
  positive a ha := by
    have ha' : e.map a ≠ H'.puncture := fun h => ha (e.map_eq_puncture_iff.1 h)
    have hc : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.map.trans f.map) a =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.map (e.map a)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map a) :=
      mfderiv_comp a ((f.contMDiffAt ha').mdifferentiableAt (by simp))
        ((e.contMDiffAt ha).mdifferentiableAt (by simp))
    rw [hc]
    refine lt_of_lt_of_eq (mul_pos (f.positive (e.map a) ha') (e.positive a ha)) ?_
    exact (LinearMap.det_comp (M := ℂ) (A := ℝ) _ _).symm
  map_puncture := (congrArg f.map e.map_puncture).trans f.map_puncture
  map_end q := by
    have h : Tendsto e.map (𝓝 H.puncture) (𝓝 H'.puncture) := by
      rw [← e.map_puncture]
      exact e.map.continuous.continuousAt
    filter_upwards [h.eventually (f.map_end q), e.map_end q] with a ha ha'
    exact ha.trans ha'
  alphaPerm := e.alphaPerm.trans f.alphaPerm
  betaPerm := e.betaPerm.trans f.betaPerm
  alpha_image i := by
    rw [show ⇑(e.map.trans f.map) = f.map ∘ e.map from rfl, image_comp, e.alpha_image,
      f.alpha_image]
    rfl
  beta_image j := by
    rw [show ⇑(e.map.trans f.map) = f.map ∘ e.map from rfl, image_comp, e.beta_image,
      f.beta_image]
    rfl
  arc_image i := by
    rw [show ⇑(e.map.trans f.map) = f.map ∘ e.map from rfl, image_comp, e.arc_image, f.arc_image]

/-- Near the puncture a match of surfaces carries every end into the end with the same number. -/
private theorem eventually_mem_endRay (e : SurfaceMatch H H') (q : Fin (4 * k)) :
    ∀ᶠ a in 𝓝 H.puncture, a ∈ endRay H q → e.map a ∈ endRay H' q := by
  obtain ⟨hp, hp0, ht, -, -⟩ := H.endChart_spec
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e.map_end q)
  have hn : ∀ᶠ a in 𝓝 H.puncture, ‖H.endChart a‖ < δ := by
    refine (H.endChart.continuousAt hp).norm.eventually (gt_mem_nhds ?_)
    exact (norm_eq_zero.2 hp0).trans_lt hδ
  filter_upwards [hn] with a ha
  rintro ⟨r, hr, rfl⟩
  have hz : ‖(r : ℂ) * Complex.exp (H.angle q * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
  rw [H.endChart.right_inv (by rw [ht, mem_ball_zero_iff, hz]; exact hr.2), hz] at ha
  obtain ⟨r', hr', he⟩ := h ⟨hr.1, ha⟩
  exact ⟨r', hr', he.symm⟩

/-- A match of surfaces that matches all curves. -/
def ofSurfaceMatch (e : SurfaceMatch H H') (ha : e.MatchesAlpha) (hb : e.MatchesBeta)
    (hc : e.MatchesArcs) : EndMatch H H' where
  map := e.map.toHomeomorph
  contMDiffOn := e.map.contMDiff.contMDiffOn
  contMDiffOn_symm := e.map.symm.contMDiff.contMDiffOn
  positive a _ := e.positive a trivial
  map_puncture := e.map_puncture
  map_end q := by
    have h : Tendsto e.map (𝓝 H.puncture) (𝓝 H'.puncture) := by
      rw [← e.map_puncture]
      exact e.map.continuous.continuousAt
    filter_upwards [eventually_mem_endRay e q, h.eventually (eventually_mem_endRay e.symm q)] with
      a ha ha'
    refine ⟨fun h => ?_, ha⟩
    have h1 := ha' h
    rwa [show e.symm.map (e.map a) = a from e.map.symm_apply_apply a] at h1
  alphaPerm := ha.choose
  betaPerm := hb.choose
  alpha_image := ha.choose_spec
  beta_image := hb.choose_spec
  arc_image := hc

end EndMatch

end FurtherProofs.BorderedInvariance

end
