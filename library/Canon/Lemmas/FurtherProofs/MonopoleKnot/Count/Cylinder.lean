/-
The cylinder over data of monopole Floer theory with its constant family of equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cobordism

/-!
# The equations of a cylinder

The cylinder over a datum of monopole Floer theory is a neck as a whole.  With the perturbation of
the slices everywhere its Seiberg-Witten equations are a constant family.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.neck`: the cylinder as a neck.
* `FurtherProofs.MonopoleKnot.SliceDatum.family Λ`: the constant family with parameters in `Λ`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isAdapted_family`: on the ends it is that of the slices.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs

open InstantonKnot

namespace MonopoleKnot.SliceDatum

variable (D : SliceDatum)

/-- The cylinder as a neck. -/
def neck : D.spinc.Neck where
  datum := D
  times := univ
  map := .refl _
  source_map := univ_prod_univ.symm
  isIdentification_plus := D.spinc.plus.isIdentification_refl
  isIdentification_minus := D.spinc.minus.isIdentification_refl

variable (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The family with the perturbation of the slices everywhere. -/
def family : D.spinc.Family Λ where
  metric _ := 1
  isSmoothFamily_metric := MetricFrame.isSmoothFamily_const 1
  core := ∅
  isCompact_core := isCompact_empty
  metric_eq_one _ _ _ := rfl
  form _ := 0
  contMDiffOn_form k := contMDiffOn_const.congr fun z _ => map_zero (D.spinc.targets.turn k z.2)
  isForm _ _ := ⟨rfl, rfl⟩
  form_eq_zero _ _ _ := rfl
  Index := Unit
  neckTerm _ :=
    { D.neck with
      weight := 1
      contDiff_weight := contDiff_const
      tsupport_weight_subset := subset_univ _
      isClosed_image :=
        (image_id _).symm ▸ (isClosed_tsupport (1 : ℝ → ℝ)).prod isClosed_univ }
  coefficient _ _ := 1
  contDiff_coefficient _ := contDiff_const
  support_subset _ := .inr fun _ _ => rfl
  isSeparated _ _ := .inl (.of_forall fun _ => rfl)

variable {Λ} in
/-- The term of the equation on the cylinder. -/
theorem family_term (l : Λ) (v : ℝ × D.Slice → PairSpace) : (D.family Λ).term l v =
    D.pathEquiv (0, fun t => D.perturbation ((D.pathEquiv.symm v).2 t)) := by
  have : Unique (D.family Λ).Index := inferInstanceAs (Unique Unit)
  exact funext fun p => (zero_add _).trans ((Fintype.sum_unique _).trans ((one_smul ℝ _).trans
    ((if_pos (mem_univ p)).trans (one_smul ℝ _))))

/-- A field on the cylinder at later times. -/
theorem pathEquiv_symm_translate (v : ℝ × D.Slice → PairSpace) (a : ℝ) :
    D.pathEquiv.symm (fun p => v (translate D.Slice a p)) =
      (fun t => (D.pathEquiv.symm v).1 (t + a), fun t => (D.pathEquiv.symm v).2 (t + a)) :=
  D.pathEquiv.symm_apply_eq.2 (funext fun p =>
    (congrFun (D.pathEquiv.apply_symm_apply v) (translate D.Slice a p)).symm)

/-- The perturbation of the cylinder is that of its ends. -/
theorem isAdapted_family : (D.family Λ).IsAdapted D.cylinder.toEnd := by
  have h (a : ℝ) (v : ℝ × D.Slice → PairSpace) :=
    congrArg (fun z : ℝ → MonopoleFloer.Field D.Slice =>
      D.pathEquiv (0, fun t => D.perturbation (z t)))
        (congrArg Prod.snd (D.pathEquiv_symm_translate v a))
  refine ⟨0, fun k l v t y ht => ?_⟩
  have hp : (t, y) ∈ (D.cylinder.map k).source := (D.cylinder.mem_source_map k _).2 ht
  rw [family_term]
  rcases k with k | k
  all_goals
    refine Eq.trans ?_ (if_pos ((D.cylinder.map _).map_source hp)).symm
    refine Eq.trans ?_ (one_smul ℝ _).symm
    refine Eq.trans ?_ (congrArg _ ((D.cylinder.map _).left_inv hp)).symm
  exacts [congrFun (h (-1) v).symm (t, y), congrFun (h 1 v).symm (t, y)]

end MonopoleKnot.SliceDatum

end FurtherProofs
