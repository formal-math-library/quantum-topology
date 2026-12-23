/-
The compression body without the tube is a manifold with boundary.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingBoundary
import Canon.Bridge.Proofs.Manifold3.Sides.Half
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.CarriedCurves
import Canon.Lemmas.Surface.ClosedType

/-!
# The compression body without the tube

At every point of the surface of the splitting there is a chart in which the two pieces are the
sides of a plane: at the wall the plane is the wall, at the top rim the corner of wall and surface
is straightened, elsewhere it is the collar.

## Main results

* `FloerTheory.BorderedUniqueness.SplittingSetup.isManifold_lowerPiece`: **the piece is a manifold**
  with boundary the surface of the splitting and the boundary outside the marked disc.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Function Topology BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

private abbrev H2 := EuclideanHalfSpace 2 × ℝ

/-- A point of the half space times the line. -/
private def halfPoint (h v m : ℝ) : H2 :=
  (⟨!₂[max h 0, v], by simp⟩, m)

private theorem continuous_halfPoint {X : Type*} [TopologicalSpace X] {h v m : X → ℝ}
    (hh : Continuous h) (hv : Continuous v) (hm : Continuous m) :
    Continuous fun x => halfPoint (h x) (v x) (m x) := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) hm
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

private theorem halfPoint_self (p : H2) : halfPoint (p.1.1 0) (p.1.1 1) p.2 = p := by
  refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) rfl
  fin_cases i
  · show max (p.1.1 0) 0 = p.1.1 0
    exact max_eq_left p.1.2
  · rfl

@[simp] private theorem halfPoint_zero (h v m : ℝ) : (halfPoint h v m).1.1 0 = max h 0 := rfl

@[simp] private theorem halfPoint_one (h v m : ℝ) : (halfPoint h v m).1.1 1 = v := rfl

@[simp] private theorem halfPoint_snd (h v m : ℝ) : (halfPoint h v m).2 = m := rfl

/-- The point at the radius `s` with height `v` over the line through `u`. -/
private def radialPoint (u : ℂ) (v s : ℝ) : ℂ := (⟨Real.sqrt (s ^ 2 - v ^ 2), v⟩ : ℂ) * u

private theorem continuous_radialPoint {X : Type*} [TopologicalSpace X] (u : ℂ) {v s : X → ℝ}
    (hv : Continuous v) (hs : Continuous s) :
    Continuous fun x => radialPoint u (v x) (s x) := by
  have h : Continuous fun x => ((Real.sqrt (s x ^ 2 - v x ^ 2) : ℂ) + (v x : ℂ) * Complex.I) * u :=
    by fun_prop
  refine h.congr fun x => ?_
  rw [radialPoint, ← Complex.mk_eq_add_mul_I]

private theorem radialPoint_spec {u : ℂ} (hu : ‖u‖ = 1) {v s : ℝ} (hs : |v| < s) :
    ‖radialPoint u v s‖ = s ∧ (radialPoint u v s * conj u).im = v ∧
      0 < (radialPoint u v s * conj u).re := by
  have hs0 : 0 < s := (abs_nonneg v).trans_lt hs
  have hp : 0 < s ^ 2 - v ^ 2 := by nlinarith [abs_mul_abs_self v, abs_nonneg v]
  have hc : radialPoint u v s * conj u = ⟨Real.sqrt (s ^ 2 - v ^ 2), v⟩ := by
    rw [radialPoint, mul_assoc, Complex.mul_conj', hu, Complex.ofReal_one, one_pow, mul_one]
  refine ⟨?_, by rw [hc], by rw [hc]; exact Real.sqrt_pos.2 hp⟩
  rw [radialPoint, norm_mul, hu, mul_one, Complex.norm_def, Complex.normSq_mk,
    Real.mul_self_sqrt hp.le]
  rw [show s ^ 2 - v ^ 2 + v * v = s ^ 2 by ring, Real.sqrt_sq hs0.le]

private theorem radialPoint_self {u : ℂ} (hu : ‖u‖ = 1) {z : ℂ} (hz : 0 < (z * conj u).re) :
    radialPoint u (z * conj u).im ‖z‖ = z ∧ |(z * conj u).im| < ‖z‖ := by
  have hn : ‖z * conj u‖ = ‖z‖ := by rw [norm_mul, Complex.norm_conj, hu, mul_one]
  have hsq : ‖z‖ ^ 2 - (z * conj u).im ^ 2 = (z * conj u).re ^ 2 := by
    rw [← hn, Complex.sq_norm, Complex.normSq_apply]; ring
  refine ⟨?_, ?_⟩
  · rw [radialPoint, hsq, Real.sqrt_sq hz.le, Complex.eta, mul_assoc, mul_comm (conj u) u,
      Complex.mul_conj', hu, Complex.ofReal_one, one_pow, mul_one]
  · rw [← hn]
    exact Complex.abs_im_lt_norm.2 hz.ne'

namespace SplittingSetup

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {g : ℕ} {C U : Set M} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} (d : SplittingSetup φ C U a b l)

/-- The image of an open set of the column above the surface is open, the boundary included. -/
theorem isOpen_image_column_upper {V : Set (ℂ × ℝ)} (hV : IsOpen V)
    (hVd : V ⊆ ball 0 2 ×ˢ Ioi (0 : ℝ)) :
    IsOpen (d.column '' (V ∩ {q | q.2 ≤ 1})) := by
  set ν := tubeRadius d.σ
  let F : ℂ × ℝ → ℂ × ℝ := fun q => ((ν q.2)⁻¹ • q.1, 1 - q.2)
  set D : Set (ℂ × ℝ) := {q | ν q.2 ≠ 0}
  have hD : IsOpen D := isOpen_ne_fun ((continuous_tubeRadius d.σ).comp continuous_snd)
    continuous_const
  have hF : ContinuousOn F D :=
    ((((continuous_tubeRadius d.σ).comp continuous_snd).continuousOn.inv₀
    fun q hq => hq).smul continuousOn_fst).prodMk (continuous_const.sub continuous_snd).continuousOn
  have hW := d.isOpen_image_point (hF.isOpen_inter_preimage hD hV)
  convert hW using 1
  ext x
  constructor
  · rintro ⟨⟨z, τ⟩, ⟨hq, hle⟩, rfl⟩
    obtain ⟨hz, hτ⟩ := hVd hq
    have hle' : τ ≤ 1 := hle
    have hτ' : 0 < τ := hτ
    have hq' : (z, τ) ∈ ball (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1 := ⟨hz, by linarith, hle'⟩
    obtain ⟨he, hk, hr, hlt⟩ := d.norm_tubeRadius_smul hq' hτ'.le
    refine ⟨(ν (1 - τ) • z, 1 - τ), ⟨⟨hk.ne', ?_⟩, hlt, hr.1, by linarith⟩,
      ?_⟩
    rotate_left
    · exact (d.column_of_nonneg (q := (z, τ)) hτ'.le).symm
    show ((ν (1 - τ))⁻¹ • ν (1 - τ) • z, 1 - (1 - τ)) ∈ V
    rwa [inv_smul_smul₀ hk.ne', sub_sub_cancel]
  · rintro ⟨⟨w, r⟩, ⟨⟨hν, hV'⟩, hw, hr0, hr1⟩, rfl⟩
    refine ⟨F (w, r), ⟨hV', show 1 - r ≤ 1 from sub_le_self _ hr0⟩, ?_⟩
    rw [d.column_of_nonneg (show 0 ≤ 1 - r by linarith)]
    simp only [F, sub_sub_cancel, smul_inv_smul₀ hν, ν]

/-- Coordinates on a set of the column give a chart of the manifold. -/
theorem exists_columnChart {W : Set (ℂ × ℝ)} {D : Set H2} (k : ℂ × ℝ → H2) (k' : H2 → ℂ × ℝ)
    (hk : Continuous k) (hk' : Continuous k') (hD : IsOpen D) {V : Set (ℂ × ℝ)} (hV : IsOpen V)
    (hWV : W ⊆ V) (hsub : W ⊆ closedBall 0 (3 / 2) ×ˢ Icc (-1 : ℝ) 1)
    (hopen : IsOpen (d.column '' W)) (hleft : ∀ q ∈ W, k q ∈ D ∧ k' (k q) = q)
    (hright : ∀ p ∈ D, k' p ∈ V → k' p ∈ W ∧ k (k' p) = p)
    (hside : ∀ q ∈ W, (d.column q ∈ d.lowerPiece ↔ 0 ≤ (k q).2) ∧
      (d.column q ∈ d.upperPiece ↔ (k q).2 ≤ 0))
    {q : ℂ × ℝ} (hq : q ∈ W) :
    ∃ c : OpenPartialHomeomorph M H2, d.column q ∈ c.source ∧ ∀ x ∈ c.source,
      (x ∈ d.lowerPiece ↔ 0 ≤ (c x).2) ∧ (x ∈ d.upperPiece ↔ (c x).2 ≤ 0) := by
  set K := closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-1 : ℝ) 1
  have hK : K ⊆ ball (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (closedBall_subset_ball (by norm_num)) Subset.rfl
  have hinj := d.injOn_column.mono hK
  set inv := invFunOn d.column K
  have hinv : ∀ p ∈ W, inv (d.column p) = p := fun p hp => hinj.leftInvOn_invFunOn (hsub hp)
  let c : OpenPartialHomeomorph M H2 :=
    { toFun := fun x => k (inv x)
      invFun := fun p => d.column (k' p)
      source := d.column '' W
      target := D ∩ k' ⁻¹' V
      map_source' := by
        rintro _ ⟨p, hp, rfl⟩
        rw [hinv p hp]
        exact ⟨(hleft p hp).1, show k' (k p) ∈ V by rw [(hleft p hp).2]; exact hWV hp⟩
      map_target' := fun p hp => mem_image_of_mem _ (hright p hp.1 hp.2).1
      left_inv' := by
        rintro _ ⟨p, hp, rfl⟩
        rw [hinv p hp, (hleft p hp).2]
      right_inv' := fun p hp => by
        rw [hinv _ (hright p hp.1 hp.2).1, (hright p hp.1 hp.2).2]
      open_source := hopen
      open_target := hD.inter (hV.preimage hk')
      continuousOn_toFun := hk.comp_continuousOn ((Jordan.continuousOn_invFunOn
        ((isCompact_closedBall _ _).prod isCompact_Icc) (d.continuousOn_column.mono hK)
        hinj).mono (image_mono hsub))
      continuousOn_invFun := d.continuousOn_column.comp hk'.continuousOn
        fun p hp => hK (hsub (hright p hp.1 hp.2).1) }
  refine ⟨c, mem_image_of_mem _ hq, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  show (_ ↔ 0 ≤ (k (inv (d.column p))).2) ∧ (_ ↔ (k (inv (d.column p))).2 ≤ 0)
  rw [hinv p hp]
  exact hside p hp

/-- The chart at a point of the wall above the top. -/
theorem exists_wallChart {z : ℂ} {τ : ℝ} (hz : ‖z‖ = 1) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    ∃ c : OpenPartialHomeomorph M H2, d.column (z, τ) ∈ c.source ∧ ∀ x ∈ c.source,
      (x ∈ d.lowerPiece ↔ 0 ≤ (c x).2) ∧ (x ∈ d.upperPiece ↔ (c x).2 ≤ 0) := by
  set V : Set (ℂ × ℝ) :=
    {q | 0 < (q.1 * conj z).re ∧ ‖q.1‖ < 3 / 2 ∧ 0 < q.2}
  have hV : IsOpen V := (isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_fst.mul continuous_const))).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_const continuous_snd))
  have hc1 : (z * conj z).re = 1 := by simp [Complex.mul_conj', hz]
  refine d.exists_columnChart (W := V ∩ {q | q.2 ≤ 1}) (D := {p : H2 | |p.1.1 1| < p.2 + 1})
    (fun q => halfPoint (1 - q.2) (q.1 * conj z).im (‖q.1‖ - 1))
    (fun p => (radialPoint z (p.1.1 1) (p.2 + 1), 1 - p.1.1 0))
    (continuous_halfPoint (by fun_prop) (by fun_prop) (by fun_prop))
    ((continuous_radialPoint z (by fun_prop) (by fun_prop)).prodMk (by fun_prop))
    (isOpen_lt (by fun_prop) (by fun_prop)) hV inter_subset_left
    (fun q hq => ⟨mem_closedBall_zero_iff.2 hq.1.2.1.le,
      by linarith [hq.1.2.2], hq.2⟩) (d.isOpen_image_column_upper hV fun q hq =>
      ⟨mem_ball_zero_iff.2 (hq.2.1.trans (by norm_num)), hq.2.2⟩) ?_ ?_ ?_
    ⟨⟨by rw [hc1]; norm_num, by rw [hz]; norm_num, hτ.1⟩, hτ.2⟩
  · rintro q ⟨⟨h1, h2, h3⟩, h4⟩
    obtain ⟨e1, e2⟩ := radialPoint_self hz h1
    have h4' : q.2 ≤ 1 := h4
    refine ⟨by simpa using e2, ?_⟩
    simp only [halfPoint_zero, halfPoint_one, halfPoint_snd, sub_add_cancel, e1,
      max_eq_left (sub_nonneg.2 h4'), sub_sub_cancel]
  · intro p hp hpV
    obtain ⟨e1, e2, -⟩ := radialPoint_spec hz (show |p.1.1 1| < p.2 + 1 from hp)
    refine ⟨⟨hpV, show 1 - p.1.1 0 ≤ 1 from sub_le_self _ p.1.2⟩, ?_⟩
    simp only [e1, e2, sub_sub_cancel, add_sub_cancel_right, halfPoint_self]
  · rintro q ⟨⟨-, h2, h3⟩, h4⟩
    have hq : q ∈ ball (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨mem_ball_zero_iff.2 (h2.trans (by norm_num)), by linarith, h4⟩
    rw [d.column_mem_lowerPiece_iff hq, d.column_mem_upperPiece_iff hq, halfPoint_snd, sub_nonneg,
      sub_nonpos, and_iff_right h3.le, or_iff_right (not_le.2 h3)]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- The chart at a point of the rim of the top. -/
theorem exists_rimChart {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ c : OpenPartialHomeomorph M H2, d.column (z, 0) ∈ c.source ∧ ∀ x ∈ c.source,
      (x ∈ d.lowerPiece ↔ 0 ≤ (c x).2) ∧ (x ∈ d.upperPiece ↔ (c x).2 ≤ 0) := by
  set V : Set (ℂ × ℝ) :=
    {q | 0 < (q.1 * conj z).re ∧ ‖q.1‖ < 3 / 2 ∧ -1 / 2 < q.2 ∧ q.2 < 1 / 2}
  have hV : IsOpen V := (isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_fst.mul continuous_const))).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))
  have hc1 : (z * conj z).re = 1 := by simp [Complex.mul_conj', hz]
  have hsub : V ⊆ closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-1 : ℝ) 1 := fun q hq =>
    ⟨mem_closedBall_zero_iff.2 hq.2.1.le, by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩
  refine d.exists_columnChart (W := V)
    (D := {p : H2 | |p.1.1 1| < p.2 + max (p.1.1 0 - 4) 0 + 1})
    (fun q => halfPoint (‖q.1‖ - 1 - q.2 + 4) (q.1 * conj z).im (min (‖q.1‖ - 1) q.2))
    (fun p => (radialPoint z (p.1.1 1) (p.2 + max (p.1.1 0 - 4) 0 + 1),
      p.2 + max (-(p.1.1 0 - 4)) 0))
    (continuous_halfPoint (by fun_prop) (by fun_prop) (by fun_prop))
    ((continuous_radialPoint z (by fun_prop) (by fun_prop)).prodMk (by fun_prop))
    (isOpen_lt (by fun_prop) (by fun_prop)) hV Subset.rfl hsub
    (d.isOpen_image_column hV fun q hq =>
      ⟨mem_ball_zero_iff.2 (hq.2.1.trans (by norm_num)), (hsub hq).2⟩) ?_ ?_ ?_
    ⟨by rw [hc1]; norm_num, by rw [hz]; norm_num, by norm_num, by norm_num⟩
  · rintro q ⟨h1, -, h3, h4⟩
    obtain ⟨e1, e2⟩ := radialPoint_self hz h1
    have h5 : 0 ≤ ‖q.1‖ - 1 - q.2 + 4 := by linarith [norm_nonneg q.1]
    have ea : min (‖q.1‖ - 1) q.2 + max (‖q.1‖ - 1 - q.2) 0 = ‖q.1‖ - 1 := by
      rcases le_total (‖q.1‖ - 1) q.2 with h | h <;> simp [h]
    have eb : min (‖q.1‖ - 1) q.2 + max (-(‖q.1‖ - 1 - q.2)) 0 = q.2 := by
      rcases le_total (‖q.1‖ - 1) q.2 with h | h <;> simp [h]
    simp only [mem_ofPred_eq, halfPoint_zero, halfPoint_one, halfPoint_snd, max_eq_left h5,
      add_sub_cancel_right, ea, eb, sub_add_cancel, e1]
    exact ⟨e2, trivial⟩
  · intro p hp hpV
    obtain ⟨e1, e2, -⟩ := radialPoint_spec hz
      (show |p.1.1 1| < p.2 + max (p.1.1 0 - 4) 0 + 1 from hp)
    refine ⟨hpV, ?_⟩
    simp only [e1, e2, add_sub_cancel_right]
    have hdd : p.2 + max (p.1.1 0 - 4) 0 - (p.2 + max (-(p.1.1 0 - 4)) 0) + 4 = p.1.1 0 := by
      rcases le_total (p.1.1 0 - 4) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
    have hmm : min (p.2 + max (p.1.1 0 - 4) 0) (p.2 + max (-(p.1.1 0 - 4)) 0) = p.2 := by
      rcases le_total (p.1.1 0 - 4) 0 with h | h
      · rw [max_eq_right h, add_zero]; exact min_eq_left (le_add_of_nonneg_right (le_max_right _ _))
      · rw [max_eq_right (neg_nonpos.2 h), add_zero]
        exact min_eq_right (le_add_of_nonneg_right (le_max_right _ _))
    rw [hdd, hmm, halfPoint_self]
  · intro q hqV
    have hq : q ∈ ball (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨mem_ball_zero_iff.2 (hqV.2.1.trans (by norm_num)), (hsub hqV).2⟩
    rw [d.column_mem_lowerPiece_iff hq, d.column_mem_upperPiece_iff hq, halfPoint_snd, le_min_iff,
      min_le_iff, sub_nonneg, sub_nonpos]
    exact ⟨and_comm, or_comm⟩

include d in
/-- The surface of the diagram is a closed surface of genus `g + 1`. -/
theorem isOfType_surface : Surface.IsOfType ↥(C ∩ U) (g + 1) 0 0 := by
  obtain ⟨e, he⟩ := d.isTameDiagram.exists_homeomorph
  exact isOfType_inter_of_handlebody e he

/-- The chart at a point of the surface off the tube. -/
theorem exists_collarChart {x : M} (hx : x ∈ C ∩ U) (hT : x ∉ d.tube) :
    ∃ c : OpenPartialHomeomorph M H2, x ∈ c.source ∧ ∀ y ∈ c.source,
      (y ∈ d.lowerPiece ↔ 0 ≤ (c y).2) ∧ (y ∈ d.upperPiece ↔ (c y).2 ≤ 0) := by
  obtain ⟨h1, -, h3, h4, h5⟩ := d.collar_spec
  obtain ⟨e, he⟩ := d.isOfType_surface.isPlanarAt_of_closed ⟨x, hx⟩
  have : Nonempty (↥(C ∩ U) × ℝ) := ⟨(⟨x, hx⟩, 0)⟩
  let k := h1.toOpenPartialHomeomorph d.collar
  let c := (k.symm.trans ((e.trans Canon.euclideanToHalfSpace).prod
    (OpenPartialHomeomorph.refl ℝ))).restrOpen d.tubeᶜ d.isCompact_tube.isClosed.isOpen_compl
  have hk : k.symm x = (⟨x, hx⟩, 0) := by
    conv_lhs => rw [show x = k (⟨x, hx⟩, 0) from (h3 ⟨x, hx⟩).symm]
    exact k.left_inv (by simp [k])
  refine ⟨c, ?_, fun y hy => ?_⟩
  · simp [c, hk, hT, he, k, Canon.euclideanToHalfSpace]
    exact ⟨x, hx, 0, h3 ⟨x, hx⟩⟩
  · have hyr : y ∈ range d.collar := by
      have := hy.1.1
      simpa [k] using this
    obtain ⟨p, rfl⟩ := hyr
    have hyT : d.collar p ∉ d.tube := hy.2
    have hcy : (c (d.collar p)).2 = p.2 := by
      show (k.symm (k p)).2 = p.2
      rw [k.left_inv (by simp [k])]
    rw [hcy]
    constructor
    · exact ⟨fun h => (h5 p).1 h.1,
        fun h => ⟨(h5 p).2 h, fun h' => hyT (d.openTube_subset_tube h')⟩⟩
    · show d.collar p ∈ U ∪ d.tube ↔ _
      rw [mem_union, or_iff_left hyT, h4]

/-- The lower piece is closed. -/
theorem isClosed_lowerPiece : IsClosed d.lowerPiece := by
  set O₁ := (fun q : ℂ × ℝ => d.point q.1 q.2) '' ({q | ‖q.1‖ < tubeRadius d.σ q.2} ∩
    {q | ‖q.1‖ < 1 ∧ 0 ≤ q.2 ∧ q.2 < 1})
  set O₂ := d.column '' (ball 0 1 ×ˢ Ioo (-1 : ℝ) 1)
  have hsub : ball (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ ball (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (ball_subset_ball (by norm_num)) Ioo_subset_Icc_self
  have hO : IsOpen (O₁ ∪ O₂) := (d.isOpen_image_point (isOpen_lt continuous_fst.norm
    ((continuous_tubeRadius d.σ).comp continuous_snd))).union
      (d.isOpen_image_column (isOpen_ball.prod isOpen_Ioo) hsub)
  suffices d.lowerPiece = C \ (O₁ ∪ O₂) from this ▸ d.isTameDiagram.isClosed.1.sdiff hO
  ext x
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · rintro (⟨q, ⟨hq, -, h0, h1⟩, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact h.2 ⟨q, ⟨⟨h0, h1.le⟩, hq⟩, rfl⟩
    · exact h.2 ((d.column_mem_openTube_iff (hsub hq)).2
        ⟨(d.column_mem_iff (hsub hq)).1.1 h.1, mem_ball_zero_iff.1 hq.1⟩)
  · rintro ⟨⟨z, r⟩, ⟨hr, hz⟩, rfl⟩
    rcases hr.2.eq_or_lt with h1 | h1
    · simp only at h1
      subst h1
      refine h.2 (.inr ⟨(d.σ⁻¹ • z, 0), ⟨mem_ball_zero_iff.2 ?_, by norm_num⟩, ?_⟩)
      · simp only [tubeRadius_one] at hz
        rwa [norm_smul, norm_inv, Real.norm_of_nonneg d.σ_pos.le, inv_mul_lt_one₀ d.σ_pos]
      · rw [d.column_of_nonneg le_rfl]
        simp only [sub_zero, tubeRadius_one, smul_inv_smul₀ d.σ_pos.ne']
    · exact h.2 (.inl ⟨(z, r), ⟨hz, lt_of_lt_of_le hz ((tubeRadius_mem
        (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hr).2.trans (by norm_num)), hr.1, h1⟩, rfl⟩)

/-- Every point of the surface of the splitting has a chart. -/
theorem exists_sideChart {s : M} (hs : s ∈ d.lowerPiece ∩ d.upperPiece) :
    ∃ c : OpenPartialHomeomorph M H2, s ∈ c.source ∧ ∀ x ∈ c.source,
      (x ∈ d.lowerPiece ↔ 0 ≤ (c x).2) ∧ (x ∈ d.upperPiece ↔ (c x).2 ≤ 0) := by
  have hwall : ∀ q ∈ d.wallSet, ∃ c : OpenPartialHomeomorph M H2,
      d.point q.1 q.2 ∈ c.source ∧ ∀ x ∈ c.source,
        (x ∈ d.lowerPiece ↔ 0 ≤ (c x).2) ∧ (x ∈ d.upperPiece ↔ (c x).2 ≤ 0) := by
    rintro ⟨z, r⟩ ⟨hr, hn⟩
    have hν := d.σ_pos.trans_le (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hr).1
    simp only at hr hn hν ⊢
    have hu : ‖(tubeRadius d.σ r)⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hν.le, hn, inv_mul_cancel₀ hν.ne']
    have he : d.column ((tubeRadius d.σ r)⁻¹ • z, 1 - r) = d.point z r := by
      rw [d.column_of_nonneg (show 0 ≤ 1 - r by linarith [hr.2])]
      simp only [sub_sub_cancel, smul_inv_smul₀ hν.ne']
    rw [← he]
    rcases hr.2.eq_or_lt with h1 | h1
    · rw [h1, sub_self]
      exact d.exists_rimChart (h1 ▸ hu)
    · exact d.exists_wallChart hu ⟨sub_pos.2 h1, sub_le_self _ hr.1⟩
  rw [d.inter_pieces] at hs
  rcases hs with ⟨hs, hT⟩ | ⟨q, hq, rfl⟩
  · by_cases h : s ∈ d.tube
    · obtain ⟨q, hq, rfl⟩ := h
      exact hwall q ⟨hq.1, hq.2.antisymm (not_lt.1 fun h => hT ⟨q, ⟨hq.1, h⟩, rfl⟩)⟩
    · exact d.exists_collarChart hs h
  · exact hwall q hq

/-- **The compression body without the open tube is a manifold with boundary.** -/
theorem isManifold_lowerPiece :
    Canon.IsTopologicalManifoldWithBoundary 3 d.lowerPiece ∧
      Subtype.val '' Canon.manifoldBoundary 3 d.lowerPiece =
        d.lowerPiece ∩ d.upperPiece ∪
          torusParametrisation φ '' Surface.markedComplement torusCircle := by
  have := d.compactSpace
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let := TopologicalSpace.metrizableSpaceMetric M
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz : d.point ((1 / 2 : ℝ) : ℂ) 0 ∈ d.lowerPiece ∩ d.upperPiece := by
    rw [d.inter_pieces]
    exact .inr ⟨(_, 0), ⟨h0, (Complex.norm_real _).trans (by norm_num [tubeRadius_zero])⟩, rfl⟩
  let f : M → ℝ := fun x => infDist x d.upperPiece - infDist x d.lowerPiece
  have hl : ∀ x, x ∈ d.lowerPiece ↔ infDist x d.lowerPiece = 0 := fun x =>
    d.isClosed_lowerPiece.mem_iff_infDist_zero ⟨_, hz.1⟩
  have hu : ∀ x, x ∈ d.upperPiece ↔ infDist x d.upperPiece = 0 := fun x =>
    d.isClosed_upperPiece.mem_iff_infDist_zero ⟨_, hz.2⟩
  have hor : ∀ x, x ∈ d.lowerPiece ∨ x ∈ d.upperPiece := fun x =>
    d.union_pieces.ge (mem_univ x)
  have hfl : ∀ x, 0 ≤ f x ↔ x ∈ d.lowerPiece := fun x => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hor x with h' | h'
      · exact h'
      · rw [hl]
        rw [hu] at h'
        linarith [infDist_nonneg (x := x) (s := d.lowerPiece)]
    · simp only [f, (hl x).1 h, sub_zero]
      exact infDist_nonneg
  have hfu : ∀ x, f x ≤ 0 ↔ x ∈ d.upperPiece := fun x => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hor x with h' | h'
      · rw [hu]
        rw [hl] at h'
        linarith [infDist_nonneg (x := x) (s := d.upperPiece)]
      · exact h'
    · simp only [f, (hu x).1 h, zero_sub, neg_nonpos]
      exact infDist_nonneg
  obtain ⟨hman, hbd⟩ := Canon.SurfaceSide.isManifold_side (M := M) (N := univ) (f := f)
    (S := d.lowerPiece ∩ d.upperPiece)
    (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)) isOpen_univ
    ((continuous_infDist_pt _).sub (continuous_infDist_pt _)).continuousOn
    (fun x _ => by rw [le_antisymm_iff, hfu, hfl, and_comm]; rfl)
    fun s hs => by
      obtain ⟨c, hc, hcs⟩ := d.exists_sideChart hs
      exact ⟨c, hc, subset_univ _, fun x hx => by rw [hfl, hfu]; exact hcs x hx⟩
  have heq : {x | x ∈ univ ∧ 0 ≤ f x} = d.lowerPiece := by
    ext x
    simp [hfl]
  rw [← d.lowerPiece_inter_boundary]
  rw [Canon.manifoldBoundary_eq_boundary (M := M), ← d.boundary_eq] at hbd
  generalize d.lowerPiece = L at heq hz hbd ⊢
  subst heq
  refine ⟨hman, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ((hbd y).1 hy).imp id fun h => ⟨y.2, h⟩
  · intro h
    have hx : x ∈ {x | x ∈ univ ∧ 0 ≤ f x} := h.elim (fun h => h.1) fun h => h.1
    exact ⟨⟨x, hx⟩, (hbd _).2 (h.imp id And.right), rfl⟩

end SplittingSetup

end FloerTheory.BorderedUniqueness

end
