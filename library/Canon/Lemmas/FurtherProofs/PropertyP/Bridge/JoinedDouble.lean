/-
Joined products of pants and a surface as a double in the coordinates of the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Double
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinedPants
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PantsMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverProduct

/-!
# Joined products in the coordinates of the plane

A twisted space with two products of the plane without two points and a surface, which are joined
along the ends at one and at infinity, is a double in the coordinates of the plane.  Surfaces in the
ends become fibres of the map to the plane.

## Main result

* `FurtherProofs.PropertyP.IsJoinedPants.exists_isDouble`
-/

open scoped ComplexConjugate ContDiff Manifold Quaternion Topology Real
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SurfaceNeck (planeBase_mem planeBase_smul exists_planeBase_eq)

/-! ### Points of the ends -/

/-- The distance from zero of the points of the end at zero with a given time. -/
private def endNorm (t : ℝ) : ℝ := Real.exp (-(2 * π * (t + 2))) / 4

private theorem endNorm_pos (t : ℝ) : 0 < endNorm t := by
  unfold endNorm
  positivity

private theorem norm_endPoint_add (t : ℝ) (v : Circle) : ‖endPoint (t + 2) v‖ = endNorm t :=
  norm_endPoint _ _

private theorem endNorm_lt_iff {s t : ℝ} : endNorm s < endNorm t ↔ t < s := by
  unfold endNorm
  rw [div_lt_div_iff_of_pos_right four_pos, Real.exp_lt_exp, neg_lt_neg_iff,
    mul_lt_mul_iff_right₀ Real.two_pi_pos, add_lt_add_iff_right]

private theorem endNorm_lt {t : ℝ} (ht : 0 < t) : endNorm t < 1 / 16 := by
  refine (endNorm_lt_iff.2 ht).trans_le ?_
  unfold endNorm
  have h1 := Real.add_one_le_exp (2 * π * (0 + 2))
  have h2 := Real.two_le_pi
  rw [Real.exp_neg, div_le_div_iff₀ four_pos (by norm_num), inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

private theorem lt_inv_endNorm {t : ℝ} (ht : 0 < t) : 16 < (endNorm t)⁻¹ := by
  rw [lt_inv_comm₀ (by norm_num) (endNorm_pos t), ← one_div]
  exact endNorm_lt ht

private theorem exp_le_endNorm : Real.exp (-(6 * π)) ≤ endNorm (1 / 2) := by
  have h1 := Real.add_one_le_exp (π / 2)
  have h2 := Real.two_le_pi
  have h3 : Real.exp (-(2 * π * (1 / 2 + 2))) = Real.exp (-(6 * π)) * Real.exp (π / 2) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    ring_nf
  rw [endNorm, h3, mul_div_assoc]
  exact le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith)

private theorem endPoint_mul (Λ t : ℝ) (v : Circle) : endPoint (t + 2) v *
    endPoint (Λ - t + 2) v⁻¹ = (endNorm (1 / 2) * endNorm (Λ - 1 / 2) : ℝ) := by
  have h1 : ((v⁻¹ : Circle) : ℂ) * ((v⁻¹)⁻¹ : Circle) = 1 := by
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  rw [endPoint, endPoint, mul_mul_mul_comm, h1, mul_one, ← Complex.ofReal_mul, endNorm, endNorm,
    div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add]
  congr 3
  ring

/-- The points of the plane over the ends at one and at infinity, in the coordinate of the neck. -/
private def edgePoint (l : Fin 3) (t : ℝ) (v : Circle) : ℂ :=
  if l = 1 then endPoint (t + 2) v else -(endPoint (t + 2) v)⁻¹

private theorem norm_edgePoint_one (t : ℝ) (v : Circle) : ‖edgePoint 1 t v‖ = endNorm t :=
  norm_endPoint_add t v

private theorem norm_edgePoint_two (t : ℝ) (v : Circle) : ‖edgePoint 2 t v‖ = (endNorm t)⁻¹ := by
  rw [← norm_endPoint_add t v, ← norm_inv]
  exact norm_neg _

private theorem edgePoint_mem {l : Fin 3} (hl : l ≠ 0) {t : ℝ} (ht : 0 < t) (v : Circle) :
    edgePoint l t v ∈ pants := by
  have h1 := endNorm_pos t
  have h2 := endNorm_lt ht
  have h3 := lt_inv_endNorm ht
  have key {w : ℂ} (h0 : 0 < ‖w‖) (h1 : ‖w‖ ≠ 1) : w ∈ pants :=
    mem_pants.2 ⟨norm_pos_iff.1 h0, fun h => h1 (by rw [h, norm_one])⟩
  obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
  · exact key (by rwa [norm_edgePoint_one]) (by rw [norm_edgePoint_one]; linarith)
  · exact key (by rw [norm_edgePoint_two]; linarith) (by rw [norm_edgePoint_two]; linarith)

private theorem edgePoint_one_sub (Λ t : ℝ) (v : Circle) : edgePoint 1 (Λ - t) v⁻¹ =
    (endNorm (1 / 2) * endNorm (Λ - 1 / 2) : ℝ) / edgePoint 1 t v := by
  rw [← endPoint_mul Λ t v, eq_div_iff]
  · exact mul_comm _ _
  · exact endPoint_ne_zero _ _

private theorem edgePoint_two_sub (Λ t : ℝ) (v : Circle) : edgePoint 2 (Λ - t) v⁻¹ =
    ((endNorm (1 / 2) * endNorm (Λ - 1 / 2) : ℝ) * edgePoint 2 t v)⁻¹ := by
  have h1 := endPoint_ne_zero (t + 2) v
  have h2 := endPoint_ne_zero (Λ - t + 2) v⁻¹
  show -(endPoint (Λ - t + 2) v⁻¹)⁻¹ = (_ * -(endPoint (t + 2) v)⁻¹)⁻¹
  rw [← endPoint_mul Λ t v]
  field_simp

private theorem exists_endPoint_eq {w : ℂ} (hw : w ∈ pants) : ∃ t v, endPoint (t + 2) v = w := by
  obtain ⟨v, hv⟩ := exists_pantsMap_endPoint_eq 0 hw
  exact ⟨pantsHeight 0 w - 2, v, by rwa [sub_add_cancel]⟩

/-- The points near zero. -/
private theorem exists_edgePoint_one_eq {w : ℂ} (hw : w ∈ pants) {a : ℝ} (h : ‖w‖ ≤ endNorm a) :
    ∃ t v, a ≤ t ∧ edgePoint 1 t v = w := by
  obtain ⟨t, v, h1⟩ := exists_endPoint_eq hw
  refine ⟨t, v, not_lt.1 fun h2 => h.not_gt ?_, h1⟩
  rw [← h1, norm_endPoint_add]
  exact endNorm_lt_iff.2 h2

/-- The points near infinity. -/
private theorem exists_edgePoint_two_eq {w : ℂ} (hw : w ∈ pants) {a : ℝ} (ha : 0 < a)
    (h : (endNorm a)⁻¹ ≤ ‖w‖) : ∃ t v, a ≤ t ∧ edgePoint 2 t v = w := by
  have h1 : ‖-w⁻¹‖ ≤ endNorm a := by
    rw [norm_neg, norm_inv]
    exact inv_le_of_inv_le₀ (endNorm_pos _) h
  obtain ⟨t, v, h2, h3⟩ := exists_edgePoint_one_eq (mem_pants.2 ⟨neg_ne_zero.2 (inv_ne_zero
    (mem_pants.1 hw).1), fun h3 => by
      rw [h3, norm_one] at h1
      linarith [endNorm_lt ha]⟩) h1
  refine ⟨t, v, h2, ?_⟩
  show -(edgePoint 1 t v)⁻¹ = w
  rw [h3, inv_neg, neg_neg, inv_inv]

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {hn : IsStableFrame 𝓘(ℝ, ℂ) n u}
  {K : SurfaceNeck} {d : R → K} {Λ : ℝ} {O : Opens ℂ}
  {hO : IsPlaneLabelling ![fun w => 1 - w, fun w => w] O}
  {σ : K.planePiece hO → pantsPiece α hn} {φ : ℂ → ℂ}

/-! ### The product over a part of the plane -/

/-- The map `σ` of the product over a part of the plane is given by the map `φ` of the plane.  The
part contains the points of the ends at one and at infinity with times less than `Λ - 1 / 2`. -/
private structure IsPlanePart (d : R → K) (Λ : ℝ) (σ : K.planePiece hO → pantsPiece α hn)
    (φ : ℂ → ℂ) : Prop where
  one_lt : 1 < Λ
  bijective : Function.Bijective d
  mem_iff (w : ℂ) : w ∈ O ↔ endNorm (Λ - 1 / 2) < ‖w‖ ∧ ‖w‖ < (endNorm (Λ - 1 / 2))⁻¹ ∧ w ≠ 1
  isPart : Piece.IsPart σ
  carriesField : Piece.CarriesField σ (fun x => normalField K.normal (K.planeBase hO x).2)
    fun y => normalField n (pantsProj y).2
  fst_eq (x) : ((pantsProj (σ x)).1 : ℂ) = φ (K.planeBase hO x).1
  snd_eq (x) : d (pantsProj (σ x)).2 = (K.planeBase hO x).2
  injOn : InjOn φ pants
  apply_of_le {w : ℂ} : ‖w‖ ≤ 1 / 2 → φ w = 1 - w
  apply_of_ge {w : ℂ} : 6 ≤ ‖w‖ → φ w = -w
  time_lt_one {w : ℂ} : w ∈ pants → 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 6 → pantsTime (φ w) < 1
  exists_eq (z : pants) : Real.exp (-(6 * π)) ≤ ‖(z : ℂ)‖ → ∃ w ∈ pants, φ w = z
  contDiffAt {w : ℂ} : w ∈ pants → ContDiffAt ℝ ∞ φ w
  det_pos {w : ℂ} : w ∈ pants → 0 < (planeDeriv φ w).det

private theorem SurfaceNeck.IsCopy.exists_isPlanePart [Nonempty R] (h : K.IsCopy α n u d)
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hΛ : 1 < Λ) :
    ∃ (O : Opens ℂ) (hO : IsPlaneLabelling ![fun w => 1 - w, fun w => w] O)
      (σ : K.planePiece hO → pantsPiece α hn) (φ : ℂ → ℂ), IsPlanePart d Λ σ φ := by
  obtain ⟨b, φ, hb, hbf, hbp, hφ0, hφ6, hφt, hbr, hφi, hφd⟩ := h.exists_pantsMap hn
  let O : Opens ℂ := ⟨{w | endNorm (Λ - 1 / 2) < ‖w‖ ∧ ‖w‖ < (endNorm (Λ - 1 / 2))⁻¹ ∧ w ≠ 1},
    (isOpen_lt continuous_const continuous_norm).inter ((isOpen_lt continuous_norm
      continuous_const).inter isOpen_ne)⟩
  have hOP : (O : Set ℂ) ⊆ pants := fun w hw =>
    mem_pants.2 ⟨norm_pos_iff.1 ((endNorm_pos _).trans hw.1), hw.2.2⟩
  have hO : IsPlaneLabelling ![fun w => 1 - w, fun w => w] O :=
    ⟨fun i => (isPlaneLabelling_pants.contDiffOn i).mono hOP, fun i w hw =>
      isPlaneLabelling_pants.ne_zero i w (hOP hw)⟩
  obtain ⟨m, hm, hmf, hmb⟩ := K.exists_planeMap hO isPlaneLabelling_pants (φ := id)
    (c := fun _ => 1) hOP (injOn_id _) contDiffOn_id contDiffOn_const (fun w _ => by
      have h1 : planeDeriv id w = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [planeDeriv]
      have h2 : complexMatrix (conj ((1 : ℂ) * 1)) = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [complexMatrix]
      rw [h1, h2]
      simp) fun i => ⟨fun _ => 1, continuousOn_const, fun w _ => ⟨one_ne_zero, by simp⟩⟩
  refine ⟨O, hO, b ∘ m, φ, hΛ, h.bijective, fun w => Iff.rfl, hb.comp hm, hbf.comp hmf hb hm,
    fun x => ?_, fun x => ?_, hφi, hφ0 _, hφ6 _, fun {w} hw h1 h2 => ?_, fun z hz => ?_,
    fun hw => (hφd _ hw).1, fun hw => (hφd _ hw).2⟩
  · rw [Function.comp_apply, (hbp _).1, hmb]
    rfl
  · rw [Function.comp_apply, (hbp _).2, hmb]
  · obtain ⟨x, hx⟩ := exists_planeBase_eq (K := K) (h := isPlaneLabelling_pants)
      (p := (w, d (Classical.arbitrary R))) hw
    have h3 := hφt x
    rw [(hbp x).1, hx] at h3
    exact h3 h1 h2
  · obtain ⟨y, hy⟩ : ∃ y : pantsPiece α hn, pantsProj y = (z, Classical.arbitrary R) :=
      RootData.surjective_proj (b := pantsRoots α) _
    obtain ⟨x, rfl⟩ := hbr y (by rwa [hy])
    exact ⟨_, planeBase_mem x, by rw [← (hbp x).1, hy]⟩

namespace IsPlanePart

variable (h : IsPlanePart d Λ σ φ)

include h

private theorem subset {w : ℂ} (hw : w ∈ O) : w ∈ pants :=
  have hw := (h.mem_iff w).1 hw
  mem_pants.2 ⟨norm_pos_iff.1 ((endNorm_pos _).trans hw.1), hw.2.2⟩

/-- Points of the product lift. -/
private theorem exists_lift (y : pantsPiece α hn) {w : ℂ} (hw : w ∈ O)
    (hwy : φ w = (pantsProj y).1) :
    ∃ x, σ x = y ∧ K.planeBase hO x = (w, d (pantsProj y).2) := by
  obtain ⟨x, hx⟩ := exists_planeBase_eq (K := K) (h := hO) (p := (w, d (pantsProj y).2)) hw
  have h1 := h.fst_eq x
  have h2 := h.snd_eq x
  rw [hx] at h1 h2
  obtain ⟨g, hg⟩ := RootData.proj_eq_iff.1 (show (pantsRoots α).proj (σ x) =
    (pantsRoots α).proj y from Prod.ext (Subtype.ext (h1.trans hwy)) (h.bijective.1 h2))
  exact ⟨g • x, (h.isPart.map_smul g x).trans hg, (planeBase_smul g x).trans hx⟩

/-- The ends. -/
private theorem apply_edgePoint {l : Fin 3} (hl : l ≠ 0) {t : ℝ} (ht : 0 < t) (v : Circle) :
    φ (edgePoint l t v) = pantsEnd l (t, v) := by
  rw [coe_pantsEnd l (p := (t, v)) ht]
  obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
  · exact h.apply_of_le ((norm_edgePoint_one t v).trans_le (by linarith [endNorm_lt ht]))
  · exact (h.apply_of_ge ((norm_edgePoint_two t v).ge.trans' (by
      linarith [lt_inv_endNorm ht]))).trans (neg_neg _)

private theorem edgePoint_mem_iff {l : Fin 3} (hl : l ≠ 0) {t : ℝ} (ht : 0 < t) (v : Circle) :
    edgePoint l t v ∈ O ↔ t < Λ - 1 / 2 := by
  have h1 := h.one_lt
  have h2 := endNorm_pos (Λ - 1 / 2)
  have h3 := lt_inv_endNorm (t := Λ - 1 / 2) (by linarith)
  have h4 := endNorm_lt (t := Λ - 1 / 2) (by linarith)
  have h5 := lt_inv_endNorm ht
  have h6 := endNorm_lt ht
  rw [h.mem_iff, ← and_assoc, and_iff_left (mem_pants.1 (edgePoint_mem hl ht v)).2]
  obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
  · rw [norm_edgePoint_one, and_iff_left (by linarith), endNorm_lt_iff]
  · rw [norm_edgePoint_two, and_iff_right (by linarith), inv_lt_inv₀ (endNorm_pos t) h2,
      endNorm_lt_iff]

/-- The points which are missing. -/
private theorem exists_edgePoint_eq {w : ℂ} (hw : w ∈ pants) (hwO : w ∉ O) :
    ∃ l ≠ 0, ∃ t v, Λ - 1 / 2 ≤ t ∧ edgePoint l t v = w := by
  have h1 := h.one_lt
  rcases le_or_gt ‖w‖ (endNorm (Λ - 1 / 2)) with h2 | h2
  · exact ⟨1, one_ne_zero, exists_edgePoint_one_eq hw h2⟩
  · exact ⟨2, by decide, exists_edgePoint_two_eq hw (by linarith) (not_lt.1 fun h3 =>
      hwO ((h.mem_iff w).2 ⟨h2, h3, (mem_pants.1 hw).2⟩))⟩

/-- The points of the ends which the map reaches. -/
private theorem exists_eq_pantsEnd (l : Fin 3) {t : ℝ} (ht : 0 < t) (htΛ : t < Λ - 1 / 2)
    (hl : l = 0 → t ≤ 1 / 2) (v : Circle) : ∃ w ∈ O, φ w = pantsEnd l (t, v) := by
  rcases eq_or_ne l 0 with rfl | hl0
  · have h1 : ‖(pantsEnd 0 (t, v) : ℂ)‖ = endNorm t := by
      rw [coe_pantsEnd 0 (p := (t, v)) ht]
      exact norm_endPoint_add t v
    obtain ⟨w, hw, hwz⟩ := h.exists_eq (pantsEnd 0 (t, v)) (by
      rw [h1]
      exact exp_le_endNorm.trans (not_lt.1 fun h2 => (endNorm_lt_iff.1 h2).not_ge (hl rfl)))
    refine ⟨w, ?_, hwz⟩
    by_contra hwO
    obtain ⟨l, hl, t', v', ht', rfl⟩ := h.exists_edgePoint_eq hw hwO
    have h3 : 0 < t' := by linarith [h.one_lt]
    exact hl ((pantsEnd_eq_iff (p := (t', v')) (q := (t, v)) h3 ht).1
      (Subtype.ext ((h.apply_edgePoint hl h3 v').symm.trans hwz))).1
  · exact ⟨edgePoint l t v, (h.edgePoint_mem_iff hl0 ht v).2 htΛ, h.apply_edgePoint hl0 ht v⟩

/-- The points of the end at zero. -/
private theorem norm_mem {w : ℂ} (hw : ‖φ w‖ < 1 / 16) :
    endNorm (1 / 2) < ‖w‖ ∧ ‖w‖ < (endNorm (1 / 2))⁻¹ := by
  have h1 := endNorm_lt (t := 1 / 2) (by norm_num)
  have h2 := lt_inv_endNorm (t := 1 / 2) (by norm_num)
  refine ⟨not_le.1 fun h3 => ?_, not_le.1 fun h3 => ?_⟩
  · have h4 := norm_sub_norm_le 1 w
    rw [h.apply_of_le (by linarith)] at hw
    rw [norm_one] at h4
    linarith
  · rw [h.apply_of_ge (by linarith), norm_neg] at hw
    linarith

/-- The time of points away from the ends. -/
private theorem pantsTime_lt_one {w : ℂ} (hw : w ∈ pants) (h1 : endNorm (1 / 2) ≤ ‖w‖)
    (h2 : ‖w‖ ≤ (endNorm (1 / 2))⁻¹) : pantsTime (φ w) < 1 := by
  have h3 : endNorm 1 < endNorm (1 / 2) := by
    rw [endNorm_lt_iff]
    norm_num
  have h0 := endNorm_lt (t := 1 / 2) (by norm_num)
  rcases le_or_gt ‖w‖ (1 / 2) with h4 | h4
  · rw [h.apply_of_le h4]
    have h5 := norm_sub_norm_le 1 w
    have h6 := norm_sub_le 1 w
    rw [norm_one] at h5 h6
    refine pantsTime_lt (pantsMap_mem hw 1) one_pos fun k => ?_
    fin_cases k
    · show endNorm 1 < ‖1 - w‖
      linarith
    · show endNorm 1 < ‖1 - (1 - w)‖
      rw [sub_sub_cancel]
      linarith
    · show endNorm 1 < ‖(1 - w)⁻¹‖
      rw [norm_inv]
      refine (show endNorm 1 < 2⁻¹ by linarith).trans_le (inv_anti₀ ?_ ?_) <;> linarith
  rcases le_or_gt ‖w‖ 6 with h5 | h5
  · exact h.time_lt_one hw h4.le h5
  · rw [h.apply_of_ge h5.le]
    have h6 := norm_sub_norm_le (-w) 1
    rw [norm_neg, norm_one, norm_sub_rev] at h6
    refine pantsTime_lt (mem_pants.2 ⟨neg_ne_zero.2 (mem_pants.1 hw).1, fun h => ?_⟩) one_pos
      fun k => ?_
    · rw [h, sub_self, norm_zero] at h6
      linarith
    fin_cases k
    · show endNorm 1 < ‖-w‖
      rw [norm_neg]
      linarith
    · show endNorm 1 < ‖1 - -w‖
      linarith
    · show endNorm 1 < ‖(-w)⁻¹‖
      rw [norm_inv, norm_neg]
      exact h3.trans_le (le_inv_of_le_inv₀ (by linarith) h2)

private theorem time_lt (x) : pantsTime (pantsProj (σ x)).1 < Λ := by
  have hx := planeBase_mem x
  have h0 := h.one_lt
  have h1 := h.subset hx
  have key {l : Fin 3} (hl : l ≠ 0) (h2 : ∃ t v, 1 / 2 ≤ t ∧
      edgePoint l t v = (K.planeBase hO x).1) : pantsTime (φ (K.planeBase hO x).1) < Λ := by
    obtain ⟨t, v, ht, h2⟩ := h2
    have ht' : 0 < t := by linarith
    have h3 := (h.edgePoint_mem_iff hl ht' v).1 (h2 ▸ hx)
    rw [← h2, h.apply_edgePoint hl ht', pantsTime_pantsEnd l (p := (t, v)) ht']
    linarith
  rw [h.fst_eq]
  rcases le_or_gt ‖(K.planeBase hO x).1‖ (endNorm (1 / 2)) with h2 | h2
  · exact key one_ne_zero (exists_edgePoint_one_eq h1 h2)
  rcases le_or_gt (endNorm (1 / 2))⁻¹ ‖(K.planeBase hO x).1‖ with h3 | h3
  · exact key (by decide) (exists_edgePoint_two_eq h1 (by norm_num) h3)
  · exact (h.pantsTime_lt_one h1 h2.le h3.le).trans h0

end IsPlanePart

/-! ### The double -/

variable {X : TwistedSpace} {ψ : ℤˣ → pantsPiece α hn → X.toPiece}

/-- The points of one copy which lie in the other one. -/
private theorem IsJoinedPants.exists_opposite [Nonempty R] (H : IsJoinedPants hn X ψ Λ) (s : ℤˣ)
    {l : Fin 3} (hl : l ≠ 0) {t : ℝ} (ht : t ∈ Ioo 0 Λ) {v : Circle} {r : R} {x : pantsPiece α hn}
    (hx : pantsProj x = productEnd l (t, v, r)) :
    ∃ y, ψ (-s) y = ψ s x ∧ pantsProj y = productEnd l (Λ - t, v⁻¹, r) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact H.exists_eq hl ht.1 ht.2 hx
  · have ht' : Λ - t ∈ Ioo 0 Λ := ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
    have htime {t : ℝ} (ht : t ∈ Ioo 0 Λ) {v : Circle} {x : pantsPiece α hn}
        (hx : pantsProj x = productEnd l (t, v, r)) : pantsTime (pantsProj x).1 < Λ := by
      rw [hx]
      exact (pantsTime_pantsEnd l (p := (t, v)) ht.1).trans_lt ht.2
    obtain ⟨y, hy⟩ : ∃ y : pantsPiece α hn, pantsProj y = productEnd l (Λ - t, v⁻¹, r) :=
      RootData.surjective_proj (b := pantsRoots α) (productEnd l (Λ - t, v⁻¹, r))
    obtain ⟨x', h1, h2⟩ := H.exists_eq hl ht'.1 ht'.2 hy
    rw [sub_sub_cancel, inv_inv, ← hx] at h2
    obtain ⟨g, hg⟩ := RootData.proj_eq_iff.1 (show (pantsRoots α).proj x' = (pantsRoots α).proj x
      from h2)
    refine ⟨g • y, ?_, hy⟩
    rw [neg_neg, (H.isPartOn 1).map_smul g (htime ht' hy), ← h1, ← hg]
    exact ((H.isPartOn (-1)).map_smul g (htime ht (h2.trans hx))).symm

/-- The points of the product over a part of the plane which lie in the other copy. -/
private theorem IsPlanePart.exists_opposite [Nonempty R] (h : IsPlanePart d Λ σ φ)
    (H : IsJoinedPants hn X ψ Λ) (s : ℤˣ) {y : pantsPiece α hn} {l : Fin 3} (hl : l ≠ 0) {t : ℝ}
    (ht : 1 / 2 < t) (htΛ : t < Λ) {v : Circle} (hy : ((pantsProj y).1 : ℂ) = φ (edgePoint l t v)) :
    ∃ x, ψ (-s) (σ x) = ψ s y ∧
      K.planeBase hO x = (edgePoint l (Λ - t) v⁻¹, d (pantsProj y).2) := by
  have ht' : 0 < t := by linarith
  have h0 := sub_pos.2 htΛ
  obtain ⟨y', h1, h2⟩ := H.exists_opposite s hl ⟨ht', htΛ⟩ (v := v) (r := (pantsProj y).2)
    (Prod.ext (Subtype.ext (hy.trans (h.apply_edgePoint hl ht' v))) rfl)
  obtain ⟨x, hx, hx'⟩ := h.exists_lift y' ((h.edgePoint_mem_iff hl h0 v⁻¹).2 (by linarith)) (by
    rw [h.apply_edgePoint hl h0, h2]
    rfl)
  exact ⟨x, by rw [hx, h1], by rw [hx', h2]; rfl⟩

private theorem IsPlanePart.isDouble [Nonempty R] (h : IsPlanePart d Λ σ φ)
    (H : IsJoinedPants hn X ψ Λ) : K.IsDouble X (fun s => ψ s ∘ σ)
      (endNorm (1 / 2) * endNorm (Λ - 1 / 2)) (endNorm (1 / 2)) := by
  have hΛ := h.one_lt
  have h0 := endNorm_pos (1 / 2)
  have h1 := endNorm_pos (Λ - 1 / 2)
  have h2 : endNorm (Λ - 1 / 2) < endNorm (1 / 2) := by
    rw [endNorm_lt_iff]
    linarith
  have h3 := endNorm_lt (t := 1 / 2) (by norm_num)
  have h4 := lt_inv_endNorm (t := 1 / 2) (by norm_num)
  refine ⟨mul_pos h0 h1, ?_, h0, by linarith, fun w => ?_, fun s => Piece.isPartOn_univ.1
    ((H.isPartOn s).comp (Piece.isPartOn_univ.2 h.isPart) fun x _ => h.time_lt x), fun x hx => ?_,
    fun x hx => ?_, fun x y hxy => ?_, fun s U hU hUx => ?_, ?_⟩
  · rw [sq]
    exact mul_lt_mul_of_pos_left h2 h0
  · rw [mul_div_cancel_left₀ _ h0.ne', div_mul_cancel_left₀ h0.ne']
    exact h.mem_iff w
  · obtain ⟨t, v, -, h5⟩ := exists_edgePoint_one_eq (h.subset (planeBase_mem x)) hx.le
    rw [← h5, norm_edgePoint_one, endNorm_lt_iff] at hx
    have h6 := (h.edgePoint_mem_iff one_ne_zero (by linarith) v).1 (h5 ▸ planeBase_mem x)
    obtain ⟨y, hy, hy'⟩ := h.exists_opposite H 1 (y := σ x) one_ne_zero hx (by linarith)
      ((h.fst_eq x).trans (congrArg φ h5.symm))
    refine ⟨y, hy, hy'.trans ?_⟩
    rw [edgePoint_one_sub, h5, h.snd_eq]
  · obtain ⟨t, v, -, h5⟩ := exists_edgePoint_two_eq (h.subset (planeBase_mem x)) (by norm_num) hx.le
    rw [← h5, norm_edgePoint_two, inv_lt_inv₀ h0 (endNorm_pos t), endNorm_lt_iff] at hx
    have h6 := (h.edgePoint_mem_iff (by decide) (by linarith) v).1 (h5 ▸ planeBase_mem x)
    obtain ⟨y, hy, hy'⟩ := h.exists_opposite H 1 (y := σ x) (by decide) hx (by linarith)
      ((h.fst_eq x).trans (congrArg φ h5.symm))
    refine ⟨y, hy, hy'.trans ?_⟩
    rw [edgePoint_two_sub, h5, h.snd_eq]
  · obtain ⟨l, t, v, r, hl, ht, htΛ, hx, hy⟩ := H.exists_proj_eq (h.time_lt x) (h.time_lt y) hxy
    have ht' : 0 < Λ - t := sub_pos.2 htΛ
    have h5 : (K.planeBase hO x).1 = edgePoint l t v := h.injOn (h.subset (planeBase_mem x))
      (edgePoint_mem hl ht v) (by rw [← h.fst_eq, hx, h.apply_edgePoint hl ht]; rfl)
    have h6 : (K.planeBase hO y).1 = edgePoint l (Λ - t) v⁻¹ := h.injOn (h.subset (planeBase_mem y))
      (edgePoint_mem hl ht' v⁻¹) (by rw [← h.fst_eq, hy, h.apply_edgePoint hl ht']; rfl)
    have h7 : (K.planeBase hO y).2 = (K.planeBase hO x).2 := by
      rw [← h.snd_eq, ← h.snd_eq, hx, hy]
      rfl
    have h8 := (h.edgePoint_mem_iff hl ht' v⁻¹).1 (h6 ▸ planeBase_mem y)
    have h9 : endNorm t < endNorm (1 / 2) := by
      rw [endNorm_lt_iff]
      linarith
    obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
    · refine .inl ⟨?_, Prod.ext ?_ h7⟩
      · rwa [h5, norm_edgePoint_one]
      · rw [h6, h5, edgePoint_one_sub]
    · refine .inr ⟨?_, Prod.ext ?_ h7⟩
      · rw [h5, norm_edgePoint_two]
        exact inv_strictAnti₀ (endNorm_pos t) h9
      · rw [h6, h5, edgePoint_two_sub]
  · let V : Opens (pantsPiece α hn) := ⟨{y | pantsTime (pantsProj y).1 < 1},
      isOpen_lt (isNeckTimeFunction_pantsTime hn).contMDiff.continuous continuous_const⟩
    have hV (g : Fin 2 → ℤˣ) : ∀ y ∈ V, g • y ∈ V := fun _ hy => hy
    have h5 := Piece.isEmbedding_val U hU
    have h6 (x : U) : σ x ∈ V := by
      have h7 := hUx x x.2
      show pantsTime (pantsProj (σ x)).1 < 1
      rw [h.fst_eq]
      exact h.pantsTime_lt_one (h.subset (planeBase_mem _)) h7.1.le h7.2.le
    obtain ⟨h7, h8⟩ := (h.isPart.comp h5.isPart).codRestrict (h.carriesField.comp
      (h5.carriesField fun _ => rfl) h.isPart h5.isPart) V hV h6
    exact (H.carriesField s V hV fun y hy => hy).comp h8 (Piece.isPartOn_iff_isPart_restrict.1
      ((H.isPartOn s).mono V.2 hV fun y hy => lt_trans hy hΛ)) h7
  · obtain ⟨Z, ζ, hZ, hζ, hζ1, hζ2⟩ := H.exists_rest
    refine ⟨Z, ζ, hZ, hζ, fun p => or_iff_not_imp_left.2 fun hp => ?_, fun s => ?_,
      fun s z x hzx => ?_⟩
    · obtain ⟨s, y, hy, rfl⟩ := hζ2 p hp
      obtain ⟨w, hw, hwy⟩ := h.exists_eq (pantsProj y).1 (not_lt.1 fun h5 => hp <| by
        obtain ⟨t, v, ht, h6⟩ := exists_edgePoint_one_eq (pantsProj y).1.2
          (h5.le.trans exp_le_endNorm)
        have ht' : 0 < t := by linarith
        exact (hζ1 s y hy).2 ⟨t, v, (pantsProj y).2, ht', Prod.ext (Subtype.ext (h6.symm.trans
          (coe_pantsEnd 0 (p := (t, v)) ht').symm)) rfl⟩)
      by_cases hwO : w ∈ O
      · obtain ⟨x, hx, -⟩ := h.exists_lift y hwO hwy
        exact ⟨s, x, congrArg (ψ s) hx⟩
      · obtain ⟨l, hl, t, v, ht, rfl⟩ := h.exists_edgePoint_eq hw hwO
        have ht' : 0 < t := by linarith
        rw [← hwy, h.apply_edgePoint hl ht', pantsTime_pantsEnd l (p := (t, v)) ht'] at hy
        obtain ⟨x, hx, -⟩ := h.exists_opposite H s hl (by linarith) hy hwy.symm
        exact ⟨-s, x, hx⟩
    · obtain ⟨y, hy⟩ : ∃ y : pantsPiece α hn,
          pantsProj y = productEnd 0 (1 / 2, 1, Classical.arbitrary R) :=
        RootData.surjective_proj (b := pantsRoots α) _
      obtain ⟨w, hwO, hwy⟩ := h.exists_eq_pantsEnd 0 one_half_pos (by linarith) (fun _ => le_rfl) 1
      replace hwy : φ w = (pantsProj y).1 := by
        rw [hwy, hy]
        rfl
      obtain ⟨x, hx, -⟩ := h.exists_lift y hwO hwy
      obtain ⟨z, hz⟩ := (hζ1 s (σ x) (h.time_lt x)).2 ⟨1 / 2, 1, _, by norm_num, hx ▸ hy⟩
      exact ⟨z, x, hz⟩
    · obtain ⟨t, v, r, ht, h5⟩ := (hζ1 s (σ x) (h.time_lt x)).1 ⟨z, hzx⟩
      have h6 : ‖φ (K.planeBase hO x).1‖ < 1 / 16 := by
        rw [← h.fst_eq, h5]
        refine (congrArg norm (coe_pantsEnd 0 (p := (t, v)) ht)).trans_lt ?_
        exact (norm_endPoint_add t v).trans_lt (endNorm_lt ht)
      exact h.norm_mem h6

/-- **Joined products are a double** in the coordinates of the plane.  Surfaces in the ends of the
copies become fibres of the map to the plane, up to the time `1 / 2`. -/
theorem IsJoinedPants.exists_isDouble [Nonempty R] (H : IsJoinedPants hn X ψ Λ)
    (h : K.IsCopy α n u d) : ∃ (q ρ : ℝ) (O : Opens ℂ)
      (hO : IsPlaneLabelling ![fun w => 1 - w, fun w => w] O)
      (χ : ℤˣ → K.planePiece hO → X.toPiece), K.IsDouble X χ q ρ ∧
        ∀ (s : ℤˣ) (c : X.toPiece → ℂ),
          (∀ y, pantsTime (pantsProj y).1 < Λ → c (ψ s y) = (pantsProj y).1) →
          ∀ (p : Place X.toPiece) (l : Fin 3) (t : ℝ) (v : Circle), 0 < t → t < 1 / 2 →
            p.IsPoint c (ψ s '' {y | pantsTime (pantsProj y).1 < Λ}) (pantsEnd l (t, v)) →
            ∃ w ∈ O, ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹ ∧ p.IsPoint
              (Function.extend (χ s) (fun x => (K.planeBase hO x).1) 0) (range (χ s)) w := by
  obtain ⟨O, hO, σ, φ, hσ⟩ := h.exists_isPlanePart hn H.one_lt
  have hD := hσ.isDouble H
  refine ⟨_, _, O, hO, _, hD, fun s c hc p l t v ht ht' hp => ?_⟩
  have hΛ := H.one_lt
  obtain ⟨w, hwO, hwz⟩ := hσ.exists_eq_pantsEnd l ht (by linarith) (fun _ => ht'.le) v
  have h0 : endNorm (1 / 2) < ‖w‖ ∧ ‖w‖ < (endNorm (1 / 2))⁻¹ := by
    have h1 := endNorm_lt_iff.2 ht'
    rcases eq_or_ne l 0 with rfl | hl
    · refine hσ.norm_mem ?_
      rw [hwz, coe_pantsEnd 0 (p := (t, v)) ht]
      exact (norm_endPoint_add t v).trans_lt (endNorm_lt ht)
    · rw [hσ.injOn (hσ.subset hwO) (edgePoint_mem hl ht v)
        (hwz.trans (hσ.apply_edgePoint hl ht v).symm)]
      have h2 := endNorm_lt ht
      have h3 := lt_inv_endNorm ht
      have h4 := endNorm_lt one_half_pos
      have h5 := lt_inv_endNorm one_half_pos
      obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
      · rw [norm_edgePoint_one]
        exact ⟨h1, by linarith⟩
      · rw [norm_edgePoint_two]
        exact ⟨by linarith, inv_strictAnti₀ (endNorm_pos _) h1⟩
  obtain ⟨Q, L, hQ, hL, hL', hpQ⟩ := hp.exists_eq
  have h1 := (hD.isPart s).injective.extend_apply (fun x => (K.planeBase hO x).1) 0
  have h2 (x) : c (ψ s (σ x)) = φ (K.planeBase hO x).1 :=
    (hc _ (hσ.time_lt x)).trans (hσ.fst_eq x)
  have h3 : p.zeros = {x | x ∈ range (ψ s ∘ σ) ∧
      Function.extend (ψ s ∘ σ) (fun x => (K.planeBase hO x).1) 0 x = w} := by
    rw [hp.zeros_eq]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h3⟩
      obtain ⟨x, rfl, h4⟩ := hσ.exists_lift y hwO (hwz.trans (h3.symm.trans (hc y hy)))
      exact ⟨⟨x, rfl⟩, (h1 x).trans (congrArg Prod.fst h4)⟩
    · rintro ⟨⟨x, rfl⟩, h3⟩
      exact ⟨⟨σ x, hσ.time_lt x, rfl⟩, (h2 x).trans ((congrArg φ ((h1 x).symm.trans h3)).trans hwz)⟩
  have hw := hσ.subset hwO
  refine ⟨w, hwO, h0.1, h0.2, h3, Q ∘ φ, L.comp (fderiv ℝ φ w), (congrArg Q hwz).trans hQ,
    (hwz ▸ hL).comp w ((hσ.contDiffAt hw).differentiableAt (by simp)).hasFDerivAt, ?_,
    fun x hx => ?_⟩
  · have h4 := hσ.det_pos hw
    rw [planeDeriv, Matrix.det_fin_two_of] at h4
    rw [im_conj_apply_mul_apply] at hL' ⊢
    refine (mul_pos hL' (lt_of_lt_of_eq h4 ?_)).trans_eq (LinearMap.det_comp _ _).symm
    rw [← im_conj_apply_mul_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · filter_upwards [hpQ x hx, (hD.isPart s).isOpenEmbedding.isOpen_range.mem_nhds (h3.le hx).1]
    rintro _ h4 ⟨y, rfl⟩
    exact h4.trans (congrArg Q ((h2 y).trans (congrArg φ (h1 y).symm)))

end FurtherProofs.PropertyP
