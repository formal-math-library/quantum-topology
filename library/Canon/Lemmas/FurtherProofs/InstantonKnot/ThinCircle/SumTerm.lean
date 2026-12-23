/-
The derivative of the perturbation on the side of the cylinder of a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Index
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Heights
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Joining

/-!
# The perturbation on the side of the cylinder

On a sum along a circle let a connection be joined from a constant one on the side of the cylinder.
The derivative of the perturbation there is that of the perturbation on the cylinder at the constant
connection, for one-forms which vanish on a compact set.

## Main result

* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_isCompact_deriv_eq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace twistForm neckLeft neckLeft_eq_zero neckLeft_eq_one)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A a : M → FormSpace}

/-- On a compact set the derivative of a perturbation depends on the variation on a compact set. -/
theorem Perturbation.exists_isCompact_deriv_eq_zero (P : Perturbation F) {K : Set M}
    (hK : IsCompact K) : ∃ K', IsCompact K' ∧ ∀ A a, F.IsConnection A → F.IsConnection a →
      (∀ x ∈ K', a x = 0) → ∀ x ∈ K, P.deriv A a x = 0 := by
  obtain ⟨K', hK', hP⟩ := P.exists_isCompact hK
  refine ⟨K', hK', fun A a hA ha h x hx => ?_⟩
  have h1 := P.enorm_deriv_le x hA ha
  have h2 : P.majorant.toFun (fun _ => 0) x = 0 := by
    simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
  rwa [hP _ (fun _ => 0) (fun y hy => by rw [h y hy, enorm_zero]) hx, h2, nonpos_iff_eq_zero,
    enorm_eq_zero] at h1

/-- The derivative of the perturbation on the cylinder. -/
private theorem deriv_perturbation (A a : ℝ × N.Slice → FormSpace) (q : ℝ × N.Slice) :
    N.perturbation.deriv A a q =
      liftForm (N.term.deriv (timeSlice A q.1) (timeSlice a q.1) q.2) := one_smul ℝ _

/-- The derivative of a perturbation at a gauge transform on a slice of an end. -/
private theorem twistForm_deriv_eq {e : F.End (𝓡 3)} {R t : ℝ} {v : M → ℍ[ℝ]}
    (hP : e.IsSliceTermAfter P.toFun R) (hR : 0 ≤ R) (hA : F.IsConnection A) (ha : F.IsConnection a)
    (ht : R < e.toEnd.sign * t) {g : e.toEnd.Slice → ℍ[ℝ]} (hg : g ∈ e.bundle.gaugeGroup)
    {B b : e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : e.bundle.IsConnection B)
    (hb : e.bundle.IsConnection b) (hAB : e.slice A t = e.bundle.gaugeTransform g B)
    (hvg : ∀ y, v (e.toEnd.map (t, y)) = g y)
    (hab : ∀ y i, b y i = twistForm v (e.toEnd.map (t, y)) (a (e.toEnd.map (t, y))) i.succ)
    {y : e.toEnd.Slice} (hx : P.majorant.toFun (fun y => ‖a y‖ₑ) (e.toEnd.map (t, y)) ≠ ⊤) :
    twistForm v (e.toEnd.map (t, y)) (P.deriv A a (e.toEnd.map (t, y))) =
      liftForm (e.term.deriv B b y) := by
  have h0 (y) : g y ≠ 0 := ne_zero_of_mem_gaugeGroup hg y
  have h1 : e.slice a t = conjForm g b := funext fun y => PiLp.ext fun i => by
    show a (e.toEnd.map (t, y)) i.succ = (g y)⁻¹ * b y i * g y
    rw [hab, PropertyP.twistForm_apply, hvg]
    simp [mul_assoc, h0]
  rw [hP.deriv_eq hR hA ha ht hx, hAB, h1, e.term.deriv_gaugeTransform hB hb hg]
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · show v _ * 0 * (v _)⁻¹ = 0
    rw [mul_zero, zero_mul]
  · show v _ * ((g y)⁻¹ * e.term.deriv B b y i * g y) * (v _)⁻¹ = e.term.deriv B b y i
    rw [hvg]
    simp [mul_assoc, h0]

variable {L : Type*} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [IsManifold (𝓡 4) ∞ L] {T' : MetricFrame (𝓡 4) L 4}
  {ℓ c ρ r s : ℝ} {U : FlatTube T' ℓ c (-1) ρ} {S : CircleSum N.Slice L M U.map ℓ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {G : T.Stretch}
  {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace}
  {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {w : ℝ × N.Slice → ℍ[ℝ]} {v : M → ℍ[ℝ]}
  {lower : OpenPartialHomeomorph M (ℝ × N.Slice)} {h₁ : M → ℝ} {h₃ : ℝ × N.Slice → ℝ}

namespace CircleSum

/-- **The perturbation on the side of the cylinder** far out. -/
theorem IsSplit.exists_isCompact_deriv_eq (h : S.IsSplit W G Q F' Q') (hA : F.IsConnection A)
    (hB : N.bundle.IsConnection B)
    (hw : ∀ q ∈ S.outerPart, N.bundle.cylinder.IsSmoothAt w q ∧ ‖w q‖ = 1)
    (hwA : ∀ q ∈ S.outerPart, A (S.outer q) =
      N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B) q)
    (hl : IsLowerPart lower h₁ h₃) (hlS : lower.target ⊆ S.outerPart)
    (hle : EqOn lower.symm S.outer lower.target) (c₃ : Continuous h₃)
    (hbox : ∀ q ∉ tubeBox S.tube (S.size 2), h₃ q = -2)
    (hvw : ∀ x ∈ lower.source, v x = w (lower x)) {R : ℝ}
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) : ∃ K, IsCompact K ∧
      ∀ (a : M → FormSpace) (b : ℝ × N.Slice → FormSpace), F.IsConnection a →
        N.bundle.cylinder.IsConnection b → (∀ x ∈ K, a x = 0) →
        (∀ q, b q = neckLeft (h₃ q) • twistForm v (lower.symm q) (a (lower.symm q))) →
        ∀ q, (q ∈ lower.target → P.majorant.toFun (fun y => ‖a y‖ₑ) (lower.symm q) ≠ ⊤) →
          N.perturbation.deriv (pathForm fun _ => B) b q =
            neckLeft (h₃ q) • twistForm v (lower.symm q) (P.deriv A a (lower.symm q)) := by
  obtain ⟨a₀, ha₀, hel, her⟩ := h.exists_endAt_eq
  have ha₀' : 0 < a₀ :=
    S.size_pos.trans ((S.strictMono_size (by decide : (0 : Fin 3) < 2)).trans ha₀)
  have hlt {q : ℝ × N.Slice} (hq : h₃ q ≤ 1 / 2) : q ∈ lower.target :=
    hl.target_eq.ge (hq.trans_lt (by norm_num))
  set t₀ := |R| + a₀ with ht₀
  have hK₁ : IsCompact (lower.symm '' {q | |q.1| ≤ t₀ ∧ h₃ q ≤ 1 / 2}) := by
    refine IsCompact.image_of_continuousOn ?_ (lower.continuousOn_symm.mono fun q hq => hlt hq.2)
    refine ((isCompact_Icc (a := -t₀) (b := t₀)).prod isCompact_univ).of_isClosed_subset
      ((isClosed_le continuous_fst.abs continuous_const).inter (isClosed_le c₃ continuous_const))
        fun q hq => ⟨abs_le.1 hq.1, mem_univ _⟩
  obtain ⟨K₂, hK₂, hPK⟩ := P.exists_isCompact_deriv_eq_zero hK₁
  refine ⟨_, hK₁.union hK₂, fun a b ha hb haK hab q hq => ?_⟩
  rw [deriv_perturbation]
  rcases le_or_gt |q.1| t₀ with hqt | hqt
  · have h1 : timeSlice b q.1 = 0 := funext fun y => PiLp.ext fun i => by
      show b (q.1, y) i.succ = 0
      rw [hab]
      rcases le_total (h₃ (q.1, y)) (1 / 2) with h2 | h2
      · rw [haK _ (.inl ⟨(q.1, y), ⟨hqt, h2⟩, rfl⟩), map_zero, smul_zero, PiLp.zero_apply]
      · rw [neckLeft_eq_zero h2, zero_smul, PiLp.zero_apply]
    have h2 : N.term.deriv (timeSlice (pathForm fun _ => B) q.1) (timeSlice b q.1) q.2 = 0 := by
      have h3 := N.term.deriv_smul 0 (A := B) hB (hb.isConnectionPath_timeSlice.isConnection q.1)
      rw [h1, smul_zero, zero_smul] at h3
      rw [h1]
      exact congrFun h3 q.2
    rw [h2]
    refine Eq.trans (b := 0) (PiLp.ext (Fin.cases rfl fun _ => rfl)) (Eq.symm ?_)
    rcases le_total (h₃ q) (1 / 2) with h3 | h3
    · rw [hPK A a hA ha (fun y hy => haK y (.inr hy)) _ ⟨q, ⟨hqt, h3⟩, rfl⟩, map_zero, smul_zero]
    · rw [neckLeft_eq_zero h3, zero_smul]
  · have hq0 : a₀ ≤ |q.1| := (le_add_of_nonneg_left (abs_nonneg R)).trans hqt.le
    have hbox' (y : N.Slice) : h₃ (q.1, y) = -2 := hbox _ fun h1 => (ha₀.trans_le hq0).not_ge h1.1
    have hy (y : N.Slice) : (q.1, y) ∈ lower.target := hlt (by rw [hbox']; norm_num)
    have hχ (y : N.Slice) : neckLeft (h₃ (q.1, y)) = 1 := by
      rw [hbox']
      exact neckLeft_eq_one (by norm_num)
    have hg : (fun y => w (q.1, y)) ∈ N.bundle.gaugeGroup :=
      ⟨MetricBundle.isSmooth_iff.2 fun y => (hw _ (hlS (hy y))).1.slice,
        fun y => (hw _ (hlS (hy y))).2⟩
    have hAB (y : N.Slice) (i : Fin 3) : A (S.outer (q.1, y)) i.succ =
        N.bundle.gaugeTransform (fun y => w (q.1, y)) B y i := by
      rw [hwA _ (hlS (hy y)), gaugeTransform_apply, gaugeTransform_apply]
      exact congrArg (fun p => _ + (w (q.1, y))⁻¹ * p)
        (MetricBundle.cylinder_deriv_succ (hw _ (hlS (hy y))).1.isDiffAt i)
    have hvg (y : N.Slice) : v (S.outer (q.1, y)) = w (q.1, y) := by
      rw [← hle (hy y), hvw _ (lower.map_target (hy y)), lower.right_inv (hy y)]
    have hab' (y : N.Slice) (i : Fin 3) : timeSlice b q.1 y i =
        twistForm v (S.outer (q.1, y)) (a (S.outer (q.1, y))) i.succ := by
      show b (q.1, y) i.succ = _
      rw [hab, hχ, one_smul, hle (hy y)]
    have hb' := hb.isConnectionPath_timeSlice.isConnection q.1
    have hP' (k) : (W.toEnd k).IsSliceTermAfter P.toFun |R| := fun A hA t y ht =>
      hP k A hA t y ((le_abs_self R).trans_lt ht)
    have hqx : lower.symm q = S.outer (q.1, q.2) := hle (hy q.2)
    rw [show neckLeft (h₃ q) = 1 from hχ q.2, one_smul, hqx]
    have hm := hq (hy q.2)
    rw [hqx] at hm
    refine Eq.symm ?_
    rcases le_or_gt 0 q.1 with h1 | h1
    · rw [abs_of_nonneg h1] at hqt
      have ht : |R| < q.1 - a₀ := by linarith
      have h2 (y : N.Slice) : (W.toEnd (.inr 0)).toEnd.map (q.1 - a₀, y) = S.outer (q.1, y) :=
        (her _ ((abs_nonneg R).trans_lt ht) y).trans
          (congrArg (fun s => S.outer (s, y)) (sub_add_cancel _ _))
      have h3 := twistForm_deriv_eq (e := W.toEnd (.inr 0)) (v := v) (t := q.1 - a₀) (y := q.2)
        (hP' _) (abs_nonneg R) hA ha (ht.trans_eq (one_mul _).symm) hg hB hb'
        (funext fun y => PiLp.ext fun i => (congrArg (fun x => A x i.succ) (h2 y)).trans (hAB y i))
        (fun y => (congrArg v (h2 y)).trans (hvg y)) (fun y i => (hab' y i).trans
          (congrArg (fun x => twistForm v x (a x) i.succ) (h2 y).symm))
        (by rwa [h2 q.2])
      rw [h2 q.2] at h3
      exact h3
    · rw [abs_of_neg h1] at hqt
      have ht : |R| < -1 * (q.1 + a₀) := by linarith
      have h2 (y : N.Slice) : (W.toEnd (.inl 0)).toEnd.map (q.1 + a₀, y) = S.outer (q.1, y) :=
        (hel _ (by linarith [abs_nonneg R]) y).trans
          (congrArg (fun s => S.outer (s, y)) (add_sub_cancel_right _ _))
      have h3 := twistForm_deriv_eq (e := W.toEnd (.inl 0)) (v := v) (t := q.1 + a₀) (y := q.2)
        (hP' _) (abs_nonneg R) hA ha ht hg hB hb'
        (funext fun y => PiLp.ext fun i => (congrArg (fun x => A x i.succ) (h2 y)).trans (hAB y i))
        (fun y => (congrArg v (h2 y)).trans (hvg y)) (fun y i => (hab' y i).trans
          (congrArg (fun x => twistForm v x (a x) i.succ) (h2 y).symm))
        (by rwa [h2 q.2])
      rw [h2 q.2] at h3
      exact h3

end CircleSum

end FurtherProofs.InstantonKnot
