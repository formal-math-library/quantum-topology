/-
Functions of borders over the ends of a cobordism of singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.PlacedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BifoldOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PointValues
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FasterForms
import Canon.Lemmas.FurtherProofs.SingularSigns.PlacedPaths
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSequences
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSizes

/-!
# Functions which are placed on the ends

One-forms over a cobordism with data of singular instanton homology are read far out on the ends, as
paths of pairs, and evaluated at points.  Over the orbifold with its ends these functions belong to
the cylinder over the end, up to a positive factor.

## Main results

* `FarTopology.Excision.CobordismData.comp_readBack_mem`: evaluations at points.
* `FarTopology.Excision.CobordismData.IsWeighted.exists_abs_readBack_le`: **they are bounded.**
* `FarTopology.Excision.CobordismData.IsWeighted.exists_readBack`: their values on placed paths.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology
open Filter Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm consForm fasterPart fasterPart_le)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- Numbers which are bounded by the values far out on an end of the forms with a given limit. -/
private theorem exists_le_limitSize (W : F.Ends N ε) (e : κ) (p : ℝ × (N e).Slice) (K : ℝ≥0)
    {d : ℝ} (hd : 0 < d) : ∃ C, ∀ᶠ r : Ioi (0 : ℝ) in atTop,
      ∀ (J : limitSpace W.formJet (W.formSize 5)) (a : ℝ),
        (∀ w, TendsToBy W.formJet (W.formSize 5) w J → ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 a) ∧
          ∀ n, b n ≤ K * ‖(w n).1 (W.place e r p)‖) →
        a ≤ d * limitSize W.formJet (W.formSize 5) J + C * ‖((W.pieces e r).cut J).2‖ := by
  obtain ⟨C, hC⟩ := W.exists_norm_place_le e p (d := d / (K + 1)) (by positivity)
  refine ⟨K * C, hC.mono fun r hr J a h => ?_⟩
  suffices H : ∀ s ∈ Ioi (limitSize W.formJet (W.formSize 5) J),
      a ≤ d * s + K * C * ‖((W.pieces e r).cut J).2‖ by
    have h1 : Continuous fun s => d * s + K * C * ‖((W.pieces e r).cut J).2‖ := by fun_prop
    exact ge_of_tendsto ((h1.tendsto _).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall H)
  intro s hs
  obtain ⟨w, hw, hws⟩ := exists_tendsToBy hs
  obtain ⟨b, hb, hbw⟩ := h w hw
  have h1 : Tendsto (fun n => ‖((W.pieces e r).cut (W.formJet (w n))).2‖) atTop
      (𝓝 ‖((W.pieces e r).cut J).2‖) :=
    ((continuous_snd.comp (W.pieces e r).cut.continuous).norm.tendsto _).comp hw.tendsto
  refine le_of_tendsto_of_tendsto hb ((h1.const_mul (K * C)).const_add (d * s)) ?_
  filter_upwards [hws] with n hn
  refine (hbw n).trans ((mul_le_mul_of_nonneg_left (hr (w n)) K.coe_nonneg).trans ?_)
  rw [mul_add, mul_assoc]
  refine add_le_add_left ?_ _
  rw [div_mul_eq_mul_div, mul_div_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (apply_nonneg _ _)
    (div_le_one_of_le₀ (by linarith) (by positivity))).trans hn.le) hd.le

end FurtherProofs.Orbifold.QuaternionBundle.Ends

namespace FarTopology.Excision

/-- Evaluations of one-forms on an end are evaluations. -/
private theorem comp_oneFormPath_mem {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
    {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W}
    {T : Set ℝ} {e : CylindricalEnd g g₃ collar T} {q : PairPaths A₃ → ℝ}
    (hq : q ∈ pointEvaluations A₃) (hT : T.Nonempty) {r s : ℝ → ℝ} (hr : ∀ t, s t ∉ T → r t = 0) :
    (fun u => q fun t => r t • e.oneFormPath u (s t)) ∈ oneFormEvals A := by
  obtain ⟨t, i, x, a, b, hx, rfl⟩ := hq
  obtain ⟨s₀, hs₀, h⟩ : ∃ s₀ ∈ T, r t = 0 ∨ s₀ = s t := by
    by_cases h : s t ∈ T
    · exact ⟨_, h, .inr rfl⟩
    · exact ⟨_, hT.some_mem, .inl (hr t h)⟩
  refine ⟨e.index i, timeCons s₀ x, fun μ => r t • (Fin.cons a b : Fin 4 → End3) μ, ?_,
    funext fun u => ?_⟩
  · rw [e.domain_index]
    exact ⟨hs₀, hx⟩
  · have h1 (μ : Fin 4) (b : End3) : innerEnd (r t • u (e.index i) (timeCons (s t) x) μ) b =
        innerEnd (u (e.index i) (timeCons s₀ x) μ) (r t • b) := by
      rw [GaugeAnalysis.innerEnd_smul_left, GaugeAnalysis.innerEnd_smul_right]
      rcases h with h | rfl
      · rw [h, zero_mul, zero_mul]
      · rfl
    exact (congrArg₂ (· + ·) (h1 0 a) (Finset.sum_congr rfl fun μ _ => h1 μ.succ (b μ))).trans
      (Fin.sum_univ_succ fun μ => innerEnd (u (e.index i) (timeCons s₀ x) μ)
        (r t • (Fin.cons a b : Fin 4 → End3) μ)).symm

namespace CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (E.slices α β e).quaternions}
  {δ : ℝ} [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}
  {e : Fin 1 ⊕ Fin 1} {ξ : OrbifoldField (E.slices α β e).metric} {w : Set (E.slices α β e).Space}
  {π : InstantonWeb.Perturbation (E.slices α β e).atlas univ w}
  {L : SpinLift (E.slices α β e).bundle (univ \ ((E.slices α β e).singular ∪ w))}

omit [MeasurableSpace W] [BorelSpace W] [LindelofSpace W] in
/-- Evaluations of one-forms which are read back are evaluations. -/
theorem comp_readBack_mem {q : PairPaths (E.slices α β e).atlas → ℝ}
    (hq : q ∈ pointEvaluations (E.slices α β e).atlas) (T : ℝ) :
    (fun u => q (E.readBack α β e T u)) ∈ oneFormEvals E.atlas := by
  rcases e with e | e
  · exact comp_oneFormPath_mem hq ⟨-2, show (-2 : ℝ) < -1 by norm_num⟩ (s := fun t => t - T)
      (r := fun t => Real.smoothTransition (-(t - T) - 2)) fun t ht =>
        Real.smoothTransition.zero_of_nonpos (by linarith [notMem_Iio.1 ht])
  · exact comp_oneFormPath_mem hq ⟨2, show (1 : ℝ) < 2 by norm_num⟩ (s := fun t => t - -T)
      (r := fun t => Real.smoothTransition (t - -T - 2)) fun t ht =>
        Real.smoothTransition.zero_of_nonpos (by linarith [notMem_Ioi.1 ht])

omit [MeasurableSpace W] [BorelSpace W] [LindelofSpace W] in
/-- A one-form which is read back from a late time. -/
private theorem readBack_apply (hα : E.leftEnd.IsAsymptotic c α (Iic (-2)))
    (hβ : E.rightEnd.IsAsymptotic c β (Ici 2)) (e : Fin 1 ⊕ Fin 1) {T t s : ℝ}
    (hs : t + Sum.elim (fun _ => -1) (fun _ => 1) e * T = s)
    (hs3 : 3 ≤ Sum.elim (fun _ => -1) (fun _ => 1) e * s) (u : FrameOneForm E.atlas) :
    E.readBack α β e T u t = (timePart ((E.bifoldEnds hα hβ).index e) u s,
      slicePart ((E.bifoldEnds hα hβ).index e) u s) := by
  subst hs
  rcases e with e | e
  · have h1 : t + -1 * T = t - T := by ring
    have h2 : 3 ≤ -1 * (t + -1 * T) := hs3
    show Real.smoothTransition (-(t - T) - 2) • E.leftEnd.oneFormPath u (t - T) =
      E.leftEnd.oneFormPath u (t + -1 * T)
    rw [h1, Real.smoothTransition.one_of_one_le (by linarith)]
    exact Prod.ext (funext fun _ => funext fun _ => one_smul ℝ _)
      (funext fun _ => funext fun _ => funext fun _ => one_smul ℝ _)
  · have h1 : t + 1 * T = t - -T := by ring
    have h2 : 3 ≤ 1 * (t + 1 * T) := hs3
    show Real.smoothTransition (t - -T - 2) • E.rightEnd.oneFormPath u (t - -T) =
      E.rightEnd.oneFormPath u (t + 1 * T)
    rw [h1, Real.smoothTransition.one_of_one_le (by linarith)]
    exact Prod.ext (funext fun _ => funext fun _ => one_smul ℝ _)
      (funext fun _ => funext fun _ => funext fun _ => one_smul ℝ _)

omit [MeasurableSpace W] [BorelSpace W] [LindelofSpace W] in
/-- The time on an end. -/
private theorem time_collar (hα : E.leftEnd.IsAsymptotic c α (Iic (-2)))
    (hβ : E.rightEnd.IsAsymptotic c β (Ici 2)) (e : Fin 1 ⊕ Fin 1) {s : ℝ}
    (hs2 : 2 ≤ Sum.elim (fun _ => -1) (fun _ => 1) e * s) (y : (E.slices α β e).Space) :
    time left right ((E.bifoldEnds hα hβ).collar e (s, y)) = s := by
  rcases e with e | e
  · have h2 : 2 ≤ -1 * s := hs2
    exact time_left E.isEndPair.1 E.leftEnd.injOn (by linarith) y
  · have h2 : 2 ≤ 1 * s := hs2
    exact time_right E.isEndPair.1 E.rightEnd.injOn (by linarith) y

omit [MeasurableSpace W] [BorelSpace W] in
/-- **Smooth one-forms which are read back** are evaluated over the orbifold. -/
private theorem exists_place (m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ)
    (η : ℝ) {q : PairPaths (E.slices α β e).atlas → ℝ}
    (hq : q ∈ pointEvaluations (E.slices α β e).atlas) :
    ∃ (p : ℝ × ((E.slices α β e).datum (S e)).Slice) (L : FormSpace →L[ℝ] ℝ),
      (∀ u : PairPaths (E.slices α β e).atlas, u p.1 ∈ GaugeAnalysis.pairForms (E.slices α β e).bundle →
        q u = L (Real.exp (η * p.1) • consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (u p.1).1 p.2,
          toForm (E.slices α β e).metric (E.slices α β e).convex_domain (u p.1).2 p.2)))) ∧
      ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ v, c.bundle.IsOneForm v →
        q (E.readBack α β e (2 * r + 4 + δ) v) = moveFactor η e (2 * r + 4 + δ) *
          L (Real.exp (η * time left right (m.ends.place e r p)) •
            m.read v (m.ends.place e r p)) := by
  obtain ⟨t, y, L, hL⟩ := exists_eq_consForm (P := (E.slices α β e).bundle)
    (E.slices α β e).metric (E.slices α β e).convex_domain hq
  refine ⟨(t, y), Real.exp (-(η * t)) • L, fun u hu => ?_, ?_⟩
  · refine (hL u hu).trans ?_
    rw [map_smul, smul_apply, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  · filter_upwards [eventually_gt_atTop (⟨max (|t| + |δ|) 1, by simp⟩ : Ioi (0 : ℝ))] with r h0 v hv
    let D := E.bifoldEnds hα hβ
    have h3 : -|t| ≤ Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) e * t := by
      rcases e with e | e
      · exact (neg_le_neg (le_abs_self t)).trans_eq (neg_one_mul t).symm
      · exact (neg_abs_le t).trans_eq (one_mul t).symm
    set ε : ℝ := Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) e with hε
    have h1 : ε * ε = 1 := D.sign_mul_self e
    have h2 : |t| + |δ| < r := (le_max_left _ _).trans_lt h0
    set s := t + ε * (2 * r + 4 + δ) with hs
    have h4 : ε * s = ε * t + (2 * r + 4 + δ) := by
      rw [hs, mul_add, ← mul_assoc, h1, one_mul]
    have h5 : 3 ≤ ε * s := by linarith [neg_abs_le δ, r.2.out]
    have h6 : 0 < ε * (t + ε * (2 * r + 3)) := by
      rw [mul_add, ← mul_assoc, h1, one_mul]
      linarith [abs_nonneg δ, r.2.out]
    have h7 : D.time δ e (t + ε * (2 * r + 3)) = s := by
      show t + ε * (2 * r + 3) + ε * (1 + δ) = s
      rw [hs]
      ring
    have h8 := readBack_apply hα hβ e hs.symm h5 v
    have h9 := m.formMap_toForm e (t + ε * (2 * r + 3), y) hv h6
    have h10 := m.map_eq e (t + ε * (2 * r + 3), y) h6
    have h11 := (D.isPiece e).isOneForm_slicePart (D.isPullBack e) (show 1 < ε * s by linarith) hv
    have h12 := time_collar hα hβ e (show 2 ≤ ε * s by linarith) y
    rw [h7] at h9 h10
    have h13 := hL (E.readBack α β e (2 * r + 4 + δ) v) (by rw [h8]; exact h11)
    rw [h8] at h13
    have h14 {τ : ℝ} {z z' : FormSpace} (hτ : τ = s) (hz : z' = z) :
        L z = moveFactor η e (2 * r + 4 + δ) *
          (Real.exp (-(η * t)) • L) (Real.exp (η * τ) • z') := by
      subst hτ hz
      rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, moveFactor,
        ← Real.exp_add, ← Real.exp_add, hs, ← hε,
        show -(η * ε * (2 * r + 4 + δ)) + η * (t + ε * (2 * r + 4 + δ)) + -(η * t) = 0 by ring,
        Real.exp_zero, one_mul]
    exact h13.trans (h14 ((congrArg (time left right) h10).trans h12) h9)

omit [MeasurableSpace W] [BorelSpace W] [LindelofSpace W] in
/-- Evaluations of limits. -/
private theorem tendsto_readBack {v : ℕ → FrameOneForm E.atlas} {u : FrameOneForm E.atlas}
    (h : TendsToC1 v u) {q : PairPaths (E.slices α β e).atlas → ℝ}
    (hq : q ∈ pointEvaluations (E.slices α β e).atlas) (T : ℝ) :
    Tendsto (fun n => q (E.readBack α β e T (v n))) atTop (𝓝 (q (E.readBack α β e T u))) := by
  obtain ⟨i, z, b, hz, h1⟩ := comp_readBack_mem hq T
  have h2 := (h i {z} (singleton_subset_iff.2 hz) isCompact_singleton).1.tendsto_at rfl
  have h3 : Continuous fun a : Fin 4 → End3 => ∑ μ, innerEnd (a μ) (b μ) :=
    continuous_finsetSum _ fun μ _ =>
      (GaugeAnalysis.innerEndLeft (b μ)).continuous_of_finiteDimensional.comp (continuous_apply μ)
  have h4 := ((h3.tendsto (u i z)).comp h2).congr fun n => (congrFun h1 (v n)).symm
  exact h4.trans_eq (congrArg 𝓝 (congrFun h1 u).symm)

omit [MeasurableSpace W] [BorelSpace W] in
/-- Forms which decay over the orbifold as one-forms on the cobordism. -/
private theorem exists_read (η : ℝ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right))
    (w : m.ends.decayingForms) : ∃ v, c.bundle.IsOneForm v ∧
      ∀ x, w.1 x = Real.exp (η * time left right x) • m.read v x := by
  have he : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas)
      fun x => Real.exp (-η * time left right x) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hτ)
  obtain ⟨v, hv, hvw⟩ := m.exists_read_eq (w.2.1.smul he)
  refine ⟨v, hv, fun x => ?_⟩
  rw [hvw, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]

variable (hR : IsWeighted m η R) (hδ : 1 ≤ δ) {k : Fin 1 ⊕ Fin 1 → ℝ}
  (hτ : m.ends.IsClock (time left right) k)
include hδ hτ

include hR in
/-- Evaluations of one-forms which are read back are limits of numbers which are bounded over the
orbifold. -/
private theorem IsWeighted.exists_tendsto_abs {q : PairPaths (E.slices α β e).atlas → ℝ}
    (hq : q ∈ pointEvaluations (E.slices α β e).atlas) :
    ∃ (p : ℝ × ((E.slices α β e).datum (S e)).Slice) (K : ℝ≥0), ∀ᶠ r : Ioi (0 : ℝ) in atTop,
      ∀ (u : U) (w : ℕ → m.ends.decayingForms),
        TendsToBy m.ends.formJet (m.ends.formSize 5) w (R.emb u) → ∃ b : ℕ → ℝ,
          Tendsto b atTop (𝓝 (|q (E.readBack α β e (2 * r + 4 + δ) u)| /
            moveFactor η e (2 * r + 4 + δ))) ∧
          ∀ n, b n ≤ K * ‖(w n).1 (m.ends.place e r p)‖ := by
  obtain ⟨p, L, -, hL⟩ := exists_place m η hq
  refine ⟨p, ‖L‖₊, hL.mono fun r h1 u w hw => ?_⟩
  have hm : 0 < moveFactor η e (2 * r + 4 + δ) := Real.exp_pos _
  choose v hv hvw using fun n => exists_read η hτ.contMDiff (w n)
  have h3 := tendsto_readBack (hR.tendsToC1 (zero_le_one.trans hδ) hτ.contMDiff hv hvw hw) hq
    (2 * r + 4 + δ)
  refine ⟨_, h3.abs.div_const _, fun n => ?_⟩
  rw [h1 (v n) (hv n), ← hvw, abs_mul, abs_of_pos hm, mul_div_cancel_left₀ _ hm.ne']
  exact L.le_opNorm _

/-- **The functions** of a border which is placed on an end are bounded. -/
theorem IsWeighted.exists_abs_readBack_le {q : PairPaths (E.slices α β e).atlas → ℝ}
    (hq : q ∈ pointEvaluations (E.slices α β e).atlas) {d : ℝ} (hd : 0 < d) :
    ∃ C, ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ u : U, |q (E.readBack α β e (2 * r + 4 + δ) u)| ≤
      moveFactor η e (2 * r + 4 + δ) *
        (d * hR.formSize u + C * ‖((m.ends.pieces e r).cut (R.emb u)).2‖) := by
  have h := hR.exists_tendsto_abs hδ hτ hq
  exact (QuaternionBundle.Ends.exists_le_limitSize m.ends e h.choose
    h.choose_spec.choose hd).imp fun C hC => (hC.and h.choose_spec.choose_spec).mono
      fun r hr u => (div_le_iff₀' (Real.exp_pos _)).1 (hr.1 ⟨R.emb u, _⟩ _ (hr.2 u))

omit hδ hτ in
/-- Forms which decay over the orbifold are unknowns. -/
private theorem IsWeighted.exists_emb_eq (w : m.ends.decayingForms) :
    ∃ u : U, R.emb u = m.ends.formJet w ∧ hR.formSize u ≤ m.ends.formSize 5 w := by
  have h1 : TendsToBy m.ends.formJet (m.ends.formSize 5) (fun _ => w) (m.ends.formJet w) :=
    ⟨tendsto_const_nhds, by simp⟩
  obtain ⟨u, hu⟩ : m.ends.formJet w ∈ R.emb.range := hR.range_emb ▸ ⟨_, h1⟩
  rw [← show R.emb u = m.ends.formJet w from hu] at h1
  exact ⟨u, hu, limitSize_le h1 tendsto_const_nhds⟩

include hR in
/-- These unknowns are evaluated over the orbifold. -/
private theorem IsWeighted.exists_place {q : PairPaths (E.slices α β e).atlas → ℝ}
    (hq : q ∈ pointEvaluations (E.slices α β e).atlas) :
    ∃ (p : ℝ × ((E.slices α β e).datum (S e)).Slice) (L : FormSpace →L[ℝ] ℝ),
      (∀ u : PairPaths (E.slices α β e).atlas, u p.1 ∈ GaugeAnalysis.pairForms (E.slices α β e).bundle →
        q u = L (Real.exp (η * p.1) • consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (u p.1).1 p.2,
          toForm (E.slices α β e).metric (E.slices α β e).convex_domain (u p.1).2 p.2)))) ∧
      ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ (u : U) (w : m.ends.decayingForms),
        R.emb u = m.ends.formJet w → q (E.readBack α β e (2 * r + 4 + δ) u) =
          moveFactor η e (2 * r + 4 + δ) * L (w.1 (m.ends.place e r p)) := by
  obtain ⟨p, L, h1, h2⟩ := CobordismData.exists_place m η hq
  refine ⟨p, L, h1, h2.mono fun r hr u w hu => ?_⟩
  obtain ⟨v, hv, hw⟩ := exists_read η hτ.contMDiff w
  have h3 : TendsToBy m.ends.formJet (m.ends.formSize 5) (fun _ => w) (R.emb u) :=
    ⟨hu ▸ tendsto_const_nhds, by simp⟩
  rw [hw, ← hr v hv]
  exact tendsto_nhds_unique (tendsto_readBack (hR.tendsToC1 (zero_le_one.trans hδ) hτ.contMDiff
      (fun _ => hv) (fun _ => hw) h3) hq _) tendsto_const_nhds

/-- **The functions** of a border which is placed on an end, on a path which is placed there. -/
theorem IsWeighted.exists_readBack (hη : 0 < η)
    (hS : IsTermOf (E.slices α β e).metric (E.slices α β e).isOriented
      (E.slices α β e).convex_domain π L (E.slices α β e).isConnection (S e))
    (v : fasterPart ((E.slices α β e).datum (S e)).solvableOperator
      (BifoldSlice.slowOperators ξ hS).path η) {x}
    (hx : ((BifoldSlice.slowOperators ξ hS).fasterSpaces hη).incl x =
      ((BifoldSlice.slowOperators ξ hS).fasterSpaces hη).value v) :
    ∃ u : Ioi (0 : ℝ) → U, (∃ C, ∀ᶠ r in atTop, hR.formSize (u r) ≤ C) ∧
      Tendsto (fun r => R.emb (u r) -
        (m.ends.pieces e r).glue (0, (E.slices α β e).quaternions.toPairJets.symm x)) atTop (𝓝 0) ∧
      ∀ q ∈ pointEvaluations (E.slices α β e).atlas, Tendsto (fun r : Ioi (0 : ℝ) =>
        (moveFactor η e (2 * r + 4 + δ))⁻¹ * q (E.readBack α β e (2 * r + 4 + δ) (u r))) atTop
          (𝓝 (q v)) := by
  have h1 := SlowOperators.exists_fasterForm (BifoldSlice.slowOperators ξ hS) hη v hx
  have h2 := m.ends.exists_placed e h1.choose
  have h3 (r : Ioi (0 : ℝ)) := hR.exists_emb_eq (h2.choose r)
  refine ⟨fun r => (h3 r).choose, ?_, ?_, fun q hq => ?_⟩
  · exact h2.choose_spec.1.imp fun C hC => hC.mono fun r hr => (h3 r).choose_spec.2.trans hr
  · refine h2.choose_spec.2.1.congr fun r => ?_
    exact congrArg₂ (· - ·) (h3 r).choose_spec.1.symm
      (congrArg (fun J => (m.ends.pieces e r).glue (0, J)) h1.choose_spec.2)
  · have h4 := hR.exists_place hδ hτ hq
    have h5 := (h4.choose_spec.choose.continuous.tendsto _).comp
      (h2.choose_spec.2.2 h4.choose)
    refine Tendsto.congr' (h4.choose_spec.choose_spec.2.mono fun r hr => ?_)
      (h5.trans_eq (congrArg 𝓝 ?_))
    · exact ((inv_mul_eq_iff_eq_mul₀ (Real.exp_ne_zero _)).2 (hr _ _ (h3 r).choose_spec.1)).symm
    · have h6 := apply_mem_pairForms
        (⟨v, fasterPart_le v.2⟩ : orientingSubmodule (E.slices α β e).bundle)
      refine (congrArg _ ((h1.choose_spec.1 _).trans ?_)).trans
        (h4.choose_spec.choose_spec.1 v (h6 _)).symm
      exact map_smul (consForm 3 ℍ[ℝ]) _ _

end CobordismData

end FarTopology.Excision
