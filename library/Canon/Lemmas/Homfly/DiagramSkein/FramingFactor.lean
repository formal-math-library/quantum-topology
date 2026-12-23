/-
Framed links with cores that move into each other over a plane region differ by a factor.
-/
import Canon.Lemmas.BareCurves.FramingTurns
import Canon.Lemmas.Homfly.CrossingCurlForms
import Canon.Lemmas.Homfly.DiagramSkein.JoinedLinks
import Mathlib.Topology.Connected.Clopen

/-!
# The factor of a framing

The cores of two framed links over a plane region are joined by a family of links over the region.
Then the classes of the framed links in the skein differ by the factor `x v⁻¹`, to the power of the
difference of their writhes.

## Main definitions and results

* `Homfly.unitCurves L`: the curves of a link, with period `1`.
* `Homfly.exists_field_of_linkFamily`: a field moves along with a family of links.
* `Homfly.mk_eq_of_fields`: two fields along the same curves.
* `Homfly.HasCore L K`, `Homfly.mk_eq_of_hasCore`: the curves of a framed link, and two framed links
  with joined curves.
-/

open Set Filter SkeinStructure.BandBridge Knot
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace Homfly

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {n : ℕ} {γ f : Fin n → ℝ → R3}

/-- The normal part of a field gives the same class. -/
theorem exists_normal_field (h : IsCurvesIn F γ f) :
    ∃ g, ∃ hg : IsCurvesIn F γ g, (∀ i t, ⟪deriv (γ i) t, g i t⟫_ℝ = 0) ∧
      curveClass F γ f h = curveClass F γ g hg := by
  have e0 : ∀ i t, Writhe.turn γ f 0 i t = normalPart (deriv (γ i) t) (f i t) := fun i t => by
    simp [Writhe.turn, normalRot_zero]
  have e1 : ∀ i t, ∃ b : ℝ, Writhe.turn γ f 0 i t = f i t + b • deriv (γ i) t := fun i t =>
    ⟨_, by rw [e0, normalPart, sub_eq_add_neg, ← neg_smul]⟩
  refine ⟨Writhe.turn γ f 0, BareCurves.isCurvesIn_turn h (fun _ => contDiff_const) (k := 0)
    fun i t => by simp, fun i t => ?_, curveClass_eq_of_points (iUnion_congr fun i =>
      (framedPointsOn_eq_of_field _ _ _ fun t => ?_).symm)⟩
  · rw [e0, real_inner_comm]
    exact inner_normalPart (h.1.deriv_ne i t) _
  · obtain ⟨b, hb⟩ := e1 i t
    exact ⟨1, b, one_pos, by rw [hb, one_smul]⟩

/-- The curves of a link, with period `1`. -/
def unitCurves (L : Knot.Link (𝓡 3) R3 n) (i : Fin n) (t : ℝ) : R3 :=
  L i (2 * Real.pi * t)

/-- The velocity of the curves with period `1`. -/
theorem deriv_unitCurves (L : Knot.Link (𝓡 3) R3 n) (i : Fin n) (t : ℝ) :
    deriv (unitCurves L i) t = (2 * Real.pi) • deriv (L i) (2 * Real.pi * t) := by
  have h := (((L.contDiff i).differentiable (by simp) (2 * Real.pi * t)).hasDerivAt.scomp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))).deriv
  rwa [mul_one] at h

/-- The curves of a link over `F` with a nowhere tangent field. -/
theorem isCurvesIn_unitCurves {L : Knot.Link (𝓡 3) R3 n} (hL : ∀ i t, L i t ∈ thickening F)
    {g : Fin n → ℝ → R3} (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hg1 : ∀ i, Function.Periodic (g i) 1)
    (h : ∀ i t, LinearIndependent ℝ ![deriv (unitCurves L i) t, g i t]) :
    IsCurvesIn F (unitCurves L) g := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  refine ⟨⟨fun i => (L.contDiff i).comp (contDiff_const.mul contDiff_id), hg, fun i t => ?_, hg1,
    fun i j s t e => ?_, h⟩, fun i t => hL i _⟩
  · rw [unitCurves, mul_add, mul_one]
    exact L.periodic i _
  · obtain ⟨hij, k, hk⟩ := L.injective e
    exact ⟨hij, k, mul_left_cancel₀ hπ.ne' (by linarith)⟩

variable {G : ℝ → Knot.Link (𝓡 3) R3 n}

/-- The velocities of a family of curves with period `1` are continuous. -/
theorem continuous_deriv_unitCurves (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2)
    (i : Fin n) : Continuous fun p : ℝ × ℝ => deriv (unitCurves (G p.1) i) p.2 := by
  simp only [deriv_unitCurves]
  have h : Continuous fun p : ℝ × ℝ => deriv (G p.1 i) (2 * Real.pi * p.2) :=
    (Reidemeister.continuous_deriv_curve (h := fun p : ℝ × ℝ => G p.1 i p.2)
      ((hG i).of_le (by simp))).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  exact h.const_smul (2 * Real.pi)

/-- **A short time.** A field at one time gives one at another time, if the directions of the curves
stay close to the first ones in between. -/
theorem exists_field_of_inner_pos (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2)
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, G u i t ∈ thickening F) {u w : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (h : ∀ r ∈ uIcc u w, ∀ i t,
      0 < ⟪deriv (unitCurves (G u) i) t, deriv (unitCurves (G r) i) t⟫_ℝ)
    (hf : IsCurvesIn F (unitCurves (G u)) f) :
    ∃ g, ∃ hg : IsCurvesIn F (unitCurves (G w)) g,
      curveClass F _ f hf = curveClass F _ g hg := by
  obtain ⟨g, hg, hort, e⟩ := exists_normal_field hf
  have hr : ∀ r ∈ uIcc u w, IsCurvesIn F (unitCurves (G r)) g := fun r hr => by
    refine isCurvesIn_unitCurves (hin r (uIcc_subset_Icc hu hw hr)) hg.1.contDiff_field
      hg.1.periodic_field fun i t => ?_
    have h0 := h r hr i t
    refine (LinearIndependent.pair_iff' fun h1 => ?_).2 fun a ha => ?_
    · rw [h1, inner_zero_right] at h0
      exact lt_irrefl _ h0
    · have h1 := hort i t
      rw [← ha, inner_smul_right, mul_eq_zero, or_iff_left h0.ne'] at h1
      rw [h1, zero_smul] at ha
      exact (hg.1.indep i t).ne_zero 1 ha.symm
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, u + s * (w - u) ∈ uIcc u w := fun s hs => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - s, s, sub_nonneg.2 hs.2, hs.1, by ring, by simp only [smul_eq_mul]; ring⟩
  refine ⟨g, hr w right_mem_uIcc, e.trans (curveClass_eq_of_family hg (hr w right_mem_uIcc)
    (fun s => unitCurves (G (u + s * (w - u)))) (fun _ => g) (fun i => ?_)
    (fun i => (hg.1.contDiff_field i).comp contDiff_snd) (fun s hs => hr _ (hseg s hs))
    (by simp) rfl (by simp) rfl)⟩
  exact (hG i).comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
    (contDiff_const.mul contDiff_snd))

/-- **A field moves along with a family of links** over `F`. -/
theorem exists_field_of_linkFamily (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2)
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, G u i t ∈ thickening F)
    (hf : IsCurvesIn F (unitCurves (G 0)) f) :
    ∃ g, ∃ hg : IsCurvesIn F (unitCurves (G 1)) g,
      curveClass F _ f hf = curveClass F _ g hg := by
  let P : ℝ → ℝ → Prop := fun u w => ∀ f (hf : IsCurvesIn F (unitCurves (G u)) f),
    ∃ g, ∃ hg : IsCurvesIn F (unitCurves (G w)) g, curveClass F _ f hf = curveClass F _ g hg
  refine (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂' P (fun u hu => ?_)
    (fun u w r _ _ _ h h' f hf => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    f hf
  · have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, u), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        0 < ⟪deriv (unitCurves (G p.1) i) t, deriv (unitCurves (G p.2) i) t⟫_ℝ := by
      refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
        fun t _ => ?_
      have hc := continuous_deriv_unitCurves hG i
      have hc' : Continuous fun q : (ℝ × ℝ) × ℝ =>
          ⟪deriv (unitCurves (G q.1.1) i) q.2, deriv (unitCurves (G q.1.2) i) q.2⟫_ℝ :=
        (hc.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2))).inner
          (hc.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2)))
      refine hc'.continuousAt.eventually (lt_mem_nhds ?_)
      refine real_inner_self_pos.2 ?_
      rw [deriv_unitCurves]
      exact smul_ne_zero Real.two_pi_pos.ne' ((G u).deriv_ne_zero i _)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpos
    have hper : ∀ w i, Function.Periodic (deriv (unitCurves (G w) i)) 1 := fun w i t => by
      rw [deriv_unitCurves, deriv_unitCurves, mul_add, mul_one,
        Reidemeister.periodic_deriv ((G w).periodic i)]
    have hall : ∀ a b, |a - u| < δ → |b - u| < δ → ∀ i t,
        0 < ⟪deriv (unitCurves (G a) i) t, deriv (unitCurves (G b) i) t⟫_ℝ := by
      intro a b ha hb i t
      have h1 := hball (y := (a, b)) (max_lt ha hb) i (t - ⌊t⌋ * 1)
        (by rw [mul_one]; exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
      rwa [(hper a i).sub_int_mul_eq, (hper b i).sub_int_mul_eq] at h1
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds u hδ)]
      with w hw hwu
    have hnear : ∀ r ∈ uIcc u w, |r - u| < δ := fun r hr =>
      (abs_sub_left_of_mem_uIcc hr).trans_lt hwu
    exact ⟨fun f hf => exists_field_of_inner_pos hG hin hu hw
        (fun r hr => hall u r (by simpa using hδ) (hnear r hr)) hf,
      fun f hf => exists_field_of_inner_pos hG hin hw hu
        (fun r hr => hall w r hwu (hnear r (uIcc_comm w u ▸ hr))) hf⟩
  · obtain ⟨g, hg, e⟩ := h f hf
    obtain ⟨g', hg', e'⟩ := h' g hg
    exact ⟨g', hg', e.trans e'⟩

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}

/-- The class of a framed link has the relation of a curl. -/
theorem isFramingValue_mk (F : Set ℂ) (x v : Rˣ) (z : R) : BareCurves.IsFramingValue (F := F)
    (fun _ => ()) (fun _ => x * v⁻¹) (CrossingCurlSkein.mk x v z) where
  isotopic _ _ h := CrossingCurlSkein.mk_congr (Quot.sound h)
  curl φ T T' hφ h h' ha := by
    have h1 : CrossingCurlSkein.proj F x v z _ = 0 := CrossingCurlSkein.proj_eq_zero_iff.2
      (Submodule.subset_span (Or.inr ⟨φ, T, T', hφ, h, h', ha, rfl⟩))
    rwa [map_sub, CrossingCurlSkein.proj_single, CrossingCurlSkein.proj_single, one_smul,
      sub_eq_zero, ← Units.val_mul] at h1

/-- **Two fields along the same curves** give classes that differ by a power of `x v⁻¹`. -/
theorem mk_eq_of_fields {g : Fin n → ℝ → R3} (hf : IsCurvesIn F γ f) (hg : IsCurvesIn F γ g) :
    CrossingCurlSkein.mk x v z ⟨closedCurves γ g, hg.isSurfaceTangle⟩ =
      (x * v⁻¹) ^ (Writhe.writhe γ g - Writhe.writhe γ f) •
        CrossingCurlSkein.mk x v z ⟨closedCurves γ f, hf.isSurfaceTangle⟩ := by
  have hT : ∀ i, ContDiff ℝ ∞ (deriv (γ i)) := fun i => (hf.1.contDiff i).deriv'
  choose k hk using fun i => BareCurves.exists_hasTurns (hT i).continuous
    (hf.1.contDiff_field i).continuous (hg.1.contDiff_field i).continuous (hf.1.periodic_deriv i)
    (hf.1.periodic_field i) (hg.1.periodic_field i) (hf.1.indep i) (hg.1.indep i)
  have hw : Writhe.writhe γ g = Writhe.writhe γ f + ∑ i, k i := by
    choose θ hθ hθk hθg using fun j =>
      (hk j).exists_contDiff (hT j) (hf.1.contDiff_field j) (hg.1.contDiff_field j)
    rw [← Writhe.writhe_turn hf.1 hθ hθk]
    refine hg.isSurfaceTangle.writhe_eq (BareCurves.isCurvesIn_turn hf hθ hθk).isSurfaceTangle ?_
    rw [points_closedCurves, points_closedCurves]
    exact iUnion_congr fun i => framedPointsOn_eq_of_field _ _ _ (hθg i)
  have hprod (s : Finset (Fin n)) : ∏ j ∈ s, (x * v⁻¹) ^ k j = (x * v⁻¹) ^ ∑ j ∈ s, k j := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]
  rw [(isFramingValue_mk F x v z).eq_of_hasTurns hf hg k hk, hprod, hw, add_sub_cancel_left]

/-- The curves of the framed link `L` are those of the link `K`. -/
def HasCore (L : ClosedLink F) (K : Knot.Link (𝓡 3) R3 n) : Prop :=
  ∃ f, IsCurvesIn F (unitCurves K) f ∧ L.1.points = (closedCurves (unitCurves K) f).points

/-- **Framed links with joined cores** have classes that differ by the factor `x v⁻¹`, to the power
of the difference of the writhes. -/
theorem mk_eq_of_hasCore {L L' : ClosedLink F} {K K' : Knot.Link (𝓡 3) R3 n} (h : HasCore L K)
    (h' : HasCore L' K') (hK : JoinedOver (planeInterior F) K K') :
    CrossingCurlSkein.mk x v z L' =
      (x * v⁻¹) ^ (L'.1.writhe - L.1.writhe) • CrossingCurlSkein.mk x v z L := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨f', hf', e'⟩ := h'
  obtain ⟨G, hG, hin, rfl, rfl⟩ := hK
  obtain ⟨g, hg, hfg⟩ := exists_field_of_linkFamily hG (fun u _ => hin u) hf
  have h1 : CrossingCurlSkein.mk x v z L = CrossingCurlSkein.mk x v z ⟨_, hg.isSurfaceTangle⟩ :=
    CrossingCurlSkein.mk_congr
      ((IsSurfaceTangle.mk_eq_of_points_eq L ⟨_, hf.isSurfaceTangle⟩ e).trans hfg)
  have h2 : CrossingCurlSkein.mk x v z L' = CrossingCurlSkein.mk x v z ⟨_, hf'.isSurfaceTangle⟩ :=
    CrossingCurlSkein.mk_congr
      (IsSurfaceTangle.mk_eq_of_points_eq L' ⟨_, hf'.isSurfaceTangle⟩ e')
  have h3 : L.1.writhe = Writhe.writhe (unitCurves (G 1)) g :=
    (L.2.writhe_eq hf.isSurfaceTangle e).trans
      (congrArg (Quot.lift (fun T : ClosedLink F => T.1.writhe)
        fun _ _ h => writhe_eq_of_isotopic h) hfg)
  have h4 : L'.1.writhe = Writhe.writhe (unitCurves (G 1)) f' :=
    L'.2.writhe_eq hf'.isSurfaceTangle e'
  rw [h1, h2, h3, h4]
  exact mk_eq_of_fields hg hf'

end Homfly
