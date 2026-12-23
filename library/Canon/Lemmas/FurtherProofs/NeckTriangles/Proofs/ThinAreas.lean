/-
The areas of the bigons of a thin triple.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FurtherProofs.NeckTriangles.DiscLift
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.StripLift
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinCircles

/-!
# Small bigons

A map of the disc to the torus with edges on two circles of a thin triple lifts to the plane with
edges on two of the real line, the thin graph and the imaginary line.  The area that the edges of
the lift enclose depends on its corners alone: it is the index of the disc times a constant of the
order of the height.

## Main definitions

* `FurtherProofs.NeckTriangles.thinEdge`: the lines and the graph.
* `FurtherProofs.NeckTriangles.MarkedCircles.HasSmallBigons`: circles with this property.

## Main results

* `FurtherProofs.NeckTriangles.exists_bigon_lift`: the lift.
* `FurtherProofs.NeckTriangles.exists_hasSmallBigons_thin`: thin triples have small bigons.
-/

open Set Metric Filter Topology HeegaardFloer

open scoped Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle

/-- The lines and the graph over the circles of a thin triple. -/
def thinEdge (h : ℝ) : Fin 3 → Set ℂ :=
  ![{w | w.im = 0}, {w | w.im = h * thinHeight w.re}, {w | w.re = 0}]

/-- **The lift of a bigon** of a thin triple. -/
theorem exists_bigon_lift {h : ℝ} (hh : |h| ≤ 1) {i j : Fin 3} (hij : i < j) {x y : AngleTorus}
    {q : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (hq : IsWhitneyDisk (range (thinTriple h i)) (range (thinTriple h j)) x y q) :
    ∃ L : C(closedBall (0 : ℂ) 1, ℂ), (∀ z, AngleTorus.proj (L z) = q z) ∧
      IsWhitneyDisk (thinEdge h i) (thinEdge h j) (L StripPath.bottomPoint)
        (L StripPath.topPoint) L := by
  set f := diskExtension q with hf
  have hfc : ContinuousOn f (closedBall 0 1) := StripDisc.continuousOn_diskExtension
  have hb : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  have him : ∀ z : ℂ, ‖z‖ = 1 → z.im ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    abs_le.1 (hz ▸ Complex.abs_im_le_norm z)
  have hR : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ range (thinTriple h i) := fun z hz hre => by
    rw [hf, StripDisc.diskExtension_apply (hb z hz)]
    exact hq.2.2.1 _ hz hre
  have hL : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → f z ∈ range (thinTriple h j) := fun z hz hre => by
    rw [hf, StripDisc.diskExtension_apply (hb z hz)]
    exact hq.2.2.2 _ hz hre
  set SL : Set ℂ := {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ -1 * z.re ∧ z.im ∈ Icc (-1 : ℝ) 1} with hSL
  set SR : Set ℂ := {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ 1 * z.re ∧ z.im ∈ Icc (-1 : ℝ) 1} with hSR
  have hSLb : SL ⊆ closedBall 0 1 := fun z hz => hb z hz.1
  have hSRb : SR ⊆ closedBall 0 1 := fun z hz => hb z hz.1
  have hIL : -Complex.I ∈ SL := by simp [hSL]
  have hIR : -Complex.I ∈ SR := by simp [hSR]
  -- the first angle
  obtain ⟨θ, hθc, hθ, hθ0⟩ : ∃ θ : ℂ → ℝ, ContinuousOn θ (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Circle.exp (θ z) = (f z).1) ∧ (j = 2 → ∀ z ∈ SL, θ z = 0) := by
    by_cases hj : j = 2
    · obtain ⟨θ, h1, h2, h3⟩ := exists_angle_disc (f := fun z => (f z).1)
        (AngleTorus.continuous_fst.comp_continuousOn hfc)
        (isPreconnected_circleArc (Or.inr rfl) (-1) 1) hSLb ⟨_, hIL⟩ (fun z hz => by
          obtain ⟨s, hs⟩ := hL z hz.1 (by linarith [hz.2.1])
          subst hj
          exact (congrArg Prod.fst hs).symm.trans rfl)
      exact ⟨θ, h1, h2, fun _ => h3⟩
    · obtain ⟨θ, h1, h2, -⟩ := exists_angle_disc (f := fun z => (f z).1 / (f (-Complex.I)).1)
        ((AngleTorus.continuous_fst.comp_continuousOn hfc).div' continuousOn_const)
        isPreconnected_singleton (singleton_subset_iff.2 (hSLb hIL)) (singleton_nonempty _)
        (fun z hz => by rw [mem_singleton_iff.1 hz, div_self'])
      refine ⟨fun z => θ z + Complex.arg (f (-Complex.I)).1, h1.add continuousOn_const,
        fun z hz => ?_, fun h => absurd h hj⟩
      rw [Circle.exp_add, h2 z hz, Circle.exp_arg, div_mul_cancel]
  -- the second one
  set g : ℂ → ℝ := fun z => if i = 1 then h * thinHeight (θ z) else 0 with hg
  have hgc : ContinuousOn g (closedBall 0 1) := by
    by_cases hi : i = 1
    · simp only [hg, if_pos hi]
      exact continuousOn_const.mul (contDiff_thinHeight.continuous.comp_continuousOn hθc)
    · simp only [hg, if_neg hi]
      exact continuousOn_const
  have hgraph : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ range (thinTriple h 1) →
      (f z).2 = Circle.exp (h * thinHeight (θ z)) := by
    rintro z hz ⟨s, hs⟩
    obtain rfl : Circle.exp (θ z) = s := (hθ z hz).trans (congrArg Prod.fst hs).symm
    rw [← hs]
    exact (congrArg Prod.snd (thinLower_exp h (θ z))).trans
      (by simp [AngleTorus.proj, AngleTorus.mk])
  obtain ⟨ω, hωc, hω, hω0⟩ := exists_angle_disc (f := fun z => (f z).2 / Circle.exp (g z))
    ((AngleTorus.continuous_snd.comp_continuousOn hfc).div' (Circle.exp.continuous.comp_continuousOn
      hgc)) (isPreconnected_circleArc (Or.inl rfl) (-1) 1) hSRb ⟨_, hIR⟩ (fun z hz => by
        have hz' := hR z hz.1 (by linarith [hz.2.1])
        by_cases hi : i = 1
        · subst hi
          simp only [hg, if_true, hgraph z (hb z hz.1) hz', div_self']
        · obtain rfl : i = 0 := by omega
          obtain ⟨s, hs⟩ := hz'
          simp only [hg, if_neg hi, Circle.exp_zero, div_one]
          exact (congrArg Prod.snd hs).symm.trans rfl)
  set η : ℂ → ℝ := fun z => ω z + g z with hη
  have hηc : ContinuousOn η (closedBall 0 1) := hωc.add hgc
  have hηe : ∀ z ∈ closedBall (0 : ℂ) 1, Circle.exp (η z) = (f z).2 := fun z hz => by
    simp only [hη, Circle.exp_add, hω z hz, div_mul_cancel]
  have hη0 : ∀ z ∈ SR, η z = g z := fun z hz => by simp only [hη, hω0 z hz, zero_add]
  have hη1 : j = 1 → ∀ z ∈ SL, η z = h * thinHeight (θ z) := by
    rintro rfl z hz
    have hg0 : g (-Complex.I) = 0 := if_neg hij.ne
    have hexp : ∀ w ∈ SL, Circle.exp (η w) = Circle.exp (h * thinHeight (θ w)) := fun w hw =>
      (hηe w (hSLb hw)).trans (hgraph w (hSLb hw) (hL w hw.1 (by linarith [hw.2.1])))
    have h0 : h * thinHeight (θ (-Complex.I)) = 0 := by
      have h1 := hexp _ hIL
      rw [hη0 _ hIR, hg0, Circle.exp_zero] at h1
      refine eq_zero_of_exp_eq_one h1.symm ?_
      rw [abs_mul]
      have := mul_le_one₀ hh (abs_nonneg _) (abs_thinHeight_le_one (θ (-Complex.I)))
      linarith [Real.two_le_pi]
    refine sub_eq_zero.1 (eq_zero_of_exp_eq_one_of_isPreconnected
      (g := fun w => η w - h * thinHeight (θ w)) (isPreconnected_circleArc (Or.inr rfl) (-1) 1)
      ((hηc.mono hSLb).sub (continuousOn_const.mul
        (contDiff_thinHeight.continuous.comp_continuousOn (hθc.mono hSLb))))
      (fun w hw => by rw [Circle.exp_sub, hexp w hw, div_self']) hIL ?_ z hz)
    simp only [hη0 _ hIR, hg0, h0, sub_zero]
  let L : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => (θ z : ℂ) + η z * Complex.I, by
    have h1 := continuousOn_iff_continuous_domRestrict.1 hθc
    have h2 := continuousOn_iff_continuous_domRestrict.1 hηc
    exact (Complex.continuous_ofReal.comp h1).add
      ((Complex.continuous_ofReal.comp h2).mul continuous_const)⟩
  have hre : ∀ z, (L z).re = θ z := fun z => by
    change ((θ z : ℂ) + η z * Complex.I).re = θ z
    simp
  have him' : ∀ z, (L z).im = η z := fun z => by
    change ((θ z : ℂ) + η z * Complex.I).im = η z
    simp
  refine ⟨L, fun z => ?_, fun z hz => congrArg L (Subtype.ext hz), fun z hz =>
    congrArg L (Subtype.ext hz), fun z hz h0 => ?_, fun z hz h0 => ?_⟩
  · rw [AngleTorus.proj, hre, him', hθ z z.2, hηe z z.2, hf, StripDisc.diskExtension_apply z.2]
    rfl
  · have hz' := hη0 z ⟨hz, by linarith, him z hz⟩
    rw [← him', hg] at hz'
    by_cases hi : i = 1
    · subst hi
      simpa [thinEdge, hre] using hz'
    · obtain rfl : i = 0 := by omega
      simpa [thinEdge] using hz'
  · have hzL : (z : ℂ) ∈ SL := ⟨hz, by linarith, him z hz⟩
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · simpa [thinEdge, hre, him'] using hη1 rfl z hzL
    · simpa [thinEdge, hre] using hθ0 rfl z hzL

/-- **Small bigons.**  A map of the disc with edges on two of the circles has index at most one, and
it lifts to the plane with edges near the axes that enclose its index times an area at most `b`. -/
def MarkedCircles.HasSmallBigons (T : MarkedCircles) (b : ℝ) : Prop :=
  ∀ i j, i < j → ∃ a > 0, a ≤ b ∧ ∀ {x y : AngleTorus} {q : C(closedBall (0 : ℂ) 1, AngleTorus)},
    IsWhitneyDisk (range (T.circle i)) (range (T.circle j)) x y q → T.discIndex i j x y ≤ 1 ∧
      ∃ L : C(closedBall (0 : ℂ) 1, ℂ), (∀ z, AngleTorus.proj (L z) = q z) ∧
        HasEdgeArea b (a * T.discIndex i j x y) (stripForm L)

open Classical in
/-- **Thin triples have small bigons.** -/
theorem exists_hasSmallBigons_thin : ∃ C > 0, ∀ {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h)
    (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R), (thinCircles h0 h1 hq).HasSmallBigons (C * h) := by
  obtain ⟨P, hP, hper, -⟩ := exists_primitive_thinHeight
  have hpi := Real.pi_pos
  obtain ⟨s, hs, hsP⟩ := exists_hasDerivAt_eq_slope P thinHeight
    (show -(π / 2) < π / 2 by linarith) (fun x _ => (hP x).continuousAt.continuousWithinAt)
    fun x _ => hP x
  have hc : 0 < P (π / 2) - P (-(π / 2)) := by
    have h := OneHandle.profile_pos (Real.cos_pos_of_mem_Ioo hs)
    rw [← thinHeight_eq, hsP] at h
    exact (div_pos_iff_of_pos_right (by linarith)).1 h
  set c := P (π / 2) - P (-(π / 2)) with hcdef
  -- the primitive at the crossings
  have hval : ∀ w : ℂ, w.im = 0 → Real.cos w.re = 0 → P w.re = P (-(π / 2)) +
      c * if AngleTorus.proj w = AngleTorus.proj (π / 2 : ℝ) then 1 else 0 := by
    intro w him hcos
    have hiff : AngleTorus.proj w = AngleTorus.proj (π / 2 : ℝ) ↔
        ∃ m : ℤ, w.re = π / 2 + m * (2 * π) := by
      rw [← Circle.exp_eq_exp]
      refine ⟨fun h => (congrArg Prod.fst h).trans (by simp [AngleTorus.proj, AngleTorus.mk]),
        fun h => Prod.ext ?_ ?_⟩
      · simpa [AngleTorus.proj, AngleTorus.mk] using h
      · simp [AngleTorus.proj, AngleTorus.mk, him]
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hcos
    obtain ⟨n, rfl | rfl⟩ := k.even_or_odd'
    · have hk' : w.re = π / 2 + n * (2 * π) := by rw [hk]; push_cast; ring
      rw [if_pos (hiff.2 ⟨n, hk'⟩), hk', hper.int_mul n]
      ring
    · have hk' : w.re = -(π / 2) + (n + 1 : ℤ) * (2 * π) := by rw [hk]; push_cast; ring
      rw [if_neg fun h => ?_, hk', hper.int_mul, mul_zero, add_zero]
      obtain ⟨m, hm⟩ := hiff.1 h
      rw [hk'] at hm
      have h2 : ((2 * (n - m) + 1 : ℤ) : ℝ) * π = 0 := by push_cast at hm ⊢; linarith
      have h3 := (mul_eq_zero.1 h2).resolve_right hpi.ne'
      have h4 : 2 * (n - m) + 1 = 0 := by exact_mod_cast h3
      omega
  refine ⟨c + 1, by linarith, fun {h R q} h0 h1 hq i j hij => ⟨c * h, by positivity, by nlinarith,
    fun {x y u} hu => ?_⟩⟩
  have hh : |h| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨L, hL, hW⟩ := exists_bigon_lift hh hij hu
  have hends : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 →
      L z ∈ thinEdge h i ∧ L z ∈ thinEdge h j := fun z hz h0 =>
    ⟨hW.2.2.1 z hz h0.ge, hW.2.2.2 z hz h0.le⟩
  obtain ⟨hbi, hbj⟩ := hends StripPath.bottomPoint (by simp [StripPath.bottomPoint])
    (by simp [StripPath.bottomPoint])
  obtain ⟨hti, htj⟩ := hends StripPath.topPoint (by simp [StripPath.topPoint])
    (by simp [StripPath.topPoint])
  have hx : AngleTorus.proj (L StripPath.bottomPoint) = x := (hL _).trans (hu.1 _ rfl)
  have hy : AngleTorus.proj (L StripPath.topPoint) = y := (hL _).trans (hu.2.1 _ rfl)
  -- the primitive along an edge
  let Q : Fin 3 → ℂ → ℝ := fun m w => if m = 1 then h * P w.re else 0
  have hQc : ∀ m, Continuous (Q m) := fun m => by
    by_cases hm : m = 1
    · simp only [Q, if_pos hm]
      exact continuous_const.mul ((continuous_iff_continuousAt.2 fun x =>
        (hP x).continuousAt).comp Complex.continuous_re)
    · simp only [Q, if_neg hm]
      exact continuous_const
  have hQ : ∀ (m : Fin 3) (f : ℝ → ℂ), (∀ t, f t ∈ thinEdge h m) → ∀ t x,
      HasDerivAt (fun s => (f s).re) x t → HasDerivAt (fun s => Q m (f s)) ((f t).im * x) t := by
    intro m f hf t x hx
    have hft := hf t
    fin_cases m
    · rw [show (f t).im = 0 from hft, zero_mul]
      exact hasDerivAt_const t 0
    · rw [show (f t).im = h * thinHeight (f t).re from hft, mul_assoc]
      exact ((hP _).comp t hx).const_mul h
    · rw [hx.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall hf)), mul_zero]
      exact hasDerivAt_const t 0
  set m : ℝ → Fin 3 := fun r => if r = 0 then j else i with hm
  have hm0 : m 0 = j := if_pos rfl
  have hm1 : m 1 = i := if_neg one_ne_zero
  have hmem : ∀ r, r = 0 ∨ r = 1 → ∀ t, stripForm L (r, t) ∈ thinEdge h (m r) := by
    rintro r (rfl | rfl) t
    · rw [hm0]
      exact StripDisc.stripForm_mem_of_zero hW t
    · rw [hm1]
      exact StripDisc.stripForm_mem_of_one hW t
  have hline : ∀ r : ℝ, r = 0 ∨ r = 1 → ∀ t : ℝ,
      ((r, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun r hr t => ⟨by rcases hr with rfl | rfl <;> simp, mem_univ _⟩
  have hidx : Q j (L StripPath.topPoint) - Q j (L StripPath.bottomPoint) -
      (Q i (L StripPath.topPoint) - Q i (L StripPath.bottomPoint)) =
      c * h * (thinCircles h0 h1 hq).discIndex i j x y ∧
        (thinCircles h0 h1 hq).discIndex i j x y ≤ 1 := by
    have hone : ∀ z : ℂ, z ∈ thinEdge h 0 → z ∈ thinEdge h 1 → h * P z.re = h * P (-(π / 2)) +
        c * h * if AngleTorus.proj z = AngleTorus.proj (π / 2 : ℝ) then 1 else 0 := by
      intro z hz0 hz1
      have h2 : h * thinHeight z.re = 0 := Eq.trans (Eq.symm hz1) hz0
      rw [hval z hz0 (thinHeight_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left h0.ne'))]
      ring
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    · have h2 := hone _ hti htj
      have h3 := hone _ hbi hbj
      rw [hy] at h2
      rw [hx] at h3
      simp only [Q, thinCircles]
      constructor
      · simp only [and_self, if_true, zero_ne_one, if_false, sub_zero]
        rw [h2, h3]
        push_cast
        ring
      · simp only [and_self, if_true]
        split_ifs <;> norm_num
    · simp [Q, thinCircles]
    · have h2 : (L StripPath.topPoint).re = 0 := htj
      have h3 : (L StripPath.bottomPoint).re = 0 := hbj
      simp [Q, thinCircles, h2, h3]
  refine ⟨hidx.2, L, hL, fun r t hr => ?_, fun r t => Q (m r) (stripForm L (r, t)),
    fun r => Q (m r) (L StripPath.bottomPoint), fun r => Q (m r) (L StripPath.topPoint),
    fun r t hr x hx => hQ _ _ (hmem r hr) t x hx, fun r hr => ⟨?_, ?_⟩, by
      simp only [hm0, hm1]
      exact hidx.1⟩
  · have h3 := hmem r hr t
    have h4 := abs_thinHeight_le_one (stripForm L (r, t)).re
    have h5 : h ≤ (c + 1) * h := by nlinarith
    generalize m r = m' at h3
    fin_cases m'
    · exact Or.inr (by rw [show (stripForm L (r, t)).im = 0 from h3, abs_zero]; positivity)
    · refine Or.inr ?_
      rw [show (stripForm L (r, t)).im = h * thinHeight (stripForm L (r, t)).re from h3, abs_mul,
        abs_of_pos h0]
      nlinarith
    · exact Or.inl h3
  · exact ((hQc _).tendsto _).comp ((GLUB.tendsto_stripForm_atBot hW).comp (tendsto_inf.2
      ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 (Eventually.of_forall (hline r hr))⟩))
  · exact ((hQc _).tendsto _).comp ((GLUB.tendsto_stripForm_atTop hW).comp (tendsto_inf.2
      ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 (Eventually.of_forall (hline r hr))⟩))

end FurtherProofs.NeckTriangles

end
