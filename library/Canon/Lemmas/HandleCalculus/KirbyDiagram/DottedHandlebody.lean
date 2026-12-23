/-
The dotted great circle presents `S¹ × B³`.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.HollowTorus
import Canon.Lemmas.HandleCalculus.OneHandlebody.Boundary
import Canon.Lemmas.Kirby.DottedCircle
import Canon.Lemmas.Manifold.LeftInverse

/-!
# One dotted circle presents `S¹ × B³`

* `HandleCalculus.exists_isDottedPresentation_model_one`: the great circle with framing `0` and a
  dot presents the model with one hole, as its handlebody, for some orientation.
-/

open scoped Manifold ContDiff
open Metric Set Filter Topology

noncomputable section

namespace HandleCalculus

open HollowTorus

namespace HollowTorus

open Classical in
/-- The map to the model, with the value at a fixed point of it outside the hollow ball. -/
def toModelMap (p : EuclideanSpace ℝ (Fin 4)) : Trisection.model 1 :=
  if h : zSq p + wSq p ≤ 1 ∧ 1 / 2 ≤ wSq p then ⟨toModel p, toModel_mem h.1 h.2⟩
  else ⟨toModel (EuclideanSpace.single 2 1), toModel_mem (by simp [zSq, wSq])
    (by simp [wSq]; norm_num)⟩

/-- On the hollow ball the map is `toModel`. -/
theorem coe_toModelMap {p : EuclideanSpace ℝ (Fin 4)} (h1 : zSq p + wSq p ≤ 1)
    (h2 : 1 / 2 ≤ wSq p) : (toModelMap p : EuclideanSpace ℝ (Fin 4)) = toModel p := by
  unfold toModelMap
  rw [dif_pos ⟨h1, h2⟩]

/-- The inside of the hollow ball with one hole is preconnected. -/
theorem isPreconnected_inside :
    IsPreconnected {p : EuclideanSpace ℝ (Fin 4) | zSq p + wSq p < 1 ∧ 1 / 2 < wSq p} := by
  have heq : {p : EuclideanSpace ℝ (Fin 4) | zSq p + wSq p < 1 ∧ 1 / 2 < wSq p} =
      (fun x : (ℝ × ℂ) × Circle =>
        (!₂[√(1 - x.1.1) * x.1.2.re, √(1 - x.1.1) * x.1.2.im, √x.1.1 * (x.2 : ℂ).re,
          √x.1.1 * (x.2 : ℂ).im] : EuclideanSpace ℝ (Fin 4))) ''
        ((Ioo (1 / 2 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) ×ˢ univ) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have hw : 0 < wSq p := by linarith
      have hr : 0 < 1 - wSq p := by
        have : 0 ≤ zSq p := by unfold zSq; positivity
        linarith
      refine ⟨((wSq p, ⟨p 0 / √(1 - wSq p), p 1 / √(1 - wSq p)⟩),
        ⟨⟨p 2 / √(wSq p), p 3 / √(wSq p)⟩, ?_⟩),
            ⟨⟨⟨h2, (sub_pos.1 hr : wSq p < 1)⟩, ?_⟩, trivial⟩, ?_⟩
      · refine mem_sphere_zero_iff_norm.2 ?_
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
          Complex.sq_norm, Complex.normSq_mk]
        field_simp
        rw [Real.sq_sqrt hw.le, wSq]
      · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
          Complex.normSq_mk]
        field_simp
        rw [Real.sq_sqrt hr.le]
        unfold zSq at h1
        linarith
      · ext i
        fin_cases i <;> simp <;> field_simp
    · rintro ⟨⟨⟨b, ζ⟩, u⟩, ⟨⟨⟨hb, hb'⟩, hζ⟩, -⟩, rfl⟩
      have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe u
        rw [Complex.normSq_apply] at this
        linarith [sq (u : ℂ).re, sq (u : ℂ).im]
      have hz : ζ.re ^ 2 + ζ.im ^ 2 < 1 := by
        have h := (sq_lt_one_iff₀ (norm_nonneg _)).2 (mem_ball_zero_iff.1 hζ)
        rw [Complex.sq_norm, Complex.normSq_apply] at h
        linarith [sq ζ.re, sq ζ.im]
      have e1 : wSq (!₂[√(1 - b) * ζ.re, √(1 - b) * ζ.im, √b * (u : ℂ).re,
          √b * (u : ℂ).im]) = b := by
        simp [wSq, mul_pow, ← mul_add, hu, Real.sq_sqrt (show 0 ≤ b by linarith)]
      have e2 : zSq (!₂[√(1 - b) * ζ.re, √(1 - b) * ζ.im, √b * (u : ℂ).re,
          √b * (u : ℂ).im]) = (1 - b) * (ζ.re ^ 2 + ζ.im ^ 2) := by
        simp [zSq, mul_pow, ← mul_add, Real.sq_sqrt (show 0 ≤ 1 - b by linarith)]
      exact ⟨by rw [e1, e2]; nlinarith, by rw [e1]; exact hb⟩
  rw [heq]
  refine ((isPreconnected_Ioo.prod (convex_ball (0 : ℂ) 1).isPreconnected).prod
    isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The hollow ball has unique derivatives at its points off the corner. -/
theorem uniqueDiffWithinAt_hollow {p : EuclideanSpace ℝ (Fin 4)} (h1 : zSq p + wSq p ≤ 1)
    (h2 : 1 / 2 ≤ wSq p) (hc : 1 / 2 < wSq p ∨ zSq p + wSq p < 1) :
    UniqueDiffWithinAt ℝ {p | zSq p + wSq p ≤ 1 ∧ 1 / 2 ≤ wSq p} p := by
  rcases hc with hc | hc
  · have hball : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq]
      exact h1
    have hne : (interior (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)).Nonempty := by
      rw [interior_closedBall _ one_ne_zero]
      exact nonempty_ball.2 one_pos
    have ho : IsOpen {x | 1 / 2 < wSq x} := isOpen_lt continuous_const (by unfold wSq; fun_prop)
    refine ((uniqueDiffOn_convex (convex_closedBall _ _) hne p hball).inter
      (ho.mem_nhds hc)).mono ?_
    rintro x ⟨hx, hx'⟩
    exact ⟨(norm_sq x) ▸ (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 hx),
      hx'.le⟩
  · by_cases hw : 1 / 2 < wSq p
    · have ho : IsOpen {x | zSq x + wSq x < 1 ∧ 1 / 2 < wSq x} :=
        (isOpen_lt (continuous_zSq.add continuous_wSq) continuous_const).inter
          (isOpen_lt continuous_const continuous_wSq)
      exact (ho.uniqueDiffWithinAt ⟨hc, hw⟩).mono fun x hx => ⟨hx.1.le, hx.2.le⟩
    have hw' : wSq p = 1 / 2 := le_antisymm (not_lt.1 hw) h2
    set H : Set (EuclideanSpace ℝ (Fin 4)) := {x | 1 / 2 ≤ p 2 * x 2 + p 3 * x 3} with hH
    have hconv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      simp only [hH, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
    have hpH : p ∈ H := by
      show 1 / 2 ≤ p 2 * p 2 + p 3 * p 3
      rw [← hw', wSq]
      linarith [sq (p 2), sq (p 3)]
    have hint : (interior H).Nonempty := by
      refine ⟨(2 : ℝ) • p, interior_maximal
        (fun (x : EuclideanSpace ℝ (Fin 4)) (hx : 1 / 2 < p 2 * x 2 + p 3 * x 3) =>
          (le_of_lt hx : x ∈ H))
        (isOpen_lt continuous_const (by fun_prop : Continuous
          fun x : EuclideanSpace ℝ (Fin 4) => p 2 * x 2 + p 3 * x 3)) ?_⟩
      rw [wSq] at hw'
      show 1 / 2 < p 2 * ((2 : ℝ) • p) 2 + p 3 * ((2 : ℝ) • p) 3
      simp only [PiLp.smul_apply, smul_eq_mul]
      nlinarith
    have ho : IsOpen {x | zSq x + wSq x < 1} :=
      isOpen_lt (continuous_zSq.add continuous_wSq) continuous_const
    refine ((uniqueDiffOn_convex hconv hint p hpH).inter (ho.mem_nhds hc)).mono ?_
    rintro x ⟨hx, hx'⟩
    refine ⟨hx'.le, ?_⟩
    have hx2 : 1 / 2 ≤ p 2 * x 2 + p 3 * x 3 := hx
    rw [wSq] at hw' ⊢
    nlinarith [sq_nonneg (p 2 * x 3 - p 3 * x 2)]

end HollowTorus

attribute [local instance] OneHandlebody.chartedSpace

/-- The great circle with framing `0` and a dot presents the model with one hole, the solid
`S¹ × B³`, as its handlebody. -/
theorem exists_isDottedPresentation_model_one :
    haveI := OneHandlebody.isManifold 1
    ∃ o : Manifold.Orientation (𝓡∂ 4) (Trisection.model 1),
      Kirby.IsDottedPresentation (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) univ
        (Trisection.model 1) o := by
  have := OneHandlebody.isManifold 1
  have hS : (fun _ : Fin 1 => (0 : ℂ)) '' univ = {0} := by ext a; simp
  have hε0 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hdot : Kirby.IsDotConfiguration ({0} : Set ℂ) √(1 / 2) := by
    refine ⟨finite_singleton 0, hε0, ?_, ?_⟩
    · rintro a rfl
      rw [norm_zero, zero_add, Real.sqrt_lt' one_pos]
      norm_num
    · rintro a rfl b rfl hab
      exact (hab rfl).elim
  set K := Kirby.hollowBall ({0} : Set ℂ) √(1 / 2) with hKdef
  have hK : K = {p | zSq p + wSq p ≤ 1 ∧ 1 / 2 ≤ wSq p} := Set.ext mem_hollowBall_iff
  have hval : ∀ p ∈ K, (toModelMap p : EuclideanSpace ℝ (Fin 4)) = toModel p := fun p hp =>
    coe_toModelMap ((mem_hollowBall_iff p).1 hp).1 ((mem_hollowBall_iff p).1 hp).2
  -- the conditions for smoothness, at the points off the corner
  have hoff : ∀ p ∈ K, (1 / 2 < wSq p ∨ zSq p + wSq p < 1) →
      0 < 1 - 2 * zSq p ∧ 0 < wSq p ∧ 0 < (5 + 4 * level p) / 9 := by
    intro p hp hc
    obtain ⟨h1, h2⟩ := (mem_hollowBall_iff p).1 hp
    refine ⟨?_, by linarith, lt_of_lt_of_le (by norm_num) (level_lower h1 h2)⟩
    rcases hc with hc | hc <;> linarith
  have hvalc : ContinuousOn (fun p => (toModelMap p : EuclideanSpace ℝ (Fin 4))) K :=
    (hK ▸ continuousOn_toModel).congr hval
  have hgc : ContinuousOn toModelMap K := IsInducing.subtypeVal.continuousOn_iff.2 hvalc
  have hinj : InjOn toModelMap K := by
    intro p hp q hq h
    have e : ∀ x ∈ K, ofModel (toModelMap x) = x := fun x hx => by
      obtain ⟨h1, h2⟩ := (mem_hollowBall_iff x).1 hx
      rw [hval x hx]
      refine ofModel_toModel (by linarith) (lt_of_lt_of_le (by norm_num) (level_lower h1 h2)) ?_
      rcases lt_or_eq_of_le (show 2 * zSq x ≤ 1 by linarith) with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by linarith⟩
    rw [← e p hp, h, e q hq]
  have hsurj : ∀ y : Trisection.model 1, ∃ p ∈ K, toModelMap p = y := fun y => by
    obtain ⟨hz, hw, h1, h2, -⟩ := ofModel_mem y.2
    have hp : ofModel y ∈ K := (mem_hollowBall_iff _).2 ⟨by linarith, by linarith⟩
    exact ⟨_, hp, Subtype.ext ((hval _ hp).trans (toModel_ofModel y.2))⟩
  -- smooth within the hollow ball off the corner
  have hwithin : ∀ p ∈ K, (1 / 2 < wSq p ∨ zSq p + wSq p < 1) →
      ContMDiffWithinAt (𝓡 4) (𝓡∂ 4) ∞ toModelMap K p := by
    intro p hp hc
    obtain ⟨ha, hb, hd⟩ := hoff p hp hc
    exact Manifold.DomainChart.contMDiffWithinAt_of_comp_val
      (OneHandlebody.exists_domainChart 1) (𝓡 4) toModelMap K p
      (((contDiffAt_toModel ha hb hd).contMDiffAt.contMDiffWithinAt).congr hval (hval p hp))
  have hbij : ∀ p ∈ K, (1 / 2 < wSq p ∨ zSq p + wSq p < 1) →
      Function.Bijective (mfderiv (𝓡 4) (𝓡 4) toModel p) := by
    intro p hp hc
    obtain ⟨ha, hb, hd⟩ := hoff p hp hc
    have hsm := (contDiffAt_toModel ha hb hd).contMDiffAt
    have hinv : ContDiffAt ℝ ∞ ofModel (toModel p) := by
      obtain ⟨hu, hq⟩ := toModel_coords hb hd.le
      have hz : zSqInv (toModel p) = zSq p := by rw [zSqInv, hq]; ring
      refine contDiffAt_ofModel (hz ▸ ha) (hu ▸ hd) ?_
      have hx : levelInv (toModel p) = level p := by rw [levelInv, hu]; ring
      rw [wSqInv, hz, hx, level, div_mul_cancel₀ _ (Real.sqrt_pos.2 ha).ne']
      linarith
    refine Manifold.bijective_mfderiv_of_leftInverse (hsm.mdifferentiableAt (by simp))
      (hinv.contMDiffAt.mdifferentiableAt (by simp)) ?_ rfl
    have hzc := continuous_zSq
    have hwc := continuous_wSq
    have hlc : ContinuousAt (fun x => (5 + 4 * level x) / 9) p := by
      have : ContinuousAt level p := by
        show ContinuousAt (fun x => (4 * wSq x + 2 * zSq x - 3) / √(1 - 2 * zSq x)) p
        exact ((by fun_prop : Continuous fun x => 4 * wSq x + 2 * zSq x - 3).continuousAt).div
          (by fun_prop : Continuous fun x => √(1 - 2 * zSq x)).continuousAt
          (Real.sqrt_pos.2 ha).ne'
      exact (continuousAt_const.add (continuousAt_const.mul this)).div_const 9
    filter_upwards [(isOpen_lt continuous_const
      (continuous_const.sub (continuous_const.mul hzc))).mem_nhds ha,
      (isOpen_lt continuous_const hwc).mem_nhds hb, hlc.eventually (lt_mem_nhds hd)]
      with x h1 h2 h3 using ofModel_toModel h2 h3 (Or.inl h1)
  -- the inside of the hollow ball
  set O := {p : EuclideanSpace ℝ (Fin 4) | zSq p + wSq p < 1 ∧ 1 / 2 < wSq p} with hOdef
  have hO : IsOpen O := (isOpen_lt (continuous_zSq.add continuous_wSq) continuous_const).inter
    (isOpen_lt continuous_const continuous_wSq)
  have hOK : O ⊆ K := fun x hx => (mem_hollowBall_iff x).2 ⟨hx.1.le, hx.2.le⟩
  have hint : interior K ⊆ O := by
    intro p hp
    obtain ⟨h1, h2⟩ := (mem_hollowBall_iff p).1 (interior_subset hp)
    have hball := Kirby.interior_hollowBall_subset_ball _ _ hp
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq] at hball
    refine ⟨hball, lt_of_le_of_ne h2 fun h => ?_⟩
    have hn : ∀ᶠ s : ℝ in 𝓝 1, s • p ∈ K := by
      have hc : ContinuousAt (fun s : ℝ => s • p) 1 := by fun_prop
      refine hc.eventually ?_
      simp only [one_smul]
      exact mem_interior_iff_mem_nhds.1 hp
    obtain ⟨s, hs, hs0, hs1⟩ := (hn.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)) |>.exists
    have hw := ((mem_hollowBall_iff _).1 hs).2
    rw [show wSq (s • p) = s ^ 2 * wSq p by simp [wSq]; ring, ← h] at hw
    nlinarith [pow_lt_one₀ hs0.le hs1 two_ne_zero]
  have hinterior : ∀ p ∈ K, (p ∈ interior K ∨ (𝓡∂ 4).IsInteriorPoint (toModelMap p)) →
      p ∈ O := by
    rintro p hp (h | h)
    · exact hint h
    · obtain ⟨h1, h2⟩ := (mem_hollowBall_iff p).1 hp
      rw [OneHandlebody.isInteriorPoint_iff, hval p hp] at h
      have h' := mt (height_toModel_eq_zero_iff h1 h2).2 h.ne
      push Not at h'
      exact ⟨lt_of_le_of_ne h1 h'.1, lt_of_le_of_ne h2 h'.2.symm⟩
  have hat : ∀ p ∈ O, ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞ toModelMap p := fun p hp =>
    (hwithin p (hOK hp) (Or.inl hp.2)).contMDiffAt (mem_of_superset (hO.mem_nhds hp) hOK)
  have hcomp : ∀ p ∈ O, (fun x => (toModelMap x : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 p] toModel :=
    fun p hp => by filter_upwards [hO.mem_nhds hp] with x hx using hval x (hOK hx)
  have hvalb := Manifold.DomainChart.bijective_mfderiv_val (OneHandlebody.exists_domainChart 1)
    (rfl : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))
  have hvald : ∀ y : Trisection.model 1, MDifferentiableAt (𝓡∂ 4) (𝓡 4)
      (Subtype.val : Trisection.model 1 → EuclideanSpace ℝ (Fin 4)) y := fun y =>
    (Manifold.DomainChart.contMDiff_val (OneHandlebody.exists_domainChart 1) y).mdifferentiableAt
      (by simp)
  have hgb : ∀ p ∈ O, Function.Bijective (mfderiv (𝓡 4) (𝓡∂ 4) toModelMap p) := by
    intro p hp
    have h := mfderiv_comp p (hvald _) ((hat p hp).mdifferentiableAt (by simp))
    have h' : mfderiv (𝓡 4) (𝓡 4) (Subtype.val ∘ toModelMap) p = mfderiv (𝓡 4) (𝓡 4) toModel p :=
      (hcomp p hp).mfderiv_eq
    have hb := hbij p (hOK hp) (Or.inl hp.2)
    rw [← h', h] at hb
    exact (Function.Bijective.of_comp_iff' (hvalb _) _).1 hb
  obtain ⟨o₀, -⟩ := OneHandlebody.exists_orientation 1
  have hp₀ : EuclideanSpace.single 2 (4 / 5 : ℝ) ∈ O := by
    constructor <;> simp [zSq, wSq] <;> norm_num
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡∂ 4) (Trisection.model 1), ∀ p ∈ O,
      (Manifold.Orientation.euclidean 4).PreservesAt o toModelMap p := by
    have hprop : ∀ o : Manifold.Orientation (𝓡∂ 4) (Trisection.model 1),
        (Manifold.Orientation.euclidean 4).PreservesAt o toModelMap
          (EuclideanSpace.single 2 (4 / 5 : ℝ)) → ∀ p ∈ O,
        (Manifold.Orientation.euclidean 4).PreservesAt o toModelMap p := fun o h p hp =>
      h.of_isPreconnected isPreconnected_inside (fun x hx => (hat x hx).of_le (by simp))
        (fun x hx => hgb x hx) hp₀ hp
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4) o₀
      (hgb _ hp₀) with h | h
    · exact ⟨_, hprop _ h⟩
    · exact ⟨_, hprop _ h⟩
  refine ⟨o, inferInstance, Knot.SphereTube.tube 0, fun _ => 0, √(1 / 2), 0,
    ⟨Fin.elim0, fun i => i.elim0⟩, ?_, ?_, fun i _ => ⟨rfl, Kirby.tube_zero_image_closedBall i⟩,
    fun i hi => absurd (mem_univ i) hi, ?_⟩
  · rw [hS]; exact hdot
  · rw [compl_univ]; exact range_eq_empty _
  rw [hS]
  set t : Fin 0 → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun j => Kirby.attachingMap (Knot.SphereTube.tube 0)
      ((⟨Fin.elim0, fun i => i.elim0⟩ : Fin 0 ↪ Fin 1) j) with ht
  have : CompactSpace (Kirby.Trace.hollow t {0} √(1 / 2)) :=
    isCompact_iff_compactSpace.1 (Kirby.Trace.isCompact_hollow t _ _ fun i => i.elim0)
  have hball : ∀ x : Kirby.Trace t,
      Kirby.Trace.ball t (Kirby.Trace.emptyHomeomorph t x) = x := fun x =>
    (Kirby.Trace.emptyHomeomorph t).injective (Kirby.Trace.emptyHomeomorph_ball t _)
  have hmem : ∀ x : Kirby.Trace.hollow t {0} √(1 / 2),
      ((Kirby.Trace.emptyHomeomorph t x.1 : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) ∈ K := fun x =>
    (Kirby.Trace.ball_mem_hollow_iff t {0} √(1 / 2) _).1 ((hball x.1).symm ▸ x.2)
  set φ : Kirby.Trace.hollow t {0} √(1 / 2) → Trisection.model 1 :=
    fun x => toModelMap (Kirby.Trace.emptyHomeomorph t x.1 : closedBall _ _) with hφ
  have hφc : Continuous φ := hgc.comp_continuous (by fun_prop) hmem
  have hφi : Function.Injective φ := fun x y h =>
    Subtype.ext ((Kirby.Trace.emptyHomeomorph t).injective
      (Subtype.ext (hinj (hmem x) (hmem y) h)))
  refine ⟨φ, toModelMap, fun j => j.elim0, hφc.isClosedEmbedding hφi, fun p x hx => ?_,
    fun p hp h => hat p (hinterior p hp h), fun p hp h => ho p (hinterior p hp h),
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    Or.inl ⟨?_, ?_, fun p hp hcorner => ?_, fun j => j.elim0⟩⟩
  · show toModelMap p = toModelMap _
    rw [hx, Kirby.Trace.emptyHomeomorph_ball]
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨p, hp, rfl⟩ := hsurj y
    have hp' : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      mem_closedBall_zero_iff.2 hp.1
    refine ⟨⟨Kirby.Trace.ball t ⟨p, hp'⟩, (Kirby.Trace.ball_mem_hollow_iff t _ _ _).2 hp⟩, ?_⟩
    show toModelMap _ = toModelMap p
    rw [Kirby.Trace.emptyHomeomorph_ball]
  · have key : ∀ p ∈ K, (toModelMap p ∈ (𝓡∂ 4).boundary (Trisection.model 1) ↔
        p ∈ Kirby.hollowSphere {0} √(1 / 2)) := fun p hp => by
      obtain ⟨h1, h2⟩ := (mem_hollowBall_iff p).1 hp
      rw [OneHandlebody.boundary_eq, mem_preimage, Model.frontier_model, hval p hp,
        mem_hollowSphere_iff, ← height_toModel_eq_zero_iff h1 h2]
      exact (and_iff_right hp).symm
    ext y
    constructor
    · intro hy
      obtain ⟨p, hp, rfl⟩ := hsurj y
      have hp' : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
        mem_closedBall_zero_iff.2 hp.1
      refine ⟨⟨Kirby.Trace.ball t ⟨p, hp'⟩, (Kirby.Trace.ball_mem_hollow_iff t _ _ _).2 hp⟩,
        (Kirby.Trace.ball_mem_hollowBoundary_iff t _ _ _).2 ((key p hp).1 hy), ?_⟩
      show toModelMap _ = toModelMap p
      rw [Kirby.Trace.emptyHomeomorph_ball]
    · rintro ⟨x, hx, rfl⟩
      refine (key _ (hmem x)).2 ((Kirby.Trace.ball_mem_hollowBoundary_iff t _ _ _).1 ?_)
      rw [hball]
      exact hx
  · obtain ⟨h1, h2⟩ := (mem_hollowBall_iff p).1 hp
    have hc : 1 / 2 < wSq p ∨ zSq p + wSq p < 1 := by
      by_contra h
      push Not at h
      have hw : wSq p = 1 / 2 := le_antisymm h.1 h2
      have hn : ‖p‖ = 1 := by
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero, norm_sq]
        exact le_antisymm h1 h.2
      refine hcorner 0 ⟨⟨p, mem_sphere_zero_iff_norm.2 hn⟩, ?_, rfl⟩
      exact (Manifold3.UnknotSurgery.mem_boundaryTorus_tube_iff 0 0 _).2 hw
    obtain ⟨ha, hb, hd⟩ := hoff p hp hc
    have hsm := hwithin p hp hc
    obtain ⟨A, hA⟩ : ∃ A, HasMFDerivWithinAt (𝓡 4) (𝓡∂ 4) toModelMap K p A :=
      ⟨_, (hsm.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt⟩
    refine ⟨hsm, A, hA, ?_⟩
    have h := ((hvald _).hasMFDerivAt.comp_hasMFDerivWithinAt p hA).congr_of_eventuallyEq
      (f₁ := toModel) (eventuallyEq_of_mem self_mem_nhdsWithin fun q hq => (hval q hq).symm)
      (hval p hp).symm
    have hud : UniqueMDiffWithinAt (𝓡 4) K p := by
      rw [hK]
      exact (uniqueDiffWithinAt_hollow h1 h2 hc).uniqueMDiffWithinAt
    have he := UniqueMDiffWithinAt.eq hud h
      ((((contDiffAt_toModel ha hb hd).contMDiffAt.mdifferentiableAt
        (by simp)).hasMFDerivAt).hasMFDerivWithinAt)
    refine (Function.Bijective.of_comp_iff' (hvalb _) _).1 ?_
    have hb' := hbij p hp hc
    rw [← congrArg DFunLike.coe he] at hb'
    exact hb'

end HandleCalculus

end
