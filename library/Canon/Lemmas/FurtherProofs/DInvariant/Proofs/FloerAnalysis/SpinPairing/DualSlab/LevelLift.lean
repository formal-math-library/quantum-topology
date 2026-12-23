import Canon.Lemmas.FloerAnalysis.SpinPairing.SlabChart
import Canon.Lemmas.FloerAnalysis.SpinPairing.SlabValue
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Order.CompletePartialOrder

/-!
# The lift of the slab value on the level

In every band take `a i` times the difference of the jump at `δ = 0` and the step. This is
continuous on the level off the lower circles, is an integer beside them, jumps by `a i` across the
circle `i`, and lifts the slab value of `-a`
(`FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.levelLift`). The slab value is continuous on
the level and smooth as a function of the points crossing it.
-/

open scoped Manifold ContDiff Topology Real

open Set Filter Function FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinPairing

open _root_.FloerAnalysis.SpinPairing

/-- A function on the image of a compact set is continuous at a point where it is continuous in
the parameters at every preimage. -/
theorem continuousWithinAt_image {X Z Y : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] [TopologicalSpace Y] {K : Set X} (hK : IsCompact K) {A : X → Z}
    (hA : ContinuousOn A K) {f : Z → Y} {q : Z}
    (h : ∀ a ∈ K, A a = q → ContinuousWithinAt (f ∘ A) K a) :
    ContinuousWithinAt f (A '' K) q := by
  intro s hs
  obtain ⟨O, hOo, hO, hOs⟩ : ∃ O, IsOpen O ∧ (∀ a ∈ K, A a = q → a ∈ O) ∧
      ∀ a ∈ K ∩ O, f (A a) ∈ s := by
    choose U hUo haU hU using fun a : {a // a ∈ K ∧ A a = q} =>
      mem_nhdsWithin.1 (h a a.2.1 a.2.2 (show s ∈ 𝓝 (f (A a)) by rwa [a.2.2]))
    exact ⟨⋃ a, U a, isOpen_iUnion hUo,
      fun a ha e => mem_iUnion.2 ⟨⟨a, ha, e⟩, haU _⟩,
      fun a ⟨ha, ho⟩ => by
        obtain ⟨b, hb⟩ := mem_iUnion.1 ho
        exact hU b ⟨hb, ha⟩⟩
  have hcl : IsClosed (A '' (K \ O)) :=
    ((hK.diff hOo).image_of_continuousOn (hA.mono sdiff_subset)).isClosed
  refine mem_map.2 (mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
    (hcl.isOpen_compl.mem_nhds ?_)) self_mem_nhdsWithin) ?_)
  · rintro ⟨a, ⟨ha, ho⟩, e⟩
    exact ho (hO a ha e)
  · rintro _ ⟨hn, a, ha, rfl⟩
    exact hOs a ⟨ha, by_contra fun ho => hn ⟨a, ⟨ha, ho⟩, rfl⟩⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L)

/-- The lift on the level of the slab value of `-a`, jumping by `a i` across the circle `i`. -/
def levelLift (a : Fin g → ℤ) (q : M) : ℝ :=
  open scoped Classical in
  if h : ∃ i, q ∈ B.band i then
    a h.choose * ((if 0 < B.descend h.choose Prod.fst q then 1 else 0) -
      slabStep (B.ε h.choose) (B.descend h.choose Prod.fst q))
  else 0

omit [T2Space M] in
/-- The values in a band. -/
theorem levelLift_param (a : Fin g → ℤ) (i : Fin g) {p : ℝ × ℝ} (hp : p ∈ B.strip i) :
    levelLift B a (B.param i p) =
      a i * ((if 0 < p.1 then 1 else 0) - slabStep (B.ε i) p.1) := by
  have h : ∃ j, B.param i p ∈ B.band j := ⟨i, p, hp, rfl⟩
  rw [levelLift, dif_pos h]
  have hj : h.choose = i := by
    by_contra hne
    exact disjoint_left.1 (B.disjoint hne) h.choose_spec ⟨p, hp, rfl⟩
  rw [hj, B.descend_param i (G := Prod.fst) (fun δ θ => rfl) hp]

omit [T2Space M] in
/-- Near the circle it is the jump. -/
theorem levelLift_param_small (a : Fin g → ℤ) (i : Fin g) {p : ℝ × ℝ}
    (hp : |p.1| ≤ B.ε i / 4) :
    levelLift B a (B.param i p) = ((a i * if 0 < p.1 then 1 else 0 : ℤ) : ℝ) := by
  rw [levelLift_param B a i ⟨abs_le.1 (hp.trans (by linarith [B.ε_pos i])), mem_univ _⟩,
    slabStep_eq_zero (B.ε_pos i) (le_of_abs_le hp)]
  split_ifs <;> simp

omit [T2Space M] in
/-- Off the bands it is zero. -/
theorem levelLift_of_notMem (a : Fin g → ℤ) {q : M} (hq : ∀ i, q ∉ B.band i) :
    levelLift B a q = 0 := by
  rw [levelLift, dif_neg fun ⟨i, hi⟩ => hq i hi]

omit [T2Space M] in
/-- It is odd in the coefficients. -/
theorem levelLift_neg (a : Fin g → ℤ) (q : M) : levelLift B (-a) q = -levelLift B a q := by
  by_cases h : ∃ i, q ∈ B.band i
  · obtain ⟨i, p, hp, rfl⟩ := h
    erw [levelLift_param B _ i hp, levelLift_param B _ i hp]
    simp
  · rw [levelLift_of_notMem B _ (not_exists.1 h), levelLift_of_notMem B _ (not_exists.1 h),
      neg_zero]

omit [T2Space M] in
/-- Its exponential is the slab value. -/
theorem exp_levelLift (a : Fin g → ℤ) (q : M) :
    (Circle.exp (2 * π * levelLift B a q) : ℂ) = slabValue B (-a) q := by
  by_cases h : ∃ i, q ∈ B.band i
  · obtain ⟨i, p, hp, rfl⟩ := h
    erw [levelLift_param B _ i hp, slabValue_param B _ i hp]
    refine congrArg Subtype.val (Circle.exp_eq_exp.2 ?_)
    by_cases h0 : 0 < p.1
    · exact ⟨a i, by rw [if_pos h0]; push_cast [Pi.neg_apply]; ring⟩
    · exact ⟨0, by rw [if_neg h0]; push_cast [Pi.neg_apply]; ring⟩
  · rw [levelLift_of_notMem B _ (not_exists.1 h), slabValue_of_notMem B _ (not_exists.1 h),
      mul_zero, Circle.exp_zero, Circle.coe_one]

/-- A function of the level given in the bands by the height, and constant off them and on their
edges, is continuous where it is so in the heights. -/
theorem continuousWithinAt_of_height {Y : Type*} [TopologicalSpace Y] {G : Fin g → ℝ → Y}
    {f : M → Y} {y₀ : Y} (hin : ∀ i, ∀ p ∈ B.strip i, f (B.param i p) = G i p.1)
    (hout : ∀ q, (∀ i, q ∉ B.band i) → f q = y₀) (hedge : ∀ i δ, |δ| = B.ε i → G i δ = y₀)
    {q : M}
    (hG : ∀ i δ θ, |δ| ≤ B.ε i → B.param i (δ, θ) = q → ContinuousAt (G i) δ) :
    ContinuousWithinAt f F.level q := by
  choose U hUo hU using fun i => exists_isOpen_inter
    (S := F.level) (O := F.openBand i (B.R i) (B.ε i))
    (by
      rintro _ ⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩
      exact F.exit_mem_level (B.crossing i δ θ (abs_lt.2 hδ).le))
    (by
      rintro _ ⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩
      exact image_annulus_mem_nhdsWithin (B.isRadius i) (B.ε_le i) (B.crossing i) (abs_lt.2 hδ))
  set Rest : Set M := F.level \ ⋃ i, U i
  have hout' : ∀ r ∈ Rest, f r = y₀ := fun r hr => by
    by_cases h : ∃ i, r ∈ B.band i
    · obtain ⟨i, ⟨δ, θ⟩, hp, rfl⟩ := h
      show f (B.param i (δ, θ)) = y₀
      rw [hin i _ hp]
      refine hedge i δ ((abs_le.2 hp.1).antisymm (not_lt.1 fun hlt => hr.2 (mem_iUnion.2 ⟨i, ?_⟩)))
      have h' : B.param i (δ, θ) ∈ F.openBand i (B.R i) (B.ε i) :=
        ⟨(δ, θ), ⟨abs_lt.1 hlt, mem_univ _⟩, rfl⟩
      rw [hU i] at h'
      exact h'.1
    · exact hout r (not_exists.1 h)
  have hcov : F.level ⊆ (⋃ i, B.band i) ∪ Rest := fun r hr => by
    by_cases h : r ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      have h' : r ∈ F.openBand i (B.R i) (B.ε i) := (hU i).ge ⟨hi, hr⟩
      exact Or.inl (mem_iUnion.2 ⟨i, image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl) h'⟩)
    · exact Or.inr ⟨hr, h⟩
  refine ContinuousWithinAt.mono (ContinuousWithinAt.union ?_ ?_) hcov
  · rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
    intro i
    set K := Icc (-B.ε i) (B.ε i) ×ˢ Icc (0 : ℝ) (2 * π)
    have hK : K ⊆ B.strip i := prod_mono le_rfl (subset_univ _)
    have himg : B.band i ⊆ B.param i '' K := fun r hr => by
      obtain ⟨p, hp, hp2, rfl⟩ := B.exists_param_Ico i hr 0
      exact ⟨p, ⟨hp.1, hp2.1, by linarith [hp2.2]⟩, rfl⟩
    refine (continuousWithinAt_image (isCompact_Icc.prod isCompact_Icc)
      ((B.continuousOn_param i).mono hK) ?_).mono himg
    rintro ⟨δ, θ⟩ hp e
    exact (((hG i δ θ (abs_le.2 hp.1) e).comp (f := Prod.fst) continuousAt_fst
      ).continuousWithinAt).congr (fun r hr => hin i r (hK hr)) (hin i _ (hK hp))
  · by_cases hqR : q ∈ Rest
    · exact (continuousWithinAt_const (b := y₀)).congr hout' (hout' q hqR)
    · refine continuousWithinAt_of_notMem_closure fun h => hqR ?_
      rwa [(F.isClosed_level.sdiff (isOpen_iUnion hUo)).closure_eq] at h

/-- The lift is continuous on the level off the circles. -/
theorem continuousWithinAt_levelLift (a : Fin g → ℤ) {q : M}
    (hqc : ∀ i, q ∉ F.circle i) : ContinuousWithinAt (levelLift B a) F.level q := by
  refine continuousWithinAt_of_height B
    (G := fun i δ => a i * ((if 0 < δ then 1 else 0) - slabStep (B.ε i) δ))
    (fun i p hp => levelLift_param B a i hp) (fun r hr => levelLift_of_notMem B a hr)
    (fun i δ hδ => ?_) fun i δ θ hδ e => ?_
  · rcases abs_choice δ with e | e <;> rw [e] at hδ
    · rw [if_pos (by linarith [B.ε_pos i]), hδ,
        slabStep_eq_one (B.ε_pos i) (by linarith [B.ε_pos i]), sub_self, mul_zero]
    · rw [if_neg (by linarith [B.ε_pos i]),
        slabStep_eq_zero (B.ε_pos i) (by linarith [B.ε_pos i]), sub_self, mul_zero]
  · have h0 : δ ≠ 0 := fun h => hqc i (by
      rw [← e, h]
      exact equator_exit_mem_circle (B.isRadius i)
        (B.crossing i 0 θ (by simpa using (B.ε_pos i).le)))
    refine continuousAt_const.mul
      (ContinuousAt.sub ?_ (contDiff_slabStep _).continuous.continuousAt)
    rcases h0.lt_or_gt with h0 | h0
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (mem_of_superset (Iio_mem_nhds h0) fun x (hx : x < 0) => (if_neg (not_lt.2 hx.le)).symm)
    · exact (continuousAt_const (y := (1 : ℝ))).congr
        (mem_of_superset (Ioi_mem_nhds h0) fun x (hx : 0 < x) => (if_pos hx).symm)

/-- Beside a circle the lift is an integer. -/
theorem eventually_levelLift_int (a : Fin g → ℤ) {i : Fin g} {θ : ℝ} :
    ∀ᶠ q in 𝓝[F.level] B.param i (0, θ), ∃ m : ℤ, levelLift B a q = m := by
  have h0 := B.ε_pos i
  refine mem_of_superset (image_annulus_mem_nhdsWithin (B.isRadius i) (ε := B.ε i / 4)
    (by linarith [B.ε_le i]) (fun δ θ h => B.crossing i δ θ (h.trans (by linarith)))
    (by simp [h0])) ?_
  rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
  exact ⟨_, levelLift_param_small B a i (abs_lt.2 hp).le⟩

/-- The slab value is smooth as a function of the crossing points. -/
theorem contMDiffAt_slabValue_exit (a : Fin g → ℤ) {p : M} (hp : p ∈ F.crossing) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun q => slabValue B a (F.exit q)) p := by
  by_cases hb : ∃ i δ θ, |δ| < B.ε i ∧ B.param i (δ, θ) = F.exit p
  · obtain ⟨i, δ, θ, hδ, e⟩ := hb
    set z : R3 := !₂[δ, F.time p, θ]
    have hz : z ∈ slabStrip B i := by simpa [slabStrip, z] using hδ
    have hzp : slabPoint B i z = p := by
      show F.Θ (-(F.time p)) (B.param i (δ, θ)) = p
      rw [e]
      exact F.flow_neg _ _
    set h : R3 → ℂ := fun y => (Circle.exp (2 * π * (a i * slabStep (B.ε i) (y 0))) : ℂ)
    have hh : ∀ y ∈ slabStrip B i, ∀ y' ∈ slabStrip B i, slabPoint B i y = slabPoint B i y' →
        h y = h y' := fun y hy y' hy' he => by simp only [h, (eq_of_slabPoint hy hy' he).1]
    have hsm : ContDiffAt ℝ ∞ h z := by
      refine ContDiff.contDiffAt ?_
      simp only [h, Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.mul
        ((contDiff_slabStep _).comp (contDiff_piLp_apply (p := 2)))))).mul contDiff_const).cexp
    refine (hzp ▸ contMDiffAt_slabFactor (isOpen_slabStrip B i) subset_rfl hh hz hsm
      ).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_image_slabPoint (isOpen_slabStrip B i) subset_rfl).mem_nhds
      ⟨z, hz, hzp⟩] with q hq
    obtain ⟨y, hy, rfl⟩ := hq
    rw [slabFactor_slabPoint hh hy, exit_slabPoint hy,
      slabValue_param B a i (p := (y 0, y 2)) ⟨abs_le.1 (le_of_lt hy), mem_univ _⟩]
  · simp only [not_exists, not_and] at hb
    set Z : Set M := ⋃ i, B.param i '' (Icc (B.ε i / 4) (B.ε i / 2) ×ˢ Icc 0 (2 * π))
    have hZ : IsClosed Z := isClosed_iUnion_of_finite fun i =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((B.continuousOn_param i).mono
        (prod_mono (fun x hx => ⟨by linarith [hx.1, B.ε_pos i], by linarith [hx.2, B.ε_pos i]⟩)
          (subset_univ _)))).isClosed
    have hnot : F.exit p ∉ Z := fun h => by
      obtain ⟨i, ⟨δ, θ⟩, ⟨hδ, -⟩, e⟩ := mem_iUnion.1 h
      exact hb i δ θ (abs_lt.2 ⟨by linarith [hδ.1, B.ε_pos i], by linarith [hδ.2, B.ε_pos i]⟩) e
    refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(F.continuousAt_exit hp).eventually_mem (hZ.isOpen_compl.mem_nhds hnot)]
      with q hq
    by_cases hband : ∃ i, F.exit q ∈ B.band i
    · obtain ⟨i, hi⟩ := hband
      obtain ⟨⟨δ, θ⟩, hs, hθ, e⟩ := B.exists_param_Ico i hi 0
      have hout : ¬(B.ε i / 4 ≤ δ ∧ δ ≤ B.ε i / 2) := fun h => hq
        (mem_iUnion.2 ⟨i, (δ, θ), ⟨h, hθ.1, by linarith [hθ.2]⟩, e⟩)
      rw [← e, slabValue_param B a i hs]
      rcases le_total δ (B.ε i / 4) with h | h
      · rw [slabStep_eq_zero (B.ε_pos i) h, mul_zero, mul_zero, Circle.exp_zero, Circle.coe_one]
      · rw [slabStep_eq_one (B.ε_pos i) (le_of_not_ge fun h' => hout ⟨h, h'⟩), mul_one,
          show 2 * π * (a i : ℝ) = 0 + a i * (2 * π) by ring,
          Circle.exp_eq_exp.2 ⟨a i, rfl⟩, Circle.exp_zero, Circle.coe_one]
    · exact slabValue_of_notMem B a (not_exists.1 hband)

end FurtherProofs.DInvariant.FloerAnalysis.SpinPairing
