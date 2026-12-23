/-
Lemmas only: a small turn makes an extended sheet transversal to the lines of the lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.LineStraighten
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.PathValues
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Turnable
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Extended sheets turned into transversal ones

For almost every small angle the turned value misses the vertices and is a regular value along
every line of the lattice.  An extended sheet that is straight where both signs meet, turned by
such an angle, is transversal to the lines; on every small rounding the turn is a path of sheets
added to the given one.

## Main results

* `FloerLinks.Lattice.exists_transversal_of_extended`
* `FloerLinks.Lattice.exists_placed_of_extended`: straightened, it is placed.
-/

noncomputable section

open Set Function Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open MeasureTheory (volume)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- Countably many curves in the plane have small angles that are regular values of all their
angles and are not those of their starts. -/
theorem exists_regular_angle {ι : Type*} [Countable ι] (f : ι → ℝ → ℂ)
    (hf : ∀ i, Differentiable ℝ (f i)) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ s ∈ Ioo 0 δ, ∀ i, f i 0 ≠ Complex.exp ((s : ℂ) * Complex.I) ∧
      ∀ x, f i x = Complex.exp ((s : ℂ) * Complex.I) →
        (Complex.exp (-(s : ℂ) * Complex.I) * deriv (f i) x).im ≠ 0 := by
  set H : ι → ℝ → ℝ := fun i x => (Complex.log (f i x)).im
  set C : ι → Set ℝ := fun i =>
    {x | f i x ∈ Complex.slitPlane ∧ (deriv (f i) x / f i x).im = 0}
  have hnull : ∀ i, volume (H i '' C i ∪ {H i 0}) = 0 := fun i => by
    refine MeasureTheory.measure_union_null ?_ (by simp)
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun x hx => ?_) fun x _ => by
        simp [ContinuousLinearMap.det, LinearMap.det_zero' (Module.Basis.singleton Unit ℝ)]
    have h₁ : HasDerivAt (H i) (deriv (f i) x / f i x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((hf i x).hasDerivAt.clog_real hx.1)
    rw [hx.2] at h₁
    simpa using h₁.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨s, hs, hbad⟩ : ∃ s ∈ Ioo 0 δ, s ∉ ⋃ i, H i '' C i ∪ {H i 0} := by
    by_contra! hall
    have := MeasureTheory.measure_mono_null hall (MeasureTheory.measure_iUnion_null hnull)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  have hlog : ∀ {i x}, f i x = Complex.exp ((s : ℂ) * Complex.I) → H i x = s := fun {i x} hx => by
    simp only [H, hx]
    rw [Complex.log_exp] <;> simp <;> linarith [hs.1, hs.2, Real.pi_gt_three]
  refine ⟨s, hs, fun i => ⟨fun h => hbad ?_, fun x hx h0 => hbad ?_⟩⟩
  · exact mem_iUnion.2 ⟨i, .inr (hlog h).symm⟩
  · refine mem_iUnion.2 ⟨i, .inl ⟨x, ⟨?_, ?_⟩, hlog hx⟩⟩
    · rw [hx]
      exact .inl (by linarith [re_exp_mul_I_pos (s := s) (abs_le.2 ⟨by linarith [hs.1],
        by linarith [hs.2]⟩)])
    · rwa [hx, div_eq_mul_inv, ← Complex.exp_neg, mul_comm, ← neg_mul]

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {φ ψ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- A shift moves a point at most its angle times its modulus. -/
theorem norm_circleShift_sub_le (s : ℝ) (w : ℂ) : ‖circleShift s w - w‖ ≤ |s| * ‖w‖ := by
  rw [circleShift, ← mul_sub_one, norm_mul, mul_comm |s|, ← Complex.ofReal_neg]
  refine mul_le_mul_of_nonneg_left ((norm_exp_mul_I_sub_one_le _).trans ?_) (norm_nonneg w)
  rw [abs_neg, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg s) (Real.smoothTransition.le_one _)

/-- Near a turned value the shifted map has the turned imaginary part. -/
theorem fderiv_im_circleShift {s : ℝ} (hs : |s| ≤ 1) {f : Space → ℂ} {y : Space}
    (hf : DifferentiableAt ℝ f y) (hy : f y = Complex.exp ((s : ℂ) * Complex.I)) (w : Space) :
    fderiv ℝ (fun z => (circleShift s (f z)).im) y w =
      (Complex.exp (-(s : ℂ) * Complex.I) * fderiv ℝ f y w).im := by
  have hre : 0 < (f y).re := by
    rw [hy]
    linarith [re_exp_mul_I_pos hs]
  have he : (fun z => (circleShift s (f z)).im) =ᶠ[𝓝 y] turnedIm s f := by
    filter_upwards [(Complex.continuous_re.continuousAt.comp hf.continuousAt).eventually
      (lt_mem_nhds hre)] with z hz
    rw [circleShift_of_re_nonneg s (le_of_lt hz)]
    rfl
  rw [he.fderiv_eq, fderiv_turnedIm hf]

/-- A point of the line along an axis through a vertex. -/
theorem eq_vertexPoint_add (hN : 0 < N) {v : Vertex} {r : Plane} {y : Space}
    (hy : ∀ q, q ≠ r → y (axisIndex q) * N = normalCoord q v) :
    y = vertexPoint N v + (y (axisIndex r) - vertexPoint N v (axisIndex r)) •
      EuclideanSpace.single (axisIndex r) (1 : ℝ) := by
  ext i
  obtain ⟨q, rfl⟩ : ∃ q, axisIndex q = i := by
    fin_cases i
    exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
  rw [add_smul_single_apply]
  rcases eq_or_ne q r with rfl | hq
  · rw [if_pos rfl, add_sub_cancel]
  · rw [if_neg hq, add_zero, vertexPoint_apply_axisIndex, eq_div_iff (Nat.cast_ne_zero.2 hN.ne'),
      hy q hq]

/-- **A small turn makes an extended sheet transversal to the lines.** -/
theorem exists_transversal_of_extended (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hfill : P.filled = ∅) (h : IsExtendedSheet N κ L c₀ P ψ e g)
    (hsmall : ∃ ν : ℝ, 0 < ν ∧ ∀ κ' ∈ Ioc 0 ν,
      ∃ (e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (Φ : ℝ → SphereThree → ℂ),
        IsModel N κ' L c₀ P e' ∧ P.IsSheetPath Φ ∧ Φ 0 = φ ∧
          ((∀ x ∈ P.side, φ x ≠ -1) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, Φ u x ≠ -1) ∧
          ∀ x ∈ P.side, ∀ y, Canon.toSphereThree y = e' x → g y = Φ 1 x)
    (hst : IsStraightAtMixed N L c₀ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, |s| ≤ ε ∧ IsTransversalSheet N κ L c₀ P φ e (circleShift s ∘ g) := by
  classical
  set U := openRegion N L.sheets c₀
  have : Fintype Plane := ⟨planes, mem_planes⟩
  have : Countable Vertex := Function.Injective.countable
    (f := fun v : Vertex => (v.x, v.y, v.z)) fun v w h => by
      simp only [Prod.mk.injEq] at h
      exact Vertex.ext h.1 h.2.1 h.2.2
  choose! G hG hGe hGn hGf _ using h.sector
  obtain ⟨r₀, γ, hγ, hb⟩ := h.bounded
  obtain ⟨δ, hδ, hT⟩ := exists_hasTurnableValue hN hac h hst
  obtain ⟨ν, hν, hsm⟩ := hsmall
  set V := {v | ∃ a p, IsExposed L.sheets v a p}
  have hV : V.Finite := finite_exposedVertices L.squares.finite_toSet
  -- what holds for all small angles
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ V, ∀ o a p, SameRegion L.sheets c₀ (octantCube v o) →
      SameSector L.sheets v o a → IsExposed L.sheets v a p →
      (∀ y ∈ faceBox N v a p, G v o y = Complex.exp ((t : ℂ) * Complex.I) →
        ∃ w : Space, w (axisIndex p) = 0 ∧
          (Complex.exp (-(t : ℂ) * Complex.I) * fderiv ℝ (G v o) y w).im ≠ 0) ∧
      ∀ b q, IsNegFace L.sheets L.neg v a p → SameSector L.sheets v o b →
        IsExposed L.sheets v b q → ¬IsNegFace L.sheets L.neg v b q →
        ∀ y ∈ faceBox N v a p ∩ faceBox N v b q, G v o y = Complex.exp ((t : ℂ) * Complex.I) →
        ∃ r, (∀ n : ℤ, y (axisIndex r) * N ≠ n) ∧ ∀ᶠ z in 𝓝 y, z ∈ sectorBox N L.sheets v o →
          (y + (z (axisIndex r) - y (axisIndex r)) • EuclideanSpace.single (axisIndex r) (1 : ℝ))
              ∈ sectorBox N L.sheets v o ∧
            G v o z = G v o (y + (z (axisIndex r) - y (axisIndex r)) •
              EuclideanSpace.single (axisIndex r) (1 : ℝ)) := by
    refine hV.eventually_all.2 fun v _ => eventually_all.2 fun o => eventually_all.2 fun a =>
      eventually_all.2 fun p => ?_
    by_cases hc : SameRegion L.sheets c₀ (octantCube v o) ∧ SameSector L.sheets v o a ∧
        IsExposed L.sheets v a p
    swap
    · exact Eventually.of_forall fun t h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ hc
    obtain ⟨hr, hs, he⟩ := hc
    have hst' : ∀ᶠ t : ℝ in 𝓝 0, ∀ b q, IsNegFace L.sheets L.neg v a p →
        SameSector L.sheets v o b → IsExposed L.sheets v b q →
        ¬IsNegFace L.sheets L.neg v b q → ∀ y ∈ faceBox N v a p ∩ faceBox N v b q,
        G v o y = Complex.exp ((t : ℂ) * Complex.I) →
        ∃ r, (∀ n : ℤ, y (axisIndex r) * N ≠ n) ∧ ∀ᶠ z in 𝓝 y, z ∈ sectorBox N L.sheets v o →
          (y + (z (axisIndex r) - y (axisIndex r)) • EuclideanSpace.single (axisIndex r) (1 : ℝ))
              ∈ sectorBox N L.sheets v o ∧
            G v o z = G v o (y + (z (axisIndex r) - y (axisIndex r)) •
              EuclideanSpace.single (axisIndex r) (1 : ℝ)) := by
      refine eventually_all.2 fun b => eventually_all.2 fun q => ?_
      by_cases hc : IsNegFace L.sheets L.neg v a p ∧ SameSector L.sheets v o b ∧
          IsExposed L.sheets v b q ∧ ¬IsNegFace L.sheets L.neg v b q
      swap
      · exact Eventually.of_forall fun t h₁ h₂ h₃ h₄ => absurd ⟨h₁, h₂, h₃, h₄⟩ hc
      filter_upwards [eventually_straight_turned hN (hG v o hr).continuous hr (hGe v o hr) hst hs
        he hc.1 hc.2.1 hc.2.2.1 hc.2.2.2] with t ht _ _ _ _ using ht
    filter_upwards [eventually_face_turned hN (hG v o hr) (hGf v o hr a p hs he), hst']
      with t ht ht' _ _ _ using ⟨ht, ht'⟩
  obtain ⟨ρ, hρ, hρall⟩ := Metric.eventually_nhds_iff.1 (hall.and (eventually_regular_turned hac h))
  obtain ⟨s, ⟨hs₀, hsm'⟩, hgen⟩ := exists_regular_angle
    (f := fun (i : Vertex × Octant × Plane) x =>
      if SameRegion L.sheets c₀ (octantCube i.1 i.2.1) then
        G i.1 i.2.1 (vertexPoint N i.1 + x • EuclideanSpace.single (axisIndex i.2.2) (1 : ℝ))
      else 0)
    (fun i => by
      split_ifs with hr
      · exact ((hG _ _ hr).differentiable (by simp)).comp
          ((differentiable_id.smul_const _).const_add _)
      · exact differentiable_const 0)
    (lt_min (lt_min hδ hγ) (lt_min (lt_min hε hρ) one_pos))
    ((min_le_right _ _).trans (min_le_right _ _))
  simp only [lt_min_iff] at hsm'
  obtain ⟨⟨hsδ, hsγ⟩, ⟨hsε, hsρ⟩, hs₁⟩ := hsm'
  have habs : |s| = s := abs_of_pos hs₀
  obtain ⟨hface, hreg⟩ := hρall (y := s) (by rwa [Real.dist_eq, sub_zero, habs])
  have hs1 : |s| ≤ 1 := habs.le.trans hs₁.le
  refine ⟨s, habs.le.trans hsε.le, ?_⟩
  refine ⟨h.model, contDiff_circleShift.comp_contDiffOn (contDiffOn_const.prodMk h.contDiffOn),
    fun y hy => (norm_circleShift s _).trans (h.norm_eq_one y hy), fun y hy h1 => ?_,
    ⟨r₀, γ - s, sub_pos.2 hsγ, fun y hy hr => ?_⟩, ⟨min ν δ, lt_min hν hδ, fun κ' hκ' => ?_⟩,
    fun v o hr => ?_, fun v o G' hr hG'c hG'e a p b q hsa hea hna hsb heb hnb y hy h1 => ?_⟩
  · -- regular
    have hy1 := (circleShift_eq_one_iff hs1).1 h1
    have hgd := (h.contDiffOn.contDiffAt ((isOpen_openRegion hac).mem_nhds hy)).differentiableAt
      (by simp)
    refine fun h0 => hreg y hy hy1 (ContinuousLinearMap.ext fun w => ?_)
    have e₁ := fderiv_im_circleShift hs1 hgd hy1 w
    rw [show (fun z => ((circleShift s ∘ g) z).im) = fun z => (circleShift s (g z)).im from rfl]
      at h0
    rw [fderiv_turnedIm hgd, ← e₁, h0]
  · -- far out
    have h₁ := hb y hy hr
    have h₂ := norm_circleShift_sub_le s (g y)
    rw [h.norm_eq_one y hy, mul_one, habs] at h₂
    have h₃ := norm_sub_le_norm_sub_add_norm_sub (g y) (circleShift s (g y)) 1
    rw [norm_sub_rev _ (g y)] at h₂
    show γ - s ≤ ‖circleShift s (g y) - 1‖
    linarith
  · -- small roundings
    obtain ⟨hκ₀, hκ₁⟩ := hκ'
    obtain ⟨e', Φ, hm, hΦ, hΦ0, hΦn, hread⟩ := hsm κ' ⟨hκ₀, hκ₁.trans (min_le_left _ _)⟩
    have hΨ : P.IsSheetPath fun u x => circleShift (u * s) (Φ 1 x) :=
      isSheetPath_circleShift hN hac hm hfill (hΦ.isSheet 1 ⟨zero_le_one, le_rfl⟩) h.contDiffOn
        hread hb hs1 (habs.le.trans_lt hsγ) fun t ht =>
          hT κ' ⟨hκ₀, hκ₁.trans (min_le_right _ _)⟩ t (ht.trans (habs.le.trans hsδ.le))
    obtain ⟨Θ, hΘ, hΘ0, hΘ1, hΘs⟩ := exists_joinedPath hΦ hΨ
      (funext fun x => by rw [zero_mul, circleShift_zero])
    refine ⟨e', Θ, hm, hΘ, hΘ0.trans hΦ0, fun hn u hu x hx => ?_, fun x hx y hy => ?_⟩
    · obtain ⟨v, hv, hv' | hv'⟩ := hΘs u hu <;> rw [hv']
      · exact hΦn hn v hv x hx
      · refine circleShift_ne_neg_one ?_ (hΦn hn 1 ⟨zero_le_one, le_rfl⟩ x hx)
        rw [abs_mul, abs_of_nonneg hv.1]
        exact mul_le_one₀ hv.2 (abs_nonneg s) hs1
    · rw [hΘ1]
      show circleShift s (g y) = _
      rw [one_mul, hread x hx y hy]
  · -- the sectors
    have hGd : ∀ y, DifferentiableAt ℝ (G v o) y := (hG v o hr).differentiable (by simp)
    refine ⟨circleShift s ∘ G v o,
      contDiff_circleShift.comp (contDiff_const.prodMk (hG v o hr)),
      fun z hz => congrArg (circleShift s) (hGe v o hr hz),
      fun z hz => (norm_circleShift s _).trans (hGn v o hr z hz), fun _ h1 => ?_,
      fun a p hsa hea y hy h1 => ?_, fun a p r hsa hea _ y hy hline h1 => ?_⟩
    · refine (hgen (v, o, .xy)).1 ?_
      simpa [hr] using (circleShift_eq_one_iff hs1).1 h1
    · have hy1 := (circleShift_eq_one_iff hs1).1 h1
      obtain ⟨w, hw, hw'⟩ := (hface v ⟨a, p, hea⟩ o a p hr hsa hea).1 y hy hy1
      refine ⟨w, hw, ?_⟩
      show fderiv ℝ (fun z => (circleShift s (G v o z)).im) y w ≠ 0
      rwa [fderiv_im_circleShift hs1 (hGd y) hy1]
    · have hy1 := (circleShift_eq_one_iff hs1).1 h1
      show fderiv ℝ (fun z => (circleShift s (G v o z)).im) y _ ≠ 0
      rw [fderiv_im_circleShift hs1 (hGd y) hy1]
      set x := y (axisIndex r) - vertexPoint N v (axisIndex r)
      have hyx := eq_vertexPoint_add hN hline
      have := (hgen (v, o, r)).2 x (by simp only [if_pos hr]; rwa [← hyx])
      have hd : HasDerivAt
          (fun t : ℝ => G v o (vertexPoint N v + t • EuclideanSpace.single (axisIndex r) (1 : ℝ)))
          (fderiv ℝ (G v o) y (EuclideanSpace.single (axisIndex r) 1)) x := by
        have h₁ : HasDerivAt
            (fun t : ℝ => vertexPoint N v + t • EuclideanSpace.single (axisIndex r) (1 : ℝ))
            (EuclideanSpace.single (axisIndex r) 1) x := by
          simpa using ((hasDerivAt_id x).smul_const
            (EuclideanSpace.single (axisIndex r) (1 : ℝ))).const_add (vertexPoint N v)
        have h₂ := (hGd y).hasFDerivAt
        nth_rw 2 [hyx] at h₂
        exact h₂.comp_hasDerivAt x h₁
      simp only [if_pos hr] at this
      rwa [hd.deriv] at this
  · -- straight where both signs meet
    have hsame : ∀ z ∈ sectorBox N L.sheets v o, G' z = circleShift s (G v o z) := by
      intro z hz
      obtain ⟨b, hb', hzb⟩ := mem_iUnion₂.1 hz
      refine eq_of_eventually_eq_octantBox hN hzb hG'c.continuousAt
        ((contDiff_circleShift.comp (contDiff_const.prodMk (hG v o hr))).continuous.continuousAt)
        (Eventually.of_forall fun w hw => ?_)
      have hwb : w ∈ sectorBox N L.sheets v o :=
        mem_iUnion₂.2 ⟨b, hb', mem_octantBox_iff.2 fun q => ⟨(hw q).1.le, (hw q).2.le⟩⟩
      have hwU : w ∈ U := by
        show w ∈ openRegion N L.sheets c₀
        rw [openRegion_eq hac]
        exact openCube_subset_openCells (R := {c | SameRegion L.sheets c₀ c})
          (hr.trans (SameSector.sameRegion hb')) hw
      exact (hG'e ⟨hwb, hwU⟩).trans (congrArg (circleShift s) (hGe v o hr ⟨hwb, hwU⟩).symm)
    have hys : y ∈ sectorBox N L.sheets v o := mem_iUnion₂.2 ⟨a, hsa, hy.1.1⟩
    obtain ⟨r, hn, hev⟩ := (hface v ⟨a, p, hea⟩ o a p hr hsa hea).2 b q hna hsb heb hnb y hy
      ((circleShift_eq_one_iff hs1).1 ((hsame y hys).symm.trans h1))
    refine ⟨r, hn, hev.mono fun z hz hzs => ?_⟩
    obtain ⟨hm, he⟩ := hz hzs
    rw [hsame z hzs, hsame _ hm, he]

/-- **An extended sheet that is straight where both signs meet is placed after a turn and a
straightening.** -/
theorem exists_placed_of_extended (hN : 0 < N) (hreg : L.IsRegular) (hfill : P.filled = ∅)
    (h : IsExtendedSheet N κ L c₀ P ψ e g)
    (hsmall : ∃ ν : ℝ, 0 < ν ∧ ∀ κ' ∈ Ioc 0 ν,
      ∃ (e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (Φ : ℝ → SphereThree → ℂ),
        IsModel N κ' L c₀ P e' ∧ P.IsSheetPath Φ ∧ Φ 0 = φ ∧
          ((∀ x ∈ P.side, φ x ≠ -1) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, Φ u x ≠ -1) ∧
          ∀ x ∈ P.side, ∀ y, Canon.toSphereThree y = e' x → g y = Φ 1 x)
    (hst : IsStraightAtMixed N L c₀ g) : ∃ g', IsPlacedSheet N κ L c₀ P φ e g' :=
  let ⟨_, _, ht⟩ := exists_transversal_of_extended hN hreg.acute hfill h hsmall hst one_pos
  ht.exists_placed hN hreg hfill

end FloerLinks.Lattice

end
