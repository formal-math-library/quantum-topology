/-
Unit balls over the flat two-point disc with arbitrary morphisms on their coupons.
-/
import Canon.Lemmas.FurtherTheory.FRSCorrelator.DiscNetwork
import Canon.Lemmas.DefectTQFT.FRS.TwoPointFilling.Drawing
import Canon.Lemmas.DefectTQFT.FRS.TwoPointFilling.Sheet

/-!
# Balls read by networks of the two-point disc

The turned ball with the squeezed two-point drawing, its two coupons carrying any morphisms `φ`,
is read through `TwoPointFilling.connect` as the network of the flat disc with the fields `ψ` whose
coupons have been relabelled by `φ`.  That network is placed as prescribed and its shadow is a
cell decomposition; it is assembled by the rules only when `φ` is `ψ`.  The file does not use the
cobordisms of the construction, so that it can be read next to wrong variants of their definition.

## Main definitions

* `FurtherTheory.FRSCorrelator.ball`: the ball with the graph.
* `FurtherTheory.FRSCorrelator.readNetwork`: the network it is read as.

## Main results

* `FurtherTheory.FRSCorrelator.image_ribbons`, `FurtherTheory.FRSCorrelator.image_coupons`: the
  two figures agree in the connecting region.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Set Filter
open CGP.UnitBall
open RibbonGraphB hiding squeeze
open DefectTQFT DefectTQFT.FRS DefectTQFT.FlatDisc DefectTQFT.ArcBall DefectTQFT.RoundSheets
  DefectTQFT.RoundSphere DefectTQFT.TwoPointDisc DefectTQFT.TwoPointFilling
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

theorem lenSq_squeeze_lt_iff {p : ℝ × ℝ} (hp : lenSq p ≤ 1) :
    lenSq (squeeze p) < 1 ↔ lenSq p < 1 := by
  rcases hp.eq_or_lt with h | h
  · refine iff_of_false ?_ h.not_lt
    have h' : p.1 ^ 2 + p.2 ^ 2 = 1 := h
    rw [squeeze, h', factor_one, mul_one]
    exact h.not_lt
  · refine iff_of_true ?_ h
    have h' : p.1 ^ 2 + p.2 ^ 2 < 1 := h
    have h1 : factor (p.1 ^ 2 + p.2 ^ 2) ≤ 1 := factor_one ▸ monotone_factor h'.le
    have h2 := factor_pos (p.1 ^ 2 + p.2 ^ 2)
    show (p.1 * factor (p.1 ^ 2 + p.2 ^ 2)) ^ 2 + p.2 ^ 2 < 1
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_one₀ h1 h2.le h1) (sq_nonneg p.1)]

/-- A drawn point of the disc in the open cube is in the open disc. -/
theorem lenSq_lt_of_draw_mem {p : ℝ × ℝ} (hp : p ∈ drawn) (h1 : lenSq p ≤ 1)
    (h : draw p ∈ openCube) : lenSq p < 1 := by
  refine lt_of_le_of_ne h1 fun he => ?_
  rcases hp with hp | ⟨hx, -⟩
  · linarith
  obtain ⟨x, y⟩ := p
  obtain rfl : x = 0 := hx
  have h2 : y ^ 2 = 1 := by simpa [lenSq] using he
  have h3 := h.2.2
  rcases sq_eq_one_iff.1 h2 with rfl | rfl
  · rw [show draw ((0 : ℝ), (1 : ℝ)) = _ from draw_pole true] at h3
    exact lt_irrefl _ h3
  · rw [show draw ((0 : ℝ), (-1 : ℝ)) = _ from draw_pole false] at h3
    exact lt_irrefl _ h3

/-- The middle plane of the tube is met straight across. -/
theorem fderiv_lineTube_across {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) (h0 : p.2.1 = 0) :
    fderiv ℝ lineTube p (0, 1, 0) = (0, 3 * ballScale (p.1 / 3), 0) := by
  have hw := one_sub_sq_sub_sq_pos_of_mem_tubeDomain hp
  obtain ⟨u, v, w⟩ := p
  obtain rfl : v = 0 := h0
  have hline : HasDerivAt (fun t : ℝ => ((u, t, w) : ℝ × ℝ × ℝ)) (0, 1, 0) 0 :=
    (hasDerivAt_const (0 : ℝ) u).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk
      (hasDerivAt_const (0 : ℝ) w))
  have hd := ((contDiffOn_lineTube.contDiffAt
    (isOpen_tubeDomain.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  refine (hd.comp_hasDerivAt (0 : ℝ) hline).unique ?_
  have hroot : HasDerivAt (fun t : ℝ => u * Real.sqrt (1 - t ^ 2 - w ^ 2)) 0 0 := by
    have h := (((((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1).sub_const (w ^ 2)).sqrt
      (by simpa using hw.ne')).const_mul u
    simpa using h
  have hside : HasDerivAt (fun t : ℝ => 3 * ballScale (u / 3) * t) (3 * ballScale (u / 3)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (3 * ballScale (u / 3))
  refine (hroot.prodMk (hside.prodMk (hasDerivAt_const (0 : ℝ)
    (3 * ballScale (u / 3) * w)))).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, lineTube, ballTube, Prod.smul_mk, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

variable (B : CGP.UnitBall.Model)

theorem ballPoint_draw {p : ℝ × ℝ} (hp : p ∈ drawn) (h : lenSq p < 1) :
    ballPoint B (ballChart B (draw p)) = ((squeeze p).1, 0, (squeeze p).2) := by
  rw [ballPoint, ι_ballChart B (draw_mem_tubeNhd hp h), draw, transfer_cupTube (place_mem hp h),
    rotation_lineTube_place hp]

/-- The drawing seen over the disc. -/
def seen (q : ℝ × ℝ × ℝ) : Carrier × ℝ :=
  connect B (ballChart B q)

theorem seen_draw {p : ℝ × ℝ} (hp : p ∈ drawn) (h : lenSq p < 1) :
    seen B (draw p) = (flatPt (squeeze p), 0) := by
  simp only [seen, connect, ballPoint_draw B hp h]
  rfl

theorem mdifferentiableAt_seen {q : ℝ × ℝ × ℝ} (hq : q ∈ tubeNhd) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (seen B) q :=
  ((contMDiff_connect B).mdifferentiable (by simp) _).comp q
    (((contMDiffOn_ballChart B).contMDiffAt
      (isOpen_tubeNhd.mem_nhds hq)).mdifferentiableAt (by simp))

theorem mfderiv_seen {q : ℝ × ℝ × ℝ} (hq : q ∈ tubeNhd) (v : ℝ × ℝ × ℝ) :
    mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B) (ballChart B q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) q v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (seen B) q v :=
  (mfderiv_comp_apply q ((contMDiff_connect B).mdifferentiable (by simp) _)
    (((contMDiffOn_ballChart B).contMDiffAt (isOpen_tubeNhd.mem_nhds hq)).mdifferentiableAt
      (by simp)) v).symm

/-- A vector of the ball that crosses the middle plane straight is vertical over the disc. -/
theorem mfderiv_connect_of_ballPoint {w : B.W.carrier} {X : TangentSpace (𝓡∂ (2 + 1)) w} {l : ℝ}
    (h : (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) w X : ℝ × ℝ × ℝ) = (0, l, 0)) :
    (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B) w X :
      EuclideanSpace ℝ (Fin 2) × ℝ) = l • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have h1 := mfderiv_comp_apply w ((contMDiff_solidPoint _).mdifferentiableAt (by simp))
    ((contMDiff_connect B w).mdifferentiableAt (by simp)) X
  rw [show solidPoint ∘ connect B = ballPoint B from funext (solidPoint_connect B),
    (hasMFDerivAt_solidPoint _).mfderiv] at h1
  have h2 := h.symm.trans h1
  set Y : EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B) w X
  change ((0, l, 0) : ℝ × ℝ × ℝ) =
    shuffle (flatDeriv (x := (connect B w).1) Y.1, Y.2) at h2
  simp only [shuffle, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk.injEq] at h2
  refine Prod.ext ((eq_zero_of_flatDeriv (x := (connect B w).1)
    (Prod.ext h2.1.symm h2.2.2.symm)).trans (smul_zero l).symm) ?_
  exact h2.2.1.symm.trans (mul_one l).symm

/-- The framing of the drawing is vertical over the disc. -/
theorem mfderiv_seen_framing {p : ℝ × ℝ} (hp : p ∈ drawn) (h : lenSq p < 1) :
    (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B) (ballChart B (draw p))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) (draw p) (0, 1, 0)) :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
      (3 * ballScale ((place p).1 / 3)) • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  refine mfderiv_connect_of_ballPoint B
    ((mfderiv_ballPoint_ballChart B (draw_mem_tubeNhd hp h) _).trans ?_)
  have e := fderiv_transfer_comp (place_mem hp h) (0, 1, 0)
  rw [fderiv_cupTube_two] at e
  rw [show fderiv ℝ transfer (draw p) (0, 1, 0) = _ from
    e.trans (fderiv_lineTube_across (place_mem hp h) rfl), ArcBall.rotation_apply]
  simp
  rfl

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] (ms : Bool → Mod C A) {c : Bool → C}
  (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
  (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b))
  (φ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)

/-- The colours of the four ribbons of the drawing. -/
abbrev ribbonColours : Fin 4 → C :=
  ![c true, c false, (ms false).X, (ms true).X]

/-- The two-point drawing in the ball. -/
def ballGraph : CobordismGraph (S := DecoratedSurface.empty)
    (S' := arcSphere ![c true, c false]) B.W where
  bottom := Boundary.empty
  top := topPoints ![c true, c false]
  diagram := tubeDiagram (ribbonColours ms (c := c)) (φ true) (φ false)
  nhd := tubeNhd
  chart _ := ballChart B
  isOpen_nhd := isOpen_tubeNhd
  support_subset_nhd := by
    rintro p ⟨hp, hcube⟩
    rcases hp with hp | hp
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      change Fin 4 at r
      exact draw_mem_tubeNhd (stroke_mem_drawn r hs) (lenSq_lt_of_draw_mem (stroke_mem_drawn r hs)
        (stroke_mem ⟨by norm_num, le_rfl⟩ r hs).1 hcube)
    · obtain ⟨c', q, hq, rfl⟩ := mem_iUnion.1 hp
      exact draw_mem_tubeNhd (squarePt_mem_drawn hq) (lenSq_squarePt_lt c' hq)
  contMDiffOn_chart _ := contMDiffOn_ballChart B
  injOn_chart _ := injOn_ballChart B
  preservesAt_chart _ _ hp := preservesAt_ballChart B hp
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end := by
    rintro _ ⟨r, rfl⟩
    exact ⟨endMark ![c true, c false] r, mem_range_self r,
      ⟨_, band_mem_tubeNhd r ⟨le_rfl, one_pos⟩⟩, isProductEnd_endMark B _ r⟩
  marks_top := by
    rintro _ ⟨r, rfl⟩
    exact ⟨topPoint ![c true, c false] r, mem_range_self r,
      ⟨_, band_mem_tubeNhd r ⟨le_rfl, one_pos⟩⟩, isProductEnd_endMark B _ r⟩

/-- The ball with the drawing whose coupons carry `φ`. -/
def ball : DecoratedCobordism DecoratedSurface.empty (turnedDouble ms ψ hψ).surface :=
  ⟨B.W, ballGraph B ms φ, 0⟩

/-- The ball seen over the disc. -/
abbrev ballReading (w : (ball B ms ψ hψ φ).toBordismB.carrier) : (discPair ms ψ hψ).carrier × ℝ :=
  connect B w

/-- The ball is the connecting manifold of the flat disc. -/
theorem isConnectingManifold_ball :
    (turnedDouble ms ψ hψ).IsConnectingManifold (ball B ms ψ hψ φ).toBordismB
      (ballReading B ms ψ hψ φ) where
  contMDiff := contMDiff_connect B
  injective := connect_injective B
  preserves := preserves_connect B
  range_eq := range_connect B
  outEnd := connect_outEnd B

/-- The network of the disc with the fields `ψ`, its coupons relabelled by `φ`. -/
def readNetwork : Network (discPair ms ψ hψ) :=
  { discNet (squeezedTwoPoint ms ψ hψ) with
    colouring := discColouring (ribbonColours ms (c := c)) (φ true) (φ false) }

/-- Relabelled or not, the network is placed as prescribed. -/
theorem isPlacedIn_readNetwork (h : (discPair ms ψ hψ).carrier → ℝ) :
    (readNetwork ms ψ hψ φ).IsPlacedIn h :=
  isPlacedIn_discNet (squeezedTwoPoint ms ψ hψ) h

/-- Relabelled or not, the shadow of the network is a cell decomposition. -/
theorem hasCellDecomposition_readNetwork : (readNetwork ms ψ hψ φ).HasCellDecomposition :=
  (isFRS_discNet (squeezedTwoPoint ms ψ hψ) (turnedDouble ms ψ hψ)).2.2

theorem flatHeight_pos_iff {p : ℝ × ℝ} (hp : lenSq p ≤ 1) :
    (0 : ℝ) ^ 2 < flatHeight (flatPt (squeeze p)) ↔ lenSq p < 1 := by
  rw [← lenSq_squeeze_lt_iff hp, flatHeight,
    flatCoord_flatPt ((squeeze_mem_disc_iff p).2 hp)]
  unfold lenSq
  constructor <;> intro h <;> linarith

/-- The ribbons of the ball, seen over the disc, are those of the network inside the region. -/
theorem image_ribbons :
    (fun z : Σ w : B.W.carrier,
        TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C => (⟨connect B z.1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B) z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B) z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C)) '' (ballGraph B ms φ).figure.1 =
      {z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ((readNetwork ms ψ hψ φ).strand r s).2 ^ 2 <
          flatHeight ((readNetwork ms ψ hψ φ).strand r s).1 ∧
        ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ x : ℝ,
          z = ⟨(readNetwork ms ψ hψ φ).strand r s,
            a • curveVelocity ((readNetwork ms ψ hψ φ).strand r) s,
            b • (readNetwork ms ψ hψ φ).framing r s +
              x • curveVelocity ((readNetwork ms ψ hψ φ).strand r) s,
            (readNetwork ms ψ hψ φ).colouring.ribbon r⟩} := by
  have hL : (1 : ℝ) ∈ Icc (1 / 25 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hpt : ∀ {p : ℝ × ℝ}, lenSq p ≤ 1 →
      (squeezedTwoPoint ms ψ hψ).pt p = flatPt (squeeze p) :=
    fun h => squeezedTwoPoint_pt ms ψ hψ h
  have hne : (ballGraph B ms φ).nhd.Nonempty := ⟨_, band_mem_tubeNhd 0 ⟨le_rfl, one_pos⟩⟩
  rw [show (ballGraph B ms φ).figure.1 =
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (⟨ballChart B z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) z.1 z.2.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) z.1 z.2.2.1, z.2.2.2⟩ :
          Σ w : B.W.carrier, TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C)) ''
        {z ∈ (tubeDiagram (ribbonColours ms (c := c)) (φ true) (φ false)).figure.1 |
          z.1 ∈ openCube} from
    congrArg Prod.fst (iSup_pos hne)]
  set N := readNetwork ms ψ hψ φ
  have himage : ∀ (r : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → lenSq (stroke 1 r s) < 1 →
      ∀ a b x : ℝ,
      (⟨connect B (ballChart B (draw (stroke 1 r s))),
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B)
          (ballChart B (draw (stroke 1 r s)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) (draw (stroke 1 r s))
            ((a * outward true) • deriv (fun t => draw (stroke 1 r t)) s)),
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B)
          (ballChart B (draw (stroke 1 r s)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) (draw (stroke 1 r s))
            (b • ((0, 1, 0) : ℝ × ℝ × ℝ) + x • deriv (fun t => draw (stroke 1 r t)) s)),
        ribbonColours ms (c := c) r⟩ :
        Σ x : Carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) =
      ⟨N.strand r s, a • curveVelocity (N.strand r) s,
        (b * (3 * ballScale ((place (stroke 1 r s)).1 / 3))) •
            ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) + x • curveVelocity (N.strand r) s,
        ribbonColours ms (c := c) r⟩ := by
    intro r s hs hlt a b x
    have hp := stroke_mem_drawn r hs
    have hat : N.strand r s = seen B (draw (stroke 1 r s)) :=
      ((congrArg (fun y => (y, (0 : ℝ))) (hpt hlt.le)).trans (seen_draw B hp hlt).symm :)
    have hd := HasMFDerivAt.comp s
      (mdifferentiableAt_seen B (draw_mem_tubeNhd hp hlt)).hasMFDerivAt
      ((contDiff_draw.comp (contDiff_stroke one_pos r)).differentiable (by simp)
        s).hasFDerivAt.hasMFDerivAt
    have hnear : ∀ᶠ t in 𝓝[Icc 0 1] s,
        N.strand r t = (seen B ∘ (draw ∘ stroke 1 r)) t := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (((contDiff_lenSq.continuous.comp (contDiff_stroke one_pos r).continuous).tendsto
          s).eventually (Iio_mem_nhds hlt)), self_mem_nhdsWithin] with t ht htI
      exact ((congrArg (fun y => (y, (0 : ℝ))) (hpt (le_of_lt ht))).trans
        (seen_draw B (stroke_mem_drawn r htI) ht).symm :)
    have hw := hd.hasMFDerivWithinAt.congr_of_eventuallyEq hnear hat
    have hv : (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ) =
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B)
          (ballChart B (draw (stroke 1 r s)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) (draw (stroke 1 r s))
            (deriv (fun t => draw (stroke 1 r t)) s)) := by
      unfold curveVelocity
      refine (DFunLike.congr_fun (hw.mfderivWithin
        ((uniqueDiffOn_Icc (zero_lt_one' ℝ) s hs).uniqueMDiffWithinAt)) (1 : ℝ)).trans ?_
      refine Eq.trans ?_ (mfderiv_seen B (draw_mem_tubeNhd hp hlt) _).symm
      show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (seen B) (draw (stroke 1 r s))
        (fderiv ℝ (fun t => draw (stroke 1 r t)) s 1) = _
      rw [fderiv_apply_one_eq_deriv]
      rfl
    have hlin : ∀ (L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)
        (y z : ℝ × ℝ × ℝ) (v w : EuclideanSpace ℝ (Fin 2) × ℝ) (l : ℝ), v = L y → L z = l • w →
        L ((a * outward true) • y) = a • v ∧ L (b • z + x • y) = (b * l) • w + x • v := by
      intro L y z v w l hy hz
      rw [map_smul, map_add, map_smul, map_smul, ← hy, hz, smul_smul,
        show outward true = 1 from rfl, mul_one]
      exact ⟨rfl, rfl⟩
    have hf := mfderiv_seen_framing B hp hlt
    have h2 := hlin ((mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B)
        (ballChart B (draw (stroke 1 r s)))).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) (draw (stroke 1 r s))))
      _ _ _ _ _ hv hf
    exact Sigma.ext hat.symm (heq_of_eq (Prod.ext h2.1 (Prod.ext h2.2 rfl)))
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, x, rfl⟩, hin⟩, rfl⟩, rfl⟩
    change Fin 4 at r
    have hlt := lenSq_lt_of_draw_mem (stroke_mem_drawn r hs) (stroke_mem hL r hs).1 hin
    refine ⟨r, s, hs, ?_, a, ha, b * (3 * ballScale ((place (stroke 1 r s)).1 / 3)),
      mul_pos hb (mul_pos three_pos (ballScale_pos _)), x, himage r s hs hlt a b x⟩
    show (0 : ℝ) ^ 2 < flatHeight ((squeezedTwoPoint ms ψ hψ).pt (stroke 1 r s))
    rw [hpt hlt.le]
    exact (flatHeight_pos_iff hlt.le).2 hlt
  · rintro ⟨r, s, hs, hh, a, ha, b, hb, x, rfl⟩
    change Fin 4 at r
    have hlt : lenSq (stroke 1 r s) < 1 := by
      have h : (0 : ℝ) ^ 2 < flatHeight ((squeezedTwoPoint ms ψ hψ).pt (stroke 1 r s)) := hh
      rw [hpt (stroke_mem hL r hs).1] at h
      exact (flatHeight_pos_iff (stroke_mem hL r hs).1).1 h
    have hl : (0 : ℝ) < 3 * ballScale ((place (stroke 1 r s)).1 / 3) :=
      mul_pos three_pos (ballScale_pos _)
    refine ⟨_, ⟨_, ⟨⟨r, s, hs, a, ha, b / (3 * ballScale ((place (stroke 1 r s)).1 / 3)),
      div_pos hb hl, x, rfl⟩, draw_mem_openCube (stroke_mem_drawn r hs) hlt⟩, rfl⟩,
      (himage r s hs hlt a _ x).trans ?_⟩
    rw [div_mul_cancel₀ _ hl.ne']
    rfl

/-- The coupons of the ball, seen over the disc, are those of the network. -/
theorem image_coupons :
    (fun w => (connect B ∘ w.1, w.2)) '' (ballGraph B ms φ).figure.2 =
      {w : (unitSquare → Carrier × ℝ) × Arrow C | ∃ c₀,
        w.2 = Arrow.mk ((readNetwork ms ψ hψ φ).colouring.coupon c₀) ∧
        IsSameCoupon (fun q => ((readNetwork ms ψ hψ φ).plaque c₀ (q : ℝ × ℝ), (0 : ℝ))) w.1} := by
  have hpt : ∀ {p : ℝ × ℝ}, lenSq p ≤ 1 →
      (squeezedTwoPoint ms ψ hψ).pt p = flatPt (squeeze p) :=
    fun h => squeezedTwoPoint_pt ms ψ hψ h
  have hne : (ballGraph B ms φ).nhd.Nonempty := ⟨_, band_mem_tubeNhd 0 ⟨le_rfl, one_pos⟩⟩
  rw [show (ballGraph B ms φ).figure.2 =
      {w | ∃ w₀ ∈ (tubeDiagram (ribbonColours ms (c := c)) (φ true) (φ false)).figure.2,
        w.2 = w₀.2 ∧ IsSameCoupon (ballChart B ∘ w₀.1) w.1} from
    congrArg Prod.snd (iSup_pos hne)]
  have hsq : ∀ i : Fin 2, connect B ∘ (ballChart B ∘
        unitSquare.domRestrict fun q => draw (squarePt i q)) =
      fun q : unitSquare => (((readNetwork ms ψ hψ φ).plaque i (q : ℝ × ℝ), 0) : Carrier × ℝ) :=
    fun i => funext fun q => (seen_draw B (squarePt_mem_drawn q.2)
      (lenSq_squarePt_lt i q.2)).trans
        (congrArg (fun y => (y, (0 : ℝ))) (hpt (lenSq_squarePt_lt i q.2).le)).symm
  ext w
  constructor
  · rintro ⟨w', ⟨_, ⟨i, rfl⟩, hw, hs⟩, rfl⟩
    exact ⟨i, hw, hsq i ▸ IsSameCoupon.comp_left hs _⟩
  · obtain ⟨w₁, w₂⟩ := w
    rintro ⟨i, hw, ρ, hρ, h1, h2⟩
    refine ⟨(fun q => ballChart B (draw (squarePt i (ρ q : ℝ × ℝ))), w₂),
      ⟨_, ⟨i, rfl⟩, hw, ρ, fun q => rfl, h1, h2⟩, Prod.ext (funext fun q => ?_) rfl⟩
    exact (congrFun (hsq i) (ρ q)).trans (hρ q).symm

end FurtherTheory.FRSCorrelator

end
