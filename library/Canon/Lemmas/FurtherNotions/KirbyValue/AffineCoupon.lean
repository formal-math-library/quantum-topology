/-
Planar drawings with other parameters across the coupons.
-/
import Canon.Lemmas.RibbonGraph.PlanarDrawing

/-!
# Planar drawings with affine coupons

In a planar drawing the places across a square may be run through with any speed: when the first
coordinate of a square depends on the first parameter only, the value of the drawing is the value
of the drawing with affine squares.

## Main results

* `FurtherNotions.KirbyValue.exists_affine`: the drawing with affine squares.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

variable {G : RibbonGraphB} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {col : G.Colouring C} {A B : Boundary C} {P : PlanarCurves G}
  {a b : Fin G.coupons → ℝ → ℝ}

/-- The drawing with the places `b` across the squares. -/
def withAcross (P : PlanarCurves G) (b : Fin G.coupons → ℝ → ℝ) : PlanarCurves G where
  curve := P.curve
  across c q := b c q.1
  low := P.low
  high := P.high

/-- The places across a square are a smooth function of the first parameter. -/
theorem contDiff_place (hP : P.IsGood col A B) (ha : ∀ c q, P.across c q = a c q.1)
    (c : Fin G.coupons) : ContDiff ℝ ∞ (a c) := by
  have h : a c = fun x => P.across c (x, 0) := funext fun x => (ha c (x, 0)).symm
  rw [h]
  exact (hP.contDiff_across c).comp (contDiff_prodMk_left 0)

/-- The places across a square increase with the first parameter. -/
theorem deriv_place_pos (hP : P.IsGood col A B) (ha : ∀ c q, P.across c q = a c q.1)
    (c : Fin G.coupons) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < deriv (a c) x := by
  have h := hP.across_increases c (x, 0) ⟨hx, left_mem_Icc.2 zero_le_one⟩
  have e : P.across c = fun q => a c q.1 := funext (ha c)
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => a c q.1)
      (deriv (a c) x • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) :=
    HasDerivAt.comp_hasFDerivAt (x, 0)
      ((contDiff_place hP ha c).differentiable (by simp) x).hasDerivAt hasFDerivAt_fst
  rw [e, h1.fderiv] at h
  simpa using h

/-- Two increasing functions with the same values at `0` and `1` take the same values between. -/
theorem exists_eq_of_strictMono {f g : ℝ → ℝ} (hf : Continuous f) (hg : StrictMonoOn g (Icc 0 1))
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ y ∈ Icc (0 : ℝ) 1, f y = g x ∧ (x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1) := by
  have hx' : g x ∈ Icc (f 0) (f 1) := by
    rw [h0, h1]
    exact ⟨hg.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1,
      hg.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2⟩
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hx'
  refine ⟨y, hy, e, fun hx₁ => ⟨hy.1.lt_of_ne ?_, hy.2.lt_of_ne ?_⟩⟩
  · rintro rfl
    exact (hg (left_mem_Icc.2 zero_le_one) hx hx₁.1).ne (h0.symm.trans e)
  · rintro rfl
    exact (hg hx (right_mem_Icc.2 zero_le_one) hx₁.2).ne (e.symm.trans h1)

/-- The drawing remains a ribbon graph when the places across the squares are run through with
another speed. -/
theorem isGood_withAcross (hP : P.IsGood col A B) (ha : ∀ c q, P.across c q = a c q.1)
    (hb : ∀ c, ContDiff ℝ ∞ (b c)) (hb' : ∀ c, ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (b c) x)
    (h0 : ∀ c, b c 0 = a c 0) (h1 : ∀ c, b c 1 = a c 1) : (withAcross P b).IsGood col A B := by
  have hma (c) : StrictMonoOn (a c) (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (contDiff_place hP ha c).continuous.continuousOn
    fun x hx => deriv_place_pos hP ha c (interior_subset hx)
  have hmb (c) : StrictMonoOn (b c) (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (hb c).continuous.continuousOn fun x hx => hb' c x (interior_subset hx)
  have hsq (c) {q : ℝ × ℝ} (hq : q ∈ unitSquare) : ∃ q' ∈ unitSquare, q'.2 = q.2 ∧
      P.square c q' = (withAcross P b).square c q := by
    obtain ⟨y, hy, e, -⟩ := exists_eq_of_strictMono (contDiff_place hP ha c).continuous (hmb c)
      (h0 c).symm (h1 c).symm hq.1
    exact ⟨(y, q.2), ⟨hy, hq.2⟩, rfl, Prod.ext ((ha c _).trans e) rfl⟩
  exact
    { annular := hP.annular
      contDiff := hP.contDiff
      regular := hP.regular
      injective := hP.injective
      contDiff_across := fun c => (hb c).comp contDiff_fst
      across_increases := fun c q hq => by
        have h : HasFDerivAt ((withAcross P b).across c)
            (deriv (b c) q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
          HasDerivAt.comp_hasFDerivAt q
            ((hb c).differentiable (by simp) q.1).hasDerivAt hasFDerivAt_fst
        rw [h.fderiv]
        simpa using hb' c q.1 hq.1
      high_pos := hP.high_pos
      square_mem := fun c q hq => by
        obtain ⟨q', hq', -, e⟩ := hsq c hq
        exact e ▸ hP.square_mem c q' hq'
      square_injective := fun c c' q hq q' hq' h => by
        obtain ⟨p, hp, -, e⟩ := hsq c hq
        obtain ⟨p', hp', -, e'⟩ := hsq c' hq'
        exact hP.square_injective c c' p hp p' hp' (e.trans (h.trans e'.symm))
      avoids := fun r c s hs q hq h => by
        obtain ⟨q', hq', e₂, e⟩ := hsq c hq
        obtain ⟨e', top, h1, h2, h3⟩ := hP.avoids r c s hs q' hq' (h.trans e.symm)
        exact ⟨e', top, h1, h2, e₂ ▸ h3⟩
      attached := fun c top => by
        obtain ⟨xs, hs, hmem, hF⟩ := hP.attached c top
        choose! φ hφ hφe hφo using fun x (hx : x ∈ Icc (0 : ℝ) 1) =>
          exists_eq_of_strictMono (hb c).continuous (hma c) (h0 c) (h1 c) hx
        have hxs : ∀ x ∈ xs, x ∈ Icc (0 : ℝ) 1 := fun x hx => Ioo_subset_Icc_self (hmem x hx)
        refine ⟨xs.map φ, ?_, ?_, ?_⟩
        · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
          refine (List.sortedLT_iff_pairwise.1 hs).imp_of_mem fun {x y} hx hy hxy => ?_
          refine (hmb c).lt_iff_lt (hφ x (hxs x hx)) (hφ y (hxs y hy)) |>.1 ?_
          rw [hφe x (hxs x hx), hφe y (hxs y hy)]
          exact hma c (hxs x hx) (hxs y hy) hxy
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          exact hφo x (hxs x hx) (hmem x hx)
        · rw [List.forall₂_map_right_iff]
          refine List.forall₂_iff_get.2 ⟨hF.length_eq, fun i hi hi' => ?_⟩
          obtain ⟨h1, h2⟩ := (List.forall₂_iff_get.1 hF).2 i hi hi'
          refine ⟨h1.trans (Prod.ext ?_ rfl), h2⟩
          exact (ha c _).trans (hφe _ (hxs _ (List.get_mem _ _))).symm
      mem := hP.mem
      free := hP.free
      covered := hP.covered }

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The drawing with affine squares** has the same value. -/
theorem exists_affine (hP : P.IsGood col A B) (ha : ∀ c q, P.across c q = a c q.1)
    (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred) {D : Diagram A B}
    (hD : D.shape = P.shape col) :
    ∃ D' : Diagram A B,
      D'.shape = (withAcross P fun c x => a c 0 + (a c 1 - a c 0) * x).shape col ∧
      (withAcross P fun c x => a c 0 + (a c 1 - a c 0) * x).IsGood col A B ∧
      (∀ c, a c 0 < a c 1) ∧ D'.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  have hac := contDiff_place hP ha
  have hlt (c) : a c 0 < a c 1 := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (hac c).continuous.continuousOn (fun x hx => deriv_place_pos hP ha c (interior_subset hx))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  let m : ℝ → Fin G.coupons → ℝ → ℝ := fun u c x =>
    (1 - u) * a c x + u * (a c 0 + (a c 1 - a c 0) * x)
  have hm (u c x) : HasDerivAt (m u c) ((1 - u) * deriv (a c) x + u * (a c 1 - a c 0)) x :=
    ((((hac c).differentiable (by simp) x).hasDerivAt.const_mul _).add
      ((((hasDerivAt_id x).const_mul _).const_add _).const_mul u)).congr_deriv (by simp)
  have hgood : ∀ u ∈ Icc (0 : ℝ) 1, (withAcross P (m u)).IsGood col A B := fun u hu =>
    isGood_withAcross hP ha (fun c => by have := hac c; fun_prop) (fun c x hx => by
      rw [(hm u c x).deriv]
      have h1 := deriv_place_pos hP ha c hx
      have h2 := sub_pos.2 (hlt c)
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa using h1
      · have := mul_nonneg (sub_nonneg.2 hu.2) h1.le
        have := mul_pos hu0 h2
        linarith) (fun c => by simp only [m]; ring) fun c => by simp only [m]; ring
  have e1 : m 1 = fun c x => a c 0 + (a c 1 - a c 0) * x := by
    funext c x
    simp [m]
  have e0 : withAcross P (m 0) = P := by
    cases P
    simp only [withAcross, m, PlanarCurves.mk.injEq, true_and, and_true]
    funext c q
    exact (show (1 - 0) * a c q.1 + 0 * (a c 0 + (a c 1 - a c 0) * q.1) = a c q.1 by ring).trans
      (ha c q).symm
  rw [← e1]
  have hg1 := hgood 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨D', hD'⟩ := hg1.exists_diagram hA hB
  refine ⟨D', hD', hg1, hlt, (PlanarCurves.presentedVal_eq_of_family hθ
    (fun u => withAcross P (m u)) (fun r => (hP.contDiff r).comp contDiff_snd) (fun c => ?_)
    (fun _ => contDiff_const) (fun _ => contDiff_const) hgood hA hB (hD.trans (by rw [e0]))
    hD').symm⟩
  have := hac c
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => a c z.2.1 := this.comp contDiff_snd.fst
  show ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
    (1 - z.1) * a c z.2.1 + z.1 * (a c 0 + (a c 1 - a c 0) * z.2.1)
  fun_prop

end FurtherNotions.KirbyValue

end
