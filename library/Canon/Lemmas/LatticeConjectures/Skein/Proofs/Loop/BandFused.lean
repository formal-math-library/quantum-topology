/-
Two end coupons of an edge under one cap in the bent box of the edge.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.FusedCap
import Canon.Lemmas.LatticeConjectures.Skein.Loop.SameCoupon
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandDiagrams
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows

/-!
# Two end coupons under one cap

In the bent box of an edge two rectangles at the ends of the edge, the lanes below them and one
lane along the middle line between them are two upright coupons side by side under one cap, whose
value is the juxtaposition of the two coupons followed by the cap.

## Main definitions

* `LatticeConjectures.Skein.fusedBandFigure`: the figure in space.

## Main results

* `LatticeConjectures.Skein.BendProfile.exists_fusedDiagram`: its diagram in the bent box.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Filter RibbonGraphB
open RibbonDiagramB hiding signedObj
open TangleB.RibbonCat (signedObj)
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

/-- An increasing function takes the values between two of its values at a smooth increasing
place. -/
theorem exists_increasingPlace {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ y, 0 < deriv g y)
    {a b lo hi : ℝ} (hlh : lo < hi) (ha : g a < lo) (hb : hi < g b) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      ρ x ∈ Ioo a b ∧ g (ρ x) = lo + (hi - lo) * x ∧ 0 < deriv ρ x := by
  have hm := strictMono_of_deriv_pos hd
  have hab : a < b := hm.lt_iff_lt.1 (by linarith)
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ
    hg.contDiffOn hm.injective.injOn fun y _ => by
      have hne : fderiv ℝ g y 1 ≠ 0 := by
        rw [← deriv]
        exact (hd y).ne'
      have he : ∀ x, fderiv ℝ g y x = x * fderiv ℝ g y 1 := fun x => by
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      refine ⟨fun x z h => ?_, fun z => ⟨z / fderiv ℝ g y 1, by rw [he, div_mul_cancel₀ _ hne]⟩⟩
      rw [he x, he z] at h
      exact mul_right_cancel₀ hne h
  have hline : ContDiff ℝ ∞ fun x : ℝ => lo + (hi - lo) * x :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hex : ∀ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Ioo a b, g y = lo + (hi - lo) * x := fun x hx =>
    intermediate_value_Ioo hab.le hg.continuous.continuousOn
      ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  obtain ⟨ρ, hρ, hρe⟩ := exists_contDiff_eqOn_Icc
    (f := fun x => Function.invFunOn g univ (lo + (hi - lo) * x)) (a := 0) (b := 1)
    (hopen.preimage hline.continuous)
    (fun x hx => by
      obtain ⟨y, -, e⟩ := hex x hx
      exact ⟨y, mem_univ _, e⟩)
    (hinv.comp hline.contDiffOn fun x hx => hx)
  have heq : ∀ x ∈ Icc (0 : ℝ) 1, ρ x ∈ Ioo a b ∧ g (ρ x) = lo + (hi - lo) * x := fun x hx => by
    obtain ⟨y, hy, e⟩ := hex x hx
    rw [hρe x hx]
    simp only [← e, hm.injective.injOn.leftInvOn_invFunOn (mem_univ y), hy, and_self]
  refine ⟨ρ, hρ, fun x hx => ⟨(heq x hx).1, (heq x hx).2, ?_⟩⟩
  have h1 := deriv_eq_of_eqOn_Icc zero_lt_one ((hg.differentiable (by simp) _).comp x
    (hρ.differentiable (by simp) x)) (hline.differentiable (by simp) x)
    (fun z hz => (heq z hz).2) hx
  rw [((hg.differentiable (by simp) _).hasDerivAt.comp x
      (hρ.differentiable (by simp) x).hasDerivAt).deriv,
    ((hasDerivAt_id' x).const_mul (hi - lo) |>.const_add lo).deriv, mul_one] at h1
  exact pos_of_mul_pos_right (h1.symm ▸ sub_pos.2 hlh) (hd _).le

/-- There are bases of two coupons over the places from `lo` to `hi` across an edge, one on each
half of the bottom row of its bent box, around the two ends of the middle line. -/
theorem BendProfile.exists_couponBases (B : BendProfile) {lo hi : ℝ}
    (hlo : B.across (-B.width) < lo) (hhi : hi < B.across B.width) (h0 : lo < 0 ∧ 0 < hi) :
    ∃ ρ ρ' : ℝ → ℝ, ∃ y₀ y₁ : ℝ, (ContDiff ℝ ∞ ρ ∧ ∀ x ∈ Icc (0 : ℝ) 1,
        ρ x ∈ Ioo (0 : ℝ) (1 / 2) ∧ 0 < deriv ρ x ∧
        B.row (ρ x) ∈ Icc (1 / 6 - B.width) (1 / 6 + B.width) ∧
        B.across (1 / 6 - B.row (ρ x)) = hi - (hi - lo) * x) ∧
      (ContDiff ℝ ∞ ρ' ∧ ∀ x ∈ Icc (0 : ℝ) 1,
        ρ' x ∈ Ioo (1 / 2 : ℝ) 1 ∧ 0 < deriv ρ' x ∧
        B.row (ρ' x) ∈ Icc (5 / 6 - B.width) (5 / 6 + B.width) ∧
        B.across (B.row (ρ' x) - 5 / 6) = lo + (hi - lo) * x) ∧
      (y₀ ∈ Ioo (ρ 0) (ρ 1) ∧ B.row y₀ = 1 / 6) ∧ y₁ ∈ Ioo (ρ' 0) (ρ' 1) ∧ B.row y₁ = 5 / 6 := by
  have hw := B.width_le
  have hw' := B.width_pos
  have hlh : 0 < hi - lo := by linarith [h0.1, h0.2]
  have hm := strictMono_of_deriv_pos B.deriv_across_pos
  have hgl : ∀ y, HasDerivAt (fun y => -B.across (1 / 6 - B.row y))
      (-(deriv B.across (1 / 6 - B.row y) * -deriv B.row y)) y := fun y =>
    ((B.contDiff_across.differentiable (by simp) _).hasDerivAt.comp y
      ((B.contDiff_row.differentiable (by simp) y).hasDerivAt.const_sub _)).neg
  have hgr : ∀ y, HasDerivAt (fun y => B.across (B.row y - 5 / 6))
      (deriv B.across (B.row y - 5 / 6) * deriv B.row y) y := fun y =>
    (B.contDiff_across.differentiable (by simp) _).hasDerivAt.comp y
      ((B.contDiff_row.differentiable (by simp) y).hasDerivAt.sub_const _)
  obtain ⟨ρ, hρ, hρe⟩ := exists_increasingPlace (g := fun y => -B.across (1 / 6 - B.row y))
    (a := 0) (b := 1 / 2) (B.contDiff_across.comp (contDiff_const.sub B.contDiff_row)).neg
    (fun y => by
      rw [(hgl y).deriv]
      linarith [mul_pos (B.deriv_across_pos (1 / 6 - B.row y)) (B.deriv_row_pos y)])
    (neg_lt_neg (show lo < hi by linarith))
    (by rw [B.row_zero, sub_sub_cancel]; linarith)
    (by
      rw [B.row_half]
      linarith [hm (show (1 / 6 - 1 / 2 : ℝ) < -B.width by linarith)])
  obtain ⟨ρ', hρ', hρe'⟩ := exists_increasingPlace (g := fun y => B.across (B.row y - 5 / 6))
    (a := 1 / 2) (b := 1) (B.contDiff_across.comp (B.contDiff_row.sub contDiff_const))
    (fun y => by
      rw [(hgr y).deriv]
      exact mul_pos (B.deriv_across_pos _) (B.deriv_row_pos y))
    (show lo < hi by linarith)
    (by
      rw [B.row_half]
      linarith [hm (show (1 / 2 - 5 / 6 : ℝ) < -B.width by linarith)])
    (by rw [B.row_one, add_sub_cancel_left]; linarith)
  have hrowl : ∀ x ∈ Icc (0 : ℝ) 1,
      B.row (ρ x) ∈ Icc (1 / 6 - B.width) (1 / 6 + B.width) ∧
      B.across (1 / 6 - B.row (ρ x)) = hi - (hi - lo) * x := fun x hx => by
    have h := (hρe x hx).2.1
    have h' : B.across (1 / 6 - B.row (ρ x)) = hi - (hi - lo) * x := by linarith
    have h1 := hm.lt_iff_lt.1 (show B.across (-B.width) < B.across (1 / 6 - B.row (ρ x)) by
      nlinarith [hx.2])
    have h2 := hm.lt_iff_lt.1 (show B.across (1 / 6 - B.row (ρ x)) < B.across B.width by
      nlinarith [hx.1])
    exact ⟨⟨by linarith, by linarith⟩, h'⟩
  have hrowr : ∀ x ∈ Icc (0 : ℝ) 1,
      B.row (ρ' x) ∈ Icc (5 / 6 - B.width) (5 / 6 + B.width) ∧
      B.across (B.row (ρ' x) - 5 / 6) = lo + (hi - lo) * x := fun x hx => by
    have h := (hρe' x hx).2.1
    have h1 := hm.lt_iff_lt.1 (show B.across (-B.width) < B.across (B.row (ρ' x) - 5 / 6) by
      nlinarith [hx.1])
    have h2 := hm.lt_iff_lt.1 (show B.across (B.row (ρ' x) - 5 / 6) < B.across B.width by
      nlinarith [hx.2])
    exact ⟨⟨by linarith, by linarith⟩, h⟩
  have hmonl : StrictMono fun y => -B.across (1 / 6 - B.row y) := fun y z h =>
    neg_lt_neg (hm (by linarith [B.strictMono_row h]))
  have hmonr : StrictMono fun y => B.across (B.row y - 5 / 6) := fun y z h =>
    hm (by linarith [B.strictMono_row h])
  have he0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have he1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the ends of the middle line
  obtain ⟨hx0, hy0⟩ : hi / (hi - lo) ∈ Icc (0 : ℝ) 1 ∧
      ρ (hi / (hi - lo)) ∈ Ioo (ρ 0) (ρ 1) := by
    have hx : hi / (hi - lo) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h0.2.le hlh.le, (div_le_one hlh).2 (by linarith [h0.1])⟩
    have h : hi - (hi - lo) * (hi / (hi - lo)) = 0 := by
      rw [mul_div_cancel₀ _ hlh.ne', sub_self]
    refine ⟨hx, hmonl.lt_iff_lt.1 ?_, hmonl.lt_iff_lt.1 ?_⟩ <;>
      simp only [(hρe _ hx).2.1, (hρe _ he0).2.1, (hρe _ he1).2.1] <;> linarith [h0.1, h0.2]
  obtain ⟨hx1, hy1⟩ : -lo / (hi - lo) ∈ Icc (0 : ℝ) 1 ∧
      ρ' (-lo / (hi - lo)) ∈ Ioo (ρ' 0) (ρ' 1) := by
    have hx : -lo / (hi - lo) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [h0.1]) hlh.le, (div_le_one hlh).2 (by linarith [h0.2])⟩
    have h : lo + (hi - lo) * (-lo / (hi - lo)) = 0 := by
      rw [mul_div_cancel₀ _ hlh.ne', add_neg_cancel]
    refine ⟨hx, hmonr.lt_iff_lt.1 ?_, hmonr.lt_iff_lt.1 ?_⟩ <;>
      simp only [(hρe' _ hx).2.1, (hρe' _ he0).2.1, (hρe' _ he1).2.1] <;> linarith [h0.1, h0.2]
  set y₀ := ρ (hi / (hi - lo)) with hy₀
  set y₁ := ρ' (-lo / (hi - lo)) with hy₁
  have hrow0 : B.row y₀ = 1 / 6 := by
    have h := (hrowl _ hx0).2
    rw [mul_div_cancel₀ _ hlh.ne', sub_self, ← B.across_zero] at h
    linarith [hm.injective h]
  have hrow1 : B.row y₁ = 5 / 6 := by
    have h := (hrowr _ hx1).2
    rw [mul_div_cancel₀ _ hlh.ne', add_neg_cancel, ← B.across_zero] at h
    linarith [hm.injective h]
  exact ⟨ρ, ρ', y₀, y₁,
    ⟨hρ, fun x hx => ⟨(hρe x hx).1, (hρe x hx).2.2, hrowl x hx⟩⟩,
    ⟨hρ', fun x hx => ⟨(hρe' x hx).1, (hρe' x hx).2.2, hrowr x hx⟩⟩, ⟨hy0, hrow0⟩, hy1, hrow1⟩

variable {C : Type w} [Category.{v} C]

/-- Two squares may be replaced by the same coupons in the image of a figure. -/
theorem image_squares_congr {w w' z z' : unitSquare → ℝ × ℝ × ℝ} (hw : IsSameCoupon w w')
    (hz : IsSameCoupon z z') (f g : Arrow C) :
    Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id ((∅, {(w, f), (z, g)}) : Figure C) =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id ((∅, {(w', f), (z', g)}) : Figure C) :=
  image_eq_of_sameCoupon id rfl
    (by rintro x (rfl | rfl); exacts [⟨_, Or.inl rfl, rfl, hw⟩, ⟨_, Or.inr rfl, rfl, hz⟩])
    (by rintro x (rfl | rfl)
        exacts [⟨_, Or.inl rfl, rfl, hw.symm⟩, ⟨_, Or.inr rfl, rfl, hz.symm⟩])

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ) {n : ℕ}

/-- The figure of two end coupons of an edge joined along its middle line, above the pieces of the
lanes at the two ends. -/
def fusedBandFigure (e : E) (u : Fin n → ℝ) (a : Fin n → C × Bool) (a₀ : C × Bool) (lo hi : ℝ)
    (p q : Arrow C) : Figure C :=
  (⨆ i, curveFigureOn (Icc (19 / 512) (10 / 256)) (G.lanePoint e (u i)) (G.laneFraming e (u i))
      (outward (a i).2) (a i).1) ⊔
    (⨆ i, curveFigureOn (Icc (246 / 256) (493 / 512)) (G.lanePoint e (u i))
      (G.laneFraming e (u i)) (outward (a i).2) (a i).1) ⊔
    curveFigureOn (Icc (11 / 256) (245 / 256)) (G.lanePoint e 0) (G.laneFraming e 0)
      (outward a₀.2) a₀.1 ⊔
    (∅, {(unitSquare.domRestrict fun x => G.bandMap e (bandSquare false lo hi x), p),
      (unitSquare.domRestrict fun x => G.bandMap e (bandSquare true lo hi x), q)})

variable [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The lanes below the two coupons are pieces of the straight lanes at the two ends. -/
theorem BendProfile.map_bandLegs (B : BendProfile) {u : Fin n → ℝ} (hB : B.HasLanes u)
    (a : Fin n → C × Bool) (e : E) :
    (⨆ x ∈ ((boundary (listRow (List.ofFn a))).tensor
      (boundary (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2))))).pts,
      curveFigureOn (Icc 0 (B.width / 4))
        (fun t => ((1 / 2 : ℝ), x.1.2, t)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (outward x.2.2.2) x.2.2.1).map (B.bendBox G e) =
      (⨆ i, curveFigureOn (Icc (19 / 512) (10 / 256)) (G.lanePoint e (u i))
          (G.laneFraming e (u i)) (outward (a i).2) (a i).1) ⊔
        ⨆ i, curveFigureOn (Icc (246 / 256) (493 / 512)) (G.lanePoint e (u i))
          (G.laneFraming e (u i)) (outward (a i).2) (a i).1 := by
  have hw := B.width_le
  have hw' := B.width_pos
  have hline : ∀ y : ℝ, Differentiable ℝ fun t : ℝ => ((1 / 2 : ℝ), y, t) := fun y =>
    (differentiable_const _).prodMk ((differentiable_const _).prodMk differentiable_id)
  have hall : ∀ t, Differentiable ℝ fun s => B.along (t + s) := fun t =>
    (B.contDiff_along.differentiable (by simp)).comp (differentiable_id.const_add t)
  have halr : ∀ t, Differentiable ℝ fun s => B.along (t - s) := fun t =>
    (B.contDiff_along.differentiable (by simp)).comp (differentiable_id.const_sub t)
  have hlegl : ∀ i : Fin n, (curveFigureOn (Icc 0 (B.width / 4))
      (fun t => ((1 / 2 : ℝ), laneY n i / 2, t))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (a i).2) (a i).1).map (B.bendBox G e) =
      curveFigureOn (Icc (19 / 512) (10 / 256)) (G.lanePoint e (u i)) (G.laneFraming e (u i))
        (outward (a i).2) (a i).1 := fun i => by
    refine B.map_curveFigureOn_bendBox G e (by linarith) (hline _) (hall (1 / 6))
      (fun _ _ => rfl) (fun t ht => ?_) (fun t _ => ?_) ?_ _
    · rw [B.coords_left ⟨(hB i).1.1.le, (hB i).1.2.le⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩, bandDepth_half, (hB i).2.1]
    · rw [deriv_comp_const_add]
      cases (a i).2 <;> simpa [outward] using B.deriv_along_pos _
    · rw [(hall _).continuous.continuousOn.image_Icc_of_monotoneOn (by linarith)
        fun x _ y _ hxy => (strictMono_of_deriv_pos B.deriv_along_pos).monotone (by linarith),
        add_zero, B.along_start, B.along_quarter.1]
      norm_num
  have hlegr : ∀ i : Fin n, (curveFigureOn (Icc 0 (B.width / 4))
      (fun t => ((1 / 2 : ℝ), 1 / 2 + laneY n i.rev / 2, t))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (!(a i).2)) (a i).1).map (B.bendBox G e) =
      curveFigureOn (Icc (246 / 256) (493 / 512)) (G.lanePoint e (u i)) (G.laneFraming e (u i))
        (outward (a i).2) (a i).1 := fun i => by
    refine B.map_curveFigureOn_bendBox G e (by linarith) (hline _) (halr (5 / 6))
      (fun _ _ => rfl) (fun t ht => ?_) (fun t _ => ?_) ?_ _
    · rw [B.coords_right ⟨(hB i.rev).2.2.1.1.le, (hB i.rev).2.2.1.2.le⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩, bandDepth_half, (hB i.rev).2.2.2, Fin.rev_rev]
    · rw [deriv_comp_const_sub]
      cases (a i).2 <;> simpa [outward] using B.deriv_along_pos _
    · rw [(halr _).continuous.continuousOn.image_Icc_of_antitoneOn (by linarith)
        fun x _ y _ hxy => (strictMono_of_deriv_pos B.deriv_along_pos).monotone (by linarith),
        sub_zero, B.along_stop, B.along_quarter'.1]
      norm_num
  have hpts : ((boundary (listRow (List.ofFn a))).tensor
      (boundary (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2))))).pts =
      (range fun i : Fin n => (((1 / 2 : ℝ), laneY n i / 2), ((1 : ℝ), (0 : ℝ)), (a i).1, (a i).2))
        ∪ range fun i : Fin n => (((1 / 2 : ℝ), 1 / 2 + laneY n i.rev / 2), ((1 : ℝ), (0 : ℝ)),
          (a i).1, !(a i).2) := by
    ext x
    simp only [mem_union, mem_range]
    exact (mem_boundary_bandRow a).trans
      (or_congr (exists_congr fun _ => eq_comm) (exists_congr fun _ => eq_comm))
  rw [hpts, iSup_union, iSup_range, iSup_range, Figure.map_sup, Figure.map_iSup, Figure.map_iSup]
  simp only [hlegl, hlegr]

/-- Upright squares over a left and a right base of the bent box are the rectangles at the two
ends of the edge. -/
theorem BendProfile.isSameCoupon_bandSquare (B : BendProfile) (e : E) {ρ ρ' : ℝ → ℝ} {lo hi : ℝ}
    (hρ : ∀ x ∈ Icc (0 : ℝ) 1, B.row (ρ x) ∈ Icc (1 / 6 - B.width) (1 / 6 + B.width) ∧
      B.across (1 / 6 - B.row (ρ x)) = hi - (hi - lo) * x)
    (hρ' : ∀ x ∈ Icc (0 : ℝ) 1, B.row (ρ' x) ∈ Icc (5 / 6 - B.width) (5 / 6 + B.width) ∧
      B.across (B.row (ρ' x) - 5 / 6) = lo + (hi - lo) * x) :
    IsSameCoupon (unitSquare.domRestrict fun x => G.bandMap e (bandSquare false lo hi x))
        (B.bendBox G e ∘ unitSquare.domRestrict fun z =>
          ((1 / 2 : ℝ), ρ z.1, B.width / 4 + B.width / 2 * z.2)) ∧
      IsSameCoupon (unitSquare.domRestrict fun x => G.bandMap e (bandSquare true lo hi x))
        (B.bendBox G e ∘ unitSquare.domRestrict fun z =>
          ((1 / 2 : ℝ), ρ' z.1, B.width / 4 + B.width / 2 * z.2)) := by
  have hw := B.width_le
  have hw' := B.width_pos
  set η : ℝ → ℝ := fun x => B.width / 4 + B.width / 2 * x with hηdef
  have hη0 : η 0 = B.width / 4 := by simp [hηdef]
  have hη1 : η 1 = 3 * B.width / 4 := by
    simp only [hηdef]
    ring
  have hqI : ∀ x ∈ Icc (0 : ℝ) 1, η x ∈ Icc (-B.width) B.width := fun x hx =>
    ⟨by simp only [hηdef]; nlinarith [hx.1], by simp only [hηdef]; nlinarith [hx.2]⟩
  have hsl : IsSameCoupon (unitSquare.domRestrict fun x => G.bandMap e (bandSquare false lo hi x))
      (B.bendBox G e ∘ unitSquare.domRestrict fun z => ((1 / 2 : ℝ), ρ z.1, η z.2)) := by
    have hmono : StrictMono fun x => 256 * B.along (1 / 6 + η x) - 10 := fun x y h => by
      have := strictMono_of_deriv_pos B.deriv_along_pos
        (show 1 / 6 + η x < 1 / 6 + η y by simp only [hηdef]; nlinarith)
      simp only
      linarith
    have e0 : 256 * B.along (1 / 6 + η 0) - 10 = 0 := by rw [hη0, B.along_quarter.1]; norm_num
    have e1 : 256 * B.along (1 / 6 + η 1) - 10 = 1 := by rw [hη1, B.along_quarter.2]; norm_num
    refine isSameCoupon_of_height (hmono.strictMonoOn _)
      ((continuous_const.mul (B.contDiff_along.continuous.comp (continuous_const.add
        (continuous_const.add (continuous_const.mul continuous_id))))).sub
        continuous_const).continuousOn e0 e1
      (fun x => ⟨x.2.1, e0.ge.trans (hmono.monotone x.2.2.1),
        (hmono.monotone x.2.2.2).trans e1.le⟩) fun x => ?_
    change G.bandMap e (B.coords (1 / 2, ρ (x : ℝ × ℝ).1, η (x : ℝ × ℝ).2)) = _
    obtain ⟨hr, hv⟩ := hρ _ x.2.1
    rw [B.coords_left hr (hqI _ x.2.2), hv, bandDepth_half]
    simp only [Set.domRestrict, bandSquare, cond_false]
    ring_nf
  have hsr : IsSameCoupon (unitSquare.domRestrict fun x => G.bandMap e (bandSquare true lo hi x))
      (B.bendBox G e ∘ unitSquare.domRestrict fun z => ((1 / 2 : ℝ), ρ' z.1, η z.2)) := by
    have hmono : StrictMono fun x => 256 * (1 - B.along (5 / 6 - η x)) - 10 := fun x y h => by
      have := strictMono_of_deriv_pos B.deriv_along_pos
        (show 5 / 6 - η y < 5 / 6 - η x by simp only [hηdef]; nlinarith)
      simp only
      linarith
    have e0 : 256 * (1 - B.along (5 / 6 - η 0)) - 10 = 0 := by
      rw [hη0, B.along_quarter'.1]; norm_num
    have e1 : 256 * (1 - B.along (5 / 6 - η 1)) - 10 = 1 := by
      rw [hη1, B.along_quarter'.2]; norm_num
    refine isSameCoupon_of_height (hmono.strictMonoOn _)
      ((continuous_const.mul (continuous_const.sub (B.contDiff_along.continuous.comp
        (continuous_const.sub (continuous_const.add (continuous_const.mul continuous_id)))))).sub
        continuous_const).continuousOn e0 e1
      (fun x => ⟨x.2.1, e0.ge.trans (hmono.monotone x.2.2.1),
        (hmono.monotone x.2.2.2).trans e1.le⟩) fun x => ?_
    change G.bandMap e (B.coords (1 / 2, ρ' (x : ℝ × ℝ).1, η (x : ℝ × ℝ).2)) = _
    obtain ⟨hr, hv⟩ := hρ' _ x.2.1
    rw [B.coords_right hr (hqI _ x.2.2), hv, bandDepth_half]
    simp only [Set.domRestrict, bandSquare, cond_true]
    ring_nf
  exact ⟨hsl, hsr⟩

/-- A value on the two halves of the bottom row of a bent box, read on the whole row. -/
theorem evalObjTensor_inv_comp_rowEval (a : Fin n → C × Bool) {Y Z W : C}
    (p : obj (listRow (List.ofFn a)) ⟶ Y)
    (q : obj (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2))) ⟶ Z)
    (cap : Y ⊗ Z ⟶ W) :
    (RibbonGraphB.Boundary.evalObjTensor (boundary (listRow (List.ofFn a)))
        (boundary (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2))))).inv ≫
      (((rowEval (listRow (List.ofFn a))).hom ≫ p) ⊗ₘ
        ((rowEval (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2)))).hom ≫ q)) ≫ cap =
      (rowEval (bandRow a)).hom ≫ (p ⊗ₘ q) ≫ cap := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, ← Category.assoc (Iso.inv _)]
  exact congrArg (· ≫ (p ⊗ₘ q) ≫ cap)
    ((Iso.inv_comp_eq _).2 (evalObjTensor_comp_rowEval _ _).symm)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Two end coupons under one cap**: in the bent box of an edge their figure in space is that of
a diagram whose value is the juxtaposition of the coupons followed by the cap. -/
theorem BendProfile.exists_fusedDiagram (B : BendProfile) (hθ : TensorCat.IsRibbon θ)
    {u : Fin n → ℝ} (hB : B.HasLanes u) (a : Fin n → C × Bool) {lo hi : ℝ}
    (hlo : B.across (-B.width) < lo) (hhi : hi < B.across B.width) (h0 : lo < 0 ∧ 0 < hi)
    (hu : ∀ i, u i ∈ Ioo lo hi) (e : E) {X : C} {d : Bool}
    (p : obj (listRow (List.ofFn a)) ⟶ signedObj (X, d))
    (q : obj (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2))) ⟶ signedObj (X, !d))
    (cap : signedObj (X, d) ⊗ signedObj (X, !d) ⟶ 𝟙_ C)
    (hcap : ∃ ha : (X, d) = (X, !(!d)),
      (eqToHom (congrArg signedObj ha) ▷ signedObj (X, !d)) ≫
        (letterPairing θ (X, !d)).evaluation' = cap) :
    ∃ Λ : Diagram (boundary (bandRow a)) (boundary FreeMonoidalCategory.unit),
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (Λ.figure.map (B.bendBox G e)) =
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (fusedBandFigure G e u a (X, d) lo hi
          (Arrow.mk ((rowEval (listRow (List.ofFn a))).hom ≫ p))
          (Arrow.mk ((rowEval (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2)))).hom ≫
            q))) ∧
      ∀ h1 h2, Λ.presentedVal hθ h1 h2 = (rowEval (bandRow a)).hom ≫
        ((p ⊗ₘ q) ≫ cap) ≫ (rowEval FreeMonoidalCategory.unit).inv := by
  have hw := B.width_le
  have hw' := B.width_pos
  have hm := strictMono_of_deriv_pos B.deriv_across_pos
  obtain ⟨ρ, ρ', y₀, y₁, ⟨hρ, hρe⟩, ⟨hρ', hρe'⟩, ⟨hy0, hrow0⟩, hy1, hrow1⟩ :=
    B.exists_couponBases hlo hhi h0
  have he0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have he1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the middle line
  obtain ⟨A⟩ := B.nonempty_laneArc (c := 0) (h₀ := 3 * B.width / 4) (y₀ := y₀) (y₁ := y₁)
    (by simpa using hw') (by linarith) (by linarith) (by rw [hrow0, sub_zero])
    (by rw [hrow1, add_zero])
  set η : ℝ → ℝ := fun x => B.width / 4 + B.width / 2 * x with hηdef
  have hηd : ∀ x, HasDerivAt η (B.width / 2) x := fun x => by
    simpa [hηdef] using ((hasDerivAt_id x).const_mul (B.width / 2)).const_add (B.width / 4)
  have hη1 : η 1 = 3 * B.width / 4 := by
    simp only [hηdef]
    ring
  obtain ⟨Λ, hfig, hval⟩ := exists_fusedCap hθ (isCentred_boundary _) (isCentred_boundary _)
    ((rowEval (listRow (List.ofFn a))).hom ≫ p)
    ((rowEval (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2)))).hom ≫ q)
    cap hcap hρ hρ' (contDiff_const.add (contDiff_const.mul contDiff_id) : ContDiff ℝ ∞ η)
    (fun x hx => (hρe x hx).2.1) (fun x hx => (hρe' x hx).2.1)
    (fun x _ => by rw [(hηd x).deriv]; linarith) (by simp only [mul_zero]; linarith)
    ⟨(hρe 0 he0).1.1, (hρe 1 he1).1.2⟩ ⟨(hρe' 0 he0).1.1, (hρe' 1 he1).1.2⟩
    (fun x hx => by
      obtain ⟨i, rfl⟩ := (mem_boundary_listRow_ofFn a).1 hx
      have h := (hB i).2.1
      constructor <;> refine B.strictMono_row.lt_iff_lt.1 (sub_lt_sub_iff_left (1 / 6 : ℝ) |>.1
        (hm.lt_iff_lt.1 ?_)) <;>
        simp only [(hρe _ he0).2.2.2, (hρe _ he1).2.2.2, h] <;> linarith [(hu i).1, (hu i).2])
    (fun x hx => by
      obtain ⟨i, rfl⟩ := (mem_boundary_listRow_ofFn _).1 hx
      have h := (hB i).2.2.2
      rw [show (1 + laneY n i) / 2 = 1 / 2 + laneY n i / 2 by ring]
      constructor <;> refine B.strictMono_row.lt_iff_lt.1 (sub_lt_sub_iff_right (5 / 6 : ℝ) |>.1
        (hm.lt_iff_lt.1 ?_)) <;>
        simp only [(hρe' _ he0).2.2.2, (hρe' _ he1).2.2.2, h] <;>
        linarith [(hu i.rev).1, (hu i.rev).2])
    A.contDiff (fun s hs => ⟨A.fst_eq s, A.mem s hs⟩) A.injOn hy0 hy1
    (A.curve_zero.trans (by rw [← hη1])) (A.curve_one.trans (by rw [← hη1])) (m := 1 / 2)
    (by norm_num)
    (A.deriv_ne_zero (by norm_num)) (fun s hs => A.rises s hs.2) (fun s hs => A.falls s hs.1)
    A.top (η₀ := B.width) (by linarith) A.left A.right
  refine ⟨Λ, ?_, fun h1 h2 => (hval h1 h2).trans ?_⟩
  swap
  · have hunit : (rowEval (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).inv =
        eqToHom RibbonGraphB.Boundary.evalObj_empty.symm := by
      simp only [rowEval, rowIso]
      exact Category.id_comp _
    rw [hunit]
    have assoc : ∀ {P Q R S T U : C} {i : P ⟶ Q} {f : Q ⟶ R} {c : R ⟶ S} {e : S ⟶ T}
        {r : P ⟶ U} {x : U ⟶ S}, i ≫ f ≫ c = r ≫ x → i ≫ f ≫ c ≫ e = r ≫ x ≫ e := by
      intro P Q R S T U i f c e r x h
      simpa only [Category.assoc] using congrArg (CategoryStruct.comp · e) h
    exact assoc (evalObjTensor_inv_comp_rowEval a p q cap)
  -- the figure in space
  have hη0 : η 0 = B.width / 4 := by simp [hηdef]
  have hmid : (curveFigure A.curve (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X).map
      (B.bendBox G e) = curveFigureOn (Icc (11 / 256) (245 / 256)) (G.lanePoint e 0)
        (G.laneFraming e 0) (outward d) X := by
    rw [A.map_curveFigure G e d X, B.across_zero, B.along_quarter.2, B.along_quarter'.2]
    norm_num
  obtain ⟨hsl, hsr⟩ := B.isSameCoupon_bandSquare G e (fun x hx => (hρe x hx).2.2)
    fun x hx => (hρe' x hx).2.2
  have hsq : ∀ f g : Arrow C, Figure.map (B.bendBox G e)
      ((∅, {(unitSquare.domRestrict (fun z => ((1 / 2 : ℝ), ρ z.1, η z.2)), f),
        (unitSquare.domRestrict (fun z => ((1 / 2 : ℝ), ρ' z.1, η z.2)), g)}) :
        Figure C) =
      (∅, {(B.bendBox G e ∘ unitSquare.domRestrict (fun z => ((1 / 2 : ℝ), ρ z.1, η z.2)),
        f), (B.bendBox G e ∘ unitSquare.domRestrict
          (fun z => ((1 / 2 : ℝ), ρ' z.1, η z.2)), g)}) := by
    intro f g
    simp only [Figure.map, image_empty, image_pair]
  refine (congrArg (fun F : Figure C => Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (F.map (B.bendBox G e)))
    hfig).trans ?_
  change Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (Figure.map (B.bendBox G e)
    ((⨆ x ∈ ((boundary (listRow (List.ofFn a))).tensor
      (boundary (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2))))).pts,
      curveFigureOn (Icc 0 (η 0)) (fun t => ((1 / 2 : ℝ), x.1.2, t))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward x.2.2.2) x.2.2.1) ⊔
      ((∅, {(unitSquare.domRestrict (fun z => ((1 / 2 : ℝ), ρ z.1, η z.2)),
          Arrow.mk ((rowEval (listRow (List.ofFn a))).hom ≫ p)),
        (unitSquare.domRestrict (fun z => ((1 / 2 : ℝ), ρ' z.1, η z.2)),
          Arrow.mk ((rowEval (listRow (List.ofFn fun j => ((a j.rev).1, !(a j.rev).2)))).hom ≫
            q))}) :
        Figure C) ⊔
      curveFigure A.curve (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X)) = _
  simp only [hη0, B.map_bandLegs G hB, Figure.map_sup, hmid, hsq, fusedBandFigure,
    Figure.image_sup, image_squares_congr hsl hsr]
  exact sup_right_comm _ _ _

end LatticeConjectures.Skein
