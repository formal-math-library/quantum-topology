import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.Glue
import Mathlib.Algebra.Order.Star.Real

/-!
# Drawn paths

The far part of the plane is connected, a path of the surface that arrives at a circle from the
left is drawn as a path in the holed plane that glues back to it, and a rim is the image of the
line.  Paths that come from paths of the line with the same ends are homotopic, so the rim read
along a circle downwards is the loop once counterclockwise round its disc.

## Main definitions

* `FloerTheory.AbsoluteGrading.CutDrawing.rimMap C ha i`: the drawn circle of the left side.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.exists_farPath`: connections in
  the far part.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.exists_sidePath`: drawn paths.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.exists_roundRim`: the rim as a
  round loop. -/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.Increment

open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {X : Type*} [TopologicalSpace X] {a b c : X}

/-- A relation that holds along two pairs of paths holds along the composites. -/
theorem rel_trans {Y : Type*} [TopologicalSpace Y] {a' b' c' : Y} {R : X → Y → Prop}
    {p : Path a b} {q : Path b c} {p' : Path a' b'} {q' : Path b' c'}
    (hp : ∀ t, R (p t) (p' t)) (hq : ∀ t, R (q t) (q' t)) (t : unitInterval) :
    R (p.trans q t) (p'.trans q' t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- **Paths that come from paths of the line** with the same ends are homotopic. -/
theorem homotopic_of_lift {G : C(ℝ, X)} {x y : ℝ} {p q : Path a b} (ρ ρ' : Path x y)
    (hp : ∀ t, p t = G (ρ t)) (hq : ∀ t, q t = G (ρ' t)) : p.Homotopic q :=
  ⟨{ toFun := fun z => G ((1 - (z.1 : ℝ)) * ρ z.2 + (z.1 : ℝ) * ρ' z.2)
     continuous_toFun := G.continuous.comp (by fun_prop)
     map_zero_left := fun t => by simp [hp]
     map_one_left := fun t => by simp [hq]
     prop' := fun s t ht => by
       rcases ht with rfl | rfl
       · show G ((1 - (s : ℝ)) * ρ 0 + (s : ℝ) * ρ' 0) = p 0
         rw [hp, ρ.source, ρ'.source]
         ring_nf
       · show G ((1 - (s : ℝ)) * ρ 1 + (s : ℝ) * ρ' 1) = p 1
         rw [hp, ρ.target, ρ'.target]
         ring_nf }⟩

/-- The increments along a composite add. -/
theorem increment_trans {f : X → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) (p : Path a b)
    (q : Path b c) : increment (fun t => f ((p.trans q).extend t)) 0 1 =
      increment (fun t => f (p.extend t)) 0 1 + increment (fun t => f (q.extend t)) 0 1 := by
  have hc : ∀ {x y : X} (η : Path x y), Continuous fun t => f (η.extend t) := fun η =>
    hf.comp η.continuous_extend
  have h₁ : uIcc (0 : ℝ) (1 / 2) = Icc 0 (1 / 2) := uIcc_of_le (by norm_num)
  have h₂ : uIcc (1 / 2 : ℝ) 1 = Icc (1 / 2) 1 := uIcc_of_le (by norm_num)
  rw [← increment_add (p := 0) (q := 1) (b := 1 / 2) (hc (p.trans q)).continuousOn
      (fun t _ => h0 _) (left_mem_Icc.2 zero_le_one) ⟨by norm_num, by norm_num⟩
      (right_mem_Icc.2 zero_le_one),
    increment_congr (a := 0) (b := 1 / 2) (g := fun t => f (p.extend (2 * t))) fun t ht => by
      rw [Path.extend_trans_of_le_half _ _ (h₁ ▸ ht).2],
    increment_congr (a := 1 / 2) (b := 1) (g := fun t => f (q.extend (2 * t - 1))) fun t ht => by
      rw [Path.extend_trans_of_half_le _ _ (h₂ ▸ ht).1],
    increment_comp (α := fun t => 2 * t) (p := 0) (q := 1) (f := fun t => f (p.extend t))
      (by fun_prop) (fun t ht => ⟨by linarith [(h₁ ▸ ht).1], by linarith [(h₁ ▸ ht).2]⟩)
      (hc p).continuousOn fun t _ => h0 _,
    increment_comp (α := fun t => 2 * t - 1) (p := 0) (q := 1) (f := fun t => f (q.extend t))
      (by fun_prop) (fun t ht => ⟨by linarith [(h₂ ▸ ht).1], by linarith [(h₂ ▸ ht).2]⟩)
      (hc q).continuousOn fun t _ => h0 _]
  norm_num

/-- The increment along a reversed path is the negative one. -/
theorem increment_symm {f : X → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) (p : Path a b) :
    increment (fun t => f (p.symm.extend t)) 0 1 = -increment (fun t => f (p.extend t)) 0 1 := by
  have hc : Continuous fun t => f (p.extend t) := hf.comp p.continuous_extend
  rw [increment_congr (g := fun t => f (p.extend (1 - t))) fun t _ => by
      rw [Path.extend_symm_apply],
    increment_comp (α := fun t => 1 - t) (p := 0) (q := 1) (f := fun t => f (p.extend t))
      (by fun_prop) (fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩) hc.continuousOn fun t _ => h0 _,
    sub_zero, sub_self, eq_neg_iff_add_eq_zero,
    increment_add (p := 0) (q := 1) hc.continuousOn (fun t _ => h0 _)
      (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one),
    increment_self]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {z : S} {D : Set S}
  {a : Fin n → Circle → S} {σ : S → ℂ} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}

namespace CutDrawing

variable (C : CutDrawing z D a σ stem β) {i : Fin n}

/-- Beyond the far distance the plane is off the discs. -/
theorem mem_holedPlane_of_far {w : ℂ} (hw : C.far < ‖w‖) :
    w ∈ holedPlane C.centre C.radius := fun q => by
  have := norm_sub_norm_le w (C.centre q)
  linarith [C.lt_far q]

/-- Beyond the far distance the gluing goes into the disc. -/
theorem glue_mem_of_far {w : ℂ} (hw : C.far < ‖w‖) : C.glue w ∈ D := by
  obtain ⟨x, hx, rfl⟩ : w ∈ C.draw '' cutDomain z a := C.image_eq ▸ fun q => by
    have := norm_sub_norm_le w (C.centre q)
    linarith [C.lt_far q]
  rw [C.glue_draw hx]
  exact C.mem_of_far x hx hw.le

/-- **Connections in the far part.** -/
theorem exists_farPath {v w : ↥(holedPlane C.centre C.radius)} (hv : C.far < ‖(v : ℂ)‖)
    (hw : C.far < ‖(w : ℂ)‖) : ∃ p : Path v w, ∀ t, C.far < ‖(p t : ℂ)‖ := by
  set R : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * ‖(v : ℂ)‖ + (t : ℝ) * ‖(w : ℂ)‖ with hR
  set A : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (v : ℂ).arg + (t : ℝ) * (w : ℂ).arg with hA
  set F : unitInterval → ℂ := fun t => (R t : ℂ) * Complex.exp ((A t : ℂ) * Complex.I)
  have hF : ∀ t, C.far < ‖F t‖ := fun t => by
    simp only [F, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    rcases t.2.1.eq_or_lt with h | h
    · simp [hR, ← h, hv]
    · simp only [hR]
      nlinarith [mul_lt_mul_of_pos_left hw h, mul_le_mul_of_nonneg_left hv.le (sub_nonneg.2 t.2.2)]
  exact ⟨{
    toFun := fun t => ⟨F t, C.mem_holedPlane_of_far (hF t)⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (by simp [F, hR, hA, Complex.norm_mul_exp_arg_mul_I])
    target' := Subtype.ext (by simp [F, hR, hA, Complex.norm_mul_exp_arg_mul_I]) }, hF⟩

/-- **Drawn paths**: a path that arrives at the circle from the left is drawn in the holed plane
and glues back to itself. -/
theorem exists_sidePath [T2Space S] (ha : ∀ i, Continuous (a i)) {γ : ℝ → S} {u : ℝ}
    (hγ : Continuous γ) (hu : u < 1) (hmem : ∀ s ∈ Ico u 1, γ s ∈ cutDomain z a) {t₁ : Circle}
    (h1 : γ 1 = a i t₁)
    (hside : ∀ᶠ s in 𝓝[<] (1 : ℝ), γ s ∈ C.sideSet (sideA i) ∧
      C.radius (sideA i) < ‖C.sideMap (sideA i) (γ s) - C.centre (sideA i)‖)
    {v w : ↥(holedPlane C.centre C.radius)} (hv : (v : ℂ) = C.draw (γ u))
    (hw : (w : ℂ) = C.sideMap (sideA i) (a i t₁)) :
    ∃ p : Path v w, (∀ t : unitInterval, C.glue (p t) = γ (u + (1 - u) * t)) ∧
      ∀ P, (∀ x : ↥(holedPlane C.centre C.radius), (x : ℂ) ≠ P) →
        increment (fun t => ((p.extend t : ↥(holedPlane C.centre C.radius)) : ℂ) - P) 0 1 =
          increment (fun s => C.sideDrawn i (γ s) - P) u 1 := by
  have hor : ∀ s ∈ Icc u 1, γ s ∈ cutDomain z a ∨ γ s ∈ range (a i) := fun s hs => by
    rcases hs.2.lt_or_eq with h | rfl
    exacts [Or.inl (hmem s ⟨hs.1, h⟩), Or.inr (h1 ▸ mem_range_self _)]
  have hK : ∀ s ∈ Icc u 1, C.sideDrawn i (γ s) ∈ holedPlane C.centre C.radius := fun s hs q => by
    rcases eq_or_ne q (sideA i) with rfl | hq
    · rcases hor s hs with h | ⟨t, ht⟩
      · rw [C.sideDrawn_of_mem h]
        exact (C.radius_lt_draw h _).le
      · rw [← ht, C.sideDrawn_circle, C.norm_rim]
    · exact (C.radius_lt_sideDrawn hq (hor s hs)).le
  set α : ℝ → ℝ := fun t => u + (1 - u) * t with hα
  have hαm : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc u 1 := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hc := C.continuousOn_sideDrawn ha hγ hmem h1 hside
  let p : Path v w :=
    { toFun := fun t => ⟨C.sideDrawn i (γ (α t)), hK _ (hαm t t.2)⟩
      continuous_toFun := (hc.comp_continuous (by fun_prop : Continuous fun t : unitInterval => α t)
        fun t => hαm t t.2).subtype_mk _
      source' := Subtype.ext (by
        simp only [hα, Set.Icc.coe_zero, mul_zero, add_zero]
        rw [C.sideDrawn_of_mem (hmem u ⟨le_rfl, hu⟩), hv])
      target' := Subtype.ext (by
        simp only [hα, Set.Icc.coe_one, mul_one, add_sub_cancel]
        rw [h1, C.sideDrawn_circle, hw]) }
  refine ⟨p, fun t => C.glue_sideDrawn (hor _ (hαm t t.2)), fun P hP => ?_⟩
  rw [increment_congr (g := fun t => C.sideDrawn i (γ (α t)) - P) fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simp only [Path.extend_apply p ht]
      rfl,
    increment_comp (f := fun s => C.sideDrawn i (γ s) - P) (p := u) (q := 1) (by fun_prop)
      (fun t ht => hαm t (uIcc_of_le zero_le_one (α := ℝ) ▸ ht)) (hc.sub continuousOn_const)
      fun s hs => sub_ne_zero.2 (hP ⟨_, hK s hs⟩)]
  simp [hα]

/-- **The drawn circle of the left side**, as a map of the line. -/
def rimMap (ha : ∀ i, Continuous (a i)) (i : Fin n) :
    C(ℝ, ↥(holedPlane C.centre C.radius)) :=
  ⟨fun x => ⟨C.sideMap (sideA i) (a i (Circle.exp x)), fun q => by
      rcases eq_or_ne q (sideA i) with rfl | hq
      exacts [(C.norm_rim i _).ge, (C.radius_lt_of_rim hq (C.norm_rim i _)).le]⟩,
    ((C.sideMap_smooth _).continuousOn.comp_continuous ((ha i).comp Circle.exp.continuous)
      fun _ => (C.range_subset i (mem_range_self _)).1).subtype_mk _⟩

/-- Its values. -/
@[simp]
theorem coe_rimMap (ha : ∀ i, Continuous (a i)) (i : Fin n) (x : ℝ) :
    (C.rimMap ha i x : ℂ) = C.sideMap (sideA i) (a i (Circle.exp x)) := rfl

/-- It glues to the circle. -/
theorem glue_rimMap (ha : ∀ i, Continuous (a i)) (i : Fin n) (x : ℝ) :
    C.glue (C.rimMap ha i x) = a i (Circle.exp x) :=
  C.glue_sideMap (C.range_subset i (mem_range_self _)).1 (C.norm_rim i _).ge

/-- It has period one turn. -/
theorem rimMap_sub_two_pi (ha : ∀ i, Continuous (a i)) (i : Fin n) (x : ℝ) :
    C.rimMap ha i (x - 2 * π) = C.rimMap ha i x :=
  Subtype.ext (by simp only [coe_rimMap, Circle.periodic_exp.sub_eq x])

/-- **The rim as a round loop**: read downwards along the circle it is once counterclockwise. -/
theorem exists_roundRim (ha : ∀ i, Continuous (a i)) (i : Fin n) (x : ℝ)
    {ℓ : Path (C.rimMap ha i x) (C.rimMap ha i x)} (ρ' : Path x (x - 2 * π))
    (hℓ : ∀ t, ℓ t = C.rimMap ha i (ρ' t)) :
    ∃ (θ : ℝ) (rim : Path (C.rimMap ha i x) (C.rimMap ha i x)),
      (∀ t, (rim t : ℂ) = C.centre (sideA i) +
        C.radius (sideA i) * Circle.exp (θ + 2 * π * (t : ℝ))) ∧ ℓ.Homotopic rim := by
  set P := C.centre (sideA i)
  set r := C.radius (sideA i)
  have hr : 0 < r := C.radius_pos _
  set g : ℝ → ℂ := fun y => C.sideMap (sideA i) (a i (Circle.exp y)) - P with hg
  have hgc : Continuous g :=
    (continuous_subtype_val.comp (C.rimMap ha i).continuous).sub continuous_const
  have hg0 : ∀ y, g y ≠ 0 := fun y e => by
    have := C.norm_rim i (Circle.exp y)
    rw [show C.sideMap (sideA i) (a i (Circle.exp y)) - C.centre (sideA i) = g y from rfl, e,
      norm_zero] at this
    linarith [C.radius_pos (sideA i)]
  obtain ⟨L, hL, hLe⟩ := exists_log (a := x) (b := x - 2 * π) hgc.continuousOn fun y _ => hg0 y
  have hseg : ∀ t : unitInterval, Path.segment x (x - 2 * π) t ∈ uIcc x (x - 2 * π) := fun t => by
    rw [← segment_eq_uIcc, segment_eq_image_lineMap]
    exact ⟨t, t.2, rfl⟩
  have hLx : L (x - 2 * π) - L x = 2 * π * Complex.I := by
    have h := loopTurns_mul_two_pi (f := fun t => C.sideMap (sideA i) (a i t) - P)
      (((C.sideMap_smooth _).continuousOn.comp_continuous (ha i) fun t =>
        (C.range_subset i (mem_range_self t)).1).sub continuous_const) (fun t => by
        obtain ⟨y, rfl⟩ := Circle.exp_surjective t
        exact hg0 y) (x - 2 * π)
    rw [C.turns_sideA, sub_add_cancel] at h
    have hadd := increment_add (f := g) (a := x) (b := x - 2 * π) (c := x) (p := x - 2 * π)
      (q := x) hgc.continuousOn (fun y _ => hg0 y)
      ⟨by linarith [Real.pi_pos], le_rfl⟩ ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩
    rw [increment_self, increment_eq hL hLe] at hadd
    have h' : increment g (x - 2 * π) x = ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) := h.symm
    rw [h'] at hadd
    push_cast at hadd
    linear_combination hadd
  let G : C(ℝ, ↥(holedPlane C.centre C.radius)) :=
    ⟨fun φ => ⟨P + r * Circle.exp φ, rim_mem_holedPlane C.radius_pos C.separated _ _⟩, by fun_prop⟩
  set θ := (L x).im
  have hG : ∀ y ∈ uIcc x (x - 2 * π), C.rimMap ha i y = G (L y).im := fun y hy => by
    refine Subtype.ext ?_
    have e := hLe y hy
    have hn : Real.exp (L y).re = r := by
      rw [← Complex.norm_exp, e]
      exact C.norm_rim i _
    show _ = P + r * (Circle.exp (L y).im : ℂ)
    rw [Circle.coe_exp, ← hn, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, e]
    simp [hg]
  have hend : G (θ + 2 * π) = G θ :=
    Subtype.ext (by simp only [G, ContinuousMap.coe_mk, Circle.periodic_exp θ])
  have hx : C.rimMap ha i x = G θ := hG x left_mem_uIcc
  let arg : Path θ (θ + 2 * π) :=
    { toFun := fun t => (L (Path.segment x (x - 2 * π) t)).im
      continuous_toFun :=
        Complex.continuous_im.comp (hL.comp_continuous (Path.continuous _) hseg)
      source' := by simp [θ]
      target' := by
        rw [Path.target, eq_add_of_sub_eq hLx]
        simp [θ, add_comm] }
  let rim : Path (C.rimMap ha i x) (C.rimMap ha i x) :=
    ((Path.segment θ (θ + 2 * π)).map G.continuous).cast hx (hx.trans hend.symm)
  let mid : Path (C.rimMap ha i x) (C.rimMap ha i x) :=
    ((Path.segment x (x - 2 * π)).map (C.rimMap ha i).continuous).cast rfl
      (C.rimMap_sub_two_pi ha i x).symm
  refine ⟨θ, rim, fun t => ?_,
    (homotopic_of_lift (q := mid) ρ' _ hℓ fun t => rfl).trans
      (homotopic_of_lift (p := mid) arg _ (fun t => hG _ (hseg t)) fun t => rfl)⟩
  show P + r * (Circle.exp (Path.segment θ (θ + 2 * π) t) : ℂ) = _
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
  ring_nf

end CutDrawing

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
