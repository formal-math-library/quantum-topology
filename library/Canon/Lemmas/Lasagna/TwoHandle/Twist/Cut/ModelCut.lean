/-
The cut of the model.
-/
import Canon.Lemmas.Lasagna.Cutting.ValueSpan
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.ModelSplit

/-!
# The cut of the model

The tube with a vertical field around the waist is a diagram inserted into the tube cut along the
ball around the waist, so its value is a combination of values of the split tube.  The split tube
crosses the side balls along the round unknot, and outside their interiors it is the two discs.

## Main results

* `Lasagna.TwistModel.modelCut`: the model can be cut.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna.TwistModel

universe v w

open LevelSheet

/-- The field of a point of the discs. -/
private def discVec (v : Bool → ℂ) (q : Slice) : ℂ × ℂ :=
  ((0 : ℂ), v (decide (0 < q.2))) + rimShift v q

theorem sideVec_flat (v : Bool → ℂ) {q : Slice} (h : q.2 = 3 / 8 ∨ q.2 = -(3 / 8)) :
    sideVec v q.2 = v (decide (0 < q.2)) := by
  rcases h with e | e <;> rw [e] <;> norm_num [sideVec]

/-- On the flat part the last field is the value of the side with the shift. -/
private theorem waistField_flat {θ : Bool → ℝ} {v : Bool → ℂ} {q : Slice}
    (hu : 3 / 10 ≤ ‖q.1‖ ^ 2) (hq : q ∈ modelWindow capProfile 0) :
    waistField θ v 1 1 q = discVec v q := by
  rw [waistField_of_ge _ _ (by linarith), modelField,
    rise_eq_one (by norm_num) (by linarith), sideVec_flat v (mem_capWindow_iff.1 hq).1, discVec]
  simp

/-- On the flat part the two sheets have the same positive bases. -/
theorem fderiv_flat_eq {q : Slice} (hu : 3 / 10 ≤ ‖q.1‖ ^ 2)
    (hq : q ∈ modelWindow capProfile 0) :
    fderiv ℝ (modelFn tubeProfile 1) q = fderiv ℝ (modelFn capProfile 0) q :=
  ContinuousLinearMap.ext fun v => by
    rw [fderiv_modelFn_flat isNeckProfile_tubeProfile 1 (by linarith)
        ((mem_tubeWindow_iff_flat hu).2 hq).1,
      fderiv_modelFn_flat isNeckProfile_capProfile 0 (by linarith) hq.1]

theorem norm_lift_sq (q : Slice) :
    ‖modelCoord (lift q)‖ ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 := by
  rw [norm_sq_modelCoord, lift_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem apply_zero_modelCoord_lift (q : Slice) : modelCoord (lift q) 0 = q.2 :=
  (modelCoord_apply _).1

theorem waist_le_of_flat {q : Slice} (hu : 3 / 10 ≤ ‖q.1‖ ^ 2) :
    modelCoord (lift q) ∉ ball 0 (FoldModel.waistRadius / 4) := by
  rw [mem_ball_zero_iff, not_lt]
  have := FoldModel.waistRadius_bounds
  nlinarith [norm_lift_sq q, norm_nonneg (modelCoord (lift q)), sq_nonneg q.2]

/-- A side ball contains only points of its side. -/
theorem side_eq_of_mem {v : ℂ} {hv : v ≠ 0} {β : Bool} {q : Slice}
    (h : modelCoord (lift q) ∈ (sideBall β v hv).image) : decide (0 < q.2) = β := by
  have h' := (sideBall_image_subset hv h).2
  simp only [mem_ofPred_eq, apply_zero_modelCoord_lift] at h'
  cases β <;> simp at h' ⊢ <;> linarith

/-- The split tube outside the open side balls is flat. -/
theorem flat_of_notMem {c : Bool → ℂ} (hc : ∀ b, c b ≠ 0) {q : Slice}
    (hq : q ∈ modelWindow tubeProfile 1)
    (hn : modelCoord (lift q) ∉ ball 0 (FoldModel.waistRadius / 4))
    (hb : ∀ b, modelCoord (lift q) ∉ (sideBall b (c b) (hc b)).toFun '' ball 0 1) :
    3 / 10 ≤ ‖q.1‖ ^ 2 := by
  by_contra hu
  rw [mem_ball_zero_iff, not_lt] at hn
  exact hb _ (mem_sideBall_interior hc hq.1 hn (not_le.1 hu)).2

/-- **The split tube crosses a side ball along the round unknot.** -/
theorem crosses_sideBall_split {θ : Bool → ℝ} {c : Bool → ℂ} (hc : ∀ b, c b ≠ 0)
    (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (hSc : S.carrier = modelSheet tubeProfile 1 \ ball 0 (FoldModel.waistRadius / 4))
    (hSf : S.frames = {p | p ∈ modelFrames tubeProfile 1 ∧
      p.1.proj ∉ ball 0 (FoldModel.waistRadius / 4)})
    (hSn : S.normal = {x | x ∈ (fun q => (⟨modelCoord (lift q),
      modelCoord (waistField θ c 1 1 q)⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) ''
        modelWindow tubeProfile 1 ∧ x.proj ∉ ball 0 (FoldModel.waistRadius / 4)}) (β : Bool) :
    S.Crosses (sideBall β (c β) (hc β)) roundUnknot := by
  have hh : ∀ {w : ℂ}, ‖w‖ ^ 2 = 3 / 10 → (w, sideHeight β) ∈ modelWindow capProfile 0 :=
    fun {w} hw => mem_capWindow_iff.2 ⟨by cases β <;> simp [sideHeight], by
      show ‖w‖ ^ 2 ≤ 55 / 64; linarith⟩
  have hh' : ∀ {w : ℂ}, ‖w‖ ^ 2 = 3 / 10 → (w, sideHeight β) ∈ modelWindow tubeProfile 1 :=
    fun {w} hw => (mem_tubeWindow_iff_flat (show 3 / 10 ≤ ‖w‖ ^ 2 from hw.ge)).2 (hh hw)
  refine crosses_sideBall (hc β) S (fun y hy hr => ?_) (fun w hw => ?_) (fun w a z hw h => ?_)
    fun w hw => ?_
  · rw [hSc] at hy
    obtain ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hn⟩ := hy
    obtain ⟨p, hp⟩ := hr
    have himg : modelCoord (lift q) ∈ (sideBall β (c β) (hc β)).image :=
      ⟨p, sphere_subset_closedBall p.2, hp⟩
    have hside := side_eq_of_mem himg
    have hu : 3 / 10 ≤ ‖q.1‖ ^ 2 := by
      by_contra hu
      rw [mem_ball_zero_iff, not_lt] at hn
      obtain ⟨-, e, he, hee⟩ := mem_sideBall_interior hc hq.1 hn (not_le.1 hu)
      rw [hside] at hee
      obtain ⟨U, -, hU, -, hinj, -⟩ := (sideBall β (c β) (hc β)).exists_open'
      have := hinj (hU (ball_subset_closedBall he)) (hU (sphere_subset_closedBall p.2))
        (hee.trans hp.symm)
      rw [mem_ball_zero_iff, this, norm_eq_of_mem_sphere] at he
      exact lt_irrefl _ he
    rw [modelInv_modelCoord, lift_apply]
    refine congrArg Complex.ofReal ?_
    rcases (mem_capWindow_iff.1 ((mem_tubeWindow_iff_flat hu).1 hq)).1 with e | e <;>
      cases β <;> simp [e] at hside <;> first | linarith | simp [e, sideHeight]
  · exact hSc.ge ⟨⟨_, ⟨(w, sideHeight β), hh' hw, rfl⟩, rfl⟩,
      waist_le_of_flat (q := (w, sideHeight β)) hw.ge⟩
  · refine hSf.ge ⟨⟨_, flat_mem_levelFrames isNeckProfile_tubeProfile (a := a) (c := z) (hh' hw)
      (show 1 / 4 < ‖w‖ ^ 2 by rw [hw]; norm_num) ?_, ?_⟩,
      waist_le_of_flat (q := (w, sideHeight β)) hw.ge⟩
    · cases β <;> norm_num [sideHeight, sideSign] at h ⊢ <;> linarith
    · refine Prod.ext ?_ ?_
      · show tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) modelCoord ⟨_, lift (a, 0)⟩ = _
        rw [tangentMap_modelCoord]
        simp [lift_apply]
      · show tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) modelCoord ⟨_, lift (z, 0)⟩ = _
        rw [tangentMap_modelCoord]
        simp [lift_apply]
  · refine hSn.ge ⟨⟨(w, sideHeight β), hh' hw, ?_⟩,
      waist_le_of_flat (q := (w, sideHeight β)) hw.ge⟩
    show (⟨_, modelCoord (waistField θ c 1 1 (w, sideHeight β))⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = _
    rw [waistField_flat (q := (w, sideHeight β)) hw.ge (hh hw), discVec, rimShift,
      rise_eq_zero (by norm_num) (show ‖((w, sideHeight β) : Slice).1‖ ^ 2 ≤ 3 / 10 from hw.le)]
    have hd : decide (0 < sideHeight β) = β := by cases β <;> norm_num [sideHeight]
    simp [hd, lift_apply]

theorem smallBall_image_subset {c : Bool → ℂ} (hc : ∀ b, c b ≠ 0) (b : Bool) :
    (smallBall b).image ⊆ (sideBall b (c b) (hc b)).toFun '' ball 0 1 := by
  rintro y hy
  rw [smallBall, Ball.image_affine, mem_closedBall_iff_norm] at hy
  set d := y - (1 / 4 : ℝ) • splitCentre b with hd
  obtain ⟨c0, c1, c2, c3⟩ := FoldModel.splitCentre_apply b
  have hn := norm_sq_modelCoord (modelInv d)
  rw [modelCoord_modelInv] at hn
  have h2 : ‖d‖ ^ 2 ≤ 1 / 256 := by
    calc ‖d‖ ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      _ = 1 / 256 := by norm_num
  set a : ℝ := (if b then (1 / 8 : ℝ) else -(1 / 8)) - sideHeight b with ha
  have e : y = modelCoord ((modelInv d).1, (sideHeight b : ℂ) + ((a : ℂ) + (modelInv d).2)) := by
    rw [← add_assoc, ← Complex.ofReal_add, show sideHeight b + a = if b then (1 / 8 : ℝ) else -(1 / 8)
      by rw [ha]; ring]
    rw [show ((modelInv d).1, ((if b then (1 / 8 : ℝ) else -(1 / 8) : ℝ) : ℂ) + (modelInv d).2) =
      ((0 : ℂ), ((if b then (1 / 8 : ℝ) else -(1 / 8) : ℝ) : ℂ)) + modelInv d by simp [Prod.ext_iff],
      map_add, modelCoord_modelInv, hd]
    have : modelCoord ((0 : ℂ), ((if b then (1 / 8 : ℝ) else -(1 / 8) : ℝ) : ℂ)) =
        (1 / 4 : ℝ) • splitCentre b := by
      obtain ⟨a0, a1, a2, a3⟩ :=
        modelCoord_apply ((0 : ℂ), ((if b then (1 / 8 : ℝ) else -(1 / 8) : ℝ) : ℂ))
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        PiLp.smul_apply, a0, a1, a2, a3, c0, c1, c2, c3] <;> cases b <;> norm_num
    rw [this, add_sub_cancel]
  rw [e]
  have h1 : ‖(modelInv d).1‖ ^ 2 ≤ 1 / 256 := by nlinarith [sq_nonneg ‖(modelInv d).2‖]
  have hd2 : ‖(modelInv d).2‖ ≤ 1 / 16 := by
    nlinarith [norm_nonneg (modelInv d).2, sq_nonneg ‖(modelInv d).1‖]
  have hδ : ‖(a : ℂ) + (modelInv d).2‖ ≤ 5 / 16 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, ha]
    cases b <;> norm_num [sideHeight] <;> linarith
  refine mem_image_sideBall _ ?_ (Or.inr (by linarith))
  nlinarith [norm_nonneg ((a : ℂ) + (modelInv d).2)]

theorem disjoint_of_sides {A B : Set (EuclideanSpace ℝ (Fin 4))} {b : Bool}
    (hA : A ⊆ {y | if b then 0 < y 0 else y 0 < 0})
    (hB : B ⊆ {y | if (!b) then 0 < y 0 else y 0 < 0}) : Disjoint A B :=
  disjoint_left.2 fun y hy hy' => by
    have h1 := hA hy
    have h2 := hB hy'
    cases b <;> simp at h1 h2 <;> linarith

theorem smallBall_side (b : Bool) :
    (smallBall b).image ⊆ {y | if b then 0 < y 0 else y 0 < 0} :=
  (smallBall_image_subset (c := fun _ => 1) (fun _ => one_ne_zero) b).trans
    ((image_mono ball_subset_closedBall).trans
      ((sideBall_image_subset _).trans inter_subset_right))

/-- Off the open side balls the split tube consists of the discs. -/
theorem split_sdiff_sideBalls {θ : Bool → ℝ} {c : Bool → ℂ} (hc : ∀ b, c b ≠ 0) :
    let B := ⋃ b, (sideBall b (c b) (hc b)).toFun '' ball 0 1
    (modelSheet tubeProfile 1 \ ball 0 (FoldModel.waistRadius / 4)) \ B =
        modelSheet capProfile 0 \ B ∧
      {p | p ∈ modelFrames tubeProfile 1 ∧ p.1.proj ∉ ball 0 (FoldModel.waistRadius / 4) ∧
          p.1.proj ∉ B} = {x | x ∈ modelFrames capProfile 0 ∧ x.1.proj ∉ B} ∧
      {x | x ∈ (fun q => (⟨modelCoord (lift q), modelCoord (waistField θ c 1 1 q)⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow tubeProfile 1 ∧
          x.proj ∉ ball 0 (FoldModel.waistRadius / 4) ∧ x.proj ∉ B} =
        {x | x ∈ (fun q : Slice => (⟨modelCoord (lift q),
          modelCoord (((0 : ℂ), c (decide (0 < q.2))) + rimShift c q)⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow capProfile 0 ∧
          x.proj ∉ B} := by
  intro B
  have flat : ∀ {q}, q ∈ modelWindow tubeProfile 1 →
      modelCoord (lift q) ∉ ball 0 (FoldModel.waistRadius / 4) → modelCoord (lift q) ∉ B →
      3 / 10 ≤ ‖q.1‖ ^ 2 := fun {q} hq hn hb =>
    flat_of_notMem hc hq hn fun b h => hb (mem_iUnion.2 ⟨b, h⟩)
  have flat' : ∀ {q : Slice}, q ∈ modelWindow capProfile 0 → modelCoord (lift q) ∉ B →
      3 / 10 ≤ ‖q.1‖ ^ 2 := fun {q} hq hb => by
    by_contra hu
    rw [not_le] at hu
    refine hb (mem_iUnion.2 ⟨decide (0 < q.2), ?_⟩)
    have e : modelCoord (lift q) = modelCoord (q.1, (sideHeight (decide (0 < q.2)) : ℂ) + 0) := by
      rw [add_zero, lift_apply]
      rcases (mem_capWindow_iff.1 hq).1 with e | e <;> norm_num [e, sideHeight]
    rw [e]
    exact mem_image_sideBall _ (by rw [norm_zero]; linarith) (Or.inl rfl)
  refine ⟨?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hn⟩, hb⟩
      exact ⟨⟨_, ⟨q, (mem_tubeWindow_iff_flat (flat hq hn hb)).1 hq, rfl⟩, rfl⟩, hb⟩
    · rintro ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hb⟩
      exact ⟨⟨⟨_, ⟨q, (mem_tubeWindow_iff_flat (flat' hq hb)).2 hq, rfl⟩, rfl⟩,
        waist_le_of_flat (flat' hq hb)⟩, hb⟩
  · ext p
    constructor
    · rintro ⟨⟨_, ⟨q, a, b, hq, hq0, ha, hb', hpos, rfl⟩, rfl⟩, hn, hb⟩
      have hu := flat hq hn hb
      have hq' := (mem_tubeWindow_iff_flat hu).1 hq
      rw [fderiv_flat_eq hu hq'] at ha hb' hpos
      exact ⟨⟨_, ⟨q, a, b, hq', hq'.1, ha, hb', hpos, rfl⟩, rfl⟩, hb⟩
    · rintro ⟨⟨_, ⟨q, a, b, hq, hq0, ha, hb', hpos, rfl⟩, rfl⟩, hb⟩
      have hu := flat' hq hb
      have hq' := (mem_tubeWindow_iff_flat hu).2 hq
      rw [← fderiv_flat_eq hu hq] at ha hb' hpos
      exact ⟨⟨_, ⟨q, a, b, hq', hq'.1, ha, hb', hpos, rfl⟩, rfl⟩, waist_le_of_flat hu, hb⟩
  · ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hn, hb⟩
      have hu := flat hq hn hb
      have hq' := (mem_tubeWindow_iff_flat hu).1 hq
      exact ⟨⟨q, hq', (congrArg (fun z : ℂ × ℂ => (⟨modelCoord (lift q), modelCoord z⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) (waistField_flat hu hq')).symm⟩, hb⟩
    · rintro ⟨⟨q, hq, rfl⟩, hb⟩
      have hu := flat' hq hb
      exact ⟨⟨q, (mem_tubeWindow_iff_flat hu).2 hq, congrArg (fun z : ℂ × ℂ =>
        (⟨modelCoord (lift q), modelCoord z⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))))
        (waistField_flat hu hq)⟩, waist_le_of_flat hu, hb⟩

/-- The two balls of a diagram with one on each side, as a sum. -/
private def pairSides : Unit ⊕ Unit ≃ Bool ⊕ Empty where
  toFun x := x.elim (fun _ => .inl false) fun _ => .inl true
  invFun x := x.elim (fun b => if b then .inr () else .inl ()) Empty.elim
  left_inv x := by rcases x with x | x <;> simp
  right_inv x := by rcases x with x | x; · cases x <;> simp
                    exact x.elim

/-- The balls of the intermediate diagram, the one on the positive side first. -/
private def someFirst : Unit ⊕ Unit ≃ Option Unit where
  toFun x := x.elim (fun _ => some ()) fun _ => none
  invFun x := x.elim (.inr ()) fun _ => .inl ()
  left_inv x := by rcases x with x | x <;> simp
  right_inv x := by rcases x with _ | x <;> simp

/-- The two side balls by their sides. -/
private def bySide : Bool ≃ Option Unit where
  toFun b := if b then none else some ()
  invFun x := x.elim true fun _ => false
  left_inv b := by cases b <;> simp
  right_inv x := by rcases x with _ | x <;> simp

/-- **The model can be cut.** -/
theorem modelCut {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) (hA : A.IsNeckCutting) :
    ModelCut A := by
  intro θ c hv
  have hc : ∀ b, c b ≠ 0 := fun b h0 => by
    obtain ⟨k, hk, e⟩ := hv b
    rw [h0] at e
    refine smul_ne_zero hk.ne' (angleDir_ne_zero (θ b)) (e.symm.trans ?_)
    cases b <;> simp <;> rfl
  obtain ⟨W, hWc, -, hWf, hWn⟩ :=
    exists_tubeDiagram hv hc (s := (0, 0)) ⟨by norm_num, by norm_num, Or.inl rfl⟩
  obtain ⟨W₁, hW₁c, -, hW₁f, hW₁n⟩ :=
    exists_tubeDiagram hv hc (s := (1, 1)) ⟨by norm_num, by norm_num, Or.inr rfl⟩
  obtain ⟨D₁, D₂, E, W', hins, hE, hins', hW'b, hW'c, hW'f, hW'n⟩ :=
    exists_splitTube W₁ hW₁c hW₁f hW₁n
  rw [hW₁n] at hW'n
  -- the value lies in the span of those of the split tube
  have hWv : DirectSum.of (fun p => A.space (outerLink c hc) p)
      (W.surface.degree N fun e : Empty => e.elim)
      (A.evaluate W (fun e : Empty => e.elim) fun e => e.elim) ∈ A.valueSpan W' := by
    rw [of_evaluate_tubeDiagram_eq A hv hc hWc hWf hWn hW₁c hW₁f hW₁n]
    exact A.valueSpan_le_of_replace D₁ D₂ W₁ E W' hins hins' (hA.span_split E hE)
      (A.evaluate_mem_valueSpan W₁ _ _)
  -- the first cut
  set bF := sideBall false (c false) (hc false)
  set bT := sideBall true (c true) (hc true)
  have hsideF : bF.image ⊆ {y | if false then 0 < y 0 else y 0 < 0} :=
    (sideBall_image_subset _).trans inter_subset_right
  have hsideT : bT.image ⊆ {y | if true then 0 < y 0 else y 0 < 0} :=
    (sideBall_image_subset _).trans inter_subset_right
  obtain ⟨Wa, hab, haS⟩ := W'.exists_relabel pairSides
    (L' := Sum.elim (fun _ : Unit => FoldModel.sideLink false)
      fun _ : Unit => FoldModel.sideLink true) fun i => match i with
        | .inl _ => rfl
        | .inr _ => rfl
  have himg : ∀ b, (W'.ball (.inl b)).image = (smallBall b).image := fun b =>
    (hW'b b).image_eq
  obtain ⟨Da, D₂a, hinsa, han, has, hac, haf, hanr, -⟩ :=
    Wa.exists_insertion_of_crosses bF roundUnknot
      ((sideBall_image_subset _).trans inter_subset_left)
      (fun i => by
        rw [hab (.inl i)]
        exact (himg false).le.trans (smallBall_image_subset hc false))
      (fun i => by
        rw [hab (.inr i)]
        exact disjoint_of_sides ((himg true).le.trans (smallBall_side true)) hsideF)
      (haS ▸ crosses_sideBall_split hc _ hW'c hW'f hW'n false)
  rw [haS, hW'c] at hac
  rw [haS, hW'f] at haf
  rw [haS, hW'n] at hanr
  have hoT : range bT.sphereMap ⊆ (bF.toFun '' ball 0 1)ᶜ := fun y hy hy' =>
    disjoint_left.1 (disjoint_of_sides hsideT hsideF)
      (range_subset_iff.2 (fun p => mem_image_of_mem _ (sphere_subset_closedBall p.2)) hy)
      (image_mono ball_subset_closedBall hy')
  have hXT : D₂a.surface.Crosses bT roundUnknot := by
    refine (crosses_sideBall_split (θ := θ) hc _ hW'c hW'f hW'n true).of_cut ?_ ?_ ?_ hoT
    · rw [hac, hW'c, Set.sdiff_eq]
    · rw [haf, hW'f]; rfl
    · rw [hanr, hW'n]; rfl
  -- the second cut
  obtain ⟨Wb, hbb, hbS⟩ := D₂a.exists_relabel someFirst
    (L' := Sum.elim (fun _ : Unit => FoldModel.sideLink true) fun _ : Unit => roundUnknot)
    fun i => match i with
      | .inl _ => rfl
      | .inr _ => rfl
  obtain ⟨Db, D₂b, hinsb, hbn, hbs, hbc, hbf, hbnr, -⟩ :=
    Wb.exists_insertion_of_crosses bT roundUnknot
      ((sideBall_image_subset _).trans inter_subset_left)
      (fun i => by
        rw [hbb (.inl i), show D₂a.ball (someFirst (.inl i)) = Wa.ball (.inr ()) from has (),
          hab (.inr ())]
        exact (himg true).le.trans (smallBall_image_subset hc true))
      (fun i => by
        rw [hbb (.inr i), show D₂a.ball (someFirst (.inr i)) = bF from han]
        exact disjoint_of_sides hsideF hsideT)
      (hbS ▸ hXT)
  obtain ⟨P, hPb, hPS⟩ := D₂b.exists_relabel bySide
    (L' := fun _ : Bool => roundUnknot) fun b => by cases b <;> rfl
  have hball : ∀ b, P.ball b = sideBall b (c b) (hc b) := fun b => by
    rw [hPb b]
    cases b
    · show D₂b.ball (some ()) = bF
      rw [hbs (), hbb (.inr ())]
      exact han
    · exact hbn
  obtain ⟨hflatc, hflatf, hflatn⟩ := split_sdiff_sideBalls (θ := θ) hc
  have hun : (⋃ b, (P.ball b).toFun '' ball 0 1) = ⋃ b, (sideBall b (c b) (hc b)).toFun '' ball 0 1 :=
    iUnion_congr fun b => by rw [hball]
  have hbool : ∀ y, y ∉ (⋃ b, (sideBall b (c b) (hc b)).toFun '' ball 0 1) ↔
      y ∉ bF.toFun '' ball 0 1 ∧ y ∉ bT.toFun '' ball 0 1 := fun y => by
    simp only [mem_iUnion, not_exists, Bool.forall_bool]
    rfl
  -- the value
  have hP : A.valueSpan W' ≤ A.valueSpan P := by
    refine (A.valueSpan_le_of_relabel W' Wa pairSides.symm (fun i => ?_) haS.symm
      (fun i p _ => ?_)).trans ?_
    · rcases i with b | e
      · cases b <;> rfl
      · exact e.elim
    · rw [hab, Equiv.apply_symm_apply]
    refine (A.valueSpan_le_of_isInsertion Da D₂a Wa hinsa).trans ?_
    refine (A.valueSpan_le_of_relabel D₂a Wb someFirst.symm (fun i => ?_) hbS.symm
      (fun i p _ => ?_)).trans ?_
    · rcases i with _ | u <;> rfl
    · rw [hbb, Equiv.apply_symm_apply]
    refine (A.valueSpan_le_of_isInsertion Db D₂b Wb hinsb).trans ?_
    refine A.valueSpan_le_of_relabel D₂b P bySide.symm (fun i => ?_) hPS.symm fun i p _ => ?_
    · rcases i with _ | u <;> rfl
    · rw [hPb, Equiv.apply_symm_apply]
  obtain ⟨n, a, d, z, hz⟩ := A.exists_sum_of_mem_valueSpan P (hP hWv)
  refine ⟨outerLink c hc, W, P, hWc, hWf, ?_, fun b => ?_, fun b => ?_, ?_, ?_, ?_,
    n, a, d, z, hz⟩
  · rw [hWn]
    exact image_congr fun q _ => by rw [waistField_zero]
  · rw [hball]
    exact (sideBall_image_subset _).trans inter_subset_right
  · rw [hball]
    refine sideBall_inter_of_flat _ ?_ fun w hw => ?_
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rw [modelInv_modelCoord, lift_apply]
      rcases (mem_capWindow_iff.1 hq).1 with e | e
      · exact Or.inl (by simp [e, sideHeight])
      · exact Or.inr (by simp [e, sideHeight])
    · refine ⟨_, ⟨(w, sideHeight b), mem_capWindow_iff.2 ⟨?_, ?_⟩, rfl⟩, rfl⟩
      · cases b <;> simp [sideHeight]
      · show ‖w‖ ^ 2 ≤ 55 / 64; linarith
  · rw [hPS, hbc, hbS, hac, hun, ← hflatc]
    ext y
    simp only [mem_sdiff, hbool, and_assoc]
  · rw [hPS, hbf, hbS, haf, hun, ← hflatf]
    ext p
    simp only [mem_ofPred_eq, hbool, and_assoc]
  · rw [hPS, hbnr, hbS, hanr, hun, ← hflatn]
    ext x
    simp only [mem_ofPred_eq, hbool, and_assoc]

end Lasagna.TwistModel

end
