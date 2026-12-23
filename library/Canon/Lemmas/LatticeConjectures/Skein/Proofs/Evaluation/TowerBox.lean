/-
The straightened tower in the box of a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Tower
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Unfold

/-!
# The straightened tower in the box of a vertex

In the coordinates of `LatticeConjectures.Skein.foldBox` the straightened turns and the two squares
are monotone in the place. Moving first the depths to the middle plane and then the places and the
rows linearly gives loose data at every stage, up to the drawing of two coupons joined by their
legs.

## Main definitions

* `LatticeConjectures.Skein.turnOffset`, `LatticeConjectures.Skein.squareOffset`: the offsets of the
  turns and squares from the axis.
* `LatticeConjectures.Skein.squareLevel`, `LatticeConjectures.Skein.legRow`: the places of the
  squares and the rows of the legs at the end.
* `LatticeConjectures.Skein.attachAt`, `LatticeConjectures.Skein.squareRow`,
  `LatticeConjectures.Skein.boxDepth`, `LatticeConjectures.Skein.boxPlace`: attachments, rows,
  depths and places at a stage.
* `LatticeConjectures.Skein.boxStrand`, `LatticeConjectures.Skein.boxSquare`: a turn and a square at
  a stage.
* `LatticeConjectures.Skein.boxShape`: the stages, in the coordinates of the box.

## Main results

* `LatticeConjectures.Skein.boxShape_isLoose`: the stages are loose.
* `LatticeConjectures.Skein.foldBox_boxShape_mem`: in the vertex chart they lie in `starDom`.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB Real
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The offset of a turn from the axis. -/
def turnOffset (s : ℝ) : ℝ × ℝ :=
  ((turnProfile (turnParam s)).1 - 1 / 2, (turnProfile (turnParam s)).2 - 3 / 8)

/-- The offsets of the two squares from the axis. -/
def squareOffset : Fin 2 → ℝ → ℝ × ℝ :=
  ![fun x => (bend (2 * x - 1) / 4, -(3 / 8)), fun x => (-(bend (2 * x - 1) / 4), 3 / 8)]

/-- The places of the squares at the end of the straightening. -/
def squareLevel (c : Fin 2) (x : ℝ) : ℝ :=
  ![1 / 6, 2 / 3] c + x / 6

/-- The rows of the legs at the end of the straightening. -/
def legRow : Fin 3 → ℝ :=
  ![1 / 4, 5 / 8, 7 / 8]

/-- The attachments at the stage `b`. -/
def attachAt (b : ℝ) (i : Fin 3) : ℝ :=
  (1 - b) * turnPlaceOnBase i + b * legRow i

/-- The row of a point of a base at the stage `b`. -/
def squareRow (b x : ℝ) : ℝ :=
  (1 - b) * ((29 / 25 * bend (2 * x - 1) + 3 / 2) / 3) + b * (1 / 4 + x / 2)

/-- The depth of an offset at the stage `a`. -/
def boxDepth (a : ℝ) (o : ℝ × ℝ) : ℝ :=
  (1 - a) * unfoldDepth o + a / 2

/-- The place of an offset at the stage `b`, moving to `h`. -/
def boxPlace (b : ℝ) (o : ℝ × ℝ) (h : ℝ) : ℝ :=
  (1 - b) * unfoldPlace o + b * h

/-- A straightened turn in the box, at the stages `a` of the depth and `b` of place and row. -/
def boxStrand (a b : ℝ) (i : Fin 3) (s : ℝ) : ℝ × ℝ × ℝ :=
  (boxDepth a (turnOffset s),
    squareRow b (attachAt b i) - b * (arcBump s * (1 / 4 - legRow i / 2)),
    boxPlace b (turnOffset s) (1 / 3 + s / 3))

/-- A square in the box, at the stages `a` and `b`. -/
def boxSquare (a b : ℝ) (c : Fin 2) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (boxDepth a (squareOffset c q.2), squareRow b q.1,
    boxPlace b (squareOffset c q.2) (squareLevel c q.2))

/-- The velocity of the offsets of the squares, and their moment. -/
theorem hasDerivAt_squareOffset (c : Fin 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ v, HasDerivAt (squareOffset c) v x ∧
      0 < (squareOffset c x).1 * v.2 - (squareOffset c x).2 * v.1 := by
  obtain ⟨δ, hδ, h⟩ := exists_hasDerivAt_bend_affine hx
  match c with
  | 0 => exact ⟨_, (h.div_const 4).prodMk (hasDerivAt_const x _), by simp [squareOffset]; linarith⟩
  | 1 => exact ⟨_, (h.div_const 4).neg.prodMk (hasDerivAt_const x _),
      by simp [squareOffset]; linarith⟩

/-- The velocity of the offset of a turn, and its moment. -/
theorem hasDerivAt_turnOffset {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ v, HasDerivAt turnOffset v s ∧ 0 < (turnOffset s).1 * v.2 - (turnOffset s).2 * v.1 := by
  obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_turnParam hs
  have h := (hasDerivAt_turnProfile (turnParam s)).scomp s hd
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := turnProfile (turnParam s))).comp_hasDerivAt s h
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := turnProfile (turnParam s))).comp_hasDerivAt s h
  refine ⟨_, (h1.sub_const (1 / 2)).prodMk (h2.sub_const (3 / 8)), ?_⟩
  have hm := mul_pos hδ (turnProfile_moment_pos (turnParam s))
  simp only [turnOffset, turnProfile, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hm ⊢
  exact hm.trans_eq (by ring)

/-- The offsets miss the negative half line. -/
theorem turnOffset_ne (s : ℝ) : (turnOffset s).2 ≠ 0 ∨ 0 < (turnOffset s).1 := by
  rcases le_or_gt (turnParam s) (1 / 3) with h | h
  · exact Or.inl (by simp [turnOffset, (turn_state_layer 0 0 0 h).1])
  rcases le_or_gt (2 / 3) (turnParam s) with h' | h'
  · exact Or.inl (by simp [turnOffset, (turn_probe_layer 0 0 0 h').1]; norm_num)
  · refine Or.inr ?_
    have := arcHeight_nonneg (s := turnParam s) ⟨by linarith, by linarith⟩
    simp only [turnOffset, turnProfile]
    linarith

/-- The offsets of the squares miss the negative half line. -/
theorem squareOffset_ne (c : Fin 2) (x : ℝ) :
    (squareOffset c x).2 ≠ 0 ∨ 0 < (squareOffset c x).1 := by
  fin_cases c <;> simp [squareOffset]

/-- The turns start on the square of the state and end on that of the probe. -/
theorem turnOffset_ends :
    turnOffset 0 = squareOffset 0 1 ∧ turnOffset 1 = squareOffset 1 0 := by
  obtain ⟨h0, h1, -⟩ := turnParam_values 0
  simp only [turnOffset, h0, h1, (turn_state_layer 0 0 0 (show (-7 : ℝ) ≤ 1 / 3 by norm_num)).1,
    (turn_probe_layer 0 0 0 (show (2 / 3 : ℝ) ≤ 8 by norm_num)).1]
  norm_num [squareOffset, bend]

/-- The offsets are smooth. -/
theorem contDiff_offsets : ContDiff ℝ ∞ turnOffset ∧ ∀ c, ContDiff ℝ ∞ (squareOffset c) := by
  have := contDiff_bend
  have := contDiff_turnAngle
  have := contDiff_arcHeight
  have := contDiff_turnParam
  refine ⟨?_, fun c => ?_⟩
  · unfold turnOffset turnProfile
    fun_prop
  · match c with
    | 0 => change ContDiff ℝ ∞ fun x : ℝ => (bend (2 * x - 1) / 4, (-(3 / 8) : ℝ)); fun_prop
    | 1 => change ContDiff ℝ ∞ fun x : ℝ => (-(bend (2 * x - 1) / 4), (3 / 8 : ℝ)); fun_prop

/-- The place of a moving offset grows. -/
theorem exists_hasDerivAt_boxPlace {f : ℝ → ℝ × ℝ} {h : ℝ → ℝ} {v : ℝ × ℝ} {k x b : ℝ}
    (hf : HasDerivAt f v x) (hne : (f x).2 ≠ 0 ∨ 0 < (f x).1)
    (hm : 0 < (f x).1 * v.2 - (f x).2 * v.1) (hh : HasDerivAt h k x) (hk : 0 < k)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    ∃ d > 0, HasDerivAt (fun x => boxPlace b (f x) (h x)) d x := by
  refine ⟨_, ?_, ((hasDerivAt_unfoldPlace hf hne).const_mul (1 - b)).add (hh.const_mul b)⟩
  obtain ⟨h0, h1⟩ := offsetRadius_pos hne
  have : 0 < ((f x).1 * v.2 - (f x).2 * v.1) /
      (4 * offsetRadius (f x) * (offsetRadius (f x) + (f x).1)) := by positivity
  rcases hb.2.lt_or_eq with hlt | rfl
  · have := mul_pos (sub_pos.2 hlt) this
    linarith [mul_nonneg hb.1 hk.le]
  · simpa using hk

/-- The places along turns and squares grow. -/
theorem exists_hasDerivAt_places {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (∃ d > 0, HasDerivAt (fun s => boxPlace b (turnOffset s) (1 / 3 + s / 3)) d x) ∧
      ∀ c, ∃ d > 0, HasDerivAt (fun y => boxPlace b (squareOffset c y) (squareLevel c y)) d x := by
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨v, hv, hm⟩ := hasDerivAt_turnOffset hx
    exact exists_hasDerivAt_boxPlace hv (turnOffset_ne x) hm
      (((hasDerivAt_id x).div_const 3).const_add (1 / 3)) (by norm_num) hb
  · obtain ⟨v, hv, hm⟩ := hasDerivAt_squareOffset c hx
    exact exists_hasDerivAt_boxPlace hv (squareOffset_ne c x) hm
      (((hasDerivAt_id x).div_const 6).const_add _) (by norm_num) hb

/-- The places increase along turns and squares. -/
theorem strictMonoOn_places {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun s => boxPlace b (turnOffset s) (1 / 3 + s / 3)) (Icc 0 1) ∧
      ∀ c, StrictMonoOn (fun y => boxPlace b (squareOffset c y) (squareLevel c y)) (Icc 0 1) := by
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun x hx => ?_) fun x hx => ?_,
    fun c => strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun x hx => ?_) fun x hx => ?_⟩
  · obtain ⟨d, -, h⟩ := (exists_hasDerivAt_places hb hx).1
    exact h.continuousAt.continuousWithinAt
  · obtain ⟨d, hd, h⟩ := (exists_hasDerivAt_places hb (interior_subset hx)).1
    rwa [h.deriv]
  · obtain ⟨d, -, h⟩ := (exists_hasDerivAt_places hb hx).2 c
    exact h.continuousAt.continuousWithinAt
  · obtain ⟨d, hd, h⟩ := (exists_hasDerivAt_places hb (interior_subset hx)).2 c
    rwa [h.deriv]

/-- The rows increase along a base, and their speed is positive. -/
theorem squareRow_mono {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    (∀ x ∈ Icc (0 : ℝ) 1, ∃ d > 0, HasDerivAt (squareRow b) d x) ∧
      StrictMonoOn (squareRow b) (Icc 0 1) := by
  have h : ∀ x ∈ Icc (0 : ℝ) 1, ∃ d > 0, HasDerivAt (squareRow b) d x := fun x hx => by
    obtain ⟨δ, hδ, h⟩ := exists_hasDerivAt_bend_affine hx
    refine ⟨_, ?_, ((((h.const_mul (29 / 25)).add_const (3 / 2)).div_const 3).const_mul (1 - b)).add
      ((((hasDerivAt_id x).div_const 2).const_add (1 / 4)).const_mul b)⟩
    rcases hb.2.lt_or_eq with hlt | rfl
    · have := mul_pos (sub_pos.2 hlt) (show 0 < 29 / 25 * δ / 3 by positivity)
      linarith [mul_nonneg hb.1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    · norm_num
  refine ⟨h, strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun x hx => ?_) fun x hx => ?_⟩
  · obtain ⟨d, -, hd⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  · obtain ⟨d, hd', hd⟩ := h x (interior_subset hx)
    rwa [hd.deriv]

/-- The attachments follow each other inside a base. -/
theorem attachAt_mem {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    StrictMono (attachAt b) ∧ ∀ i, attachAt b i ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hb
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩ <;>
    fin_cases i <;> simp only [attachAt, turnPlaceOnBase, one_div, Fin.zero_eta, Fin.isValue,
      Fin.castSucc_zero, Matrix.cons_val_zero, legRow, Fin.succ_zero_eq_one, Matrix.cons_val_one,
      Fin.mk_one, Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.cons_val, mem_Ioo,
      Fin.reduceFinMk] <;>
      first
      | linarith
      | exact ⟨by linarith, by linarith⟩

/-- Straightened turns of different legs have different rows. -/
theorem boxStrand_row_injective (a : ℝ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {i j : Fin 3} {s : ℝ}
    (h : (boxStrand a b i s).2.1 = (boxStrand a b j s).2.1) : i = j := by
  have key : StrictMono fun i => (boxStrand a b i s).2.1 := fun i j hij => by
    have h1 := (squareRow_mono hb).2 (Ioo_subset_Icc_self ((attachAt_mem hb).2 i))
      (Ioo_subset_Icc_self ((attachAt_mem hb).2 j)) ((attachAt_mem hb).1 hij)
    have h2 : legRow i ≤ legRow j := by
      fin_cases i <;> fin_cases j <;> simp_all [legRow] <;> norm_num
    have h3 := mul_nonneg hb.1 (mul_nonneg (arcBump_nonneg s) (sub_nonneg.2 h2))
    simp only [boxStrand]
    linarith
  exact key.injective h

/-- At an end of a turn its velocity is a positive multiple of that of the square. -/
theorem exists_end_speed {a b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hab : b = 0 ∨ a = 1) {z₀ : ℝ}
    (hz : z₀ ≠ 0) {f g lf lg : ℝ → ℝ} {f' g' p' r' s x : ℝ} (hf : HasDerivAt f f' s)
    (hg : HasDerivAt g g' x) (hfg : f s = g x) (hsign : 0 < -z₀ * f') (hsign' : 0 < -z₀ * g')
    (hlf : HasDerivAt lf p' s) (hp : 0 < p') (hlg : HasDerivAt lg r' x) (hr : 0 < r') :
    ∃ k > 0, ∃ w d, HasDerivAt (fun t => boxDepth a (f t, z₀)) (k * w) s ∧
      HasDerivAt (fun t => boxPlace b (f t, z₀) (lf t)) (k * d) s ∧
      HasDerivAt (fun t => boxDepth a (g t, z₀)) w x ∧
      HasDerivAt (fun t => boxPlace b (g t, z₀) (lg t)) d x ∧ 0 < d := by
  obtain ⟨hW, hH⟩ := contDiff_unfold (f := fun t : ℝ => (t, z₀))
    (contDiff_id.prodMk contDiff_const) fun _ => Or.inl hz
  have hWd := (hW.differentiable (by simp) (g x)).hasDerivAt
  have hHd := hasDerivAt_unfoldPlace ((hasDerivAt_id (g x)).prodMk (hasDerivAt_const (g x) z₀))
    (Or.inl hz)
  simp only [id_eq, mul_zero, zero_sub, mul_one] at hHd
  obtain ⟨h0, h1⟩ := offsetRadius_pos (o := (g x, z₀)) (Or.inl hz)
  set D := -z₀ / (4 * offsetRadius (g x, z₀) * (offsetRadius (g x, z₀) + g x))
  set w₁ := deriv (fun t => unfoldDepth (t, z₀)) (g x)
  have hD : 0 < D * f' ∧ 0 < D * g' := by
    constructor <;> rw [div_mul_eq_mul_div] <;> exact div_pos (by assumption) (by positivity)
  have hpos : 0 < (1 - b) * (D * g') + b * r' ∧ 0 < (1 - b) * (D * f') + b * p' := by
    rcases hb.2.lt_or_eq with hlt | rfl
    · exact ⟨add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) hD.2) (mul_nonneg hb.1 hr.le),
        add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) hD.1) (mul_nonneg hb.1 hp.le)⟩
    · simp [hp, hr]
  have dWg := (((hWd.comp x hg).const_mul (1 - a)).add_const (a / 2))
  have dHg := ((hHd.comp x hg).const_mul (1 - b)).add (hlg.const_mul b)
  have dWf := ((((hfg ▸ hWd : HasDerivAt (fun t => unfoldDepth (t, z₀)) w₁ (f s))).comp s
    hf).const_mul (1 - a)).add_const (a / 2)
  have dHf := (((hfg ▸ hHd : HasDerivAt (fun t => unfoldPlace (t, z₀)) D (f s))).comp s
    hf).const_mul (1 - b) |>.add (hlf.const_mul b)
  refine ⟨((1 - b) * (D * f') + b * p') / ((1 - b) * (D * g') + b * r'), div_pos hpos.2 hpos.1,
    _, _, dWf.congr_deriv ?_, dHf.congr_deriv ?_, dWg, dHg, hpos.1⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hpos.1.ne']
    rcases hab with rfl | rfl <;> ring
  · rw [div_mul_cancel₀ _ hpos.1.ne']

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {col : Fin 3 → C} {up : Fin 3 → Bool}
  (e : 𝟙_ C ⟶ tensorList (endObjs (threeRow col up)))
  (g : tensorList (endObjs (threeRow col up)) ⟶ 𝟙_ C)

/-- The stages of the straightening in the coordinates of the box, framed across the row. -/
abbrev boxShape (a b : ℝ) : Shape C :=
  towerShape e g (boxStrand a b) (fun _ _ => (1, 0, 0)) (boxSquare a b)

/-- The straightened turns are smooth in the stages and the parameter. -/
theorem contDiff_boxStrand (i : Fin 3) :
    ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => boxStrand p.1.1 p.1.2 i p.2 := by
  obtain ⟨hW, hH⟩ := contDiff_unfold contDiff_offsets.1 turnOffset_ne
  have := hW.comp (contDiff_snd (E := ℝ × ℝ) (F := ℝ))
  have := hH.comp (contDiff_snd (E := ℝ × ℝ) (F := ℝ))
  have := contDiff_arcBump
  have := contDiff_bend
  unfold boxStrand boxDepth boxPlace squareRow attachAt
  fun_prop

/-- The squares are smooth in the stages and the parameters. -/
theorem contDiff_boxSquare (c : Fin 2) :
    ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ × ℝ => boxSquare p.1.1 p.1.2 c p.2 := by
  obtain ⟨hW, hH⟩ := contDiff_unfold (contDiff_offsets.2 c) (squareOffset_ne c)
  have := hW.comp (contDiff_snd.comp (contDiff_snd (E := ℝ × ℝ) (F := ℝ × ℝ)))
  have := hH.comp (contDiff_snd.comp (contDiff_snd (E := ℝ × ℝ) (F := ℝ × ℝ)))
  have := contDiff_bend
  unfold boxSquare boxDepth boxPlace squareRow squareLevel
  fun_prop

variable {a b : ℝ}

/-- The differential of a square in the box. -/
theorem fderiv_boxSquare (c : Fin 2) {q : ℝ × ℝ} {w d k : ℝ}
    (hw : HasDerivAt (fun y => boxDepth a (squareOffset c y)) w q.2)
    (hd : HasDerivAt (fun y => boxPlace b (squareOffset c y) (squareLevel c y)) d q.2)
    (hk : HasDerivAt (squareRow b) k q.1) (v : ℝ × ℝ) :
    fderiv ℝ (boxSquare a b c) q v = (w * v.2, k * v.1, d * v.2) := by
  have h := (hw.comp_hasFDerivAt (f := Prod.snd) q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).prodMk
    ((hk.comp_hasFDerivAt (f := Prod.fst) q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).prodMk
      (hd.comp_hasFDerivAt (f := Prod.snd) q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))))
  rw [show fderiv ℝ (boxSquare a b c) q = _ from h.fderiv]
  simp

/-- A straightened turn is attached to the squares at its two ends. -/
theorem isLegAt_boxStrand (hb : b ∈ Icc (0 : ℝ) 1) (hab : b = 0 ∨ a = 1) (i : Fin 3) :
    IsLegAt (boxStrand a b i) (fun _ => (1, 0, 0)) (boxSquare a b 0) false true (attachAt b i) ∧
      IsLegAt (boxStrand a b i) (fun _ => (1, 0, 0)) (boxSquare a b 1) true false
        (attachAt b i) := by
  obtain ⟨k₁, hk₁, hrow⟩ :=
    (squareRow_mono hb).1 _ (Ioo_subset_Icc_self ((attachAt_mem hb).2 i))
  obtain ⟨hp0, hp1, -⟩ := turnParam_values 0
  obtain ⟨hends0, hends1⟩ := turnOffset_ends
  have hbump : ∀ x : ℝ, x < 1 / 6 ∨ 5 / 6 < x → (fun t => squareRow b (attachAt b i) -
      b * (arcBump t * (1 / 4 - legRow i / 2))) =ᶠ[𝓝 x] fun _ => squareRow b (attachAt b i) := by
    intro x hx
    rcases hx with hx | hx
    · filter_upwards [Iio_mem_nhds hx] with t ht
      simp [arcBump_of_le (le_of_lt ht)]
    · filter_upwards [Ioi_mem_nhds hx] with t ht
      simp [arcBump_of_ge (le_of_lt ht)]
  have hcont := contDiff_turnParam.continuous
  constructor
  · obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_turnParam (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ _)
    obtain ⟨δ', hδ', hd'⟩ := exists_hasDerivAt_bend_affine
      (right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ _)
    obtain ⟨k, hk, w, d, hfW, hfH, hgW, hgH, hdpos⟩ := exists_end_speed (a := a) hb hab
      (z₀ := -(3 / 8)) (by norm_num) ((hd.div_const 4).const_add 2) (hd'.div_const 4)
      (by rw [hp0]; norm_num [bend]) (by nlinarith) (by nlinarith)
      (((hasDerivAt_id (0 : ℝ)).div_const 3).const_add (1 / 3)) (by norm_num)
      (((hasDerivAt_id (1 : ℝ)).div_const 6).const_add (1 / 6)) (by norm_num)
    have he : ∀ᶠ t in 𝓝 (0 : ℝ), turnOffset t = (2 + turnParam t / 4, -(3 / 8)) := by
      filter_upwards [(hcont.tendsto 0).eventually (Iio_mem_nhds (show turnParam 0 < 1 / 3 by
        rw [hp0]; norm_num))] with t ht
      simp [turnOffset, (turn_state_layer 0 0 0 (le_of_lt ht)).1]
      ring
    have hD : deriv (boxStrand a b i) 0 = (k * w, 0, k * d) :=
      ((hfW.congr_of_eventuallyEq (he.mono fun t ht => by simp only [ht])).prodMk
        (((hasDerivAt_const (0 : ℝ) (squareRow b (attachAt b i))).congr_of_eventuallyEq
          (hbump 0 (Or.inl (by norm_num)))).prodMk
        (hfH.congr_of_eventuallyEq (he.mono fun t ht => by simp only [ht]; rfl)))).deriv
    have hF := fderiv_boxSquare (a := a) (b := b) 0 (q := (attachAt b i, 1)) hgW hgH hrow
    refine ⟨?_, ⟨0, k, hk, ?_⟩, ?_⟩
    · simp only [level, Bool.false_eq_true, if_false, if_true]
      simp only [boxStrand, boxSquare, hends0, arcBump_of_le (show (0 : ℝ) ≤ 1 / 6 by norm_num)]
      norm_num [squareLevel]
    · simp only [level, outward, Bool.false_eq_true, if_false, if_true, hF, hD]
      simp
    · simp only [level, if_true, hF]
      simp only [det3, mul_zero, mul_one, sub_self, zero_sub, mul_neg, sub_neg_eq_add, zero_add,
        add_zero]
      positivity
  · obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_turnParam (right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ _)
    obtain ⟨δ', hδ', hd'⟩ := exists_hasDerivAt_bend_affine
      (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ _)
    obtain ⟨k, hk, w, d, hfW, hfH, hgW, hgH, hdpos⟩ := exists_end_speed (a := a) hb hab
      (z₀ := 3 / 8) (by norm_num) (((hd.const_sub 1).div_const 4).const_add 2)
      (hd'.div_const 4).neg (by rw [hp1]; norm_num [bend]) (by nlinarith) (by nlinarith)
      (((hasDerivAt_id (1 : ℝ)).div_const 3).const_add (1 / 3)) (by norm_num)
      (((hasDerivAt_id (0 : ℝ)).div_const 6).const_add (2 / 3)) (by norm_num)
    have he : ∀ᶠ t in 𝓝 (1 : ℝ), turnOffset t = (2 + (1 - turnParam t) / 4, 3 / 8) := by
      filter_upwards [(hcont.tendsto 1).eventually (Ioi_mem_nhds (show 2 / 3 < turnParam 1 by
        rw [hp1]; norm_num))] with t ht
      simp [turnOffset, (turn_probe_layer 0 0 0 (le_of_lt ht)).1]
      constructor <;> ring
    have hD : deriv (boxStrand a b i) 1 = (k * w, 0, k * d) :=
      ((hfW.congr_of_eventuallyEq (he.mono fun t ht => by simp only [ht])).prodMk
        (((hasDerivAt_const (1 : ℝ) (squareRow b (attachAt b i))).congr_of_eventuallyEq
          (hbump 1 (Or.inr (by norm_num)))).prodMk
        (hfH.congr_of_eventuallyEq (he.mono fun t ht => by simp only [ht]; rfl)))).deriv
    have hF := fderiv_boxSquare (a := a) (b := b) 1 (q := (attachAt b i, 0)) hgW hgH hrow
    refine ⟨?_, ⟨0, k, hk, ?_⟩, ?_⟩
    · simp only [level, Bool.false_eq_true, if_false, if_true]
      simp only [boxStrand, boxSquare, hends1, arcBump_of_ge (show (5 / 6 : ℝ) ≤ 1 by norm_num)]
      norm_num [squareLevel]
    · simp only [level, outward, Bool.false_eq_true, if_false, if_true, hF, hD]
      simp
    · simp only [level, Bool.false_eq_true, if_false, hF]
      simp only [det3, mul_zero, mul_one, sub_self, zero_sub, mul_neg, sub_neg_eq_add, zero_add,
        add_zero]
      positivity

/-- **The stages in the box are loose.** -/
theorem boxShape_isLoose (hb : b ∈ Icc (0 : ℝ) 1) (hab : b = 0 ∨ a = 1) :
    (boxShape e g a b).IsLoose := by
  obtain ⟨hs, hq⟩ := strictMonoOn_places hb
  obtain ⟨hends0, hends1⟩ := turnOffset_ends
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hjoin : boxPlace b (turnOffset 0) (1 / 3 + 0 / 3) =
      boxPlace b (squareOffset 0 1) (squareLevel 0 1) ∧
      boxPlace b (turnOffset 1) (1 / 3 + 1 / 3) =
        boxPlace b (squareOffset 1 0) (squareLevel 1 0) := by
    rw [hends0, hends1]
    norm_num [squareLevel]
  -- the squares lie below and above all turns
  have hbelow : ∀ y ∈ Icc (0 : ℝ) 1, boxPlace b (squareOffset 0 y) (squareLevel 0 y) ≤
      boxPlace b (turnOffset 0) (1 / 3 + 0 / 3) :=
    fun y hy => ((hq 0).monotoneOn hy h01.2 hy.2).trans_eq hjoin.1.symm
  have habove : ∀ y ∈ Icc (0 : ℝ) 1, boxPlace b (turnOffset 1) (1 / 3 + 1 / 3) ≤
      boxPlace b (squareOffset 1 y) (squareLevel 1 y) :=
    fun y hy => hjoin.2.le.trans ((hq 1).monotoneOn h01.1 hy hy.1)
  refine towerShape_isLoose (fun i => ?_) (fun _ => contDiff_const) (fun c => ?_) ?_ ?_ ?_ ?_ ?_
    (attachAt b) (attachAt_mem hb).1 (attachAt_mem hb).2 (isLegAt_boxStrand hb hab)
  · exact (contDiff_boxStrand i).comp ((contDiff_const (c := (a, b))).prodMk contDiff_id)
  · exact (contDiff_boxSquare c).comp ((contDiff_const (c := (a, b))).prodMk contDiff_id)
  · intro i s hs'
    obtain ⟨d, hd, h⟩ := (exists_hasDerivAt_places hb hs').1
    have hsm : DifferentiableAt ℝ (boxStrand a b i) s :=
      (((contDiff_boxStrand i).comp
        ((contDiff_const (c := (a, b))).prodMk contDiff_id)).differentiable
        (by simp)) s
    refine LinearIndependent.pair_iff.2 fun p r hpr => ?_
    have h4 : HasDerivAt (fun t => (boxStrand a b i t).2.2) (deriv (boxStrand a b i) s).2.2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hsm.hasDerivAt)
    have h3 : (deriv (boxStrand a b i) s).2.2 = d := h4.unique h
    have hp : p = 0 := by simpa [h3, hd.ne'] using congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hpr
    exact ⟨hp, by simpa [hp] using congrArg Prod.fst hpr⟩
  · intro c q hq' v w hvw
    obtain ⟨d, hd, h⟩ := (exists_hasDerivAt_places hb hq'.2).2 c
    obtain ⟨k, hk, hrow⟩ := (squareRow_mono hb).1 _ hq'.1
    have hw := ((contDiff_unfold (contDiff_offsets.2 c) (squareOffset_ne c)).1.differentiable
      (by simp) q.2).hasDerivAt
    rw [fderiv_boxSquare c ((hw.const_mul (1 - a)).add_const (a / 2)) h hrow,
      fderiv_boxSquare c ((hw.const_mul (1 - a)).add_const (a / 2)) h hrow] at hvw
    simp only [Prod.mk.injEq] at hvw
    exact Prod.ext (mul_left_cancel₀ hk.ne' hvw.2.1) (mul_left_cancel₀ hd.ne' hvw.2.2)
  · intro i j s hs₁ s' hs₂ h
    obtain rfl : s = s' := hs.injOn hs₁ hs₂ (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h)
    exact ⟨boxStrand_row_injective a hb (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h), rfl⟩
  · intro c c' q hq₁ q' hq₂ h
    have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
    simp only [boxSquare] at h3
    have hlt := hs h01.1 h01.2 one_pos
    obtain rfl : c = c' := by
      match c, c' with
      | 0, 0 | 1, 1 => rfl
      | 0, 1 => linarith [hbelow _ hq₁.2, habove _ hq₂.2]
      | 1, 0 => linarith [hbelow _ hq₂.2, habove _ hq₁.2]
    exact ⟨rfl, Prod.ext ((squareRow_mono hb).2.injOn hq₁.1 hq₂.1
      (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h)) ((hq c).injOn hq₁.2 hq₂.2 h3)⟩
  · intro i s hs₁ q hq₁
    constructor <;> intro h <;>
      have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h <;>
      simp only [boxStrand, boxSquare] at h3
    · have hle := hs.monotoneOn h01.1 hs₁ hs₁.1
      exact ⟨(hs.injOn h01.1 hs₁ (by linarith [hbelow _ hq₁.2])).symm,
        (hq 0).injOn hq₁.2 h01.2 (by linarith [hbelow _ hq₁.2])⟩
    · have hle := hs.monotoneOn hs₁ h01.2 hs₁.2
      exact ⟨hs.injOn hs₁ h01.2 (by linarith [habove _ hq₁.2]),
        (hq 1).injOn hq₁.2 h01.1 (by linarith [habove _ hq₁.2])⟩

/-- The rows of the stages stay near the square. -/
theorem squareRow_bounds (hb : b ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    squareRow b x ∈ Icc (1 / 10 : ℝ) (9 / 10) := by
  have h1 : ∀ {u w : ℝ}, u ∈ Icc (-1 : ℝ) 1 → w ∈ Icc (-1 : ℝ) 1 → u ≤ w → bend u ≤ bend w :=
    fun hu hw h => strictMonoOn_bend.monotoneOn hu hw h
  have hu : 2 * x - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlo := h1 ⟨le_rfl, by norm_num⟩ hu hu.1
  have hhi := h1 hu ⟨by norm_num, le_rfl⟩ hu.2
  norm_num [bend] at hlo hhi
  change -1 ≤ bend (2 * x - 1) at hlo
  change bend (2 * x - 1) ≤ 1 at hhi
  rw [squareRow, mem_Icc]
  constructor <;> nlinarith [hb.1, hb.2, hx.1, hx.2]

/-- A point over an offset near the two layers is in the extended chart, and if the stage `b`
has not begun its height is that of the offset moved along its ray. -/
theorem foldBox_layer_bounds {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {o : ℝ × ℝ}
    (ho : o.2 ≠ 0 ∨ 0 < o.1) {t : ℝ} (ht : b = 0 ∨ a = 1) (ho2 : |o.2| ≤ 3 / 8)
    {lo hi : ℝ} (hlo : lo ≤ -(3 / 8)) (hhi : 3 / 8 ≤ hi) (ho1 : o.1 ∈ Icc lo hi) :
    (foldPoint (boxDepth a o) (boxPlace b o t)).1 ∈ Icc lo hi ∧
      |(foldPoint (boxDepth a o) (boxPlace b o t)).2 - 3 / 8| ≤ 3 / 8 := by
  rcases ht with rfl | rfl
  · obtain ⟨h1, h2⟩ := foldPoint_between ho ha
    simp only [boxPlace, boxDepth, sub_zero, one_mul, zero_mul, add_zero]
    exact ⟨⟨(le_min ho1.1 hlo).trans h1.1, h1.2.trans (max_le ho1.2 hhi)⟩,
      h2.trans (max_le ho2 le_rfl)⟩
  · have hr : boxDepth 1 o = 1 / 2 := by simp [boxDepth]
    simp only [hr, foldPoint, foldRadius, sub_self, exp_zero, mul_one, add_sub_cancel_left,
      mem_Icc, abs_le]
    have h1 := abs_le.1 (abs_cos_le_one (foldAngle (boxPlace b o t)))
    have h2 := abs_le.1 (abs_sin_le_one (foldAngle (boxPlace b o t)))
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **In the vertex chart the stages lie in the extended chart.** -/
theorem foldBox_boxShape_mem (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : b = 0 ∨ a = 1) :
    shapePoints ((boxShape e g a b).move foldBox) ⊆ starDom := by
  rintro p (hp | hp) <;> simp only [mem_iUnion, mem_image] at hp <;>
    obtain ⟨i, s, hs, rfl⟩ := hp
  · change foldBox (boxStrand a b i s) ∈ starDom
    obtain ⟨-, -, hp⟩ := turnParam_values s
    obtain ⟨hy, hz⟩ := turnProfile_bounds (Ioo_subset_Icc_self hp)
    obtain ⟨h1, h2⟩ := foldBox_layer_bounds (b := b) ha (turnOffset_ne s)
      (t := 1 / 3 + s / 3) hab
      (by simp only [turnOffset, abs_le]; constructor <;> linarith [hz.1, hz.2])
      le_rfl (show (3 / 8 : ℝ) ≤ 17 / 8 by norm_num)
      (by simp only [turnOffset, mem_Icc]; constructor <;> linarith [hy.1, hy.2])
    rw [abs_le] at h2
    rcases hab with rfl | rfl
    · refine mem_starDom_column i ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> simp only [foldBox, boxStrand]
      · have := (bend_turnPlaceOnBase i).1
        simp only [squareRow, sub_zero, attachAt, one_mul, zero_mul, add_zero, one_div, gt_iff_lt]
        rw [abs_lt]
        constructor <;> linarith
      all_goals linarith [h1.1, h1.2, h2.1, h2.2]
    · refine Or.inl ?_
      obtain ⟨hx, hx'⟩ := squareRow_bounds hb (Ioo_subset_Icc_self ((attachAt_mem hb).2 i))
      have hw : boxDepth 1 (turnOffset s) = 1 / 2 := by simp [boxDepth]
      have hc := abs_le.1 (abs_cos_le_one (foldAngle (boxPlace b (turnOffset s) (1 / 3 + s / 3))))
      have hrow : b * (arcBump s * (1 / 4 - legRow i / 2)) ∈ Icc (-(3 / 16) : ℝ) (3 / 16) := by
        have hl : |1 / 4 - legRow i / 2| ≤ 3 / 16 := by
          fin_cases i <;> norm_num [legRow, abs_le]
        rw [mem_Icc, ← abs_le, abs_mul, abs_mul, abs_of_nonneg hb.1,
          abs_of_nonneg (arcBump_nonneg s)]
        calc _ ≤ 1 * (1 * (3 / 16 : ℝ)) := mul_le_mul hb.2 (mul_le_mul (arcBump_le_one s) hl
              (abs_nonneg _) zero_le_one) (mul_nonneg (arcBump_nonneg s) (abs_nonneg _)) zero_le_one
          _ = _ := by ring
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [foldBox, boxStrand, hw, foldPoint, foldRadius, sub_self, exp_zero] at h2 ⊢ <;>
        linarith [hrow.1, hrow.2, hc.1, hc.2]
  · change foldBox (boxSquare a b i s) ∈ starDom
    have hb2 : bend (2 * s.2 - 1) ∈ Icc (-(5 / 4) : ℝ) (5 / 4) := bend_mem _
    obtain ⟨h1, h2⟩ := foldBox_layer_bounds (b := b) ha (squareOffset_ne i s.2)
      (t := squareLevel i s.2) hab
      (by fin_cases i <;> norm_num [squareOffset, abs_le])
      le_rfl le_rfl
      (by fin_cases i <;> simp [squareOffset] <;> constructor <;> linarith [hb2.1, hb2.2])
    rw [abs_le] at h2
    obtain ⟨hx, hx'⟩ := squareRow_bounds hb hs.1
    refine Or.inl ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [foldBox, boxSquare] <;>
      linarith [h1.1, h1.2, h2.1, h2.2]

end LatticeConjectures.Skein
