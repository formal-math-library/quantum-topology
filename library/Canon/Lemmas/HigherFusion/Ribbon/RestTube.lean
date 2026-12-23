import Canon.HigherFusion.Ribbon.OrientedTangle
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.HigherFusion.Ribbon.Clock
import Canon.Lemmas.HigherFusion.Ribbon.SeparatedIntervals
import Canon.Lemmas.Tangle.StrandLinking

/-!
# Bringing tangles to rest over the intervals

A rest profile for a family of height intervals is a monotone smooth function that is constant on
each interval and is stationary only where its values lie in one of them.  Following it up to a
time read off a simplex of the interval gives tubes from a constant grid to itself; the preimages
of a family of tangles under them join it to one whose curves are vertical over the intervals.

## Main definitions

* `HigherFusion.IsRestLevel I g`: the profiles.
* `HigherFusion.restLevel`: the profile for the height intervals `[-1, 0]` and `[1, 2]`.
* `HigherFusion.restTube`: the tubes.
* `HigherFusion.OrientedTangSimplex.restPath`: the preimages of families under them.

## Main results

* `HigherFusion.isRestLevel_restLevel`
* `HigherFusion.OrientedTangSimplex.mem_restPath`,
  `HigherFusion.OrientedTangSimplex.restPath_normal`,
  `HigherFusion.OrientedTangSimplex.restPath_spatial`.
-/

open CategoryTheory Simplicial Opposite HigherBord Set
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- The extended simplex of dimension zero is its vertex. -/
abbrev inhabitedExtSimplexZero : Inhabited (ExtSimplex 0) := ⟨ExtSimplex.vertex 0⟩

attribute [local instance] inhabitedExtSimplexZero

variable {m : ℕ}

/-- A profile that rests on each of the intervals `I` of heights: smooth and monotone, carrying
the range of heights into itself and each interval into its interior, constant on the interiors,
and stationary only where its values lie in the intervals. -/
structure IsRestLevel (I : IntSimplex m 0) (g : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  deriv_nonneg : ∀ t, 0 ≤ deriv g t
  mapsTo_box : MapsTo g (Ioo (I.a 0 default) (I.b (Fin.last m) default))
    (Ioo (I.a 0 default) (I.b (Fin.last m) default))
  mapsTo_interval : ∀ j, MapsTo g (Icc (I.a j default) (I.b j default))
    (Ioo (I.a j default) (I.b j default))
  exists_mem_of_deriv_eq_zero : ∀ t ∈ Ioo (I.a 0 default) (I.b (Fin.last m) default),
    deriv g t = 0 → ∃ j, g t ∈ Icc (I.a j default) (I.b j default)
  eq_of_mem : ∀ j, ∀ t ∈ Ioo (I.a j default) (I.b j default),
    ∀ t' ∈ Ioo (I.a j default) (I.b j default), g t = g t'

/-- The profile at rest below `1/4` at the height `-1/2` and above `3/4` at the height `3/2`. -/
def restLevel (t : ℝ) : ℝ :=
  -(1 / 2) + 2 * Real.smoothTransition (2 * t - 1 / 2)

/-- Below `1/4` the profile rests. -/
theorem restLevel_of_le {t : ℝ} (h : t ≤ 1 / 4) : restLevel t = -(1 / 2) := by
  rw [restLevel, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Above `3/4` the profile rests. -/
theorem restLevel_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : restLevel t = 3 / 2 := by
  rw [restLevel, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The values of the profile. -/
theorem restLevel_mem (t : ℝ) : restLevel t ∈ Icc (-(1 / 2) : ℝ) (3 / 2) := by
  have h₀ := Real.smoothTransition.nonneg (2 * t - 1 / 2)
  have h₁ := Real.smoothTransition.le_one (2 * t - 1 / 2)
  constructor <;> (rw [restLevel]; linarith)

/-- The profile rests on the intervals `[-1, 0]` and `[1, 2]`. -/
theorem isRestLevel_restLevel {I : IntSimplex m 0}
    (hI : ∀ j, I.a j default = -1 ∧ I.b j default = 0 ∨ I.a j default = 1 ∧ I.b j default = 2) :
    IsRestLevel I restLevel := by
  have hS : ContDiff ℝ ∞ restLevel := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hmono : Monotone restLevel := fun s t hst =>
    add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone (by linarith)) (by norm_num)) _
  refine ⟨hS, fun t => hmono.deriv_nonneg, ?_, fun j t ht => ?_, fun t ht h => ?_,
    fun j t ht t' ht' => ?_⟩
  · intro t ht
    have hm := restLevel_mem t
    rcases hI 0 with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
      rcases hI (Fin.last m) with ⟨-, hb⟩ | ⟨-, hb⟩ <;> rw [ha, hb] at ht ⊢
    · rw [restLevel_of_le (by linarith [ht.2])]
      constructor <;> norm_num
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · linarith [ht.1, ht.2]
    · rw [restLevel_of_ge (by linarith [ht.1])]
      constructor <;> norm_num
  · rcases hI j with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at ht ⊢
    · rw [restLevel_of_le (by linarith [ht.2])]
      constructor <;> norm_num
    · rw [restLevel_of_ge (by linarith [ht.1])]
      constructor <;> norm_num
  · by_cases h₁ : t ≤ 1 / 4
    · rcases hI 0 with ⟨ha, hb⟩ | ⟨ha, -⟩
      · refine ⟨0, ?_⟩
        rw [restLevel_of_le h₁, ha, hb]
        constructor <;> norm_num
      · linarith [ha ▸ ht.1]
    by_cases h₂ : 3 / 4 ≤ t
    · rcases hI (Fin.last m) with ⟨-, hb⟩ | ⟨ha, hb⟩
      · linarith [hb ▸ ht.2]
      · refine ⟨Fin.last m, ?_⟩
        rw [restLevel_of_ge h₂, ha, hb]
        constructor <;> norm_num
    obtain ⟨d, hd, hd'⟩ := TangleB.Curve.exists_pos_hasDerivAt_smoothTransition
      (x := 2 * t - 1 / 2) (by linarith) (by linarith)
    have := ((hd'.comp t (((hasDerivAt_id t).const_mul 2).sub_const (1 / 2))).const_mul
      2).const_add (-(1 / 2) : ℝ)
    have h' : deriv restLevel t = _ := this.deriv
    rw [h] at h'
    linarith
  · rcases hI j with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at ht ht'
    · rw [restLevel_of_le (by linarith [ht.2]), restLevel_of_le (by linarith [ht'.2])]
    · rw [restLevel_of_ge (by linarith [ht.1]), restLevel_of_ge (by linarith [ht'.1])]

/-- A point moved up or down to the height at time `c` of a profile. -/
def moveUp (g : ℝ → ℝ) (c : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  y + (c * (g (y 2) - y 2)) • Pi.single 2 1

/-- The horizontal coordinates stay. -/
theorem moveUp_of_ne (g : ℝ → ℝ) (c : ℝ) (y : Fin 3 → ℝ) {i : Fin 3} (hi : i ≠ 2) :
    moveUp g c y i = y i := by
  simp [moveUp, hi]

/-- The height moves. -/
theorem moveUp_two (g : ℝ → ℝ) (c : ℝ) (y : Fin 3 → ℝ) :
    moveUp g c y 2 = (1 - c) * y 2 + c * g (y 2) := by
  simp [moveUp]
  ring

/-- Moving as a change of the height. -/
theorem moveUp_eq_update (g : ℝ → ℝ) (c : ℝ) (y : Fin 3 → ℝ) :
    moveUp g c y = Function.update y 2 (moveUp g c y 2) := by
  funext i
  by_cases hi : i = 2
  · subst hi
    simp
  · simp [hi, moveUp_of_ne g c y hi]

/-- At time zero nothing moves. -/
theorem moveUp_zero (g : ℝ → ℝ) (y : Fin 3 → ℝ) : moveUp g 0 y = y := by
  simp [moveUp]

/-- The derivative of moving. -/
def moveUpDeriv (g : ℝ → ℝ) (c t : ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  ContinuousLinearMap.id ℝ _ + ((c * (deriv g t - 1)) •
    (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)).smulRight (Pi.single 2 1)

/-- The derivative keeps horizontal values. -/
theorem moveUpDeriv_of_ne (g : ℝ → ℝ) (c t : ℝ) (w : Fin 3 → ℝ) {i : Fin 3} (hi : i ≠ 2) :
    moveUpDeriv g c t w i = w i := by
  simp [moveUpDeriv, hi]

/-- The derivative on heights. -/
theorem moveUpDeriv_two (g : ℝ → ℝ) (c t : ℝ) (w : Fin 3 → ℝ) :
    moveUpDeriv g c t w 2 = ((1 - c) + c * deriv g t) * w 2 := by
  simp [moveUpDeriv]
  ring

/-- A map that kills the vertical ignores the derivative of moving. -/
theorem comp_moveUpDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → ℝ)
    (c t : ℝ) {L : (Fin 3 → ℝ) →L[ℝ] F} (hL : L (Pi.single 2 1) = 0) :
    L.comp (moveUpDeriv g c t) = L := by
  ext w
  simp [moveUpDeriv, map_smul, hL]

/-- The derivative at time zero. -/
theorem moveUpDeriv_zero (g : ℝ → ℝ) (t : ℝ) :
    moveUpDeriv g 0 t = ContinuousLinearMap.id ℝ _ := by
  ext w i
  simp [moveUpDeriv]

/-- The derivative of moving at a point. -/
theorem hasFDerivAt_moveUp {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ) (y : Fin 3 → ℝ) :
    HasFDerivAt (moveUp g c) (moveUpDeriv g c (y 2)) y := by
  have h2 : HasFDerivAt (fun z : Fin 3 → ℝ => z 2)
      (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ) y := hasFDerivAt_apply (𝕜 := ℝ) 2 y
  have hs := (((hg _).hasDerivAt.comp_hasFDerivAt y h2).sub h2).const_mul c
  refine ((hasFDerivAt_id y).add (hs.smul_const (Pi.single 2 1 : Fin 3 → ℝ))).congr_fderiv ?_
  ext w i
  fin_cases i <;> simp [moveUpDeriv]
  ring

variable {k : Fin 3 → ℕ} (v : ∀ i, IntSimplex (k i) 0)

/-- A grid as a constant family. -/
abbrev constGrid (l : ℕ) (i : Fin 3) : IntSimplex (k i) l :=
  (v i).spatial fun _ : Fin (l + 1) => 0

/-- The left ends of a constant family. -/
theorem constGrid_a (l : ℕ) (i : Fin 3) (j : Fin (k i + 1)) (s : ExtSimplex l) :
    (constGrid v l i).a j s = (v i).a j default :=
  congrArg ((v i).a j) (Subsingleton.elim _ _)

/-- The right ends of a constant family. -/
theorem constGrid_b (l : ℕ) (i : Fin 3) (j : Fin (k i + 1)) (s : ExtSimplex l) :
    (constGrid v l i).b j s = (v i).b j default :=
  congrArg ((v i).b j) (Subsingleton.elim _ _)

/-- A constant family restricted. -/
theorem constGrid_spatial {l l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) :
    (fun i => (constGrid v l i).spatial f) = constGrid v l' :=
  funext fun _ => (IntSimplex.spatial_comp _ _ _).symm

/-- Membership in the boxes of a constant family. -/
theorem mem_boxFamily_constGrid {l : ℕ} {y : Fin 3 → ℝ} {s : ExtSimplex l} :
    (y, s) ∈ boxFamily (constGrid v l) ↔
      ∀ i, y i ∈ Ioo ((v i).a 0 default) ((v i).b (Fin.last (k i)) default) := by
  refine forall_congr' fun i => ?_
  rw [constGrid_a, constGrid_b]
  rfl

/-- The cell of a constant family over a simplex. -/
abbrev restCell (hv : ∀ i, IsSeparatedFamily (v i)) (l : ℕ) : Cell :=
  ⟨l, k, constGrid v l, fun i j j' h _ => hv i j j' h _⟩

variable {v} (hv : ∀ i, IsSeparatedFamily (v i)) {g : ℝ → ℝ} (hg : IsRestLevel (v 2) g) {l : ℕ}

include hg in
/-- Moving keeps the boxes. -/
theorem mem_boxFamily_moveUp {c : ℝ} (h₀ : 0 ≤ c) (h₁ : c ≤ 1) {y : Fin 3 → ℝ}
    {s : ExtSimplex l} (h : (y, s) ∈ boxFamily (constGrid v l)) :
    (moveUp g c y, s) ∈ boxFamily (constGrid v l) := by
  rw [mem_boxFamily_constGrid] at h ⊢
  intro i
  by_cases hi : i = 2
  · subst hi
    rw [moveUp_two]
    exact convex_Ioo _ _ (h 2) (hg.mapsTo_box (h 2)) (sub_nonneg.2 h₁) h₀ (sub_add_cancel 1 c)
  · rw [moveUp_of_ne g c y hi]
    exact h i

/-- The map of a tube that brings the curves to rest. -/
def restMap (g : ℝ → ℝ) (β : (Δ[1] : SSet.{0}) _⦋l⦌) : SpacePoint l → Fin 3 → ℝ :=
  (restCell v hv l).tubeSpace.indicator fun x => moveUp g (clock β x.2) x.1

include hg in
/-- The derivative of the map of the tube. -/
theorem spaceJacobian_restMap (β : (Δ[1] : SSet.{0}) _⦋l⦌) {x : SpacePoint l}
    (hx : x ∈ (restCell v hv l).tubeSpace) (w : Fin 3 → ℝ) :
    spaceJacobian (restMap hv g β) x *ᵥ w = moveUpDeriv g (clock β x.2) (x.1 2) w := by
  have ho : IsOpen ((fun y : Fin 3 → ℝ => (y, x.2)) ⁻¹' (restCell v hv l).tubeSpace) :=
    ((restCell v hv l).isOpen_tubeSpace).preimage (continuous_id.prodMk continuous_const)
  have he : (fun y => restMap hv g β (y, x.2)) =ᶠ[nhds x.1] moveUp g (clock β x.2) :=
    Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy => indicator_of_mem hy _
  have hd := ((hasFDerivAt_moveUp (hg.contDiff.differentiable (by simp)) (clock β x.2)
    x.1).congr_of_eventuallyEq he).fderiv
  rw [spaceJacobian, hd, LinearMap.toMatrix'_mulVec]
  rfl

include hg in
/-- The determinant of the derivative of the map of the tube. -/
theorem det_spaceJacobian_restMap (β : (Δ[1] : SSet.{0}) _⦋l⦌) {x : SpacePoint l}
    (hx : x ∈ (restCell v hv l).tubeSpace) :
    (spaceJacobian (restMap hv g β) x).det =
      (1 - clock β x.2) + clock β x.2 * deriv g (x.1 2) := by
  have h : spaceJacobian (restMap hv g β) x =
      Matrix.diagonal ![1, 1, (1 - clock β x.2) + clock β x.2 * deriv g (x.1 2)] := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (spaceJacobian_restMap hv hg β hx (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one] at this
    refine this.trans ?_
    by_cases hi : i = 2
    · subst hi
      rw [moveUpDeriv_two]
      fin_cases j <;> simp
    · rw [moveUpDeriv_of_ne _ _ _ _ hi]
      fin_cases i <;> fin_cases j <;> simp at hi ⊢
  rw [h, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

include hg in
/-- The map of the tube is a tube. -/
theorem isTubeMap_restMap (β : (Δ[1] : SSet.{0}) _⦋l⦌) :
    IsTubeMap (restCell v hv l) (restCell v hv l) OrderHom.id (restCell v hv l).tubeSpace
      (restMap hv g β) := by
  let J := restCell v hv l
  have hψ : ∀ x ∈ J.tubeSpace, restMap hv g β x = moveUp g (clock β x.2) x.1 :=
    fun x hx => indicator_of_mem hx _
  have himg : ∀ x ∈ J.tubeSpace, (moveUp g (clock β x.2) x.1, x.2) ∈ J.tubeSpace := by
    rintro ⟨y, s⟩ ⟨hb, h0, h1⟩
    refine ⟨mem_boxFamily_moveUp hg (clock_nonneg β s) (clock_le_one β s) hb, ?_, ?_⟩
    · rintro ⟨j, hj⟩
      exact h0 ⟨j, by simpa only [moveUp_of_ne g _ y (show (0 : Fin 3) ≠ 2 by decide)] using hj⟩
    · rintro ⟨j, hj⟩
      exact h1 ⟨j, by simpa only [moveUp_of_ne g _ y (show (1 : Fin 3) ≠ 2 by decide)] using hj⟩
  have hcont : Continuous fun x : SpacePoint l => (moveUp g (clock β x.2) x.1, x.2) := by
    refine (continuous_fst.add ((((continuous_clock β).comp continuous_snd).mul
      ((hg.contDiff.continuous.comp ((continuous_apply 2).comp continuous_fst)).sub
        ((continuous_apply 2).comp continuous_fst))).smul continuous_const)).prodMk
      continuous_snd
  have hid : ∀ s : ExtSimplex l, ExtSimplex.map (OrderHom.id : Fin (l + 1) →o Fin (l + 1)) s = s :=
    fun s => ExtSimplex.map_id s
  refine ⟨J.isOpen_tubeSpace, subset_rfl, fun x hx => indicator_of_notMem hx _,
    fun x hx => ?_, ?_, fun x hx w => ?_, fun x hx => ?_, fun x hx h => ?_, fun x hx h => ?_,
    fun L hL hLc => ?_, fun L hL hLc W hW hWc => ?_⟩
  · rw [hψ x hx, hid]
    exact himg x hx
  · refine ((contDiff_fst.add (((((contDiff_clock β).comp contDiff_snd).mul
      ((hg.contDiff.comp ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_fst)).sub
        ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_fst)))).smul
          (contDiff_const (c := (Pi.single 2 1 : Fin 3 → ℝ))))).contDiffOn).congr fun z hz => ?_
    exact hψ (spaceRetract z) hz
  · refine ⟨w, ?_⟩
    rw [spaceJacobian_restMap hv hg β hx]
    exact ⟨moveUpDeriv_of_ne _ _ _ _ (by decide), moveUpDeriv_of_ne _ _ _ _ (by decide)⟩
  · rw [det_spaceJacobian_restMap hv hg β hx]
    exact add_nonneg (sub_nonneg.2 (clock_le_one _ _))
      (mul_nonneg (clock_nonneg _ _) (hg.deriv_nonneg _))
  · rw [det_spaceJacobian_restMap hv hg β hx] at h
    have hc := sub_nonneg.2 (clock_le_one β x.2)
    have hc' := mul_nonneg (clock_nonneg β x.2) (hg.deriv_nonneg (x.1 2))
    have h1 : clock β x.2 = 1 := by linarith
    rw [h1, one_mul, sub_self, zero_add] at h
    have hbox := (mem_boxFamily_constGrid v).1 hx.1 2
    obtain ⟨j, hj⟩ := hg.exists_mem_of_deriv_eq_zero _ hbox h
    refine ⟨⟨j, ?_⟩, fun u => ?_⟩
    · rw [hψ x hx, hid]
      dsimp only
      rw [moveUp_two, h1, sub_self, zero_mul, zero_add, one_mul,
        constGrid_a, constGrid_b]
      exact hj
    · rw [spaceJacobian_restMap hv hg β hx, moveUpDeriv_two, h1, h]
      simp
  · obtain ⟨j, hj⟩ := h
    refine ⟨⟨j, ?_⟩, fun u hu => ?_, fun w => ⟨Function.update w 2 0, ?_⟩⟩
    · rw [constGrid_a, constGrid_b] at hj
      rw [hψ x hx, hid]
      dsimp only
      rw [moveUp_two, constGrid_a, constGrid_b]
      exact convex_Icc _ _ hj (Ioo_subset_Icc_self (hg.mapsTo_interval j hj))
        (sub_nonneg.2 (clock_le_one _ _)) (clock_nonneg _ _) (sub_add_cancel 1 _)
    · rw [spaceJacobian_restMap hv hg β hx, moveUpDeriv_two, hu, mul_zero]
    · rw [spaceJacobian_restMap hv hg β hx]
      exact ⟨Function.update_self _ _ _, by rw [moveUpDeriv_of_ne _ _ _ _ (by decide)]; simp,
        by rw [moveUpDeriv_of_ne _ _ _ _ (by decide)]; simp⟩
  · refine ⟨_, ?_, hLc.image hcont, fun x hx hxL => ?_⟩
    · rintro _ ⟨⟨y, s⟩, hxL, rfl⟩
      exact mem_boxFamily_moveUp hg (clock_nonneg β s) (clock_le_one β s) (hL hxL)
    · rw [hψ x hx, hid]
      exact ⟨x, hxL, rfl⟩
  · convert hLc.inter_right (hWc.isClosed.preimage hcont) using 1
    ext x
    constructor
    · rintro ⟨hx, hxL, hxW⟩
      rw [hψ x hx, hid] at hxW
      exact ⟨hxL, hxW⟩
    · rintro ⟨hxL, hxW⟩
      have ht : x ∈ J.tubeSpace := by
        obtain ⟨-, h0, h1⟩ := hW hxW
        refine ⟨hL hxL, ?_, ?_⟩
        · rintro ⟨j, hj⟩
          exact h0 ⟨j, by
            simpa only [moveUp_of_ne g _ x.1 (show (0 : Fin 3) ≠ 2 by decide)] using hj⟩
        · rintro ⟨j, hj⟩
          exact h1 ⟨j, by
            simpa only [moveUp_of_ne g _ x.1 (show (1 : Fin 3) ≠ 2 by decide)] using hj⟩
      exact ⟨ht, hxL, by rw [hψ x ht, hid]; exact hxW⟩

/-- The tube that brings the curves to rest at the times of a simplex of the interval. -/
def restTube (β : (Δ[1] : SSet.{0}) _⦋l⦌) : TubeMap (restCell v hv l) (restCell v hv l) :=
  ⟨(OrderHom.id, (restCell v hv l).tubeSpace, restMap hv g β), isTubeMap_restMap hv hg β⟩

namespace OrientedTangSimplex

/-- The point under moving. -/
def restPoint (g : ℝ → ℝ) (β : (Δ[1] : SSet.{0}) _⦋l⦌) (x : Total 0 3 l) : Total 0 3 l :=
  (x.1, moveUp g (clock β x.2.2) x.2.1, x.2.2)

/-- The intervals of a family over a constant grid, as a pullback needs them. -/
theorem constGrid_spatial_id :
    constGrid v l = fun i => (constGrid v l i).spatial
      (OrderHom.id : Fin (l + 1) →o Fin (l + 1)) :=
  funext fun i => (IntSimplex.spatial_id (constGrid v l i)).symm

variable (σ : OrientedTangSimplex k l) (hσ : σ.I = constGrid v l)
  (β : (Δ[1] : SSet.{0}) _⦋l⦌)

/-- A family brought to rest up to the times of a simplex of the interval. -/
def restPath : OrientedTangSimplex k l :=
  pullback (restTube hv hg β) OrderHom.id σ (hσ.trans constGrid_spatial_id)

/-- The intervals stay. -/
theorem restPath_I : (restPath hv hg σ hσ β).I = constGrid v l :=
  constGrid_spatial_id.symm

/-- The curves of a family brought to rest. -/
theorem mem_restPath {x : Total 0 3 l} :
    x ∈ (restPath hv hg σ hσ β).M ↔
      x.2 ∈ boxFamily (constGrid v l) ∧ restPoint g β x ∈ σ.M := by
  have hov : TubeMap.over (J := restCell v hv l) OrderHom.id x = x.2 :=
    Prod.ext rfl (ExtSimplex.map_id _)
  have himg : x.2 ∈ (restCell v hv l).tubeSpace →
      TubeMap.imagePoint (restTube hv hg β) OrderHom.id x = restPoint g β x := fun h => by
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ rfl)
    change restMap hv g β (TubeMap.over (J := restCell v hv l) OrderHom.id x) = _
    rw [hov]
    exact indicator_of_mem h _
  constructor
  · rintro ⟨hU, hM⟩
    rw [hov] at hU
    rw [himg hU] at hM
    exact ⟨hU.1, hM⟩
  · rintro ⟨hbox, hM⟩
    have hU : x.2 ∈ (restCell v hv l).tubeSpace := by
      have h' := σ.subset_box _ hM
      have hs := fun (i : Fin 3) (hi : i ≠ 2) (j : Fin (k i + 1)) =>
        not_mem_slab_of_ne_two σ.toPBordSimplex hi hM j
      rw [hσ] at hs
      refine ⟨hbox, ?_, ?_⟩
      · rintro ⟨j, hj⟩
        refine hs 0 (by decide) j ?_
        change _ ≤ moveUp g _ x.2.1 0 ∧ moveUp g _ x.2.1 0 ≤ _
        rw [moveUp_of_ne g _ _ (by decide)]
        exact hj
      · rintro ⟨j, hj⟩
        refine hs 1 (by decide) j ?_
        change _ ≤ moveUp g _ x.2.1 1 ∧ moveUp g _ x.2.1 1 ≤ _
        rw [moveUp_of_ne g _ _ (by decide)]
        exact hj
    exact ⟨by rw [hov]; exact hU, by rw [himg hU]; exact hM⟩

/-- The trivialisation of a family brought to rest. -/
theorem restPath_normal {x : Total 0 3 l} (hx : x ∈ (restPath hv hg σ hσ β).M) :
    (restPath hv hg σ hσ β).normal x =
      (σ.normal (restPoint g β x)).comp (moveUpDeriv g (clock β x.2.2) (x.2.1 2)) := by
  have hov : TubeMap.over (J := restCell v hv l) OrderHom.id x = x.2 :=
    Prod.ext rfl (ExtSimplex.map_id _)
  have hU : x.2 ∈ (restCell v hv l).tubeSpace := hov ▸ hx.1
  have hJ : LinearMap.toContinuousLinearMap (Matrix.toLin'
      (spaceJacobian (restTube hv hg β).ψ (TubeMap.over OrderHom.id x))) =
      moveUpDeriv g (clock β x.2.2) (x.2.1 2) := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [hov]
    exact spaceJacobian_restMap hv hg β hU w
  refine (pullback_normal (restTube hv hg β) OrderHom.id σ _ hx).trans ?_
  rw [hJ]
  have himg : TubeMap.imagePoint (restTube hv hg β) OrderHom.id x = restPoint g β x := by
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ rfl)
    change restMap hv g β (TubeMap.over (J := restCell v hv l) OrderHom.id x) = _
    rw [hov]
    exact indicator_of_mem hU _
  rw [himg]

/-- Moving a point commutes with maps of parameters. -/
theorem map_restPoint {l' : ℕ} (α : Fin (l' + 1) →o Fin (l + 1)) (x : Total 0 3 l') :
    Total.map α (restPoint g ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) x) =
      restPoint g β (Total.map α x) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change moveUp g _ x.2.1 = moveUp g (clock β (ExtSimplex.map α x.2.2)) x.2.1
  rw [clock_map]

/-- Bringing to rest commutes with restriction of the parameters. -/
theorem restPath_spatial {l' : ℕ} (α : Fin (l' + 1) →o Fin (l + 1))
    (hα : (σ.spatial α).I = constGrid v l') :
    (restPath hv hg σ hσ β).spatial α =
      restPath hv hg (σ.spatial α) hα ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) := by
  have hbox : ∀ x : Total 0 3 l', (Total.map α x).2 ∈ boxFamily (constGrid v l) ↔
      x.2 ∈ boxFamily (constGrid v l') := fun x => by
    rw [show (Total.map α x).2 = (x.2.1, ExtSimplex.map α x.2.2) from rfl,
      mem_boxFamily_constGrid, show x.2 = (x.2.1, x.2.2) from rfl, mem_boxFamily_constGrid]
  have hM : ((restPath hv hg σ hσ β).spatial α).M = (restPath hv hg (σ.spatial α) hα
      ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β)).M := by
    ext x
    change Total.map α x ∈ (restPath hv hg σ hσ β).M ↔ _
    rw [mem_restPath, mem_restPath, hbox]
    change _ ↔ _ ∧ Total.map α _ ∈ σ.M
    rw [map_restPoint]
  refine ext_normal (PBordSimplex.ext ?_ hM) fun x hx => ?_
  · change (fun i => ((restPath hv hg σ hσ β).I i).spatial α) = _
    rw [restPath_I, restPath_I, constGrid_spatial]
  have hx' := (Set.ext_iff.1 hM x).1 hx
  rw [spatial_normal _ _ hx, restPath_normal hv hg σ hσ β hx,
    restPath_normal hv hg _ hα _ hx', spatial_normal α σ (x := restPoint g _ x)
      (by rw [map_restPoint]; exact ((mem_restPath hv hg σ hσ β).1 hx).2), map_restPoint,
    clock_map]
  rfl

/-- Bringing to rest at time zero changes nothing. -/
theorem restPath_const_zero :
    restPath hv hg σ hσ (SSet.stdSimplex.const 1 0 (op ⦋l⦌)) = σ := by
  have hp : ∀ x : Total 0 3 l, restPoint g (SSet.stdSimplex.const 1 0 (op ⦋l⦌)) x = x := fun x =>
    Prod.ext rfl (Prod.ext (by
      change moveUp g _ x.2.1 = x.2.1
      rw [clock_const_zero, moveUp_zero]) rfl)
  have hM : (restPath hv hg σ hσ (SSet.stdSimplex.const 1 0 (op ⦋l⦌))).M = σ.M := by
    ext x
    rw [mem_restPath, hp]
    exact ⟨fun h => h.2, fun h => ⟨hσ ▸ σ.subset_box x h, h⟩⟩
  refine ext_normal (PBordSimplex.ext ((restPath_I hv hg σ hσ _).trans hσ.symm) hM) fun x hx => ?_
  rw [restPath_normal hv hg σ hσ _ hx, hp, clock_const_zero, moveUpDeriv_zero,
    ContinuousLinearMap.comp_id]

end OrientedTangSimplex

end HigherFusion

end
