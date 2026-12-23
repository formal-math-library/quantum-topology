import Canon.Lemmas.HigherCat.CoherentDiscrete
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherFusion.Ribbon.Examples.FlaggedExample

/-!
# Unsigned counts of strands, and the flagged category has no graphical calculus

The strands of a tube at the heights in the intervals cross the planes, upwards or downwards, so
they can be counted with or without their signs.  Operators only have upward strands.  So on
framed pictures into a cell the unsigned counts give transformations to the flagged values that
are natural for operators; a half turn of the cell of one point has one downward strand, which
shows that they are not those of a value at the cell.

## Main results

* `HigherFusion.TubeMap.strandFlux`: the unsigned refined flux.
* `HigherFusion.FlaggedExample.not_isWeakEquivalence_reindex`: the values of the flagged category
  of the integers on framed pictures are not right Kan extended from the operators.
-/

open Set Filter Topology CategoryTheory Simplicial Opposite HigherBord HigherCat
open scoped Matrix ContDiff

noncomputable section

namespace HigherFusion

namespace TubeMap

variable {J K N : Cell} (f : TubeMap J K)

/-- The sign of a strand at a height in an interval is locally constant. -/
theorem strandSign_eventuallyEq {x : SpacePoint J.dim} (hx : x ∈ f.U) (hs : J.InSlab 2 x) :
    f.strandSign =ᶠ[𝓝 x] fun _ => f.strandSign x := by
  have hcont : ContinuousAt (fun y => (f.horizontalJac y).det) x :=
    (Continuous.continuousAt (by fun_prop : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ =>
      (A.submatrix Fin.castSucc Fin.castSucc : Matrix (Fin 2) (Fin 2) ℝ).det)).comp
      (f.continuousOn_spaceJacobian.continuousAt (f.isOpen.mem_nhds hx))
  rcases (f.det_horizontalJac_ne_zero hx hs).lt_or_gt with h | h
  · exact (hcont.eventually_lt continuousAt_const h).mono fun w hw => by
      simp [strandSign, sign_neg hw, sign_neg h]
  · exact (continuousAt_const.eventually_lt hcont h).mono fun w hw => by
      simp [strandSign, sign_pos hw, sign_pos h]

/-- The weight of the unsigned count of the strands in a rectangle that land near an interval. -/
def strandWeight (P Q : J.GridPoint) (k : Fin (K.len 2 + 1)) (x : SpacePoint J.dim) : ℤ :=
  f.strandSign x * f.slabWeight P Q k x

/-- At the heights in the intervals this weight is locally constant. -/
theorem strandWeight_eventuallyEq (P Q : J.GridPoint) (k : Fin (K.len 2 + 1))
    {x : SpacePoint J.dim} (hx : x ∈ f.U) (hs : J.InSlab 2 x) :
    f.strandWeight P Q k =ᶠ[𝓝 x] fun _ => f.strandWeight P Q k x :=
  (f.strandSign_eventuallyEq hx hs).mul (f.slabWeight_eventuallyEq P Q k hx hs)

/-- The number of the strands over the centre of a gap in a rectangle, from the `j`th interval of
heights into the `k`th, counted without signs. -/
def strandFlux (j : Fin (J.len 2 + 1)) (k : Fin (K.len 2 + 1)) (q : K.GapIndex)
    (P Q : J.GridPoint) : ℤ :=
  f.sliceCount (f.strandWeight P Q k)
    (K.gapCentre q (ExtSimplex.map f.param (origin J.dim)),
      J.slabHeight j (origin J.dim), (origin J.dim).1)

/-- The unsigned flux is additive in the rectangle. -/
theorem strandFlux_split (j : Fin (J.len 2 + 1)) (k : Fin (K.len 2 + 1)) (q : K.GapIndex)
    (P Q : J.GridPoint) (i : Fin 2) (y : Fin (J.len i.castSucc + 1)) (hP : P i ≤ y)
    (hQ : y ≤ Q i) :
    f.strandFlux j k q P Q = f.strandFlux j k q P (Function.update Q i y) +
      f.strandFlux j k q (Function.update P i y) Q := by
  simp only [strandFlux, sliceCount, fibreSum]
  rw [← finsum_mem_add_distrib (f.finite_centre_fibre j q)]
  refine finsum_mem_congr rfl fun v hv => ?_
  simp only [strandWeight, slabWeight, Cell.rectWeight_split P Q i y hP hQ (f.subset hv.1)]
  ring

/-- The unsigned flux through a degenerate rectangle is zero. -/
theorem strandFlux_eq_zero (j : Fin (J.len 2 + 1)) (k : Fin (K.len 2 + 1)) (q : K.GapIndex)
    (P Q : J.GridPoint) (i : Fin 2) (h : Q i ≤ P i) : f.strandFlux j k q P Q = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun v _ => by
    rw [strandWeight, slabWeight, Cell.rectWeight_eq_zero P Q i h, zero_mul, mul_zero, mul_zero]

/-- After an operator the unsigned fluxes are those of the images of its rectangles. -/
theorem strandFlux_tube_comp (e : CellOperator J K) (g : TubeMap K N) (j : Fin (J.len 2 + 1))
    (l : Fin (N.len 2 + 1)) (r : N.GapIndex) (P Q : J.GridPoint) :
    (e.tube.comp g).strandFlux j l r P Q = ∑ q : K.GapIndex, ∑ k : Fin (K.len 2 + 1),
      TubeMap.slabFlux e.tube j k q P Q * g.strandFlux k l r q.lo q.hi := by
  set f := e.tube
  have hmid : ∀ v ∈ fibreIn (f.comp g).sliceMap (f.comp g).sliceSet
      (N.gapCentre r (ExtSimplex.map (f.comp g).param (origin J.dim)),
        J.slabHeight j (origin J.dim), (origin J.dim).1),
      (f.comp g).strandWeight P Q l (slicePoint v) = J.rectWeight P Q (slicePoint v) *
        (g.strandSign (f.toTarget (slicePoint v)) * (N.nearSlab l).indicator 1
          (g.ψ (f.toTarget (slicePoint v)) 2,
            ExtSimplex.map g.param (f.toTarget (slicePoint v)).2)) := fun v hv => by
    have hs : J.InSlab 2 (slicePoint v) := by
      rw [show v = (v.1, J.slabHeight j (origin J.dim), (origin J.dim).1) from
        Prod.ext rfl (congrArg Prod.snd hv.2 :), slicePoint_val]
      exact ⟨j, by
        simp only [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
        exact Cell.inSlab_slabHeight j _⟩
    have he : (f.horizontalJac (slicePoint v)).det = 1 := by
      rw [horizontalJac, show spaceJacobian f.ψ _ = 1 from
        spaceJacobian_indicator_fst f.isOpen hv.1.1,
        Matrix.submatrix_one _ (Fin.castSucc_injective 2), Matrix.det_one]
    rw [strandWeight, strandSign, det_horizontalJac_comp f g hv.1 hs, he, mul_one, slabWeight,
      show (f.comp g).ψ = compMap f g from rfl, compMap_of_mem f g hv.1,
      show (f.comp g).param = g.param.comp f.param from rfl, OrderHom.comp_coe,
      ExtSimplex.map_comp]
    exact mul_left_comm _ _ _
  refine (finsum_mem_congr rfl fun v hv => by rw [hmid v hv]).trans
    ((f.sliceCount_comp g r j
      (V := fun y => g.strandSign y * (N.nearSlab l).indicator 1
        (g.ψ y 2, ExtSimplex.map g.param y.2))
      (fun x hx _ => Cell.rectWeight_eventuallyEq P Q (f.subset hx))
      (fun q z => ∑ k, (K.nearSlab k).indicator 1
        (z, ExtSimplex.map f.param (origin J.dim)) * g.strandFlux k l r q.lo q.hi)
      fun q z hz k hk => ?_).trans (Finset.sum_congr rfl fun q _ => ?_))
  · rw [Finset.sum_eq_single k (fun k' _ hne => by
      rw [indicator_of_notMem fun h => hne ((Cell.mem_nearSlab_iff hk).1 h), zero_mul])
      (by simp), indicator_of_mem ((Cell.mem_nearSlab_iff hk).2 rfl), Pi.one_apply, one_mul]
    have hW : (fun y => K.rectWeight q.lo q.hi y * (g.strandSign y * (N.nearSlab l).indicator 1
        (g.ψ y 2, ExtSimplex.map g.param y.2))) = g.strandWeight q.lo q.hi l :=
      funext fun y => mul_left_comm _ _ _
    rw [hW]
    exact g.sliceCount_eq_centre r (fun x hx hs => g.strandWeight_eventuallyEq q.lo q.hi l hx hs)
      (Cell.inGap_gapCentre r _) hz hk
  · have hs : ∀ v ∈ fibreIn f.sliceMap f.sliceSet (K.gapCentre q
        (ExtSimplex.map f.param (origin J.dim)), J.slabHeight j (origin J.dim), (origin J.dim).1),
        (slicePoint v).2 = origin J.dim := fun v hv => by
      rw [show v = (v.1, J.slabHeight j (origin J.dim), (origin J.dim).1) from
        Prod.ext rfl (congrArg Prod.snd hv.2 :), slicePoint_val]
    simp only [slabFlux, sliceCount, fibreSum]
    rw [finsum_mem_eq_finite_toFinset_sum _ (f.finite_centre_fibre j q)]
    simp only [finsum_mem_eq_finite_toFinset_sum _ (f.finite_centre_fibre j q), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mul_sum, slabWeight, hs v ((Set.Finite.mem_toFinset _).1 hv), mul_assoc]

end TubeMap

namespace FlaggedExample

variable {A : Type} [AddCommGroup A]

/-- The labellings of the strands counted without signs. -/
def countAt {J K : Cell} (f : TubeMap J K)
    (φ : Fin (K.len 2 + 1) → (GroupExample.boxes A).obj (op K))
    (j : Fin (J.len 2 + 1)) : (GroupExample.boxes A).obj (op J) :=
  ⟨fun P Q => ∑ k, ∑ q : K.GapIndex, f.strandFlux j k q P Q • (φ k).1 q.lo q.hi,
    fun P Q ⟨i, hi⟩ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun q _ => by
      rw [f.strandFlux_eq_zero j k q P Q i hi, zero_smul],
    fun i P Q y hP hQ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by
        rw [← add_smul, ← f.strandFlux_split j k q P Q i y hP hQ]⟩

/-- Operators pull the unsigned counts back as they pull the signed ones. -/
theorem countAt_tube_comp {J K N : Cell} (e : CellOperator J K) (g : TubeMap K N)
    (φ : Fin (N.len 2 + 1) → (GroupExample.boxes A).obj (op N)) (j : Fin (J.len 2 + 1)) :
    countAt (e.tube.comp g) φ j = pullAt e.tube (fun k => countAt g φ k) j := by
  refine Subtype.ext (funext fun P => funext fun Q => ?_)
  change ∑ l, ∑ r, TubeMap.strandFlux (e.tube.comp g) j l r P Q • (φ l).1 r.lo r.hi =
    ∑ k : Fin (K.len 2 + 1), ∑ q : K.GapIndex, TubeMap.slabFlux e.tube j k q P Q •
      ∑ l, ∑ r, TubeMap.strandFlux g k l r q.lo q.hi • (φ l).1 r.lo r.hi
  simp only [TubeMap.strandFlux_tube_comp, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact ((Finset.sum_congr rfl fun l _ => Finset.sum_comm_cycle).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun k _ => Finset.sum_comm_cycle)

/-- The cell with one gap in each of the first two directions and one interval of heights. -/
def pointBox : Cell :=
  Cell.standard ![1, 1, 0]

/-- The half turn of this cell about a horizontal axis. -/
def turnMap (x : SpacePoint pointBox.dim) : Fin 3 → ℝ :=
  ![x.1 0, -x.1 1, -4 - x.1 2]

/-- The strand region of the cell. -/
theorem mem_tubeSpace_pointBox {x : SpacePoint pointBox.dim} :
    x ∈ pointBox.tubeSpace ↔
      x.1 0 ∈ Ioo (-1 : ℝ) 1 ∧ x.1 1 ∈ Ioo (-1 : ℝ) 1 ∧ x.1 2 ∈ Ioo (-3 : ℝ) (-1) := by
  change ((∀ i : Fin 3, 4 * (0 : ℕ) - (3 : ℝ) < x.1 i ∧
      x.1 i < 4 * ((![1, 1, 0] : Fin 3 → ℕ) i : ℝ) - 1) ∧
    ¬ (∃ j : Fin 2, 4 * ((j : ℕ) : ℝ) - 3 ≤ x.1 0 ∧ x.1 0 ≤ 4 * ((j : ℕ) : ℝ) - 1) ∧
    ¬ ∃ j : Fin 2, 4 * ((j : ℕ) : ℝ) - 3 ≤ x.1 1 ∧ x.1 1 ≤ 4 * ((j : ℕ) : ℝ) - 1) ↔ _
  simp only [Fin.forall_fin_succ, Fin.exists_fin_two, mem_Ioo, IsEmpty.forall_iff, and_true,
    show (![1, 1, 0] : Fin 3 → ℕ) 2 = 0 from rfl, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, ⟨a, b⟩, c, d⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h2⟩
    · by_contra h; linarith [a (by linarith [h0.1])]
    · by_contra h; linarith [b (by linarith)]
    · by_contra h; linarith [c (by linarith [h1.1])]
    · by_contra h; linarith [d (by linarith)]
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h2⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩, fun h => by linarith, fun h => by linarith⟩

/-- The paths of frames of the half turn. -/
def turnFrame (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, -Real.cos (Real.pi * t), Real.sin (Real.pi * t);
    0, -Real.sin (Real.pi * t), -Real.cos (Real.pi * t)]

/-- The derivative of the half turn. -/
theorem spaceJacobian_turn {x : SpacePoint pointBox.dim} (hx : x ∈ pointBox.tubeSpace) :
    spaceJacobian (pointBox.tubeSpace.indicator turnMap) x = turnFrame 0 := by
  have he : (fun y => pointBox.tubeSpace.indicator turnMap (y, x.2)) =ᶠ[𝓝 x.1]
      fun y => turnMap (y, x.2) :=
    eventually_of_mem ((pointBox.isOpen_tubeSpace.preimage
      (continuous_id.prodMk continuous_const)).mem_nhds hx)
      fun y hy => indicator_of_mem (s := pointBox.tubeSpace) hy _
  have hp := fun i => hasFDerivAt_apply (𝕜 := ℝ) (i : Fin 3) x.1
  have hd : HasFDerivAt (fun y => turnMap (y, x.2))
      (Matrix.toLin' (turnFrame 0)).toContinuousLinearMap x.1 := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · refine (hp 0).congr_fderiv ?_
      ext v
      simp [turnFrame, dotProduct, Fin.sum_univ_three]
    · refine (hp 1).neg.congr_fderiv ?_
      ext v
      simp [turnFrame, dotProduct, Fin.sum_univ_three]
    · refine ((hp 2).const_sub (-4 : ℝ)).congr_fderiv ?_
      ext v
      simp [turnFrame, dotProduct, Fin.sum_univ_three]
  rw [spaceJacobian, (hd.congr_of_eventuallyEq he).fderiv]
  simp

/-- The half turn satisfies the conditions on tubes. -/
theorem isTubeMap_turn : IsTubeMap pointBox pointBox OrderHom.id pointBox.tubeSpace
    (pointBox.tubeSpace.indicator turnMap) := by
  have hev : ∀ x ∈ pointBox.tubeSpace, pointBox.tubeSpace.indicator turnMap x = turnMap x :=
    fun x hx => indicator_of_mem hx _
  have hturn : ∀ x, x ∈ pointBox.tubeSpace →
      ((turnMap x, ExtSimplex.map OrderHom.id x.2) : SpacePoint pointBox.dim) ∈
        pointBox.tubeSpace := fun x hx => by
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := mem_tubeSpace_pointBox.1 hx
    exact mem_tubeSpace_pointBox.2 ⟨⟨by simpa [turnMap] using a, by simpa [turnMap] using a'⟩,
      ⟨by simp [turnMap]; linarith, by simp [turnMap]; linarith⟩,
      by simp [turnMap]; linarith, by simp [turnMap]; linarith⟩
  have hrow : ∀ x ∈ pointBox.tubeSpace, ∀ v,
      spaceJacobian (pointBox.tubeSpace.indicator turnMap) x *ᵥ v = ![v 0, -v 1, -v 2] :=
    fun x hx v => by
      rw [spaceJacobian_turn hx]
      ext i
      fin_cases i <;> simp [turnFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdet : ∀ x ∈ pointBox.tubeSpace,
      (spaceJacobian (pointBox.tubeSpace.indicator turnMap) x).det = 1 := fun x hx => by
    rw [spaceJacobian_turn hx]
    simp [turnFrame, Matrix.det_fin_three]
  let G : SpacePoint pointBox.dim → SpacePoint pointBox.dim := fun x =>
    (turnMap x, ExtSimplex.map OrderHom.id x.2)
  have hG : Continuous G := by
    refine (continuous_pi fun i => ?_).prodMk
      ((ExtSimplex.continuous_map _).comp continuous_snd)
    fin_cases i <;> simp [turnMap] <;> fun_prop
  have hbox : ∀ x, x ∈ boxFamily pointBox.I → G x ∈ boxFamily pointBox.I := fun x hx i => by
    change 4 * (0 : ℕ) - (3 : ℝ) < turnMap x i ∧
      turnMap x i < 4 * ((![1, 1, 0] : Fin 3 → ℕ) i : ℝ) - 1
    have h : ∀ i : Fin 3, 4 * (0 : ℕ) - (3 : ℝ) < x.1 i ∧
      x.1 i < 4 * ((![1, 1, 0] : Fin 3 → ℕ) i : ℝ) - 1 := hx
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    fin_cases i <;> simp [turnMap] at * <;> constructor <;> linarith
  dsimp only [IsTubeMap]
  refine ⟨pointBox.isOpen_tubeSpace, Subset.rfl, fun x hx => indicator_of_notMem hx _,
    fun x hx => ?_, ?_, fun x hx w => ?_, fun x hx => ?_, fun x hx h => ?_,
    fun x hx hJ => ⟨?_, fun v hv => ?_, fun w => ?_⟩, fun L hL hLc => ?_,
    fun L hL hLc W hW hWc => ?_⟩
  · rw [hev x hx]
    exact hturn x hx
  · refine (contDiffOn_pi.2 fun i => ?_ : ContDiffOn ℝ ∞
      (fun v => turnMap (spaceRetract v)) (spaceRetract ⁻¹' pointBox.tubeSpace)).congr
        fun v hv => hev _ hv
    fin_cases i <;> simp [turnMap, spaceRetract] <;> exact ContDiff.contDiffOn (by fun_prop)
  · exact ⟨![w 0, -w 1, 0], by rw [hrow x hx]; simp, by rw [hrow x hx]; simp⟩
  · rw [hdet x hx]
    exact zero_le_one
  · rw [hdet x hx] at h
    exact absurd h one_ne_zero
  · rw [hev x hx]
    obtain ⟨-, -, c, c'⟩ := mem_tubeSpace_pointBox.1 (hturn x hx)
    exact ⟨0, by simpa [pointBox, Cell.standard, HigherTangle.standardIntervals] using c.le,
      by simpa [pointBox, Cell.standard, HigherTangle.standardIntervals] using c'.le⟩
  · rw [hrow x hx]
    simp [hv]
  · exact ⟨![w 0, -w 1, 0], rfl, by rw [hrow x hx]; simp, by rw [hrow x hx]; simp⟩
  · refine ⟨G '' L, ?_, hLc.image hG, fun x hx hxL => ⟨x, hxL, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hbox x (hL hx)
    · rw [hev x hx]
  · convert hLc.inter_right (hWc.isClosed.preimage hG) using 1
    ext x
    constructor
    · rintro ⟨hx, hxL, hxW⟩
      rw [hev x hx] at hxW
      exact ⟨hxL, hxW⟩
    · rintro ⟨hxL, hxW⟩
      have hx : x ∈ pointBox.tubeSpace := by
        obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := mem_tubeSpace_pointBox.1 (hW hxW)
        simp [G, turnMap] at a a' b b' c c'
        exact mem_tubeSpace_pointBox.2
          ⟨⟨a, a'⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      exact ⟨hx, hxL, by rw [hev x hx]; exact hxW⟩

/-- The half turn as a tube. -/
def turnTube : TubeMap pointBox pointBox :=
  ⟨(OrderHom.id, pointBox.tubeSpace, pointBox.tubeSpace.indicator turnMap), isTubeMap_turn⟩

/-- The half turn as a framed picture. -/
def turnPicture : FramedPictureCell.mk pointBox ⟶ FramedPictureCell.mk pointBox :=
  ⟨⟨(turnTube, 1, pointBox.tubeSpace.indicator fun _ (s : unitInterval) => turnFrame s), by
    dsimp only [IsFraming]
    refine ⟨fun x hx t => congrFun (indicator_of_notMem (s := pointBox.tubeSpace) hx _) t, ?_,
      fun x hx => ?_, fun x hx t ht => ?_, fun x hx => ?_⟩
    · refine ContinuousOn.congr
        (f := fun z : SpacePoint pointBox.dim × unitInterval => turnFrame z.2)
        (Continuous.continuousOn ?_) fun z hz =>
          congrFun (indicator_of_mem (s := pointBox.tubeSpace) hz.1 _) z.2
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [turnFrame] <;> fun_prop
    · rw [indicator_of_mem (s := pointBox.tubeSpace) hx, Set.Icc.coe_zero]
      exact (spaceJacobian_turn hx).symm
    · rw [indicator_of_mem (s := pointBox.tubeSpace) hx, turnFrame, Matrix.det_fin_three]
      simp
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    · rw [indicator_of_mem (s := pointBox.tubeSpace) hx]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [turnFrame, rotationMatrix]⟩, rfl⟩

/-- The labelling `1` of the gap of the cell. -/
def oneLabel : (GroupExample.boxes ℤ).obj (op pointBox) :=
  ⟨fun P Q => if P 0 < Q 0 ∧ P 1 < Q 1 then 1 else 0,
    fun P Q ⟨i, hi⟩ => if_neg fun h => by
      fin_cases i
      · exact not_lt.2 hi h.1
      · exact not_lt.2 hi h.2,
    fun i P Q y hP hQ => by
      revert hP hQ y P Q i
      decide⟩

/-- The one gap of the cell. -/
def theGap : pointBox.GapIndex := fun i => ⟨0, by fin_cases i <;> exact Nat.one_pos⟩

/-- The point over the centre of the gap at the middle of the interval. -/
def centreStrand : (Fin 2 → ℝ) × ℝ × (Fin (pointBox.dim + 1) → ℝ) :=
  (0, -2, (TubeMap.origin pointBox.dim).1)

/-- The centre of the gap. -/
theorem gapCentre_pointBox (s : ExtSimplex pointBox.dim) : pointBox.gapCentre theGap s = 0 :=
  funext fun i => by
    change ((4 * (0 : ℕ) - 1 : ℝ) + (4 * (1 : ℕ) - 3)) / 2 = 0
    norm_num

/-- The middle of the interval of heights. -/
theorem slabHeight_pointBox (j : Fin (pointBox.len 2 + 1)) (s : ExtSimplex pointBox.dim) :
    pointBox.slabHeight j s = -2 := by
  obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.2)
  change ((4 * (0 : ℕ) - 3 : ℝ) + (4 * (0 : ℕ) - 1)) / 2 = -2
  norm_num

/-- The only strand of the half turn over the centre is the one through the centre. -/
theorem fibre_turn (j : Fin (pointBox.len 2 + 1)) :
    fibreIn turnTube.sliceMap turnTube.sliceSet
      (pointBox.gapCentre theGap (ExtSimplex.map turnTube.param (TubeMap.origin pointBox.dim)),
        pointBox.slabHeight j (TubeMap.origin pointBox.dim), (TubeMap.origin pointBox.dim).1) =
      {centreStrand} := by
  rw [gapCentre_pointBox, slabHeight_pointBox]
  have hψ : ∀ v, slicePoint v ∈ turnTube.U →
      turnTube.ψ (slicePoint v) = turnMap (slicePoint v) := fun v hv => indicator_of_mem hv _
  have hsp : ∀ (x : Fin 2 → ℝ), (slicePoint (x, -2, (TubeMap.origin pointBox.dim).1)).1 =
      ![x 0, x 1, -2] := fun x => by
    rw [slicePoint_val]
    ext i
    fin_cases i <;> rfl
  have hU : slicePoint centreStrand ∈ turnTube.U := by
    refine mem_tubeSpace_pointBox.2 ?_
    rw [centreStrand, hsp]
    norm_num [show ((![0, 0, -2] : Fin 3 → ℝ) 2) = -2 from rfl]
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hU, ?_⟩, fun v hv => ?_⟩
  · refine Prod.ext (funext fun i => ?_) rfl
    simp only [TubeMap.sliceMap]
    rw [hψ _ hU, turnMap, centreStrand, hsp]
    fin_cases i <;> simp
  · obtain ⟨x, p⟩ := v
    obtain rfl : p = ((-2 : ℝ), (TubeMap.origin pointBox.dim).1) := congrArg Prod.snd hv.2
    have h : (fun i : Fin 2 => turnMap (slicePoint (x, -2, (TubeMap.origin pointBox.dim).1))
        i.castSucc) = 0 := by
      rw [← hψ _ hv.1]
      exact congrArg Prod.fst hv.2
    rw [turnMap, hsp] at h
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i
    · simpa [centreStrand] using congrFun h 0
    · simpa [centreStrand] using congrFun h 1

/-- The half turn has one strand, which is a downward one. -/
theorem flux_turn (j k : Fin (pointBox.len 2 + 1)) :
    TubeMap.strandFlux turnTube j k theGap theGap.lo theGap.hi = 1 ∧
      TubeMap.slabFlux turnTube j k theGap theGap.lo theGap.hi = -1 := by
  have hc : slicePoint centreStrand ∈ pointBox.tubeSpace ∧
      (slicePoint centreStrand).1 = ![0, 0, -2] := by
    have h1 : (slicePoint centreStrand).1 = ![0, 0, -2] := by
      rw [centreStrand, slicePoint_val]
      ext i
      fin_cases i <;> rfl
    exact ⟨mem_tubeSpace_pointBox.2 (by rw [h1]; norm_num
        [show ((![0, 0, -2] : Fin 3 → ℝ) 2) = -2 from rfl]), h1⟩
  have hsign : turnTube.strandSign (slicePoint centreStrand) = -1 := by
    have hd : (turnTube.horizontalJac (slicePoint centreStrand)).det = -1 := by
      rw [TubeMap.horizontalJac, show spaceJacobian turnTube.ψ _ = turnFrame 0 from
        spaceJacobian_turn hc.1, Matrix.det_fin_two]
      simp [turnFrame]
    simp [TubeMap.strandSign, hd]
  have hweight : turnTube.slabWeight theGap.lo theGap.hi k (slicePoint centreStrand) = 1 := by
    rw [TubeMap.slabWeight, Cell.rectWeight, indicator_of_mem, indicator_of_mem, Pi.one_apply,
      Pi.one_apply, mul_one]
    · refine (Cell.mem_nearSlab_iff (k' := k) ?_).2 rfl
      obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.1 k.2)
      change 4 * (0 : ℕ) - (3 : ℝ) ≤ turnTube.ψ _ 2 ∧ turnTube.ψ _ 2 ≤ 4 * (0 : ℕ) - (1 : ℝ)
      rw [show turnTube.ψ (slicePoint centreStrand) = turnMap (slicePoint centreStrand) from
        indicator_of_mem hc.1 _, turnMap, hc.2]
      norm_num [show ((![0, 0, -2] : Fin 3 → ℝ) 2) = -2 from rfl,
        show ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c from fun _ _ _ => rfl]
    · intro i
      rw [show (slicePoint centreStrand).1 i.castSucc = 0 by
        rw [hc.2]; fin_cases i <;> rfl]
      change 4 * (0 : ℕ) - (1 : ℝ) < 0 ∧ (0 : ℝ) < 4 * (1 : ℕ) - 3
      norm_num
  simp only [TubeMap.strandFlux, TubeMap.slabFlux, TubeMap.sliceCount, fibreSum, fibre_turn,
    finsum_mem_singleton, TubeMap.strandWeight, hsign, hweight]
  norm_num

/-- The tube of an operator has upward strands only. -/
theorem strandFlux_tube {J K : Cell} (e : CellOperator J K) (j : Fin (J.len 2 + 1))
    (k : Fin (K.len 2 + 1)) (q : K.GapIndex) (P Q : J.GridPoint) :
    TubeMap.strandFlux e.tube j k q P Q = TubeMap.slabFlux e.tube j k q P Q := by
  refine finsum_mem_congr rfl fun v hv => ?_
  rw [TubeMap.strandWeight, TubeMap.strandSign, TubeMap.horizontalJac,
    show spaceJacobian e.tube.ψ _ = 1 from TubeMap.spaceJacobian_indicator_fst e.tube.isOpen hv.1,
    Matrix.submatrix_one _ (Fin.castSucc_injective 2), Matrix.det_one]
  simp

/-- The flagged values of the integers on framed pictures. -/
abbrev framedFlags : FramedPictureCellᵒᵖ ⥤ Type :=
  FramedPictureCell.incl.op ⋙ Picture.forget.op ⋙ flags ℤ

/-- The unsigned counts on the framed pictures into the cell, natural for operators. -/
def countFamily : BoxCell.toFramed.op ⋙ yoneda.obj (FramedPictureCell.mk pointBox) ⟶
    BoxCell.toFramed.op ⋙ framedFlags where
  app _ := TypeCat.ofHom fun x => Codiscrete.functor (countAt x.1.tube fun _ => oneLabel)
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x => functor_ext_of_codiscrete fun j =>
    countAt_tube_comp g.unop x.1.tube _ j

/-- The values of the flagged category of the integers on framed pictures are not right Kan
extended from the operators. -/
theorem not_isWeakEquivalence_reindex :
    ¬ IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op
      (yoneda.obj (FramedPictureCell.mk pointBox) ⋙ SimplicialObject.const Type)
      (FramedPictureCell.incl.op ⋙ (ribbon ℤ).G)) := by
  intro h
  let K := FramedPictureCell.mk pointBox
  let G := framedFlags ⋙ discrete
  change IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op
    (yoneda.obj K ⋙ discrete) G) at h
  obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk
    (coherentNat.ofNatTrans (Functor.whiskerRight countFamily discrete)))
  induction c with | _ φ
  have hv : ∀ x : K ⟶ K, SSet.yonedaEquiv (φ.1.evalAt (op K) x) =
      Codiscrete.functor (countAt x.1.tube fun _ => oneLabel) := fun x => by
    have h1 := congrArg (SSet.mapπ₀ (coherentNat.evalAt (F := BoxCell.toFramed.op ⋙
      yoneda.obj K ⋙ discrete) (G := BoxCell.toFramed.op ⋙ G)
      (op (show BoxCell from pointBox)) x)) hc
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h1
    have h2 := congrArg (discreteHomEquiv (K := discrete.obj (framedFlags.obj (op K))) (𝟙 _)) h1
    have h3 : (coherentNat.evalAt (op K) x).app (op ⦋0⦌) φ =
        SSet.yonedaEquiv ((CoherentFamily.ofNatTrans
          (Functor.whiskerRight countFamily discrete) _).evalAt
            (op (show BoxCell from pointBox)) x) := by
      exact ((congrArg (fun t => t.app (op ⦋0⦌) φ) (coherentNat.reindex_evalAt BoxCell.toFramed.op
        (yoneda.obj K ⋙ discrete) G (op (show BoxCell from pointBox)) x)).symm).trans h2
    refine (h3.trans (congrArg SSet.yonedaEquiv (CoherentFamily.evalAt_ofNatTrans
      (Functor.whiskerRight countFamily discrete) Δ[0] (op (show BoxCell from pointBox)) x))).trans
        ?_
    rfl
  have hn := congrArg SSet.yonedaEquiv (φ.2.evalAt_map (d := op K) (d' := op K) turnPicture.op
    (hasConstantPaths_discrete _) (𝟙 K))
  have hid : (yoneda.obj K).map turnPicture.op (𝟙 K) = turnPicture := Category.comp_id turnPicture
  replace hn := ((hv turnPicture).symm.trans
    ((congrArg (fun x => SSet.yonedaEquiv (φ.1.evalAt (op K) x)) hid).symm.trans hn)).trans
    (SSet.yonedaEquiv_comp _ _)
  rw [hv (𝟙 K)] at hn
  have hj := congrArg (fun c : framedFlags.obj (op K) =>
    ((c.obj (0 : Fin (pointBox.len 2 + 1))).as).1 theGap.lo theGap.hi) hn
  change ∑ k, ∑ q : pointBox.GapIndex,
      TubeMap.strandFlux turnTube 0 k q theGap.lo theGap.hi • oneLabel.1 q.lo q.hi =
    ∑ k, ∑ q : pointBox.GapIndex, TubeMap.slabFlux turnTube 0 k q theGap.lo theGap.hi •
      (countAt (TubeMap.id pointBox) (fun _ => oneLabel) k).1 q.lo q.hi at hj
  have : Unique pointBox.GapIndex :=
    { default := theGap
      uniq := fun q => funext fun i => Fin.ext (by
        have := (q i).2
        fin_cases i <;> exact Nat.lt_one_iff.1 this) }
  have hdef : (default : pointBox.GapIndex) = theGap := Subsingleton.elim _ _
  have : Unique (Fin (pointBox.len 2 + 1)) :=
    { default := 0
      uniq := fun k => Fin.ext (Nat.lt_one_iff.1 k.2) }
  have hidc : ∀ k, (countAt (TubeMap.id pointBox) (fun _ => oneLabel) k).1 theGap.lo theGap.hi =
      1 := fun k => by
    let e : CellOperator pointBox pointBox := 𝟙 (show BoxCell from pointBox)
    change ∑ l, ∑ q : pointBox.GapIndex,
      TubeMap.strandFlux e.tube k l q theGap.lo theGap.hi • oneLabel.1 q.lo q.hi = 1
    simp only [strandFlux_tube, CellOperator.slabFlux_tube, Fintype.sum_unique, hdef]
    rw [if_pos ⟨Subsingleton.elim _ _, fun i => ⟨le_rfl, le_rfl⟩⟩,
      show oneLabel.1 theGap.lo theGap.hi = 1 from rfl, one_smul]
  simp only [Fintype.sum_unique, hdef, smul_eq_mul, (flux_turn _ _).1, (flux_turn _ _).2, hidc,
    show oneLabel.1 theGap.lo theGap.hi = 1 from rfl] at hj
  norm_num at hj

end FlaggedExample

end HigherFusion
