import Canon.Lemmas.HigherFusion.Ribbon.TubePreimage
import Canon.Lemmas.HigherFusion.Ribbon.Examples.EvenCover
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Signed counts of the strands of a tube in horizontal slices

At a height `z` and a parameter, a tube from `J` to `K` carries a part of the horizontal plane of
`J` to the horizontal plane of `K`.  Where this is a local diffeomorphism over a point `c` of a
gap of `K`, as it is at all heights in the intervals of `J`, the strands over `c` are finitely
many, each with the sign of the horizontal determinant, and their weighted signed count is
locally constant in the point, the height and the parameter.

## Main definitions

* `HigherFusion.slicePoint`: the point of space of a horizontal point, a height and parameters.
* `HigherFusion.TubeMap.sliceCount`: the weighted signed count.

## Main results

* `HigherFusion.TubeMap.evenlyCoverable_sliceMap`
* `HigherFusion.TubeMap.eventually_sliceCount_eq`
-/

open Set Filter Topology HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

variable {l : ℕ}

/-- The vectors of space over the horizontal vectors. -/
def horizontalIncl : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (Fin.lastCases 0 fun i => ContinuousLinearMap.proj i)

/-- The horizontal inclusion keeps the two coordinates. -/
theorem horizontalIncl_castSucc (x : Fin 2 → ℝ) (i : Fin 2) :
    horizontalIncl x i.castSucc = x i := by
  simp [horizontalIncl, -Fin.reduceLast]

/-- Horizontal vectors have no height. -/
theorem horizontalIncl_last (x : Fin 2 → ℝ) : horizontalIncl x (Fin.last 2) = 0 := by
  simp [horizontalIncl, -Fin.reduceLast]

/-- The point of space over a horizontal point, a height and parameters of the simplex. -/
def slicePoint (v : (Fin 2 → ℝ) × ℝ × (Fin (l + 1) → ℝ)) : SpacePoint l :=
  spaceRetract (Fin.snoc v.1 v.2.1, v.2.2)

/-- The point at coordinates of a point of the simplex. -/
theorem slicePoint_val (x : Fin 2 → ℝ) (z : ℝ) (s : ExtSimplex l) :
    slicePoint (x, z, s.1) = (Fin.snoc x z, s) :=
  Prod.ext rfl (retractToSimplex_val s)

/-- A horizontal point at a height is the horizontal vector plus the vertical one. -/
theorem snoc_eq_horizontalIncl (x : Fin 2 → ℝ) (z : ℝ) :
    (Fin.snoc x z : Fin 3 → ℝ) = horizontalIncl x + Pi.single (Fin.last 2) z := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [horizontalIncl_last, -Fin.reduceLast]
  | cast i => simp [horizontalIncl_castSucc, (Fin.castSucc_lt_last i).ne, -Fin.reduceLast]

/-- The inclusion of a slice has the horizontal inclusion as derivative. -/
theorem hasFDerivAt_snoc (x : Fin 2 → ℝ) (z : ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ => (Fin.snoc y z : Fin 3 → ℝ)) horizontalIncl x :=
  (horizontalIncl.hasFDerivAt.add_const (Pi.single (Fin.last 2) z)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => snoc_eq_horizontalIncl y z)

/-- The point over a horizontal point, a height and parameters is continuous in them. -/
theorem continuous_slicePoint : Continuous (slicePoint (l := l)) := by
  refine (continuous_spaceRetract l).comp (((continuous_pi fun i => ?_)).prodMk (by fun_prop))
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    fun_prop
  | cast j =>
    simp only [Fin.snoc_castSucc]
    fun_prop

namespace Cell

variable (J : Cell)

/-- The horizontal point avoids the intervals of the first two directions. -/
def GapFree (c : Fin 2 → ℝ) (s : ExtSimplex J.dim) : Prop :=
  ∀ i : Fin 2, ∀ j, c i < (J.I i.castSucc).a j s ∨ (J.I i.castSucc).b j s < c i

/-- The height lies in the open range of the last direction. -/
def InnerHeight (z : ℝ) (s : ExtSimplex J.dim) : Prop :=
  (J.I 2).a 0 s < z ∧ z < (J.I 2).b (Fin.last _) s

/-- Avoiding the intervals is an open condition. -/
theorem eventually_gapFree {c : Fin 2 → ℝ} {s : ExtSimplex J.dim} (h : J.GapFree c s) :
    ∀ᶠ q in 𝓝 (c, s), J.GapFree q.1 q.2 := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  rcases h i j with hlt | hlt
  · exact (ContinuousAt.eventually_lt (by fun_prop)
      ((Cell.continuous_of_isSmooth ((J.I i.castSucc).smooth_a j)).comp continuous_snd).continuousAt
        hlt).mono fun _ => Or.inl
  · exact (ContinuousAt.eventually_lt
      ((Cell.continuous_of_isSmooth ((J.I i.castSucc).smooth_b j)).comp continuous_snd).continuousAt
        (by fun_prop) hlt).mono fun _ => Or.inr

/-- Being an inner height is an open condition. -/
theorem eventually_innerHeight {z : ℝ} {s : ExtSimplex J.dim} (h : J.InnerHeight z s) :
    ∀ᶠ q in 𝓝 (z, s), J.InnerHeight q.1 q.2 :=
  (ContinuousAt.eventually_lt
      ((Cell.continuous_of_isSmooth ((J.I 2).smooth_a _)).comp continuous_snd).continuousAt
        (by fun_prop) h.1).and
    (ContinuousAt.eventually_lt (by fun_prop)
      ((Cell.continuous_of_isSmooth ((J.I 2).smooth_b _)).comp continuous_snd).continuousAt h.2)

end Cell

namespace TubeMap

variable {J K : Cell} (f : TubeMap J K)

/-- The horizontal block of the derivative of a tube. -/
def horizontalJac (y : SpacePoint J.dim) : Matrix (Fin 2) (Fin 2) ℝ :=
  (spaceJacobian f.ψ y).submatrix Fin.castSucc Fin.castSucc

/-- The set of a tube, read on horizontal points, heights and parameters. -/
def sliceSet : Set ((Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)) :=
  slicePoint ⁻¹' f.U

/-- A tube read on horizontal points, keeping the height and the parameters. -/
def sliceMap (v : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)) :
    (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ) :=
  (fun i => f.ψ (slicePoint v) i.castSucc, v.2)

/-- The sign of a strand crossing a horizontal plane. -/
def strandSign (y : SpacePoint J.dim) : ℤ :=
  (SignType.sign (f.horizontalJac y).det : ℤ)

/-- The signed count, with the weight `W`, of the strands over the horizontal point `c` at a
height and parameters. -/
def sliceCount (W : SpacePoint J.dim → ℤ)
    (y : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)) : ℤ :=
  fibreSum f.sliceMap f.sliceSet
    (fun v => f.strandSign (slicePoint v) * W (slicePoint v)) y

/-- The derivative of the slices of a tube is continuous on its set. -/
theorem continuousOn_spaceJacobian : ContinuousOn (spaceJacobian f.ψ) f.U := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    (((continuous_apply i).comp
        (continuous_eval_const (Pi.single j 1 : Fin 3 → ℝ))).comp_continuousOn
      f.continuousOn_toLin_spaceJacobian).congr fun x hx => ?_
  simp [Matrix.toLin'_apply]

/-- The set of a tube read on slices is open. -/
theorem isOpen_sliceSet : IsOpen f.sliceSet :=
  f.isOpen.preimage continuous_slicePoint

/-- A tube read on slices is smooth. -/
theorem contDiffOn_sliceMap : ContDiffOn ℝ ∞ f.sliceMap f.sliceSet := by
  have hsn : ContDiff ℝ ∞ fun v : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ) =>
      ((Fin.snoc v.1 v.2.1, v.2.2) : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)) := by
    refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (contDiff_snd.comp contDiff_snd)
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      fun_prop
    | cast j =>
      simp only [Fin.snoc_castSucc]
      fun_prop
  exact (contDiffOn_pi.2 fun i : Fin 2 => (contDiff_apply ℝ ℝ i.castSucc).comp_contDiffOn
    (f.smooth.comp hsn.contDiffOn fun v hv => hv)).prodMk contDiff_snd.contDiffOn

/-- The horizontal points of a slice in the set of a tube form an open set. -/
theorem isOpen_slice (p : ℝ × (Fin (J.dim + 1) → ℝ)) :
    IsOpen {x | slicePoint (x, p) ∈ f.U} :=
  f.isOpen.preimage (continuous_slicePoint.comp (continuous_id.prodMk continuous_const))

/-- The derivative of a tube along a slice. -/
theorem hasFDerivAt_slice {x : Fin 2 → ℝ} {p : ℝ × (Fin (J.dim + 1) → ℝ)}
    (hx : slicePoint (x, p) ∈ f.U) :
    HasFDerivAt (fun y => f.ψ (slicePoint (y, p)))
      ((LinearMap.toContinuousLinearMap
        (Matrix.toLin' (spaceJacobian f.ψ (slicePoint (x, p))))).comp horizontalIncl) x := by
  have h := (f.differentiableAt_slice hx).hasFDerivAt
  have e : LinearMap.toContinuousLinearMap (Matrix.toLin' (spaceJacobian f.ψ (slicePoint (x, p)))) =
      fderiv ℝ (fun y => f.ψ (y, (slicePoint (x, p)).2)) (slicePoint (x, p)).1 := by
    ext v
    simp [spaceJacobian]
  rw [e]
  exact h.comp x (hasFDerivAt_snoc x p.1)

/-- The horizontal part of the derivative along a slice is the horizontal block. -/
theorem toLin'_horizontalIncl (y : SpacePoint J.dim) (w : Fin 2 → ℝ) (i : Fin 2) :
    Matrix.toLin' (spaceJacobian f.ψ y) (horizontalIncl w) i.castSucc =
      (f.horizontalJac y *ᵥ w) i := by
  simp [Matrix.mulVec, dotProduct, horizontalJac, Fin.sum_univ_castSucc, horizontalIncl_last,
    horizontalIncl_castSucc, -Fin.reduceLast]

/-- A tube read on slices is a local homeomorphism where its horizontal block is invertible. -/
theorem exists_openPartialHomeomorph_sliceMap {v : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)}
    (hv : v ∈ f.sliceSet) (hdet : (f.horizontalJac (slicePoint v)).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph ((Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ))
        ((Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)),
      v ∈ e.source ∧ EqOn f.sliceMap e e.source := by
  have hG : HasStrictFDerivAt f.sliceMap (fderiv ℝ f.sliceMap v) v :=
    (f.contDiffOn_sliceMap.contDiffAt (f.isOpen_sliceSet.mem_nhds hv)).hasStrictFDerivAt
      (by simp)
  set L := fderiv ℝ f.sliceMap v
  have hsnd : ∀ w, (L w).2 = w.2 := by
    intro w
    exact congrArg (fun T : ((Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)) →L[ℝ] _ => T w)
      (hG.hasFDerivAt.snd.unique hasFDerivAt_snd)
  have hfst : ∀ a : Fin 2 → ℝ, (L (a, 0)).1 = f.horizontalJac (slicePoint v) *ᵥ a := by
    intro a
    have hinl : HasFDerivAt (fun y : Fin 2 → ℝ => (y, v.2))
        (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) (ℝ × (Fin (J.dim + 1) → ℝ))) v.1 :=
      (hasFDerivAt_id v.1).prodMk (hasFDerivAt_const v.2 v.1)
    have h1 := (hG.hasFDerivAt.fst.comp v.1 hinl)
    have h2 := hasFDerivAt_pi.2 fun i : Fin 2 =>
      (hasFDerivAt_apply i.castSucc _).comp v.1 (f.hasFDerivAt_slice (x := v.1) (p := v.2) hv)
    refine funext fun i => ?_
    have h3 := congrArg (fun T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) => T a i) (h1.unique h2)
    exact h3.trans (toLin'_horizontalIncl f _ a i)
  have hinj : Function.Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h2 : w.2 = 0 := (hsnd w).symm.trans (congrArg Prod.snd hw)
    have h1 : f.horizontalJac (slicePoint v) *ᵥ w.1 = 0 := by
      rw [← hfst, ← h2]
      exact congrArg Prod.fst hw
    exact Prod.ext (Matrix.eq_zero_of_mulVec_eq_zero hdet h1) h2
  let Le := (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  have hLe : (Le : ((Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)) →L[ℝ] _) = L :=
    ContinuousLinearMap.ext fun _ => rfl
  have hG' : HasStrictFDerivAt f.sliceMap (Le : _ →L[ℝ] _) v := by rwa [hLe]
  exact ⟨hG'.toOpenPartialHomeomorph f.sliceMap, hG'.mem_toOpenPartialHomeomorph_source,
    fun w _ => by rw [hG'.toOpenPartialHomeomorph_coe]⟩

/-- Near a point in a gap of `K`, at an inner height of `J`, a tube read on slices is proper. -/
theorem exists_compact_sliceMap {c : Fin 2 → ℝ} {z : ℝ} {s : ExtSimplex J.dim}
    (hc : K.GapFree c (ExtSimplex.map f.param s)) (hz : J.InnerHeight z s) :
    ∃ C W, IsCompact C ∧ C ⊆ f.sliceSet ∧ W ∈ 𝓝 (c, z, s.1) ∧
      f.sliceSet ∩ f.sliceMap ⁻¹' W ⊆ C := by
  classical
  let par : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ) → ExtSimplex J.dim :=
    fun w => retractToSimplex w.2.2
  have hpar : Continuous par :=
    Continuous.subtype_mk ((contDiff_retractToSimplex J.dim).continuous.comp (by fun_prop)) _
  have hpar0 : par (c, z, s.1) = s := retractToSimplex_val s
  let img : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ) → (Fin 2 → ℝ) × ExtSimplex K.dim :=
    fun w => (w.1, ExtSimplex.map f.param (par w))
  have himg : Continuous img :=
    continuous_fst.prodMk ((ExtSimplex.continuous_map f.param).comp hpar)
  have hev : ∀ᶠ w in 𝓝 (c, z, s.1), K.GapFree (img w).1 (img w).2 ∧
      J.InnerHeight w.2.1 (par w) := by
    refine (himg.continuousAt.eventually (p := fun q => K.GapFree q.1 q.2) ?_).and
      (Tendsto.eventually (f := fun w => (w.2.1, par w))
        (p := fun q => J.InnerHeight q.1 q.2) ?_ (J.eventually_innerHeight hz))
    · change ∀ᶠ q in 𝓝 (c, ExtSimplex.map f.param (par (c, z, s.1))), _
      rw [hpar0]
      exact K.eventually_gapFree hc
    · have : Continuous fun w => ((w.2.1, par w) : ℝ × ExtSimplex J.dim) :=
        Continuous.prodMk (by fun_prop) hpar
      have h := this.tendsto (c, z, s.1)
      rwa [hpar0] at h
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  set W := Metric.closedBall ((c, z, s.1) : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)) r with hW
  have hWc : IsCompact W := isCompact_closedBall _ _
  -- horizontal bounds
  let lo : Fin 2 → (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ) → ℝ :=
    fun i w => (J.I i.castSucc).b 0 (par w)
  let hi : Fin 2 → (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ) → ℝ :=
    fun i w => (J.I i.castSucc).a (Fin.last _) (par w)
  have hlo : ∀ i, Continuous (lo i) := fun i =>
    (Cell.continuous_of_isSmooth ((J.I i.castSucc).smooth_b _)).comp hpar
  have hhi : ∀ i, Continuous (hi i) := fun i =>
    (Cell.continuous_of_isSmooth ((J.I i.castSucc).smooth_a _)).comp hpar
  choose m hm using fun i => hWc.bddBelow_image (hlo i).continuousOn
  choose M hM using fun i => hWc.bddAbove_image (hhi i).continuousOn
  let R : Set ((Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)) :=
    {v | (v.1 ∈ Set.pi univ fun i => Icc (m i) (M i)) ∧ (c, v.2) ∈ W ∧
      ∀ i, lo i (c, v.2) ≤ v.1 i ∧ v.1 i ≤ hi i (c, v.2)}
  have hRc : IsCompact R := by
    refine ((isCompact_univ_pi fun i => isCompact_Icc).prod
      (hWc.image continuous_snd)).of_isClosed_subset ?_ fun v hv => ⟨hv.1, (c, v.2), hv.2.1, rfl⟩
    have hv2 : Continuous fun v : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ) => (c, v.2) :=
      continuous_const.prodMk continuous_snd
    simp only [R, ofPred_and, ofPred_forall]
    exact ((isClosed_set_pi fun i _ => isClosed_Icc).preimage continuous_fst).inter
      ((Metric.isClosed_closedBall.preimage hv2).inter (isClosed_iInter fun i =>
        (isClosed_le ((hlo i).comp hv2) (by fun_prop)).inter
          (isClosed_le (by fun_prop) ((hhi i).comp hv2))))
  have hLbox : slicePoint '' R ⊆ boxFamily J.I := by
    rintro _ ⟨v, ⟨-, hvW, hb⟩, rfl⟩ i
    induction i using Fin.lastCases with
    | last =>
      have := (hrsub hvW).2
      simp only [slicePoint, spaceRetract, Fin.snoc_last]
      exact this
    | cast i =>
      simp only [slicePoint, spaceRetract, Fin.snoc_castSucc]
      exact ⟨((J.I i.castSucc).lt 0 _).trans_le (hb i).1,
        (hb i).2.trans_lt ((J.I i.castSucc).lt _ _)⟩
  obtain ⟨L', hL', hL'c, hf'⟩ := f.bounded _ hLbox (hRc.image continuous_slicePoint)
  let Wk : Set (SpacePoint K.dim) :=
    L' ∩ {y | ((fun i : Fin 2 => y.1 i.castSucc), y.2) ∈ img '' W}
  have hWkc : IsCompact Wk := hL'c.inter_right ((hWc.image himg).isClosed.preimage (by fun_prop))
  have hWk : Wk ⊆ K.tubeSpace := by
    rintro y ⟨hyL, w, hw, he⟩
    have hg := (hrsub hw).1
    rw [he] at hg
    exact ⟨hL' hyL,
      fun ⟨j, hj⟩ => (hg 0 j).elim (fun h => not_le.2 h hj.1) fun h => not_le.2 h hj.2,
      fun ⟨j, hj⟩ => (hg 1 j).elim (fun h => not_le.2 h hj.1) fun h => not_le.2 h hj.2⟩
  have hPc := f.proper _ hLbox (hRc.image continuous_slicePoint) Wk hWk hWkc
  refine ⟨R ∩ slicePoint ⁻¹' {x ∈ f.U | x ∈ slicePoint '' R ∧
      (f.ψ x, ExtSimplex.map f.param x.2) ∈ Wk}, W,
    hRc.inter_right (hPc.isClosed.preimage continuous_slicePoint), fun v hv => hv.2.1,
    Metric.closedBall_mem_nhds _ hr, fun v ⟨hvU, hvW⟩ => ?_⟩
  have hvc : (c, v.2) ∈ W := by
    have h : dist (f.sliceMap v) (c, z, s.1) ≤ r := hvW
    rw [Prod.dist_eq] at h
    change max (dist c c) (dist v.2 (z, s.1)) ≤ r
    exact max_le (by simpa using hr.le) ((le_max_right _ _).trans h)
  have hb : ∀ i, lo i (c, v.2) ≤ v.1 i ∧ v.1 i ≤ hi i (c, v.2) := fun i => by
    have hbox := (f.subset hvU).1 i.castSucc
    simp only [slicePoint, spaceRetract, Fin.snoc_castSucc] at hbox
    have hns : ¬ J.InSlab i.castSucc (slicePoint v) := by
      fin_cases i
      · exact (f.subset hvU).2.1
      · exact (f.subset hvU).2.2
    simp only [Cell.InSlab, slicePoint, spaceRetract, Fin.snoc_castSucc, not_exists, not_and,
      not_le] at hns
    exact ⟨(hns 0 hbox.1.le).le, not_lt.1 fun h => (hns (Fin.last _) h.le).not_gt hbox.2⟩
  have hvR : v ∈ R := ⟨fun i _ => ⟨(hm i ⟨_, hvc, rfl⟩).trans (hb i).1,
    (hb i).2.trans (hM i ⟨_, hvc, rfl⟩)⟩, hvc, hb⟩
  exact ⟨hvR, hvU, ⟨v, hvR, rfl⟩, hf' _ hvU ⟨v, hvR, rfl⟩, f.sliceMap v, hvW, rfl⟩

/-- Over a point in a gap of `K` at an inner height a tube read on slices is evenly covered, if
the strands there cross the plane. -/
theorem evenlyCoverable_sliceMap {c : Fin 2 → ℝ} {z : ℝ} {s : ExtSimplex J.dim}
    (hc : K.GapFree c (ExtSimplex.map f.param s)) (hz : J.InnerHeight z s)
    (hreg : ∀ v ∈ fibreIn f.sliceMap f.sliceSet (c, z, s.1),
      (f.horizontalJac (slicePoint v)).det ≠ 0) :
    EvenlyCoverable f.sliceMap f.sliceSet (c, z, s.1) :=
  ⟨fun v hv he => f.exists_openPartialHomeomorph_sliceMap hv (hreg v ⟨hv, he⟩),
    f.exists_compact_sliceMap hc hz⟩

/-- Where the weight is locally constant the weighted count is locally constant. -/
theorem eventually_sliceCount_eq {c : Fin 2 → ℝ} {z : ℝ} {s : ExtSimplex J.dim}
    (hc : K.GapFree c (ExtSimplex.map f.param s)) (hz : J.InnerHeight z s)
    (hreg : ∀ v ∈ fibreIn f.sliceMap f.sliceSet (c, z, s.1),
      (f.horizontalJac (slicePoint v)).det ≠ 0)
    {W : SpacePoint J.dim → ℤ} (hW : ∀ v ∈ fibreIn f.sliceMap f.sliceSet (c, z, s.1),
      W =ᶠ[𝓝 (slicePoint v)] fun _ => W (slicePoint v)) :
    ∀ᶠ y in 𝓝 (c, z, s.1), f.sliceCount W y = f.sliceCount W (c, z, s.1) := by
  refine eventually_fibreSum_eq f.isOpen_sliceSet f.contDiffOn_sliceMap.continuousOn
    (f.evenlyCoverable_sliceMap hc hz hreg) fun v hv => ?_
  have hdet : ∀ᶠ w in 𝓝 v, f.strandSign (slicePoint w) = f.strandSign (slicePoint v) := by
    have hcont : ContinuousAt (fun w => (f.horizontalJac (slicePoint w)).det) v := by
      refine ContinuousAt.comp (g := fun y => (f.horizontalJac y).det) ?_
        continuous_slicePoint.continuousAt
      refine (Continuous.continuousAt (by fun_prop :
        Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ =>
          (A.submatrix Fin.castSucc Fin.castSucc : Matrix (Fin 2) (Fin 2) ℝ).det)).comp ?_
      exact (f.continuousOn_spaceJacobian.continuousAt (f.isOpen.mem_nhds hv.1))
    rcases (hreg v hv).lt_or_gt with h | h
    · exact (hcont.eventually_lt continuousAt_const h).mono fun w hw => by
        simp [strandSign, sign_neg hw, sign_neg h]
    · exact (continuousAt_const.eventually_lt hcont h).mono fun w hw => by
        simp [strandSign, sign_pos hw, sign_pos h]
  filter_upwards [hdet, (continuous_slicePoint.continuousAt (x := v)).eventually (hW _ hv)]
    with w h1 h2
  exact congrArg₂ (· * ·) h1 h2

/-- At a height in an interval of `J` the strands cross the plane. -/
theorem det_horizontalJac_ne_zero {y : SpacePoint J.dim} (hy : y ∈ f.U) (hs : J.InSlab 2 y) :
    (f.horizontalJac y).det ≠ 0 := by
  obtain ⟨-, -, hsur⟩ := f.cut y hy hs
  have : Function.Surjective (f.horizontalJac y).mulVec := fun w => by
    obtain ⟨v, hv, h0, h1⟩ := hsur (Fin.snoc w 0)
    have hv' : horizontalIncl (fun i => v i.castSucc) = v := by
      ext i
      induction i using Fin.lastCases with
      | last => exact (horizontalIncl_last _).trans hv.symm
      | cast i => exact horizontalIncl_castSucc _ _
    refine ⟨fun i => v i.castSucc, funext fun i => ?_⟩
    rw [← f.toLin'_horizontalIncl, hv', Matrix.toLin'_apply]
    fin_cases i
    · exact h0.trans (Fin.snoc_castSucc (α := fun _ => ℝ) 0 w 0)
    · exact h1.trans (Fin.snoc_castSucc (α := fun _ => ℝ) 0 w 1)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1 this)).ne_zero

/-- At a height in an interval of `J` the height of a tube is constant near a point of the
slice. -/
theorem eventually_height_eq {x : Fin 2 → ℝ} {p : ℝ × (Fin (J.dim + 1) → ℝ)}
    (hx : slicePoint (x, p) ∈ f.U) (hs : J.InSlab 2 (slicePoint (x, p))) :
    ∀ᶠ y in 𝓝 x, f.ψ (slicePoint (y, p)) 2 = f.ψ (slicePoint (x, p)) 2 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((f.isOpen_slice p).mem_nhds hx)
  refine mem_of_superset (Metric.ball_mem_nhds x hε) fun y hy => ?_
  have hd : ∀ w ∈ Metric.ball x ε, HasFDerivWithinAt (fun y => f.ψ (slicePoint (y, p)) 2)
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (Metric.ball x ε) w := fun w hw => by
    have hsw : J.InSlab 2 (slicePoint (w, p)) := by
      obtain ⟨j, hj⟩ := hs
      refine ⟨j, ?_⟩
      simp only [slicePoint, spaceRetract, show (2 : Fin 3) = Fin.last 2 from rfl,
        Fin.snoc_last] at hj ⊢
      exact hj
    have h := (hasFDerivAt_apply (2 : Fin 3) _).comp w (f.hasFDerivAt_slice (hball hw))
    refine h.hasFDerivWithinAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun a => ?_
    simpa using (f.cut _ (hball hw) hsw).2.1 (horizontalIncl a) (horizontalIncl_last a)
  have := (convex_ball x ε).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (fun _ _ => by simp : ∀ w ∈ Metric.ball x ε, ‖(0 : (Fin 2 → ℝ) →L[ℝ] ℝ)‖ ≤ (0 : ℝ))
    (Metric.mem_ball_self hε) hy
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using this))

end TubeMap

end HigherFusion
