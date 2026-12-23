import Canon.Lemmas.HigherFusion.Ribbon.FramedFamily

/-!
# Replacing the collars of a family of curves by moving points

A family of curves in the box that is vertical near both faces, with horizontal framing there, is
continued below and above by the graphs of moving points.  When these move to the middle line and
their framings to `(0, -1)`, the result is a family in the box with standard faces, so it is
presented by framed tangles.  This straightens arbitrary end configurations.

## Main definitions

* `HigherFusion.Ribbon.EndMoves m`: points that move with the height and the parameter.
* `HigherFusion.Ribbon.EndMoves.graphSet`: their graphs.
* `HigherFusion.Ribbon.collared`: the family with the new collars.

## Main results

* `HigherFusion.Ribbon.IsCollared.isBoxFamily`, `HigherFusion.Ribbon.IsCollared.isFibreField`,
  `HigherFusion.Ribbon.IsCollared.isFramingField`.
-/

open Set Filter Topology Function Module
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

/-- Moving points of the square with horizontal framing vectors and speeds, functions of the height
and the parameter. -/
structure EndMoves (m : ℕ) where
  /-- The points. -/
  point : Fin m → ℝ × ℝ → ℝ × ℝ
  /-- The framing vectors. -/
  frame : Fin m → ℝ × ℝ → ℝ × ℝ
  /-- The speeds, positive for upward strands. -/
  speed : Fin m → ℝ → ℝ
  point_contDiff : ∀ i, ContDiff ℝ ∞ (point i)
  frame_continuous : ∀ i, Continuous (frame i)
  speed_continuous : ∀ i, Continuous (speed i)
  frame_ne : ∀ i q, frame i q ≠ 0
  speed_ne : ∀ i u, speed i u ≠ 0
  point_injective : ∀ q, Injective fun i => point i q
  point_mem : ∀ i q, (point i q).1 ∈ Ioo (0 : ℝ) 1 ∧ (point i q).2 ∈ Ioo (-1 : ℝ) 1

namespace EndMoves

variable {m : ℕ} (Γ : EndMoves m)

/-- The point of the graph of the `i`-th moving point at a height and a parameter. -/
def lift (i : Fin m) (q : ℝ × ℝ) : EuclideanThree × ℝ :=
  (toBox.symm ((Γ.point i q).1, (Γ.point i q).2, q.1), q.2)

/-- The graphs of the moving points over a set of heights. -/
def graphSet (J : Set ℝ) : Set (EuclideanThree × ℝ) :=
  {y | height y.1 ∈ J ∧ ∃ i, y = Γ.lift i (height y.1, y.2)}

/-- The velocity of the graph of a moving point, times its speed. -/
def velocity (i : Fin m) (q : ℝ × ℝ) : EuclideanThree :=
  Γ.speed i q.2 • toBox.symm ((fderiv ℝ (Γ.point i) q (1, 0)).1,
    (fderiv ℝ (Γ.point i) q (1, 0)).2, 1)

/-- The horizontal framing vector of a moving point. -/
def normalVector (i : Fin m) (q : ℝ × ℝ) : EuclideanThree :=
  toBox.symm ((Γ.frame i q).1, (Γ.frame i q).2, 0)

open Classical in
/-- The field on the graphs that takes the given values along the moving points. -/
def field (f : Fin m → ℝ × ℝ → EuclideanThree) (y : EuclideanThree × ℝ) : EuclideanThree :=
  ∑ i, if y = Γ.lift i (height y.1, y.2) then f i (height y.1, y.2) else 0

/-- The height of a lifted point. -/
theorem height_lift (i : Fin m) (q : ℝ × ℝ) : height (Γ.lift i q).1 = q.1 := by
  simp [lift, ← toBox_snd_snd]

/-- Lifting is smooth. -/
theorem contDiff_lift (i : Fin m) : ContDiff ℝ ∞ (Γ.lift i) :=
  (toBox.symm.contDiff.comp ((contDiff_fst.comp (Γ.point_contDiff i)).prodMk
    ((contDiff_snd.comp (Γ.point_contDiff i)).prodMk contDiff_fst))).prodMk contDiff_snd

/-- Different moving points have different lifts. -/
theorem lift_injective {i j : Fin m} {q : ℝ × ℝ} (h : Γ.lift i q = Γ.lift j q) : i = j := by
  have h1 : toBox.symm ((Γ.point i q).1, (Γ.point i q).2, q.1) =
      toBox.symm ((Γ.point j q).1, (Γ.point j q).2, q.1) := congrArg Prod.fst h
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (toBox.symm.injective h1)
  exact Γ.point_injective q (Prod.ext e1 (congrArg Prod.fst e2))

/-- A point of the graph of `i` has index `i`. -/
theorem field_lift (f : Fin m → ℝ × ℝ → EuclideanThree) (i : Fin m) (q : ℝ × ℝ) :
    Γ.field f (Γ.lift i q) = f i q := by
  classical
  have hq : (height (Γ.lift i q).1, (Γ.lift i q).2) = q := by rw [height_lift]; rfl
  rw [field, hq, Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (Γ.lift_injective h).symm)
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]

/-- Near a point of the graph of `i` the graphs are that of `i`. -/
theorem eventually_index {y : EuclideanThree × ℝ} {i : Fin m}
    (hy : y = Γ.lift i (height y.1, y.2)) :
    ∀ᶠ z in 𝓝 y, ∀ j, z = Γ.lift j (height z.1, z.2) → j = i := by
  refine eventually_all.2 fun j => ?_
  by_cases hj : j = i
  · exact .of_forall fun _ _ => hj
  have hc : Continuous fun z : EuclideanThree × ℝ => Γ.lift j (height z.1, z.2) :=
    (Γ.contDiff_lift j).continuous.comp
      ((height.continuous.comp continuous_fst).prodMk continuous_snd)
  filter_upwards [(isClosed_eq continuous_id hc).isOpen_compl.mem_nhds
    (fun h => hj (Γ.lift_injective (hy.symm.trans h)).symm)] with z hz h
  exact absurd h hz

/-- Near a point of the graphs they are the zeros of the difference to one moving point. -/
theorem exists_localEquation {J : Set ℝ} (hJ : IsOpen J) {y : EuclideanThree × ℝ}
    (hy : y ∈ Γ.graphSet J) :
    ∃ (i : Fin m) (F : EuclideanThree × ℝ → Fin 2 → ℝ), y = Γ.lift i (height y.1, y.2) ∧
      HigherBord.IsLocalEquation (Γ.graphSet J) y F ∧
      ∀ e, fderiv ℝ F y e = 0 ↔ (e.1 0, e.1 1) =
        fderiv ℝ (Γ.point i) (height y.1, y.2) (height e.1, e.2) := by
  obtain ⟨hJy, i, hi⟩ := hy
  let P : EuclideanThree × ℝ →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).comp
      (ContinuousLinearMap.fst ℝ EuclideanThree ℝ)
  let H : EuclideanThree × ℝ →L[ℝ] ℝ × ℝ :=
    (height.comp (ContinuousLinearMap.fst ℝ EuclideanThree ℝ)).prod
      (ContinuousLinearMap.snd ℝ EuclideanThree ℝ)
  let e2 : ℝ × ℝ →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.pi
    ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]
  have he2 : ∀ q, e2 q = 0 ↔ q = 0 := fun q => by
    simp [e2, funext_iff, Fin.forall_fin_two, Prod.ext_iff]
  let F : EuclideanThree × ℝ → Fin 2 → ℝ := fun z => e2 (P z - Γ.point i (H z))
  have hd : HasFDerivAt F (e2.comp (P - (fderiv ℝ (Γ.point i) (H y)).comp H)) y :=
    e2.hasFDerivAt.comp y (P.hasFDerivAt.sub
      (((Γ.point_contDiff i).differentiable (by simp) _).hasFDerivAt.comp y H.hasFDerivAt))
  have hzero : ∀ z, F z = 0 ↔ z = Γ.lift i (height z.1, z.2) := fun z => by
    rw [he2, sub_eq_zero]
    constructor
    · intro h
      refine Prod.ext ?_ rfl
      apply toBox.injective
      rw [lift, toBox.apply_symm_apply]
      exact Prod.ext (congrArg Prod.fst h :) (Prod.ext (congrArg Prod.snd h :) rfl)
    · intro h
      have h1 := congrArg (fun p => toBox p.1) h
      simp only [lift, toBox.apply_symm_apply] at h1
      exact Prod.ext (congrArg Prod.fst h1 :) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1 :)
  have hFs : ContDiff ℝ ∞ F :=
    e2.contDiff.comp (P.contDiff.sub ((Γ.point_contDiff i).comp H.contDiff))
  refine ⟨i, F, hi, ⟨hFs, fun w => ?_, ?_⟩, fun e => ?_⟩
  · refine ⟨(toBox.symm (w 0, w 1, 0), 0), ?_⟩
    rw [hd.fderiv]
    have hH : H (toBox.symm (w 0, w 1, 0), 0) = 0 := by
      simp [H, ← toBox_snd_snd, Prod.ext_iff]
    show e2 (P _ - fderiv ℝ (Γ.point i) (H y) (H _)) = w
    rw [hH, map_zero, sub_zero]
    refine funext fun j => ?_
    fin_cases j <;> simp [e2, P, toBox]
  · obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 (Γ.eventually_index hi)
    refine ⟨V ∩ (fun z : EuclideanThree × ℝ => height z.1) ⁻¹' J,
      hVo.inter (hJ.preimage (height.continuous.comp continuous_fst)), ⟨hyV, hJy⟩, ?_⟩
    ext z
    constructor
    · rintro ⟨⟨-, j, hj⟩, hzV, hzJ⟩
      exact ⟨(hzero z).2 (hV z hzV j hj ▸ hj), hzV, hzJ⟩
    · rintro ⟨hz, hzV, hzJ⟩
      exact ⟨⟨hzJ, i, (hzero z).1 hz⟩, hzV, hzJ⟩
  · rw [hd.fderiv]
    show e2 (P e - fderiv ℝ (Γ.point i) (H y) (H e)) = 0 ↔ _
    rw [he2, sub_eq_zero]
    rfl

/-- The graphs submerse onto heights and parameters. -/
theorem isSubmersiveOnAt {J : Set ℝ} (hJ : IsOpen J) {y : EuclideanThree × ℝ}
    (hy : y ∈ Γ.graphSet J) :
    HigherBord.IsSubmersiveOnAt 2 (Γ.graphSet J) (levelProj height).toLinearMap ⊤ y := by
  obtain ⟨i, F, -, hF, hker⟩ := Γ.exists_localEquation hJ hy
  refine ⟨hy, 2, F, by simp [finrank_prod, finrank_euclideanSpace], hF, fun _ _ => trivial,
    fun w _ => ?_⟩
  set d := fderiv ℝ (Γ.point i) (height y.1, y.2) w
  refine ⟨(toBox.symm (d.1, d.2, w.1), w.2), (hker _).2 ?_, ?_⟩
  · simp [← toBox_snd_snd, d]
    simp [toBox]
  · simp [levelProj, ← toBox_snd_snd]

/-- The velocity is tangent to the graphs. -/
theorem isTangent_velocity {J : Set ℝ} (hJ : IsOpen J) {y : EuclideanThree × ℝ}
    (hy : y ∈ Γ.graphSet J) :
    HigherBord.IsTangent (Γ.graphSet J) y (Γ.field Γ.velocity y, 0) := by
  obtain ⟨i, F, hi, hF, hker⟩ := Γ.exists_localEquation hJ hy
  intro c G hG
  refine LinearMap.mem_ker.1 ((hF.ker_fderiv_eq hG hy).le (LinearMap.mem_ker.2 ((hker _).2 ?_)))
  have hf : Γ.field Γ.velocity y = Γ.velocity i (height y.1, y.2) := by
    conv_lhs => rw [hi]
    exact Γ.field_lift _ i _
  have hh : height (Γ.velocity i (height y.1, y.2)) = Γ.speed i y.2 := by
    simp [velocity, ← toBox_snd_snd]
  show _ = fderiv ℝ (Γ.point i) _ (height (Γ.field Γ.velocity y), 0)
  rw [hf, hh, show ((Γ.speed i y.2, 0) : ℝ × ℝ) = Γ.speed i y.2 • (1, 0) by simp, map_smul]
  simp [velocity, toBox, Prod.ext_iff]

/-- A field given along the moving points is continuous on the graphs. -/
theorem continuousOn_field {f : Fin m → ℝ × ℝ → EuclideanThree} (hf : ∀ i, Continuous (f i))
    (J : Set ℝ) : ContinuousOn (Γ.field f) (Γ.graphSet J) := by
  rintro y ⟨-, i, hi⟩
  have hev : ∀ᶠ z in 𝓝[Γ.graphSet J] y, Γ.field f z = f i (height z.1, z.2) := by
    filter_upwards [nhdsWithin_le_nhds (Γ.eventually_index hi), self_mem_nhdsWithin]
      with z hz ⟨_, j, hj⟩
    obtain rfl := hz j hj
    conv_lhs => rw [hj]
    exact Γ.field_lift f j _
  refine ((hf i).comp ((height.continuous.comp continuous_fst).prodMk
    continuous_snd)).continuousWithinAt.congr_of_eventuallyEq hev ?_
  conv_lhs => rw [hi]
  exact Γ.field_lift f i _

/-- The graphs over closed bounded heights and parameters are compact. -/
theorem isCompact_graphSet {J : Set ℝ} {a b p q : ℝ} (hJ : Icc a b ⊆ J) :
    IsCompact (Γ.graphSet J ∩ (height ⁻¹' Icc a b) ×ˢ Icc p q) := by
  have h : Γ.graphSet J ∩ (height ⁻¹' Icc a b) ×ˢ Icc p q =
      ⋃ i, Γ.lift i '' (Icc a b ×ˢ Icc p q) := by
    ext y
    constructor
    · rintro ⟨⟨-, i, hi⟩, hh, hu⟩
      exact mem_iUnion.2 ⟨i, (height y.1, y.2), ⟨hh, hu⟩, hi.symm⟩
    · intro hy
      obtain ⟨i, ⟨w, u⟩, ⟨hw, hu⟩, rfl⟩ := mem_iUnion.1 hy
      exact ⟨⟨by rw [height_lift]; exact hJ hw, i, by rw [height_lift]; rfl⟩,
        show height _ ∈ Icc a b by rwa [height_lift], hu⟩
  rw [h]
  exact isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image
    (Γ.contDiff_lift i).continuous

/-- A horizontal framing vector is no multiple of the velocity. -/
theorem normalVector_ne (i : Fin m) (q : ℝ × ℝ) (t : ℝ) :
    Γ.normalVector i q ≠ t • Γ.velocity i q := by
  intro h
  have h3 := congrArg height h
  simp [normalVector, velocity, ← toBox_snd_snd] at h3
  obtain rfl : t = 0 := h3.resolve_right (Γ.speed_ne i q.2)
  refine Γ.frame_ne i q ?_
  have h1 := congrArg toBox h
  simp [normalVector] at h1
  exact Prod.ext h1.1 h1.2

end EndMoves

variable {M : Set (EuclideanThree × ℝ)} {v ν : EuclideanThree × ℝ → EuclideanThree} {m n : ℕ}
  {Γ₀ : EndMoves m} {Γ₁ : EndMoves n}

/-- The family with its collars replaced by graphs. -/
def collared (M : Set (EuclideanThree × ℝ)) (Γ₀ : EndMoves m) (Γ₁ : EndMoves n) :
    Set (EuclideanThree × ℝ) :=
  M ∩ {y | height y.1 ∈ Ioo (1 / 9 : ℝ) (8 / 9)} ∪
    (Γ₀.graphSet (Ioo (-1) (1 / 4)) ∪ Γ₁.graphSet (Ioo (3 / 4) 2))

/-- A field of the family continued by fields of the graphs. -/
def collaredField (Γ₀ : EndMoves m) (Γ₁ : EndMoves n)
    (w : EuclideanThree × ℝ → EuclideanThree) (f₀ : Fin m → ℝ × ℝ → EuclideanThree)
    (f₁ : Fin n → ℝ × ℝ → EuclideanThree) (y : EuclideanThree × ℝ) : EuclideanThree :=
  if height y.1 ≤ 1 / 6 then Γ₀.field f₀ y
  else if 5 / 6 ≤ height y.1 then Γ₁.field f₁ y else w y

/-- The family is a raw family in the box whose parts near the faces are graphs of moving points,
which reach the middle lines with the standard framing at the faces. -/
structure IsCollared (M : Set (EuclideanThree × ℝ))
    (v ν : EuclideanThree × ℝ → EuclideanThree) (Γ₀ : EndMoves m) (Γ₁ : EndMoves n) : Prop where
  family : IsCurveFamily M height 0 1 (-1) 2
  inside : ∀ y ∈ M, (toBox y.1).1 ∈ Ioo (0 : ℝ) 1 ∧ (toBox y.1).2.1 ∈ Ioo (-1 : ℝ) 1
  tangent : IsFibreField M v
  continuous : ContinuousOn ν M
  normal : ∀ y ∈ M, ∀ t : ℝ, ν y ≠ t • v y
  agree₀ : M ∩ {y | height y.1 ∈ Ioo (1 / 9 : ℝ) (1 / 4)} =
    Γ₀.graphSet (Ioo (1 / 9 : ℝ) (1 / 4))
  agree₁ : M ∩ {y | height y.1 ∈ Ioo (3 / 4 : ℝ) (8 / 9)} =
    Γ₁.graphSet (Ioo (3 / 4 : ℝ) (8 / 9))
  field₀ : ∀ y ∈ M, height y.1 ∈ Ioo (1 / 9 : ℝ) (1 / 4) →
    Γ₀.field Γ₀.velocity y = v y ∧ Γ₀.field Γ₀.normalVector y = ν y
  field₁ : ∀ y ∈ M, height y.1 ∈ Ioo (3 / 4 : ℝ) (8 / 9) →
    Γ₁.field Γ₁.velocity y = v y ∧ Γ₁.field Γ₁.normalVector y = ν y
  face₀ : ∀ i u, (Γ₀.point i (0, u)).2 = 0 ∧ Γ₀.frame i (0, u) = (0, -1)
  face₁ : ∀ i u, (Γ₁.point i (1, u)).2 = 0 ∧ Γ₁.frame i (1, u) = (0, -1)

namespace IsCollared

variable (hM : IsCollared M v ν Γ₀ Γ₁)
include hM

/-- Near a point the new family is one of its three parts. -/
theorem local_part {y : EuclideanThree × ℝ} (hy : y ∈ collared M Γ₀ Γ₁) :
    (y ∈ Γ₀.graphSet (Ioo (-1) (1 / 4)) ∧ height y.1 ∈ Ioo (-1 : ℝ) (1 / 4) ∧
      collared M Γ₀ Γ₁ ∩ {z | height z.1 ∈ Ioo (-1 : ℝ) (1 / 4)} =
        Γ₀.graphSet (Ioo (-1) (1 / 4))) ∨
    (y ∈ Γ₁.graphSet (Ioo (3 / 4) 2) ∧ height y.1 ∈ Ioo (3 / 4 : ℝ) 2 ∧
      collared M Γ₀ Γ₁ ∩ {z | height z.1 ∈ Ioo (3 / 4 : ℝ) 2} =
        Γ₁.graphSet (Ioo (3 / 4) 2)) ∨
    (y ∈ M ∧ height y.1 ∈ Ioo (1 / 6 : ℝ) (5 / 6) ∧
      collared M Γ₀ Γ₁ ∩ {z | height z.1 ∈ Ioo (1 / 9 : ℝ) (8 / 9)} =
        M ∩ {z | height z.1 ∈ Ioo (1 / 9 : ℝ) (8 / 9)}) := by
  have e₀ : collared M Γ₀ Γ₁ ∩ {z | height z.1 ∈ Ioo (-1 : ℝ) (1 / 4)} =
      Γ₀.graphSet (Ioo (-1) (1 / 4)) := by
    refine Subset.antisymm ?_ fun z hz => ⟨.inr (.inl hz), hz.1⟩
    rintro z ⟨⟨hz, hz'⟩ | hz | hz, hh⟩
    · obtain ⟨-, i, hi⟩ := hM.agree₀.subset ⟨hz, hz'.1, hh.2⟩
      exact ⟨hh, i, hi⟩
    · exact hz
    · exact absurd hz.1.1 (by linarith [hh.2])
  have e₁ : collared M Γ₀ Γ₁ ∩ {z | height z.1 ∈ Ioo (3 / 4 : ℝ) 2} =
      Γ₁.graphSet (Ioo (3 / 4) 2) := by
    refine Subset.antisymm ?_ fun z hz => ⟨.inr (.inr hz), hz.1⟩
    rintro z ⟨⟨hz, hz'⟩ | hz | hz, hh⟩
    · obtain ⟨-, i, hi⟩ := hM.agree₁.subset ⟨hz, hh.1, hz'.2⟩
      exact ⟨hh, i, hi⟩
    · exact absurd hz.1.2 (by linarith [hh.1])
    · exact hz
  have eM : collared M Γ₀ Γ₁ ∩ {z | height z.1 ∈ Ioo (1 / 9 : ℝ) (8 / 9)} =
      M ∩ {z | height z.1 ∈ Ioo (1 / 9 : ℝ) (8 / 9)} := by
    refine Subset.antisymm ?_ fun z hz => ⟨.inl hz, hz.2⟩
    rintro z ⟨⟨hz, -⟩ | ⟨hz, hi⟩ | ⟨hz, hi⟩, hh⟩
    · exact ⟨hz, hh⟩
    · exact ⟨(hM.agree₀.symm.subset ⟨⟨hh.1, hz.2⟩, hi⟩).1, hh⟩
    · exact ⟨(hM.agree₁.symm.subset ⟨⟨hz.1, hh.2⟩, hi⟩).1, hh⟩
  have hr : height y.1 ∈ Ioo (-1 : ℝ) 2 := by
    rcases hy with ⟨hy', -⟩ | hy' | hy'
    · exact hM.family.mem_range _ hy'
    · exact ⟨hy'.1.1, by linarith [hy'.1.2]⟩
    · exact ⟨by linarith [hy'.1.1], hy'.1.2⟩
  rcases le_or_gt (height y.1) (1 / 6) with h | h
  · have hy₀ : height y.1 ∈ Ioo (-1 : ℝ) (1 / 4) := ⟨hr.1, by linarith⟩
    exact .inl ⟨e₀.subset ⟨hy, hy₀⟩, hy₀, e₀⟩
  rcases le_or_gt (5 / 6) (height y.1) with h' | h'
  · have hy₁ : height y.1 ∈ Ioo (3 / 4 : ℝ) 2 := ⟨by linarith, hr.2⟩
    exact .inr (.inl ⟨e₁.subset ⟨hy, hy₁⟩, hy₁, e₁⟩)
  · exact .inr (.inr ⟨(eM.subset ⟨hy, by linarith, by linarith⟩).1, ⟨h, h'⟩, eM⟩)

/-- The new family is a family in the box with ends on the middle lines. -/
theorem isBoxFamily : IsBoxFamily (collared M Γ₀ Γ₁) 1 1 (-1) 2 := by
  have hopen : ∀ s t : ℝ, IsOpen {z : EuclideanThree × ℝ | height z.1 ∈ Ioo s t} := fun s t =>
    isOpen_Ioo.preimage (height.continuous.comp continuous_fst)
  have hsub : ∀ y ∈ collared M Γ₀ Γ₁, HigherBord.IsSubmersiveOnAt 2 (collared M Γ₀ Γ₁)
      (ContinuousLinearMap.snd ℝ EuclideanThree ℝ).toLinearMap ⊤ y ∧
      (height y.1 ∉ Ioo (0 : ℝ) 1 → HigherBord.IsSubmersiveOnAt 2 (collared M Γ₀ Γ₁)
        (levelProj height).toLinearMap ⊤ y) := by
    intro y hy
    have key : ∀ {s t : ℝ} {G : Set (EuclideanThree × ℝ)}, height y.1 ∈ Ioo s t →
        collared M Γ₀ Γ₁ ∩ {z | height z.1 ∈ Ioo s t} = G →
        HigherBord.IsSubmersiveOnAt 2 G (levelProj height).toLinearMap ⊤ y →
        HigherBord.IsSubmersiveOnAt 2 (collared M Γ₀ Γ₁)
          (levelProj height).toLinearMap ⊤ y := fun {s t G} h he hs =>
      hs.congr_inter (hopen s t) h (by rw [← he, inter_assoc, inter_self])
    have mono : HigherBord.IsSubmersiveOnAt 2 (collared M Γ₀ Γ₁)
        (levelProj height).toLinearMap ⊤ y → HigherBord.IsSubmersiveOnAt 2 (collared M Γ₀ Γ₁)
          (ContinuousLinearMap.snd ℝ EuclideanThree ℝ).toLinearMap ⊤ y := fun h =>
      h.mono (LinearMap.snd ℝ ℝ ℝ) (fun w _ => ⟨(0, w), trivial, rfl⟩) fun _ _ => trivial
    rcases hM.local_part hy with ⟨hy', hh, he⟩ | ⟨hy', hh, he⟩ | ⟨hy', hh, he⟩
    · have h := key hh he (Γ₀.isSubmersiveOnAt isOpen_Ioo hy')
      exact ⟨mono h, fun _ => h⟩
    · have h := key hh he (Γ₁.isSubmersiveOnAt isOpen_Ioo hy')
      exact ⟨mono h, fun _ => h⟩
    · refine ⟨(hM.family.submersion y hy').congr_inter (hopen (1 / 9) (8 / 9))
        ⟨by linarith [hh.1], by linarith [hh.2]⟩ he.symm, fun h => absurd ?_ h⟩
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  refine ⟨⟨by norm_num, zero_lt_one, by norm_num, fun y hy => ?_, fun y hy => (hsub y hy).1, ?_,
    fun y hy h => (hsub y hy).2 h⟩, zero_lt_one, fun y hy _ => ?_, fun y hy hf => ?_⟩
  · rcases hy with ⟨hy, -⟩ | hy | hy
    · exact hM.family.mem_range y hy
    · exact ⟨hy.1.1, by linarith [hy.1.2]⟩
    · exact ⟨by linarith [hy.1.1], hy.1.2⟩
  · intro c' d' p q hc hd
    have h : collared M Γ₀ Γ₁ ∩ (height ⁻¹' Icc c' d') ×ˢ Icc p q =
        M ∩ (height ⁻¹' Icc (max c' (1 / 6)) (min d' (5 / 6))) ×ˢ Icc p q ∪
        (Γ₀.graphSet (Ioo (-1) (1 / 4)) ∩
          (height ⁻¹' Icc c' (min d' (1 / 6))) ×ˢ Icc p q ∪
        Γ₁.graphSet (Ioo (3 / 4) 2) ∩
          (height ⁻¹' Icc (max c' (5 / 6)) d') ×ˢ Icc p q) := by
      ext y
      constructor
      · rintro ⟨hy, hh, hu⟩
        rcases hM.local_part hy with ⟨hy', hr, he⟩ | ⟨hy', hr, he⟩ | ⟨hy', hr, he⟩
        · rcases le_or_gt (height y.1) (1 / 6) with h | h
          · exact .inr (.inl ⟨hy', ⟨hh.1, le_min hh.2 h⟩, hu⟩)
          · refine .inl ⟨(hM.agree₀.symm.subset ⟨⟨by linarith, hr.2⟩, hy'.2⟩).1,
              ⟨max_le hh.1 h.le, le_min hh.2 (by linarith [hr.2])⟩, hu⟩
        · rcases le_or_gt (5 / 6) (height y.1) with h | h
          · exact .inr (.inr ⟨hy', ⟨max_le hh.1 h, hh.2⟩, hu⟩)
          · refine .inl ⟨(hM.agree₁.symm.subset ⟨⟨hr.1, by linarith⟩, hy'.2⟩).1,
              ⟨max_le hh.1 (by linarith [hr.1]), le_min hh.2 h.le⟩, hu⟩
        · exact .inl ⟨hy', ⟨max_le hh.1 hr.1.le, le_min hh.2 hr.2.le⟩, hu⟩
      · rintro (⟨hy, hh, hu⟩ | ⟨hy, hh, hu⟩ | ⟨hy, hh, hu⟩)
        · refine ⟨.inl ⟨hy, ?_, ?_⟩, ⟨(le_max_left _ _).trans hh.1,
            hh.2.trans (min_le_left _ _)⟩, hu⟩
          · linarith [(le_max_right c' (1 / 6)).trans hh.1]
          · linarith [hh.2.trans (min_le_right d' (5 / 6))]
        · exact ⟨.inr (.inl hy), ⟨hh.1, hh.2.trans (min_le_left _ _)⟩, hu⟩
        · exact ⟨.inr (.inr hy), ⟨(le_max_left _ _).trans hh.1, hh.2⟩, hu⟩
    rw [h]
    exact (hM.family.proper _ _ p q (hc.trans_le (le_max_left _ _))
      ((min_le_left _ _).trans_lt hd)).union
        ((Γ₀.isCompact_graphSet (J := Ioo (-1) (1 / 4)) fun x hx =>
        ⟨hc.trans_le hx.1, (hx.2.trans (min_le_right _ _)).trans_lt (by norm_num)⟩).union
      (Γ₁.isCompact_graphSet (J := Ioo (3 / 4) 2) fun x hx =>
        ⟨(show (3 / 4 : ℝ) < 5 / 6 by norm_num).trans_le ((le_max_right _ _).trans hx.1),
          hx.2.trans_lt hd⟩))
  · rcases hy with ⟨hy, -⟩ | ⟨-, i, hi⟩ | ⟨-, i, hi⟩
    · exact hM.inside y hy
    · rw [hi]
      simpa [EndMoves.lift] using Γ₀.point_mem i _
    · rw [hi]
      simpa [EndMoves.lift] using Γ₁.point_mem i _
  · rcases hy with ⟨-, hh⟩ | ⟨hh, i, hi⟩ | ⟨hh, i, hi⟩
    · exact absurd hh fun hh => by rcases hf with h | h <;> rw [Set.mem_ofPred_eq, h] at hh <;>
        norm_num [mem_Ioo] at hh
    · have h0 : height y.1 = 0 := hf.resolve_right fun h => by linarith [hh.2]
      rw [hi]
      simpa [EndMoves.lift, h0] using (hM.face₀ i y.2).1
    · have h1 : height y.1 = 1 := hf.resolve_left fun h => by linarith [hh.1]
      rw [hi]
      simpa [EndMoves.lift, h1] using (hM.face₁ i y.2).1

/-- A continued field is continuous when the fields agree on the overlaps. -/
theorem continuousOn_collaredField {w : EuclideanThree × ℝ → EuclideanThree}
    {f₀ : Fin m → ℝ × ℝ → EuclideanThree} {f₁ : Fin n → ℝ × ℝ → EuclideanThree}
    (hw : ContinuousOn w M) (hf₀ : ∀ i, Continuous (f₀ i)) (hf₁ : ∀ i, Continuous (f₁ i))
    (h₀ : ∀ y ∈ M, height y.1 ∈ Ioo (1 / 9 : ℝ) (1 / 4) → Γ₀.field f₀ y = w y)
    (h₁ : ∀ y ∈ M, height y.1 ∈ Ioo (3 / 4 : ℝ) (8 / 9) → Γ₁.field f₁ y = w y) :
    ContinuousOn (collaredField Γ₀ Γ₁ w f₀ f₁) (collared M Γ₀ Γ₁) := by
  intro y hy
  have hopen : ∀ s t : ℝ, IsOpen {z : EuclideanThree × ℝ | height z.1 ∈ Ioo s t} := fun s t =>
    isOpen_Ioo.preimage (height.continuous.comp continuous_fst)
  have key : ∀ {s t : ℝ} {φ : EuclideanThree × ℝ → EuclideanThree}
      {G : Set (EuclideanThree × ℝ)}, height y.1 ∈ Ioo s t →
      ContinuousWithinAt φ G y →
      collared M Γ₀ Γ₁ ∩ {z | height z.1 ∈ Ioo s t} ⊆ G →
      (∀ z ∈ collared M Γ₀ Γ₁ ∩ {z | height z.1 ∈ Ioo s t},
        collaredField Γ₀ Γ₁ w f₀ f₁ z = φ z) →
      ContinuousWithinAt (collaredField Γ₀ Γ₁ w f₀ f₁) (collared M Γ₀ Γ₁) y := by
    intro s t φ G hh hφ hG he
    exact (continuousWithinAt_inter ((hopen s t).mem_nhds hh)).1
      ((hφ.mono hG).congr he (he y ⟨hy, hh⟩))
  rcases hM.local_part hy with ⟨hy', hh, he⟩ | ⟨hy', hh, he⟩ | ⟨hy', hh, he⟩
  · refine key hh (Γ₀.continuousOn_field hf₀ _ y hy') he.subset fun z hz => ?_
    simp only [collaredField]
    split_ifs with ha hb
    · rfl
    · exact absurd hz.2.2 (by linarith)
    · have hzJ : height z.1 ∈ Ioo (1 / 9 : ℝ) (1 / 4) := ⟨by linarith, hz.2.2⟩
      exact (h₀ z (hM.agree₀.symm.subset ⟨hzJ, (he.subset hz).2⟩).1 hzJ).symm
  · refine key hh (Γ₁.continuousOn_field hf₁ _ y hy') he.subset fun z hz => ?_
    simp only [collaredField]
    split_ifs with ha hb
    · exact absurd hz.2.1 (by linarith)
    · rfl
    · have hzJ : height z.1 ∈ Ioo (3 / 4 : ℝ) (8 / 9) := ⟨hz.2.1, by linarith⟩
      exact (h₁ z (hM.agree₁.symm.subset ⟨hzJ, (he.subset hz).2⟩).1 hzJ).symm
  · refine key (s := 1 / 6) (t := 5 / 6) hh (hw y hy')
      (fun z hz => (he.subset ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩).1)
      fun z hz => ?_
    simp only [collaredField]
    rw [if_neg hz.2.1.not_ge, if_neg hz.2.2.not_ge]

/-- The continued tangent field runs along the new family. -/
theorem isFibreField : IsFibreField (collared M Γ₀ Γ₁)
    (collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity) := by
  have hc₀ : ∀ {m : ℕ} (Γ : EndMoves m) i, Continuous (Γ.velocity i) := fun Γ i => by
    have h := ((Γ.point_contDiff i).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := ((1, 0) : ℝ × ℝ)))
    exact ((Γ.speed_continuous i).comp continuous_snd).smul (toBox.symm.continuous.comp
      ((continuous_fst.comp h).prodMk ((continuous_snd.comp h).prodMk continuous_const)))
  refine ⟨hM.continuousOn_collaredField hM.tangent.1 (hc₀ Γ₀) (hc₀ Γ₁)
    (fun y hy hh => (hM.field₀ y hy hh).1) (fun y hy hh => (hM.field₁ y hy hh).1),
    fun y hy => ?_⟩
  have hopen : ∀ s t : ℝ, IsOpen {z : EuclideanThree × ℝ | height z.1 ∈ Ioo s t} := fun s t =>
    isOpen_Ioo.preimage (height.continuous.comp continuous_fst)
  have htr : ∀ {s t : ℝ} {G : Set (EuclideanThree × ℝ)} {e : EuclideanThree × ℝ},
      height y.1 ∈ Ioo s t → collared M Γ₀ Γ₁ ∩ {z | height z.1 ∈ Ioo s t} =
        G ∩ {z | height z.1 ∈ Ioo s t} →
      HigherBord.IsTangent G y e → HigherBord.IsTangent (collared M Γ₀ Γ₁) y e :=
    fun {s t G e} hh he h c F hF => h c F (hF.congr_inter (hopen s t) hh he)
  have hv0 : ∀ {m : ℕ} (Γ : EndMoves m) {J : Set ℝ}, y ∈ Γ.graphSet J →
      Γ.field Γ.velocity y ≠ 0 := fun Γ _ hy' h => by
    obtain ⟨-, i, hi⟩ := hy'
    rw [hi, Γ.field_lift] at h
    have h3 := congrArg height h
    simp [EndMoves.velocity, ← toBox_snd_snd] at h3
    exact Γ.speed_ne i _ h3
  have hval : ∀ z ∈ collared M Γ₀ Γ₁,
      (height z.1 ∈ Ioo (-1 : ℝ) (1 / 4) → collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity z =
        Γ₀.field Γ₀.velocity z) ∧
      (height z.1 ∈ Ioo (3 / 4 : ℝ) 2 → collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity z =
        Γ₁.field Γ₁.velocity z) := by
    intro z hz
    constructor <;> intro hh <;> simp only [collaredField] <;> split_ifs with ha hb
    all_goals first | rfl | (exfalso; linarith [hh.1, hh.2]) | skip
    · have hzM : z ∈ M := by
        rcases hz with hz | hz | hz
        · exact hz.1
        · exact (hM.agree₀.symm.subset ⟨⟨by linarith, hh.2⟩, hz.2⟩).1
        · exact absurd hz.1.1 (by linarith [hh.2])
      exact ((hM.field₀ z hzM ⟨by linarith, hh.2⟩).1).symm
    · have hzM : z ∈ M := by
        rcases hz with hz | hz | hz
        · exact hz.1
        · exact absurd hz.1.2 (by linarith [hh.1])
        · exact (hM.agree₁.symm.subset ⟨⟨hh.1, by linarith⟩, hz.2⟩).1
      exact ((hM.field₁ z hzM ⟨hh.1, by linarith⟩).1).symm
  rcases hM.local_part hy with ⟨hy', hh, he⟩ | ⟨hy', hh, he⟩ | ⟨hy', hh, he⟩
  · rw [(hval y hy).1 hh]
    exact ⟨hv0 Γ₀ hy', htr hh (by rw [he]; exact (inter_eq_left.2 fun z hz => hz.1).symm)
      (Γ₀.isTangent_velocity isOpen_Ioo hy')⟩
  · rw [(hval y hy).2 hh]
    exact ⟨hv0 Γ₁ hy', htr hh (by rw [he]; exact (inter_eq_left.2 fun z hz => hz.1).symm)
      (Γ₁.isTangent_velocity isOpen_Ioo hy')⟩
  · simp only [collaredField, hh.1.not_ge, hh.2.not_ge, if_false]
    exact ⟨(hM.tangent.2 y hy').1, htr (s := 1 / 9) (t := 8 / 9)
      ⟨by linarith [hh.1], by linarith [hh.2]⟩ he (hM.tangent.2 y hy').2⟩

/-- The continued framing is a framing of the new family with the standard value on the faces. -/
theorem isFramingField : IsFramingField (collared M Γ₀ Γ₁) 1
    (collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity)
    (collaredField Γ₀ Γ₁ ν Γ₀.normalVector Γ₁.normalVector) := by
  have hn₀ : ∀ {m : ℕ} (Γ : EndMoves m) i, Continuous (Γ.normalVector i) := fun Γ i =>
    toBox.symm.continuous.comp ((continuous_fst.comp (Γ.frame_continuous i)).prodMk
      ((continuous_snd.comp (Γ.frame_continuous i)).prodMk continuous_const))
  refine ⟨hM.continuousOn_collaredField hM.continuous (hn₀ Γ₀) (hn₀ Γ₁)
    (fun y hy hh => (hM.field₀ y hy hh).2) (fun y hy hh => (hM.field₁ y hy hh).2),
    fun y hy _ t => ?_, fun y hy hf => ?_⟩
  · simp only [collaredField]
    rcases hM.local_part hy with ⟨⟨-, i, hi⟩, hh, -⟩ | ⟨⟨-, i, hi⟩, hh, -⟩ | ⟨hy', hh, -⟩
    · split_ifs with ha hb
      · rw [hi, Γ₀.field_lift, Γ₀.field_lift]
        exact Γ₀.normalVector_ne i _ t
      · exact absurd hh.2 (by linarith)
      · exact hM.normal y (hM.agree₀.symm.subset ⟨⟨by linarith, hh.2⟩, i, hi⟩).1 t
    · split_ifs with ha hb
      · exact absurd hh.1 (by linarith)
      · rw [hi, Γ₁.field_lift, Γ₁.field_lift]
        exact Γ₁.normalVector_ne i _ t
      · exact hM.normal y (hM.agree₁.symm.subset ⟨⟨hh.1, by linarith⟩, i, hi⟩).1 t
    · simp only [hh.1.not_ge, hh.2.not_ge, if_false]
      exact hM.normal y hy' t
  · simp only [collaredField]
    rcases hM.local_part hy with ⟨⟨-, i, hi⟩, hh, -⟩ | ⟨⟨-, i, hi⟩, hh, -⟩ | ⟨hy', hh, -⟩
    · have h0 : height y.1 = 0 := hf.resolve_right fun h => by linarith [hh.2]
      rw [if_pos (by rw [h0]; norm_num), hi, Γ₀.field_lift]
      simp [EndMoves.normalVector, endVector, h0, (hM.face₀ i y.2).2]
    · have h1 : height y.1 = 1 := hf.resolve_left fun h => by linarith [hh.1]
      rw [if_neg (by rw [h1]; norm_num), if_pos (by rw [h1]; norm_num), hi, Γ₁.field_lift]
      simp [EndMoves.normalVector, endVector, h1, (hM.face₁ i y.2).2]
    · rcases hf with h | h <;> linarith [hh.1, hh.2]

end IsCollared

end HigherFusion.Ribbon
