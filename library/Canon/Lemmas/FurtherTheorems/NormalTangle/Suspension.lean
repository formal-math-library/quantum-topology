import Canon.Lemmas.Bordism.Higher.StrShift
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Gluing

/-!
# Framed tangles with one more depth

Every framed `1`-tangle in `k + 2` dimensions gives one in `k + 3` dimensions: the new coordinate
comes before all others, is `1 / 2` everywhere, and its unit vector is the first vector of every
basis.  Isotopic tangles become isotopic, and stacks, tangles side by side, mirror images, cups and
crossings are preserved.

## Main definitions

* `FurtherTheorems.FramedCurves.suspend`: the tangle with one more depth.
-/

open Set HigherBord
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ}

section Coordinates

/-- The coordinates of a point after the first. -/
def rest (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.succ)

/-- The vector with the first coordinate zero and the given coordinates after it. -/
def padded (k : ℕ) : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.toContinuousLinearMap.comp
    ((0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).finCons
      (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap)

@[simp]
theorem rest_apply (x : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin k) : rest k x i = x i.succ := rfl

@[simp]
theorem padded_zero (v : EuclideanSpace ℝ (Fin k)) : padded k v 0 = 0 := rfl

@[simp]
theorem padded_succ (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) : padded k v i.succ = v i := rfl

@[simp]
theorem rest_padded (v : EuclideanSpace ℝ (Fin k)) : rest k (padded k v) = v := rfl

theorem ext_rest {x y : EuclideanSpace ℝ (Fin (k + 1))} (h0 : x 0 = y 0) (h : rest k x = rest k y) :
    x = y :=
  PiLp.ext (Fin.cases h0 fun i => congrArg (fun z : EuclideanSpace ℝ (Fin k) => z i) h)

theorem inner_padded (v : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    ⟪padded k v, x⟫ = ⟪v, rest k x⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]

theorem padded_single (i : Fin k) (r : ℝ) :
    padded k (EuclideanSpace.single i r) = EuclideanSpace.single i.succ r :=
  PiLp.ext (Fin.cases (by simp [(Fin.succ_ne_zero i).symm]) fun j => by simp)

theorem rest_mapCoord (i : Fin k) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    rest k (mapCoord i.succ φ x) = mapCoord i φ (rest k x) :=
  PiLp.ext fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [mapCoord_of_ne, h]

end Coordinates

variable {a b c d e f : List Bool} {T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {g : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- A set in space and time, in the middle of a new depth. -/
def suspendSet (T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)) :
    Set (EuclideanSpace ℝ (Fin (k + 3)) × ℝ) :=
  {y | y.1 0 = 1 / 2 ∧ (rest _ y.1, y.2) ∈ T}

/-- A basis with the unit vector of a new depth before it. -/
def suspendFrame (v : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) :
    Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 3)) :=
  Fin.cons (EuclideanSpace.single 0 1) fun j => padded _ (v j)

theorem suspendFrame_signFrame (s : Bool) :
    suspendFrame (k := k) (signFrame s) = signFrame s := by
  refine funext (Fin.cases (signFrame_depth s 0).symm fun j => ?_)
  change padded _ (signFrame s j) = _
  induction j using Fin.lastCases with
  | last =>
    rw [signFrame_row, map_smul, padded_single]
    exact (signFrame_row s).symm
  | cast j =>
    rw [signFrame_depth, padded_single]
    exact (signFrame_depth s j.succ).symm

/-- Space and time without the new depth. -/
def restTime (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ :=
  (rest k).prodMap (.id ℝ ℝ)

/-- The new depth of a point in space and time. -/
def newDepth (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) × ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0).comp (.fst ℝ _ ℝ)

theorem isFramedAt_suspend {y : EuclideanSpace ℝ (Fin (k + 3)) × ℝ} (hy : y.1 0 = 1 / 2)
    (h : IsFramedAt T g (rest _ y.1, y.2)) :
    IsFramedAt (suspendSet T) (fun y => suspendFrame (g (rest _ y.1, y.2))) y := by
  have hT : suspendSet T = restTime _ ⁻¹' T ∩ {y | newDepth _ y = 1 / 2} :=
    Set.ext fun _ => and_comm
  have hu : restTime (k + 2) (EuclideanSpace.single 0 1, 0) = 0 :=
    Prod.ext (PiLp.ext fun i => by simp [restTime]) rfl
  refine ⟨?_, continuousWithinAt_pi.2 fun j => ?_, ?_, fun j e he => ?_⟩
  · exact hT ▸ h.submersive.preimage_inter_level (restTime _) (newDepth _) (1 / 2)
      (fun e => (padded _ e.1, e.2)) (fun _ => rfl) (fun _ => rfl) hu (by simp [newDepth])
      (by simp) hy
  · refine Fin.cases continuousWithinAt_const (fun j => ?_) j
    exact (padded _).continuous.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_pi.1 h.continuousWithinAt j).comp (f := restTime _)
        (restTime _).continuous.continuousWithinAt fun _ hz => hz.2)
  · refine (h.linearIndependent.map' (padded _).toLinearMap (LinearMap.ker_eq_bot.2
      (Function.LeftInverse.injective (g := rest _) fun _ => rfl))).finCons fun h0 => ?_
    have h1 : ∀ v ∈ Submodule.span ℝ (range fun j => padded _ (g (rest _ y.1, y.2) j)),
        v 0 = 0 := fun v hv =>
      (Submodule.span_le (p := LinearMap.ker (EuclideanSpace.proj 0 : _ →L[ℝ] ℝ).toLinearMap)).2
        (by rintro _ ⟨j, rfl⟩; rfl) hv
    simpa using h1 _ h0
  · obtain ⟨-, c, F, -, hF, -⟩ := h.submersive
    have h1 : (e, (0 : ℝ)) ∈ tangentSpace (suspendSet T) y := mem_tangentSpace_iff.2 he
    rw [hT, tangentSpace_preimage_inter_level (restTime _) (newDepth _) (1 / 2)
      (fun e => (padded _ e.1, e.2)) (fun _ => rfl) (fun _ => rfl) hu (by simp [newDepth])
      h.mem hy hF] at h1
    obtain ⟨h2, h3⟩ := h1
    induction j using Fin.cases with
    | zero =>
      change ⟪EuclideanSpace.single 0 1, e⟫ = 0
      rw [EuclideanSpace.inner_single_left]
      simpa [newDepth] using h3
    | succ j =>
      change ⟪padded _ _, e⟫ = 0
      rw [inner_padded]
      exact h.inner_eq_zero j (mem_tangentSpace_iff.1 h2)

theorem rest_place (r t : ℝ) : rest (k + 2) (place r t) = place r t :=
  ext_coords ((place_height r t).trans (place_height r t).symm)
    ((place_row r t).trans (place_row r t).symm) fun j =>
      (place_depth r t j.succ).trans (place_depth r t j).symm

theorem eq_place_iff {x : EuclideanSpace ℝ (Fin (k + 3))} {r t : ℝ} :
    x = place r t ↔ x 0 = 1 / 2 ∧ rest _ x = place r t := by
  refine ⟨?_, fun h => ext_rest (h.1.trans (place_depth r t 0).symm)
    (h.2.trans (rest_place r t).symm)⟩
  rintro rfl
  exact ⟨place_depth r t 0, rest_place r t⟩

theorem IsStandard.suspend {u : ℝ} {s : Set ℝ}
    (h : IsStandard {x | (x, u) ∈ T} (fun x => g (x, u)) s a) :
    IsStandard {x | (x, u) ∈ suspendSet T} (fun x => suspendFrame (g (rest _ x, u))) s a := by
  obtain ⟨l, hl, hp, h⟩ := h
  refine ⟨l, hl, hp, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := h (rest _ x) hx
  refine ⟨(and_congr_right fun _ => h1).trans ?_, fun p hp e => ?_⟩
  · simp only [eq_place_iff]
    exact ⟨fun ⟨h0, p, hp, e⟩ => ⟨p, hp, h0, e⟩, fun ⟨p, hp, h0, e⟩ => ⟨h0, p, hp, e⟩⟩
  · change suspendFrame ((fun x => g (x, u)) (rest _ x)) = _
    rw [h2 p hp (eq_place_iff.1 e).2, suspendFrame_signFrame]

theorem IsFamily.suspend (h : IsFamily a b T g) :
    IsFamily a b (suspendSet T) fun y => suspendFrame (g (rest _ y.1, y.2)) where
  isClosed := (isClosed_eq (by fun_prop) continuous_const).inter
    (h.isClosed.preimage (restTime _).continuous)
  mem_Ioo y hy i := by
    induction i using Fin.cases with
    | zero =>
      change y.1 0 ∈ _
      rw [hy.1]
      norm_num
    | succ i => exact h.mem_Ioo _ hy.2 i
  framed y hy := isFramedAt_suspend hy.1 (h.framed _ hy.2)
  bottom u := (h.bottom u).suspend
  top u := (h.top u).suspend

/-- A framed tangle with one more depth, in the middle of which it lies. -/
def suspend (M : FramedCurves k a b) : FramedCurves (k + 1) a b :=
  M.isFamily_still.suspend.curves 0

theorem mem_suspend {M : FramedCurves k a b} {x : EuclideanSpace ℝ (Fin (k + 3))} :
    x ∈ M.suspend.carrier ↔ x 0 = 1 / 2 ∧ rest _ x ∈ M.carrier := Iff.rfl

theorem suspend_frame (M : FramedCurves k a b) (x : M.suspend.carrier) :
    M.suspend.framing.frame x =
      suspendFrame (M.framing.frame ⟨rest _ x.1, (mem_suspend.1 x.2).2⟩) :=
  congrArg suspendFrame (M.frameAt_eq x.2.2)

theorem Has.suspend {u : ℝ} {M : FramedCurves k a b} (h : Has T g u M) :
    Has (suspendSet T) (fun y => suspendFrame (g (rest _ y.1, y.2))) u M.suspend :=
  ⟨fun _ => and_congr_right fun _ => h.1 _, fun x hx =>
    (congrArg suspendFrame (h.2 _ hx.2)).trans (M.suspend_frame ⟨x, hx⟩).symm⟩

/-- **Isotopic tangles stay isotopic with one more depth.** -/
theorem IsIsotopic.suspend {M N : FramedCurves k a b} (h : M.IsIsotopic N) :
    M.suspend.IsIsotopic N.suspend := by
  obtain ⟨T, g, hT, hM, hN⟩ := h.exists_isFamily
  exact hT.suspend.isIsotopic hM.suspend hN.suspend

variable {L : FramedCurves k a b} {M : FramedCurves k c d} {N : FramedCurves k e f}

theorem rest_mapHeight (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (k + 3))) :
    rest (k + 2) (mapCoord height φ x) = mapCoord height φ (rest _ x) :=
  rest_mapCoord (height : Fin (k + 2)) φ x

theorem height_ne_zero : (height : Fin (k + 3)) ≠ 0 :=
  Fin.succ_ne_zero (height : Fin (k + 2))

theorem mapHeight_zero (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (k + 3))) :
    mapCoord height φ x 0 = x 0 :=
  mapCoord_of_ne height_ne_zero.symm x

theorem isUpright_suspend {s : Set ℝ} (h : L.framing.IsUpright s) :
    L.suspend.framing.IsUpright s := by
  intro x hx t ht
  obtain ⟨h0, h1⟩ := mem_suspend.1 x.2
  obtain ⟨h2, h3⟩ := h ⟨_, h1⟩ hx t ht
  refine ⟨mem_suspend.2 ⟨(mapHeight_zero _ _).trans h0, (rest_mapHeight _ _).symm ▸ h2⟩, ?_⟩
  rw [suspend_frame, suspend_frame, ← h3]
  simp only [rest_mapHeight]

theorem eqOn_suspend {s : Set (EuclideanSpace ℝ (Fin (k + 2)))} (h : L.framing.EqOn M.framing s) :
    L.suspend.framing.EqOn M.suspend.framing (rest _ ⁻¹' s) := fun x hx => by
  obtain ⟨h1, h2⟩ := h _ hx
  exact ⟨and_congr_right fun _ => h1, fun h3 h4 => (L.suspend_frame ⟨x, h3⟩).trans
    ((congrArg suspendFrame (h2 h3.2 h4.2)).trans (M.suspend_frame ⟨x, h4⟩).symm)⟩

theorem IsStack.suspend (h : L.IsStack M N) : L.suspend.IsStack M.suspend N.suspend := by
  obtain ⟨t, ht, hM, hN, h1, h2⟩ := h
  exact ⟨t, ht, isUpright_suspend hM, isUpright_suspend hN, eqOn_suspend h1, eqOn_suspend h2⟩

theorem IsBeside.suspend (h : L.IsBeside M N) : L.suspend.IsBeside M.suspend N.suspend := by
  obtain ⟨r, hM, hN, h1, h2⟩ := h
  exact ⟨r, fun x hx => hM _ hx.2, fun x hx => hN _ hx.2, eqOn_suspend h1, eqOn_suspend h2⟩

theorem coordReflection_suspendFrame (v : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)))
    (j : Fin (k + 2)) : coordReflection height (suspendFrame v j) =
      suspendFrame (fun j => coordReflection height (v j)) j := by
  induction j using Fin.cases with
  | zero =>
    change coordReflection height (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1
    simp [coordReflection_apply]
  | succ j =>
    change coordReflection height (padded _ (v j)) = padded _ (coordReflection height (v j))
    rw [coordReflection_apply, coordReflection_apply, map_sub, map_smul, padded_single]
    rfl

theorem IsMirror.suspend (h : L.IsMirror M) : L.suspend.IsMirror M.suspend := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨Set.ext fun x => ?_, fun x j => ?_⟩
  · rw [mem_suspend, mem_preimage, mem_suspend, rest_mapHeight, h1, mapHeight_zero]
    rfl
  · rw [suspend_frame, suspend_frame, coordReflection_suspendFrame]
    congr 1
    funext j
    rw [h2]
    simp only [rest_mapHeight]

theorem mem_tangentSpace_suspend {x : EuclideanSpace ℝ (Fin (k + 3))} (hx : x ∈ L.suspend.carrier)
    {v : EuclideanSpace ℝ (Fin (k + 3))} : v ∈ tangentSpace L.suspend.carrier x ↔
      v 0 = 0 ∧ rest _ v ∈ tangentSpace L.carrier (rest _ x) := by
  obtain ⟨h0, h1⟩ := mem_suspend.1 hx
  obtain ⟨F, hF⟩ := L.framing.isSubmanifold _ h1
  have hT : L.suspend.carrier =
      rest _ ⁻¹' L.carrier ∩ {y | EuclideanSpace.proj 0 y = (1 / 2 : ℝ)} :=
    Set.ext fun _ => and_comm
  rw [hT, tangentSpace_preimage_inter_level (rest _) (EuclideanSpace.proj 0) (1 / 2) (padded _)
    (fun _ => rfl) (fun _ => rfl) (u := EuclideanSpace.single 0 1) ?_ (by simp) h1 h0 hF]
  · exact and_comm
  · exact PiLp.ext fun i => by simp

theorem padded_mem_tangentSpace {x : EuclideanSpace ℝ (Fin (k + 3))} (hx : x ∈ L.suspend.carrier)
    {v : EuclideanSpace ℝ (Fin (k + 2))} (hv : v ∈ tangentSpace L.carrier (rest _ x)) :
    padded _ v ∈ tangentSpace L.suspend.carrier x :=
  (mem_tangentSpace_suspend hx).2 ⟨rfl, hv⟩

theorem IsBlackboard.suspend (h : L.IsBlackboard) : L.suspend.IsBlackboard := by
  intro x j
  rw [suspend_frame]
  induction j using Fin.cases with
  | zero =>
    change EuclideanSpace.single 0 1 - EuclideanSpace.single 0 1 ∈ _
    rw [sub_self]
    exact zero_mem _
  | succ j =>
    have h1 := padded_mem_tangentSpace x.2 (h ⟨_, (mem_suspend.1 x.2).2⟩ j)
    rwa [map_sub, padded_single] at h1

/-- The point in the middle of a new depth. -/
def middle (x : EuclideanSpace ℝ (Fin (k + 2))) : EuclideanSpace ℝ (Fin (k + 3)) :=
  EuclideanSpace.single 0 (1 / 2) + padded _ x

@[simp]
theorem middle_zero (x : EuclideanSpace ℝ (Fin (k + 2))) : middle x 0 = 1 / 2 := by simp [middle]

@[simp]
theorem rest_middle (x : EuclideanSpace ℝ (Fin (k + 2))) : rest _ (middle x) = x :=
  PiLp.ext fun i => by simp [middle]

theorem eq_middle_iff {x : EuclideanSpace ℝ (Fin (k + 3))} {y : EuclideanSpace ℝ (Fin (k + 2))} :
    x = middle y ↔ x 0 = 1 / 2 ∧ rest _ x = y :=
  ⟨by rintro rfl; exact ⟨middle_zero y, rest_middle y⟩, fun h =>
    ext_rest (h.1.trans (middle_zero y).symm) (h.2.trans (rest_middle y).symm)⟩

theorem IsCup.suspend (h : L.IsCup) : L.suspend.IsCup := by
  obtain ⟨h0, h1, h2, x, ⟨hx, h3⟩, h4⟩ := h
  have hx' : middle x ∈ L.suspend.carrier := mem_suspend.2 (by simpa using hx)
  refine ⟨h0, h1.suspend, fun x hx => Fin.cases (mem_suspend.1 hx).1 (h2 _ (mem_suspend.1 hx).2),
    middle x, ⟨hx', fun v hv => h3 (rest _ v) ?_⟩, fun y ⟨hy, h5⟩ => ?_⟩
  · simpa using ((mem_tangentSpace_suspend hx').1 hv).2
  · exact eq_middle_iff.2 ⟨(mem_suspend.1 hy).1, h4 _ ⟨(mem_suspend.1 hy).2, fun v hv =>
      h5 (padded _ v) (padded_mem_tangentSpace hy hv)⟩⟩

theorem middle_succ (x : EuclideanSpace ℝ (Fin (k + 2))) (i : Fin (k + 2)) :
    middle x i.succ = x i := by simp [middle]

theorem IsCrossing.suspend (h : L.IsCrossing) : L.suspend.IsCrossing := by
  obtain ⟨h1, p, q, j, h2, hp, hq, h3, h4, h5, h6⟩ := h
  have hm : Continuous (middle (k := k)) := continuous_const.add (padded _).continuous
  have hh : ∀ x : EuclideanSpace ℝ (Fin (k + 2)), middle x height = x height := fun x =>
    middle_succ x height
  have hr : ∀ x : EuclideanSpace ℝ (Fin (k + 2)), middle x row = x row := fun x =>
    middle_succ x row
  have hd : ∀ x : EuclideanSpace ℝ (Fin (k + 2)), middle x (depth j.succ) = x (depth j) := fun x =>
    middle_succ x (depth j)
  refine ⟨h1.suspend, fun t => middle (p t), fun t => middle (q t), j.succ, Set.ext fun x => ?_,
    hm.comp hp, hm.comp hq, ?_, ?_, ?_, ?_⟩
  · simp only [mem_suspend, h2, mem_union, mem_range, eq_comm (b := x), eq_middle_iff]
    simp only [eq_comm (b := rest _ x), exists_and_left, and_or_left]
  all_goals simpa only [hh, hr, hd]

end FurtherTheorems.FramedCurves
