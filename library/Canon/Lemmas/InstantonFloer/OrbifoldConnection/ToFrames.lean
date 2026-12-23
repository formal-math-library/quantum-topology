/-
Every bifold connection is given by its components in frames over the charts.
-/
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.Bifold

/-!
# Frames of bifold connections

Over convex charts a bifold connection has frames on the charts.  The changes of frames and the
components of the connection in them are a bifold bundle `InstantonWeb.BifoldBundle` and a
connection `InstantonWeb.BifoldBundle.IsConnection` on it.

## Main results

* `InstantonWeb.SO3Connection.IsBifoldConnection.exists_isFramed`: frames exist.
-/

open scoped Manifold ContDiff Topology
open Bundle Set TopologicalSpace FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.SO3Connection

section Cast

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] (V : SO3Connection J N) {p q : N}

/-- The fibres at equal points. -/
def fibreCast (h : p = q) : V.Fibre p ≃ₗᵢ[ℝ] V.Fibre q :=
  h ▸ LinearIsometryEquiv.refl ℝ (V.Fibre p)

/-- The point of the total space stays the same. -/
theorem mk_fibreCast (h : p = q) (u : V.Fibre p) :
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) q (V.fibreCast h u) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) p u := by
  subst h
  rfl

/-- The orientation stays the same. -/
theorem map_fibreCast (h : p = q) :
    Orientation.map (Fin 3) (V.fibreCast h).toLinearEquiv (V.orientation p) = V.orientation q := by
  subst h
  exact DFunLike.congr_fun (Orientation.map_refl (Fin 3)) (V.orientation p)

end Cast

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {A : BifoldAtlas n I M S}
  {V : SO3Connection I A.regularPart}
  (Ψ : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x))

/-- The change of frames between two points of charts over one point. -/
def frameChange {i j : A.Index} (x : A.freePart i) (y : A.freePart j)
    (h : A.regularChart i x = A.regularChart j y) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Ψ i x).trans ((V.fibreCast h).trans (Ψ j y).symm)

variable {Ψ}

/-- The change of frames does not change the vector. -/
theorem mk_frameChange {i j : A.Index} {x : A.freePart i} {y : A.freePart j}
    (h : A.regularChart i x = A.regularChart j y) (u : EuclideanSpace ℝ (Fin 3)) :
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart j y) (Ψ j y (frameChange Ψ x y h u)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart i x) (Ψ i x u) := by
  rw [← V.mk_fibreCast h]
  exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _) ((Ψ j y).apply_symm_apply _)

/-- A vector is determined by its place in the bundle. -/
theorem frame_injective {i : A.Index} {x : A.freePart i} {u v : EuclideanSpace ℝ (Fin 3)}
    (h : TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart i x) (Ψ i x u) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart i x) (Ψ i x v)) : u = v :=
  (Ψ i x).injective (by simpa using h)

variable (Ψ)

open Classical in
/-- The changes of frames as a function of pairs of points. -/
def frameTransition (i j : A.Index) (x y : Coord n) : End3 :=
  if h : A.IsRegularPoint i x ∧ A.IsRegularPoint j y ∧ A.chart i x = A.chart j y then
    (frameChange Ψ ⟨x, h.1⟩ ⟨y, h.2.1⟩ (Subtype.ext h.2.2) : End3)
  else 0

variable {Ψ}

/-- The changes of frames over one point. -/
theorem frameTransition_eq {i j : A.Index} (x : A.freePart i) (y : A.freePart j)
    (h : A.regularChart i x = A.regularChart j y) :
    frameTransition Ψ i j x y = (frameChange Ψ x y h : End3) :=
  dif_pos ⟨x.2, y.2, congrArg Subtype.val h⟩

/-- The changes of frames do not change the vector. -/
theorem mk_frameTransition {i j : A.Index} (x : A.freePart i) (y : A.freePart j)
    (h : A.chart i x = A.chart j y) (u : EuclideanSpace ℝ (Fin 3)) :
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart j y)
      (Ψ j y (frameTransition Ψ i j x y u)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.regularChart i x) (Ψ i x u) := by
  rw [frameTransition_eq x y (Subtype.ext h)]
  exact mk_frameChange _ u

variable {B : FrameOneForm A} {hB : ∀ i μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (A.freePart i)}
  {hs : ∀ i x μ, star (B i x μ) = -B i x μ}

/-- The changes of frames along a change of charts satisfy a linear equation of first order. -/
theorem fderiv_frameTransition
    (hΨ : ∀ i, (chartProduct (A.freePart i) (B i) (hB i) (hs i)).IsPullback V (A.regularChart i)
      (Ψ i)) {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n} (hψ : A.IsLift i j U ψ)
    {r : Coord n} (hr : r ∈ U) (hf : IsFree (A.axes i) r) :
    ContDiffAt ℝ ∞ (fun t => frameTransition Ψ i j t (ψ t)) r ∧
      ∀ v, fderiv ℝ (fun t => frameTransition Ψ i j t (ψ t)) r v =
        frameTransition Ψ i j r (ψ r) * formOf (B i) r v -
          formOf (B j) (ψ r) (fderiv ℝ ψ r v) * frameTransition Ψ i j r (ψ r) := by
  let D : Opens (Coord n) := ⟨U ∩ {x | IsFree (A.axes i) x},
    hψ.1.inter (GaugeAnalysis.isOpen_setOf_isFree (A.axes i))⟩
  let k : D → A.freePart i := fun y => ⟨y, hψ.2.1 y.2.1, y.2.2⟩
  let a : D → A.freePart j := fun y =>
    ⟨ψ y, hψ.2.2.1 y.2.1, (isFree_iff_of_isLift hψ y.2.1).2 y.2.2⟩
  have hka (y : D) : A.regularChart i (k y) = A.regularChart j (a y) :=
    Subtype.ext (hψ.2.2.2.2 y y.2.1).symm
  let x : D := ⟨r, hr, hf⟩
  have hψr : ContDiffAt ℝ ∞ ψ x := hψ.2.2.2.1.contDiffAt (hψ.1.mem_nhds hr)
  have hBD (μ : Fin n) : ContDiffOn ℝ ∞ (fun x => B i x μ) D :=
    (hB i μ).mono fun y hy => ⟨hψ.2.1 hy.1, hy.2⟩
  have h1 : (chartProduct D (B i) hBD (hs i)).PullsBackAt
      (chartProduct (A.freePart i) (B i) (hB i) (hs i)) k
        (fun _ => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    pullsBackAt_chartProduct_refl (a := k) (x := x) fun _ => rfl
  have hk : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ k x :=
    contMDiffAt_opens (ψ := id) (fun _ => rfl) contDiffAt_id
  have h2 : (chartProduct D (B i) hBD (hs i)).PullsBackAt V (fun y => A.regularChart i (k y))
      (fun y => Ψ i (k y)) x :=
    PullsBackAt.comp ((hΨ i).pullsBackAt (k x)) h1 (contMDiff_regularChart i (k x)) hk
      fun _ _ => rfl
  have h3 : (chartProduct D (B i) hBD (hs i)).PullsBackAt
      (chartProduct (A.freePart j) (B j) (hB j) (hs j)) a
        (fun y => frameChange Ψ (k y) (a y) (hka y)) x :=
    PullsBackAt.factor ((hΨ j).pullsBackAt (a x)) h2 (contMDiff_regularChart j (a x))
      (contMDiffAt_opens (fun _ => rfl) hψr) fun y u => mk_frameChange (hka y) u
  exact (pullsBackAt_chartProduct_iff_fderiv (g := fun t => frameTransition Ψ i j t (ψ t))
    (fun _ => rfl) hψr
      fun y u => DFunLike.congr_fun (frameTransition_eq (k y) (a y) (hka y)) u).1 h3

section Action

variable {i : A.Index} {W : SO3Connection 𝓘(ℝ, Coord n) (A.chartDomain i)}
  {Θ : ∀ x, W.Fibre (A.freeInclusion i x) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x)}
  {T : ∀ x, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] W.Fibre x}

/-- The action of an element of the local group in a smooth frame is continuous. -/
theorem IsAction.continuous_coordinates {s : Fin n → ℤˣ} {hs : s ∈ signGroup (A.axes i)}
    {F : ∀ x, W.Fibre x → W.Fibre (A.domainTurn hs x)} (h : V.IsAction Θ hs F)
    (hT : ∀ x u, W.SmoothAt (fun y => T y u) x) (u : EuclideanSpace ℝ (Fin 3)) :
    Continuous fun y => (T (A.domainTurn hs y)).symm (F y (T y u)) := by
  have hT' (u : EuclideanSpace ℝ (Fin 3)) : Continuous fun y =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) y (T y u) :=
    continuous_iff_continuousAt.2 fun x => ContMDiffAt.continuousAt (hT x u)
  have hs' : Continuous (A.domainTurn (i := i) hs) :=
    Continuous.subtype_mk ((GaugeAnalysis.continuous_signAct s).comp continuous_subtype_val) _
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
  have h1 := ContMDiff.inner_bundle (IM := 𝓘(ℝ, Coord n)) (IB := 𝓘(ℝ, Coord n)) (n := 0)
    (contMDiff_zero_iff.2 ((hT' (EuclideanSpace.single k 1)).comp hs'))
    (contMDiff_zero_iff.2 (h.continuous.comp (hT' u)))
  refine h1.continuous.congr fun y => ?_
  have h2 := (T (A.domainTurn hs y)).inner_map_map (EuclideanSpace.single k (1 : ℝ))
    ((T (A.domainTurn hs y)).symm (F y (T y u)))
  rw [LinearIsometryEquiv.apply_symm_apply] at h2
  exact h2.trans (by simp [EuclideanSpace.inner_single_left])

/-- **The action** of a stabiliser of order two, in frames. -/
theorem IsAction.ne_one {s : Fin n → ℤˣ} {hs : s ∈ signGroup (A.axes i)}
    {F : ∀ x, W.Fibre x → W.Fibre (A.domainTurn hs x)} (h : V.IsAction Θ hs F)
    (hT : ∀ x u, W.SmoothAt (fun y => T y u) x)
    (hΨ : ∀ x, Ψ i x = (T (A.freeInclusion i x)).trans (Θ x)) {x : A.chartDomain i}
    (hx : signAct s x = x)
    (hF : ∃ w, TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (A.domainTurn hs x) (F x w) ≠
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x w)
    {U : Set (Coord n)} (hU : IsOpen U) (hxU : (x : Coord n) ∈ U) {k : Coord n → End3}
    (hk : ContinuousOn k U)
    (hkΨ : ∀ r ∈ U, A.IsRegularPoint i r → k r = frameTransition Ψ i i r (signAct s r)) :
    k x ≠ 1 := by
  classical
  intro h1
  obtain ⟨w, hw⟩ := hF
  obtain ⟨u, rfl⟩ := (T x).surjective w
  let c (y : Coord n) : EuclideanSpace ℝ (Fin 3) := if hy : y ∈ A.domain i then
    (T (A.domainTurn hs ⟨y, hy⟩)).symm (F ⟨y, hy⟩ (T ⟨y, hy⟩ u)) else 0
  have hc (y : A.chartDomain i) : c y = (T (A.domainTurn hs y)).symm (F y (T y u)) := dif_pos y.2
  have hcc : ContinuousOn c (A.domain i) := continuousOn_iff_continuous_domRestrict.2
    ((h.continuous_coordinates hT u).congr fun y => (hc y).symm)
  have h2 : ∀ r ∈ U ∩ A.domain i, IsFree (A.axes i) r → c r = k r u := fun r hr hf => by
    let y : A.freePart i := ⟨r, hr.2, hf⟩
    have h3 := h.apply_eq y (T (A.freeInclusion i y) u)
    have h4 := mk_frameTransition (Ψ := Ψ) y (A.freeTurn hs y)
      (congrArg Subtype.val (congrArg TotalSpace.proj h3).symm) u
    refine frame_injective (Ψ := Ψ) (x := A.freeTurn hs y) (Eq.trans ?_ (Eq.trans (h3.trans ?_)
      (h4.symm.trans ?_)))
    · rw [hΨ, show c r = _ from hc (A.freeInclusion i y)]
      exact congrArg (fun w => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _ (Θ _ w))
        ((T _).apply_symm_apply _)
    · rw [hΨ]
      rfl
    · rw [hkΨ r hr.1 y.2]
      rfl
  have h3 := eqOn_of_isFree (hU.inter (A.isOpen_domain i)) (hcc.mono inter_subset_right)
    ((hk.mono inter_subset_left).clm_apply continuousOn_const) h2 ⟨hxU, x.2⟩
  have h4 : (T (A.domainTurn hs x)).symm (F x (T x u)) = u := by
    rw [← hc, h3]
    exact congrArg (fun a : End3 => a u) h1
  have h5 : A.domainTurn hs x = x := Subtype.ext hx
  refine hw ?_
  rw [← (T (A.domainTurn hs x)).apply_symm_apply (F x (T x u)), h4, h5]

end Action

/-- **Frames of bifold connections.**  Over convex charts every bifold connection is given by a
bifold bundle, its changes of frames, and a connection on it, its components in the frames. -/
theorem IsBifoldConnection.exists_isFramed (hV : V.IsBifoldConnection)
    (hA : ∀ i, Convex ℝ (A.domain i)) :
    ∃ (P : BifoldBundle A) (B : FrameOneForm A) (hB : P.IsConnection B)
      (Ψ : ∀ i (x : A.freePart i), EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x)),
      V.IsFramed hB Ψ := by
  choose W Θ hW hact using hV
  choose B hB hs T hB0 hT hT' using fun i => (W i).exists_isPullback_chartProduct (hA i)
  let Ψ (i : A.Index) (x : A.freePart i) :
      EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (A.regularChart i x) :=
    (T i (A.freeInclusion i x)).trans (Θ i x)
  have hBf (i : A.Index) (μ : Fin n) : ContDiffOn ℝ ∞ (fun x => B i x μ) (A.freePart i) :=
    (hB i μ).mono fun x hx => hx.1
  have hΨ (i : A.Index) : (chartProduct (A.freePart i) (B i) (hBf i) (hs i)).IsPullback V
      (A.regularChart i) (Ψ i) := (hW i).isPullback (hT' i)
  let P : BifoldBundle A :=
    { transition := frameTransition Ψ
      isRotation := fun i j x y hx hy h => by
        have h1 : A.regularChart i ⟨x, hx⟩ = A.regularChart j ⟨y, hy⟩ := Subtype.ext h
        rw [show frameTransition Ψ i j x y = _ from frameTransition_eq ⟨x, hx⟩ ⟨y, hy⟩ h1]
        exact isRotation_of_map_eq _ (map_trans_eq ((hΨ i).map_orientation ⟨x, hx⟩)
          (map_trans_eq (V.map_fibreCast h1) (map_symm_eq ((hΨ j).map_orientation ⟨y, hy⟩))))
      transition_self := fun i x hx => ContinuousLinearMap.ext fun u =>
        frame_injective (mk_frameTransition (Ψ := Ψ) ⟨x, hx⟩ ⟨x, hx⟩ rfl u)
      transition_comp := fun i j l x y z hx hy hz h h' => ContinuousLinearMap.ext fun u =>
        frame_injective ((mk_frameTransition (Ψ := Ψ) ⟨y, hy⟩ ⟨z, hz⟩ h' _).trans
          ((mk_frameTransition (Ψ := Ψ) ⟨x, hx⟩ ⟨y, hy⟩ h u).trans
            (mk_frameTransition (Ψ := Ψ) ⟨x, hx⟩ ⟨z, hz⟩ (h.trans h') u).symm))
      exists_extension := fun i j U ψ hψ => exists_contDiffOn_of_fderiv hψ.1
        (b' := fun r => (formOf (B j) (ψ r)).comp (fderiv ℝ ψ r))
        (contDiffOn_formOf fun μ => (hB i μ).mono hψ.2.1)
        (((contDiffOn_formOf (hB j)).comp hψ.2.2.2.1 hψ.2.2.1).clm_comp
          (hψ.2.2.2.1.fderiv_of_isOpen hψ.1 (by simp)))
        fun r hr hf => fderiv_frameTransition hΨ hψ hr hf
      nontrivial_action := fun i x hx s hs hs1 hsx hst U k hU hxU hk hkΨ => by
        obtain ⟨F, hF, hw⟩ := hact i ⟨x, hx⟩ s hs hs1 fun t ht =>
          ⟨hst t ht, fun h => h.elim (fun h => h ▸ FlatModel.signAct_one x) fun h => h ▸ hsx⟩
        exact hF.ne_one (hT i) (fun _ => rfl) hsx hw hU hxU hk hkΨ }
  refine ⟨P, B, ⟨hB, hB0, hs, fun i j U ψ hψ r hr hf μ => ?_⟩, Ψ, hΨ,
    fun i j x y h u => mk_frameTransition x y h u⟩
  have h1 := (fderiv_frameTransition hΨ hψ hr hf).2 (EuclideanSpace.single μ 1)
  rw [formOf_single, formOf_apply] at h1
  exact (sub_eq_iff_eq_add.2 (eq_add_of_sub_eq' h1.symm)).symm

end InstantonWeb.SO3Connection

end
