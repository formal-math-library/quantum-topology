/-
The parts of the cores of a family of bands in an embedded cube.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Intervals
import Canon.Lemmas.RibbonGraph.Surface.CubeMap

/-!
# Cores in an embedded cube

A cube is embedded in a manifold, and the cores of a family of bands do not meet its sides and cross
its bottom and its top vertically.  Then the parts of the cores in the cube are finitely many arcs
and closed curves.

## Main definitions

* `FurtherNotions.KirbyValue.IsCubeFrame`: the cores in the coordinates of the cube, with velocities and
  framing vectors.
* `FurtherNotions.KirbyValue.IsTangleBox`: the conditions on the cores.
* `FurtherNotions.KirbyValue.CubeArcs`: curves that draw the parts of the cores in the cube.

## Main results

* `FurtherNotions.KirbyValue.IsTangleBox.nonempty_cubeArcs`: there are such curves.
-/

open Set Function Filter Topology Skein RibbonGraphB
open FurtherNotions.RelativeHandlebody FurtherNotions.RelativeHandlebody.OneHandlebody
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A function with a derivative other than `0` at one of its zeros is positive on one side and
negative on the other. -/
theorem exists_side_pos {f : ℝ → ℝ} {x c : ℝ} (hf : HasDerivAt f c x) (hc : c ≠ 0) (hx : f x = 0) :
    ∃ e, (∀ᶠ y in side e x, 0 < f y) ∧ ∀ᶠ y in side (!e) x, f y < 0 := by
  have key : ∀ {f : ℝ → ℝ} {c : ℝ}, HasDerivAt f c x → 0 < c → f x = 0 →
      (∀ᶠ y in 𝓝[>] x, 0 < f y) ∧ ∀ᶠ y in 𝓝[<] x, f y < 0 := fun hf hc hx => by
    have h := eventually_nhdsWithin_sign_eq_of_deriv_pos (hf.deriv.symm ▸ hc) hx
    refine ⟨?_, ?_⟩
    · filter_upwards [nhdsWithin_le_nhds h, (self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x)] with y h1 h2
      rwa [sign_pos (sub_pos.2 h2), sign_eq_one_iff] at h1
    · filter_upwards [nhdsWithin_le_nhds h, (self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x)] with y h1 h2
      rwa [sign_neg (sub_neg.2 h2), sign_eq_neg_one_iff] at h1
  rcases lt_or_gt_of_ne hc with h | h
  · obtain ⟨h1, h2⟩ := key hf.neg (neg_pos.2 h) (by simp [hx])
    exact ⟨true, h2.mono fun _ => neg_neg_iff_pos.1, h1.mono fun _ => neg_pos.1⟩
  · exact ⟨false, key hf h hx⟩

/-- Read in the coordinates `Φ`, a core of the family of bands `g` passes the point `q` with
velocity `τ` and framing vector `ν`. -/
def IsCubeFrame (Φ : ℝ × ℝ × ℝ → M) (g : Fin n → ℝ × ℝ → M) (q τ ν : ℝ × ℝ × ℝ) : Prop :=
  ∃ (i : Fin n) (x : ℝ) (k : ℝ × ℝ → ℝ × ℝ × ℝ), ContDiffAt ℝ ∞ k (x, 0) ∧
    (∀ᶠ z in 𝓝 (x, 0), Φ (k z) = g i z) ∧ k (x, 0) = q ∧
    fderiv ℝ k (x, 0) (1, 0) = τ ∧ fderiv ℝ k (x, 0) (0, 1) = ν

variable (I) in
/-- The coordinates `Φ` on a neighbourhood `O` of the cube show the cores of the family of bands `g`
in the cube as a tangle: they do not meet its sides, and near its bottom and its top they are
vertical, in the middle plane, with framing vectors that point to the viewer. -/
structure IsTangleBox (Φ : ℝ × ℝ × ℝ → M) (O : Set (ℝ × ℝ × ℝ)) (g : Fin n → ℝ × ℝ → M) :
    Prop where
  isBandGerm : IsBandGerm I g
  isOpen : IsOpen O
  Icc_subset : Icc 0 1 ⊆ O
  isLocalDiffeomorphAt : ∀ q ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ q
  injOn : InjOn Φ O
  mem_openSquare : ∀ q τ ν, IsCubeFrame Φ g q τ ν → q ∈ Icc 0 1 → (q.1, q.2.1) ∈ openSquare
  exists_vertical : ∃ δ > 0, ∀ q τ ν, IsCubeFrame Φ g q τ ν → q ∈ Icc 0 1 →
    q.2.2 ∉ Icc δ (1 - δ) → q.1 = 1 / 2 ∧ τ.1 = 0 ∧ τ.2.1 = 0 ∧ 0 < ν.1 ∧ ν.2.1 = 0

variable {Φ : ℝ × ℝ × ℝ → M} {O : Set (ℝ × ℝ × ℝ)} {g : Fin n → ℝ × ℝ → M}

namespace IsTangleBox

variable (h : IsTangleBox I Φ O g) {i : Fin n} {x : ℝ}

variable (Φ O g i) in
/-- The band `i` in the coordinates. -/
def lift (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  invFunOn Φ O (g i z)

include h

/-- The band is smooth in the coordinates. -/
theorem contDiffAt_lift {z : ℝ × ℝ} (hz : g i z ∈ Φ '' O) :
    ContDiffAt ℝ ∞ (lift Φ O g i) z ∧ ∀ᶠ z' in 𝓝 z, lift Φ O g i z' ∈ O ∧
      Φ (lift Φ O g i z') = g i z' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq, e⟩ := hz
    have h1 := (Manifold.isLocalDiffeomorphAt_invFunOn h.isOpen h.injOn hq
      (h.isLocalDiffeomorphAt q hq)).contMDiffAt
    rw [e] at h1
    exact (h1.comp z (h.isBandGerm.1 i z)).contDiffAt
  · have h1 : IsOpen (Φ '' O) := Manifold.isOpen_image_of_isLocalDiffeomorphAt h.isOpen
      h.isLocalDiffeomorphAt
    filter_upwards [(h.isBandGerm.1 i).continuous.continuousAt.eventually_mem (h1.mem_nhds hz)]
      with z' hz'
    exact ⟨invFunOn_mem hz', invFunOn_eq hz'⟩

/-- A point of a band has the coordinates `q` if `q` is drawn at this point. -/
theorem lift_eq {q : ℝ × ℝ × ℝ} {z : ℝ × ℝ} (hq : q ∈ O) (e : Φ q = g i z) :
    lift Φ O g i z = q := by
  rw [lift, ← e]
  exact h.injOn.leftInvOn_invFunOn hq

/-- The cores in the coordinates. -/
theorem isCubeFrame (hx : g i (x, 0) ∈ Φ '' O) :
    IsCubeFrame Φ g (lift Φ O g i (x, 0)) (fderiv ℝ (lift Φ O g i) (x, 0) (1, 0))
      (fderiv ℝ (lift Φ O g i) (x, 0) (0, 1)) :=
  ⟨i, x, _, (h.contDiffAt_lift hx).1, (h.contDiffAt_lift hx).2.mono fun _ h => h.2, rfl, rfl, rfl⟩

/-- Every point of a core in the coordinates is one of the band. -/
theorem exists_eq_of_isCubeFrame {q τ ν : ℝ × ℝ × ℝ} (hq : IsCubeFrame Φ g q τ ν) (hqO : q ∈ O) :
    ∃ i x, Φ q = g i (x, 0) ∧ lift Φ O g i (x, 0) = q ∧
      fderiv ℝ (lift Φ O g i) (x, 0) (1, 0) = τ ∧ fderiv ℝ (lift Φ O g i) (x, 0) (0, 1) = ν := by
  obtain ⟨i, x, k, hk, hkg, rfl, rfl, rfl⟩ := hq
  have e : lift Φ O g i =ᶠ[𝓝 (x, 0)] k := by
    filter_upwards [hkg, hk.continuousAt.eventually_mem (h.isOpen.mem_nhds hqO)] with z h1 h2
    exact h.lift_eq h2 h1
  exact ⟨i, x, hkg.self_of_nhds, e.eq_of_nhds, by rw [e.fderiv_eq], by rw [e.fderiv_eq]⟩

/-- The cores and their framings are immersed. -/
theorem injective_fderiv_lift (hx : g i (x, 0) ∈ Φ '' O) :
    Injective (fderiv ℝ (lift Φ O g i) (x, 0)) := by
  obtain ⟨h1, h2⟩ := h.contDiffAt_lift hx
  have hf := h.isBandGerm.2.2.1 i x
  have e : Φ ∘ lift Φ O g i =ᶠ[𝓝 (x, 0)] g i := h2.mono fun z hz => hz.2
  rw [← e.mfderiv_eq, mfderiv_comp (x, 0)
    ((h.isLocalDiffeomorphAt _ h2.self_of_nhds.1).contMDiffAt.mdifferentiableAt (by simp))
    (h1.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv] at hf
  exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ (lift Φ O g i (x, 0))) hf

/-- A velocity and a framing vector are linearly independent. -/
theorem linearIndependent {q τ ν : ℝ × ℝ × ℝ} (hq : IsCubeFrame Φ g q τ ν) (hqO : q ∈ O) :
    LinearIndependent ℝ ![τ, ν] := by
  obtain ⟨i, x, e, rfl, rfl, rfl⟩ := h.exists_eq_of_isCubeFrame hq hqO
  have hi := h.injective_fderiv_lift (i := i) (x := x) ⟨_, hqO, e⟩
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [← map_smul, ← map_smul, ← map_add] at hab
  simpa using hi (hab.trans (map_zero _).symm)

variable (Φ g i) in
omit h in
/-- The parameters at which the core `i` runs in the open cube. -/
def inner : Set ℝ :=
  {x | g i (x, 0) ∈ Φ '' openCube}

/-- A core runs in the open cube at an open set of parameters. -/
theorem isOpen_inner : IsOpen (inner Φ g i) :=
  (Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_openCube' fun _ hq =>
    h.isLocalDiffeomorphAt _ (h.Icc_subset (openCube_subset_Icc hq))).preimage
      ((h.isBandGerm.1 i).continuous.comp (by fun_prop : Continuous fun x : ℝ => ((x, 0) : ℝ × ℝ)))

/-- A core that passes the boundary of the cube enters or leaves it there. -/
theorem exists_side (hx : x ∉ inner Φ g i) (hx' : g i (x, 0) ∈ Φ '' Icc 0 1) :
    ∃ e, (∀ᶠ y in side e x, y ∉ inner Φ g i) ∧ ∀ᶠ y in side (!e) x, y ∈ inner Φ g i := by
  obtain ⟨q, hq, e⟩ := hx'
  have hqO := h.Icc_subset hq
  have hxO : g i (x, 0) ∈ Φ '' O := ⟨q, hqO, e⟩
  have hF := h.isCubeFrame hxO
  have hqF := h.lift_eq hqO e
  obtain ⟨h1, h2⟩ := h.contDiffAt_lift hxO
  set F := fun y : ℝ => lift Φ O g i (y, 0) with hFdef
  rw [hqF] at hF
  have hs := h.mem_openSquare q _ _ hF hq
  obtain ⟨top, htop⟩ : ∃ top, q.2.2 = level top := by
    by_contra! h3
    exact hx ⟨q, ⟨hs, lt_of_le_of_ne hq.1.2.2 (h3 false).symm,
      lt_of_le_of_ne hq.2.2.2 (h3 true)⟩, e⟩
  obtain ⟨δ, hδ, hv⟩ := h.exists_vertical
  obtain ⟨-, h3, h4, -, -⟩ := hv q _ _ hF hq (by
    rw [htop]
    cases top
    · exact fun h => hδ.not_ge h.1
    · exact fun h => hδ.not_ge (by simpa [level] using h.2))
  set c := (fderiv ℝ (lift Φ O g i) (x, 0) (1, 0)).2.2 with hc
  have hc0 : c ≠ 0 := fun h5 => by
    have h6 := h.injective_fderiv_lift hxO (a₁ := (1, 0)) (a₂ := 0) (by
      rw [map_zero]
      exact Prod.ext h3 (Prod.ext h4 h5))
    simp at h6
  have hd : HasDerivAt (fun y => (F y).2.2) c x :=
    (hasDerivAt_lift (h1.differentiableAt (by simp))).snd.snd
  have hline : ContinuousAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) x := by fun_prop
  obtain ⟨e, h5, h6⟩ := exists_side_pos ((hd.sub_const (level top)).const_mul (outward top))
    (mul_ne_zero (outward_ne_zero top) hc0)
    (by simp only [hFdef, hqF, htop, sub_self, mul_zero])
  refine ⟨e, ?_, ?_⟩
  · filter_upwards [h5, side_le _ _ (hline.eventually h2)] with y h7 h8
    rintro ⟨q', hq', e'⟩
    have h9 : F y = q' := h.lift_eq (h.Icc_subset (openCube_subset_Icc hq')) e'
    rw [h9] at h7
    cases top
    · simp [outward, level] at h7
      exact h7.not_ge hq'.2.1.le
    · simp [outward, level] at h7
      exact h7.not_ge hq'.2.2.le
  · have h10 : ∀ᶠ y in 𝓝 x, ((F y).1, (F y).2.1) ∈ openSquare ∧ |(F y).2.2 - level top| < 1 := by
      have h7 : ContinuousAt F x := ContinuousAt.comp (g := lift Φ O g i) h1.continuousAt hline
      have h8 : IsOpen {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ openSquare ∧ |q.2.2 - level top| < 1} :=
        (isOpen_openSquare.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
          (isOpen_lt (f := fun q : ℝ × ℝ × ℝ => |q.2.2 - level top|) (by fun_prop) continuous_const)
      exact h7.eventually_mem (h8.mem_nhds (by simpa [hFdef, hqF, htop] using hs))
    filter_upwards [h6, side_le _ _ (hline.eventually h2), side_le _ _ h10] with y h7 h8 h9
    refine ⟨F y, ⟨h9.1, ?_⟩, h8.2⟩
    have h11 := abs_lt.1 h9.2
    cases top
    · simp [outward, level] at h7 h11
      exact ⟨h7, h11.2⟩
    · simp [outward, level] at h7 h11
      exact ⟨by linarith, h7⟩

/-- Near a parameter of a core in the domain of the coordinates, the band is smooth in the
coordinates. -/
theorem eventually_contDiffAt_lift (hx : g i (x, 0) ∈ Φ '' O) :
    ∀ᶠ z in 𝓝 (x, 0), ContDiffAt ℝ ∞ (lift Φ O g i) z :=
  (h.contDiffAt_lift hx).2.mono fun _ hz => (h.contDiffAt_lift ⟨_, hz⟩).1

/-- A part of a core that lies in the domain of the coordinates is drawn by a smooth curve with a
smooth framing. -/
theorem exists_curve {a b : ℝ} (hab : a < b) (hx : ∀ x ∈ Icc a b, g i (x, 0) ∈ Φ '' O) :
    ∃ F N : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ N ∧ ∀ x ∈ Icc a b,
      F x = lift Φ O g i (x, 0) ∧ deriv F x = fderiv ℝ (lift Φ O g i) (x, 0) (1, 0) ∧
        N x = fderiv ℝ (lift Φ O g i) (x, 0) (0, 1) := by
  obtain ⟨G, hG, hGP⟩ := exists_contDiff_eqOn_Icc (a := a) (b := b)
    (P := fun x => (lift Φ O g i (x, 0), fderiv ℝ (lift Φ O g i) (x, 0) (0, 1))) fun x hx' => by
      obtain ⟨U, hU, h1⟩ := exists_contDiffOn_lift (h.eventually_contDiffAt_lift (hx x hx'))
      exact ⟨U, hU, _, h1, fun _ _ _ => rfl⟩
  refine ⟨fun x => (G x).1, fun x => (G x).2, hG.fst, hG.snd, fun x hx' =>
    ⟨congrArg Prod.fst (hGP hx'), ?_, congrArg Prod.snd (hGP hx')⟩⟩
  have h1 := hasDerivAt_lift ((h.contDiffAt_lift (hx x hx')).1.differentiableAt (by simp))
  exact ((uniqueDiffOn_Icc hab x hx').eq_deriv _ (h1.hasDerivWithinAt.congr_of_mem
    (fun y hy => congrArg Prod.fst (hGP hy)) hx')
      ((hG.fst.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt)).symm

/-- The parameters at which a core runs in the open cube are periodic. -/
theorem add_int_mem_inner_iff (m : ℤ) : x + m ∈ inner Φ g i ↔ x ∈ inner Φ g i := by
  simp only [inner, mem_ofPred_eq, apply_add_int_of_periodic (h.isBandGerm.2.1 i)]

/-- The band in the coordinates is periodic. -/
theorem lift_add_int (z : ℝ × ℝ) (m : ℤ) : lift Φ O g i (z + ((m : ℝ), 0)) = lift Φ O g i z := by
  rw [lift, show z + ((m : ℝ), 0) = (z.1 + m, z.2) by ext <;> simp,
    apply_add_int_of_periodic (h.isBandGerm.2.1 i)]
  rfl

/-- The derivative of the band in the coordinates is periodic. -/
theorem fderiv_lift_add_int (z : ℝ × ℝ) (m : ℤ) :
    fderiv ℝ (lift Φ O g i) (z + ((m : ℝ), 0)) = fderiv ℝ (lift Φ O g i) z := by
  rw [← fderiv_comp_add_right]
  exact congrArg (fun f => fderiv ℝ f z) (funext fun z => h.lift_add_int z m)

/-- A core in the cube runs in the open cube exactly when its coordinates lie there. -/
theorem lift_mem_openCube_iff (hx : g i (x, 0) ∈ Φ '' Icc 0 1) :
    lift Φ O g i (x, 0) ∈ openCube ↔ x ∈ inner Φ g i := by
  refine ⟨fun h' => ⟨_, h', ?_⟩, ?_⟩
  · exact invFunOn_eq (image_mono h.Icc_subset hx)
  · rintro ⟨q, hq, e⟩
    rwa [h.lift_eq (h.Icc_subset (openCube_subset_Icc hq)) e]

variable [T2Space M]

/-- The image of the closed cube is closed. -/
theorem isClosed_image_Icc : IsClosed (Φ '' Icc 0 1) := by
  refine (isCompact_Icc.image_of_continuousOn fun q hq => ?_).isClosed
  exact (h.isLocalDiffeomorphAt q (h.Icc_subset hq)).contMDiffAt.continuousAt.continuousWithinAt

/-- An interval at which a core runs in the open cube has its ends in the cube. -/
theorem mem_image_Icc {a b : ℝ} (hab : a < b) (hs : Ioo a b ⊆ inner Φ g i) (hx : x ∈ Icc a b) :
    g i (x, 0) ∈ Φ '' Icc 0 1 := by
  have h1 : IsClosed {x | g i (x, 0) ∈ Φ '' Icc 0 1} :=
    h.isClosed_image_Icc.preimage ((h.isBandGerm.1 i).continuous.comp (by fun_prop))
  rw [← closure_Ioo hab.ne] at hx
  exact h1.closure_subset_iff.2 (fun y hy => image_mono openCube_subset_Icc (hs hy)) hx

/-- The parameters at which a core runs in the cube form finitely many intervals, up to integers. -/
theorem exists_intervals (i : Fin n) : ∃ (A : Set ℝ) (b : ℝ → ℝ), A.Finite ∧
    (∀ a ∈ A, a < b a ∧ Ioo a (b a) ⊆ inner Φ g i ∧ (inner Φ g i = univ → a = 0 ∧ b a = 1) ∧
      (inner Φ g i ≠ univ → a ∉ inner Φ g i ∧ b a ∉ inner Φ g i)) ∧
    (∀ x, g i (x, 0) ∈ Φ '' Icc 0 1 → ∃ a ∈ A, ∃ m : ℤ, x + m ∈ Icc a (b a)) ∧
    ∀ a ∈ A, ∀ a' ∈ A, ∀ x ∈ Icc a (b a), ∀ m : ℤ, x + m ∈ Icc a' (b a') →
      a = a' ∧ (m = 0 ∨ inner Φ g i = univ ∧ |m| = 1) := by
  by_cases hU : inner Φ g i = univ
  · refine ⟨{0}, fun _ => 1, finite_singleton 0, ?_, fun x _ => ?_, ?_⟩
    · rintro _ rfl
      exact ⟨one_pos, by simp [hU], fun _ => ⟨rfl, rfl⟩, fun h => absurd hU h⟩
    · refine ⟨0, rfl, -⌊x⌋, ?_⟩
      have h1 := Int.floor_le x
      have h2 := Int.lt_floor_add_one x
      push_cast
      exact ⟨by linarith, by linarith⟩
    · rintro _ rfl _ rfl x hx m hm
      refine ⟨rfl, ?_⟩
      have h1 : (m : ℝ) ≤ 1 := by linarith [hx.1, hm.2]
      have h2 : (-1 : ℝ) ≤ m := by linarith [hx.2, hm.1]
      have h3 : m ≤ 1 := by exact_mod_cast h1
      have h4 : -1 ≤ m := by exact_mod_cast h2
      obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      exacts [Or.inr ⟨hU, rfl⟩, Or.inl rfl, Or.inr ⟨hU, rfl⟩]
  have hline : Continuous fun x : ℝ => g i (x, 0) :=
    (h.isBandGerm.1 i).continuous.comp (by fun_prop)
  obtain ⟨A, b, h1, h2, h3, h4⟩ := RelativeHandlebody.exists_intervals h.isOpen_inner
    (fun x m => h.add_int_mem_inner_iff m) hU fun x hx => by
      by_cases hx' : g i (x, 0) ∈ Φ '' Icc 0 1
      · exact (h.exists_side hx hx').imp fun _ h => ⟨h.1, Or.inl h.2⟩
      · have h1 : ∀ e, ∀ᶠ y in side e x, y ∉ inner Φ g i := fun e => side_le e x <| by
          filter_upwards [hline.continuousAt.eventually_mem
            (h.isClosed_image_Icc.isOpen_compl.mem_nhds hx')] with y hy hy'
          exact hy (image_mono openCube_subset_Icc hy')
        exact ⟨false, h1 _, Or.inr (h1 _)⟩
  refine ⟨A, b, h1, fun a ha => ⟨(h2 a ha).1, (h2 a ha).2.2.2, fun h => absurd h hU, fun _ =>
    ⟨(h2 a ha).2.1, (h2 a ha).2.2.1⟩⟩, fun x hx => h3 x ?_, fun a ha a' ha' x hx m hm =>
      (h4 a ha a' ha' x hx m hm).imp_right Or.inl⟩
  by_cases hxU : x ∈ inner Φ g i
  · exact subset_closure hxU
  · obtain ⟨e, -, he⟩ := h.exists_side hxU hx
    exact mem_closure_iff_frequently.2 (he.frequently.filter_mono (side_le _ _))

end IsTangleBox

variable (Φ g) in
/-- Curves in the cube, parametrised by `[0, 1]`, that draw the parts of the cores in the cube. -/
structure CubeArcs where
  /-- The curves. -/
  ι : Type
  finite : Finite ι
  /-- The closed curves. -/
  annular : ι → Bool
  /-- The curves, as maps. -/
  curve : ι → ℝ → ℝ × ℝ × ℝ
  /-- The framings. -/
  normal : ι → ℝ → ℝ × ℝ × ℝ
  contDiff_curve : ∀ r, ContDiff ℝ ∞ (curve r)
  contDiff_normal : ∀ r, ContDiff ℝ ∞ (normal r)
  periodic : ∀ r, annular r = true → Periodic (curve r) 1 ∧ Periodic (normal r) 1
  isCubeFrame : ∀ r, ∀ σ ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ),
    IsCubeFrame Φ g (curve r σ) (c • deriv (curve r) σ) (normal r σ)
  exists_eq : ∀ q τ ν, IsCubeFrame Φ g q τ ν → q ∈ Icc 0 1 → ∃ r, ∃ σ ∈ Icc (0 : ℝ) 1,
    ∃ c > (0 : ℝ), curve r σ = q ∧ c • deriv (curve r) σ = τ ∧ normal r σ = ν
  mem_Icc : ∀ r, ∀ σ ∈ Icc (0 : ℝ) 1, curve r σ ∈ Icc 0 1
  mem_openCube_iff : ∀ r, ∀ σ ∈ Icc (0 : ℝ) 1,
    curve r σ ∈ openCube ↔ annular r = true ∨ ∀ e, σ ≠ level e
  eq_of_eq : ∀ r r', ∀ σ ∈ Icc (0 : ℝ) 1, ∀ σ' ∈ Icc (0 : ℝ) 1, curve r σ = curve r' σ' →
    r = r' ∧ (σ = σ' ∨ annular r = true ∧ |σ - σ'| = 1)

open Classical in
/-- The parts of the cores in the cube are drawn by such curves. -/
theorem IsTangleBox.nonempty_cubeArcs [T2Space M] (h : IsTangleBox I Φ O g) :
    Nonempty (CubeArcs Φ g) := by
  choose A b h1 h2 h3 h4 using h.exists_intervals
  have hO : ∀ {i x}, x ∈ inner Φ g i → g i (x, 0) ∈ Φ '' O := fun hx =>
    image_mono (openCube_subset_Icc.trans h.Icc_subset) hx
  have key : ∀ r : Σ i : Fin n, A i, ∃ F N : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ N ∧
      (inner Φ g r.1 = univ → Periodic F 1 ∧ Periodic N 1) ∧ ∀ x ∈ Icc r.2.1 (b r.1 r.2),
        F x = lift Φ O g r.1 (x, 0) ∧ deriv F x = fderiv ℝ (lift Φ O g r.1) (x, 0) (1, 0) ∧
          N x = fderiv ℝ (lift Φ O g r.1) (x, 0) (0, 1) := by
    rintro ⟨i, a, ha⟩
    by_cases hU : inner Φ g i = univ
    swap
    · obtain ⟨F, N, h5, h6, h7⟩ := h.exists_curve (h2 i a ha).1 fun x hx =>
        image_mono h.Icc_subset (h.mem_image_Icc (h2 i a ha).1 (h2 i a ha).2.1 hx)
      exact ⟨F, N, h5, h6, fun h => absurd h hU, h7⟩
    have h5 : ∀ x, g i (x, 0) ∈ Φ '' O := fun x => hO (by rw [hU]; trivial)
    have h6 : ContDiff ℝ ∞ fun x : ℝ => (lift Φ O g i (x, 0),
        fderiv ℝ (lift Φ O g i) (x, 0) (0, 1)) := contDiff_iff_contDiffAt.2 fun x => by
      obtain ⟨U, hU, h7⟩ := exists_contDiffOn_lift (h.eventually_contDiffAt_lift (h5 x))
      exact h7.contDiffAt hU
    refine ⟨_, _, h6.fst, h6.snd, fun _ => ⟨fun x => ?_, fun x => ?_⟩, fun x _ => ⟨rfl,
      (hasDerivAt_lift ((h.contDiffAt_lift (h5 x)).1.differentiableAt (by simp))).deriv, rfl⟩⟩
    · simpa using h.lift_add_int (i := i) (x, 0) 1
    · simpa using DFunLike.congr_fun (h.fderiv_lift_add_int (i := i) (x, 0) 1) (0, 1)
  choose F N hF hN hper hFN using key
  -- the parameters
  let p : (Σ i : Fin n, A i) → ℝ → ℝ := fun r σ => r.2 + σ * (b r.1 r.2 - r.2)
  have hpos : ∀ r : Σ i : Fin n, A i, (0 : ℝ) < b r.1 r.2 - r.2 := fun r =>
    sub_pos.2 (h2 r.1 r.2 r.2.2).1
  have hp : ∀ r, ContDiff ℝ ∞ (p r) := fun r => by fun_prop
  have hpI : ∀ r, ∀ σ ∈ Icc (0 : ℝ) 1, p r σ ∈ Icc (r.2 : ℝ) (b r.1 r.2) := fun r σ hσ => by
    have := hpos r
    constructor <;> simp only [p] <;> nlinarith [hσ.1, hσ.2]
  have himg : ∀ r, ∀ σ ∈ Icc (0 : ℝ) 1, g r.1 (p r σ, 0) ∈ Φ '' Icc 0 1 := fun r σ hσ =>
    h.mem_image_Icc (h2 r.1 r.2 r.2.2).1 (h2 r.1 r.2 r.2.2).2.1 (hpI r σ hσ)
  have hder : ∀ r σ, deriv (fun σ => F r (p r σ)) σ = (b r.1 r.2 - r.2) • deriv (F r) (p r σ) := by
    intro r σ
    have h5 : HasDerivAt (p r) (b r.1 r.2 - r.2) σ := by
      have h6 := (hasDerivAt_id σ).mul_const (b r.1 r.2 - r.2)
      rw [one_mul] at h6
      exact h6.const_add _
    exact (((hF r).differentiable (by simp) (p r σ)).hasDerivAt.scomp σ h5).deriv
  have hper' : ∀ r, inner Φ g r.1 = univ → p r = id := fun r hr => by
    obtain ⟨h5, h6⟩ := (h2 r.1 r.2 r.2.2).2.2.1 hr
    ext σ
    simp only [p, h6]
    simp [h5]
  refine ⟨{
    ι := Σ i : Fin n, A i
    finite := by
      have := fun i => (h1 i).to_subtype
      infer_instance
    annular := fun r => decide (inner Φ g r.1 = univ)
    curve := fun r σ => F r (p r σ)
    normal := fun r σ => N r (p r σ)
    contDiff_curve := fun r => (hF r).comp (hp r)
    contDiff_normal := fun r => (hN r).comp (hp r)
    periodic := fun r hr => by
      have hr := of_decide_eq_true hr
      simpa only [hper' r hr, id] using hper r hr
    isCubeFrame := fun r σ hσ => by
      obtain ⟨h5, h6, h7⟩ := hFN r _ (hpI r σ hσ)
      refine ⟨(b r.1 r.2 - r.2)⁻¹, inv_pos.2 (hpos r), ?_⟩
      rw [hder, smul_smul, inv_mul_cancel₀ (hpos r).ne', one_smul, h5, h6, h7]
      exact h.isCubeFrame (image_mono h.Icc_subset (himg r σ hσ))
    exists_eq := fun q τ ν hq hqI => by
      obtain ⟨i, x, e, rfl, rfl, rfl⟩ := h.exists_eq_of_isCubeFrame hq (h.Icc_subset hqI)
      obtain ⟨a, ha, m, hm⟩ := h3 i x ⟨_, hqI, e⟩
      have h5 := hpos ⟨i, a, ha⟩
      have h6 : p ⟨i, a, ha⟩ ((x + m - a) / (b i a - a)) = x + m := by
        simp only [p]
        rw [div_mul_cancel₀ _ h5.ne', add_sub_cancel]
      obtain ⟨h7, h8, h9⟩ := hFN ⟨i, a, ha⟩ _ hm
      have h10 : ((x + m, 0) : ℝ × ℝ) = (x, 0) + ((m : ℝ), 0) := by simp
      refine ⟨⟨i, a, ha⟩, (x + m - a) / (b i a - a), ⟨div_nonneg (by linarith [hm.1]) h5.le,
        (div_le_one h5).2 (by linarith [hm.2])⟩, (b i a - a)⁻¹, inv_pos.2 h5, ?_, ?_, ?_⟩
      · rw [h6, h7, h10, h.lift_add_int]
      · rw [hder, smul_smul, inv_mul_cancel₀ h5.ne', one_smul, h6, h8, h10, h.fderiv_lift_add_int]
      · rw [h6, h9, h10, h.fderiv_lift_add_int]
    mem_Icc := fun r σ hσ => by
      obtain ⟨q, hq, e⟩ := himg r σ hσ
      rw [(hFN r _ (hpI r σ hσ)).1, h.lift_eq (h.Icc_subset hq) e]
      exact hq
    mem_openCube_iff := fun r σ hσ => by
      rw [(hFN r _ (hpI r σ hσ)).1, h.lift_mem_openCube_iff (himg r σ hσ), decide_eq_true_iff]
      by_cases hU : inner Φ g r.1 = univ
      · simp [hU]
      obtain ⟨-, h5, -, h6⟩ := h2 r.1 r.2 r.2.2
      refine ⟨fun h7 => Or.inr ?_, fun h7 => h5 ?_⟩
      · rintro (_ | _) rfl
        · exact (h6 hU).1 (by simpa [p, level] using h7)
        · exact (h6 hU).2 (by simpa [p, level] using h7)
      · have h7 := h7.resolve_left hU
        have h8 : 0 < σ := lt_of_le_of_ne hσ.1 (h7 false).symm
        have h9 : σ < 1 := lt_of_le_of_ne hσ.2 (h7 true)
        have := hpos r
        constructor <;> simp only [p] <;> nlinarith
    eq_of_eq := fun r r' σ hσ σ' hσ' e => by
      rw [(hFN r _ (hpI r σ hσ)).1, (hFN r' _ (hpI r' σ' hσ')).1] at e
      have e := congrArg Φ e
      rw [lift, lift, invFunOn_eq (image_mono h.Icc_subset (himg r σ hσ)),
        invFunOn_eq (image_mono h.Icc_subset (himg r' σ' hσ'))] at e
      obtain ⟨i, a, ha⟩ := r
      obtain ⟨i', a', ha'⟩ := r'
      obtain ⟨rfl, m, hm⟩ := h.isBandGerm.2.2.2.1 _ _ _ _ e
      obtain ⟨rfl, h5⟩ := h4 i a ha a' ha' _ (hpI ⟨i, a, ha⟩ σ hσ) m (hm ▸ hpI ⟨i, a', ha'⟩ σ' hσ')
      refine ⟨rfl, h5.imp (fun h6 => ?_) fun h6 => ⟨decide_eq_true h6.1, ?_⟩⟩
      · subst h6
        have h7 : σ' * (b i a - a) = σ * (b i a - a) := by simpa [p] using hm
        exact (mul_right_cancel₀ (hpos ⟨i, a, ha⟩).ne' h7).symm
      · simp only [hper' ⟨i, a, ha⟩ h6.1, id] at hm
        rw [hm, sub_add_cancel_left, abs_neg]
        exact_mod_cast h6.2 }⟩

end FurtherNotions.KirbyValue

end
