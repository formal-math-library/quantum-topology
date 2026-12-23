/-
Frames over a disc with given values near the punctures and far away.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.FrameAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.HalfPlaneFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.NearestFrame

/-!
# Frames over discs

A disc with boundary punctures tends to framed chords at its punctures and far away.  It has
quaternion frames that are nowhere opposite to its covectors and that are those of the chords near
the punctures and far away.  For their first vectors take the directions of the covectors, moved to
those of the chords near the ends; they lift to the unit quaternions, and near the ends the frames
are turned to the given ones.

## Main results

* `KnotContact.exists_blended`: unit vectors with given values at the ends.
* `KnotContact.exists_frame_of_places`: frames over them.
* `KnotContact.LinkCoordinates.IsFramedDisc.exists_frame`: frames over a disc.
-/

open Set Filter Topology Metric Quaternion Function
open scoped Quaternion
open Manifold.ClosedBall.PositiveFrames (imVector orthonormal_imPairFrame)

noncomputable section

namespace KnotContact

variable {ι : Type*}

/-- The ends of the half plane with the punctures `x i`: near the punctures and far away. -/
def places (x : ι → ℝ) : Option ι → Filter ℂ
  | none => cocompact ℂ
  | some i => 𝓝 (x i : ℂ)

/-- Different ends are disjoint. -/
theorem pairwise_disjoint_places {x : ι → ℝ} (hx : Injective x) :
    Pairwise (Disjoint on places x) := by
  rintro (_ | i) (_ | j) h
  · exact (h rfl).elim
  · exact (disjoint_nhds_cocompact _).symm
  · exact disjoint_nhds_cocompact _
  · exact disjoint_nhds_nhds.2 fun e => h (congrArg some (hx (Complex.ofReal_injective e)))

/-- Neighbourhoods of an end contain closed ones in their interior. -/
theorem exists_isClosed_mem_places (x : ι → ℝ) (o : Option ι) {V : Set ℂ} (hV : V ∈ places x o) :
    ∃ W ∈ places x o, IsClosed W ∧ W ⊆ interior V := by
  cases o with
  | none =>
    obtain ⟨t, ht, htV⟩ := mem_cocompact.1 hV
    obtain ⟨t', ht', htt'⟩ := exists_compact_superset ht
    exact ⟨(interior t')ᶜ, mem_cocompact.2 ⟨t', ht', compl_subset_compl.2 interior_subset⟩,
      isOpen_interior.isClosed_compl, (interior_maximal htV ht.isClosed.isOpen_compl).trans'
        (compl_subset_compl.2 htt')⟩
  | some i =>
    obtain ⟨W, hW, hW', hWV⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hV)
    exact ⟨W, hW, hW', hWV⟩

/-- **Cut-off functions** of the ends. -/
theorem exists_cutoffs [Finite ι] {x : ι → ℝ} (hx : Injective x) {V : Option ι → Set ℂ}
    (hV : ∀ o, V o ∈ places x o) : ∃ χ : Option ι → C(ℂ, ℝ), (∀ o z, χ o z ∈ Icc (0 : ℝ) 1) ∧
      (∀ o, tsupport (χ o) ⊆ V o) ∧ (∀ o, ∀ᶠ z in places x o, χ o z = 1) ∧
        ∀ o o', o ≠ o' → ∀ z, χ o z = 0 ∨ χ o' z = 0 := by
  obtain ⟨s, hs, hs'⟩ := (pairwise_disjoint_places hx).exists_mem_filter_of_disjoint
  choose W hW hWc hWV using fun o => exists_isClosed_mem_places x o (inter_mem (hV o) (hs o))
  choose W' hW' hWc' hWW' using fun o => exists_isClosed_mem_places x o (hW o)
  choose χ hχ₀ hχ₁ hχ using fun o => exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := W o)).isClosed_compl (hWc' o) (disjoint_compl_left_iff_subset.2 (hWW' o))
  have h : ∀ o, support (χ o) ⊆ W o := fun o z hz => interior_subset <| by
    by_contra h
    exact hz (hχ₀ o h)
  refine ⟨χ, hχ, fun o => (closure_minimal (h o) (hWc o)).trans ((hWV o).trans
    (interior_subset.trans inter_subset_left)), fun o => mem_of_superset (hW' o) (hχ₁ o),
    fun o o' ho z => or_iff_not_imp_left.2 fun hz => ?_⟩
  by_contra hz'
  exact disjoint_left.1 (hs' ho) (interior_subset (hWV o (h o hz))).2
    (interior_subset (hWV o' (h o' hz'))).2

/-- The quaternion of the opposite vector. -/
theorem imQuat_neg (v : Space) : imQuat (-v) = -imQuat v :=
  QuaternionAlgebra.ext neg_zero.symm rfl rfl rfl

/-- Between two unit vectors that are not opposite no vector is opposite to the first one. -/
theorem add_smul_sub_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hab : t = 0 ∨ b ≠ -a) {c : ℝ}
    (hc : 0 ≤ c) : a + t • (b - a) ≠ -(c • a) := by
  intro h
  have h1 : t • b = -((1 - t + c) • a) := by
    have h2 : t • b = (a + t • (b - a)) - (1 - t) • a := by module
    rw [h2, h]
    module
  have h2 := congrArg norm h1
  rw [norm_neg, norm_smul, norm_smul, ha, hb, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (by linarith [ht.2]), mul_one, mul_one] at h2
  rcases hab with rfl | hab
  · linarith
  · rw [← h2, ← smul_neg] at h1
    have ht0 : t ≠ 0 := fun h0 => by linarith [ht.2]
    exact hab (smul_right_injective _ ht0 h1)

/-- Frames over nearly the same vectors turn into each other by continuous angles. -/
theorem exists_turn {l : Filter ℂ} [l.NeBot] {q : ℂ → sphere (0 : ℍ[ℝ]) 1} (hq : Continuous q)
    {q₀ g : sphere (0 : ℍ[ℝ]) 1} (hl : Tendsto q l (𝓝 q₀))
    (h : ∀ᶠ z in l, (adPair (q z)).1 = (adPair g).1) :
    ∃ ψ : ℂ → ℝ, ∀ᶠ z in l, ContinuousAt ψ z ∧ q z * halfTurn (ψ z) = g := by
  have h₀ : (adPair q₀).1 = (adPair g).1 := tendsto_nhds_unique ((continuous_adPair.fst.tendsto
    q₀).comp hl) (tendsto_const_nhds.congr' (h.mono fun _ h => h.symm))
  obtain ⟨t, ht⟩ := exists_eq_mul_halfTurn h₀.symm
  let f : sphere (0 : ℍ[ℝ]) 1 → ℂ := fun y =>
    Complex.equivRealProdCLM.symm ((star (q₀ : ℍ[ℝ]) * y).re, (star (q₀ : ℍ[ℝ]) * y).imI)
  have hf : Continuous f := by
    have h : Continuous fun y : sphere (0 : ℍ[ℝ]) 1 => star (q₀ : ℍ[ℝ]) * y := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_re.comp h).prodMk (continuous_imI.comp h))
  have hq₀ : star (q₀ : ℍ[ℝ]) * (q₀ : ℍ[ℝ]) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
    simp
  have hfs (s : ℝ) : f (q₀ * halfTurn s) = Complex.exp ((s / 2 : ℝ) * Complex.I) := by
    have h : star (q₀ : ℍ[ℝ]) * ↑(q₀ * halfTurn s) = halfTurn s :=
      (mul_assoc _ _ _).symm.trans (by rw [hq₀, one_mul])
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re]
      exact congrArg QuaternionAlgebra.re h
    · rw [Complex.exp_ofReal_mul_I_im]
      exact congrArg QuaternionAlgebra.imI h
  have hf₁ : f q₀ = 1 := by
    have h := hfs 0
    rwa [halfTurn_zero, mul_one, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
  refine ⟨fun z => t - 2 * (f (q z)).arg, ?_⟩
  filter_upwards [h, ((hf.tendsto q₀).comp hl).eventually (Complex.isOpen_slitPlane.mem_nhds
    (hf₁ ▸ Complex.one_mem_slitPlane))] with z hz hz'
  refine ⟨continuousAt_const.sub (continuousAt_const.mul
    ((Complex.continuousAt_arg hz').comp (hf.comp hq).continuousAt)), ?_⟩
  obtain ⟨s, hs⟩ := exists_eq_mul_halfTurn (hz.trans h₀.symm)
  have h1 := Complex.norm_mul_exp_arg_mul_I (f (q z))
  rw [hs, hfs, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul,
    Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 := congrArg Complex.im hn
  rw [← hfs, ← hs] at h2
  simp at h2
  rw [hs, mul_assoc, ← halfTurn_add, ht, ← hs, halfTurn_eq_iff.2 ⟨n, _⟩]
  linarith

/-- **Frames with given values at the ends** over unit vectors that are constant there. -/
theorem exists_frame_of_places [Finite ι] {x : ι → ℝ} (hx : Injective x) {P : ℂ → Space}
    (hP : ContinuousOn P upperHalf) (hP₁ : ∀ z ∈ upperHalf, ‖P z‖ = 1)
    {g : Option ι → sphere (0 : ℍ[ℝ]) 1}
    (hg : ∀ o, ∀ᶠ z in places x o, imQuat (P z) = (adPair (g o)).1) :
    ∃ G : ℂ → sphere (0 : ℍ[ℝ]) 1, Continuous G ∧
      (∀ z ∈ upperHalf, (adPair (G z)).1 = imQuat (P z)) ∧
        ∀ o, ∀ᶠ z in places x o, G z = g o := by
  have := Fintype.ofFinite ι
  let φ : ℂ → ℂ := fun z => Complex.equivRealProdCLM.symm (z.re, |z.im|)
  have hφ : Continuous φ := by fun_prop
  have hφU (z : ℂ) : φ z ∈ upperHalf := abs_nonneg z.im
  have hφe {z : ℂ} (hz : z ∈ upperHalf) : φ z = z := Complex.ext rfl (abs_of_nonneg hz)
  have hφl : ∀ o, Tendsto φ (places x o) (places x o) := by
    rintro (_ | i)
    · rw [places, ← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_norm_cobounded_atTop.congr fun z => ?_
      rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
      exact congrArg (fun r => √(z.re * z.re + r)) (abs_mul_abs_self z.im).symm
    · exact hφ.tendsto' _ _ (hφe (by simp [upperHalf]))
  obtain ⟨q, q₀, hq, hl, hqP⟩ := exists_adPair_fst_eq (p := fun z => imQuat (P z))
    (continuous_imQuat.comp_continuousOn hP) (fun z hz => imQuat_mul_self (hP₁ z hz))
    (tendsto_const_nhds.congr' (((hg none).filter_mono inf_le_left).mono fun _ h => h.symm))
  have hne : ∀ o, (places x o).NeBot := by
    rintro (_ | i)
    exacts [inferInstanceAs (cocompact ℂ).NeBot, nhds_neBot]
  have hlim : ∀ o, ∃ q₁, Tendsto (q ∘ φ) (places x o) (𝓝 q₁)
    | none => ⟨q₀, hl.comp (tendsto_inf.2 ⟨hφl none, tendsto_principal.2 (.of_forall hφU)⟩)⟩
    | some i => ⟨_, (hq.comp hφ).tendsto _⟩
  choose q₁ hq₁ using hlim
  choose ψ hψ using fun o => exists_turn (g := g o) (hq.comp hφ) (hq₁ o) (by
    filter_upwards [(hφl o).eventually (hg o)] with z hz
    exact (hqP _ (hφU z)).trans hz)
  obtain ⟨χ, -, hχV, hχ₁, hχ₀⟩ := exists_cutoffs hx hψ
  refine ⟨fun z => q (φ z) * halfTurn (∑ o, χ o z * ψ o z), (hq.comp hφ).mul
    (continuous_halfTurn.comp (continuous_finsetSum _ fun o _ => continuous_of_tsupport
      fun z hz => (χ o).continuous.continuousAt.mul (hχV o (tsupport_mul_subset_left hz)).1)),
    fun z hz => ?_, fun o => ?_⟩
  · rw [adPair_mul_halfTurn, hφe hz, hqP z hz]
  · filter_upwards [hχ₁ o, hψ o] with z hz hz'
    rw [Finset.sum_eq_single o (fun o' _ ho' => by
      rw [(hχ₀ o' o ho' z).resolve_right (by simp [hz]), zero_mul])
      fun h => (h (Finset.mem_univ o)).elim, hz, one_mul]
    exact hz'.2

/-- **Unit vectors with given values at the ends**, nowhere opposite to given ones. -/
theorem exists_blended [Finite ι] {x : ι → ℝ} (hx : Injective x) {d : ℂ → Space}
    (hd : ContinuousOn d {z | z ∈ upperHalf ∧ ∀ i, z ≠ x i})
    (hd1 : ∀ z ∈ upperHalf, (∀ i, z ≠ x i) → ‖d z‖ = 1) {b : Option ι → Space}
    (hb : ∀ o, ‖b o‖ = 1)
    (hbd : ∀ o, ∀ᶠ z in places x o, z ∈ upperHalf → (∀ i, z ≠ x i) → b o ≠ -d z) :
    ∃ P : ℂ → Space, ContinuousOn P upperHalf ∧ (∀ z ∈ upperHalf, ‖P z‖ = 1) ∧
      (∀ z ∈ upperHalf, (∀ i, z ≠ x i) → P z ≠ -d z) ∧ ∀ o, ∀ᶠ z in places x o, P z = b o := by
  have := Fintype.ofFinite ι
  obtain ⟨χ, hχ, hχV, hχ₁, hχ₀⟩ := exists_cutoffs hx hbd
  let w : ℂ → Space := fun z => d z + ∑ o, χ o z • (b o - d z)
  have hw : ∀ z o, (∀ o', o' ≠ o → χ o' z = 0) → w z = d z + χ o z • (b o - d z) := fun z o h => by
    rw [← Finset.sum_eq_single (f := fun o => χ o z • (b o - d z)) o
      (fun o' _ ho' => by rw [h o' ho', zero_smul]) fun h => (h (Finset.mem_univ o)).elim]
  have hw₁ : ∀ o, ∀ᶠ z in places x o, w z = b o := fun o => by
    filter_upwards [hχ₁ o] with z hz
    rw [hw z o fun o' ho' => (hχ₀ o' o ho' z).resolve_right (by simp [hz]), hz, one_smul,
      add_sub_cancel]
  have hne : ∀ z ∈ upperHalf, (∀ i, z ≠ x i) → ∀ c : ℝ, 0 ≤ c → w z ≠ -(c • d z) := by
    intro z hz hzx c hc
    obtain ⟨o, ho⟩ : ∃ o, ∀ o', o' ≠ o → χ o' z = 0 := by
      by_cases h : ∃ o, χ o z ≠ 0
      · obtain ⟨o, ho⟩ := h
        exact ⟨o, fun o' ho' => (hχ₀ o' o ho' z).resolve_right ho⟩
      · exact ⟨none, fun o' _ => not_not.1 (not_exists.1 h o')⟩
    rw [hw z o ho]
    exact add_smul_sub_ne (hd1 z hz hzx) (hb o) (hχ o z)
      (or_iff_not_imp_left.2 fun h => hχV o (subset_tsupport _ h) hz hzx) hc
  have hw0 : ∀ z ∈ upperHalf, w z ≠ 0 := by
    intro z hz
    by_cases hzx : ∀ i, z ≠ x i
    · simpa using hne z hz hzx 0 le_rfl
    · push Not at hzx
      obtain ⟨i, rfl⟩ := hzx
      rw [(hw₁ (some i)).self_of_nhds, ← norm_ne_zero_iff, hb]
      exact one_ne_zero
  have hwc : ContinuousOn w upperHalf := by
    intro z hz
    by_cases hzx : ∀ i, z ≠ x i
    · have h : ContinuousWithinAt d upperHalf z := (hd z ⟨hz, hzx⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (eventually_all.2 fun i => isOpen_ne.mem_nhds (hzx i)))
      exact h.add (tendsto_finsetSum _ fun o _ =>
        (χ o).continuous.continuousWithinAt.smul (continuousWithinAt_const.sub h))
    · push Not at hzx
      obtain ⟨i, rfl⟩ := hzx
      exact (continuousAt_const.congr (EventuallyEq.symm (hw₁ (some i)))).continuousWithinAt
  refine ⟨fun z => ‖w z‖⁻¹ • w z, ?_, ?_, ?_, ?_⟩
  · exact (hwc.norm.inv₀ fun z hz => norm_ne_zero_iff.2 (hw0 z hz)).smul hwc
  · intro z hz
    simp [norm_smul, hw0 z hz]
  · intro z hz hzx h
    refine hne z hz hzx ‖w z‖ (norm_nonneg _) ?_
    rw [← smul_neg, ← h, smul_inv_smul₀ (norm_ne_zero_iff.2 (hw0 z hz))]
  · intro o
    filter_upwards [hw₁ o] with z hz
    rw [hz, hb, inv_one, one_smul]

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- The frame of a framed chord is not opposite to covectors near the chord. -/
theorem FramedChord.exists_dist (e : S.FramedChord) : ∃ η > 0, ∀ t ∈ Icc 0 Real.pi, ∀ y : Phase,
    dist (unitCovector y) (e.curve t) ≤ η → (adPair e.frame).1 ≠ -imQuat (direction y) := by
  have hneg (v : Space) : (adPair e.frame).1 = -imQuat v ↔ imVector (adPair e.frame).1 + v = 0 := by
    rw [← imQuat_neg, ← eq_neg_iff_add_eq_zero]
    constructor
    · intro h
      rw [h, imVector_imQuat]
    · intro h
      rw [← h, imQuat_imVector (adPair_mem _).1]
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 Real.pi_pos.le)
    (continuousOn_const.add e.continuousOn.snd).norm (f := fun t =>
      ‖imVector (adPair e.frame).1 + (e.curve t).2‖)
  have h0 := norm_pos_iff.2 (mt (hneg _).2 (e.ne t ht))
  refine ⟨_, half_pos h0, fun s hs y hy h => ?_⟩
  have h1 := hmin hs
  have h2 : ‖imVector (adPair e.frame).1 + (e.curve s).2‖ ≤ dist (unitCovector y) (e.curve s) := by
    rw [eq_neg_of_add_eq_zero_left ((hneg _).1 h), neg_add_eq_sub, ← dist_eq_norm, dist_comm]
    exact le_max_right _ _
  exact (half_lt_self h0).not_ge ((h1.trans h2).trans hy)

/-- So it is not opposite to the covectors of a map that tends to the chord. -/
theorem FramedChord.eventually_ne (e : S.FramedChord) {l : Filter ℂ} {u : ℂ → Phase} {m : ℝ}
    (hl : l ≤ 𝓟 upperHalf)
    (h : Tendsto (fun z : ℂ => dist (unitCovector (u z)) (e.curve (z - m).arg)) l (𝓝 0)) :
    ∀ᶠ z in l, (adPair e.frame).1 ≠ -imQuat (direction (u z)) := by
  obtain ⟨η, hη, he⟩ := e.exists_dist
  filter_upwards [h.eventually_le_const hη, le_principal_iff.1 hl] with z hz hzU
  exact he _ ⟨Complex.arg_nonneg_iff.2 (by simpa [upperHalf] using hzU), Complex.arg_le_pi _⟩ _ hz

/-- **Every disc has frames.** -/
theorem IsFramedDisc.exists_frame {u : ℂ → Phase} {k : ℕ} {x : Fin k → ℝ}
    {e : Fin k → S.FramedChord} {c : S.FramedChord} (hx : StrictMono x)
    (h : S.IsFramedDisc u x e c) : ∃ G : ℂ → sphere (0 : ℍ[ℝ]) 1, Continuous G ∧
      (∀ z ∈ upperHalf, (∀ i, z ≠ x i) → (adPair (G z)).1 ≠ -imQuat (direction (u z))) ∧
      (∀ᶠ z in cocompact ℂ, G z = c.frame) ∧ ∀ i, ∀ᶠ z in 𝓝 (x i : ℂ), G z = (e i).frame := by
  let g : Option (Fin k) → sphere (0 : ℍ[ℝ]) 1 := fun o => o.elim c.frame fun i => (e i).frame
  have hg (o : Option (Fin k)) : imQuat (imVector (adPair (g o)).1) = (adPair (g o)).1 :=
    imQuat_imVector (adPair_mem _).1
  obtain ⟨P, hP, hP₁, hPne, hPg⟩ := exists_blended hx.injective (d := fun z => direction (u z))
    (fun z hz => ((continuousAt_unitCovector (h.fibre_ne_zero z hz.1
      hz.2)).comp_continuousWithinAt (h.continuousOn z hz)).snd)
    (fun z hz hzx => by simp [direction, norm_smul, h.fibre_ne_zero z hz hzx])
    (b := fun o => imVector (adPair (g o)).1)
    (fun o => (orthonormal_imPairFrame (adPair_mem (g o))).1 0) fun o => by
      suffices h : ∀ᶠ z in places x o, z ∈ upperHalf → (∀ i, z ≠ x i) →
          (adPair (g o)).1 ≠ -imQuat (direction (u z)) by
        filter_upwards [h] with z hz hzU hzx h0
        exact hz hzU hzx (by rw [← hg, h0, imQuat_neg])
      cases o with
      | none =>
        exact (eventually_inf_principal.1 (c.eventually_ne (l := cocompact ℂ ⊓ 𝓟 upperHalf) (m := 0)
          inf_le_right (by simpa using h.tendsto_top))).mono fun z hz hzU _ => hz hzU
      | some i =>
        filter_upwards [eventually_nhdsWithin_iff.1 ((e i).eventually_ne
          (inf_le_right.trans (principal_mono.2 sdiff_subset)) (h.tendsto i))] with z hz hzU hzx
        exact hz ⟨hzU, hzx i⟩
  obtain ⟨G, hG, hGP, hGg⟩ := exists_frame_of_places hx.injective hP hP₁ (g := g) fun o => by
    filter_upwards [hPg o] with z hz
    rw [hz, hg]
  refine ⟨G, hG, fun z hz hzx h => hPne z hz hzx ?_, hGg none, fun i => hGg (some i)⟩
  rw [hGP z hz, ← imQuat_neg] at h
  rw [← imVector_imQuat (P z), h, imVector_imQuat]

end LinkCoordinates

end KnotContact
