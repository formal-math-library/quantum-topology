/-
The skeins which vanish when the core of a tube is filled in are spanned by core crossings.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Walk

/-!
# The kernel of filling in the core of a tube

Let `c` be the core of a tube in an oriented three-manifold `M`.  The skeins of the complement of
`c` which vanish in `M` are the combinations of the differences of core crossings
(`FurtherProofs.SkeinFloer.IsCoreCrossing`).

The skein module of `M` is presented off two circles
(`Skein.SkeinModule.surjective_and_ker_map_val_compl_circles`): here `c` and a parallel circle, so
near to `c` that a given skein misses it.  So a skein of the complement of `c` which vanishes in `M`
comes from a skein `y` of the complement of both circles which vanishes in the complement of the
parallel circle.  The push of the parallel circle to `c` carries `y` to zero, and it changes `y`, in
the complement of `c`, by differences of core crossings.

## Main results

* `FurtherProofs.SkeinFloer.mem_coreCrossingSpan_of_map_eq_zero`: the kernel.
-/

open Set Function Metric TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- The circles of a tube are cores of bands. -/
theorem isBandFamily_tube (hπ : IsLatticeCover I π tubeLattice) (r : ℝ) :
    IsBandFamily I fun (_ : Fin 1) (q : ℝ × ℝ) => π !₂[q.1, r, q.2] := by
  let φ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 2 1)
  have hφ : (fun q : ℝ × ℝ => !₂[q.1, r, q.2]) =
      fun q => φ q + r • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) := by
    funext q
    ext j
    fin_cases j <;> simp [φ]
  have hd : ∀ q, HasFDerivAt (fun q : ℝ × ℝ => !₂[q.1, r, q.2]) φ q := fun q => by
    rw [hφ]
    exact φ.hasFDerivAt.add_const _
  have hsub : ∀ {p q : ℝ × ℝ} {k : ℤ}, k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) =
      !₂[p.1, r, p.2] - !₂[q.1, r, q.2] → (k : ℝ) = p.1 - q.1 ∧ p.2 = q.2 := by
    intro p q k h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    simp only [PiLp.smul_apply, PiLp.sub_apply] at h0 h2
    exact ⟨by simpa using h0, (sub_eq_zero.1 (by simpa using h2.symm))⟩
  refine hπ.isBandFamily (b := fun _ q => !₂[q.1, r, q.2]) ⟨fun _ => ?_,
    fun _ s t => ?_, fun _ s t _ => ?_, fun i j s t s' t' _ _ h => ?_⟩
  · beta_reduce
    rw [hφ]
    exact φ.contDiff.add contDiff_const
  · refine AddSubgroup.mem_zmultiples_iff.2 ⟨1, ?_⟩
    ext j
    fin_cases j <;> simp
  · beta_reduce
    rw [(hd (s, t)).fderiv]
    intro p q h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    exact Prod.ext (by simpa [φ] using h0) (by simpa [φ] using h2)
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    obtain ⟨h0, h2⟩ := hsub (p := (s, t)) (q := (s', t')) hk
    refine ⟨Subsingleton.elim i j, h2, -k, ?_⟩
    push_cast
    linarith

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The circles of a tube as sets of points of bands. -/
theorem range_tube_eq_tubeCircle (r : ℝ) :
    (range fun s : ℝ => π !₂[s, r, 0]) = tubeCircle π r := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨by simp, by simp⟩, rfl⟩
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine ⟨p 0, congrArg π ?_⟩
    ext j
    fin_cases j
    · simp
    · simp [hp1]
    · simp [hp2]

/-- A compact set which misses the core of a tube misses the nearby parallel circles. -/
theorem exists_pos_forall_disjoint_tubeCircle [T2Space M] (hπ : IsLatticeCover I π tubeLattice)
    {K : Set M} (hK : IsCompact K) (h : Disjoint K (tubeCircle π 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, |η| < r → Disjoint K (tubeCircle π η) := by
  have hcont : Continuous fun q : ℝ × ℝ => π !₂[q.1, q.2, 0] := hπ.1.continuous.comp (by fun_prop)
  obtain ⟨u, v, -, hv, hu0, hv0, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hK.isClosed.isOpen_compl.preimage hcont) (by
      rintro ⟨s, t⟩ ⟨-, ht⟩ hK'
      rw [mem_singleton_iff] at ht
      exact disjoint_left.1 h hK' ⟨_, ⟨by simpa using ht, by simp⟩, rfl⟩)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  refine ⟨r, hr, fun η hη => disjoint_left.2 ?_⟩
  rintro _ hx ⟨p, ⟨hp1, hp2⟩, rfl⟩
  have h1 : π p = π !₂[Int.fract (p 0), η, 0] := by
    refine (hπ.2.2.2 _ _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨⌊p 0⌋, ?_⟩)
    ext j
    fin_cases j
    · simp [← Int.self_sub_fract]
    · simp [hp1]
    · simp [hp2]
  have h2 : ((Int.fract (p 0), η) : ℝ × ℝ) ∈ u ×ˢ v :=
    ⟨hu0 ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hball (by simpa using hη)⟩
  rw [h1] at hx
  exact huv h2 hx

variable [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {U V : Opens M}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The inclusion of open sets carries classes to classes. -/
theorem map_inclusion_setClass (h : V ≤ U) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hbV : bandSet b ⊆ V) :
    SkeinModule.map (o.restrictOpens V) (o.restrictOpens U) R A (Opens.inclusion h)
      (setClass o V R A (bandSet b)) = setClass o U R A (bandSet b) := by
  have h1 := map_setClass (o := o) (R := R) (A := A) (τ := id) contMDiff_id injective_id
    (fun x => o.preservesAt_id x) (fun x hx => h hx) hb hbV
  rwa [image_id] at h1

/-- A skein of the complement of the core of a tube comes from the complement of the core and any
parallel circle near enough. -/
theorem exists_pos_forall_mem_range (hπ : IsLatticeCover I π tubeLattice)
    (hU : (U : Set M) = (tubeCircle π 0)ᶜ) (x : SkeinModule (o.restrictOpens U) R A) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, |η| < r → ∀ (W : Opens M) (hW : W ≤ U),
      (W : Set M) = (tubeCircle π 0 ∪ tubeCircle π η)ᶜ →
      x ∈ LinearMap.range (SkeinModule.map (o.restrictOpens W) (o.restrictOpens U) R A
        (Opens.inclusion hW)) := by
  induction x using SkeinModule.induction_on with
  | hmk K =>
    obtain ⟨n, b, hb, -, hK⟩ := K.exists_bands_subtype_val
    have hc : IsCompact (Subtype.val '' (K : Set U)) := K.isCompact_coe.image continuous_subtype_val
    have hd : Disjoint (Subtype.val '' (K : Set U)) (tubeCircle π 0) := by
      rw [disjoint_left]
      rintro _ ⟨y, -, rfl⟩ hy
      have := y.2
      rw [← SetLike.mem_coe, hU] at this
      exact this hy
    obtain ⟨r, hr, hdr⟩ := exists_pos_forall_disjoint_tubeCircle hπ hc hd
    refine ⟨r, hr, fun η hη W hW hWe => ?_⟩
    have hbW : bandSet b ⊆ W := by
      rw [hWe, ← hK]
      rintro y hy (h | h)
      · exact disjoint_left.1 hd hy h
      · exact disjoint_left.1 (hdr η hη) hy h
    refine ⟨setClass o W R A (bandSet b), ?_⟩
    rw [map_inclusion_setClass hW hb hbW, setClass_eq_mk hK]
  | hadd x y hx hy =>
    obtain ⟨r, hr, h⟩ := hx
    obtain ⟨r', hr', h'⟩ := hy
    exact ⟨min r r', lt_min hr hr', fun η hη W hW hWe => Submodule.add_mem _
      (h η (hη.trans_le (min_le_left _ _)) W hW hWe)
      (h' η (hη.trans_le (min_le_right _ _)) W hW hWe)⟩
  | hsmul c x hx =>
    obtain ⟨r, hr, h⟩ := hx
    exact ⟨r, hr, fun η hη W hW hWe => Submodule.smul_mem _ c (h η hη W hW hWe)⟩

/-- **The kernel of filling in the core of a tube.**  A skein of the complement of the core of a
tube which vanishes in the manifold is a combination of differences of core crossings. -/
theorem mem_coreCrossingSpan_of_map_eq_zero [SigmaCompactSpace M] (hE : Module.finrank ℝ E = 3)
    (hπ : IsLatticeCover I π tubeLattice) (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (hU : (U : Set M) = (tubeCircle π 0)ᶜ) {x : SkeinModule (o.restrictOpens U) R A}
    (hx : SkeinModule.map (o.restrictOpens U) o R A (Subtype.val : U → M) x = 0) :
    x ∈ coreCrossingSpan o U R A π := by
  have hfib := hπ.2.2.2
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨ε, hε, hmove⟩ := exists_forall_isInteriorDiffeotopy_tubeMove hE hπ
    planeBump.contDiff planeBump.hasCompactSupport
  obtain ⟨r, hr, hrange⟩ := exists_pos_forall_mem_range hπ hU x
  -- the parallel circle
  obtain ⟨η, hη, hηε, hηr⟩ : ∃ η : ℝ, η ∈ Ioc (0 : ℝ) (1 / 2) ∧ η < ε ∧ η < r :=
    ⟨min (1 / 2) (min ε r / 2), ⟨lt_min one_half_pos (half_pos (lt_min hε hr)), min_le_left _ _⟩,
      (min_le_right _ _).trans_lt ((half_lt_self (lt_min hε hr)).trans_le (min_le_left _ _)),
      (min_le_right _ _).trans_lt ((half_lt_self (lt_min hε hr)).trans_le (min_le_right _ _))⟩
  obtain ⟨hΨ, hΨo⟩ : IsInteriorDiffeotopy I (tubePush π η) ∧ o.Preserves o (tubePush π η 1) := by
    obtain ⟨h, h'⟩ := hmove (η, 0) (by
      rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs, abs_of_pos hη.1, max_eq_left hη.1.le]
      exact hηε)
    exact ⟨h, h' o ho 1 hu1⟩
  have h₁ : IsTubedCircle I (tubeCircle π 0) := by
    rw [← range_tube_eq_tubeCircle]
    exact isTubedCircle_of_isBandFamily o hE (isBandFamily_tube hπ 0)
  have h₂ : IsTubedCircle I (tubeCircle π η) := by
    rw [← range_tube_eq_tubeCircle]
    exact isTubedCircle_of_isBandFamily o hE (isBandFamily_tube hπ η)
  have hd : Disjoint (tubeCircle π 0) (tubeCircle π η) := by
    rw [disjoint_left]
    rintro _ ⟨p, ⟨hp1, -⟩, rfl⟩ ⟨q, ⟨hq1, -⟩, hq⟩
    have h := congrArg Prod.fst (congrArg (tubeNormal π) hq)
    rw [tubeNormal_apply hfib, tubeNormal_apply hfib] at h
    simp only [hp1, hq1] at h
    exact hη.1.ne' h
  set W : Opens M := ⟨(tubeCircle π 0 ∪ tubeCircle π η)ᶜ,
    (h₁.isCompact.isClosed.union h₂.isCompact.isClosed).isOpen_compl⟩ with hW
  set V : Opens M := ⟨(tubeCircle π η)ᶜ, h₂.isCompact.isClosed.isOpen_compl⟩ with hV
  have hWU : W ≤ U := fun y hy => by
    rw [← SetLike.mem_coe, hU]
    exact fun h => hy (Or.inl h)
  have hWV : W ≤ V := fun y hy h => hy (Or.inr h)
  -- the skein comes from the complement of the two circles, where it vanishes off the second one
  obtain ⟨z, hz⟩ := hrange η (by rwa [abs_of_pos hη.1]) W hWU rfl
  obtain ⟨-, hker⟩ := SkeinModule.surjective_and_ker_map_val_compl_circles (W := W) (U₁ := V)
    (U₂ := U) (R := R) (A := A) o hE h₁ h₂ hd rfl rfl hU hWV hWU
  have hz0 : z ∈ LinearMap.ker
      (SkeinModule.map (o.restrictOpens W) o R A (Subtype.val : W → M)) := by
    have h := SkeinModule.map_comp (R := R) (A := A) (k := (Subtype.val : U → M))
      (j := Opens.inclusion hWU) contMDiff_subtype_val Subtype.val_injective
      (o.restrictOpens_preserves U)
      (Manifold.contMDiff_opens_iff.2 contMDiff_subtype_val) (inclusion_injective hWU)
      (Manifold.Orientation.preserves_restrictOpens_of_eq (o := o) (o' := o) (φ := id) contMDiff_id
        (fun x => o.preservesAt_id x) fun _ => rfl)
    have h' : (Subtype.val : U → M) ∘ Opens.inclusion hWU = (Subtype.val : W → M) := rfl
    rw [LinearMap.mem_ker, ← h', h, LinearMap.comp_apply, hz, hx]
  rw [hker] at hz0
  obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 hz0
  rw [LinearMap.mem_ker] at hy hy'
  rw [map_add, hy', add_zero] at hz
  -- the push of the second circle to the core
  have hVU := tubePush_mem_of_mem (U₁ := V) hfib hη hU rfl
  have key : ∀ y : SkeinModule (o.restrictOpens W) R A,
      SkeinModule.map (o.restrictOpens W) (o.restrictOpens U) R A (Opens.inclusion hWU) y -
        SkeinModule.map (o.restrictOpens V) (o.restrictOpens U) R A
          (fun x : V => (⟨tubePush π η 1 x, hVU x x.2⟩ : U))
          (SkeinModule.map (o.restrictOpens W) (o.restrictOpens V) R A (Opens.inclusion hWV) y) ∈
        coreCrossingSpan o U R A π := by
    intro y
    induction y using SkeinModule.induction_on with
    | hmk K =>
      obtain ⟨n, b, hb, hbW, hK⟩ := K.exists_bands_subtype_val
      have hbW : bandSet b ⊆ W := by
        rintro _ ⟨i, s, t, -, rfl⟩
        exact hbW i (s, t)
      rw [← setClass_eq_mk hK, map_inclusion_setClass hWU hb hbW, map_inclusion_setClass hWV hb hbW,
        map_setClass (hΨ.contMDiff_apply 1) (hΨ.injective 1 hu1) hΨo hVU hb
          (hbW.trans hWV)]
      exact setClass_sub_setClass_tubePush_mem hE hπ hΨ hΨo hη hU rfl hb
        (hbW.trans hWU) (hbW.trans hWV)
    | hadd x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | hsmul c x hx =>
      simp only [map_smul]
      rw [← smul_sub]
      exact Submodule.smul_mem _ c hx
  have h1 := key y
  rwa [hy, map_zero, sub_zero, hz] at h1

end FurtherProofs.SkeinFloer
