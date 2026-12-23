/-
A piece whose other ends are filled is a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Filled
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TurnedSpace

/-!
# Twisted spaces from pieces

A piece `V` with torus ends and other ends is made a twisted space by a piece `W` which fills the
other ends.  The frames and the complex structures need to agree up to turns and homotopies only.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.turnedMap`: torus ends are carried along by maps which turn
  the frame.

## Main results

* `FurtherProofs.PropertyP.Piece.IsFilling.exists_twistedSpace`: the filled piece.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (x : N) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N]

/-- A torus end is carried along by a map which turns the frame by rotations that do not depend on
the time. -/
def TorusEnd.turnedMap (Φ : TorusEnd e G) {j : M → N} (hj : ContMDiff I I ∞ j)
    (hj' : Function.Injective j) (hjG : ∀ (g : G) x, j (g • x) = g • j x)
    {A : (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ i k, ContDiff ℝ ∞ fun y => A y i k)
    (hA1 : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h : ∀ t y i, 0 < t → mfderiv I I j (Φ.toFun (t, y)) (e i (Φ.toFun (t, y))) =
      ∑ k, A y i k • f k (j (Φ.toFun (t, y)))) : TorusEnd f G where
  toFun p := j (Φ.toFun p)
  length := Φ.length
  turn y := Φ.turn y * A y
  shift := Φ.shift
  length_pos := Φ.length_pos
  contDiff_turn i k := by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (Φ.contDiff_turn i l).mul (hA l k)
  turn_mem y := mul_mem (Φ.turn_mem y) (hA1 y)
  contMDiffOn_toFun := hj.comp_contMDiffOn Φ.contMDiffOn_toFun
  mfderiv_toFun t y i ht := by
    have h1 := mfderiv_comp_apply (t, y) (hj.mdifferentiableAt (x := Φ.toFun (t, y)) (by simp))
      ((Φ.contMDiffOn_toFun.contMDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
        ht)).mdifferentiableAt (by simp)) (endBasis i)
    refine h1.trans ?_
    rw [Φ.mfderiv_toFun t y i ht, map_smul, map_sum, ← sum_smul_sum_smul]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [map_smul, h t y k ht])
  toFun_eq_iff t t' x y ht ht' := by rw [hj'.eq_iff, Φ.toFun_eq_iff t t' x y ht ht']
  smul_toFun g t x ht := by rw [← hjG, Φ.smul_toFun g t x ht]

end End

/-- A complex structure for which the deformation operator is complex linear far out. -/
theorem IsEndSystem.isComplexField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {κ : Type*}
    {τ : M → ℝ} {Φ : κ → TorusEnd e G} (h : IsEndSystem τ Φ) {he : IsLocalFrameOn I E ∞ e univ}
    {s : M → ℍ[ℝ]} (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs1 : ∀ x, s x * s x = -1)
    (hsG : ∀ (g : G) x, s (g • x) = s x) {C r : ℝ} (hC : ∀ i x, r < τ x → ‖frameDeriv e i s x‖ ≤ C)
    (h0 : ∀ x, r < τ x → leftCommutator he s x = 0) : IsComplexField he G s where
  contMDiff := hs
  mul_self := hs1
  smul := hsG
  exists_bound := by
    have h1 (i : Fin 4) : ∃ B, ∀ x, τ x ≤ r → ‖frameDeriv e i s x‖ ≤ B :=
      (h.isCompact_le r).exists_bound_of_continuousOn (contMDiff_frameDeriv (contMDiffOn_univ.1
        (he.contMDiffOn i)) hs).continuous.continuousOn
    choose B hB using h1
    refine ⟨max (∑ i, |B i|) C, fun i x => ?_⟩
    rcases le_or_gt (τ x) r with hx | hx
    · exact (hB i x hx).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |B i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_max_left _ _)))
    · exact (hC i x hx).trans (le_max_right _ _)
  hasCompactSupport := HasCompactSupport.intro (h.isCompact_le r) fun x hx => h0 x (not_le.1 hx)

namespace Piece

/-- A complex structure on the forms of a piece with torus ends: far out on them the deformation
operator is complex linear. -/
structure IsEndField {V : Piece (Fin 2 → ℤˣ) pairTwist} (v : V → ℍ[ℝ]) (τ : V → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ v
  mul_self (x : V) : v x * v x = -1
  smul (g : Fin 2 → ℤˣ) (x : V) : v (g • x) = v x
  exists_bound : ∃ C, ∀ i x, ‖frameDeriv V.frame i v x‖ ≤ C
  exists_leftCommutator : ∃ r, ∀ x, r < τ x → leftCommutator V.isLocalFrameOn v x = 0

/-- The complex structure of a piece far out on the torus ends, in a larger piece with a turned
frame. -/
theorem IsEndField.exists_far {V Y : Piece (Fin 2 → ℤˣ) pairTwist} {v : V → ℍ[ℝ]} {τ : V → ℝ}
    (hv : IsEndField v τ) {κ : Type} [Finite κ] {Φ : κ → TorusEnd V.frame (Fin 2 → ℤˣ)}
    (h : IsTorusTime τ Φ) {ι : V → Y} (hι : IsPart ι) {S : SpinTurn V} (hS : S.IsTurn ι) {c : ℝ}
    (hSp : ∀ x, c < τ x → ∀ t, S.path (t, x) = 1) (hc : 0 ≤ c) (hSt : ∀ k t t' y, c < t → c < t' →
      S.left ((Φ k).toFun (t, y)) = S.left ((Φ k).toFun (t', y)) ∧
      S.right ((Φ k).toFun (t, y)) = S.right ((Φ k).toFun (t', y))) {J : Y → ℍ[ℝ]}
    (hJ : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ J)
    (hJι : ∀ x, J (ι x) = star (S.left x) * v x * S.left x) :
    ∃ C r, ∀ x, r < τ x → (∀ i, ‖frameDeriv Y.frame i J (ι x)‖ ≤ C) ∧
      leftCommutator Y.isLocalFrameOn J (ι x) = 0 := by
  let f (i : Fin 4) (x : V) : TangentSpace (𝓡 4) x :=
    ∑ j, pairTurn (star (S.left x)) (star (S.right x)) i j • V.frame j x
  have hSl : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (S.left x) :=
    conjugation.contDiff.comp_contMDiff S.contMDiff_left
  have hSr : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (S.right x) :=
    conjugation.contDiff.comp_contMDiff S.contMDiff_right
  have hSl1 : ∀ x, ‖star (S.left x)‖ = 1 := fun x => by rw [norm_star, S.norm_left]
  have hSr1 : ∀ x, ‖star (S.right x)‖ = 1 := fun x => by rw [norm_star, S.norm_right]
  have hf : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ f univ :=
    (isLocalFrameOn_sum_smul V.isLocalFrameOn (fun i j x => contMDiffAt_pairTurn (hSl x)
      (hSr x) i j) fun x => by
        rw [det_pairTurn, hSl1, hSr1]
        norm_num).1
  have hιf : ∀ x, c < τ x → ∀ i, mfderiv (𝓡 4) (𝓡 4) ι x (f i x) = Y.frame i (ι x) := by
    intro x hx i
    have h1 : mfderiv (𝓡 4) (𝓡 4) ι x (f i x) =
        ∑ j, (pairTurn (star (S.left x)) (star (S.right x)) * S.matrix x) i j •
          Y.frame j (ι x) := by
      rw [← sum_smul_sum_smul, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hS]
    rw [h1, SpinTurn.matrix, hSp x hx, one_mul, pairTurn_star_mul (S.norm_left x) (S.norm_right x)]
    simp [Matrix.one_apply]
  have hJι' : J ∘ ι = fun x => star (S.left x) * v x * star (star (S.left x)) := funext fun x => by
    rw [star_star]
    exact hJι x
  obtain ⟨B, hB⟩ := hv.exists_bound
  obtain ⟨r, hr⟩ := hv.exists_leftCommutator
  obtain ⟨D, hD⟩ := h.exists_frameDeriv_le V.isLocalFrameOn hSl hc fun k t t' y ht ht' =>
    congrArg star (hSt k t t' y ht ht').1
  refine ⟨4 * (B + 2 * D), max r c, fun x hx => ?_⟩
  have hx1 : c < τ x := (le_max_right _ _).trans_lt hx
  have hx2 : r < τ x := (le_max_left _ _).trans_lt hx
  refine ⟨fun i => ?_, ?_⟩
  · have h1 : ‖v x‖ = 1 := by
      have h2 := congrArg norm (hv.mul_self x)
      rw [norm_mul, norm_neg, norm_one] at h2
      nlinarith [norm_nonneg (v x)]
    have h2 := norm_frameDeriv_pairTurn_le (e := V.frame) (f := f) (u := fun x => star (S.left x))
      (v := fun x => star (S.right x)) (s := v) (x := x) (hSl1 x) (hSr1 x) h1 (fun _ => rfl) hSl
      hv.contMDiff (fun j => hB j x) (fun j => hD j x hx1) i
    rw [← hJι'] at h2
    have h3 := mfderiv_comp_apply x (hJ.mdifferentiableAt (x := ι x) (by simp))
      (hι.contMDiff.mdifferentiableAt (x := x) (by simp)) (f i x)
    rw [hιf x hx1] at h3
    exact (congrArg (norm : ℍ[ℝ] → ℝ) h3).symm.trans_le h2
  · have : Nonempty V := ⟨x⟩
    have hO : IsOpen {x | c < τ x} := isOpen_lt continuous_const h.contMDiff.continuous
    obtain ⟨j, h1, -, h2, h3, h4⟩ := exists_openPartialHomeomorph_of_injOn hO hι.injective.injOn
      fun x _ => hι.isLocalDiffeomorph x
    have hj : IsFrameIdentification f Y.frame j := ⟨h3, h4, fun x hx i => by
      rw [h2]
      exact hιf x (h1.subset hx) i⟩
    have h5 := leftCommutator_comp (he := Y.isLocalFrameOn) (he' := hf) hj hJ
      (s' := fun x => star (S.left x) * v x * star (star (S.left x))) (fun x _ => by
        rw [h2]
        exact congrFun hJι' x) (h1.symm ▸ hx1 : x ∈ j.source)
    rw [h2] at h5
    rw [h5]
    exact leftCommutator_pairTurn hSl1 hSr1 (v := fun x => star (S.right x)) (fun _ _ => rfl)
      hv.contMDiff (hJι' ▸ hJ.comp hι.contMDiff) (hr x hx2)

namespace IsFilling

variable {V W : Piece (Fin 2 → ℤˣ) pairTwist} {U : Opens W}
  {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U} {m : W.restrict U hU → V} {τ : V → ℝ}

/-- **A piece whose other ends are filled is a twisted space.** -/
theorem exists_twistedSpace (hm : IsFilling m τ) {n : ℕ}
    {Φ : Fin n → TorusEnd V.frame (Fin 2 → ℤˣ)} (h : IsTorusTime τ Φ)
    (hd : ∀ z ∉ U, ∃ (y : W) (hy : y ∈ U), Joined z y ∧ ∀ t, ∃ x, t < τ x ∧ Joined (m ⟨y, hy⟩) x)
    {v : V → ℍ[ℝ]} (hv : IsEndField v τ) {w : W → ℍ[ℝ]} (hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ w)
    (hw1 : ∀ x, w x * w x = -1) (hwG : ∀ (g : Fin 2 → ℤˣ) x, w (g • x) = w x)
    (hmw : CarriesField m (fun x => w x.1) v) :
    ∃ (Y : TwistedSpace) (ι : V → Y.toPiece) (s : W → Y.toPiece) (c : ℝ), Y.card = n ∧ IsPart ι ∧
      IsPart s ∧ CarriesField ι v Y.complexField ∧ CarriesField s w Y.complexField ∧
      (∀ x (hx : x ∈ U), ι (m ⟨x, hx⟩) = s x) ∧
      (∀ x y, ι x = s y → ∃ hy : y ∈ U, m ⟨y, hy⟩ = x) ∧ (∀ z, z ∈ range ι ∨ z ∈ range s) ∧
      (∀ x, Y.time (ι x) = lateTime (τ x - c)) ∧
      ∀ x, c < τ x → ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
        mfderiv (𝓡 4) (𝓡 4) ι x (V.frame i x) = ∑ j, A i j • Y.toPiece.frame j (ι x) := by
  classical
  obtain ⟨T, hT, hTv⟩ := hmw
  obtain ⟨Y, ι, s, S, R, b, hι, hs, hSι, hRs, hιs, hιs', hY, hSp, hSt⟩ := hm.exists_piece h hd hT
  set c : ℝ := max b 0
  have hc : 0 ≤ c := le_max_right _ _
  have hbc : b ≤ c := le_max_left _ _
  have hY' : ∀ z, z ∈ range ι ∨ ∃ x ∉ U, s x = z := fun z => by
    rcases hY z with hz | ⟨x, rfl⟩
    · exact Or.inl hz
    · by_cases hx : x ∈ U
      · exact Or.inl ⟨_, (hιs x hx).1⟩
      · exact Or.inr ⟨x, hx, rfl⟩
  -- the time
  obtain ⟨σ, hσι, hσs, hσ⟩ := exists_function hι.injective hι.isLocalDiffeomorph hs.injective
    hs.isLocalDiffeomorph hY (J := 𝓘(ℝ)) (f := fun x => lateTime (τ x - c))
    (g := fun x => if hx : x ∈ U then lateTime (τ (m ⟨x, hx⟩) - c) else -1) (fun x y hxy => by
      obtain ⟨hy, rfl⟩ := hιs' x y hxy
      rw [dif_pos hy]) (contDiff_lateTime.comp_contMDiff (h.contMDiff.sub contMDiff_const))
    fun x => by
      by_cases hx : x ∈ U
      · exact contMDiffAt_dite (f := fun x => lateTime (τ (m x) - c))
          (contDiff_lateTime.comp_contMDiff
            ((h.contMDiff.comp hm.isPart.contMDiff).sub contMDiff_const)) _ hx
      · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hm.eventually_le.filter_mono (nhds_le_nhdsSet hx)] with y hy
        split_ifs with h1
        · exact lateTime_of_nonpos (by linarith [hy h1])
        · rfl
  have hσι' : ∀ x, σ (ι x) = lateTime (τ x - c) := hσι
  have hσs' : ∀ x ∉ U, σ (s x) = -1 := fun x hx => (hσs x).trans (dif_neg hx)
  -- the complex structure
  have hstar : ∀ {M : Piece (Fin 2 → ℤˣ) pairTwist} {a b : M → ℍ[ℝ]},
      ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ a → ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ b →
        ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (a x) * b x * a x := fun ha hb =>
    contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
      ((conjugation.contDiff.comp_contMDiff ha).prodMk_space hb)).prodMk_space ha)
  obtain ⟨J, hJι, hJs, hJ⟩ := exists_function hι.injective hι.isLocalDiffeomorph hs.injective
    hs.isLocalDiffeomorph hY (J := 𝓘(ℝ, ℍ[ℝ])) (f := fun x => star (S.left x) * v x * S.left x)
    (g := fun x => star (R.left x) * w x * R.left x) (fun x y hxy => by
      obtain ⟨hy, rfl⟩ := hιs' x y hxy
      have h1 : v (m ⟨y, hy⟩) = star (T.left ⟨y, hy⟩) * w y * T.left ⟨y, hy⟩ := hTv ⟨y, hy⟩
      simp only [(hιs y hy).2, h1, star_mul, mul_assoc]) (hstar S.contMDiff_left hv.contMDiff)
      (hstar R.contMDiff_left hw)
  have hJ1 : ∀ z, J z * J z = -1 := fun z => by
    rcases hY z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hJι, conj_mul_self (S.norm_left x) (hv.mul_self x)]
    · rw [hJs, conj_mul_self (R.norm_left x) (hw1 x)]
  have hJG : ∀ (g : Fin 2 → ℤˣ) z, J (g • z) = J z := fun g z => by
    rcases hY z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [← hι.map_smul, hJι, hJι, S.left_smul, hv.smul]
    · rw [← hs.map_smul, hJs, hJs, R.left_smul, hwG]
  -- the frame far out
  have hSm : ∀ x, b < τ x → S.matrix x = pairTurn (S.left x) (S.right x) := fun x hx => by
    rw [SpinTurn.matrix, hSp x hx, one_mul]
  have hτk : ∀ k t y, 0 < t → τ ((Φ k).toFun (t + (c + 2), y)) = t + (c + 2) := fun k t y ht =>
    h.height k _ y (by linarith)
  have hSk : ∀ k t y, 0 < t → S.matrix ((Φ k).toFun (t + (c + 2), y)) =
      S.matrix ((Φ k).toFun (1 + (c + 2), y)) := fun k t y ht => by
    have h1 := hSt k (t + (c + 2)) (1 + (c + 2)) y (by linarith) (by linarith)
    rw [hSm _ (by rw [hτk k t y ht]; linarith), hSm _ (by rw [hτk k 1 y one_pos]; linarith), h1.1,
      h1.2]
  let Ψ : Fin n → TorusEnd Y.frame (Fin 2 → ℤˣ) := fun k =>
    ((Φ k).after (c := c + 2) (by linarith)).turnedMap hι.contMDiff hι.injective hι.map_smul
      (A := fun y => S.matrix ((Φ k).toFun (1 + (c + 2), y))) (fun i j => by
        have h1 : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 4) ∞ fun y => (Φ k).toFun (1 + (c + 2), y) :=
          (Φ k).contMDiffOn_toFun.comp_contMDiff (contDiff_prodMk_right _).contMDiff fun _ =>
            show 0 < 1 + (c + 2) by linarith
        exact contMDiff_iff_contDiff.1 ((S.contMDiff_matrix i j).comp h1)) (fun y => by
        rw [hSm _ (by rw [hτk k 1 y one_pos]; linarith)]
        exact pairTurn_mem (S.norm_left _) (S.norm_right _)) fun t y i ht =>
        (hSι i ((Φ k).toFun (t + (c + 2), y))).trans (by rw [hSk k t y ht]; rfl)
  have hΨ : IsEndSystem σ Ψ := by
    refine ⟨⟨hσ, fun g z => ?_, fun k t y ht => ?_, fun z hz => ?_, fun k l t x y ht hkl => ?_⟩,
      fun r => ?_⟩
    · rcases hY' z with ⟨x, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [← hι.map_smul, hσι', hσι', h.smul]
      · rw [← hs.map_smul, hσs' x hx, hσs' _ fun h1 => hx (by simpa using hU g⁻¹ _ h1)]
    · show σ (ι ((Φ k).toFun (t + (c + 2), y))) = t
      rw [hσι', hτk k t y ht, lateTime_of_ge (by linarith)]
      ring
    · rcases hY' z with ⟨x, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [hσι'] at hz ⊢
        have h1 := lateTime_pos_iff.1 hz
        obtain ⟨k, y, hy⟩ := h.exists_eq x (by linarith)
        refine ⟨k, y, congrArg ι ?_⟩
        show (Φ k).toFun (lateTime (τ x - c) + (c + 2), y) = x
        rw [lateTime_of_ge h1.le, show τ x - c - 2 + (c + 2) = τ x by ring, hy]
      · rw [hσs' x hx] at hz
        linarith
    · exact h.disjoint k l _ x y (by linarith) (hι.injective hkl)
    · have := Manifold.locallyCompact_of_finiteDimensional (M := W) (𝓡 4)
      obtain ⟨K, hK, hUK⟩ := exists_compact_superset hm.isCompact_compl
      refine ((hK.image hs.contMDiff.continuous).union ((hm.isCompact (|r| + 1 + 2 + c)
        isOpen_interior hUK).image hι.contMDiff.continuous)).of_isClosed_subset
          (isClosed_le hσ.continuous continuous_const) fun z hz => ?_
      rcases hY' z with ⟨x, rfl⟩ | ⟨x, hx, rfl⟩
      · by_cases h1 : ∃ (y : W) (hy : y ∈ U), y ∈ interior K ∧ m ⟨y, hy⟩ = x
        · obtain ⟨y, hy, hyK, rfl⟩ := h1
          exact Or.inl ⟨y, interior_subset hyK, ((hιs y hy).1).symm⟩
        · refine Or.inr ⟨x, ⟨?_, fun y hy hyK h2 => h1 ⟨y, hy, hyK, h2⟩⟩, rfl⟩
          have h2 : lateTime (τ x - c) ≤ r := (hσι' x).symm.trans_le hz
          have h3 := (lateTime_lt_iff (c := |r| + 1) (by positivity)).1
            (h2.trans_lt ((le_abs_self r).trans_lt (lt_add_one _)))
          linarith
      · exact Or.inl ⟨x, interior_subset (hUK hx), rfl⟩
  obtain ⟨C, r, hr⟩ := hv.exists_far h hι hSι (fun x hx t => hSp x (hbc.trans_lt hx) t) hc
    (fun k t t' y ht ht' => hSt k t t' y (hbc.trans_lt ht) (hbc.trans_lt ht')) hJ hJι
  have hfar : ∀ z, max r 0 < σ z → ∃ x, ι x = z ∧ r < τ x := fun z hz => by
    rcases hY' z with ⟨x, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [hσι'] at hz
      have h1 := lateTime_pos_iff.1 ((le_max_right _ _).trans_lt hz)
      rw [lateTime_of_ge h1.le] at hz
      exact ⟨x, rfl, by linarith [le_max_left r 0]⟩
    · rw [hσs' x hx] at hz
      linarith [le_max_right r 0]
  have hJc : IsComplexField Y.isLocalFrameOn (Fin 2 → ℤˣ) J :=
    hΨ.isComplexField hJ hJ1 hJG (C := C) (r := max r 0) (fun i z hz => by
      obtain ⟨x, rfl, hx⟩ := hfar z hz
      exact (hr x hx).1 i) fun z hz => by
        obtain ⟨x, rfl, hx⟩ := hfar z hz
        exact (hr x hx).2
  exact ⟨Y.toTwistedSpace hΨ hJc, ι, s, c, rfl, hι, hs, ⟨S, hSι, hJι⟩, ⟨R, hRs, hJs⟩,
    fun x hx => (hιs x hx).1, hιs', hY, hσι, fun x hx => ⟨S.matrix x, by
      rw [hSm x (hbc.trans_lt hx)]
      exact pairTurn_mem (S.norm_left x) (S.norm_right x), fun i => hSι i x⟩⟩

end IsFilling

end Piece

end FurtherProofs.PropertyP
