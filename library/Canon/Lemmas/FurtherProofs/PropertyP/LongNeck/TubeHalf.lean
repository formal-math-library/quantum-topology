/-
Pieces whose only end is a half cylinder, as halves of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderField
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.ProductTube
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe

/-!
# Halves from tubes

A piece which is compact up to one end with the coordinates of a half cylinder becomes a half of a
twisted space without torus ends when the frame is changed far out.  The end is squeezed to the part
where the frame stays, so the spin structure and the complex structure stay, too.

## Main results

* `FurtherProofs.PropertyP.IsCylinderMap.exists_squeeze`: the end of a piece is squeezed.
* `FurtherProofs.PropertyP.IsProductTube.exists_half`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- A later time on a product end has slope at most one. -/
theorem IsProductEnd.isNeckTimeFunction_late (h : IsProductEnd G f e τ A j)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) : IsNeckTimeFunction G e fun x => lateTime (τ x) where
  contMDiff := contDiff_lateTime.comp_contMDiff hτ
  smul g x := by
    rcases le_or_gt (τ x) 0 with hx | hx
    · rw [lateTime_of_nonpos hx, lateTime_of_nonpos]
      exact not_lt.1 fun h1 => hx.not_gt ((h.pos_smul_iff g x).1 h1)
    · obtain ⟨h1, h2⟩ := h.symm_smul g hx
      rw [← h.fst_symm h2, h1, h.fst_symm hx]
  abs_frameDeriv_le i x := by
    have h1 := hasDerivAt_lateTime (τ x)
    rw [frameDeriv_comp_real h1.differentiableAt (hτ.mdifferentiableAt (by simp)), h1.deriv]
    rcases le_or_gt (τ x) 0 with hx | hx
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, abs_zero]
      exact zero_le_one
    · obtain ⟨y, hy⟩ := h.isProductPart.isCylinder.exists_eq x hx
      have h2 : frameDeriv e i τ x = A y 0 i := by
        rw [← hy]
        exact h.isProductPart.isCylinder.frameDeriv_time isOpen_Ioi hτ hx y i
      rw [h2, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (abs_nonneg _)
        (entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 0 i)

end Time

section Squeeze

/-- The times on an end are squeezed. -/
private def squeezeTime (t s : ℝ) : ℝ :=
  s - (1 - Real.smoothTransition t) * Real.smoothTransition (4 * s - 2) * (s - 3 / 4)

private theorem contDiff_squeezeTime : ContDiff ℝ ∞ fun p : ℝ × ℝ => squeezeTime p.1 p.2 :=
  contDiff_snd.sub (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub
      contDiff_const))).mul (contDiff_snd.sub contDiff_const))

private theorem squeezeTime_of_le {s : ℝ} (hs : s ≤ 1 / 2) (t : ℝ) : squeezeTime t s = s := by
  rw [squeezeTime, Real.smoothTransition.zero_of_nonpos (x := 4 * s - 2) (by linarith), mul_zero,
    zero_mul, sub_zero]

private theorem squeezeTime_pos {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < squeezeTime t s := by
  have h1 : 0 ≤ (1 - Real.smoothTransition t) * Real.smoothTransition (4 * s - 2) :=
    mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
  have h2 : (1 - Real.smoothTransition t) * Real.smoothTransition (4 * s - 2) ≤ 1 :=
    mul_le_one₀ (sub_le_self _ (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  rw [squeezeTime]
  rcases le_total s (3 / 4) with h3 | h3
  · exact hs.trans_le (le_sub_self_iff _ |>.2 (mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.2 h3)))
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h3)]

private theorem squeezeTime_zero_lt (s : ℝ) : squeezeTime 0 s < 1 := by
  have h1 := Real.smoothTransition.nonneg (4 * s - 2)
  have h2 := Real.smoothTransition.le_one (4 * s - 2)
  rw [squeezeTime, Real.smoothTransition.zero, sub_zero, one_mul]
  rcases le_or_gt (3 / 4) s with hs | hs
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    linarith
  · nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [Nonempty N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {Φ : ℝ × N → M}

/-- **The end of a manifold is squeezed** to a part which does not go far out. -/
theorem IsCylinderMap.exists_squeeze (h : IsCylinderMap I J G (Ioi 0) Φ)
    (hc : IsClosed (Φ '' {p | 1 / 2 ≤ p.1})) :
    ∃ m : ℝ × M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ m ∧ (∀ x, m (1, x) = x) ∧
      (∀ (g : G) t x, m (t, g • x) = g • m (t, x)) ∧ ∀ x, m (0, x) ∉ Φ '' {p | 1 ≤ p.1} := by
  classical
  obtain ⟨j, hjs, hjt, hj, hj1, hj2⟩ := h.exists_chart isOpen_Ioi
  have hjm : ∀ p : ℝ × N, 0 < p.1 → p ∈ j.source := fun p hp => hjs ▸ ⟨hp, mem_univ _⟩
  have hsymm : ∀ p : ℝ × N, 0 < p.1 → j.symm (Φ p) = p := fun p hp => by
    rw [← hj, j.left_inv (hjm p hp)]
  let m : ℝ × M → M := fun q =>
    if q.2 ∈ j.target then Φ (squeezeTime q.1 (j.symm q.2).1, (j.symm q.2).2) else q.2
  have hm : ∀ t (p : ℝ × N), 0 < p.1 → m (t, Φ p) = Φ (squeezeTime t p.1, p.2) := fun t p hp => by
    have h1 : Φ p ∈ j.target := hjt ▸ ⟨p, hp, rfl⟩
    simp only [m, if_pos h1, hsymm p hp]
  have hm' : ∀ t, ∀ x ∉ Φ '' {p | 1 / 2 ≤ p.1}, m (t, x) = x := fun t x hx => by
    by_cases h1 : x ∈ j.target
    · rw [hjt] at h1
      obtain ⟨p, hp, rfl⟩ := h1
      rw [hm t p hp, squeezeTime_of_le (not_le.1 fun h2 => hx ⟨p, h2, rfl⟩).le]
    · exact if_neg h1
  refine ⟨m, fun q => ?_, fun x => ?_, fun g t x => ?_, fun x => ?_⟩
  · by_cases h1 : q.2 ∈ j.target
    · have h2 : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) ∞ (fun q : ℝ × M => j.symm q.2) q :=
        (hj2.contMDiffAt (j.open_target.mem_nhds h1)).comp q contMDiffAt_snd
      have h3 : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) ∞
          (fun q : ℝ × M => (squeezeTime q.1 (j.symm q.2).1, (j.symm q.2).2)) q :=
        (contDiff_squeezeTime.contDiffAt.comp_contMDiffAt
          (f := fun q : ℝ × M => (q.1, (j.symm q.2).1))
          (contMDiffAt_fst.prodMk_space (contMDiffAt_fst.comp q h2))).prodMk
            (contMDiffAt_snd.comp q h2)
      have h4 : 0 < (j.symm q.2).1 := by
        have h5 := j.map_target h1
        rw [hjs] at h5
        exact h5.1
      refine ((h.contMDiffAt isOpen_Ioi (p := (squeezeTime q.1 (j.symm q.2).1, (j.symm q.2).2))
        (squeezeTime_pos h4 q.1)).comp q h3).congr_of_eventuallyEq ?_
      filter_upwards [(j.open_target.preimage continuous_snd).mem_nhds h1] with r hr
      exact if_pos hr
    · have h2 : q.2 ∉ Φ '' {p | 1 / 2 ≤ p.1} := fun ⟨p, hp, h3⟩ => h1 (hjt ▸
        ⟨p, show 0 < p.1 from one_half_pos.trans_le hp, h3⟩)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hc.isOpen_compl.preimage continuous_snd).mem_nhds h2] with r hr
      exact hm' r.1 r.2 hr
  · by_cases h1 : x ∈ j.target
    · rw [hjt] at h1
      obtain ⟨p, hp, rfl⟩ := h1
      rw [hm 1 p hp, squeezeTime, Real.smoothTransition.one, sub_self, zero_mul, zero_mul, sub_zero]
    · exact if_neg h1
  · by_cases h1 : x ∈ j.target
    · rw [hjt] at h1
      obtain ⟨p, hp, rfl⟩ := h1
      rw [← h.smul g p.1 p.2 hp, hm t p hp, hm t (p.1, g • p.2) hp,
        h.smul g _ _ (squeezeTime_pos hp t)]
    · have h2 : g • x ∉ j.target := fun h2 => by
        rw [hjt] at h1 h2
        obtain ⟨p, hp, h3⟩ := h2
        exact h1 ⟨(p.1, g⁻¹ • p.2), hp, by rw [h.smul g⁻¹ _ _ hp, h3, inv_smul_smul]⟩
      exact (if_neg h2).trans (congrArg (g • ·) (if_neg h1).symm)
  · rintro ⟨p, hp, h1⟩
    have hp0 : 0 < p.1 := one_pos.trans_le hp
    by_cases h2 : x ∈ j.target
    · rw [hjt] at h2
      obtain ⟨r, hr, rfl⟩ := h2
      rw [hm 0 r hr] at h1
      have h3 := h.injOn hp0 (squeezeTime_pos hr 0) h1
      have h4 : p.1 = squeezeTime 0 r.1 := congrArg Prod.fst h3
      exact (squeezeTime_zero_lt r.1).not_ge (h4 ▸ hp)
    · rw [show m (0, x) = x from if_neg h2] at h1
      exact h2 (hjt ▸ ⟨p, hp0, h1⟩)

end Squeeze

section Half

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {q : (Fin 2 → ℤˣ) → ℍ[ℝ]}
  {P : Piece (Fin 2 → ℤˣ) pairTwist} {Φ : ℝ × N → P}

/-- **A piece with one end** which is a half cylinder is a half without torus ends if its frame is
changed far out.  Its new time is a function of the time `τ` of the end. -/
theorem IsProductTube.exists_half (h : IsProductTube (𝓡 4) J (Fin 2 → ℤˣ) Φ)
    (hc : IsCompact (Φ '' {p | 1 < p.1})ᶜ) (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f q)
    (hpos : ∀ p : ℝ × N, 0 < p.1 → 0 < (Matrix.of fun i k => P.isLocalFrameOn.coeff k (Φ p)
      (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p))).det)
    {τ : P → ℝ} (hτ : ∀ p : ℝ × N, 0 < p.1 → τ (Φ p) = p.1)
    (hτ' : ∀ x, 0 < τ x → x ∈ Φ '' {p | 0 < p.1}) :
    ∃ (A : N → Matrix (Fin 4) (Fin 4) ℝ) (R : TwistedHalf f A fun _ => unitI) (ι : R.toPiece → P),
      R.card = 0 ∧ (R.complexField = fun _ => unitI) ∧ Piece.IsPart ι ∧ Function.Surjective ι ∧
      Piece.CarriesField ι (fun _ => unitI) (fun _ => unitI) ∧
      (∀ t y, 0 < t → ι (R.neck (t, y)) = Φ (t + 6, y)) ∧
      ∀ x, R.neckTime x = lateTime (lateTime (τ (ι x) - 2)) := by
  obtain ⟨j, hjs, hjt, hj, hj1, hj2⟩ := h.exists_chart isOpen_Ioi
  obtain ⟨e', he', ht', hpos', heq, A, k, hk, hk'⟩ :=
    h.exists_isProductEnd P.isLocalFrameOn P.isTwist hf ht hpos hτ hτ'
  have hlate : ∀ {τ : P → ℝ} {k : OpenPartialHomeomorph (ℝ × N) P},
      IsProductEnd (Fin 2 → ℤˣ) f e' τ A k → ∃ n : OpenPartialHomeomorph (ℝ × N) P,
        IsProductEnd (Fin 2 → ℤˣ) f e' (fun x => lateTime (τ x)) A n ∧
          ∀ t y, n (t, y) = k (t + 2, y) := fun hk => by
    simpa using hk.exists_later 0
  obtain ⟨n₁, hn₁, hn₁'⟩ := hlate hk
  obtain ⟨n, hn, hn'⟩ := hlate hn₁
  -- the time is smooth
  have hσ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => lateTime (τ x - 2) := fun x => by
    by_cases h1 : x ∈ j.target
    · have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (fun x => (j.symm x).1) x :=
        contMDiffAt_fst.comp x (hj2.contMDiffAt (j.open_target.mem_nhds h1))
      refine ((contDiff_lateTime.comp (contDiff_id.sub (contDiff_const
        (c := (2 : ℝ))))).contDiffAt.comp_contMDiffAt (g := fun t => lateTime (t - 2))
          h2).congr_of_eventuallyEq ?_
      filter_upwards [j.open_target.mem_nhds h1] with y hy
      have h3 := j.map_target hy
      rw [hjs] at h3
      show lateTime (τ y - 2) = lateTime ((j.symm y).1 - 2)
      rw [← hτ _ h3.1, ← hj, j.right_inv hy]
    · have h2 : x ∉ Φ '' {p | 1 ≤ p.1} := fun ⟨p, hp, h3⟩ => h1 (hjt ▸
        ⟨p, show 0 < p.1 from one_pos.trans_le hp, h3⟩)
      refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(h.isClosed_image 1 one_pos).isOpen_compl.mem_nhds h2] with y hy
      refine lateTime_of_nonpos ?_
      by_contra! h3
      obtain ⟨p, hp, rfl⟩ := hτ' y (by linarith)
      rw [hτ p hp] at h3
      exact hy ⟨p, by show 1 ≤ p.1; linarith, rfl⟩
  have hN := hn₁.isNeckTimeFunction_late hσ
  obtain ⟨m, hm, hm1, hmG, hm0⟩ := h.toIsCylinderMap.exists_squeeze
    (h.isClosed_image (1 / 2) one_half_pos)
  have hpart : Piece.IsPart (X := P.reframe he' ht') (Y := P) (id : P → P) :=
    P.isPart_reframe he' ht' fun x => ⟨_, mem_positiveFrames_iff.1 (hpos' x), fun k =>
      (sum_frameVectors P.isLocalFrameOn e' x k).symm⟩
  refine ⟨A, {
    toPiece := P.reframe he' ht'
    time := fun _ => -1
    card := 0
    ends := fun k => k.elim0
    neckTime := fun x => lateTime (lateTime (τ x - 2))
    neck := n
    complexField := fun _ => unitI
    isProductEnd := hn
    isNeckTimeFunction := hN
    contMDiff_time := contMDiff_const
    time_smul := fun _ _ => rfl
    time_toFun := fun k => k.elim0
    exists_toFun_eq := fun _ h => absurd h (by norm_num)
    eq_of_toFun_eq := fun k => k.elim0
    time_eq_of_neckTime := fun _ _ => rfl
    neckTime_eq_of_time := fun _ h => absurd h (by norm_num)
    isCompact_le := fun r => ?_
    contMDiff_complexField := contMDiff_const
    complexField_mul_self := fun _ => unitI_mul_self
    complexField_smul := fun _ _ => rfl
    complexField_neck := fun _ _ _ => rfl
    exists_bound := ⟨0, fun i x => ?_⟩
    exists_leftCommutator_eq_zero := ⟨0, fun _ h => absurd h (by norm_num)⟩ }, id, rfl, rfl, hpart,
    Function.surjective_id, ?_, fun t y ht => ?_, fun _ => rfl⟩
  · have h1 : IsCompact (Φ '' (Icc 1 (|r| + 7) ×ˢ univ)) :=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (h.contMDiffOn.continuousOn.mono fun p hp => show 0 < p.1 from one_pos.trans_le hp.1.1)
    refine (hc.union h1).of_isClosed_subset (isClosed_const.inter (isClosed_le
      hN.contMDiff.continuous continuous_const)) fun x hx => ?_
    by_cases h2 : x ∈ Φ '' {p | 1 < p.1}
    · obtain ⟨p, hp, rfl⟩ := h2
      refine Or.inr ⟨p, ⟨⟨le_of_lt hp, ?_⟩, mem_univ _⟩, rfl⟩
      by_contra! h3
      have h4 : lateTime (lateTime (τ (Φ p) - 2)) ≤ r := hx.2
      have h5 := abs_nonneg r
      rw [hτ p (one_pos.trans hp), lateTime_of_ge (t := p.1 - 2) (by linarith),
        lateTime_of_ge (by linarith)] at h4
      linarith [le_abs_self r]
    · exact Or.inl h2
  · rw [frameDeriv, mfderiv_const]
    exact norm_zero.le
  · refine hpart.carriesField_of_motion (m := m) hm hm1 hmG (fun x => ⟨1, fun t _ => ?_,
      fun i => ?_⟩) (u := fun _ => unitI) ⟨contMDiff_const, fun _ => unitI_mul_self, fun _ _ => rfl⟩
    · rw [← add_smul, sub_add_cancel, one_smul, Matrix.det_one]
      exact one_ne_zero
    · refine (congrArg (fun B => B (e' i (m (0, x)))) (mfderiv_id (M := P))).trans
        ((heq _ (hm0 x) i).trans ?_)
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rfl
  · show n (t, y) = _
    rw [hn', hn₁', hk', show t + 2 + 2 + 2 = t + 6 by ring]

end Half

end FurtherProofs.PropertyP
