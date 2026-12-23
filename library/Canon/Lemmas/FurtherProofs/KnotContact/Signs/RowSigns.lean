/-
The signs of discs near a row.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChainSign
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NeckGluing
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RowMotions

/-!
# The signs of discs near a row

The linear problem of a disc near a row of discs is chained from those of the discs of the row, with
motions of the domain as unknowns.  So its sign is the product of the signs of these discs, up to
the sign of the determinant of their equations on the solutions and on the motions of the hanging
discs.

## Main results

* `KnotContact.IsSignedRow.exists_sign_eq`

Role: lemma.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {ν : Type*} {m K : ℕ} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν}
  {N : Phase → Phase} {W : Fin (m + 1) → RowDisc ν} {r : Fin (m + 1) → Vec}
  {r' : ∀ i, Fin (W i).arity → Vec} {C₀ : Fin (m + 1) → EndOperator}
  {C : ∀ i, Fin (W i).arity → EndOperator} {σ σ' : Fin (m + 1) → ℤˣ} {T : Target}
  {s : Fin K → Σ i, Fin (W i).arity} {F : FramedTarget} {x : ℕ → Fin K → ℝ} {u : ℕ → ℂ → Phase}
  {μ y t : ℕ → Fin (m + 1) → ℝ} {w : ℕ → Fin m → ℝ} {b : ℕ → ∀ i, Fin (W i).arity → ℝ}
  {v : ℕ → Fin (m + 1) → ℂ → Vec}

/-- The equations of a disc read fields in the open half plane, off its punctures. -/
theorem IsSignedRow.im_pos (h : IsSignedRow 𝒯 L R V N W r r' C₀ C σ) {i} {z : ℂ}
    (hz : z ∈ (W i).disc.readPoints) : 0 < z.im := by
  obtain ⟨j, hj⟩ := MarkedDisc.mem_readPoints.1 hz
  exact ((h.isSpread i).1.form_mem j z hj).1

theorem IsSignedRow.snd_map_ne_zero (h : IsSignedRow 𝒯 L R V N W r r' C₀ C σ) {i} {z : ℂ}
    (hz : z ∈ (W i).disc.readPoints) : ((W i).disc.map z).2 ≠ 0 :=
  (h.isEndDisc i).2.isBoundedCurve.toIsCurve.mapsTo
    ⟨fun a ha => (h.im_pos hz).ne' (by rw [ha, Complex.ofReal_im]), (h.im_pos hz).le⟩

/-- Discs near a row converge to its discs where their equations read them. -/
theorem IsSignedRow.tendsto_apply (h : IsSignedRow 𝒯 L R V N W r r' C₀ C σ)
    (hu : IsNearRow T L R V W s F x u μ y t w b) {i} {z : ℂ} (hz : z ∈ (W i).disc.readPoints) :
    (∀ᶠ n in atTop, (∀ j, Fin.succ j = i → t n i * ‖z‖ ≤ w n j) ∧
      ∀ j, Fin.castSucc j = i → w n j ≤ ‖y n i + t n i * z - y n j.succ‖) ∧
    Tendsto (fun n => scaleFibre (μ n i) (u n (y n i + t n i * z))) atTop
      (𝓝 ((W i).disc.map z)) := by
  have h1 := (hu.eventually_mem_region h.pos (h.im_pos hz) ‖z‖ i).mono fun n hn =>
    hn z le_rfl fun a => by simpa using Complex.im_le_norm (z - (W i).disc.point a)
  exact ⟨h1, (hu.level i).tendsto_apply (h.im_pos hz) h1 (h.snd_map_ne_zero hz)⟩

/-- **The signs of discs near a row.**  For fields `Θ` that move the places of the later discs and
dilate about them, the sign of a disc near the row is the product of those of its discs and of that
of the determinant of the equations of the discs. -/
theorem IsSignedRow.exists_sign_eq (h : IsSignedRow 𝒯 L R V N W r r' C₀ C σ)
    (hF : F.IsTame L ∧ F.SpansVelocities L) (hT : T ∈ 𝒯)
    (hu : IsNearRow T L R V W s F x u μ y t w b)
    (hs : ∀ l l', l < l' → (s l).1 < (s l').1 ∨ (s l).1 = (s l').1 ∧ ((s l).2 : ℕ) < (s l').2)
    (hs' : range s = {x | x.1 = Fin.last m ∨ (x.2 : ℕ) + 1 < (W x.1).arity})
    (hv : ∀ i, ∀ z ∈ (W i).disc.readPoints, Tendsto (fun n => v n i z) atTop (𝓝 0))
    (hσ' : ∀ i, 0 < ((σ' i : ℤ) : ℝ) * (Matrix.of fun a b => (W i).disc.read (W i).target a
      ((W i).target.symmetries (W i).disc.point (W i).disc.map (W i).dim b)).det) :
    ∀ᶠ n in atTop,
      let Q i := (W i).disc.levelForm N (W i).target (v n i) (u n) (t n i) (y n i) (μ n i)
      ∃ Θ : Fin m → Fin 2 → ℂ → Vec, (∀ j ε i, i ≤ j.castSucc → ∀ a, Q i a (Θ j ε) = 0) ∧
        (∀ j : Fin m, ∃ κ : ℝ, 0 < κ * V.action (W j.succ).top ∧ ∀ a,
          Q j.succ a (Θ j 0) =
            κ * Q j.succ a (F.motionField (x n) (u n) fun z => z - y n j.succ) ∧
          Q j.succ a (Θ j 1) = Q j.succ a (F.translationField (x n) (u n))) ∧
        ∀ (M : ℕ) (Ξ : Fin M → ℂ → Vec) (τ : ℤˣ) (hM : ∑ i, (W i).dim = M + m * 2),
          let C₁ l := C (s l).1 (s l).2
          F.HasSign (x n) (u n) (r 0) Ξ (C₀ 0) C₁ τ → (F.problem (x n) (u n) (r 0)).HasIndex M →
          (F.problem (x n) (u n) (r 0)).HasEnds (C₀ 0) C₁ →
          (∀ i, F.IsSolution (x n) (u n) (r 0) (Ξ i)) →
          F.IsSolution (x n) (u n) (r 0) (F.scalingField (x n) (u n)) →
          let A := Matrix.of fun i a => Q (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2
            (Fin.append Ξ (fun b => Θ b.divNat b.modNat) (Fin.cast hM a))
          A.det ≠ 0 ∧ ∀ τ₁ : ℤˣ, 0 < ((τ₁ : ℤ) : ℝ) * A.det →
            (∏ i, (-1) ^ ((W i).dim * ∑ l with (s l).1 < i, (C₁ l).index)) * ∏ i, σ i * σ' i =
              τ * τ₁ := by
  have hinj : Function.Injective s := fun l l' hl => by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · rcases hs _ _ h1 with h2 | h2
      exacts [h2.ne (by rw [hl]), h2.2.ne (by rw [hl])]
    · rcases hs _ _ h1 with h2 | h2
      exacts [h2.ne (by rw [hl]), h2.2.ne (by rw [hl])]
  obtain ⟨α, hα⟩ := h.isSetting.exists_isConicMap h.exists_exponent
  have hκ (i : ν) : α i ≠ 0 ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map i (a * z) = scaleFibre (a ^ α i) (V.map i z) :=
    ⟨left_ne_zero_of_mul (hα i).1.ne', (hα i).2.map_mul⟩
  choose hdet ρ' hρ' hcut using fun i => (h.isSigned i).2.exists_cutProblem
    (zero_lt_one.trans (h.isSigned i).1) h.isSetting (h.isTame i).1 (h.isTame i).2
    (h.isEndDisc i).1 (h.isSpread i).2 (h.isEndDisc i).2
    (κ := fun o => α (o.elim (W i).top (W i).ends)) (fun a => hκ ((W i).ends a)) (h.isCap i).1
    (h.isCap i).2
  choose f hf hf' using fun i => (W i).disc.exists_readForm (W i).target
  obtain ⟨ρ, h1, h2, hρ⟩ : ∃ ρ, (∀ i, ρ ∈ Ioo 0 (ρ' i)) ∧
      (∀ i, ρ ∈ Ioo 0 (FramedTarget.cutoffRadius (W i).disc.point)) ∧ 0 < ρ := by
    refine Eventually.exists (f := 𝓝[>] 0) ?_
    filter_upwards [eventually_all.2 fun i => Ioo_mem_nhdsGT (hρ' i), eventually_all.2 fun i =>
      Ioo_mem_nhdsGT (FramedTarget.cutoffRadius_pos (h.isSpread i).2.injective),
      self_mem_nhdsWithin] with ρ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let C₁ l := C (s l).1 (s l).2
  have hread (i) : (fun j ξ => (f i j).sum fun z ℓ => ℓ (ξ z)) = (W i).disc.read (W i).target :=
    funext₂ fun j ξ => (hf' i j ξ).symm
  have hsupp (i j) : ∀ z ∈ (f i j).support, z ∈ puncturedHalf (W i).disc.point := fun z hz => by
    have h5 : z ∈ ((W i).disc.form j).support := by
      rw [Finsupp.mem_support_iff] at hz ⊢
      exact fun h6 => hz (by rw [hf, h6, ContinuousLinearMap.zero_comp])
    have h6 := (h.isSpread i).1.form_mem j z h5
    refine ⟨h6.1.le, fun i hi => ?_⟩
    simp [hi] at h6
  have hρW (i a a') (ha : a ≠ a') : 4 * ρ < |(W i).disc.point a - (W i).disc.point a'| := by
    linarith [FramedTarget.four_mul_cutoffRadius_lt (h.isSpread i).2.injective a a' ha, (h2 i).2]
  let G := rowChain hs hs' α ρ r
  obtain ⟨t₁, ht₁, hglue⟩ := G.exists_hasSign (X := fun i => (W i).disc.marks) (e := C₀) (E := C)
    (r := r') (f := f) (σ := fun i => σ i * σ' i) (fun i => by
      obtain ⟨h5, h6, h7, h8⟩ := hcut i ρ (h1 i)
      exact ⟨⟨_, h5⟩, (h.isCap i).1, (h.isCap i).2, h6, by rw [hread]; exact h7,
        by rw [hread]; exact h8 _ (hσ' i), (W i).disc.isMarking,
        fun a => (W i).disc.ofReal_mem_marks.trans (exists_congr fun i => eq_comm)⟩)
    ⟨h.pos, fun i a ha => ⟨(h.link i a ha).1, (h.link i a ha).2.1⟩, fun i => ⟨_, mul_two _⟩⟩ hsupp
  obtain ⟨t₀, ht₀, hnear⟩ := hu.exists_isChained h hF.1.toIsComplex (fun i => (hκ i).1)
    (fun i => MarkedDisc.translationField_ne_zero (h.isSigned i).1 (hdet i)) hρ hρW hs hs'
  obtain ⟨t₂, ht₂, ht₂'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ht₀) (Ioo_mem_nhdsGT ht₁)).exists
  obtain ⟨η, hη, hglue⟩ := hglue t₂ ht₂'
  have hform (i) := MarkedDisc.eventually_isNearForm h.isSetting.isFamily h.isRetraction
    (h.isEndDisc i).1 (h.isTame i).1.toIsComplex (fun z hz => h.snd_map_ne_zero hz) (hv i)
    (fun z hz => (h.tendsto_apply hu hz).2) (hf i) hη
  filter_upwards [hnear t₂ ht₂ η hη, hu.eventually_isPlacedRow h.pos hinj hs' hρ hρW,
    eventually_all.2 hform, hu.eventually_rowMotion_eq h.pos hρ hρW
      (X := fun i => (W i).disc.readPoints) (fun i z hz a => by
        obtain ⟨j, hj⟩ := MarkedDisc.mem_readPoints.1 hz
        linarith [(h.isSigned i).2.form_mem j z hj a, (h2 i).2]) F α]
    with n hn hplaced hform hread Q
  let last (j : Fin m) : Fin (W j.castSucc).arity := ⟨_, Nat.sub_one_lt (h.pos j).ne'⟩
  have hlast (j : Fin m) : (last j : ℕ) + 1 = (W j.castSucc).arity := Nat.sub_add_cancel (h.pos j)
  let Θ := F.rowMotion W α ρ (y n) (t n) (b n) (x n) (u n)
  have hread₀ (a : Σ i, Fin (W i).arity) (ε i) (ha : a.1 < i → (a.2 : ℕ) + 1 < (W a.1).arity) (j) :
      Q i j (Θ a ε) = 0 := (MarkedDisc.levelForm_congr (ξ' := 0) (fun z hz =>
        (hread (x n) (u n) ε i z hz).1 a ha) j).trans (map_zero _)
  refine ⟨fun j => Θ ⟨j.castSucc, last j⟩,
    fun j ε i hij => hread₀ _ _ _ fun h5 => (h5.not_ge hij).elim,
    fun j => ⟨(α (W j.succ).top)⁻¹, ?_, fun a => ⟨?_, ?_⟩⟩, ?_⟩
  · have h5 := (hα (W j.succ).top).1
    have h6 := (hκ (W j.succ).top).1
    rw [← mul_pos_iff_of_pos_left (sq_pos_of_ne_zero h6)]
    field_simp
    exact h5
  · rw [← smul_eq_mul, ← map_smul, ← FramedTarget.motionField_smul, ← (h.link j _ (hlast j)).2.2]
    exact MarkedDisc.levelForm_congr (fun z hz =>
      (hread (x n) (u n) 0 _ z hz).2 j (last j) j.castSucc_lt_succ (hlast j)) a
  · exact MarkedDisc.levelForm_congr (fun z hz =>
      (hread (x n) (u n) 1 _ z hz).2 j (last j) j.castSucc_lt_succ (hlast j)) a
  intro M Ξ τ hM C₁ hsgn hind hends hsol hscal
  have hdisc := (hu.isEndDisc n).isDisc_self (hu.strictMono n) hu.acs_eq
  have hF' := hF.1.toIsComplex
  have hκ' (l) : α ((W (s l).1).ends (s l).2) ≠ 0 ∧ IsExpDecaying (-1) fun w =>
      F.field (x n) (u n) (fun z => fderivWithin ℝ (u n) upperHalf z (z - x n l))
        (x n l + Complex.exp w) -
          α ((W (s l).1).ends (s l).2) • F.radialField (x n) (u n) (x n l + Complex.exp w) :=
    ⟨(hκ _).1, (hu.isEndDisc n).isExpDecaying_dilation h.isSetting hT hF.1 hscal (hκ _).2 (hκ _).1⟩
  have hΘ (l ε) := hplaced.rowMotion_sub_mem (r := r 0) hdisc hF' hρ hF.2
    h.isSetting.isLagrangianCone hκ' l ε
  have hΘ' (a ε) := hplaced.exists_rowMotion_sub_mem (r := r 0) hdisc hF' hρ hF.2
    h.isSetting.isLagrangianCone hκ' a ε
  have hsm (a) := hdisc.contDiffOn_endVariation hF' a
  have hends' := hplaced.hasEnds (α := α) hdisc hF' hρ hends
  have hind' := hplaced.exists_hasIndex (α := α) hdisc hF' hρ hind
  have himg := F.image_rowPairs (x n) (u n) (r 0) Θ
  have hreg := hsgn.isRegular_of_pairs himg hsm s hΘ
  obtain ⟨hfr, hsg⟩ := hglue _ _ _ _ _ _ _ _ hn hind' hends' hreg (fun i a => Q i a)
    fun i a => hform i a _ _
  have hfree (l i) (hl : (s l).1 < i) : ((s l).2 : ℕ) + 1 < (W (s l).1).arity := by
    have h5 : s l ∈ range s := ⟨l, rfl⟩
    rw [hs'] at h5
    exact h5.resolve_left (hl.trans_le (Fin.le_last i)).ne
  exact hsgn.eq_of_pairs himg (rowPunctures hinj hs' h.pos) hind (h.isCap 0).1
    (fun l => (h.isCap (s l).1).2 (s l).2) hends hsm hsol rowPairs_pair hΘ (fun i => hΘ' _) hM
    (fun i l ε => hread₀ (s l) ε (finSigmaFinEquiv.symm i).1 (hfree l _) _) hends' hfr hsg

end KnotContact

end
