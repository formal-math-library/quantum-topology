/-
Regular retracts of nonsingular sets of pairs of subspaces are nonsingular.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cone.Variety
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Chart
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Regular
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Submanifold

/-!
# Retracts of nonsingular varieties

If regular maps `f : S → S'` and `g : S' → S` of sets of pairs of subspaces satisfy `f (g y) = y`
and `S` is nonsingular, then so is `S'`.  In particular being nonsingular does not depend on the
embedding.

## Main results

* `FurtherNotions.WeightFiltration.isNonsingularPair_iff_isSubmanifoldAt`.
* `FurtherNotions.WeightFiltration.isNonsingularPair_of_leftInverse`.
-/

open Module Module.Grassmannian Set Topology Filter

namespace FurtherNotions.WeightFiltration

variable {n a b n' a' b' : ℕ}
  {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
  {S' : Set (Grassmannian ℂ (Fin n' → ℂ) a' × Grassmannian ℂ (Fin n' → ℂ) b')}

/-- A set of pairs is nonsingular when its coframes form a submanifold. -/
theorem isNonsingularPair_iff_isSubmanifoldAt :
    IsNonsingularPair S ↔ ∀ A ∈ coframeSpace S, IsSubmanifoldAt (coframeSpace S) A := by
  refine forall₂_congr fun A hA => ⟨?_, ?_⟩
  · rintro ⟨U, r, g, hU, hAU, hg, hsurj, hSU⟩
    refine ⟨r, g, hg.contDiffAt (hU.mem_nhds hAU), hsurj A hAU, ?_⟩
    filter_upwards [hU.mem_nhds hAU] with B hB
    exact ⟨fun h => ((Set.ext_iff.1 hSU B).1 ⟨h, hB⟩).2,
      fun h => ((Set.ext_iff.1 hSU B).2 ⟨hB, h⟩).1⟩
  · rintro ⟨r, g, hg, hsurj, hmem⟩
    obtain ⟨u, hu, hgu⟩ := hg.contDiffOn le_rfl (by simp)
    obtain ⟨v, hv, hvo, hAv⟩ := mem_nhds_iff.1 (Filter.inter_mem hu hmem)
    have hgv : ContDiffOn ℂ 1 g v := hgu.mono fun x hx => (hv hx).1
    refine ⟨v ∩ fderiv ℂ g ⁻¹' {L | Function.Surjective L}, r, g,
      (hgv.continuousOn_fderiv_of_isOpen hvo le_rfl).isOpen_inter_preimage hvo
        isOpen_setOf_surjective, ⟨hAv, hsurj⟩, hgv.mono inter_subset_left, fun B hB => hB.2, ?_⟩
    ext B
    exact ⟨fun hB => ⟨hB.2, (hv hB.2.1).2.1 hB.1⟩, fun hB => ⟨(hv hB.1.1).2.2 hB.2, hB.1⟩⟩

/-- Holomorphic functions on a neighbourhood are continuously differentiable. -/
theorem contDiffAt_of_eventually {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {x : E} (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) : ContDiffAt ℂ 1 f x := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h
  exact ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hUo fun y hy =>
    (hU y hy).differentiableWithinAt).contDiffAt (hUo.mem_nhds hxU)).of_le (by simp)

/-- The value of a polynomial in the Plücker coordinates at a pair of families of rows. -/
noncomputable def evalRows (p : MvPolynomial ((Fin a → Fin n → ℂ) ⊕ (Fin b → Fin n → ℂ)) ℂ)
    (A : Fin a ⊕ Fin b → Fin n → ℂ) : ℂ :=
  MvPolynomial.eval (pairCoord (rowForm (A ∘ Sum.inl)) (rowForm (A ∘ Sum.inr))) p

/-- Near each coframe of a point, coframes of its image under a regular map to a Grassmannian are a
holomorphic function of the coframes. -/
theorem IsRegularMap.exists_rows {c : ℕ} {π : S → Grassmannian ℂ (Fin n' → ℂ) c}
    (hπ : IsRegularMap π) {s : S} {A : Fin a ⊕ Fin b → Fin n → ℂ} (hA : IsRows s.1 A) :
    ∃ G : (Fin a ⊕ Fin b → Fin n → ℂ) → Fin c → Fin n' → ℂ, Differentiable ℂ G ∧
      ∀ᶠ B in 𝓝 A, ∀ y : S, IsRows y.1 B → (π y).IsCoframe (rowForm (G B)) := by
  obtain ⟨χ₀, Φ, hχ₀, hΦ⟩ := hπ s
  obtain ⟨v, hv⟩ := hχ₀.exists_pluckerCoord_ne_zero
  have hd : ∀ p, Differentiable ℂ (evalRows (n := n) (a := a) (b := b) p) :=
    differentiable_pairCoord_eval
  refine ⟨fun B i j => evalRows (Φ i (Pi.single j 1)) B,
    differentiable_pi.2 fun i => differentiable_pi.2 fun j => hd _, ?_⟩
  have hne : evalRows (Matrix.of fun i j => Φ i (v j)).det A ≠ 0 := by
    obtain ⟨χ, hχ, -, hχs⟩ := hΦ s _ _ hA.1 hA.2
    obtain ⟨k, hk, hk'⟩ := exists_pluckerCoord_eq_mul (hχs rfl)
    rw [evalRows, eval_det_eq_pluckerCoord hχ, hk']
    exact mul_ne_zero hk hv
  filter_upwards [(hd _).continuous.continuousAt.eventually_ne hne] with B hB y hy
  obtain ⟨χ, hχ, hχ0, -⟩ := hΦ y _ _ hy.1 hy.2
  have hrow : rowForm (fun i j => evalRows (Φ i (Pi.single j 1)) B) = χ :=
    funext fun i => (Pi.basisFun ℂ (Fin n')).ext fun j => by
      rw [Pi.basisFun_apply, rowForm_single, hχ]
      rfl
  rw [hrow]
  refine isCoframe_of_pluckerCoord_ne_zero hχ0 (v := v) ?_
  rwa [evalRows, eval_det_eq_pluckerCoord hχ] at hB

/-- Near each coframe of a point, coframes of its image under a regular map are a holomorphic
function of the coframes. -/
theorem exists_differentiable_rows {f : S → S'} (hf : IsRegularPairMap S S' f) {s : S}
    {A : Fin a ⊕ Fin b → Fin n → ℂ} (hA : IsRows s.1 A) :
    ∃ G : (Fin a ⊕ Fin b → Fin n → ℂ) → Fin a' ⊕ Fin b' → Fin n' → ℂ, Differentiable ℂ G ∧
      ∀ᶠ B in 𝓝 A, ∀ y : S, IsRows y.1 B → IsRows (f y).1 (G B) := by
  obtain ⟨h₁, h₂⟩ := isRegularPairMap_iff.1 hf
  obtain ⟨G₁, hG₁, h₁⟩ := h₁.exists_rows hA
  obtain ⟨G₂, hG₂, h₂⟩ := h₂.exists_rows hA
  refine ⟨fun B => Sum.elim (G₁ B) (G₂ B), differentiable_pi.2 fun i => ?_, ?_⟩
  · rcases i with i | i
    · exact differentiable_pi.1 hG₁ i
    · exact differentiable_pi.1 hG₂ i
  · filter_upwards [h₁, h₂] with B h₁ h₂ y hy using ⟨h₁ y hy, h₂ y hy⟩

section Combine

variable {c : ℕ} {W : Grassmannian ℂ (Fin n → ℂ) c} {w B D : Fin c → Fin n → ℂ}

/-- The combinations of the rows `D` with the values of the rows `B` at `w` as coefficients. -/
noncomputable def combineRows (w B D : Fin c → Fin n → ℂ) : Fin c → Fin n → ℂ := fun i j =>
  ∑ k, rowForm B i (w k) * D k j

/-- The linear forms of the combined rows are the same combinations of the linear forms of `D`. -/
theorem rowForm_combineRows (w B D : Fin c → Fin n → ℂ) (i : Fin c) (u : Fin n → ℂ) :
    rowForm (combineRows w B D) i u = ∑ k, rowForm B i (w k) * rowForm D k u := by
  simp only [rowForm_apply (combineRows w B D), rowForm_apply D, combineRows, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- A coframe that is dual to `w` is recovered by its combinations with any coframe. -/
theorem combineRows_eq_self (hB : W.IsCoframe (rowForm B)) (hD : W.IsCoframe (rowForm D))
    (hw : ∀ i k, rowForm D i (w k) = if i = k then 1 else 0) : combineRows w B D = B := by
  funext i j
  have hmem : Pi.single j 1 - ∑ k, D k j • w k ∈ W.toSubmodule := by
    rw [hD.mem_iff]
    intro l
    simp [hw, rowForm_single]
  have h := hB.mem_iff.1 hmem i
  rw [map_sub, rowForm_single, sub_eq_zero, map_sum] at h
  rw [h, combineRows]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- Combinations of a coframe are a coframe when their values at `w` are independent. -/
theorem isCoframe_combineRows (hD : W.IsCoframe (rowForm D))
    (hw : ∀ i k, rowForm D i (w k) = if i = k then 1 else 0)
    (hB : pluckerCoord (rowForm B) w ≠ 0) : W.IsCoframe (rowForm (combineRows w B D)) := by
  refine isCoframe_of_pluckerCoord_ne_zero (v := w) (fun i u hu => ?_) ?_
  · rw [rowForm_combineRows]
    exact Finset.sum_eq_zero fun k _ => by rw [hD.mem_iff.1 hu k, mul_zero]
  · rwa [pluckerCoord, show (Matrix.of fun i j => rowForm (combineRows w B D) i (w j)) =
      Matrix.of fun i j => rowForm B i (w j) from Matrix.ext fun i j => by
        simp [rowForm_combineRows, hw]]

/-- The combined rows depend holomorphically on both families of rows. -/
theorem contDiff_combineRows (w : Fin c → Fin n → ℂ) :
    ContDiff ℂ 1 fun p : (Fin c → Fin n → ℂ) × (Fin c → Fin n → ℂ) => combineRows w p.1 p.2 := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [combineRows, rowForm_apply]
  fun_prop

/-- The rows dual to `w` depend holomorphically on the rows where the Plücker coordinate at `w` is
not zero. -/
theorem contDiffAt_dualRows (hB : pluckerCoord (rowForm B) w ≠ 0) :
    ContDiffAt ℂ 1 (dualRows w) B :=
  contDiffAt_of_eventually (((differentiable_pluckerCoord_rowForm w).continuous.continuousAt
    |>.eventually_ne hB).mono fun _ h => differentiableAt_dualRows h)

end Combine

/-- A regular retract of a nonsingular set of pairs is nonsingular. -/
theorem isNonsingularPair_of_leftInverse (hS : IsNonsingularPair S) {f : S → S'} {g : S' → S}
    (hf : IsRegularPairMap S S' f) (hg : IsRegularPairMap S' S g) (hfg : ∀ y, f (g y) = y) :
    IsNonsingularPair S' := by
  rw [isNonsingularPair_iff_isSubmanifoldAt] at hS ⊢
  rintro A ⟨W, hW, hA⟩
  obtain ⟨G, hG, hGr⟩ := exists_differentiable_rows hg (s := ⟨W, hW⟩) hA
  have hGA : IsRows (g ⟨W, hW⟩).1 (G A) := hGr.self_of_nhds _ hA
  have hmem : G A ∈ coframeSpace S := ⟨_, (g ⟨W, hW⟩).2, hGA⟩
  obtain ⟨ρ, hρ, hρS, hρid⟩ := (hS _ hmem).exists_retract hmem
  have hρA : ρ (G A) = G A := hρid.self_of_nhds hmem
  obtain ⟨F, hF, hFr⟩ := exists_differentiable_rows hf hGA
  -- coframes of the images, near `A`
  have hcd : ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂] {h : E₁ → E₂},
      Differentiable ℂ h → ∀ x, ContDiffAt ℂ 1 h x := fun hh x =>
    contDiffAt_of_eventually (Eventually.of_forall hh)
  have hH : ContDiffAt ℂ 1 (fun B => F (ρ (G B))) A :=
    (hcd hF _).comp A (hρ.comp A (hcd hG A))
  have hGt : Tendsto G (𝓝 A) (𝓝 (G A)) := hG.continuous.continuousAt
  have hρt : Tendsto (fun B => ρ (G B)) (𝓝 A) (𝓝 (G A)) := by
    have := hρ.continuousAt.tendsto
    rw [hρA] at this
    exact this.comp hGt
  have hHA : IsRows W (F (ρ (G A))) := by
    have := hFr.self_of_nhds _ hGA
    rwa [hfg, ← hρA] at this
  obtain ⟨w₁, hw₁⟩ := hA.1.exists_pluckerCoord_ne_zero
  obtain ⟨w₂, hw₂⟩ := hA.2.exists_pluckerCoord_ne_zero
  have hw₁' := (pluckerCoord_ne_zero_iff hA.1 hHA.1 w₁).1 hw₁
  have hw₂' := (pluckerCoord_ne_zero_iff hA.2 hHA.2 w₂).1 hw₂
  have hl : ∀ B, ContDiffAt ℂ 1 (fun B : Fin a' ⊕ Fin b' → Fin n' → ℂ => B ∘ Sum.inl) B :=
    hcd differentiable_comp_inl
  have hr : ∀ B, ContDiffAt ℂ 1 (fun B : Fin a' ⊕ Fin b' → Fin n' → ℂ => B ∘ Sum.inr) B :=
    hcd differentiable_comp_inr
  have hne₁ : ∀ᶠ B in 𝓝 A, pluckerCoord (rowForm (F (ρ (G B)) ∘ Sum.inl)) w₁ ≠ 0 :=
    (((differentiable_pluckerCoord_rowForm w₁).comp differentiable_comp_inl).continuous
      |>.continuousAt.comp hH.continuousAt).eventually_ne hw₁'
  have hne₂ : ∀ᶠ B in 𝓝 A, pluckerCoord (rowForm (F (ρ (G B)) ∘ Sum.inr)) w₂ ≠ 0 :=
    (((differentiable_pluckerCoord_rowForm w₂).comp differentiable_comp_inr).continuous
      |>.continuousAt.comp hH.continuousAt).eventually_ne hw₂'
  have hne₁' : ∀ᶠ B in 𝓝 A, pluckerCoord (rowForm (B ∘ Sum.inl)) w₁ ≠ 0 :=
    ((differentiable_pluckerCoord_rowForm w₁).comp differentiable_comp_inl).continuous
      |>.continuousAt.eventually_ne hw₁
  have hne₂' : ∀ᶠ B in 𝓝 A, pluckerCoord (rowForm (B ∘ Sum.inr)) w₂ ≠ 0 :=
    ((differentiable_pluckerCoord_rowForm w₂).comp differentiable_comp_inr).continuous
      |>.continuousAt.eventually_ne hw₂
  refine isSubmanifoldAt_of_retract ⟨W, hW, hA⟩ (r := fun B => Sum.elim
    (combineRows w₁ (B ∘ Sum.inl) (dualRows w₁ (F (ρ (G B)) ∘ Sum.inl)))
    (combineRows w₂ (B ∘ Sum.inr) (dualRows w₂ (F (ρ (G B)) ∘ Sum.inr)))) ?_ ?_ ?_
  · refine contDiffAt_pi.2 fun i => ?_
    rcases i with i | i
    · exact contDiffAt_pi.1 ((contDiff_combineRows w₁).contDiffAt.comp A
        ((hl A).prodMk ((contDiffAt_dualRows hw₁').comp A ((hl _).comp A hH)))) i
    · exact contDiffAt_pi.1 ((contDiff_combineRows w₂).contDiffAt.comp A
        ((hr A).prodMk ((contDiffAt_dualRows hw₂').comp A ((hr _).comp A hH)))) i
  · filter_upwards [hGt.eventually hρS, hρt.eventually hFr, hne₁, hne₂, hne₁', hne₂']
      with B ⟨W', hW', h'⟩ hF' h₁ h₂ h₁' h₂'
    have h := hF' ⟨W', hW'⟩ h'
    exact ⟨_, (f ⟨W', hW'⟩).2,
      isCoframe_combineRows (isCoframe_dualRows h.1 h₁) (rowForm_dualRows h₁) h₁',
      isCoframe_combineRows (isCoframe_dualRows h.2 h₂) (rowForm_dualRows h₂) h₂'⟩
  · filter_upwards [hGr, hGt.eventually hρid, hρt.eventually hFr, hne₁, hne₂]
      with B hG' hρ' hF' h₁ h₂ ⟨W', hW', hB⟩
    have hgB := hG' ⟨W', hW'⟩ hB
    have h := hF' (g ⟨W', hW'⟩) (by rwa [hρ' ⟨_, (g ⟨W', hW'⟩).2, hgB⟩])
    rw [hfg] at h
    rw [combineRows_eq_self hB.1 (isCoframe_dualRows h.1 h₁) (rowForm_dualRows h₁),
      combineRows_eq_self hB.2 (isCoframe_dualRows h.2 h₂) (rowForm_dualRows h₂)]
    exact Sum.elim_comp_inl_inr B

end FurtherNotions.WeightFiltration
