/-
Translations in time on the torus ends of a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.EndTube
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Identification

/-!
# Translations in time

The frame on a torus end does not change with the time.  So the translations in time are
identifications of open sets of the ends.

## Main result

* `FurtherProofs.PropertyP.IsTorusTime.exists_translation`: the translations.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Matrix

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

/-- The rows of an orthogonal matrix give back the vectors. -/
private theorem sum_smul_turn {X : Type*} [AddCommGroup X] [Module ℝ X]
    {T : Matrix (Fin 4) (Fin 4) ℝ} (hT : Tᵀ * T = 1) (w : Fin 4 → X) (k : Fin 4) :
    ∑ i, T i k • ∑ j, T i j • w j = w k := by
  have h1 (j : Fin 4) : ∑ i, T i k * T i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) k j := by
    rw [← hT, Matrix.mul_apply]
    rfl
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h1, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The frame in the coordinates of an end. -/
private theorem TorusEnd.exists_mfderiv_eq (Φ : TorusEnd e G) (x : Fin 3 → ℝ) (k : Fin 4) :
    ∃ v : ℝ × (Fin 3 → ℝ), ∀ t, 0 < t →
      mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (t, x) v = e k (Φ.toFun (t, x)) := by
  have hT : (Φ.turn x)ᵀ * Φ.turn x = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (Φ.turn_mem x)).1
  have hlen : ∀ i, (Fin.cons 1 Φ.length : Fin 4 → ℝ) i ≠ 0 := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using (Φ.length_pos i).ne'
  refine ⟨∑ i, Φ.turn x i k • ((Fin.cons 1 Φ.length : Fin 4 → ℝ) i)⁻¹ • endBasis i, fun t ht => ?_⟩
  let L : (ℝ × (Fin 3 → ℝ)) →L[ℝ] TangentSpace I (Φ.toFun (t, x)) :=
    mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (t, x)
  have h1 : ∀ i, L (Φ.turn x i k • ((Fin.cons 1 Φ.length : Fin 4 → ℝ) i)⁻¹ • endBasis i) =
      Φ.turn x i k • ∑ j, Φ.turn x i j • e j (Φ.toFun (t, x)) := fun i => by
    rw [map_smul, map_smul, show L (endBasis i) = _ from Φ.mfderiv_toFun t x i ht,
      inv_smul_smul₀ (hlen i)]
  show L _ = _
  rw [map_sum, Finset.sum_congr rfl fun i _ => h1 i]
  exact sum_smul_turn hT (fun j => e j (Φ.toFun (t, x))) k

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Equal points stay equal when the time passes. -/
private theorem IsTorusTime.toFun_add_eq (h : IsTorusTime τ Φ) {k l : κ} {t t' s : ℝ}
    {x y : Fin 3 → ℝ} (ht : 0 < t) (ht' : 0 < t') (hs : 0 < t + s)
    (hxy : (Φ k).toFun (t, x) = (Φ l).toFun (t', y)) :
    (Φ k).toFun (t + s, x) = (Φ l).toFun (t' + s, y) := by
  have h1 : t = t' := by rw [← h.height k t x ht, hxy, h.height l t' y ht']
  subst h1
  obtain rfl := h.disjoint k l t x y ht hxy
  exact ((Φ k).toFun_eq_iff _ _ _ _ hs hs).2
    ⟨rfl, (((Φ k).toFun_eq_iff _ _ _ _ ht ht).1 hxy).2⟩

/-- Near a point of an end the translation in time is a smooth function which carries the frame
along. -/
private theorem TorusEnd.exists_local_translation (Φ : TorusEnd e G)
    (he : IsLocalFrameOn I E ∞ e univ) {t s : ℝ} (ht : 0 < t) (hs : 0 < t + s) (x : Fin 3 → ℝ) :
    ∃ r : M → M, ContMDiffAt I I ∞ r (Φ.toFun (t, x)) ∧
      (∀ᶠ z in 𝓝 (Φ.toFun (t, x)), ∃ t' y, 0 < t' ∧ 0 < t' + s ∧ Φ.toFun (t', y) = z ∧
        Φ.toFun (t' + s, y) = r z) ∧
      ∀ i, mfderiv I I r (Φ.toFun (t, x)) (e i (Φ.toFun (t, x))) = e i (r (Φ.toFun (t, x))) := by
  set c : ℝ × (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ) := fun p => (p.1 + s, p.2)
  have hc : ContDiff ℝ ∞ c := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hf := Φ.isLocalDiffeomorphAt he (p := (t, x)) ht
  have hg' := Φ.isLocalDiffeomorphAt he (p := c (t, x)) hs
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I ∞ (Φ.toFun ∘ c) (t, x) :=
    hg'.contMDiffAt.comp (t, x) hc.contMDiff.contMDiffAt
  have hO : {p : ℝ × (Fin 3 → ℝ) | 0 < p.1 ∧ 0 < p.1 + s} ∈ 𝓝 (t, x) :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_const))).mem_nhds ⟨ht, hs⟩
  obtain ⟨r, hr, hrp, hz, hd⟩ := exists_transfer hf hg hO
  refine ⟨r, hr, hz.mono fun z => ?_, fun i => ?_⟩
  · rintro ⟨q, hq, h1, h2⟩
    exact ⟨q.1, q.2, hq.1, hq.2, h1, h2⟩
  · obtain ⟨v, hv⟩ := Φ.exists_mfderiv_eq x i
    have h1 : mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I (Φ.toFun ∘ c) (t, x) v =
        mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (t + s, x) v := by
      have h2 : HasFDerivAt c ((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))) (t, x) :=
        (hasFDerivAt_fst.add_const s).prodMk hasFDerivAt_snd
      rw [mfderiv_comp (t, x) (hg'.mdifferentiableAt (by simp))
        (hc.contMDiff.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, h2.fderiv]
      rfl
    have h3 := (congrArg (mfderiv I I r (Φ.toFun (t, x))) (hv t ht)).symm.trans
      ((hd v).trans (h1.trans (hv (t + s) hs)))
    refine h3.trans ?_
    show (e i (Φ.toFun (t + s, x)) : E) = e i (r (Φ.toFun (t, x)))
    rw [hrp]
    rfl

/-- **The translations in time** on the ends are identifications. -/
theorem IsTorusTime.exists_translation (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (s : ℝ) : ∃ σ : OpenPartialHomeomorph M M, IsFrameIdentification e e σ ∧
      (∀ x, x ∈ σ.source ↔ 0 < τ x ∧ 0 < τ x + s) ∧
      ∀ k t y, 0 < t → 0 < t + s → σ ((Φ k).toFun (t, y)) = (Φ k).toFun (t + s, y) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨OpenPartialHomeomorph.ofSet univ isOpen_univ, .ofSet isOpen_univ, fun x => hM.elim x,
      fun k t y _ _ => hM.elim ((Φ k).toFun (t, y))⟩
  set R : M → M → Prop := fun x y => ∃ k t v, 0 < t ∧ 0 < t + s ∧ (Φ k).toFun (t, v) = x ∧
    (Φ k).toFun (t + s, v) = y
  have h1 : ∀ x y y', R x y → R x y' → y = y' := by
    rintro _ _ _ ⟨k, t, v, ht, hs, rfl, rfl⟩ ⟨l, t', v', ht', hs', h1, rfl⟩
    exact h.toFun_add_eq ht ht' hs h1.symm
  have h2 : ∀ x x' y, R x y → R x' y → x = x' := by
    rintro _ _ _ ⟨k, t, v, ht, hs, rfl, rfl⟩ ⟨l, t', v', ht', hs', rfl, h1⟩
    have h2 := h.toFun_add_eq (s := -s) hs hs' (by simpa using ht) h1.symm
    simpa using h2
  obtain ⟨σ, hσ, hσs, hσR⟩ := exists_isFrameIdentification_of_relation (e := e) (e' := e) h1 h2
    (by
      rintro _ _ ⟨k, t, v, ht, hs, rfl, rfl⟩
      obtain ⟨r, hr, hz, hd⟩ := (Φ k).exists_local_translation he ht hs v
      exact ⟨r, hr, hz.mono fun z ⟨t', y, h1⟩ => ⟨k, t', y, h1⟩, hd⟩)
    (by
      rintro _ _ ⟨k, t, v, ht, hs, rfl, rfl⟩
      obtain ⟨r, hr, hz, -⟩ := (Φ k).exists_local_translation he hs (s := -s) (by simpa using ht) v
      refine ⟨r, hr, hz.mono fun z => ?_⟩
      rintro ⟨t', y, h1, h2, h3, h4⟩
      exact ⟨k, t' + -s, y, h2, by simpa using h1, h4, by simpa using h3⟩)
  refine ⟨σ, hσ, fun x => ?_, fun k t y ht hs => hσR _ _ ⟨k, t, y, ht, hs, rfl, rfl⟩⟩
  rw [hσs]
  constructor
  · rintro ⟨_, k, t, v, ht, hs, rfl, -⟩
    rw [h.height k t v ht]
    exact ⟨ht, hs⟩
  · rintro ⟨hx, hs⟩
    obtain ⟨k, v, hv⟩ := h.exists_eq x hx
    exact ⟨_, k, τ x, v, hx, hs, hv, rfl⟩

end FurtherProofs.PropertyP
