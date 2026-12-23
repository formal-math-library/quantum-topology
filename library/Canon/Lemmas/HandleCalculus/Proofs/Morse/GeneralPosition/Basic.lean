import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex

/-!
# General position of pseudo-gradients

Every pseudo-gradient of a Morse function can be changed, off a closed set without critical
points, to one with linear zeros and no orbit from a zero to another one of equal or smaller
index.

## Main results

* `exists_isPseudoGradient_generic_of_flows`: general position where the changed fields have
  flows;
* `exists_isPseudoGradient_generic_of_isLinearZero`: a field with linear zeros is moved into
  general position, kept near its zeros.
-/

noncomputable section

open Set Filter Metric Function Module Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.GeneralPosition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {f : M → ℝ}

omit [T2Space M] in
/-- A pseudo-gradient linear in charts at the critical points has only linear zeros, with the
indices of the charts. -/
theorem exists_eq_of_isLinearZero {X : M → EuclideanSpace ℝ (Fin n)} (hX : IsPseudoGradient f X)
    {i : {p // IsCriticalPoint (𝓡 n) f p} → ℕ}
    {e : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hi : ∀ q, i q ≤ n) (hc : ∀ q, IsLinearChart X q.1 (i q) (e q)) {p : M} {k : ℕ}
    (hk : IsLinearZero X p k) :
    ∃ q : {p // IsCriticalPoint (𝓡 n) f p}, q.1 = p ∧ i q = k := by
  obtain ⟨χ, hχ⟩ := hk.exists_chart
  have hp : IsCriticalPoint (𝓡 n) f p :=
    hX.eq_zero_iff.1 ((hχ.eq_zero_iff hχ.mem_source).2 rfl)
  refine ⟨⟨p, hp⟩, rfl, IsLinearZero.unique ?_ hk⟩
  exact ⟨hi _, e ⟨p, hp⟩, (hc _).mem_atlas, (hc _).mem_source, (hc _).map_center,
    (hc _).differential_apply⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- Disjoint charts, off a given closed set, in which a pseudo-gradient with linear zeros is
linear at the critical points. -/
theorem exists_disjoint_linearCharts (hfin : {p | IsCriticalPoint (𝓡 n) f p}.Finite)
    {X : M → EuclideanSpace ℝ (Fin n)}
    (hlin : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ k, IsLinearZero X p k)
    {L : Set M} (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 n) f p → p ∉ L) :
    ∃ (i : {p // IsCriticalPoint (𝓡 n) f p} → ℕ)
      (e : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      (∀ q, i q ≤ n) ∧ (∀ q, IsLinearChart X q.1 (i q) (e q)) ∧
      (∀ q q', q ≠ q' → Disjoint (e q).source (e q').source) ∧
      ∀ q, Disjoint (e q).source L := by
  obtain ⟨W, hW, hdisW⟩ := hfin.t2_separation
  choose i hi using fun q : {p // IsCriticalPoint (𝓡 n) f p} => hlin q.1 q.2
  choose χ hχ using fun q => (hi q).exists_chart
  have hO : ∀ q : {p // IsCriticalPoint (𝓡 n) f p}, IsOpen (W q.1 ∩ Lᶜ) :=
    fun q => (hW q.1).2.inter hLc.isOpen_compl
  refine ⟨i, fun q => (χ q).restr (W q.1 ∩ Lᶜ), fun q => (hi q).1,
    fun q => (hχ q).congr (hO q) ⟨(hW q.1).1, hL q.1 q.2⟩ fun _ _ => rfl,
    fun q q' hne => ?_, fun q => ?_⟩
  · rw [(χ q).restr_source' _ (hO q), (χ q').restr_source' _ (hO q')]
    exact (hdisW q.2 q'.2 fun h => hne (Subtype.ext h)).mono
      (inter_subset_right.trans inter_subset_left) (inter_subset_right.trans inter_subset_left)
  · rw [(χ q).restr_source' _ (hO q)]
    exact disjoint_left.2 fun x hx => hx.2.2

/-- **General position with the field kept near the zeros, where changed fields have flows.**  A
pseudo-gradient with linear zeros, finitely many, is changed, away from its zeros and from a closed
set, to one none of whose orbits goes from a zero to another one of equal or smaller index. -/
theorem exists_isPseudoGradient_generic_of_flows (hf : IsMorseFunction (𝓡 n) f)
    (hfin : {p | IsCriticalPoint (𝓡 n) f p}.Finite)
    {X : M → EuclideanSpace ℝ (Fin n)} (hX : IsPseudoGradient f X)
    (hlin : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ k, IsLinearZero X p k)
    {L : Set M} (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 n) f p → p ∉ L)
    (hflow : ∀ R : M → EuclideanSpace ℝ (Fin n),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, R x⟩ : TangentBundle (𝓡 n) M)) →
      (∀ x ∈ L, R x = 0) → ∃ φ, IsFlowOf φ fun x => X x + R x) :
    ∃ X' : M → EuclideanSpace ℝ (Fin n), IsPseudoGradient f X' ∧ EqOn X' X L ∧
      (∀ p, IsCriticalPoint (𝓡 n) f p → ∀ᶠ x in 𝓝 p, X' x = X x) ∧
      (∀ p, X' p = 0 → ∃ k, IsLinearZero X' p k) ∧
      ∀ φ : ℝ → M → M, IsFlowOf φ X' → ∀ x p q i j, IsLinearZero X' p i → IsLinearZero X' q j →
        j ≤ i → Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) →
        x = q := by
  obtain ⟨i, e, hi, hc, hdis, heL⟩ := exists_disjoint_linearCharts hfin hlin hLc hL
  obtain ⟨R, e', -, hR0, -, hRn, hpg, -, hc', hno⟩ :=
    exists_add_forall_not_connected_of_flows hf hfin
    (G := fun l : Empty => l.elim) (fun l => l.elim)
    (V := fun _ : EuclideanSpace ℝ (Fin 0) => X) (U₀ := {0})
    (isSmoothFieldFamily_const hX.contMDiff_field)
    (singleton_nonempty 0) (fun _ _ => hX) (fun _ _ => hc) hdis fun R hR hR0 =>
      let ⟨φ, hφ⟩ := hflow R hR fun x hx => hR0 x fun q h => (heL q).notMem_of_mem_left h hx
      ⟨fun _ => φ, hφ.contMDiff.comp contMDiff_snd, fun _ _ => hφ⟩
  have hW := hpg 0 rfl
  refine ⟨fun x => X x + R x, hW, fun x hx => ?_, fun p hp => ?_, fun p hp => ?_,
    fun φ hφ x p q a b hp hq hba hta htb => ?_⟩
  · change X x + R x = X x
    rw [hR0 x fun q h => (heL q).notMem_of_mem_left h hx, add_zero]
  · filter_upwards [hRn ⟨p, hp⟩] with x hx
    rw [hx, add_zero]
  · have hc := hc' 0 rfl ⟨p, hW.eq_zero_iff.1 hp⟩
    exact ⟨_, hi _, _, hc.mem_atlas, hc.mem_source, hc.map_center, hc.differential_apply⟩
  · obtain ⟨qa, rfl, rfl⟩ := exists_eq_of_isLinearZero hW hi (hc' 0 rfl) hp
    obtain ⟨qb, rfl, rfl⟩ := exists_eq_of_isLinearZero hW hi (hc' 0 rfl) hq
    refine hno 0 rfl φ hφ x qa qb ?_ hta htb
    rw [finrank_euclideanSpace_fin]
    omega

variable [CompactSpace M]

/-- **General position with the field kept near the zeros.**  A pseudo-gradient with linear zeros
is changed, away from its zeros and from a closed set, to one none of whose orbits goes from a
zero to another one of equal or smaller index. -/
theorem exists_isPseudoGradient_generic_of_isLinearZero (hf : IsMorseFunction (𝓡 n) f)
    {X : M → EuclideanSpace ℝ (Fin n)} (hX : IsPseudoGradient f X)
    (hlin : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ k, IsLinearZero X p k)
    {L : Set M} (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 n) f p → p ∉ L) :
    ∃ X' : M → EuclideanSpace ℝ (Fin n), IsPseudoGradient f X' ∧ EqOn X' X L ∧
      (∀ p, IsCriticalPoint (𝓡 n) f p → ∀ᶠ x in 𝓝 p, X' x = X x) ∧
      (∀ p, X' p = 0 → ∃ k, IsLinearZero X' p k) ∧
      ∀ φ : ℝ → M → M, IsFlowOf φ X' → ∀ x p q i j, IsLinearZero X' p i → IsLinearZero X' q j →
        j ≤ i → Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) →
        x = q :=
  exists_isPseudoGradient_generic_of_flows hf hf.finite_setOf_isCriticalPoint hX hlin hLc hL
    fun _ hR _ => exists_isFlowOf (hX.contMDiff_field.add_section hR)

end HandleCalculus.GeneralPosition

end
