/-
Functions with square roots on the same branched double cover.
-/
import Canon.Lemmas.Manifold.EquationSystem
import Canon.Lemmas.Manifold.SquareFactor
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots

/-!
# A branched double cover determines the equation

Two complex functions which have square roots on the same branched double cover differ by a smooth
factor without zeros, or by such a factor and complex conjugation.

## Main result

* `FurtherProofs.Orbifold.IsRootAt.isConformalAt`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N]

/-- A function and a map to a vector space as coordinates. -/
private theorem exists_inverse {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {w : N → ℂ}
    {s : N → T} {y : N}
    (h : IsLocalDiffeomorphAt I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, T)) ∞ (fun u => (w u, s u)) y) :
    ∃ k : T × ℂ → N, k (s y, w y) = y ∧ (∀ᶠ u in 𝓝 y, k (s u, w u) = u) ∧
      ∀ᶠ q in 𝓝 (s y, w y), ContMDiffAt 𝓘(ℝ, T × ℂ) I ∞ k q ∧ s (k q) = q.1 ∧ w (k q) = q.2 := by
  refine ⟨fun q => h.localInverse (q.2, q.1), h.localInverse_left_inv h.localInverse_mem_target,
    h.localInverse_eventuallyEq_left, ?_⟩
  have h1 : ContMDiff 𝓘(ℝ, T × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, T)) ∞ fun q : T × ℂ => (q.2, q.1) :=
    contDiff_snd.contMDiff.prodMk contDiff_fst.contMDiff
  filter_upwards [h1.continuous.continuousAt (h.localInverse.open_source.mem_nhds
    h.localInverse_mem_source)] with q hq
  have h2 := h.localInverse_right_inv hq
  exact ⟨(h.localInverse_contMDiffOn.contMDiffAt (h.localInverse.open_source.mem_nhds hq)).comp q
    h1.contMDiffAt, congrArg Prod.snd h2, congrArg Prod.fst h2⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

/-- A function with a surjective derivative is no product of two functions with a common zero. -/
private theorem ne_zero_of_surjective {g a b : M → ℂ} {x : M}
    (hg : Surjective (mfderiv J 𝓘(ℝ, ℂ) g x)) (ha : MDifferentiableAt J 𝓘(ℝ, ℂ) a x)
    (hb : MDifferentiableAt J 𝓘(ℝ, ℂ) b x) (h : ∀ᶠ z in 𝓝 x, g z = a z * b z) (hb0 : b x = 0) :
    a x ≠ 0 := fun ha0 => by
  obtain ⟨v, hv⟩ := hg (1 : ℂ)
  have h1 : a x * _ + b x * _ = (1 : ℂ) := (congrArg (fun D : F →L[ℝ] ℂ => D v)
    ((ha.hasMFDerivAt.mul hb.hasMFDerivAt).congr_of_eventuallyEq h).mfderiv).symm.trans hv
  rw [ha0, hb0, zero_mul, zero_mul, add_zero] at h1
  exact zero_ne_one h1

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] [FiniteDimensional ℝ F]
  [J.Boundaryless] [IsManifold J ∞ M] {p : N → M} {f g : M → ℂ} {w v : N → ℂ} {y : N}

/-- **Functions with square roots on the same double cover** differ by a factor. -/
theorem IsRootAt.isConformalAt (h : IsRootAt I J p f w y) (h' : IsRootAt I J p g v y)
    (hd : finrank ℝ E = finrank ℝ F)
    (hf : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f x)
    (hf' : f (p y) = 0 → Surjective (mfderiv J 𝓘(ℝ, ℂ) f (p y)))
    (hg : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ g x)
    (hg' : g (p y) = 0 → Surjective (mfderiv J 𝓘(ℝ, ℂ) g (p y))) :
    IsConformalAt J g f (p y) := by
  have h1 : f (p y) = 0 ↔ g (p y) = 0 :=
    not_iff_not.1 ((h.exists_injOn_iff hd hf hf').symm.trans (h'.exists_injOn_iff hd hg hg'))
  by_cases h0 : f (p y) = 0
  swap
  · exact .of_ne_zero hg hf (h1.not.1 h0) h0
  obtain ⟨m, hm⟩ := exists_finrank_eq_add_two (hf' h0)
  obtain ⟨t, ht, ht0⟩ := exists_coordinates hm (hf' h0)
  have hdf := hf.self_of_nhds.mdifferentiableAt (by simp)
  obtain ⟨k, hk, hk1, hk2⟩ := exists_inverse (isLocalDiffeomorphAt_prodMk hm hf ht ht0)
  obtain ⟨l, hl, hl1, hl2⟩ := exists_inverse (h.isLocalDiffeomorphAt (hd.trans hm) hdf ht ht0)
  have hw : w y = 0 := by simpa [h0] using h.eventually_sq.self_of_nhds
  rw [h0] at hk hk2
  simp only [hw, Function.comp_apply] at hl hl2
  let G : EuclideanSpace ℝ (Fin m) × ℂ → ℂ := fun q => g (k q)
  let W : EuclideanSpace ℝ (Fin m) × ℂ → ℂ := fun q => v (l q)
  have hkc : Tendsto k (𝓝 (t (p y), 0)) (𝓝 (p y)) := by
    simpa only [ContinuousAt, hk] using hk2.self_of_nhds.1.continuousAt
  have hlc : Tendsto l (𝓝 (t (p y), 0)) (𝓝 y) := by
    simpa only [ContinuousAt, hl] using hl2.self_of_nhds.1.continuousAt
  have hpc := h.eventually_contMDiffAt_proj.self_of_nhds.continuousAt
  have hG : ∀ᶠ q in 𝓝 (t (p y), 0), ContDiffAt ℝ ∞ G q := by
    filter_upwards [hk2, hkc.eventually hg] with q h2 h3
    exact contMDiffAt_iff_contDiffAt.1 (h3.comp q h2.1)
  have hW : ∀ᶠ q in 𝓝 (t (p y), 0), ContDiffAt ℝ ∞ W q := by
    filter_upwards [hl2, hlc.eventually h'.eventually_contMDiffAt] with q h2 h3
    exact contMDiffAt_iff_contDiffAt.1 (h3.comp q h2.1)
  have hWG : ∀ᶠ q in 𝓝 (t (p y), 0), W q ^ 2 = G (q.1, q.2 ^ 2) := by
    filter_upwards [hl2, hlc.eventually h'.eventually_sq, hlc.eventually h.eventually_sq,
      hlc.eventually (hpc.eventually hk1)] with q h2 h3 h4 h5
    rw [← h4, h2.2.2, h2.2.1] at h5
    exact h3.trans (congrArg g h5).symm
  -- the derivative of the second root in the direction of the first
  have hW' (c : ℂ) (hc : fderiv ℝ W (t (p y), 0) (0, c) = 0) : c = 0 := by
    obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin m) × ℂ →L[ℝ] E,
        HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℂ) I l (t (p y), 0) L :=
      ⟨_, (hl2.self_of_nhds.1.mdifferentiableAt (by simp)).hasMFDerivAt⟩
    have key {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {s : N → T}
        {r : EuclideanSpace ℝ (Fin m) × ℂ → T} {D : EuclideanSpace ℝ (Fin m) × ℂ →L[ℝ] T}
        (hs : MDifferentiableAt I 𝓘(ℝ, T) s y) (hr : HasFDerivAt r D (t (p y), 0))
        (e : ∀ᶠ q in 𝓝 (t (p y), 0), s (l q) = r q) :
        mfderiv I 𝓘(ℝ, T) s y (L (0, c)) = D (0, c) := by
      have h2 : HasMFDerivAt I 𝓘(ℝ, T) s (l (t (p y), 0)) (mfderiv I 𝓘(ℝ, T) s y) :=
        hl.symm ▸ hs.hasMFDerivAt
      have h3 := hasMFDerivAt_unique ((h2.comp _ hL).congr_of_eventuallyEq
        (e.mono fun _ h => h.symm)) hr.hasMFDerivAt
      exact congrArg (fun D : EuclideanSpace ℝ (Fin m) × ℂ →L[ℝ] T => D (0, c)) h3
    have hp := h.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp)
    have htd := ht.self_of_nhds.mdifferentiableAt (by simp)
    have h2 : mfderiv I 𝓘(ℝ, ℂ) w y (L (0, c)) = c :=
      key (h.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)) hasFDerivAt_snd
        (hl2.mono fun _ h => h.2.2)
    have h3 : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (t ∘ p) y (L (0, c)) = 0 :=
      key (htd.comp y hp) hasFDerivAt_fst (hl2.mono fun _ h => h.2.1)
    have h4 : mfderiv I 𝓘(ℝ, ℂ) v y (L (0, c)) = 0 :=
      (key (h'.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp))
        (hW.self_of_nhds.differentiableAt (by simp)).hasFDerivAt (.of_forall fun _ => rfl)).trans hc
    rw [mfderiv_comp y htd hp] at h3
    have h5 : 2 * w y * c = 0 := by rw [hw, mul_zero, zero_mul]
    rw [h'.eq_zero _ (ht0 _ ((h.two_mul_eq hdf h2 rfl).symm.trans h5) h3) h4] at h2
    exact h2.symm.trans (map_zero _)
  have hB {B : EuclideanSpace ℝ (Fin m) × ℂ → ℂ} (hB : ContDiff ℝ ∞ B) :
      ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun x => B (t x, f x)) x := by
    filter_upwards [ht, hf] with x h2 h3
    exact hB.contMDiff.contMDiffAt.comp x (h2.prodMk_space h3)
  have hk3 : Tendsto (fun x => (t x, f x)) (𝓝 (p y)) (𝓝 (t (p y), 0)) := by
    simpa only [ContinuousAt, h0] using
      ht.self_of_nhds.continuousAt.prodMk hf.self_of_nhds.continuousAt
  obtain ⟨B, hB1, hB2⟩ := exists_eq_mul_or_eq_mul_conj hG hW hWG hW'
  have key {r : M → ℂ} (hr : MDifferentiableAt J 𝓘(ℝ, ℂ) r (p y)) (hr0 : r (p y) = 0)
      (h2 : ∀ᶠ x in 𝓝 (p y), G (t x, f x) = B (t x, f x) * r x) :
      B (t (p y), f (p y)) ≠ 0 ∧ ∀ᶠ x in 𝓝 (p y), g x = B (t x, f x) * r x := by
    have h3 : ∀ᶠ x in 𝓝 (p y), g x = B (t x, f x) * r x := by
      filter_upwards [hk1, h2] with x h3 h4 using (congrArg g h3).symm.trans h4
    exact ⟨ne_zero_of_surjective (a := fun x => B (t x, f x)) (hg' (h1.1 h0))
      ((hB hB1).self_of_nhds.mdifferentiableAt (by simp)) hr h3 hr0, h3⟩
  obtain hB2 | hB2 := hB2
  · have h2 := key hdf h0 (hk3.eventually hB2)
    exact ⟨fun x => B (t x, f x), hB hB1, h2.1, .inl h2.2⟩
  · have h2 := key ((contMDiffAt_complex_conj hf.self_of_nhds).mdifferentiableAt (by simp))
      (by simp [h0]) (hk3.eventually hB2)
    exact ⟨fun x => B (t x, f x), hB hB1, h2.1, .inr h2.2⟩

end FurtherProofs.Orbifold
