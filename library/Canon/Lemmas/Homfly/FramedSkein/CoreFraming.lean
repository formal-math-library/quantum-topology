/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.LinkingFunctional
import Canon.Lemmas.Homfly.FramedSkein.Spanning.CoreMem
import Canon.Lemmas.Skein.TwistLinking

/-!
# Links of the same cores in a manifold embedded in space

Let `T` be an orientation preserving embedding of a three-manifold in space and let the framing
parameter `a` be a unit.  Then `a ^ (- w) • [L]`, where `4π w` is the total linking integral of
the image of the bands of `L`, depends only on the cores of `L`, up to families of core systems.

## Main results

* `Homfly.FramedSkein.mk_eq_zpow_smul_of_isCoreFamily`: the comparison of two such links.
-/

open Set Skein Function
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.FramedSkein

open Manifold.Orientation (euclidean)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R]
  {T : M → EuclideanSpace ℝ (Fin 3)}

/-- Isotopic links have images of the same total linking integral. -/
theorem totalLinkingIntegral_comp_eq_of_isotopic (hT : ContMDiff I (𝓡 3) ∞ T) (hTi : Injective T)
    (hTo : o.Preserves (euclidean 3) T) {L L' : OrientedFramedLink I M} (h : L.Isotopic L') :
    totalLinkingIntegral (fun i p => T (L.2.1 i p)) =
      totalLinkingIntegral (fun i p => T (L'.2.1 i p)) := by
  induction h with
  | rel L L' h =>
    obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := h
    exact totalLinkingIntegral_eq_of_isotopy (L'.2.2.comp_of_preserves hT hTi hTo) σ
      (F := fun u i p => T (F u i p)) (fun i => hT.comp (hF i))
      (fun u hu => (hfam u hu).comp_of_preserves hT hTi hTo) he
      (by simp only [h0]) fun i s t => congrArg T (h1 i s t)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A positive twist of the framing adds `4π` to the total linking integral of the image. -/
theorem totalLinkingIntegral_comp_update (hT : ContMDiff I (𝓡 3) ∞ T) (hTi : Injective T)
    (hTo : o.Preserves (euclidean 3) T) {n : ℕ} {b : Fin n → ℝ × ℝ → M} {k : Fin n}
    {g : ℝ × ℝ → M} (h : IsFramingTwistAt o b k g) :
    totalLinkingIntegral (fun i p => T (Function.update b k g i p)) =
      totalLinkingIntegral (fun i p => T (b i p)) + 4 * Real.pi := by
  have he : bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  have h1 := h.comp_append hT hTi hTo (IsBandFamily.of_fin_zero Fin.elim0) (by simp [he])
  have e : ∀ c : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      Fin.append c (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) = c := fun c => by
    funext i
    exact Fin.append_left c Fin.elim0 i
  rw [e] at h1
  rw [← update_comp_left T b k g]
  exact totalLinkingIntegral_update_of_isFramingTwistAt h1

/-- **Cores and self-linking determine the class.** Two links whose cores are joined by a family
of core systems differ by the power of `a` which is the difference of the linking numbers of
their images in space. -/
theorem mk_eq_zpow_smul_of_isCoreFamily [T2Space M] (hE : Module.finrank ℝ E = 3) (a : Rˣ) (z δ : R)
    (hT : ContMDiff I (𝓡 3) ∞ T) (hTi : Injective T) (hTo : o.Preserves (euclidean 3) T) {n : ℕ}
    {C : ℝ → Fin n → ℝ → M} (hC : Fibred.IsCoreFamily I C) {b b' : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b') (h0 : ∀ i s, b i (s, 0) = C 0 i s)
    (h1 : ∀ i s, b' i (s, 0) = C 1 i s) {w w' : ℤ}
    (hw : totalLinkingIntegral (fun i p => T (b i p)) = 4 * Real.pi * w)
    (hw' : totalLinkingIntegral (fun i p => T (b' i p)) = 4 * Real.pi * w') :
    mk o (a : R) z δ b' hb' = ((a ^ (w' - w) : Rˣ) : R) • mk o (a : R) z δ b hb := by
  choose ν hν using fun L : OrientedFramedLink I M =>
    (L.2.2.comp_of_preserves hT hTi hTo).exists_int_totalLinkingIntegral
  have hν' : ∀ {m : ℕ} {c : Fin m → ℝ × ℝ → M} (hc : IsBandFamily I c) {k : ℤ},
      totalLinkingIntegral (fun i p => T (c i p)) = 4 * Real.pi * k → ν ⟨m, c, hc⟩ = k :=
    fun hc k hk => by
      exact_mod_cast mul_left_cancel₀ (by positivity) ((hν ⟨_, _, hc⟩).symm.trans hk)
  let f : OrientedFramedLink I M → FramedSkein o (a : R) z δ :=
    fun L => ((a ^ (-ν L) : Rˣ) : R) • mk o (a : R) z δ L.2.1 L.2.2
  have hiso : ∀ L L', OrientedFramedLink.Isotopic L L' → f L = f L' := fun L L' h => by
    simp only [f]
    rw [mk_congr o (a : R) z δ (b := L.2.1) (b' := L'.2.1) (hb := L.2.2) (hb' := L'.2.2)
      (Quotient.sound h), show ν L = ν L' from hν' L.2.2
        ((totalLinkingIntegral_comp_eq_of_isotopic hT hTi hTo h).trans (hν L'))]
  have htw : ∀ (m : ℕ) (c : Fin m → ℝ × ℝ → M) (k : Fin m) (g : ℝ × ℝ → M)
      (hc : IsBandFamily I c) (hg : IsBandFamily I (Function.update c k g)),
      IsFramingTwistAt o c k g → f ⟨m, _, hg⟩ = f ⟨m, c, hc⟩ := fun m c k g hc hg h => by
    simp only [f]
    have hk := totalLinkingIntegral_comp_update hT hTi hTo h
    rw [mk_twist hc hg h, hν' hg (k := ν ⟨m, c, hc⟩ + 1) (by push_cast; linarith [hν ⟨m, c, hc⟩]),
      smul_smul, ← Units.val_mul, ← zpow_add_one]
    congr 3
    ring
  obtain ⟨b₁, -, hb₁, -, e₁, -, hnum⟩ :=
    (Fibred.coresCarried_of_isCoreFamily hC).1 b ⟨bandSet b, n, b, hb, rfl⟩ hb rfl h0
  have key : f ⟨n, b, hb⟩ = f ⟨n, b', hb'⟩ := (hiso _ _ hnum).trans
    (OrientedFramedLink.apply_eq_of_core_eq o hE hiso htw hb₁ hb'
      fun i s => (h1 i s).trans (e₁ i s).symm)
  simp only [f, hν' hb hw, hν' hb' hw'] at key
  rw [zpow_sub, ← zpow_neg, Units.val_mul, mul_smul, key, smul_smul, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]

end Homfly.FramedSkein
