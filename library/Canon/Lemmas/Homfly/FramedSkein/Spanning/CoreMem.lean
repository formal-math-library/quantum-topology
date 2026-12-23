/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Skein.OrientedFraming
import Canon.Lemmas.Skein.Fibred.CoreFamily

/-!
# Membership in a submodule of the framed HOMFLYPT skein depends on the cores only

If the framing parameter `a` is a unit, a twist of a framing multiplies the class of a link by a
unit.  So whether the class lies in a given submodule depends only on the centre lines of the
bands, and on them only up to smooth families of core systems.

## Main results

* `Homfly.FramedSkein.mk_mem_iff_of_core_eq`: the same cores.
* `Homfly.FramedSkein.mk_mem_iff_of_isCoreFamily`: cores joined by a family of core systems.
* `Homfly.FramedSkein.mk_mem_of_core_equiv`: cores numbered differently.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.FramedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R]
  {a z δ : R} {S : Submodule R (FramedSkein o a z δ)}

/-- For a unit `a` membership of the class of a link in a submodule depends on its cores only. -/
theorem mk_mem_iff_of_core_eq (ha : IsUnit a) (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0)) :
    mk o a z δ b hb ∈ S ↔ mk o a z δ b' hb' ∈ S := by
  refine iff_of_eq (OrientedFramedLink.apply_eq_of_core_eq
    (f := fun L => mk o a z δ L.2.1 L.2.2 ∈ S) o hE (fun L L' h => ?_)
    (fun n b k g hb hg h => ?_) hb hb' hcore)
  · rw [mk_congr o a z δ (b := L.2.1) (b' := L'.2.1) (hb := L.2.2) (hb' := L'.2.2)
      (Quotient.sound h)]
  · rw [mk_twist hb hg h, eq_iff_iff]
    obtain ⟨u, rfl⟩ := ha
    exact Submodule.smul_mem_iff_of_isUnit S u.isUnit

/-- For a unit `a` links whose cores are joined by a family of core systems are both in a given
submodule or both outside it. -/
theorem mk_mem_iff_of_isCoreFamily (ha : IsUnit a) (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {C : ℝ → Fin n → ℝ → M} (hC : Fibred.IsCoreFamily I C)
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h0 : ∀ i s, b i (s, 0) = C 0 i s) (h1 : ∀ i s, b' i (s, 0) = C 1 i s) :
    mk o a z δ b hb ∈ S ↔ mk o a z δ b' hb' ∈ S := by
  obtain ⟨b₁, -, hb₁, -, e₁, -, hnum⟩ :=
    (Fibred.coresCarried_of_isCoreFamily hC).1 b ⟨bandSet b, n, b, hb, rfl⟩ hb rfl h0
  rw [mk_congr o a z δ (b' := b₁) (hb' := hb₁) (Quotient.sound hnum)]
  exact mk_mem_iff_of_core_eq ha hE hb₁ hb' fun i s => (h1 i s).trans (e₁ i s).symm

/-- For a unit `a` links with the same cores, numbered differently, are both in a given submodule
or both outside it. -/
theorem mk_mem_of_core_equiv (ha : IsUnit a) (hE : Module.finrank ℝ E = 3) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → M} {b' : Fin m → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (e : Fin n ≃ Fin m) (hcore : ∀ i s, b' (e i) (s, 0) = b i (s, 0))
    (h : mk o a z δ b hb ∈ S) : mk o a z δ b' hb' ∈ S := by
  rw [← mk_congr o a z δ (OrientedLinkClass.mk_eq_of_reindex (hb'.reindex e.injective) hb' e
    fun _ => rfl)]
  exact (mk_mem_iff_of_core_eq ha hE hb (hb'.reindex e.injective) hcore).1 h

end Homfly.FramedSkein
