/-
Framed links with the same centre lines, or with isotopic centre lines.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Defs
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.Fibred.CoreFamily
import Canon.Lemmas.Skein.Fibred.Reparam

/-!
# Framed links with the same set of core points

The class of a framed link in the Kauffman bracket skein module is determined, up to a power of
`-A³`, by the set of the points of its centre lines, and by the isotopy class of the centre lines.

## Main results

* `FurtherProofs.SkeinFloer.exists_hasCoreSet`: every core system has a framing.
* `FurtherProofs.SkeinFloer.exists_zpow_smul_mk_eq_of_hasCoreSet`: two framed links with the same
  set of core points.
* `FurtherProofs.SkeinFloer.exists_zpow_smul_mk_eq_of_isCoreFamily`: two framed links whose cores
  are the two ends of a smooth family.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Every core system of a three-manifold is the system of the centre lines of a framed link. -/
theorem exists_hasCoreSet [T2Space M] (hE : Module.finrank ℝ E = 3) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) : ∃ L : FramedLink I M, HasCoreSet L {x | ∃ i s, c i s = x} := by
  obtain ⟨b, hb, hbc⟩ := hc.exists_isBandFamily hE
  exact ⟨⟨_, n, b, hb, rfl⟩, n, b, hb, rfl, fun x => by simp only [hbc]; rfl⟩

/-- **Framed links with the same core points.**  Two framed links of a three-manifold whose centre
lines form the same set have the same class in the skein module up to a power of `-A³`. -/
theorem exists_zpow_smul_mk_eq_of_hasCoreSet [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {S : Set M}
    {L L' : FramedLink I M} (h : HasCoreSet L S) (h' : HasCoreSet L' S) :
    ∃ k : ℤ, SkeinModule.mk o R A L' =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  obtain ⟨n, b, hb, hL, hS⟩ := h
  obtain ⟨n', b', hb', hL', hS'⟩ := h'
  have hc := isCoreSystem_of_isBandFamily hb
  have hc' := isCoreSystem_of_isBandFamily hb'
  -- the framed link `L` has the centre lines of `L'`, after a change of parameters
  obtain ⟨τ, θ, hθ, hθ', hcomp, hsub⟩ := hc.exists_reparam hc' (by
    ext x
    simp only [mem_iUnion, mem_range]
    exact (hS x).trans (hS' x).symm)
  refine exists_zpow_smul_mk_eq_of_core_eq o hE R A
    (isBandFamily_reparam hb τ hθ hθ' (fun j s => ?_) ?_) hb' hcomp
    (hL.trans (bandSet_reparam hb.2.1 τ fun j u => ?_).symm) hL'
  · exact (hc.2.2.2.1 (τ j) (τ j) (θ j s) (θ j (s + 1))
      ((hcomp j s).symm.trans ((hc'.2.1 j s).symm.trans (hcomp j (s + 1))))).2
  · rintro j s s' ⟨k, hk⟩
    refine (hc'.2.2.2.1 j j s s' ((hcomp j s).trans (Eq.trans ?_ (hcomp j s').symm))).2
    rw [hk]
    exact (hc.apply_add_intCast (τ j) (θ j s) k).symm
  · obtain ⟨s, hs⟩ := hsub j (mem_range_self u)
    exact ⟨s, (hc.2.2.2.1 (τ j) (τ j) u (θ j s) (hs.symm.trans (hcomp j s))).2⟩

/-- **Framed links with isotopic centre lines.**  Two framed links of a three-manifold whose centre
lines are the two ends of a smooth family of core systems have the same class in the skein module
up to a power of `-A³`. -/
theorem exists_zpow_smul_mk_eq_of_isCoreFamily [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C) {L L' : FramedLink I M}
    (h : HasCoreSet L {x | ∃ i s, C 0 i s = x}) (h' : HasCoreSet L' {x | ∃ i s, C 1 i s = x}) :
    ∃ k : ℤ, SkeinModule.mk o R A L' =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  obtain ⟨b, hb, hbc⟩ := (hC.2 0 (left_mem_Icc.2 zero_le_one)).exists_isBandFamily hE
  obtain ⟨b', K', hb', hK', hbc', hiso, -⟩ :=
    (coresCarried_of_isCoreFamily hC).1 b ⟨_, n, b, hb, rfl⟩ hb rfl hbc
  obtain ⟨k, hk⟩ := exists_zpow_smul_mk_eq_of_hasCoreSet o hE R A h
    (L' := ⟨_, n, b, hb, rfl⟩) ⟨n, b, hb, rfl, fun x => by simp only [hbc]; rfl⟩
  obtain ⟨k', hk'⟩ := exists_zpow_smul_mk_eq_of_hasCoreSet o hE R A (L := K')
    ⟨n, b', hb', hK', fun x => by simp only [hbc']; rfl⟩ h'
  exact ⟨k' + k, by
    rw [hk', ← SkeinModule.mk_eq_of_isotopic o R A hiso, hk, smul_smul, zpow_add, Units.val_mul]⟩

end FurtherProofs.SkeinFloer
