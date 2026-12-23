/-
A framed link which crosses a thickened torus in two strands comes from framed links which miss it.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Mirror

/-!
# Two strands across a thickened torus

A framed link crosses a thickened torus in an oriented three-manifold in two vertical strands.  At
an `A` which is no root of unity its class in the skein module is a combination of classes of framed
links which miss one of the tori: one strand can be led round the torus on either side of the other
one, the two results are isotopic, and up to such combinations they are different multiples of the
framed link.

## Main results

* `FurtherProofs.SkeinFloer.mk_mem_splitSpan`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}

/-- **Two strands across a thickened torus.**  Let `π` cover a thickened torus in an oriented
three-manifold, and let the centre lines of a framed link run through the slab of the heights from
`-1` to `1` in the two vertical lines over `(0, 0)` and `(1/2, 1/2)`.  Over a field, at an `A` which
is no root of unity, the class of the framed link is a linear combination of classes of framed links
which miss one of the tori of constant height. -/
theorem mk_mem_splitSpan [T2Space M] (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    {F : Type*} [Field F] {A : Fˣ} (hA : ∀ n > 0, A ^ n ≠ 1) (hπ : IsLatticeCover I π gridLattice)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {L : FramedLink I M} (hL : (L : Set M) = bandSet b) {S : Set M}
    {i₁ i₂ : Fin n} {t₁ v₁ t₂ v₂ : ℝ}
    (h : IsStrandPair I π S (fun i s => b i (s, 0)) i₁ i₂ t₁ v₁ t₂ v₂ (fun _ => (0, 0))
      fun _ => (1 / 2, 1 / 2)) :
    SkeinModule.mk o F A L ∈ splitSpan o F A π := by
  have hLc : HasCoreSet L (pairSet π S (fun _ => (0, 0)) fun _ => (1 / 2, 1 / 2)) :=
    ⟨n, b, hb, hL, h.exists_eq_iff hπ⟩
  obtain ⟨T, T', hT, hT'⟩ := exists_hasCoreSet_turn h hπ hE
  obtain ⟨k, hk⟩ := exists_sub_smul_mem_splitSpan hE F A hπ ho h hLc hT
  obtain ⟨l, hl⟩ := exists_sub_smul_mem_splitSpan_neg hE F A hπ ho h hLc hT'
  obtain ⟨m, hm⟩ := exists_zpow_smul_mk_eq_turn h hπ o hE F A hT hT'
  -- the two results differ by a multiple of the framed link
  have h1 : ((A ^ 2 * (-(A ^ 3)) ^ (m + k) : Fˣ) - (A⁻¹ ^ 2 * (-(A ^ 3)) ^ l : Fˣ) : F) •
      SkeinModule.mk o F A L ∈ splitSpan o F A π := by
    have h2 := sub_mem hl (Submodule.smul_mem _ (((-(A ^ 3)) ^ m : Fˣ) : F) hk)
    have h3 : (-(A ^ 3)) ^ m * (A ^ 2 * (-(A ^ 3)) ^ k) = A ^ 2 * (-(A ^ 3)) ^ (m + k) := by
      rw [zpow_add]
      exact mul_left_comm _ _ _
    rw [hm, smul_sub, smul_smul, ← Units.val_mul, h3] at h2
    rw [sub_smul]
    convert h2 using 1
    abel
  refine (Submodule.smul_mem_iff _ (sub_ne_zero.2 fun h2 => ?_)).1 h1
  exact mul_zpow_ne_mul_zpow hA (m + k) l (Units.ext h2)

end FurtherProofs.SkeinFloer
