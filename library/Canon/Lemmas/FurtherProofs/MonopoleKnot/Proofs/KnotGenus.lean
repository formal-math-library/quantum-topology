/-
Monopole knot homology detects the genus.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Proofs.Closure
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernEven
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.KnotClosures

/-!
# Monopole knot homology detects the genus

In one closure of each genus the capped Seifert surface has the genus of the knot and one more, so
the summands of larger degree vanish, and the summand in the degree of the genus does not.  The
extreme summands do not depend on the closure, so this holds for all closures.

## Main results

* `MonopoleKnot.existsUnique_mem_summandStructures`: the structures are split by the summands.
* `MonopoleKnot.Laws.khm_genus`: the summand in the degree of the genus is the last one.
-/

open scoped Manifold ContDiff Polynomial TensorProduct
open Set MonopoleFloer Sutured

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot (isCircleMap_cappedDual connectedSpace_knotClosure)

attribute [local instance] connectedSpace_knotClosure

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Each structure of the closure of a knot lies in exactly one summand. -/
theorem existsUnique_mem_summandStructures (C : KnotClosure K)
    {s : Manifold.VectorFieldClass (𝓡 3) C.Y} (hs : s ∈ C.closure.spincStructures) :
    ∃! i : ℤ, s ∈ C.summandStructures i := by
  obtain ⟨k, hk⟩ := exists_hasChernValue C.orientation s (isCircleMap_cappedDual C)
  obtain ⟨i, rfl⟩ := even_of_hasChernValue hk
  refine ⟨i, ⟨hs, two_mul i ▸ hk⟩, fun j hj => ?_⟩
  have := hasChernValue_unique hj.2 hk
  omega

/-- The structures of a summand are given by their values on the two surfaces. -/
theorem summandStructures_eq (C : KnotClosure K) (i : ℤ) :
    C.summandStructures i = structuresWith C.orientation C.closure.dual C.cappedDual
      (2 * C.closure.genus - 2) (2 * i) :=
  ext fun _ => and_congr_left' C.closure.mem_spincStructures_iff

/-- **Monopole knot homology detects the genus.** -/
theorem Laws.khm_genus (L : Laws) :
    (∃ C : KnotClosure K, 2 ≤ C.closure.genus) ∧ ∀ C : KnotClosure K, 2 ≤ C.closure.genus →
      (∀ s ∈ C.closure.spincStructures, ∃! i : ℤ, s ∈ C.summandStructures i) ∧
      ∀ i : ℤ, (∃ V : ModuleCat.{0} ℤ, C.IsMonopoleSummand i V) ∧
        ∀ V : ModuleCat.{0} ℤ, C.IsMonopoleSummand i V →
          (i = (Knot.genus K : ℤ) → Nontrivial (ℂ ⊗[ℤ] V)) ∧
            ((Knot.genus K : ℤ) < |i| → Subsingleton (ℂ ⊗[ℤ] V)) := by
  have hex (C : KnotClosure K) (hC : 2 ≤ C.closure.genus) (i : ℤ) : ∃ A : ModuleCat.{0} ℤ,
      IsHomologySum C.orientation (structuresWith C.orientation C.closure.dual C.cappedDual
        (2 * C.closure.genus - 2) (2 * i)) A :=
    L.exists_isHomologySum C.orientation (k := 2 * C.closure.genus - 2) (by omega)
      fun s hs => hs.1
  simp only [KnotClosure.isMonopoleSummand_iff, summandStructures_eq]
  refine ⟨?_, fun C hC => ⟨fun s hs => ?_, fun i => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨G, hG, -⟩ := L.exists_knotClosure K one_pos
    exact ⟨G, by omega⟩
  · simpa only [summandStructures_eq] using existsUnique_mem_summandStructures C hs
  · exact (hex C hC i).imp fun _ hA => ⟨hC, hA⟩
  rintro A ⟨-, hA⟩
  obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ C.closure.genus - 1 by omega)
  obtain ⟨G, hG, hT, hreg, k, hk, hkd, hkc⟩ := L.exists_knotClosure K (n := h) (by omega)
  have hGC : G.closure.genus = C.closure.genus := by omega
  have hv : ∀ b : ℤ, (2 * Knot.genus K : ℤ) < |b| → ∀ s ∈ structuresWith G.orientation
      G.closure.dual G.cappedDual (2 * G.closure.genus - 2) b, ∀ X : ModuleCat.{0} ℤ[X],
        IsCheckHomology G.orientation s X → Subsingleton X := fun b hb s hs X hX =>
    L.subsingleton_of_lt_abs G.orientation hT (by omega) hreg hs.2 (by push_cast; omega) hX
  refine ⟨?_, fun hi => ?_⟩
  · rintro rfl
    obtain ⟨_, _, s, X, hX, hX0, hk⟩ := hk
    obtain ⟨a, ha, hka⟩ := hk _ ⟨G.closure.contMDiff_dual, G.closure.norm_dual⟩
    obtain ⟨b, hb, hkb⟩ := hk _ (isCircleMap_cappedDual G)
    have h1 : a = 2 * h := by exact_mod_cast hka.symm.trans hkd
    obtain rfl : a = 2 * G.closure.genus - 2 := by omega
    obtain rfl : b = 2 * Knot.genus K := by exact_mod_cast hkb.symm.trans hkc
    obtain ⟨B, hB, hB0⟩ := L.exists_nontrivial_of_mem (by omega)
      (T := structuresWith G.orientation G.closure.dual G.cappedDual (2 * G.closure.genus - 2)
        (2 * Knot.genus K)) (fun t ht => ht.1) ⟨ha, hb⟩
      hX hX0
    obtain ⟨f⟩ := L.nonempty_equiv_of_knotClosure hGC (by omega)
      (fun b hb => hv b (by simpa using hb)) hB hA
    exact (TensorProduct.congr (.refl ℤ ℂ) f).toEquiv.symm.nontrivial
  · obtain ⟨B, hB⟩ := hex G (by omega) i
    have hi' : (2 * Knot.genus K : ℤ) < |2 * i| := by
      rw [abs_mul]
      simpa using hi
    obtain ⟨f⟩ := L.nonempty_equiv_of_knotClosure hGC (by omega)
      (fun b hb => hv b (hi'.trans hb)) hB hA
    obtain ⟨X, hX, ⟨j⟩⟩ := hB
    have h1 s : Subsingleton (X s) := hv (2 * i) hi' s s.2 _ (hX s)
    have h2 : Subsingleton A := (f.symm.toEquiv.trans j.symm.toEquiv).subsingleton_congr.2
      ⟨fun x y => DFinsupp.ext fun s => Subsingleton.elim _ _⟩
    infer_instance

end FurtherProofs.MonopoleKnot
