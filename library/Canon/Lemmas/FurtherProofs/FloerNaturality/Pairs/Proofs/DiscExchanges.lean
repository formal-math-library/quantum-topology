/-
Circles of several handlebodies off a disc.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.RightMorphism

/-!
# Exchanges off a disc

Isotopies carry guarded families of circles of several handlebodies off a closed disc.

## Main results

* `FurtherProofs.FloerNaturality.IsGuardedFamily.exists_closedDisc`: families off a closed disc.
* `FurtherProofs.FloerNaturality.exists_isGuardedFamily_closedDisc`: circles of the handlebodies
  of two pairs.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality Canon
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {E : PointedDiagram} {m : Fin E.k}

/-- **Guarded families off a closed disc.** -/
theorem IsGuardedFamily.exists_closedDisc {ι : Type*} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    {β : ι → CircleFamily E} {o : ι} {n : ℕ} {a : Fin n → CircleFamily E} {σ : Fin n → ι}
    (h : IsGuardedFamily χ m β o a σ) (hβ : ∀ i, IsDiagramFamily E (β i)) (L : NeckPlace E) :
    ∃ X : SurfaceMotion E, X.IsTrivial ∧
      IsGuardedFamily (X.push χ) m β o (fun i => X.family (a i)) σ ∧
        ∀ i j t, X.family (a i) j t ∉ L.closedDisc := by
  obtain ⟨Φ, hΦ, hoff⟩ := exists_isotopy_closedDisc L h.areFamilies.isDiagramFamily
  obtain ⟨X, hX, hX'⟩ := exists_motion (E := E) (K := univ) (Φ := Φ) ⟨hΦ.contMDiff, hΦ.apply_zero,
    fun _ _ h => (h (mem_univ _)).elim, fun t x hx => hΦ.eq_of_notMem t x fun h =>
      disjoint_left.1 L.disjoint h.1 (.inr hx)⟩
  exact ⟨X, hX', h.map X fun i => hX'.areEquivalentFamilies m (hβ i),
    fun i j t h => hoff i j t (hX ▸ h)⟩

/-- **Guarded families off a closed disc**: circles of the first handlebody of a pair and of two
second ones. -/
theorem exists_isGuardedFamily_closedDisc {F : BasedSurface} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) (L : NeckPlace E) (P Q : BodyPair F) :
    ∃ χ ∈ pairPairings d Q, ∃ a : Fin 3 → CircleFamily E,
      IsGuardedFamily χ m (exchangeSides d m P Q) 0 a ![0, 1, 2] ∧
        ∀ i j t, a i j t ∉ L.closedDisc := by
  obtain ⟨χ, hχ⟩ := nonempty_pairPairings Q hk (d := d)
  have hs := isSystem_exchangeSides P Q hk hd
  obtain ⟨a, b, b', hg⟩ := exists_isGuardedFamily (o := 0) (i := 1) (j := 2) hk
    hχ.choose_spec.2.apply_realClass hs (by decide)
  obtain ⟨X, hX, h, hoff⟩ := hg.exists_closedDisc (fun i => (isDiagramFamily_iff_isSystem hk).2
    (range_w_eq_singleton hk E.w m ▸ hs i)) L
  obtain ⟨g, hg', hgX⟩ := hX.exists_diffeo hd
  exact ⟨X.push χ, push_mem_pairPairings hgX (bodyPairs.move_of_isTrivial _ hg' Q) hχ, _, h, hoff⟩

end FurtherProofs.FloerNaturality
