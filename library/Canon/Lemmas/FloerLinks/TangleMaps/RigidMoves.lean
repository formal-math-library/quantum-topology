/-
Rigidity of pairs of diagrams under moves inside the disc and strips glued to it.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Carried
import Canon.Lemmas.FoamCategories.Reidemeister.MovePieces

/-!
# Rigidity under moves and strips

Composites of tangle maps being tangle maps, an equivalence inside the disc at either end carries
rigidity, and so does the map of a Reidemeister move.  A strip is glued to the disc by an
equivalence outside it that commutes with the tangle maps; a move in the larger disc then takes
the strip and the crossing next to it away.

## Main results

* `FloerLinks.TangleMaps.exists_inverse_of_isReidemeisterMap`: the inverse of a move is a tangle
  map.
* `FloerLinks.TangleMaps.IsRigidAt.of_source`, `IsRigidAt.of_target`,
  `IsRigidAt.of_equivalences`: rigidity under equivalences inside.
* `FloerLinks.TangleMaps.IsRigidAt.of_strip`: **rigidity under a strip and the move that takes
  it away.**
-/

noncomputable section

open CategoryTheory GlFoam FoamCat

namespace FloerLinks.TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D₀ D₀' E E' : DrawnDiagram} {d : ℤ} {U V : Set (ℝ × ℝ)} {m n : ℕ}
  {p q : ℤ}

/-- A map made of pieces and its inverse of a move are tangle maps. -/
theorem exists_inverse_of_isReidemeisterMap {f : GradedChainMap N D D' 0}
    (h : IsReidemeisterMap U f) :
    ∃ (m : ℕ) (g : GradedChainMap N D' D 0),
      IsTangleMap U m f ∧ IsTangleMap U m g ∧ f.IsHomotopyInverse g := by
  obtain ⟨m, g, tf, tg, hA, hf, hg, hinv, ht, -⟩ := h.exists_matrix
  refine ⟨m, g, ⟨hA, tf, hf, fun E E' m' hA' hs hs' => ?_⟩,
    ⟨hA.symm, tg, hg, fun E E' m' hA' hs hs' => ?_⟩, hinv⟩
  · obtain ⟨F, -, hF, -⟩ := ht E E' m' hA' hs hs'
    exact ⟨F, hF⟩
  · obtain ⟨-, G, -, hG, -⟩ := ht E' E m' hA'.symm hs' hs
    exact ⟨G, hG⟩

/-- A tangle map of a degree that equals `d` is one of degree `d`. -/
theorem exists_tangleMap_degree_eq {d' : ℤ} {f : GradedChainMap N D D' d'}
    (h : IsTangleMap U m f) (hd : d' = d) :
    ∃ g : GradedChainMap N D D' d, IsTangleMap U m g ∧ FoamKom.IsHomotopic g f := by
  subst hd
  exact ⟨f, h, .refl f⟩

/-- **An equivalence inside at the source keeps rigidity.** -/
theorem IsRigidAt.of_source
    (hcomp : ∀ {f : GradedChainMap N D₀ D 0} {g : GradedChainMap N D D' d},
      IsTangleMap U m f → IsTangleMap U m g → IsTangleMap U m (FoamKom.compose f g))
    {φ : GradedChainMap N D₀ D 0} {ψ : GradedChainMap N D D₀ 0} (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (hφ : IsTangleMap U m φ) (hψ : ψ.IsHomotopyInverse φ)
    (hp : IsRootBalanced p φ) (h : IsRigidAt N D₀ D' U m d) : IsRigidAt N D D' U m d :=
  (Carries.source hψ hp fun _ hf =>
    exists_tangleMap_degree_eq (hcomp hφ hf) (zero_add d)).isRigidAt hD hD' hD' h

/-- **An equivalence inside at the target keeps rigidity.** -/
theorem IsRigidAt.of_target
    (hcomp : ∀ {f : GradedChainMap N D D' d} {g : GradedChainMap N D' D₀' 0},
      IsTangleMap U m f → IsTangleMap U m g → IsTangleMap U m (FoamKom.compose f g))
    {φ : GradedChainMap N D' D₀' 0} {ψ : GradedChainMap N D₀' D' 0} (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (hD₀' : D₀'.IsUncoloured) (hφ : IsTangleMap U m φ)
    (hψ : φ.IsHomotopyInverse ψ) (hp : IsRootBalanced p φ) (h : IsRigidAt N D D₀' U m d) :
    IsRigidAt N D D' U m d :=
  (Carries.target hψ hp fun _ hf =>
    exists_tangleMap_degree_eq (hcomp hf hφ) (add_zero d)).isRigidAt hD hD' hD₀' h

/-- Equivalences inside at both ends keep rigidity. -/
theorem IsRigidAt.of_equivalences
    (hcomp : ∀ {X Y Z : DrawnDiagram} {e e' : ℤ} {f : GradedChainMap N X Y e}
      {g : GradedChainMap N Y Z e'},
      IsTangleMap U m f → IsTangleMap U m g → IsTangleMap U m (FoamKom.compose f g))
    {φ : GradedChainMap N D₀ D 0} {ψ : GradedChainMap N D D₀ 0}
    {φ' : GradedChainMap N D' D₀' 0} {ψ' : GradedChainMap N D₀' D' 0} (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (hD₀ : D₀.IsUncoloured) (hD₀' : D₀'.IsUncoloured)
    (hφ : IsTangleMap U m φ) (hψ : ψ.IsHomotopyInverse φ) (hp : IsRootBalanced p φ)
    (hφ' : IsTangleMap U m φ') (hψ' : φ'.IsHomotopyInverse ψ') (hq : IsRootBalanced q φ')
    (h : IsRigidAt N D₀ D₀' U m d) : IsRigidAt N D D' U m d :=
  (IsRigidAt.of_target hcomp hD₀ hD' hD₀' hφ' hψ' hq h).of_source hcomp hD hD' hφ hψ hp

/-- **Rigidity under a strip and the move that takes it away.**  The moves `ρ`, `ρ'` lie outside
`U` and commute with the tangle maps in `U`, which on the far side are tangle maps in the larger
disc `V`; there the equivalences `φ`, `φ'` lead to the rigid pair `E`, `E'`. -/
theorem IsRigidAt.of_strip
    (hcomp : ∀ {X Y Z : DrawnDiagram} {e e' : ℤ} {f : GradedChainMap N X Y e}
      {g : GradedChainMap N Y Z e'},
      IsTangleMap V n f → IsTangleMap V n g → IsTangleMap V n (FoamKom.compose f g))
    {ρ : GradedChainMap N D₀ D 0} {ρi : GradedChainMap N D D₀ 0}
    {ρ' : GradedChainMap N D' D₀' 0} {ρi' : GradedChainMap N D₀' D' 0} {r r' : ℤ}
    (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (hD₀ : D₀.IsUncoloured)
    (hD₀' : D₀'.IsUncoloured) (hE : E.IsUncoloured) (hE' : E'.IsUncoloured)
    (hρ : ρi.IsHomotopyInverse ρ) (hρ' : ρ'.IsHomotopyInverse ρi') (hr : IsRootBalanced r ρ)
    (hr' : IsRootBalanced r' ρ')
    (hnat : ∀ f : GradedChainMap N D D' d, IsTangleMap U m f →
      ∃ g : GradedChainMap N D₀ D₀' d, IsTangleMap V n g ∧
        FoamKom.IsHomotopic (FoamKom.compose g ρi') (FoamKom.compose ρ f))
    {φ : GradedChainMap N E D₀ 0} {ψ : GradedChainMap N D₀ E 0}
    {φ' : GradedChainMap N D₀' E' 0} {ψ' : GradedChainMap N E' D₀' 0}
    (hφ : IsTangleMap V n φ) (hψ : ψ.IsHomotopyInverse φ) (hp : IsRootBalanced p φ)
    (hφ' : IsTangleMap V n φ') (hψ' : φ'.IsHomotopyInverse ψ') (hq : IsRootBalanced q φ')
    (h : IsRigidAt N E E' V n d) : IsRigidAt N D D' U m d :=
  (Carries.of_natural hρ hρ' hr hr' hnat).isRigidAt hD hD' hD₀'
    (IsRigidAt.of_equivalences hcomp hD₀ hD₀' hE hE' hφ hψ hp hφ' hψ' hq h)

end FloerLinks.TangleMaps

end
