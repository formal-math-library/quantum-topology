/-
The normalised symbols of fibrations of two flat manifolds.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.ExistsNormalised
import Canon.Lemmas.Manifold3.SeifertFibred.GlobalSection
import Canon.Lemmas.Manifold3.SeifertIsotopy.FlatModels
import Canon.Lemmas.Manifold3.SeifertIsotopy.SectionSymbol
import Canon.Lemmas.Manifold3.SeifertIsotopy.Turn
import Canon.Lemmas.Surface.TorusInvolution

/-!
# Symbols of flat Seifert manifolds

For either orientation the half-turn manifold has the two normalised symbols
`(-2; o, 0; 4 × (2, 1))` and `(0; n, 2)`, so its invariants depend on the fibration; the
Hantzsche–Wendt manifold has `(-1; n, 1; 2 × (2, 1))`.

## Main results

* `FurtherTheory.halfTurn_sphereSymbol`, `FurtherTheory.halfTurn_kleinSymbol`.
* `FurtherTheory.hantzscheWendt_symbol`.
-/

open Set
open scoped Manifold

namespace FurtherTheory

open Manifold3

/-- The symbol of a fibration with multiplicities two and one symbol for both orientations. -/
theorem exists_symbol_of_symmetric {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (S : SeifertFibration M) {ε : Bool} {g k : ℕ}
    (hB : if ε then Surface.IsOfType (Quotient S.fibres) g 0 0
      else Surface.IsNonorientableOfGenus (Quotient S.fibres) g)
    (hcard : S.regularPartᶜ.ncard = k)
    (hexc : ∀ b ∉ S.regularPart, ∃ (p : ℤ) (φ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres),
      S.IsTubeChart p 2 φ j ∧ j 0 = b)
    (hsymm : ∀ J : SeifertSymbol, S.HasInvariants o J → S.HasInvariants (-o) J) :
    ∃ b : ℤ, 2 * b = -(k : ℤ) ∧
      SeifertSymbol.IsNormalised ⟨b, ε, g, Multiset.replicate k (2, 1)⟩ ∧
      S.HasInvariants o ⟨b, ε, g, Multiset.replicate k (2, 1)⟩ := by
  obtain ⟨J, ⟨hJ, hJS⟩, -⟩ := S.existsUnique_normalised o
  have hp : J.pairs = Multiset.replicate k (2, 1) := hcard ▸ hJS.pairs_eq_replicate hJ hexc
  have hb := hJS.two_mul_b_eq_of_neg (hsymm J hJS) hJ fun x hx => by
    rw [hp] at hx
    rw [Multiset.eq_of_mem_replicate hx]
  rw [hp, Multiset.card_replicate] at hb
  obtain ⟨ho, hg⟩ := Surface.closedType_unique hJS.1 hB
  have he : J = ⟨J.b, ε, g, Multiset.replicate k (2, 1)⟩ := SeifertSymbol.ext rfl ho hg hp
  exact ⟨J.b, hb, he ▸ hJ, he ▸ hJS⟩

open Manifold in
/-- The half-turn manifold over the sphere, with four fibres of multiplicity two. -/
theorem halfTurn_sphereSymbol (o : Manifold.Orientation (𝓡 3) HalfTurn) :
    ∃ S : SeifertFibration HalfTurn,
      SeifertSymbol.IsNormalised ⟨-2, true, 0, Multiset.replicate 4 (2, 1)⟩ ∧
      S.HasInvariants o ⟨-2, true, 0, Multiset.replicate 4 (2, 1)⟩ := by
  obtain ⟨S, ⟨q, hq, hker⟩, hcard, hexc, hsymm⟩ := exists_halfTurn_sphereFibration
  have : ConnectedSpace HalfTurn :=
    HalfTurn.proj_surjective.connectedSpace HalfTurn.isLocalHomeomorph_proj.continuous
  have := S.t2Space_fibreSpace
  obtain ⟨b, hb, h⟩ := exists_symbol_of_symmetric o S (ε := true) (g := 0)
    (by simpa using Surface.isOfType_sphere_of_inversion hq hker) hcard hexc (hsymm o)
  obtain rfl : b = -2 := by omega
  exact ⟨S, h⟩

open Manifold in
/-- The Hantzsche–Wendt manifold over the projective plane, with two fibres of multiplicity two. -/
theorem hantzscheWendt_symbol (o : Manifold.Orientation (𝓡 3) HantzscheWendt) :
    ∃ S : SeifertFibration HantzscheWendt,
      SeifertSymbol.IsNormalised ⟨-1, false, 1, Multiset.replicate 2 (2, 1)⟩ ∧
      S.HasInvariants o ⟨-1, false, 1, Multiset.replicate 2 (2, 1)⟩ := by
  obtain ⟨S, ⟨q, hq, hker⟩, hcard, hexc, hsymm⟩ := exists_hantzscheWendt_fibration
  have : ConnectedSpace HantzscheWendt :=
    HantzscheWendt.proj_surjective.connectedSpace HantzscheWendt.isLocalHomeomorph_proj.continuous
  have := S.t2Space_fibreSpace
  obtain ⟨b, hb, h⟩ := exists_symbol_of_symmetric o S (ε := false) (g := 1)
    (by simpa using Surface.isNonorientableOfGenus_one_of_inversion_glide hq hker) hcard hexc
    (hsymm o)
  obtain rfl : b = -1 := by omega
  exact ⟨S, h⟩

open Manifold in
/-- The half-turn manifold over the Klein bottle, with a section and so `b = 0`. -/
theorem halfTurn_kleinSymbol (o : Manifold.Orientation (𝓡 3) HalfTurn) :
    ∃ S : SeifertFibration HalfTurn,
      SeifertSymbol.IsNormalised ⟨0, false, 2, 0⟩ ∧ S.HasInvariants o ⟨0, false, 2, 0⟩ := by
  obtain ⟨S, hB, s, hs⟩ := exists_halfTurn_kleinFibration
  have : ConnectedSpace HalfTurn :=
    HalfTurn.proj_surjective.connectedSpace HalfTurn.isLocalHomeomorph_proj.continuous
  obtain ⟨J, ⟨hJ, hJS⟩, -⟩ := S.existsUnique_normalised o
  have hreg : ∀ c, c ∈ S.regularPart := fun c =>
    hs.mem_regularPart Filter.univ_mem (notMem_empty c)
  have hempty : S.regularPartᶜ = ∅ := by simp [eq_univ_iff_forall.2 hreg]
  obtain ⟨hb, hp⟩ := hJS.eq_of_section hJ hs fun c hc => absurd (hreg c) hc
  have hb0 : J.b = 0 := by
    rw [hb]
    exact finsum_mem_eq_zero_of_forall_eq_zero fun c _ => S.sectionIndex_eq_zero hs (notMem_empty c)
  rw [hempty] at hp
  obtain ⟨ho, hg⟩ := Surface.closedType_unique hJS.1
    (show if false = true then Surface.IsOfType (Quotient S.fibres) 2 0 0
      else Surface.IsNonorientableOfGenus (Quotient S.fibres) 2 by simpa using hB)
  have he : J = ⟨0, false, 2, 0⟩ := SeifertSymbol.ext hb0 ho hg (by simpa using hp)
  exact ⟨S, he ▸ hJ, he ▸ hJS⟩

end FurtherTheory
