/-
Morphisms between the complexes of all vertices of two systems, one with one more circle each.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendReferences

/-!
# Bends of vertices

A system of families of circles is carried to one on the surface with a torus in the place of a
disc.  A morphism between the complexes of any two vertices is a bend when it gives the bend
morphisms of all the vertices that are standard on a larger disc.

## Main definition

* `FurtherProofs.FloerNaturality.IsBend`: bends of vertices.

## Main result

* `FurtherProofs.FloerNaturality.IsBendHom.isIso`: bend morphisms are isomorphisms.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} (L : NeckPlace E) {N : NeckPlace E} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀')
  (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀')

/-- **Bends of vertices**: the morphism `g` from the complex of `v` to that of `v'` is the bend
morphism of every vertex that is good for the disc `L`, after the identification with the complex of
`v`. -/
def IsBend (v : CircleVertex m f S Q a₀ b₀) (v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀')
    (g : v.complex ⟶ v'.complex) : Prop :=
  ∀ (u : CircleVertex m f S Q a₀ b₀) (_ : u.IsGood L) (hu : u.IsGood N),
    IsBendHom hB hQ' hR' hu v' ((vertexIso hQ hR u v).hom ≫ g)

variable {hB hQ' hR'}

/-- **Bend morphisms are isomorphisms.** -/
theorem IsBendHom.isIso {u : CircleVertex m f S Q a₀ b₀} {hu : u.IsGood N}
    {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'} {g} (hg : IsBendHom hB hQ' hR' hu v g) :
    IsIso g := by
  have hP := isTorusStructure_pulledStructure (φ := .refl 𝓘(ℝ, ℂ) AngleTorus ∞) fun _ _ => rfl
  obtain ⟨U, hU, C, hne⟩ := exists_isNeckOver (N := hu.place) (hc := hc) hu.isQuiet hu.isQuiet
    hu.isKeptBy u.path.2.2.1 u.path.2.2.1 hP
  obtain ⟨δ, hδ, hg⟩ := hg U hU C 1 ⟨one_pos, le_rfl⟩ _ hP
  obtain ⟨b, hb, hbm⟩ := exists_between (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 64))
  obtain ⟨hbδ, hb'⟩ := lt_min_iff.1 hbm
  obtain ⟨X, R, hN, A, hA⟩ := hne b ⟨hb, hb'.le⟩
  obtain ⟨O, hO, hg⟩ := hg b ⟨hb, hbδ⟩ X R (hN b ⟨le_rfl, hb'.le⟩).1 A hA
  obtain ⟨q, hq⟩ := exists_lowPath_mem (D := hu.place.model hc) (hu.gens S') hA hO
  obtain ⟨h, rfl⟩ := hg q hq
  obtain ⟨χ, hχ⟩ := HasHomotopyInverse.of_bijective h (bijective_relabel _)
  have := (VariableComplex.isoMk hχ).isIso_hom
  exact IsIso.comp_isIso' this inferInstance

end FurtherProofs.FloerNaturality
