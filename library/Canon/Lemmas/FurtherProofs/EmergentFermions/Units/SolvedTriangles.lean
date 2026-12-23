import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.NaturalTriangles

/-!
# Triangles determined by a 2-cell

A 2-cell from `f` to `g ≫ h`, where `g` is an equivalence, respects a triangle of `f` and the
composite of a given triangle of `g` with exactly one triangle of `h`. The latter is natural if the
other cells are.

## Main results

* `FurtherProofs.EmergentFermions.exists_respects_triComp`: the triangle exists.
* `FurtherProofs.EmergentFermions.TriNatural.of_respects_triComp`: it is natural.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory

namespace FurtherProofs.EmergentFermions

variable {B : Type u} [Bicategory.{w, v} B] {a b c t a' b' c' t' : B} {f : a ⟶ c} {g : a ⟶ b}
  {h : b ⟶ c} {p : a ⟶ t} {q : b ⟶ t} {r : c ⟶ t}

/-- A 2-cell to a composite respects a triangle and the composite of a given triangle of the first
factor, an equivalence, with a triangle of the second. -/
theorem exists_respects_triComp (hg : Bicategory.IsEquivalence g) (σ : f ≅ g ≫ h) (φ : f ≫ r ≅ p)
    (χ : g ≫ q ≅ p) : ∃ ψ : h ≫ r ≅ q, Respects φ (triComp χ ψ) σ.hom := by
  obtain ⟨k, ⟨η⟩, ⟨ε⟩⟩ := hg
  let E := whiskerLeftIsoEquiv η ε (h ≫ r) q
  let z := (α_ g h r).symm ≪≫ whiskerRightIso σ.symm r ≪≫ φ ≪≫ χ.symm
  have hz : g ◁ (E.symm z).hom = z.hom := congrArg Iso.hom (E.apply_symm_apply z)
  exact ⟨E.symm z, by simp [Respects, triComp, hz, z]⟩

variable {σ : f ≅ g ≫ h} {φ : f ≫ r ≅ p} {χ : g ≫ q ≅ p} {ψ : h ≫ r ≅ q}

/-- The second triangle in terms of the other cells. -/
theorem whiskerLeft_eq_of_respects (H : Respects φ (triComp χ ψ) σ.hom) :
    g ◁ ψ.hom = (α_ g h r).inv ≫ σ.inv ▷ r ≫ φ.hom ≫ χ.inv := by
  rw [← H]
  simp [triComp]

/-- The second of two triangles is natural if the first one is, and the 2-cell which respects
their composite, and the triangle of its source. -/
theorem TriNatural.of_respects_triComp {u : a ⟶ a'} {v : b ⟶ b'} {x : c ⟶ c'} {w : t ⟶ t'}
    {f' : a' ⟶ c'} {g' : a' ⟶ b'} {h' : b' ⟶ c'} {p' : a' ⟶ t'} {q' : b' ⟶ t'} {r' : c' ⟶ t'}
    {nf : u ≫ f' ≅ f ≫ x} {ng : u ≫ g' ≅ g ≫ v} {nh : v ≫ h' ≅ h ≫ x} {np : u ≫ p' ≅ p ≫ w}
    {nq : v ≫ q' ≅ q ≫ w} {nr : x ≫ r' ≅ r ≫ w} {σ' : f' ≅ g' ≫ h'} {φ' : f' ≫ r' ≅ p'}
    {χ' : g' ≫ q' ≅ p'} {ψ' : h' ≫ r' ≅ q'} (hg : Bicategory.IsEquivalence g)
    (hσ : SquareComm nf (pasteNat ng nh) σ.hom σ'.hom) (hφ : TriNatural nf nr np φ φ')
    (hχ : TriNatural ng nq np χ χ') (H : Respects φ (triComp χ ψ) σ.hom)
    (H' : Respects φ' (triComp χ' ψ') σ'.hom) : TriNatural nh nr nq ψ ψ' := by
  obtain ⟨_, -, ⟨ε⟩⟩ := hg
  refine SquareComm.of_whiskerLeft ng ε ?_
  rw [whiskerLeft_eq_of_respects H, whiskerLeft_eq_of_respects H']
  exact (SquareComm.associator_inv ng nh nr).comp (((SquareComm.inv _ _ hσ).whiskerRight nr).comp
    (SquareComm.comp hφ (SquareComm.inv _ _ hχ)))

end FurtherProofs.EmergentFermions
