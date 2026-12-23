/-
Triangles over an object that commute with squares between their sides.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.Cells

/-!
# Natural triangles

Two triangles `f ≫ q ≅ p` and `f' ≫ q' ≅ p'` of invertible 2-cells are natural along squares
between their sides if they satisfy the modification law. Composites and tensor products of natural
triangles are natural. A 2-cell between two triangles with the same sides respects them as soon as a
2-cell natural to it respects triangles natural to them, provided that the leg at the first vertex
is an equivalence. So the unit equations of a tensor product are invariant under equivalences of the
objects.

## Main results

* `FurtherProofs.EmergentFermions.respects_of_natural`: the invariance.
* `FurtherProofs.EmergentFermions.MiddlePrism.of_natural`,
  `FurtherProofs.EmergentFermions.RightPrism.of_natural`: the unit equations.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b c s t a' b' c' s' t' : B}

/-- Two triangles commute with squares between their sides. -/
def TriNatural {f : a ⟶ b} {q : b ⟶ t} {p : a ⟶ t} {f' : a' ⟶ b'} {q' : b' ⟶ t'} {p' : a' ⟶ t'}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : t ⟶ t'} (nf : u ≫ f' ≅ f ≫ v) (nq : v ≫ q' ≅ q ≫ w)
    (np : u ≫ p' ≅ p ≫ w) (φ : f ≫ q ≅ p) (φ' : f' ≫ q' ≅ p') : Prop :=
  SquareComm (pasteNat nf nq) np φ.hom φ'.hom

variable {f : a ⟶ b} {q : b ⟶ t} {p : a ⟶ t} {f' : a' ⟶ b'} {q' : b' ⟶ t'} {p' : a' ⟶ t'}
  {u : a ⟶ a'} {v : b ⟶ b'} {w : t ⟶ t'} {nf : u ≫ f' ≅ f ≫ v} {nq : v ≫ q' ≅ q ≫ w}
  {np : u ≫ p' ≅ p ≫ w} {φ : f ≫ q ≅ p} {φ' : f' ≫ q' ≅ p'}

/-- Composites of natural triangles are natural. -/
theorem TriNatural.comp {g : b ⟶ c} {r : c ⟶ t} {g' : b' ⟶ c'} {r' : c' ⟶ t'} {x : c ⟶ c'}
    {ng : v ≫ g' ≅ g ≫ x} {nr : x ≫ r' ≅ r ≫ w} {ψ : g ≫ r ≅ q} {ψ' : g' ≫ r' ≅ q'}
    (hφ : TriNatural nf nq np φ φ') (hψ : TriNatural ng nr nq ψ ψ') :
    TriNatural (pasteNat nf ng) nr np (triComp φ ψ) (triComp φ' ψ') :=
  (SquareComm.associator_hom nf ng nr).comp ((SquareComm.whiskerLeft nf hψ).comp hφ)

/-- Natural triangles followed by a square are natural. -/
theorem TriNatural.post (h : TriNatural nf nq np φ φ') {k : t ⟶ s} {k' : t' ⟶ s'} {x : s ⟶ s'}
    (nk : w ≫ k' ≅ k ≫ x) :
    TriNatural nf (pasteNat nq nk) (pasteNat np nk) (triPost φ k) (triPost φ' k') :=
  (SquareComm.associator_inv nf nq nk).comp (SquareComm.whiskerRight h nk)

/-- **A 2-cell respects triangles if a 2-cell natural to it respects triangles natural to them.** -/
theorem respects_of_natural {g : a ⟶ b} {g' : a' ⟶ b'} {ng : u ≫ g' ≅ g ≫ v} {ψ : g ≫ q ≅ p}
    {ψ' : g' ≫ q' ≅ p'} {σ : f ⟶ g} {σ' : f' ⟶ g'} (h : Respects φ ψ σ)
    (hu : IsEquivalence u) (hφ : TriNatural nf nq np φ φ') (hψ : TriNatural ng nq np ψ ψ')
    (hσ : SquareComm nf ng σ σ') : Respects φ' ψ' σ' := by
  have h' := (SquareComm.whiskerRight hσ nq).comp hψ
  unfold Respects at h ⊢
  rw [h] at h'
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hu _ _ ((cancel_mono np.hom).1 ?_)
  unfold SquareComm TriNatural at *
  rw [h']
  exact hφ.symm

end Plain

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- Tensor products of natural triangles are natural. -/
theorem TriNatural.tensor {a b t a' b' t' c d s c' d' s' : M} {f : a ⟶ b} {q : b ⟶ t} {p : a ⟶ t}
    {f' : a' ⟶ b'} {q' : b' ⟶ t'} {p' : a' ⟶ t'} {u : a ⟶ a'} {v : b ⟶ b'} {w : t ⟶ t'}
    {nf : u ≫ f' ≅ f ≫ v} {nq : v ≫ q' ≅ q ≫ w} {np : u ≫ p' ≅ p ≫ w} {φ : f ≫ q ≅ p}
    {φ' : f' ≫ q' ≅ p'} {g : c ⟶ d} {r : d ⟶ s} {o : c ⟶ s} {g' : c' ⟶ d'} {r' : d' ⟶ s'}
    {o' : c' ⟶ s'} {x : c ⟶ c'} {y : d ⟶ d'} {z : s ⟶ s'} {ng : x ≫ g' ≅ g ≫ y}
    {nr : y ≫ r' ≅ r ≫ z} {no : x ≫ o' ≅ o ≫ z} {ψ : g ≫ r ≅ o} {ψ' : g' ≫ r' ≅ o'}
    (hφ : TriNatural nf nq np φ φ') (hψ : TriNatural ng nr no ψ ψ') :
    TriNatural (S.tensorNat nf ng) (S.tensorNat nq nr) (S.tensorNat np no) (tensorTri S φ ψ)
      (tensorTri S φ' ψ') :=
  (S.tensorator_squareComm nf nq ng nr).comp (S.tensorHomIso_squareComm hφ hψ)

/-- The unit triangles are natural. -/
theorem triNatural_unit {a a' : M} (f : a ⟶ a') :
    TriNatural (idNat f) (idNat f) (idNat f) (λ_ (𝟙 a)) (λ_ (𝟙 a')) :=
  SquareComm.leftUnitor_hom (idNat f)

/-- The naturality cell of the associator in the first variable is natural. -/
theorem triNatural_firstNat {X X' Y Y' Z Z' X₁ X₁' : M} {x : X ⟶ X₁} {x' : X' ⟶ X₁'} {p : X ⟶ X'}
    {p₁ : X₁ ⟶ X₁'} (σ : p ≫ x' ≅ x ≫ p₁) (g : Y ⟶ Y') (h : Z ⟶ Z') :
    TriNatural (S.assocNat p g h) (S.tensorNat σ (idNat (S.tensorHom g h)))
      (pasteNat (S.tensorNat (S.tensorNat σ (idNat g)) (idNat h)) (S.assocNat p₁ g h))
      (firstNat S x Y Z).symm (firstNat S x' Y' Z').symm := by
  have h₀ : SquareComm σ σ (Iso.refl x).hom (Iso.refl x').hom := SquareComm.refl σ
  exact SquareComm.inv _ _ ((S.assocNat_squareComm σ (idNat g) (idNat h)).comp
    (SquareComm.whiskerLeft (S.assocNat p g h)
      (S.tensorHomIso_squareComm h₀ S.tensorIdIso_squareComm)))

/-- The naturality cell of the associator in the last variable is natural. -/
theorem triNatural_lastNat {X X' Y Y' Z Z' Z₁ Z₁' : M} {z : Z ⟶ Z₁} {z' : Z' ⟶ Z₁'} {r : Z ⟶ Z'}
    {r₁ : Z₁ ⟶ Z₁'} (f : X ⟶ X') (g : Y ⟶ Y') (σ : r ≫ z' ≅ z ≫ r₁) :
    TriNatural (S.assocNat f g r) (S.tensorNat (idNat f) (S.tensorNat (idNat g) σ))
      (pasteNat (S.tensorNat (idNat (S.tensorHom f g)) σ) (S.assocNat f g r₁))
      (lastNat S X Y z).symm (lastNat S X' Y' z').symm := by
  have h₀ : SquareComm σ σ (Iso.refl z).hom (Iso.refl z').hom := SquareComm.refl σ
  exact SquareComm.inv _ _ ((SquareComm.whiskerRight (S.tensorHomIso_squareComm
    S.tensorIdIso_inv_squareComm h₀) (S.assocNat f g r₁)).comp
      (S.assocNat_squareComm (idNat f) (idNat g) σ))

section Prisms

variable {S} {U : TensorUnit S} {π : Pentagonator S} {A A' B B' C C' D D' : M}

/-- **The unit equation for `A, I, C, D` is invariant under equivalences.** -/
theorem MiddlePrism.of_natural {r : S.tensorObj A U.unit ⟶ A} {r' : S.tensorObj A' U.unit ⟶ A'}
    {a : A ⟶ A'} {f : C ⟶ C'} {g : D ⟶ D'} (σ : S.tensorHom a (𝟙 U.unit) ≫ r' ≅ r ≫ a)
    {x : MiddleCell U r C} {x' : MiddleCell U r' C'} {y : MiddleCell U r (S.tensorObj C D)}
    {y' : MiddleCell U r' (S.tensorObj C' D')} {n : LeftCell U C D} {n' : LeftCell U C' D'}
    (h : MiddlePrism π x y n)
    (hu : IsEquivalence (S.tensorHom (S.tensorHom (S.tensorHom a (𝟙 U.unit)) f) g))
    (hx : TriNatural (S.assocNat a (𝟙 U.unit) f) (S.tensorNat (idNat a) (U.lNat f))
      (S.tensorNat σ (idNat f)) x x')
    (hy : TriNatural (S.assocNat a (𝟙 U.unit) (S.tensorHom f g))
      (S.tensorNat (idNat a) (U.lNat (S.tensorHom f g))) (S.tensorNat σ (idNat (S.tensorHom f g)))
      y y')
    (hn : TriNatural (S.assocNat (𝟙 U.unit) f g) (U.lNat (S.tensorHom f g))
      (S.tensorNat (U.lNat f) (idNat g)) n n') : MiddlePrism π x' y' n' := by
  have h₂ : TriNatural (S.assocNat a (S.tensorHom (𝟙 U.unit) f) g) _ _
      (S.assocNat (𝟙 A) (U.lApp C) (𝟙 D)).symm (S.assocNat (𝟙 A') (U.lApp C') (𝟙 D')).symm :=
    S.assocNat_inv_squareComm (idNat a) (U.lNat f) (idNat g)
  exact respects_of_natural h hu
    (((hx.tensor S (triNatural_unit g)).post (S.assocNat a f g)).comp
      (h₂.comp ((triNatural_unit a).tensor S hn)))
    ((triNatural_firstNat S σ f g).comp hy) (π.app_squareComm a (𝟙 U.unit) f g)

/-- **The unit equation for `A, B, I, D` is invariant under equivalences.** -/
theorem RightPrism.of_natural {a : A ⟶ A'} {b : B ⟶ B'} {g : D ⟶ D'} {ρ : RightCell U A B}
    {ρ' : RightCell U A' B'} {m : MiddleCell U (U.rApp B) D} {m' : MiddleCell U (U.rApp B') D'}
    {l : MiddleCell U (U.rApp (S.tensorObj A B)) D}
    {l' : MiddleCell U (U.rApp (S.tensorObj A' B')) D'} (h : RightPrism π ρ m l)
    (hu : IsEquivalence (S.tensorHom (S.tensorHom (S.tensorHom a b) (𝟙 U.unit)) g))
    (hρ : TriNatural (S.assocNat a b (𝟙 U.unit)) (S.tensorNat (idNat a) (U.rNat b))
      (U.rNat (S.tensorHom a b)) ρ ρ')
    (hm : TriNatural (S.assocNat b (𝟙 U.unit) g) (S.tensorNat (idNat b) (U.lNat g))
      (S.tensorNat (U.rNat b) (idNat g)) m m')
    (hl : TriNatural (S.assocNat (S.tensorHom a b) (𝟙 U.unit) g)
      (S.tensorNat (idNat (S.tensorHom a b)) (U.lNat g))
      (S.tensorNat (U.rNat (S.tensorHom a b)) (idNat g)) l l') : RightPrism π ρ' m' l' := by
  have h₂ : TriNatural (S.assocNat a (S.tensorHom b (𝟙 U.unit)) g) _ _
      (S.assocNat (𝟙 A) (U.rApp B) (𝟙 D)).symm (S.assocNat (𝟙 A') (U.rApp B') (𝟙 D')).symm :=
    S.assocNat_inv_squareComm (idNat a) (U.rNat b) (idNat g)
  exact respects_of_natural h hu
    (((hρ.tensor S (triNatural_unit g)).post (S.assocNat a b g)).comp
      (h₂.comp ((triNatural_unit a).tensor S hm)))
    ((hl.post (S.assocNat a b g)).comp (triNatural_lastNat S a b (U.lNat g)))
    (π.app_squareComm a b (𝟙 U.unit) g)

end Prisms

end FurtherProofs.EmergentFermions
