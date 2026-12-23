import Canon.Bordism.TwoDim.FrobeniusStructure
import Canon.Lemmas.Bordism.CircleLaws
import Canon.Lemmas.Links2.Proofs.Bordism.Theory
import Canon.Lemmas.Links2.Proofs.TwoDim.Hom
import Canon.Lemmas.Links2.Proofs.TwoDim.Transport
import Canon.Other.Proofs.Lemmas.Category.Frobenius.Basic
import Canon.Other.Proofs.TQFT.Frobenius.Induced

/-!
# The Frobenius algebra of a two-dimensional theory

The proofs say when a Frobenius algebra is the one that a two-dimensional theory induces on the
space of the circle: every connected elementary bordism between circles has the structure map as its
value. The official library gives the values of the pair of pants and the discs. The two agree for
every theory over every commutative ring.

## Main results

* `Published2.Links.TwoDim.isInducedFrobenius_iff`: with the official multiplication, unit and
  trace.
* `Published2.Links.TwoDim.isInducedFrobenius_iff_circleMul`: with the comultiplication as well.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

universe u v

noncomputable section

namespace Published2.Links.TwoDim

section Comul

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} [MonObj X] [ComonObj X]
  [Canon.IsFrobeniusObj X]

/-- The comultiplication of a Frobenius object is determined by the multiplication, the unit and the
counit. -/
theorem eq_comul {f : X ⟶ X ⊗ X}
    (h : μ[X] ≫ f = X ◁ f ≫ (α_ X X X).inv ≫ μ[X] ▷ X) (hf : f ≫ ε[X] ▷ X = (λ_ X).inv) :
    f = Δ[X] := by
  let := Canon.IsFrobeniusObj.exactPairing X
  have key : ∀ g : X ⟶ X ⊗ X, μ[X] ≫ g = X ◁ g ≫ (α_ X X X).inv ≫ μ[X] ▷ X →
      g ≫ ε[X] ▷ X = (λ_ X).inv → (tensorLeftHomEquiv X X X X).symm g = μ[X] := by
    intro g hg hg'
    show X ◁ g ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X ≫ (λ_ X).hom = μ[X]
    rw [comp_whiskerRight, Category.assoc, ← reassoc_of% hg, reassoc_of% hg', Iso.inv_hom_id,
      Category.comp_id]
  apply (tensorLeftHomEquiv X X X X).symm.injective
  rw [key f h hf, key _ (Canon.IsFrobeniusObj.comul_right_mul X).symm (ComonObj.counit_comul X)]

/-- An isomorphism that respects multiplications and counits respects comultiplications, if the
Frobenius law and the counit law hold on both sides. -/
theorem comul_comp {V : C} {m : V ⊗ V ⟶ V} {D : V ⟶ V ⊗ V} {t : V ⟶ 𝟙_ C}
    (h : m ≫ D = V ◁ D ≫ (α_ V V V).inv ≫ m ▷ V) (h' : D ≫ t ▷ V = (λ_ V).inv) (e : X ≅ V)
    (hm : μ[X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ m) (ht : ε[X] = e.hom ≫ t) :
    Δ[X] ≫ (e.hom ⊗ₘ e.hom) = e.hom ≫ D := by
  have hm' : μ[X] = (e.hom ⊗ₘ e.hom) ≫ m ≫ e.inv := by
    rw [← Category.assoc, ← hm, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hf : e.hom ≫ D ≫ (e.inv ⊗ₘ e.inv) = Δ[X] := by
    refine eq_comul ?_ ?_
    · have h₁ : (α_ X X X).inv ≫ (e.hom ⊗ₘ e.hom) ▷ X =
          (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) ≫ (α_ V V V).inv ≫ (V ⊗ V) ◁ e.inv := by
        rw [associator_inv_naturality_assoc, ← id_tensorHom, ← tensorHom_id,
          tensorHom_comp_tensorHom, Category.comp_id, e.hom_inv_id]
      rw [hm', comp_whiskerRight, comp_whiskerRight, reassoc_of% h₁, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
        Category.id_comp, id_tensorHom_id, Category.comp_id]
      rw [reassoc_of% h, whisker_exchange_assoc, ← tensorHom_def', ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.comp_id]
    · rw [ht, comp_whiskerRight, Category.assoc, Category.assoc]
      have h₁ : (e.inv ⊗ₘ e.inv) ≫ e.hom ▷ X = V ◁ e.inv := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, e.inv_hom_id, Category.comp_id, id_tensorHom]
      rw [reassoc_of% h₁, whisker_exchange, reassoc_of% h', ← leftUnitor_inv_naturality,
        e.hom_inv_id_assoc]
  rw [← hf, Category.assoc, Category.assoc, tensorHom_comp_tensorHom, e.inv_hom_id,
    id_tensorHom_id, Category.comp_id]

end Comul

open Bordism

variable {k : Type u} [CommRing k]

/-- The space of the circle of a theory of the proofs is that of its official theory. -/
def circleSpaceIso (Z : Canon.TQFT k 1) :
    Z.toFunctor.obj Canon.Bord.circle ≅ (officialTheory Z).obj BordismB.circle :=
  Z.toFunctor.mapIso (isoInverse (bordEquivalence 1) circleIso)

/-- The Frobenius algebra is induced exactly if its four structure maps are the values of the
discs and the pairs of pants. -/
theorem isInducedFrobenius_iff_pieces (Z : Canon.TQFT k 1) (A : Canon.FrobeniusAlgebra k)
    (φ : A.X ≅ Z.toFunctor.obj Canon.Bord.circle) :
    Canon.TQFT.IsInducedFrobenius Z A φ ↔
      μ[A.X] ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫
          Functor.LaxMonoidal.μ Z.toFunctor Canon.Bord.circle Canon.Bord.circle ≫
            Z.toFunctor.map Canon.TQFT.pantsMulHom ∧
        Δ[A.X] ≫ (φ.hom ⊗ₘ φ.hom) ≫
            Functor.LaxMonoidal.μ Z.toFunctor Canon.Bord.circle Canon.Bord.circle =
          φ.hom ≫ Z.toFunctor.map Canon.TQFT.pantsComulHom ∧
        η[A.X] ≫ φ.hom = Functor.LaxMonoidal.ε Z.toFunctor ≫
          Z.toFunctor.map Canon.TQFT.discFromHom ∧
        ε[A.X] ≫ Functor.LaxMonoidal.ε Z.toFunctor =
          φ.hom ≫ Z.toFunctor.map Canon.TQFT.discToHom := by
  constructor
  · rintro ⟨-, -, -, -, h₁, h₂, h₃, h₄⟩
    exact ⟨h₁ _ Canon.TQFT.isElementaryConnected_pantsMulHom,
      h₂ _ Canon.TQFT.isElementaryConnected_pantsComulHom,
      h₃ _ Canon.TQFT.isElementaryConnected_discFromHom,
      h₄ _ Canon.TQFT.isElementaryConnected_discToHom⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨_, Canon.TQFT.isElementaryConnected_pantsMulHom⟩,
      ⟨_, Canon.TQFT.isElementaryConnected_pantsComulHom⟩,
      ⟨_, Canon.TQFT.isElementaryConnected_discFromHom⟩,
      ⟨_, Canon.TQFT.isElementaryConnected_discToHom⟩, 
      fun f hf => by rwa [hf.eq_pantsMulHom Canon.TQFT.isModelHom_of_oneCriticalPoint],
      fun f hf => by rwa [hf.eq_pantsComulHom Canon.TQFT.isModelHom_of_oneCriticalPoint],
      fun f hf => by rwa [hf.eq_discFromHom Canon.TQFT.isModelHom_of_oneCriticalPoint],
      fun f hf => by rwa [hf.eq_discToHom Canon.TQFT.isModelHom_of_oneCriticalPoint]⟩

/-- A comultiplication is the official one on the circle exactly if, after the identification of a
pair of circles, it is the value of the pair of pants. -/
theorem comp_circleComul_iff (W : BordismB.TQFT 1 (ModuleCat.{u} k)) {A : ModuleCat.{u} k}
    (e : A ≅ W.obj BordismB.circle) (m : A ⟶ A ⊗ A) :
    m ≫ (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ W.toFunctor BordismB.circle BordismB.circle =
        e.hom ≫ W.map (BordismB.Hom.mk BordismB.copants) ↔
      m ≫ (e.hom ⊗ₘ e.hom) = e.hom ≫ ModuleCat.ofHom W.circleComul := by
  rw [← Category.assoc, ← Functor.Monoidal.μIso_hom, ← Iso.eq_comp_inv, Category.assoc]
  rfl

/-- A counit is the official one on the circle exactly if, after the identification of the value of
the empty manifold with the ground ring, it is the value of the disc. -/
theorem comp_circleCounit_iff (W : BordismB.TQFT 1 (ModuleCat.{u} k)) {A : ModuleCat.{u} k}
    (e : A ≅ W.obj BordismB.circle) (m : A ⟶ 𝟙_ (ModuleCat.{u} k)) :
    m ≫ Functor.LaxMonoidal.ε W.toFunctor = e.hom ≫ W.map (BordismB.Hom.mk BordismB.cap) ↔
      m = e.hom ≫ ModuleCat.ofHom W.circleCounit := by
  rw [← Functor.Monoidal.εIso_hom, ← Iso.eq_comp_inv, Category.assoc]
  rfl

/-- A Frobenius algebra of the proofs is the one that a theory induces on the circle exactly if its
four structure maps are the official ones. -/
theorem isInducedFrobenius_iff_circleMul (Z : Canon.TQFT k 1) (A : Canon.FrobeniusAlgebra k)
    (φ : A.X ≅ Z.toFunctor.obj Canon.Bord.circle) :
    Canon.TQFT.IsInducedFrobenius Z A φ ↔
      μ[A.X] ≫ (φ ≪≫ circleSpaceIso Z).hom =
          ((φ ≪≫ circleSpaceIso Z).hom ⊗ₘ (φ ≪≫ circleSpaceIso Z).hom) ≫
            ModuleCat.ofHom (officialTheory Z).circleMul ∧
        Δ[A.X] ≫ ((φ ≪≫ circleSpaceIso Z).hom ⊗ₘ (φ ≪≫ circleSpaceIso Z).hom) =
          (φ ≪≫ circleSpaceIso Z).hom ≫ ModuleCat.ofHom (officialTheory Z).circleComul ∧
        η[A.X] ≫ (φ ≪≫ circleSpaceIso Z).hom = ModuleCat.ofHom (officialTheory Z).circleUnit ∧
        ε[A.X] = (φ ≪≫ circleSpaceIso Z).hom ≫ ModuleCat.ofHom (officialTheory Z).circleCounit := by
  let κ := isoInverse (bordEquivalence 1) circleIso
  exact (isInducedFrobenius_iff_pieces Z A φ).trans (and_congr
    (mul_iff Z.toFunctor κ φ
      (comp_isoInverse (bordEquivalence 1) circleIso circleIso_comp_map_pantsMulHom) μ[A.X])
    (and_congr ((comul_iff Z.toFunctor κ φ (comp_isoInverse_tensor (bordEquivalence 1) circleIso
        circleIso_comp_map_pantsComulHom) Δ[A.X]).trans
          (comp_circleComul_iff (officialTheory Z) (φ ≪≫ circleSpaceIso Z) Δ[A.X]))
    (and_congr (unit_iff Z.toFunctor κ φ
      (comp_isoInverse_unit (bordEquivalence 1) circleIso ε_comp_map_discFromHom) η[A.X])
    ((counit_iff Z.toFunctor κ φ
      (comp_isoInverse_counit (bordEquivalence 1) circleIso circleIso_comp_map_discToHom)
        ε[A.X]).trans
          (comp_circleCounit_iff (officialTheory Z) (φ ≪≫ circleSpaceIso Z) ε[A.X])))))

/-- **The Frobenius algebra of a two-dimensional theory.** A Frobenius algebra of the proofs is the
one that a theory induces on the circle exactly if its multiplication, its unit and its counit are
those of the official triple. -/
theorem isInducedFrobenius_iff (Z : Canon.TQFT k 1) (A : Canon.FrobeniusAlgebra k)
    (φ : A.X ≅ Z.toFunctor.obj Canon.Bord.circle) :
    Canon.TQFT.IsInducedFrobenius Z A φ ↔
      μ[A.X] ≫ (φ ≪≫ circleSpaceIso Z).hom =
          ((φ ≪≫ circleSpaceIso Z).hom ⊗ₘ (φ ≪≫ circleSpaceIso Z).hom) ≫
            ModuleCat.ofHom (officialTheory Z).frobeniusStructure.1 ∧
        η[A.X] ≫ (φ ≪≫ circleSpaceIso Z).hom =
          ModuleCat.ofHom (officialTheory Z).frobeniusStructure.2.1 ∧
        ε[A.X] = (φ ≪≫ circleSpaceIso Z).hom ≫
          ModuleCat.ofHom (officialTheory Z).frobeniusStructure.2.2 := by
  refine (isInducedFrobenius_iff_circleMul Z A φ).trans
    ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
  exact comul_comp (ModuleCat.hom_ext (officialTheory Z).circleComul_comp_circleMul_eq_rTensor)
    (ModuleCat.hom_ext (officialTheory Z).rTensor_circleCounit_comp_circleComul)
    (φ ≪≫ circleSpaceIso Z) h.1 h.2.2

end Published2.Links.TwoDim
