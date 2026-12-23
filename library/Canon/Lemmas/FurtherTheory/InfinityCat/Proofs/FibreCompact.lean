/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.OrthogonalValues
import Canon.Bridge.Proofs.InfinityCat.GeneratorTransport
import Canon.Lemmas.InfinityCat.AssociatedValue
import Canon.Lemmas.InfinityCat.FamilySheaves.MemberTransfer
import Canon.Lemmas.InfinityCat.Proofs.LimitPresentation

/-!
# Sections with compact values

An object of the total space of a coCartesian fibration is compact in its fibre or not, and this
does not change along a coCartesian edge over an invertible edge of the base, nor under equivalences
over the base and base change.  So a coCartesian section over `K` has compact values everywhere as
soon as it has them on a presentation of `K` that meets every object up to equivalence.

## Main definitions

* `FurtherTheory.IsFibreCompact q x`: the object `x` is compact in its fibre.

## Main results

* `FurtherTheory.exists_isEquivalence_sections_isFibreCompact`: the sections over `K` and those over
  a presentation of `K` are equivalent, and compact values correspond.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open scoped Cardinal

namespace FurtherTheory

variable {X Y B S : SSet.{u}}

/-- A vertex lies in the fibre over its image. -/
theorem mem_fibre_app (q : X ⟶ B) (x : X _⦋0⦌) : x ∈ (fibre q (q.app _ x)).obj (op ⦋0⦌) :=
  Subcomplex.mem_ofSimplex_obj (q.app _ x)

/-- The object `x` of the total space of `q` is compact in its fibre. -/
def IsFibreCompact (q : X ⟶ B) (x : X _⦋0⦌) : Prop :=
  SSet.IsCardinalCompact.{w} ℵ₀ (X := (fibre q (q.app _ x) : SSet.{u})) ⟨x, mem_fibre_app q x⟩

/-- An object of a fibre is compact there exactly when it is compact in its fibre. -/
theorem isFibreCompact_iff {q : X ⟶ B} {s : B _⦋0⦌} (y : (fibre q s : SSet.{u}) _⦋0⦌) :
    IsFibreCompact.{w} q y.1 ↔ SSet.IsCardinalCompact.{w} ℵ₀ y := by
  obtain ⟨x, hx⟩ := y
  obtain rfl := (vertex_mem_fibre_iff q s x).1 hx
  rfl

/-- Equivalences over the base keep and reflect compactness in the fibres. -/
theorem isFibreCompact_app_iff {p : X ⟶ B} {q : Y ⟶ B} [InnerFibration p] [InnerFibration q]
    {e : X ⟶ Y} (he : IsEquivalenceOver p q e) (x : X _⦋0⦌) :
    IsFibreCompact.{w} q (e.app _ x) ↔ IsFibreCompact.{w} p x :=
  (isFibreCompact_iff ((fibreMap e he.1 _).app _ ⟨x, mem_fibre_app p x⟩)).trans
    ((he.isEquivalence_fibreMap _).isCardinalCompact_iff ℵ₀ _)

/-- Compactness in the fibres is kept and reflected by base change. -/
theorem isFibreCompact_app_iff_of_isPullback {p : X ⟶ B} {p' : Y ⟶ S} {t : Y ⟶ X} {g : S ⟶ B}
    [InnerFibration p] [InnerFibration p'] (sq : IsPullback t p' p g) (y : Y _⦋0⦌) :
    IsFibreCompact.{w} p (t.app _ y) ↔ IsFibreCompact.{w} p' y := by
  have := quasicategory_fibre p' (p'.app _ y)
  exact (isFibreCompact_iff ((fibreIsoOfIsPullback sq (p'.app _ y)).hom.app _
    ⟨y, mem_fibre_app p' y⟩)).trans ((isEquivalence_of_isIso
      (fibreIsoOfIsPullback sq (p'.app _ y)).hom).isCardinalCompact_iff ℵ₀ _)

/-- The ends of a coCartesian edge over an invertible edge are compact in their fibres together. -/
theorem isFibreCompact_iff_of_isCoCartesianEdge [Quasicategory B] {p : X ⟶ B}
    (hp : IsCoCartesianFibration p) {x y : X _⦋0⦌} {e : Edge x y}
    (he : IsCoCartesianEdge p e.edge) (hi : B.IsInvertibleEdge (p.app _ e.edge)) :
    IsFibreCompact.{w} p x ↔ IsFibreCompact.{w} p y := by
  have := hp.1
  have : ∀ s, Quasicategory (fibre p s : SSet.{u}) := quasicategory_fibre p
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (e.map p)
  obtain ⟨i⟩ := hF.nonempty_hoObj_iso hp ⟨x, mem_fibre_app p x⟩ he rfl e.src_eq
    (y := ⟨y, mem_fibre_app p y⟩) e.tgt_eq
  have hi' : B.IsInvertibleEdge (e.map p).edge := hi
  exact ((hF.isEquivalence_of_isInvertibleEdge hp hi').isCardinalCompact_iff ℵ₀ _).symm.trans
    ⟨fun h => isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩ h,
      fun h => isCardinalCompact_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩ h⟩

/-- **Sections with compact values over a presentation.** Let `p` be a coCartesian fibration over `A`
whose base change along `L : C ⟶ A` is equivalent over `C` to `q`, and let `b : P ⟶ C` be a
presentation of `π : K ⟶ A` that meets every object of `K` up to equivalence.  Then the sections of
`p` over `K` are those of `q` over `P`, and the ones with compact values are the same. -/
theorem exists_isEquivalence_sections_isFibreCompact {A C K P M M₁ M₂ : SSet.{u}} {L : C ⟶ A}
    {π : K ⟶ A} {a : P ⟶ K} {b : P ⟶ C} [Quasicategory C] [Quasicategory K] (w : a ≫ π = b ≫ L)
    {p : M ⟶ A} (hp : IsCoCartesianFibration p) {t₁ : M₁ ⟶ M} {r₁ : M₁ ⟶ K}
    (sq₁ : IsPullback t₁ r₁ p π) {t₂ : M₂ ⟶ M} {r₂ : M₂ ⟶ C} (sq₂ : IsPullback t₂ r₂ p L)
    {q : X ⟶ C} (hq : IsCoCartesianFibration q) {e : M₂ ⟶ X} (he : IsEquivalenceOver r₂ q e)
    (ha : IsEquivalence (coCartesianSectionsRestrict p (fst K (Δ[0] : SSet.{u}) ≫ π) a))
    (hes : ∀ z : K _⦋0⦌, ∃ y : P _⦋0⦌, Nonempty (hoObj (a.app _ y) ≅ hoObj z)) :
    ∃ Θ : (coCartesianSections r₁ (fst K (Δ[0] : SSet.{u})) : SSet.{u}) ⟶
        coCartesianSections q (fst P (Δ[0] : SSet.{u}) ≫ b),
      IsEquivalence Θ ∧ ∀ σ,
        (∀ y, IsFibreCompact.{w} q ((Θ ≫ coCartesianSectionsEval q
          (fst P (Δ[0] : SSet.{u}) ≫ b) y).app _ σ)) ↔
        ∀ z, IsFibreCompact.{w} r₁
          ((coCartesianSectionsEval r₁ (fst K (Δ[0] : SSet.{u})) z).app _ σ) := by
  have hr₁ := hp.of_isPullback sq₁
  have := hp.1
  have := hr₁.1
  have := (hp.of_isPullback sq₂).1
  have := hq.1
  obtain ⟨Θ, hΘ, hv⟩ := exists_isEquivalence_sections_of_isPullback w hp sq₁ sq₂ hq he ha
  refine ⟨Θ, hΘ, fun σ => ?_⟩
  have key : ∀ y, IsFibreCompact.{w} q ((Θ ≫ coCartesianSectionsEval q
      (fst P (Δ[0] : SSet.{u}) ≫ b) y).app _ σ) ↔ IsFibreCompact.{w} r₁
        ((coCartesianSectionsEval r₁ (fst K (Δ[0] : SSet.{u})) (a.app _ y)).app _ σ) := fun y => by
    obtain ⟨v, hv₁, -, hv₃⟩ := hv y
    rw [hv₃]
    refine (isFibreCompact_app_iff he (v.app _ σ)).trans ?_
    rw [← isFibreCompact_app_iff_of_isPullback sq₂, ← isFibreCompact_app_iff_of_isPullback sq₁]
    exact iff_of_eq (congrArg (fun f => IsFibreCompact.{w} p (f.app _ σ)) hv₁)
  refine ⟨fun h z => ?_, fun h y => (key y).2 (h _)⟩
  obtain ⟨y, ⟨i⟩⟩ := hes z
  obtain ⟨f, hf⟩ := exists_isInvertibleEdge_of_hoObj_iso i
  obtain ⟨ε, hε, hεc⟩ := exists_isCoCartesianEdge_eval σ f
  exact (isFibreCompact_iff_of_isCoCartesianEdge hr₁ hεc
    (hε ▸ (isInvertibleEdge_iff_edge f).1 hf)).1 ((key y).1 (h y))

/-- **Limits and sections with compact values.** Let the diagram `D` on `A` classify, on `C`, the
members at `{*, 1}` of the family `p`.  The coCartesian sections of `D` over `K` are then the objects
of the sections of `p` over a presentation `P` of `K`, and the ones with compact values are the
same. -/
theorem exists_isEquivalence_underlying_isFibreCompact {A C K P M : SSet.{u}} {L : C ⟶ A}
    {π : K ⟶ A} {a : P ⟶ K} {b : P ⟶ C} [Quasicategory C] [Quasicategory K] (w : a ≫ π = b ≫ L)
    {D : SSet.uliftFunctor.{u + 1, u}.obj A ⟶ CatInfty.{u}} {p : M ⟶ C ⊗ NFin.{u}}
    (hp : IsCoCartesianFibration p)
    {e : catElements (SSet.uliftFunctor.{u + 1, u}.map L ≫ D) ⟶ _}
    (he : IsClassifyingEquivalence _ (FamilySheaves.oneProj p) e)
    (ha : IsEquivalence (coCartesianSectionsRestrict (catElements.proj D)
      (fst K (Δ[0] : SSet.{u}) ≫ π) a))
    (hes : ∀ z : K _⦋0⦌, ∃ y : P _⦋0⦌, Nonempty (hoObj (a.app _ y) ≅ hoObj z)) :
    ∃ F : (coCartesianSections (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map π ≫ D))
        (fst K (Δ[0] : SSet.{u})) : SSet.{u}) ⟶
          underlying (coCartesianSectionsProj p (b ▷ NFin.{u})),
      IsEquivalence F ∧ ∀ σ,
        (∀ y, IsFibreCompact.{w} p
          ((coCartesianSectionsEval p (b ▷ NFin.{u}) y).app _ (F.app _ σ).1)) ↔
        ∀ z, IsFibreCompact.{w} (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map π ≫ D))
          ((coCartesianSectionsEval _ (fst K (Δ[0] : SSet.{u})) z).app _ σ) := by
  have := hp.1
  have := he.1.1
  obtain ⟨Θ, hΘ, hc⟩ := exists_isEquivalence_sections_isFibreCompact.{w} w
    (isCoCartesianFibration_catElementsProj D) (isPullback_elementsPull CatObj.forget π D)
    (isPullback_elementsPull CatObj.forget L D) he.1 he.2 ha hes
  obtain ⟨φ, hφ, hφe⟩ := exists_isIso_sections_underlying hp b
  refine ⟨Θ ≫ φ, hΘ.comp (have := hΘ.2.1; isEquivalence_of_isIso φ), fun σ => ?_⟩
  refine Iff.trans (forall_congr' fun y => ?_) (hc σ)
  rw [← isFibreCompact_app_iff_of_isPullback FamilySheaves.isPullback_oneProj]
  exact iff_of_eq (congrArg (fun f => IsFibreCompact.{w} p (f.app _ (Θ.app _ σ))) (hφe y))

end FurtherTheory
