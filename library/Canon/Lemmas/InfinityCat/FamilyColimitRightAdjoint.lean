import Canon.Lemmas.InfinityCat.FamilyColimitWhisker
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.InducedRightAdjoint
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The right adjoint of a functor out of a colimit in `Pr^L`

Let `j : R ⟶ C` be a colimit in `Pr^L` of a family over a base `S` whose colimits exist in `C`
and are preserved by the functors considered, let `L : C ⟶ D` be
colimit preserving with restriction `F₀` along `j`, and suppose that `(p, F₀) : R ⟶ S × D` has
a right adjoint `G`.  If each `d ↦ j (G (s, d))` preserves small colimits, then
`d ↦ colim_s j (G (s, d))` is a right adjoint of `L` that preserves small colimits, and it is
fully faithful as soon as every `d` is the colimit of the `L (j (G (s, d)))`, naturally in `d`.

## Main results

* `InfinityCat.preservesSmallColimits_of_colimitFamily`: pointwise colimits of colimit preserving
  maps preserve colimits.
* `InfinityCat.IsFamilyColimit.exists_rightAdjoint`: the right adjoint.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Bicategory

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

open TwoCells (timesQCat)

/-- The underlying simplicial set of a quasicategory is a quasicategory. -/
local instance quasicategory_qcatObj (C : SSet.QCat.{u}) : Quasicategory C.obj := C.property

/-- A family of colimits of colimit preserving maps preserves small colimits. -/
theorem preservesSmallColimits_of_colimitFamily {K X E : SSet.{u}} [Quasicategory X]
    [Quasicategory E]
    (hE : ∀ (L : SSet.{u}) (_ : ∀ n, Small.{w} (L.obj n)), HasColimitsOfShape L E)
    {h : (K ⊗ X) ⊗ Δ[1] ⟶ E} {a : X ⟶ E} (h₁ : ι₁ ≫ h = snd K X ≫ a)
    (hcol : ∀ x : X _⦋0⦌,
      IsColimitCocone (lift (𝟙 K) (SSet.const x) ▷ Δ[1] ≫ h) (a.app _ x))
    (hl : ∀ k : K _⦋0⦌, PreservesSmallColimits.{w} (lift (SSet.const k) (𝟙 X) ≫ ι₀ ≫ h)) :
    PreservesSmallColimits.{w} a :=
  (preservesSmallColimits_iff a).2 fun J hJ c x hc =>
    isColimitCocone_comp_of_colimitFamily h₁ hcol hc.1
      (fun k => (preservesSmallColimits_iff _).1 (hl k) J hJ c x hc) (hE J hJ _)

namespace IsFamilyColimit

/-- **The right adjoint of a functor out of a colimit in `Pr^L`**: it is the colimit of the right
adjoints on the members of the family, preserves small colimits, and is fully faithful when the
identity is the colimit of the composites with `L`. -/
theorem exists_rightAdjoint {S R C D : SSet.QCat.{u}}
    {p : R.obj ⟶ S.obj} {j : R ⟶ C} (hj : IsFamilyColimit.{w} p j.hom)
    (hSC : HasColimitsOfShape S.obj C.obj) (hD : IsPresentable.{w} D.obj)
    {L : C ⟶ D} (hL : SSet.PreservesSmallColimits.{w} L.hom)
    (hSL : PreservesColimitsOfShape S.obj L.hom)
    {F₀ : R ⟶ D} (hF₀ : AreNaturallyEquivalent (j.hom ≫ L.hom) F₀.hom)
    {G : timesQCat S D ⟶ R}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (lift p F₀.hom) : R ⟶ timesQCat S D) G)
    (hG : ∀ s : S.obj _⦋0⦌,
      SSet.PreservesSmallColimits.{w} (lift (SSet.const s) (𝟙 D.obj) ≫ G.hom ≫ j.hom)) :
    ∃ (R' : D ⟶ C) (_ : InfinityCat.Adjunction L R'),
      SSet.PreservesSmallColimits.{w} R'.hom ∧
      ∀ β : (S.obj ⊗ D.obj) ⊗ Δ[1] ⟶ D.obj,
        ι₀ ≫ β = G.hom ≫ j.hom ≫ L.hom → ι₁ ≫ β = snd S.obj D.obj →
        (∀ d : D.obj _⦋0⦌, IsColimitCocone (lift (𝟙 S.obj) (SSet.const d) ▷ Δ[1] ≫ β) d) →
          IsFullyFaithful R'.hom := by
  obtain ⟨_, hC⟩ := hj.2.2.2.1
  obtain ⟨θ⟩ := nonempty_iso_of_areNaturallyEquivalent (f := j ≫ L)
    (g := (ObjectProperty.homMk (lift p F₀.hom) : R ⟶ timesQCat S D) ≫ prodSnd S D)
    (by
      change AreNaturallyEquivalent (j.hom ≫ L.hom) (lift p F₀.hom ≫ snd S.obj D.obj)
      rwa [lift_snd])
  have hCK := fun (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) => hC.hasColimitsOfShape hK
  -- colimit families of the composites preserve small colimits
  have hR : ∀ (R' : D ⟶ C) (h : (S.obj ⊗ D.obj) ⊗ Δ[1] ⟶ C.obj),
      ι₀ ≫ h = G.hom ≫ j.hom → ι₁ ≫ h = snd S.obj D.obj ≫ R'.hom →
      (∀ d : D.obj _⦋0⦌,
        IsColimitCocone (lift (𝟙 S.obj) (SSet.const d) ▷ Δ[1] ≫ h) (R'.hom.app _ d)) →
      SSet.PreservesSmallColimits.{w} R'.hom := fun R' h h₀ h₁ hcol =>
    preservesSmallColimits_of_colimitFamily hCK h₁ hcol fun s => by
      rw [h₀]
      exact hG s
  obtain ⟨R', h, a, h₀, h₁, hcol, hff⟩ := exists_inducedRightAdjoint adj θ
    (fun d => hSC _) hSL
    (fun R' h h₀ h₁ hcol => ⟨(hj.bijective_whiskerLeft hD hL hL).1,
      (hj.bijective_whiskerLeft hC (PresentableObj.preservesSmallColimits_id C.obj)
        (PresentableObj.preservesSmallColimits_comp hL (hR R' h h₀ h₁ hcol))).2⟩)
  refine ⟨R', a, hR R' h h₀ h₁ hcol, fun β β₀ β₁ hβ => hff β ?_ ?_ hβ⟩
  · rw [β₀]
    exact (Category.assoc _ _ _).symm
  · rw [β₁]
    exact (Category.comp_id _).symm

end IsFamilyColimit

end InfinityCat
