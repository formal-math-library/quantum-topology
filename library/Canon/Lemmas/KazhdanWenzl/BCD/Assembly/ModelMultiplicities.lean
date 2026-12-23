/-
Marked categorifications at all good parameters from models and one marked realisation.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Exist
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelCategories
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.RingEquiv
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Layers

/-!
# The multiplicities of the models

* `TubaWenzl.exists_realisation`: a category with a labelling and a generated nondegenerate power
  tower is a realisation of a family of walk rules if the engine gives a corner rule there.
* `TubaWenzl.WalkFamily.Realisation.exists_labelling`: a realisation with `γ = 1` is labelled by
  the diagrams of the vertices, with the eigenvalues of the parameters.
* `TubaWenzl.WalkFamily.exists_marked_of_models`: on a connected space of parameters, models at
  all points and one realisation with marks give marked categorifications at all points.
-/

open CategoryTheory MonoidalCategory Limits TensorCat KazhdanWenzl

namespace TubaWenzl

universe w v u v₂ u₂ z

/-- Isomorphic objects have isomorphic powers. -/
theorem nonempty_lpow_iso {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}
    (e : X ≅ Y) : ∀ n, Nonempty (lpow X n ≅ lpow Y n)
  | 0 => ⟨Iso.refl _⟩
  | n + 1 => by
    obtain ⟨i⟩ := nonempty_lpow_iso e n
    exact ⟨whiskerRightIso i X ≪≫ whiskerLeftIso (lpow Y n) e⟩

variable {G : Type z} [TopologicalSpace G] {F : ParamFamily ℂ G} {W : WalkFamily F}

/-- A category with a labelling closed under smaller diagrams and a generated nondegenerate
power tower on its one-box object is a realisation. -/
theorem exists_realisation {S : Set YoungDiagram} (hS : ∀ μ ∈ S, ∀ ν ≤ μ, ν ∈ S) (t : G)
    (h : HasModel.{v, u} S (F.par t)) :
    ∃ R : W.Realisation.{z, 0, v, u} t, R.γ = 1 := by
  obtain ⟨C, _, _, _, _, _, _, _, X, p, T, Y, hT, hnd, hgen, hY, ⟨e⟩, -⟩ := h
  have := ‹IsTensor ℂ C›.toIsMultitensor
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have hfin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B) := IsLocallyFinite.finite_hom
  obtain ⟨K⟩ := Tower.exists_cornerRule (T.isGenerated_of_surjective hgen) hnd (W.rule t)
  refine ⟨{
    C := C
    X := X
    pairing := p
    γ := 1
    γ_ne := one_ne_zero
    tower := T
    isPowerTower := hT
    corners := K
    isNondegenerate := hnd
    generated := hgen
    exists_retract := fun Z hZ => ?_
    hom_eq_zero := fun {m n} hm f => ?_ }, rfl⟩
  · obtain ⟨m, ⟨r⟩⟩ := exists_retract_lpow ℂ hY (.of_le hS) Z hZ
    obtain ⟨i⟩ := nonempty_lpow_iso e m
    exact ⟨m, ⟨r.trans (Retract.ofIso i)⟩⟩
  · obtain ⟨i⟩ := nonempty_lpow_iso e m
    obtain ⟨j⟩ := nonempty_lpow_iso e n
    have h0 := hom_lpow_eq_zero_of_not_modEq ℂ hY hm (i.hom ≫ f ≫ j.inv)
    rw [← cancel_epi i.hom, ← cancel_mono j.inv, Category.assoc, h0, comp_zero, zero_comp]

namespace WalkFamily

variable {S : Set YoungDiagram} (f : W.V → YoungDiagram)

/-- A realisation with `γ = 1` is labelled by the diagrams of the vertices, the generating
object at one box, with the eigenvalues of the parameters. -/
theorem Realisation.exists_labelling {t : G} (R : W.Realisation.{z, 0, v, u} t) (hγ : R.γ = 1)
    (hΓ : (W.rule t).IsMarkedBoxRule S (f ∘ (W.vertex t).symm)) :
    ∃ Y : YoungDiagram → R.C, IsBoxRuleLabelling S Y ∧ (∀ a, Nonempty (Y (f a) ≅ R.L a)) ∧
      Nonempty (Y oneBox ≅ R.X) ∧
      HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) ((F.par t).q : ℂ)
        (-((F.par t).q : ℂ)⁻¹) ((F.par t).r : ℂ)⁻¹ := by
  let := IsLocallyFinite.toAbelian ℂ R.C
  have : IsTensor ℂ R.C := { unit_end := R.isNondegenerate.1 }
  have hT : R.tower.IsPowerTower R.pairing 1 := hγ ▸ R.isPowerTower
  obtain ⟨Y, hY, hobj, hX, heig⟩ := R.corners.exists_model_obj hT R.exists_retract
    (fun m m' hm φ => R.hom_eq_zero hm φ) hΓ.isBoxRule hΓ.mem.1 hΓ.mem.2.1 hΓ.mem.2.2 hΓ.row
    hΓ.col
  refine ⟨Y, hY, fun a => ?_, hX, heig⟩
  obtain ⟨i⟩ := hobj (W.vertex t a)
  obtain ⟨j⟩ := R.corners.nonempty_iso_obj_deg R.isPowerTower R.γ_ne
    (AtLevel.vertex (a := a) ⟨le_rfl, rfl⟩ t)
  exact ⟨eqToIso (congrArg Y (congrArg f ((W.vertex t).symm_apply_apply a).symm)) ≪≫ i ≪≫ j.symm⟩

variable [PreconnectedSpace G] {A : Type w} [Ring A] {B : Set A} {x : A × A × A}

/-- **Marked categorifications at all points.** On a connected space of parameters, let every
point have a realisation with `γ = 1` and let one realisation, labelled by the diagrams of the
vertices, categorify a ring with the marks at the diagrams of one and of two boxes. Then every
point has such a categorification, with the eigenvalues of its parameters. -/
theorem exists_marked_of_models
    (hΓ : ∀ t, (W.rule t).IsMarkedBoxRule S (f ∘ (W.vertex t).symm))
    (R : ∀ t, ∃ R : W.Realisation.{z, 0, v, u} t, R.γ = 1)
    {t₀ : G} (R₀ : W.Realisation.{z, 0, v₂, u₂} t₀)
    {Y₀ : YoungDiagram → R₀.C} (hY₀ : IsBoxRuleLabelling S Y₀)
    (hobj₀ : ∀ a, Nonempty (Y₀ (f a) ≅ R₀.L a))
    (i : A ≃+* GrothendieckRing R₀.C) (hi : i '' B = GrothendieckRing.simpleClasses R₀.C)
    (hx : i x.1 = GrothendieckRing.mk (Y₀ oneBox) ∧ i x.2.1 = GrothendieckRing.mk (Y₀ twoRow) ∧
      i x.2.2 = GrothendieckRing.mk (Y₀ twoCol)) (t : G) :
    ∃ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling S X ∧
      (𝒞.iso.1 x.1 = GrothendieckRing.mk (X oneBox) ∧
        𝒞.iso.1 x.2.1 = GrothendieckRing.mk (X twoRow) ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk (X twoCol)) ∧
      HasEigenvalues (X oneBox) (X twoRow) (X twoCol) ((F.par t).q : ℂ)
        (-((F.par t).q : ℂ)⁻¹) ((F.par t).r : ℂ)⁻¹ := by
  choose R hγ using R
  obtain ⟨Y, hY, hobj, -, heig⟩ := (R t).exists_labelling f (hγ t) (hΓ t)
  let := IsLocallyFinite.toAbelian ℂ (R t).C
  have : IsTensor ℂ (R t).C := { unit_end := (R t).isNondegenerate.1 }
  let := IsLocallyFinite.toAbelian ℂ R₀.C
  have : IsTensor ℂ R₀.C := { unit_end := R₀.isNondegenerate.1 }
  refine BraidedCategorification.exists_marked_of_model
    ({ C := R₀.C, iso := ⟨i, hi⟩ } : BraidedCategorification.{0, w, v₂, u₂} ℂ B)
    hY₀ (hΓ t).mem.2.1 (hΓ t).mem.2.2 hx hY heig fun μ hμ ν hν l hl => ?_
  have hsurj : ∀ κ ∈ S, ∃ a, f a = κ := fun κ hκ => by
    obtain ⟨b, hb⟩ := (hΓ t).isBoxRule.range.symm ▸ hκ
    exact ⟨_, hb⟩
  obtain ⟨a, rfl⟩ := hsurj μ hμ
  obtain ⟨c, rfl⟩ := hsurj ν hν
  obtain ⟨b, rfl⟩ := hsurj l hl
  obtain ⟨ia⟩ := hobj a
  obtain ⟨ib⟩ := hobj b
  obtain ⟨ic⟩ := hobj c
  obtain ⟨ja⟩ := hobj₀ a
  obtain ⟨jb⟩ := hobj₀ b
  obtain ⟨jc⟩ := hobj₀ c
  rw [(Linear.homCongr ℂ ic (ia ⊗ᵢ ib)).finrank_eq, (Linear.homCongr ℂ jc (ja ⊗ᵢ jb)).finrank_eq]
  exact R₀.mult_eq R t a b c

end WalkFamily

end TubaWenzl
