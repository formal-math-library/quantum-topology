import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.ClassOrder
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Torsors of a split torus on a curve that are trivial off a point

On a proper integral scheme over a field a rational function without zeros and poles off a point has
order zero there. So the torsors of a split torus on a smooth projective curve with a section off a
point are told apart by the orders of these sections, which can be any cocharacters.

## Main results

* `FurtherNotions.TorsorModification.pointOrder_eq_one`: the order of a rational function.
* `FurtherNotions.TorsorModification.exists_torsors`: the torsors.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.SplitTorus
open scoped MonObj

namespace FurtherNotions.TorsorModification

section Function

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X] {x : X}
  [IsDiscreteValuationRing (X.presheaf.stalk x)] {U : X.Opens} [Nonempty U]

omit [IsDiscreteValuationRing (X.presheaf.stalk x)] in
/-- On a proper integral scheme over a field a rational function that is a unit off a point and
regular at it is a unit everywhere. -/
theorem isRationalUnit_top (f : X ⟶ Spec (.of K)) [UniversallyClosed f]
    (hU : ∀ y, y ≠ x → y ∈ U) {g : X.functionFieldˣ} (hg : IsRationalUnit U g)
    {a : X.presheaf.stalk x} (ha : algebraMap _ X.functionField a = g) :
    IsRationalUnit ⊤ g := @fun _ => by
  obtain ⟨u, hu⟩ := hg
  obtain ⟨W, hxW, w, hw⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  have hw' : X.germToFunctionField W w = (g : X.functionField) := by
    rw [← ha, ← hw, X.algebraMap_germ_eq_germToFunctionField hxW]
  let V : Bool → X.Opens := fun b => cond b U W
  have hV : ∀ b, Nonempty (V b) := fun b => by cases b <;> assumption
  let s : ∀ b, Γ(X, V b) := fun | true => (u : Γ(X, U)) | false => w
  have hs : ∀ b, X.germToFunctionField (V b) (s b) = (g : X.functionField) := fun
    | true => hu
    | false => hw'
  have hcov : (⊤ : X.Opens) ≤ iSup V := fun y _ => by
    by_cases hy : y = x
    · exact Opens.mem_iSup.2 ⟨false, hy ▸ hxW⟩
    · exact Opens.mem_iSup.2 ⟨true, hU y hy⟩
  obtain ⟨F, hF, -⟩ := X.sheaf.existsUnique_gluing' V ⊤ (fun _ => homOfLE le_top) hcov s
    fun b c => by
      have : Nonempty (V b ⊓ V c : X.Opens) := nonempty_inf (V b) (V c)
      refine X.germToFunctionField_injective (V b ⊓ V c) ?_
      exact (germToFunctionField_res inf_le_left (s b)).trans
        ((hs b).trans ((germToFunctionField_res inf_le_right (s c)).trans (hs c)).symm)
  have hFg : X.germToFunctionField ⊤ F = (g : X.functionField) :=
    ((germToFunctionField_res le_top F).symm.trans
      (congrArg (X.germToFunctionField U) (hF true))).trans hu
  obtain ⟨F', h⟩ := (isField_of_universallyClosed K f).mul_inv_cancel fun h : F = 0 =>
    g.ne_zero (hFg.symm.trans ((congrArg (X.germToFunctionField ⊤) h).trans (map_zero _)))
  exact ⟨Units.mkOfMulEqOne F F' h, hFg⟩

/-- **On a proper integral scheme over a field a rational function that is a unit off a point has
order zero at it.** -/
theorem pointOrder_eq_one (f : X ⟶ Spec (.of K)) [UniversallyClosed f]
    (hU : ∀ y, y ≠ x → y ∈ U) {g : X.functionFieldˣ} (hg : IsRationalUnit U g) :
    pointOrder x g = 1 := by
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := ValuationRing.isInteger_or_isInteger (X.presheaf.stalk x)
    (g : X.functionField)
  · exact pointOrder_eq_one_of_isRationalUnit (V := ⊤) trivial (isRationalUnit_top f hU hg ha)
  · have h := pointOrder_eq_one_of_isRationalUnit (x := x) (V := ⊤) trivial
      (isRationalUnit_top (g := g⁻¹) f hU (isRationalUnit_iff_mem_range.2
        (inv_mem (isRationalUnit_iff_mem_range.1 hg))) (ha.trans (Units.val_inv_eq_inv_val g).symm))
    rwa [map_inv, inv_eq_one] at h

end Function

section Torsor

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  {X : Over (Spec (CommRingCat.of k))} [AlgebraicGeometry.IsIntegral X.left]
  [IsLocallyNoetherian X.left] [UniversallyClosed X.hom] {x : X.left}
  [IsDiscreteValuationRing (X.left.presheaf.stalk x)] {U : X.left.Opens} [Nonempty U]

/-- All sections of a torsor off a point have one order there. -/
theorem torsorOrder_eq_of_sections (hU : ∀ y, y ≠ x → y ∈ U) {P : Over (Spec (CommRingCat.of k))}
    [RightActObj (scheme k M) P] {π : P ⟶ X}
    (hP : IsPullback (RightActObj.act (M := scheme k M) (X := P)) (fst P (scheme k M)) π π)
    [Flat π.left] [Surjective π.left] [LocallyOfFinitePresentation π.left]
    {β β' : openOver U ⟶ P} (hβ : β ≫ π = openι U) (hβ' : β' ≫ π = openι U) :
    torsorOrder hP hβ x = torsorOrder hP hβ' x := by
  obtain ⟨V, hx, σ, hσ⟩ := exists_section_nhds π hP x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have := nonempty_inf U U
  refine AddMonoidHom.toMultiplicative.injective ?_
  rw [← torsorOrder_eq hP hβ hσ hx, ← torsorOrder_eq hP hβ' hσ hx,
    ← ratTranslation_mul hP hσ hβ hβ', MonoidHom.comp_mul]
  refine (mul_one _).symm.trans (congrArg _ (MonoidHom.ext fun m => ?_))
  exact (pointOrder_eq_one X.hom (U := U ⊓ U) (fun y hy => ⟨hU y hy, hU y hy⟩)
    (isRationalUnit_ratTranslation hP hβ hβ' m)).symm

/-- A section on the whole scheme has order zero, and so have all sections off a point. -/
theorem torsorOrder_eq_zero_of_section (hU : ∀ y, y ≠ x → y ∈ U)
    {P : Over (Spec (CommRingCat.of k))} [RightActObj (scheme k M) P] {π : P ⟶ X}
    (hP : IsPullback (RightActObj.act (M := scheme k M) (X := P)) (fst P (scheme k M)) π π)
    [Flat π.left] [Surjective π.left] [LocallyOfFinitePresentation π.left]
    {β : openOver U ⟶ P} (hβ : β ≫ π = openι U) {s : X ⟶ P} (hs : s ≫ π = 𝟙 X) :
    torsorOrder hP hβ x = 0 := by
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨x, trivial⟩⟩
  have h (V : X.left.Opens) : (openι V ≫ s) ≫ π = openι V := by
    rw [Category.assoc, hs, Category.comp_id]
  refine (torsorOrder_eq_of_sections hU hP hβ (h U)).trans ?_
  refine AddMonoidHom.toMultiplicative.injective ?_
  rw [← torsorOrder_eq hP (h U) (h ⊤) (trivial : x ∈ (⊤ : X.left.Opens)),
    ratTranslation_eq hP (h ⊤) (h U) le_top le_rfl 1 (by
      rw [RightActObj.act_one, ← Category.assoc, openIncl_ι, ← Category.assoc, openIncl_ι]),
    map_one]
  exact MonoidHom.comp_one _

end Torsor

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] (M : Type u) [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Torsors that are trivial off a point.** For every cocharacter `D` of a split torus there is a
torsor on a smooth projective curve with a section off the closed point `x` whose order at `x` is
`D`. It has a global section only for `D = 0`, and no two of these torsors are isomorphic. -/
theorem exists_torsors {x : X.left} (hx : IsClosed ({x} : Set X.left)) {U : X.left.Opens}
    (hU : ∀ y, y ∈ U ↔ y ≠ x) :
    ∃ P : (M →+ ℤ) → SchemeTorsor (scheme k M) X,
      (∀ D, ∃ s : openOver U ⟶ (P D).tot, s ≫ (P D).proj = openι U) ∧
      (∀ D, (∃ s : X ⟶ (P D).tot, s ≫ (P D).proj = 𝟙 X) → D = 0) ∧
      ∀ D D', Nonempty (P D ≅ P D') → D = D' := by
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := ClassicalLanglands.CurveBridge.isDiscreteValuationRing_stalk X.hom hx
  have : Nonempty U := ⟨⟨genericPoint X.left, (hU _).2 fun h =>
    IsDiscreteValuationRing.not_isField (X.left.presheaf.stalk x)
      (h ▸ Field.toIsField X.left.functionField)⟩⟩
  have hfin : (U : Set X.left)ᶜ = {x} := Set.ext fun y => (hU y).not.trans not_not
  have hmem : ∀ y ∉ U, y = x := fun y hy => not_not.1 fun h => hy ((hU y).2 h)
  have key (D : M →+ ℤ) : ∃ a : TrivialisedTorsor (scheme k M) (openInclusion U),
      trivialisedOrder x a = D := by
    obtain ⟨c, hc⟩ := (bijective_classOrder (k := k) (M := M) (U := U)
      (hfin ▸ Set.finite_singleton x) (fun y hy => hmem y hy ▸ hx)
      (fun y hy => by rw [hmem y hy]; infer_instance)).2 fun _ => D
    obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
    exact ⟨a, congrFun hc ⟨x, fun h => (hU x).1 h rfl⟩⟩
  choose a ha using key
  refine ⟨fun D => (a D).torsor, fun D => ⟨(a D).triv, (a D).triv_proj⟩, fun D ⟨s, hs⟩ => ?_,
    fun D D' ⟨e⟩ => ?_⟩
  · have := (a D).torsor.flat
    have := (a D).torsor.surjective
    have := (a D).torsor.locallyOfFinitePresentation
    let _ := torsorActObj (a D).torsor
    exact (ha D).symm.trans (torsorOrder_eq_zero_of_section (fun y => (hU y).2)
      (a D).torsor.isPullback (a D).triv_proj hs)
  · have := (a D').torsor.flat
    have := (a D').torsor.surjective
    have := (a D').torsor.locallyOfFinitePresentation
    let _ := torsorActObj (a D').torsor
    let b : TrivialisedTorsor (scheme k M) (openInclusion U) :=
      ⟨(a D').torsor, (a D).triv ≫ e.hom.hom, by
        rw [Category.assoc, e.hom.hom_proj, (a D).triv_proj]⟩
    have h₁ : trivialisedOrder x (a D) = trivialisedOrder x b :=
      congrArg (classOrder x) (a₁ := (a D).toClass) (a₂ := b.toClass)
        (TrivialisedTorsor.toClass_eq_iff.2 ⟨e, rfl⟩)
    rw [← ha D, ← ha D', h₁]
    exact torsorOrder_eq_of_sections (fun y => (hU y).2) (a D').torsor.isPullback b.triv_proj
      (a D').triv_proj

end Curve

end FurtherNotions.TorsorModification
end
