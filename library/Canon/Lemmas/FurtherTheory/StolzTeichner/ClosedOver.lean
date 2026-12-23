import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedSurface
import Canon.Lemmas.FurtherTheory.StolzTeichner.EmptyOver
import Canon.Lemmas.FurtherTheory.StolzTeichner.GluedOver
import Canon.Lemmas.FurtherTheory.StolzTeichner.TorusMaps

/-!
# Closed surfaces over a manifold

Families of closed surfaces with a smooth map to a manifold have disjoint unions, and families of
tori with such a map have pullbacks along smooth maps of the parameters.

## Main definitions

* `FurtherTheory.closedOver`: a family of closed surfaces with a map to a manifold as a bordism.
* `FurtherTheory.closedOverMap`: an isometry that is bijective on the fibres as a map of bordisms.
* `FurtherTheory.Bordism.Over.Gluing.union`: gluing along the empty collar gives a disjoint union.

## Main results

* `FurtherTheory.SuperTorus.exists_map_closedOver`: pullbacks of families of tori.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold Bordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {S' S : CSManifold.{u}}

/-- A family of closed surfaces with a smooth map to a manifold as a bordism over it. -/
def closedOver (M : EuclideanFamily S) (hM : IsProperMap M.proj) (u : M.total.SmoothMap I X) :
    Bordism.Over (emptyOver I X S) (emptyOver I X S) :=
  ⟨closedBordism M hM, u, Germ.isOver_of_isEmpty _ _ _, Germ.isOver_of_isEmpty _ _ _⟩

/-- An isometry that is bijective on the fibres makes the one family of closed surfaces over a
manifold a pullback of the other. -/
def closedOverMap {f : Hom S' S} {M' : EuclideanFamily S'} {hM' : IsProperMap M'.proj}
    {M : EuclideanFamily S} {hM : IsProperMap M.proj} {u' : M'.total.SmoothMap I X}
    {u : M.total.SmoothMap I X} (φ : EuclideanFamily.Isometry f M' M)
    (hφ : ∀ s, BijOn φ.map (M'.proj ⁻¹' {s}) (M.proj ⁻¹' {f s})) (hu : u.comp φ.map = u') :
    Map f (closedOver M' hM' u') (closedOver M hM u) :=
  ⟨closedBordismMap φ (hY' := hM') (hY := hM), isFibrewise_closedBordismMap hφ, _, rfl,
    (u.comp_comp _ _).symm.trans (congrArg (SmoothMap.comp · _) hu)⟩

theorem Collar.isUnion_of_isEmpty {Y Y' Y'' : Collar S} [IsEmpty Y.core.space]
    [IsEmpty Y'.core.space] [IsEmpty Y''.core.space] (φ : Map (.id S) Y Y'')
    (φ' : Map (.id S) Y' Y'') : φ.IsUnion φ' :=
  ⟨.sumElim (fun x => isEmptyElim x) (fun x => isEmptyElim x) fun x => isEmptyElim x,
    fun x => isEmptyElim x⟩

/-- Gluing bordisms between collars with empty cores gives their disjoint union. -/
def Bordism.Over.Gluing.union {A₀ A₁ A₂ : Collar.Over I X S} [IsEmpty A₀.1.core.space]
    [IsEmpty A₁.1.core.space] [IsEmpty A₂.1.core.space] {B : Bordism.Over A₀ A₁}
    {C : Bordism.Over A₁ A₂} {D : Bordism.Over A₀ A₂} (g : Gluing B C D) : Union B C D where
  left := ⟨g.first, g.isGluing.1.1, default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  right := ⟨g.second, g.isGluing.1.2, default, default, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩
  isUnion := by
    refine ⟨Collar.isUnion_of_isEmpty _ _, Collar.isUnion_of_isEmpty _ _, ?_⟩
    have e : (range B.outgoing.toFun)ᶜ = univ := by rw [range_eq_empty, compl_empty]
    exact (congrArg Function.Bijective (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).mp
      (g.isGluing.2.2.comp (((Equiv.setCongr e).trans (Equiv.Set.univ _)).sumCongr
        (.refl C.core)).symm.bijective)
  isOver_left := g.isOver_first
  isOver_right := g.isOver_second

namespace SuperTorus

variable {p q p' q' : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
  {V' : Opens (EuclideanSpace ℝ (Fin p'))} {τ : EuclideanSpace ℝ (Fin p) → ℂ}
  {τ' : EuclideanSpace ℝ (Fin p') → ℂ}

theorem latticePoint_comp_domainMap (hτ : ContDiffOn ℝ ∞ τ V) (hτ' : ContDiffOn ℝ ∞ τ' V')
    (l : (Fin q → ℂ) →ₗ[ℂ] Fin q' → ℂ) {b : C(V', V)}
    (hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p')) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
      fun y => (b y).1) (h : ∀ y, τ (b y) = τ' y) (k : ℤ × ℤ) :
    (latticePoint (q := q) hτ k).comp (domainMap l b hb) = latticePoint (q := q') hτ' k := by
  have e : ∀ y : V', (k.1 + k.2 * τ (b y) : ℂ) = k.1 + k.2 * τ' y := fun y => by rw [h]
  refine PlanePoint.ext (Subtype.ext (funext fun y => ?_)) (Subtype.ext (funext fun y => ?_))
    (map_zero (domainMap l b hb).onGlobal.toAlgHom)
  · exact (AlgHom.commutes (ExteriorAlgebra.map l) _).trans (congrArg (algebraMap _ _)
      (e ⟨y.1, (mem_openImage y).1⟩))
  · exact (AlgHom.commutes (ExteriorAlgebra.map l) _).trans (congrArg (fun c =>
      algebraMap _ _ (starRingEnd ℂ c)) (e ⟨y.1, (mem_openImage y).1⟩))

/-- Let `τ'` be the composite of `τ` with the smooth map `b` of the parameters.  Then every family
of tori for `τ` with a smooth map to a manifold has a pullback along `b`: the family for `τ'`. -/
theorem exists_map_closedOver (hτ : ContDiffOn ℝ ∞ τ V) (h0 : ∀ s : V, 0 < (τ s).im)
    (hτ' : ContDiffOn ℝ ∞ τ' V') (h0' : ∀ s : V', 0 < (τ' s).im) (s : ℤˣ × ℤˣ)
    (l : (Fin q → ℂ) →ₗ[ℂ] Fin q' → ℂ) {b : C(V', V)}
    (hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p')) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
      fun y => (b y).1) (h : ∀ y, τ (b y) = τ' y) (u : (family hτ h0 s).total.SmoothMap I X) :
    ∃ u' : (family hτ' h0' s).total.SmoothMap I X, Nonempty (Map (domainMap l b hb)
      (closedOver (family hτ' h0' s) (isProperMap_proj hτ' h0' s) u')
      (closedOver (family hτ h0 s) (isProperMap_proj hτ h0 s) u)) :=
  ⟨_, ⟨closedOverMap _ (bijOn_translate (latticePoint_comp_domainMap hτ hτ' l hb h)
    (a := .odd 0 (by rw [map_zero, neg_zero])) fun k => smul_zero _) rfl⟩⟩

end SuperTorus

end FurtherTheory

end
