/-
The complex points of the spectrum of an algebra.
-/
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Complex points of open subschemes and of spectra

The regular functions at a point of an open subscheme are those of the scheme, and open subschemes
are determined by their complex points.  The complex points of the spectrum of an algebra are its
characters.

## Main definitions

* `FurtherNotions.specAlgebra A`: the spectrum of an algebra, as a scheme over `ℂ`.
* `FurtherNotions.specPoint φ`: the point of a character.

## Main results

* `FurtherNotions.isSectionAt_map_iff`: the regular functions on an open subscheme.
* `FurtherNotions.le_of_pointsIn_subset`: open subschemes are determined by their points.
-/

open CategoryTheory AlgebraicGeometry MvPolynomial StatementNotions.SchemePoints Topology
open FurtherTheory.AnalyticPoints

noncomputable section

namespace FurtherNotions

/-- Regular functions pull back to regular functions. -/
theorem IsSectionAt.comp_map {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    {z : analyticPoints Y → ℂ} {p : analyticPoints X} (h : IsSectionAt z (map f p)) :
    IsSectionAt (z ∘ map f) p := by
  obtain ⟨V, s, hV, hs⟩ := h
  exact ⟨f.left ⁻¹ᵁ V, f.left.app V s, map_mem_pointsIn.1 hV, fun y hy =>
    (hs (map f y) (map_mem_pointsIn.2 hy)).trans (evalHom_map f y _ s)⟩

/-- The regular functions on an open subscheme. -/
theorem isSectionAt_map_iff {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    [IsOpenImmersion f.left] {z : analyticPoints Y → ℂ} {p : analyticPoints X} :
    IsSectionAt z (map f p) ↔ IsSectionAt (z ∘ map f) p := by
  refine ⟨IsSectionAt.comp_map f, fun ⟨V, s, hV, hs⟩ => ?_⟩
  have hmem (p : analyticPoints X) : map f p ∈ pointsIn (f.left ''ᵁ V) ↔ p ∈ pointsIn V := by
    rw [map_mem_pointsIn, Scheme.Hom.preimage_image_eq]
  refine ⟨f.left ''ᵁ V, (f.left.appIso V).inv s, (hmem p).2 hV, fun y hy => ?_⟩
  obtain ⟨q, rfl⟩ : y ∈ Set.range (map f) := by
    rw [range_map_eq_pointsIn]
    exact pointsIn_mono (f.left.image_le_opensRange V) hy
  refine (hs q ((hmem q).1 hy)).trans ?_
  rw [evalHom_map]
  have := congrArg (fun φ => evalHom q (map_mem_pointsIn.1 hy) (φ.hom s))
    (Scheme.Hom.appIso_inv_app f.left V)
  refine Eq.trans ?_ this.symm
  exact (evalHom_res (f.left.preimage_image_eq V).le q _ s).symm

/-- The closed points of a scheme locally of finite type over `ℂ` are the complex points. -/
theorem exists_basePoint_eq {X : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType X.hom]
    {x : X.left} (hx : IsClosed {x}) : ∃ p : analyticPoints X, basePoint p = x :=
  ⟨⟨pointOfClosedPoint X.hom x hx, (pointOfClosedPoint_comp X.hom x hx).trans (by simp)⟩,
    pointOfClosedPoint_apply X.hom x hx _⟩

/-- An open subscheme is contained in another one when its complex points are. -/
theorem le_of_pointsIn_subset {X : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType X.hom]
    {V W : X.left.Opens} (h : pointsIn V ⊆ pointsIn W) : V ≤ W := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have h1 : (V : Set X.left) ∩ (W : Set X.left)ᶜ ∩ closedPoints X.left = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨⟨hV, hW⟩, hx⟩
    obtain ⟨p, rfl⟩ := exists_basePoint_eq hx
    exact hW (mem_pointsIn_iff.1 (h (mem_pointsIn_iff.2 hV)))
  have h2 := JacobsonSpace.closure_inter_closedPoints_eq_closure
    (V.2.isLocallyClosed.inter W.2.isClosed_compl.isLocallyClosed)
  intro x hx
  by_contra hW
  have h3 := h2.ge (subset_closure ⟨hx, hW⟩)
  rw [show V.1 ∩ W.1ᶜ ∩ closedPoints X.left = ∅ from h1, closure_empty] at h3
  exact h3

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- The spectrum of an algebra, as a scheme over `ℂ`. -/
abbrev specAlgebra : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))

instance : IsAffine (specAlgebra A).left :=
  inferInstanceAs (IsAffine (Spec (.of A)))

/-- The constants among the functions on the spectrum. -/
theorem constHom_specAlgebra : constHom (X := specAlgebra A) ⊤ =
    (Scheme.ΓSpecIso (.of A)).inv.hom.comp (algebraMap ℂ A) := by
  have e : (specAlgebra A).hom.appLE ⊤ ⊤ (le_preimage_top ⊤) = (specAlgebra A).hom.appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [constHom, e]
  exact (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ A)))).symm

variable {A}

/-- A character of an algebra as a point of its spectrum. -/
def specPoint (φ : A →ₐ[ℂ] ℂ) : analyticPoints (specAlgebra A) :=
  ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => φ.commutes c)⟩

/-- The values at a point of the spectrum. -/
theorem evalHom_specPoint (φ : A →ₐ[ℂ] ℂ) (h : specPoint φ ∈ pointsIn ⊤) (a : A) :
    evalHom (specPoint φ) h ((Scheme.ΓSpecIso (.of A)).inv a) = φ a := by
  have e : (toHom (specPoint φ)).appLE ⊤ ⊤ (le_preimage h) =
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop := Scheme.Hom.appLE_eq_app _
  have e' := congrArg (fun ψ => ψ.hom ((Scheme.ΓSpecIso (.of A)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom))
  rw [evalHom, e]
  refine e'.trans ?_
  exact congrArg φ (congrArg (fun ψ => ψ.hom a) (Scheme.ΓSpecIso (.of A)).inv_hom_id)

/-- The points of the spectrum of an algebra are its characters. -/
theorem specPoint_surjective : Function.Surjective (specPoint (A := A)) := by
  intro p
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (toHom p)
  have h1 : CommRingCat.ofHom (algebraMap ℂ A) ≫ φ = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, hφ, Spec.map_id]
    exact toHom_comp p)
  exact ⟨{ φ.hom with commutes' := fun c => congrArg (fun ψ => ψ.hom c) h1 }, toHom_injective hφ⟩

theorem specPoint_injective : Function.Injective (specPoint (A := A)) := fun φ ψ h =>
  AlgHom.ext fun a => by
    have h1 : specPoint φ ∈ pointsIn ⊤ := le_preimage_top_of _
    have h2 : specPoint ψ ∈ pointsIn ⊤ := le_preimage_top_of _
    rw [← evalHom_specPoint φ h1, ← evalHom_specPoint ψ h2]
    simp only [h]

end FurtherNotions
