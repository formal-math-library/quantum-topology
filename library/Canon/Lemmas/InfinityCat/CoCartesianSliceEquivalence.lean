import Canon.Lemmas.InfinityCat.CoCartesianSlice
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# When a slice spanned by coCartesian edges is the nerve of a category

Let `p : C ⟶ nerve D` be a map from a quasicategory and `P` a set of vertices of the slice under
`a` whose edges out of `a` are `p`-coCartesian.  A map from the full subcategory on `P` to the
nerve of a category `E` that recovers the image of the slice along a faithful functor is a
trivial fibration onto the nerve of the full subcategory on its values.  So it is an equivalence
as soon as every object of `E` is isomorphic to a value.

## Main results

* `InfinityCat.altSlice.isEquivalence_of_exists_iso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.altSlice

variable {D E : Type (u + 1)} [Category.{u} D] [Category.{u} E] {C : SSet.{u + 1}}
  [Quasicategory C] {p : C ⟶ nerve D} {a : C _⦋0⦌}
  {P : Set ((altSlice (SSet.const a : Δ[0] ⟶ C)) _⦋0⦌)}

omit [Quasicategory C] in
/-- Two maps from a simplex to the nerve of a category agree if they have the same vertices and
agree after a faithful functor. -/
theorem hom_nerve_ext {B : SSet.{u + 1}} {f g : B ⟶ nerve E} (U : E ⥤ D) [U.Faithful]
    (h₀ : ∀ b : B _⦋0⦌, f.app _ b = g.app _ b) (h : f ≫ nerveMap U = g ≫ nerveMap U) : f = g := by
  refine hom_ext_of_app_one fun z => ?_
  let c : ComposableArrows E 1 := f.app _ z
  let d : ComposableArrows E 1 := g.app _ z
  change c = d
  have e₀ : c.obj 0 = d.obj 0 := by
    have := h₀ (B.δ 1 z)
    rw [δ_naturality_apply, δ_naturality_apply] at this
    exact congrArg (fun s : ComposableArrows E 0 => s.obj 0) this
  have e₁ : c.obj 1 = d.obj 1 := by
    have := h₀ (B.δ 0 z)
    rw [δ_naturality_apply, δ_naturality_apply] at this
    exact congrArg (fun s : ComposableArrows E 0 => s.obj 0) this
  refine ComposableArrows.ext₁ e₀ e₁ (U.map_injective ?_)
  rw [U.map_comp, U.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom (congrArg (fun φ : B ⟶ nerve D => φ.app _ z) h)
    (homOfLE (Fin.zero_le 1))

/-- The map from the full subcategory on `P` to the nerve of `E` is an equivalence if every object
of `E` is isomorphic to a value. -/
theorem isEquivalence_of_exists_iso
    (hP : ∀ s ∈ P, IsCoCartesianEdge p (homotopyEdge (pointCylinder a) s).edge)
    (q : (fullSubcomplex (altSlice (SSet.const a : Δ[0] ⟶ C)) P : SSet.{u + 1}) ⟶ nerve E)
    {X : D} (U : E ⥤ D) [U.Faithful] (α : (Functor.const E).obj X ⟶ U)
    (hq : (q ▷ Δ[1]) ≫ nerveHomotopy α =
      ((fullSubcomplex _ P).ι ▷ Δ[1]) ≫ pointCylinder a ≫ p)
    (hE : ∀ Y : E, ∃ s : (fullSubcomplex (altSlice (SSet.const a : Δ[0] ⟶ C)) P :
      SSet.{u + 1}) _⦋0⦌, Nonempty (nerveEquiv (q.app _ s) ≅ Y)) : IsEquivalence q := by
  let S : SSet.{u + 1} := fullSubcomplex (altSlice (SSet.const a : Δ[0] ⟶ C)) P
  let V : ObjectProperty E := fun Y => ∃ s : S _⦋0⦌, nerveEquiv (q.app _ s) = Y
  let q' : S ⟶ nerve V.FullSubcategory := toNerveFull V q fun s => ⟨s, rfl⟩
  have hV : V.ι.IsEquivalence :=
    { essSurj := ⟨fun Y => by
        obtain ⟨s, ⟨i⟩⟩ := hE Y
        exact ⟨⟨_, s, rfl⟩, ⟨i⟩⟩⟩ }
  have : Quasicategory (altSlice (SSet.const a : Δ[0] ⟶ C)) := altSlice.quasicategory _
  have hq' : IsEquivalence q' := by
    refine isEquivalence_of_trivialFibration q' fun n => ⟨fun {σ τ} sq => ?_⟩
    rcases n with _ | n
    · obtain ⟨s, hs⟩ := (nerveEquiv (SSet.yonedaEquiv τ)).property
      refine ⟨⟨SSet.yonedaEquiv.symm s, ?_, ?_⟩⟩
      · ext
      · refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact nerveEquiv.injective (ObjectProperty.FullSubcategory.ext hs)
    · have : Nonempty ((Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) := ⟨stdSimplex.obj₀Equiv.symm 0⟩
      have hb : ∀ b : (Δ[n + 1] : SSet.{u + 1}) _⦋0⦌,
          b ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u + 1}).Subcomplex).obj (op ⦋0⦌) := fun b => by
        rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
        trivial
      have hw : σ ≫ q = ∂Δ[n + 1].ι ≫ τ ≫ nerveMap V.ι :=
        (congrArg (· ≫ nerveMap V.ι) sq.w :)
      obtain ⟨F, hF, hFU⟩ := exists_extension_over_nerve hP q U α hq _ hb σ _ hw
      have h : F ≫ q = τ ≫ nerveMap V.ι := hom_nerve_ext U
        (fun b => congrArg (fun φ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ nerve E => φ.app _ ⟨b, hb b⟩)
          ((congrArg (· ≫ q) hF).trans hw)) hFU
      have : Mono (nerveToFull V) := SplitMono.mono ⟨fullToNerve V, nerveToFull_fullToNerve V⟩
      have : Mono (nerveMap V.ι) := by
        rw [← nerveToFull_ι V]
        exact mono_comp _ _
      exact ⟨⟨F, hF, (cancel_mono (nerveMap V.ι)).1 h⟩⟩
  exact hq'.comp (isEquivalence_nerveMap_of_isEquivalence V.ι)

end InfinityCat.altSlice
