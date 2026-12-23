import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CoherentExtension

/-!
# Fibrancy of simplicial sets of homotopy coherent natural transformations

Into a diagram of Kan complexes, restriction of homotopy coherent natural transformations along a
levelwise monomorphism of sources is a Kan fibration, and the simplicial sets of such
transformations are Kan complexes. Both follow from the extension of coherent families along
horn inclusions.

## Main results

* `HigherCat.coherentNat.fibration_precomp_of_mono`
* `HigherCat.coherentNat.kanComplex_of_kanComplex`
-/

open CategoryTheory Simplicial MonoidalCategory Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}}

namespace coherentNat

/-- The universal family restricted along the classifying map of a simplex is the family of the
simplex. -/
theorem comap_universal_eq {q : SimplexCategory} (φ : (coherentNat F G).obj (op q)) :
    (universal F G).comap (SSet.yonedaEquiv.symm φ) = φ.1 := by
  funext m σ
  ext q' ⟨a, t, s⟩
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  have h := SSet.yonedaEquiv_symm_app_objEquiv_symm φ f
  refine (congrArg (fun ψ : (coherentNat F G).obj q' =>
    (ψ.1 m σ).app q' ⟨a, t, SSet.stdSimplex.objEquiv.symm (𝟙 q'.unop)⟩) h).trans ?_
  exact congrArg (fun s => (φ.1 m σ).app q' ⟨a, t, SSet.stdSimplex.objEquiv.symm s⟩)
    (Category.id_comp f)

/-- Maps into `coherentNat F G` that restrict the universal family to the same family agree. -/
theorem hom_ext_universal {K : SSet.{u}} {f g : K ⟶ coherentNat F G}
    (h : (universal F G).comap f = (universal F G).comap g) : f = g := by
  ext Δ x
  have key : ∀ e : K ⟶ coherentNat F G,
      ((universal F G).comap e).comap (SSet.yonedaEquiv.symm x) = (e.app Δ x).1 := fun e => by
    rw [← CoherentFamily.comap_comp, ← comap_universal_eq (e.app Δ x)]
    exact congrArg (fun t : SSet.stdSimplex.obj Δ.unop ⟶ coherentNat F G => (universal F G).comap t)
      (SSet.yonedaEquiv_symm_comp x e)
  exact Subtype.ext ((key f).symm.trans ((congrArg _ h).trans (key g)))

/-- The universal family followed by restriction of sources. -/
theorem universal_precomp (α : F' ⟶ F) :
    (universal F G).precomp α = (universal F' G).comap (precomp α G) :=
  rfl

/-- A map from a horn to the transformations out of `F` extends to the simplex with prescribed
restriction to a subdiagram `F'`. -/
theorem exists_hornFiller (α : F' ⟶ F) [∀ d, Mono (α.app d)]
    (hG : ∀ d, SSet.KanComplex (G.obj d)) {n : ℕ} (i : Fin (n + 2))
    (f : (Λ[n + 1, i] : SSet.{u}) ⟶ coherentNat F G) {φ : CoherentFamily F' G Δ[n + 1]}
    (hφ : φ.IsCoherent)
    (hf : ((universal F G).comap f).precomp α = φ.comap Λ[n + 1, i].ι) :
    ∃ l : Δ[n + 1] ⟶ coherentNat F G,
      Λ[n + 1, i].ι ≫ l = f ∧ ((universal F G).comap l).precomp α = φ := by
  obtain ⟨χ, hχ, hφ', hf'⟩ := CoherentFamily.exists_extension
    (SSet.anodyneExtensions.horn_ι i) hG hφ ((universal_isCoherent F G).comap f) hf
  let x : (coherentNat F G).obj (op ⦋n + 1⦌) := ⟨χ, hχ⟩
  refine ⟨SSet.yonedaEquiv.symm x, hom_ext_universal ?_, ?_⟩
  · exact (CoherentFamily.comap_comp _ _ _).trans
      ((congrArg (CoherentFamily.comap Λ[n + 1, i].ι) (comap_universal_eq x)).trans hf')
  · exact (congrArg (CoherentFamily.precomp α) (comap_universal_eq x)).trans hφ'

/-- Restriction along a levelwise monomorphism of sources, into a diagram of Kan complexes, is a
Kan fibration. -/
theorem fibration_precomp_of_mono (α : F' ⟶ F) [∀ d, Mono (α.app d)]
    (hG : ∀ d, SSet.KanComplex (G.obj d)) : Fibration (precomp α G) := by
  rw [fibration_iff]
  rintro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨l, hl, hl'⟩ := exists_hornFiller α hG i f ((universal_isCoherent F' G).comap g) (by
    rw [CoherentFamily.precomp_comap, universal_precomp, ← CoherentFamily.comap_comp,
      ← CoherentFamily.comap_comp, sq.w])
  refine ⟨⟨⟨l, hl, hom_ext_universal ?_⟩⟩⟩
  rw [CoherentFamily.comap_comp, ← universal_precomp, ← CoherentFamily.precomp_comap]
  exact hl'

/-- Transformations into a diagram of Kan complexes form a Kan complex. -/
theorem kanComplex_of_kanComplex (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    SSet.KanComplex (coherentNat F G) := by
  refine (isFibrant_iff _).2 ((fibration_iff _).2 ?_)
  rintro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  refine ⟨fun {f g} sq => ?_⟩
  let E : D ⥤ SSet.{u} := (Functor.const D).obj (discrete.obj PEmpty)
  let α : E ⟶ F :=
    { app := fun d => { app := fun m => ↾fun e => PEmpty.elim e
                        naturality := fun _ _ _ => by ext e; exact PEmpty.elim e }
      naturality := fun _ _ _ => by ext m e; exact PEmpty.elim e }
  have : ∀ d, Mono (α.app d) := fun d => (NatTrans.mono_iff_mono_app _).2 fun m =>
    (CategoryTheory.mono_iff_injective _).2 fun e => PEmpty.elim e
  let φ : CoherentFamily E G Δ[n + 1] := fun m σ =>
    { app := fun q => ↾fun e => PEmpty.elim e.1
      naturality := fun _ _ _ => by ext e; exact PEmpty.elim e.1 }
  have ext0 : ∀ {K : SSet.{u}} (a b : CoherentFamily E G K), a = b := fun a b => by
    funext m σ
    ext q e
    exact PEmpty.elim e.1
  obtain ⟨l, hl, -⟩ := exists_hornFiller α hG i f (φ := φ)
    (fun k m θ σ => by ext q e; exact PEmpty.elim e.1) (ext0 _ _)
  exact ⟨⟨⟨l, hl, Limits.terminal.hom_ext _ _⟩⟩⟩

end coherentNat

end HigherCat
