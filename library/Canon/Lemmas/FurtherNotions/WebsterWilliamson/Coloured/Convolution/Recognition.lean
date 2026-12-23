import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenRestrictions
import Canon.StatementNotions.WebsterWilliamson.Adic.DiagramSheaf

/-!
# Recognition of the sheaf of a diagram

The sheaf of a labelled diagram is the direct image of the constant `ℓ`-adic sheaf from the cells of
the positive crossings, extended by zero from the cells of the negative ones. A complex is this
sheaf, if it is the constant sheaf on the cells of all crossings, has no sections with support in
the complement of the cell of a positive crossing, and vanishes on the complement of the cell of a
negative one.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_adicExtension_restriction_iso`: on an open substack, the
  direct image from another one is that from the intersection.
* `FurtherNotions.WebsterWilliamson.nonempty_openExtension_letters_iso`: the recognition.
-/

open CategoryTheory DerivedCategory Functor Limits Pretriangulated WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {U V W : OpenPart S}

variable (F E) in
/-- On an open substack, the direct image from another one is that from the intersection. -/
theorem nonempty_adicExtension_restriction_iso
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A ↔ x ∈ U.1 A ∧ x ∈ V.1 A) :
    Nonempty (adicExtension F E U true ⋙ (Adic.restriction F E V).mapDerivedPlus ≅
      adicExtension F E W true ⋙ (Adic.restriction F E V).mapDerivedPlus) := by
  let I := Adic.extensionByZero F E V
  let adj := extensionByZeroDerivedAdjunction F E V
  have : IsIso adj.unit := isIso_unit_extensionByZero F E V
  obtain ⟨e⟩ := nonempty_adicExtension_inter_iso F E (U := U) (V := V) h false
  exact ⟨((adj.comp (adicExtensionAdjunction F E U)).ofNatIsoLeft
    (isoWhiskerRight (asIso adj.unit) (I ⋙ adicExtension F E U false) ≪≫
      isoWhiskerLeft I e)).rightAdjointUniq (adj.comp (adicExtensionAdjunction F E W))⟩

variable {K : Plus (Adic.ModuleSystem S F E)}

/-- A complex that vanishes on the complement of an open substack is the extension by zero of its
restriction. -/
theorem nonempty_adicExtension_false_iso (h : IsZero ((Adic.closedRestriction F E U).obj K)) :
    Nonempty ((adicExtension F E U false).obj K ≅ K) := by
  obtain ⟨f, g, δ, hδ⟩ := exists_triangle_leftAdjoint (Adic.restriction F E U) K
  have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hδ).1
    ((Adic.closedImage F E U).mapDerivedPlus.map_isZero h)
  let i := asIso f
  exact ⟨i⟩

/-- A complex without sections with support in the complement of an open substack is the direct
image of its restriction. -/
theorem nonempty_adicExtension_true_iso (h : IsZero ((Adic.closedSupport F E U).obj K)) :
    Nonempty ((adicExtension F E U true).obj K ≅ K) := by
  obtain ⟨f, g, δ, hδ⟩ := exists_triangle_rightAdjoint (Adic.restriction F E U) K
  have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hδ).1
    ((Adic.closedImage F E U).mapDerivedPlus.map_isZero h)
  exact ⟨(asIso g).symm⟩

/-- If the extensions of a complex from some open substacks are the complex, then so is the
extension from the intersection. -/
theorem nonempty_adicExtension_iso_of_forall {ι : Type*} {c : ι → OpenPart S} {l : List ι}
    (hW : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A ↔ ∀ a ∈ l, x ∈ (c a).1 A) {b : Bool}
    (h : ∀ a ∈ l, Nonempty ((adicExtension F E (c a) b).obj K ≅ K)) :
    Nonempty ((adicExtension F E W b).obj K ≅ K) := by
  obtain ⟨e⟩ := nonempty_adicExtension_iso_foldr c hW b K
  suffices Nonempty (l.foldr (fun a ↦ (adicExtension F E (c a) b).obj) K ≅ K) from
    this.map fun e' ↦ e ≪≫ e'
  clear hW e
  induction l with
  | nil => exact ⟨.refl K⟩
  | cons a l ih =>
    obtain ⟨e⟩ := ih fun a ha ↦ h a (.tail _ ha)
    exact (h a (.head l)).map fun e' ↦ (adicExtension F E (c a) b).mapIso e ≪≫ e'

/-- A complex is the direct image of the constant sheaf from `U`, extended by zero from `V`, if it
is the constant sheaf on the intersection and both extensions of the complex are the complex. -/
theorem nonempty_openExtension_iso
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A ↔ x ∈ U.1 A ∧ x ∈ V.1 A)
    (e : Nonempty ((Adic.restriction F E W).mapDerivedPlus.obj K ≅
      (Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E)))
    (hU : Nonempty ((adicExtension F E U true).obj K ≅ K))
    (hV : Nonempty ((adicExtension F E V false).obj K ≅ K)) :
    Nonempty (K ≅ Adic.openExtension F E U V) := by
  obtain ⟨e⟩ := e
  obtain ⟨e₁⟩ := hU
  obtain ⟨e₂⟩ := hV
  obtain ⟨e₃⟩ := nonempty_adicExtension_restriction_iso F E h
  obtain ⟨e₄⟩ := nonempty_single_constantSheaf_iso F E U
  obtain ⟨e₅⟩ := nonempty_single_constantSheaf_iso F E W
  let J := (Adic.restriction F E V).mapDerivedPlus
  let O := (Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E)
  let a : J.obj ((adicExtension F E W true).obj K) ≅ J.obj ((adicExtension F E W true).obj O) :=
    J.mapIso ((Adic.directImage F E W).mapIso (e ≪≫ e₅))
  exact ⟨e₂.symm ≪≫ (Adic.extensionByZero F E V).mapIso (J.mapIso e₁.symm ≪≫ e₃.app K ≪≫ a ≪≫
    e₃.symm.app O ≪≫ J.mapIso ((Adic.directImage F E U).mapIso e₄.symm))⟩

/-- Let open substacks be given for several letters, and let a complex be the constant `ℓ`-adic
sheaf on their intersection. It is the direct image from the open substacks of the positive letters,
extended by zero from those of the negative ones, if it has no sections with support in the
complement of the open substack of a positive letter, and vanishes on that of a negative one. -/
theorem nonempty_openExtension_letters_iso {ι : Type*} [Finite ι] {c : ι → OpenPart S}
    (hW : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A ↔ ∀ a, x ∈ (c a).1 A) {P : Set ι}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U.1 A ↔ ∀ a ∈ P, x ∈ (c a).1 A)
    (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ V.1 A ↔ ∀ a ∉ P, x ∈ (c a).1 A)
    (e : Nonempty ((Adic.restriction F E W).mapDerivedPlus.obj K ≅
      (Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E)))
    (h : ∀ a ∈ P, IsZero ((Adic.closedSupport F E (c a)).obj K))
    (h' : ∀ a ∉ P, IsZero ((Adic.closedRestriction F E (c a)).obj K)) :
    Nonempty (K ≅ Adic.openExtension F E U V) := by
  have key {s : Set ι} {U : OpenPart S} (hU : ∀ (A : Type) [CommRing A] [Algebra k A]
      (x : S.Points A), x ∈ U.1 A ↔ ∀ a ∈ s, x ∈ (c a).1 A) (b : Bool)
      (h : ∀ a ∈ s, Nonempty ((adicExtension F E (c a) b).obj K ≅ K)) :
      Nonempty ((adicExtension F E U b).obj K ≅ K) :=
    nonempty_adicExtension_iso_of_forall (c := c) (l := s.toFinite.toFinset.toList)
      (fun A _ _ x ↦ by simp [hU]) (by simpa using h)
  exact nonempty_openExtension_iso (fun A _ _ x ↦ by
    rw [hW, hU, hV]
    exact ⟨fun h ↦ ⟨fun a _ ↦ h a, fun a _ ↦ h a⟩, fun h a ↦ (em (a ∈ P)).elim (h.1 a) (h.2 a)⟩) e
    (key hU true fun a ha ↦ nonempty_adicExtension_true_iso (h a ha))
    (key hV false fun a ha ↦ nonempty_adicExtension_false_iso (h' a ha))

end FurtherNotions.WebsterWilliamson
