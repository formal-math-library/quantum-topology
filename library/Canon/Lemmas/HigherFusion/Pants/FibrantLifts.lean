/-
Lifting cells of injectively fibrant diagrams.
-/
import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherFusion.Pants.FibrantDiagrams

/-!
# Lifting cells of injectively fibrant diagrams

A diagram of simplicial sets that has lifts against all levelwise trivial cofibrations has lifts of
its simplices too, with prescribed faces.

* `HigherFusion.Pants.exists_extension_faces`: simplices extend, with given faces.
* `HigherFusion.Pants.fibration_of_faces`: the faces of simplices are a fibration.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace HigherFusion.Pants

section Faces

variable {C : Type*} [Category.{0} C] {Z : C ⥤ SSet.{u}}

/-- A diagram is also one over the product with a point. -/
theorem isInjectivelyFibrant_uncurry_const (hZ : IsInjectivelyFibrant Z) :
    IsInjectivelyFibrant (Functor.uncurry.obj (Z ⋙ Functor.const (Discrete PUnit.{1}))) := by
  intro A B i _ hi f
  let G : C ⥤ C × Discrete PUnit.{1} := Prod.sectL C ⟨⟨⟩⟩
  have h {c c' : C} (g : c ⟶ c') : (Functor.uncurry.obj
      (Z ⋙ Functor.const (Discrete PUnit.{1}))).map (G.map g) = Z.map g := Category.comp_id _
  let f' : G ⋙ A ⟶ Z :=
    { app c := f.app (G.obj c)
      naturality c c' g := (f.naturality (G.map g)).trans (congrArg (_ ≫ ·) (h g)) }
  have : Mono (Functor.whiskerLeft G i) :=
    have (c : C) : Mono ((Functor.whiskerLeft G i).app c) := inferInstanceAs (Mono (i.app _))
    NatTrans.mono_of_mono_app _
  obtain ⟨g, hg⟩ := hZ (Functor.whiskerLeft G i) (fun c => hi _) f'
  refine ⟨{ app d := g.app d.1
            naturality d d' φ := ?_ }, ?_⟩
  · have hφ : φ = G.map φ.1 := Prod.ext rfl (Subsingleton.elim _ _)
    refine (congrArg (B.map · ≫ g.app d'.1) hφ).trans ((g.naturality φ.1).trans
      (congrArg (g.app d.1 ≫ ·) ((h φ.1).symm.trans ?_)))
    exact congrArg (Functor.uncurry.obj (Z ⋙ Functor.const (Discrete PUnit.{1}))).map hφ.symm
  · ext d : 2
    exact congrArg (fun t => t.app d.1) hg

/-- **Simplices of an injectively fibrant diagram extend** with given faces. -/
theorem exists_extension_faces (hZ : IsInjectivelyFibrant Z) {c₀ : C} {K L : SSet.{u}} (i : K ⟶ L)
    [Mono i] (hi : IsWeakEquivalence i) {ι : Type*} {c : ι → C} (s : ∀ j, c₀ ⟶ c j)
    (u : K ⟶ Z.obj c₀) (v : ∀ j, L ⟶ Z.obj (c j)) (hu : ∀ j, i ≫ v j = u ≫ Z.map (s j))
    (hv : ∀ {j j' d} (t : c j ⟶ d) (t' : c j' ⟶ d), s j ≫ t = s j' ≫ t' →
      v j ≫ Z.map t = v j' ≫ Z.map t') :
    ∃ w : L ⟶ Z.obj c₀, i ≫ w = u ∧ ∀ j, w ≫ Z.map (s j) = v j := by
  let E := Functor.const (C := SSet.{u}) (Discrete PUnit.{1})
  let Q {d : C} (r : c₀ ⟶ d) : Prop := ∃ j, ∃ t : c j ⟶ d, s j ≫ t = r
  have key {d} (r : c₀ ⟶ d) (h : Q r) {j} (t : c j ⟶ d) (ht : s j ≫ t = r) :
      v h.choose ≫ Z.map h.choose_spec.choose = v j ≫ Z.map t :=
    hv _ _ (h.choose_spec.choose_spec.trans ht.symm)
  have : Mono (E.map i) :=
    have (e : Discrete PUnit.{1}) : Mono ((E.map i).app e) := inferInstanceAs (Mono i)
    NatTrans.mono_of_mono_app _
  obtain ⟨w, hw, hw'⟩ := exists_extension_rel (Z := Z ⋙ E) (isInjectivelyFibrant_uncurry_const hZ)
    (E.map i) (fun _ => hi) Q
    (fun r g ⟨j, t, h⟩ => ⟨j, t ≫ g, by rw [← h, Category.assoc]⟩) (E.map u)
    (fun r h => E.map (v h.choose ≫ Z.map h.choose_spec.choose))
    (fun r g h => by
      refine (congrArg E.map ?_).trans (E.map_comp _ _)
      obtain ⟨j, t, ht⟩ := h
      rw [key _ _ (t ≫ g) (by rw [← ht, Category.assoc]), key _ _ t ht, Z.map_comp, Category.assoc])
    (fun r h => by
      refine (E.map_comp _ _).symm.trans ((congrArg E.map ?_).trans (E.map_comp _ _))
      obtain ⟨j, t, ht⟩ := h
      rw [key _ _ t ht, reassoc_of% hu, ← ht, Z.map_comp])
  refine ⟨w.app ⟨⟨⟩⟩, congrArg (fun t => t.app ⟨⟨⟩⟩) hw, fun j => ?_⟩
  have h : Q (s j) := ⟨j, 𝟙 _, Category.comp_id _⟩
  refine (congrArg (fun t => t.app ⟨⟨⟩⟩) (hw' (s j) h)).trans
    ((key _ h (𝟙 _) (Category.comp_id _)).trans ?_)
  rw [Z.map_id, Category.comp_id]

/-- **Restriction of an injectively fibrant diagram to some faces is a Kan fibration**: here `P` is
the space of compatible families of faces. -/
theorem fibration_of_faces (hZ : IsInjectivelyFibrant Z) {c₀ : C} {P : SSet.{u}} (p : Z.obj c₀ ⟶ P)
    {ι : Type*} {c : ι → C} (s : ∀ j, c₀ ⟶ c j) (q : ∀ j, P ⟶ Z.obj (c j))
    (hq : ∀ j, p ≫ q j = Z.map (s j))
    (hP : ∀ {T : SSet.{u}} {f g : T ⟶ P}, (∀ j, f ≫ q j = g ≫ q j) → f = g)
    (hc : ∀ {j j' d} (t : c j ⟶ d) (t' : c j' ⟶ d), s j ≫ t = s j' ≫ t' →
      q j ≫ Z.map t = q j' ≫ Z.map t') : Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  rintro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨w, hw, hw'⟩ := exists_extension_faces hZ (SSet.horn (n + 1) i).ι
    (fun W _ => HomotopyClass.precomp_bijective_of_anodyneExtensions
      (SSet.anodyneExtensions.horn_ι i) W) s f (fun j => g ≫ q j)
    (fun j => by rw [← hq, ← sq.w_assoc])
    fun t t' e => by rw [Category.assoc, Category.assoc, hc t t' e]
  exact ⟨⟨⟨w, hw, hP fun j => by rw [Category.assoc, hq, hw']⟩⟩⟩

end Faces

end HigherFusion.Pants

end
