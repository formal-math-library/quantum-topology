import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Sheets

/-!
# Biproducts and idempotents of 1-morphisms of coherent sections

The categories of 1-morphisms of coherent sections have finite biproducts and split idempotents if
the categories of 1-morphisms between their values do.
-/

universe w v u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.CoherentSections

open TwoDiagram

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}
  {x y : D.Section}

namespace TwoDiagram

/-- A family of 1-morphisms of coherent sections. -/
@[reducible]
def Sheets.ofFamily {I : Type v} (f : I → (x ⟶ y)) : Sheets x y where
  index _ := I
  perm _ := Equiv.refl I
  perm_comp _ _ _ := rfl
  app s := (f s).app _
  naturality u s := (f s).naturality u
  comp u v s := (f s).comp u v

namespace Section

/-- Matrices of 2-morphisms of coherent sections split if they split at every object. -/
theorem nonempty_matrixSplitting {I : Type v} [Fintype I] {f : I → (x ⟶ y)} (m : ∀ s t, f s ⟶ f t)
    (h : ∀ p, Nonempty (MatrixSplitting fun s t => (m s t).app p)) :
    Nonempty (MatrixSplitting m) := by
  let S := Sheets.ofFamily f
  let n {p : P} (s t : S.index p) : S.app s ⟶ S.app t := (m s t).app p
  let _ (p : P) : Fintype (S.index p) := inferInstanceAs (Fintype I)
  let T (p : P) : MatrixSplitting fun s t : S.index p => n s t := (h p).some
  have hm {p q : P} (u : p ⟶ q) (s t : S.index p) := (m s t).naturality u
  exact ⟨S.hom T hm, fun s => ⟨fun p => (T p).ι s, fun u => S.ι_preHom T hm u s⟩,
    fun s => ⟨fun p => (T p).π s, fun u => S.preHom_π T hm u s⟩,
    fun s t => hom₂_ext fun p => (T p).ι_π s t,
    hom₂_ext fun p => (map_sum (appLinear k p) _ _).trans (T p).total⟩

end Section

end TwoDiagram

variable (D)

/-- The categories of 1-morphisms of coherent sections have finite biproducts if those between
their values do. -/
theorem TwoDiagram.Section.hasFiniteBiproducts (x y : D.Section)
    (h : ∀ p, HasFiniteBiproducts (x.obj p ⟶ y.obj p)) : HasFiniteBiproducts (x ⟶ y) := by
  refine ⟨fun n => ⟨fun f => (hasBiproduct_iff_nonempty_matrixSplitting f).2
    (nonempty_matrixSplitting _ fun p => ?_)⟩⟩
  have := h p
  have e := (hasBiproduct_iff_nonempty_matrixSplitting fun s => (f s).app p).1 inferInstance
  convert e using 2
  funext s t
  split_ifs with e
  · subst e
    rfl
  · rfl

/-- Idempotent 2-morphisms of coherent sections split if those between their values do. -/
theorem TwoDiagram.Section.isIdempotentComplete (x y : D.Section)
    (h : ∀ p, IsIdempotentComplete (x.obj p ⟶ y.obj p)) : IsIdempotentComplete (x ⟶ y) := by
  refine ⟨fun f e he => (exists_split_iff_nonempty_matrixSplitting e).2
    (nonempty_matrixSplitting _ fun p => ?_)⟩
  exact (exists_split_iff_nonempty_matrixSplitting (e.app p)).1
    ((h p).idempotents_split _ _ (congrArg (fun η => Hom₂.app η p) he))

end FurtherProofs.CoherentSections
