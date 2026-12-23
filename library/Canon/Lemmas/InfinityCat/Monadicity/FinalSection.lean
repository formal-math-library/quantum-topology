/-
Sections of relative nerves through final vertices.
-/
import Canon.InfinityCat.EndomorphismMonoidal
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibration
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre

/-!
# Sections of relative nerves through final vertices

If every value of a diagram has a chosen strongly final vertex, the relative nerve has a section
through them.  Its edge over `f : X ⟶ Y` has as component an edge from the image of the vertex
at `X` to the vertex at `Y`, which is invertible when the former is final as well.

## Main definitions and results

* `InfinityCat.SmallDeltaOp.fromNDelta`: the inverse of `SmallDeltaOp.toNDelta`.
* `InfinityCat.Monadicity.exists_section_of_isStronglyFinal`: the section.
* `InfinityCat.Monadicity.exists_component_edge`: the components of its edges.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

namespace SmallDeltaOp

/-- The nerve of `Δᵒᵖ` maps to that of its copy with morphisms in the universe `u`. -/
def fromNDelta : NDelta.{u} 1 ⟶ nerve SmallDeltaOp.{u} where
  app _ := ↾fun s => s ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- The two maps of nerves are inverse on the side of `N(Δᵒᵖ)`. -/
theorem fromNDelta_toNDelta : fromNDelta.{u} ≫ toNDelta = 𝟙 _ :=
  rfl

/-- The two maps of nerves are inverse on the side of the copy. -/
theorem toNDelta_fromNDelta : toNDelta.{u} ≫ fromNDelta = 𝟙 _ :=
  rfl

/-- The map to `N(Δᵒᵖ)` is an isomorphism. -/
instance isIso_toNDelta : IsIso (toNDelta.{u}) :=
  ⟨fromNDelta, toNDelta_fromNDelta, fromNDelta_toNDelta⟩

end SmallDeltaOp

namespace Monadicity

open Export (RelativeNerveSimplex relativeNerve)

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- The component of an included value is the value. -/
theorem lastValue_valueIncl (X : I) {k : SimplexCategory} (x : (F.obj X).obj (op k)) :
    lastValue (show RelativeNerveSimplex F k from (valueIncl F X).app (op k) x)
      (rfl : _ = X) = x :=
  ((map_eqToHom_heq F rfl _).trans (map_eqToHom_heq F rfl _)).eq.trans
    ((F.obj X).map_id_apply _ x)

/-- A choice of strongly final vertices in the values gives a section of the relative nerve
through them. -/
theorem exists_section_of_isStronglyFinal (z : ∀ i, (F.obj i) _⦋0⦌)
    (hz : ∀ i, IsStronglyFinal (z i)) :
    ∃ σ : nerve I ⟶ relativeNerve F, σ ≫ Export.relativeNerve.proj F = 𝟙 _ ∧
      ∀ X, σ.app _ (objVertex X) = (valueIncl F X).app _ (z X) := by
  let m : (nerve I) _⦋0⦌ → (relativeNerve F) _⦋0⦌ := fun b =>
    (valueIncl F (b.obj 0)).app _ (z (b.obj 0))
  obtain ⟨σ, hσ, hσp⟩ := IsFinalOver.exists_extension_vertices
    (π := Export.relativeNerve.proj F) m (𝟙 (nerve I))
    (fun b => (congrArg (fun φ : F.obj (b.obj 0) ⟶ nerve I => φ.app _ (z (b.obj 0)))
      (valueIncl_proj (b.obj 0))).trans ((SSet.const_app_vertex _ _).trans
        (ComposableArrows.ext₀ rfl)))
    fun _ b _ => isFinalOver_proj _ (by
      refine Eq.mpr (congrArg IsStronglyFinal (lastValue_valueIncl _ _)) ?_
      exact hz _)
  exact ⟨σ, hσp, fun X => hσ (objVertex X)⟩

/-- Equal simplices have equal last values. -/
theorem lastValue_congr {k : SimplexCategory} {i : I} {s t : RelativeNerveSimplex F k} (e : s = t)
    (h : s.chain.obj (Fin.last k.len) = i) (h' : t.chain.obj (Fin.last k.len) = i) :
    lastValue s h = lastValue t h' := by
  subst e
  rfl

/-- The component of the edge of a section over `f : X ⟶ Y` goes from the image of the vertex at
`X` to the vertex at `Y`. -/
theorem exists_component_edge {σ : nerve I ⟶ relativeNerve F}
    (hσ : σ ≫ Export.relativeNerve.proj F = 𝟙 _) (z : ∀ i, (F.obj i) _⦋0⦌)
    (hv : ∀ X, σ.app _ (objVertex X) = (valueIncl F X).app _ (z X)) {X Y : I} (f : X ⟶ Y) :
    ∃ e : Edge ((F.map f).app _ (z X)) (z Y),
      (Family.ofHom σ hσ).val ⦋1⦌ (homEdge f) = e.edge := by
  let φ := Family.ofHom σ hσ
  have hvert : ∀ (b : (nerve I) _⦋0⦌) (W : I) (h : b.obj (Fin.last 0) = W),
      (F.map (eqToHom h)).app _ (φ.val ⦋0⦌ b) = z W := by
    rintro b W rfl
    have hb : b = objVertex (b.obj (Fin.last 0)) := ComposableArrows.ext₀ rfl
    refine (map_eqToHom_lastValue _ _ rfl).trans ?_
    refine Eq.trans ?_ (lastValue_valueIncl _ (z (b.obj (Fin.last 0))))
    exact lastValue_congr ((congrArg (σ.app _) hb).trans (hv _)) _ _
  have key : ∀ (i : Fin 2),
      (F.map (lastTransition (𝟙 (nerve I)) (SimplexCategory.δ i) (homEdge f))).app _
          (φ.val ⦋0⦌ ((nerve I).δ i (homEdge f))) =
        (F.obj Y).δ i (φ.val ⦋1⦌ (homEdge f)) := fun i =>
    φ.compat (SimplexCategory.δ i) (homEdge f)
  refine ⟨Edge.mk (φ.val ⦋1⦌ (homEdge f)) ?_ ?_, rfl⟩
  · refine (key 1).symm.trans ?_
    rw [← hvert ((nerve I).δ 1 (homEdge f)) X rfl]
    refine Eq.trans ?_ (map_map_apply F _ _ _).symm
    refine congrArg (fun g => (F.map g).app _ _) ?_
    change _ ≫ (homEdge f).map (homOfLE (Fin.zero_le 1)) = _
    rfl
  · refine (key 0).symm.trans ?_
    rw [← hvert ((nerve I).δ 0 (homEdge f)) Y rfl]
    refine congrArg (fun g => (F.map g).app _ _) ?_
    change _ ≫ (homEdge f).map (homOfLE le_rfl) = _
    exact (congrArg (_ ≫ ·) ((homEdge f).map_id _)).trans (Category.comp_id _)

/-- If the image of the vertex at `X` is final, the component over `f : X ⟶ Y` is invertible and
the edge over it is coCartesian. -/
theorem isCoCartesianEdge_section {σ : nerve I ⟶ relativeNerve F}
    (hσ : σ ≫ Export.relativeNerve.proj F = 𝟙 _) (hF : ∀ i, Quasicategory (F.obj i))
    (z : ∀ i, (F.obj i) _⦋0⦌) (hz : ∀ i, IsStronglyFinal (z i))
    (hv : ∀ X, σ.app _ (objVertex X) = (valueIncl F X).app _ (z X)) {X Y : I} (f : X ⟶ Y)
    (hf : IsStronglyFinal ((F.map f).app _ (z X))) :
    IsCoCartesianEdge (Export.relativeNerve.proj F) (σ.app _ (homEdge f)) := by
  obtain ⟨e, he⟩ := exists_component_edge hσ z hv f
  refine isCoCartesianEdge_proj hF _ ?_
  have hc : (show RelativeNerveSimplex F ⦋1⦌ from σ.app _ (homEdge f)).chain.obj (Fin.last 1) = Y :=
    congrArg (fun c : ComposableArrows I 1 => c.obj (Fin.last 1))
      (simplexAt_chain σ hσ (homEdge f))
  refine SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := e.map (F.map (eqToHom hc.symm))) ?_
    (IsInvertibleEdge.nonempty_invStruct (hf.isInvertibleEdge (hz Y) e) |>.map fun J =>
      J.map (F.map (eqToHom hc.symm)))
  exact (congrArg ((F.map (eqToHom hc.symm)).app _) he.symm).trans
    (map_eqToHom_lastValue _ _ hc.symm)

end Monadicity

end InfinityCat
