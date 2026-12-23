import Canon.Lemmas.InfinityCat.LinearFunctors.LeftModuleOperad
import Canon.Lemmas.InfinityCat.LinearFunctors.OperadicLinear
import Canon.Lemmas.InfinityCat.LinearFunctors.OrderedMonoid
import Canon.Lemmas.InfinityCat.LinearFunctors.TensoredMonoidal
import Canon.Lemmas.SSet.ArrowVertex

/-!
# Tests for linear functors over the operad of left modules

Identities and composites of linear functors are linear.  The natural numbers act on themselves by
addition: translations are linear, and doubling is not.  Two more examples fail one of the other
conditions each.
-/

noncomputable section

namespace InfinityCat.LeftModuleOperadSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits LinearFunctors

variable {M N P : SSet.{u}} {q : M ⟶ lmNerve.{u}} {q' : N ⟶ lmNerve.{u}} {q'' : P ⟶ lmNerve.{u}}
  {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} {φ' : lmAlgebraPart q' ⟶ lmAlgebraPart q''}

/-- The identity is linear. -/
theorem isOperadicLinearFunctor_id : IsOperadicLinearFunctor q q (𝟙 _) (𝟙 M) :=
  ⟨Category.id_comp q, fun _ h => h, (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- Composites of linear functors are linear. -/
theorem isOperadicLinearFunctor_comp {F : M ⟶ N} {F' : N ⟶ P}
    (h : IsOperadicLinearFunctor q q' φ F) (h' : IsOperadicLinearFunctor q' q'' φ' F') :
    IsOperadicLinearFunctor q q'' (φ ≫ φ') (F ≫ F') :=
  ⟨by rw [Category.assoc, h'.1, h.1], fun _ he => h'.2.1 _ (h.2.1 _ he), by
    rw [← Category.assoc, h.2.2, Category.assoc, h'.2.2, Category.assoc]⟩

/-- The objects of the infinity-category of linear functors are the linear functors. -/
theorem vertex_mem_operadicLinearFunctors_iff (F : M ⟶ N) :
    homVertexEquiv M N F ∈ (operadicLinearFunctors q q' φ).obj (op ⦋0⦌) ↔
      IsOperadicLinearFunctor q q' φ F :=
  ⟨fun h => (Equiv.symm_apply_apply _ F) ▸ (vertex_mem_fullSubcomplex_iff _).1 h.2,
    vertex_mem_operadicLinearFunctors⟩

/-- A linear functor for the identity of the algebra part fixes the simplices of this part. -/
theorem apply_of_mem_algebraPart {F : M ⟶ M} (h : IsOperadicLinearFunctor q q (𝟙 _) F) {n : ℕ}
    {x : M _⦋n⦌} {y : assNerve.{u} _⦋n⦌} (hx : q.app _ x = assToLM.app _ y) : F.app _ x = x := by
  have hv : yonedaEquiv.symm x ≫ q = yonedaEquiv.symm y ≫ assToLM := by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hx]
  have := congrArg (pullback.lift _ _ hv ≫ ·) h.2.2
  simp only [pullback.lift_fst_assoc, Category.id_comp, pullback.lift_fst] at this
  rw [yonedaEquiv_symm_comp] at this
  exact yonedaEquiv.symm.injective this

/-- An edge of `C^⊛` over a morphism of `Δᵒᵖ` is an edge of `C^⊗` over its cut. -/
theorem operadicMonoidal_cutNerve :
    operadicMonoidal q ≫ FurtherTheory.AssociativeCut.simplexIso.hom ≫ cutNerve =
      pullback.fst _ _ ≫ lmAlgebraProj q := by
  rw [operadicMonoidal, Category.assoc, Iso.inv_hom_id_assoc]
  exact pullback.condition.symm

/-- An object of `M^⊛` is an inert edge of `M^⊗`, and its value in `C^⊛` is the target of this
edge. -/
theorem exists_inert_operadicTensored (v : (lmNaturalInert q : SSet.{u}) _⦋0⦌) :
    ∃ e : M _⦋1⦌, IsInertOver (q ≫ lmProj) e ∧ M.δ 0 e =
      (pullback.fst _ _ ≫ pullback.fst _ _ : pullback (lmAlgebraProj q) cutNerve ⟶ M).app _
        ((operadicTensored q).app _ v) := by
  refine ⟨edgeOfArrowVertex ((inertArrow q).app _ v), ?_, ?_⟩
  · have h := v.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h
    exact h
  · rw [← ArrowVertex.evalAt_one_app]
    exact congrArg (fun f : (lmNaturalInert q : SSet.{u}) ⟶ M => f.app _ v)
      (operadicTensored_fst q).symm

/-! ### The natural numbers act on themselves -/

/-- The natural numbers are left tensored over themselves. -/
theorem isLeftTensored_nat : SSet.IsLeftTensored (Labelled.toLM ℕ) := Labelled.isLeftTensored_toLM

variable {F : ℕ → ℕ} (hF : Monotone F) (hF' : ∀ c a, c + F a ≤ F (c + a))

/-- A monotone map `F` with `c + F a ≤ F (c + a)` gives a linear functor exactly if
`F (c + a) = c + F a`. -/
theorem isOperadicLinearFunctor_nerveMap_iff :
    IsOperadicLinearFunctor (Labelled.toLM ℕ) (Labelled.toLM ℕ) (𝟙 _)
      (nerveMap (Labelled.mapFunctor hF hF')) ↔ ∀ c a, F (c + a) = c + F a :=
  (and_iff_right rfl).trans ((and_iff_left ((Labelled.fst_nerveMap_mapFunctor hF hF').trans
    (Category.id_comp _).symm)).trans (Labelled.isCoCartesianEdge_nerveMap_mapFunctor_iff hF hF'))

/-- Translations are linear. -/
theorem isOperadicLinearFunctor_translation (k : ℕ) :
    IsOperadicLinearFunctor (Labelled.toLM ℕ) (Labelled.toLM ℕ) (𝟙 _)
      (nerveMap (Labelled.mapFunctor (F := (· + k)) (fun _ _ h => Nat.add_le_add_right h k)
        fun c a => (Nat.add_assoc c a k).ge)) :=
  (isOperadicLinearFunctor_nerveMap_iff _ _).2 fun c a => Nat.add_assoc c a k

/-- Doubling gives a map over `LM^⊗` that is the identity on the algebra part.  It is not linear,
since `2 (c + a)` is not `c + 2 a`. -/
theorem not_isOperadicLinearFunctor_double :
    ¬ IsOperadicLinearFunctor (Labelled.toLM ℕ) (Labelled.toLM ℕ) (𝟙 _)
      (nerveMap (Labelled.mapFunctor (F := (2 * ·)) (fun _ _ h => Nat.mul_le_mul_left 2 h)
        fun c a => by omega)) := fun h =>
  absurd ((isOperadicLinearFunctor_nerveMap_iff _ _).1 h 1 0) (by decide)

/-- The map that gives all labels the value `0` is a map over `LM^⊗` and preserves coCartesian
edges.  It is not linear, since it changes the algebra part. -/
theorem not_isOperadicLinearFunctor_unit :
    ¬ IsOperadicLinearFunctor (Labelled.toLM ℕ) (Labelled.toLM ℕ) (𝟙 _)
      (nerveMap (Labelled.forget ℕ ⋙ Labelled.unit ℕ)) := fun h => by
  let x : Labelled ℕ := ⟨LM.ofColor .a, fun _ => 1⟩
  have := apply_of_mem_algebraPart h (x := ComposableArrows.mk₀ x)
    (y := ULift.up (ComposableArrows.mk₀ (1 : ℕ))) (congrArg ULift.up (ComposableArrows.ext₀ rfl))
  have : (⟨LM.ofColor .a, 0⟩ : Labelled ℕ) = x := Functor.congr_obj this 0
  exact zero_ne_one (congrFun (eq_of_heq (Labelled.mk.inj this).2) (0 : Fin 1))

/-- The map that gives all points the colour `a` preserves coCartesian edges and is the identity on
the algebra part.  It is not linear, since it is not a map over `LM^⊗`. -/
theorem not_isOperadicLinearFunctor_recolor :
    ¬ IsOperadicLinearFunctor (𝟙 lmNerve.{u}) (𝟙 _) (𝟙 _) (lmToAss ≫ assToLM) := fun h => by
  have h := congrArg (fun φ : lmNerve.{u} ⟶ lmNerve.{u} =>
    ∀ i, ((φ.app _ (lmVertex (LM.ofColor .m))).down.obj 0).col i = .a) h.1
  exact LM.Color.noConfusion (h.mp (fun _ => rfl) (0 : Fin 1))

end InfinityCat.LeftModuleOperadSanity

end
