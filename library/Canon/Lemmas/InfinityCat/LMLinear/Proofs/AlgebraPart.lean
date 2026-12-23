/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CosieveNerve
import Canon.Lemmas.InfinityCat.LeftFibrationOver
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.Functors
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration

/-!
# The part over `Assoc^⊗` as a family over `LM^⊗`

A morphism of `LM^⊗` that starts in `Assoc^⊗` stays there.  So the part over `Assoc^⊗` of a
coCartesian fibration over `LM^⊗` is itself a coCartesian fibration over `LM^⊗`.  Its pullback along
the functor from the interval over `N(Δᵒᵖ)` is the monoidal infinity-category over `N(Δᵒᵖ)`.

## Main results

* `InfinityCat.LMLinear.isDiscreteLeftFibration_assToLM`: the cosieve `Assoc^⊗`.
* `InfinityCat.LMLinear.leftFibrations_fst`: the inclusion of the part over `Assoc^⊗`.
* `InfinityCat.LMLinear.isPullback_algebraPartMap`: its pullback.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory.WeakEnrichment

noncomputable section

namespace InfinityCat.LMLinear

/-- **`Assoc^⊗` is a cosieve in `LM^⊗`**: a simplex of `LM^⊗` lies in it as soon as its first vertex
does. -/
theorem isDiscreteLeftFibration_assToLM : IsDiscreteLeftFibration assToLM.{u} := by
  have : Ass.toLM.Full := ⟨fun f ↦ ⟨f.toAss, rfl⟩⟩
  have : Ass.toLM.Faithful := ⟨fun h ↦ congrArg LM.Hom.toAss h⟩
  have h := isDiscreteLeftFibration_nerveMap_of_cosieve Ass.toLM (fun _ _ h ↦ congrArg LM.n h)
    fun c d f ↦ ⟨d.n, by
      obtain ⟨n, col⟩ := d
      refine congrArg (LM.mk n) (funext fun j ↦ ?_)
      obtain ⟨k, hk⟩ := f.coloring j
      change _ = _ ++ if col j = .m then _ else _ at hk
      cases h : col j
      · rfl
      · have hm : LM.Color.m ∈ List.map (fun _ ↦ LM.Color.a) (f.toAss.fibre j) := by
          refine hk.symm ▸ ?_
          simp [h]
        simp at hm⟩
  intro n t x hx
  obtain ⟨y, ⟨hy, hy₀⟩, hu⟩ := h n t.down x.down (congrArg ULift.down hx)
  exact ⟨⟨y⟩, ⟨congrArg ULift.up hy, congrArg ULift.up hy₀⟩, fun z hz ↦
    congrArg ULift.up (hu z.down ⟨congrArg ULift.down hz.1, congrArg ULift.down hz.2⟩)⟩

/-- Only the end `1` of the interval goes to `Assoc^⊗`. -/
theorem snd_eq_one_of_toLM_obj_eq {c : Assoc} {x : SimplexCategoryᵒᵖ × Fin 2}
    (h : Ass.toLM.obj c = lcutGammaFunctor.obj x) : x.2 = 1 := by
  have hc : ∀ y : LM, Ass.toLM.obj c = y → ∀ i, y.col i = .a := by
    rintro _ rfl i
    rfl
  obtain ⟨a, b⟩ := x
  fin_cases b
  · have h₀ : (if Fin.last a.unop.len = Fin.last a.unop.len then LM.Color.m else .a) = .a :=
      hc _ h (Fin.last _)
    simp at h₀
  · rfl

/-- The end `1` of the interval over `N(Δᵒᵖ)` is a cosieve. -/
theorem isDiscreteLeftFibration_deltaOpArrowEnd :
    IsDiscreteLeftFibration (deltaOpArrowEnd.{u} 1) := by
  let F : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2) :=
    AsSmall.down ⋙ (𝟭 _).prod' ((Functor.const _).obj 1) ⋙ AsSmall.up
  have : F.Full := ⟨fun f ↦ ⟨⟨f.down.1⟩, ULift.ext _ _ (Prod.ext rfl (Subsingleton.elim _ _))⟩⟩
  have : F.Faithful := ⟨fun h ↦ ULift.ext _ _ (congrArg (fun f ↦ f.down.1) h)⟩
  refine isDiscreteLeftFibration_nerveMap_of_cosieve F
    (fun x y h ↦ ULift.ext _ _ (congrArg (fun z ↦ (AsSmall.down.obj z).1) h)) fun c d f ↦
      ⟨⟨(AsSmall.down.obj d).1⟩, ULift.ext _ _ (Prod.ext rfl ?_)⟩
  exact le_antisymm (leOfHom f.down.2) (Fin.le_last _)

/-- **Over `Assoc^⊗`** the interval over `N(Δᵒᵖ)` is its end `1`. -/
theorem isPullback_cutMap :
    IsPullback cutMap.{u} (deltaOpArrowEnd 1) assToLM lcutGammaNerve := by
  refine IsPullback.of_forall_isPullback_app fun Δ ↦ ?_
  rw [Types.isPullback_iff]
  have w := NatTrans.congr_app cutMap_comp.{u} Δ
  refine ⟨w, fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · exact congrArg (fun t : ComposableArrows _ Δ.unop.len ↦
      t ⋙ AsSmall.down ⋙ CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up) h.2
  · change ComposableArrows (AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2)) Δ.unop.len at y
    have hy : (AsSmall.down.obj (y.obj 0)).2 = 1 :=
      snd_eq_one_of_toLM_obj_eq (c := x.down.obj 0) (congrArg
        (fun t : lmNerve.{u}.obj Δ ↦ t.down.obj 0) h)
    obtain ⟨z, ⟨hz, -⟩, -⟩ := isDiscreteLeftFibration_deltaOpArrowEnd Δ.unop.len y
      (ComposableArrows.mk₀ ⟨(AsSmall.down.obj (y.obj 0)).1⟩)
      (ComposableArrows.ext₀ (ULift.ext _ _ (Prod.ext rfl hy.symm)))
    refine ⟨z, ?_, hz⟩
    have hinj : Function.Injective (assToLM.{u}.app Δ) :=
      Function.LeftInverse.injective (g := lmToAss.{u}.app Δ) fun _ ↦ rfl
    exact hinj ((ConcreteCategory.congr_hom w z).trans
      ((congrArg (lcutGammaNerve.{u}.app Δ) hz).trans h.symm))

variable {O : SSet.{u}} (q : O ⟶ lmNerve.{u})

/-- The part over `Assoc^⊗` is included by a left fibration. -/
theorem leftFibrations_fst : leftFibrations (pullback.fst q assToLM.{u}) :=
  (isDiscreteLeftFibration_assToLM.pullback_fst q).leftFibrations

/-- The monoidal infinity-category over `N(Δᵒᵖ)` is the pullback of the part over `Assoc^⊗` along
the cut functor. -/
theorem isPullback_algebraPartMap_snd :
    IsPullback (algebraPartMap q) (pullback.snd _ _) (lmAlgebraProj q) cutMap := by
  refine IsPullback.of_right (h₁₂ := pullback.fst q assToLM) (h₂₂ := assToLM) (v₁₃ := q) ?_
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q assToLM)
  rw [algebraPartMap, pullback.lift_fst, cutMap_comp]
  exact IsPullback.of_hasPullback q _

/-- **The monoidal infinity-category over `N(Δᵒᵖ)`** is also the pullback of the part over
`Assoc^⊗`, as a family over `LM^⊗`, along the functor from the interval over `N(Δᵒᵖ)`. -/
theorem isPullback_algebraPartMap :
    IsPullback (algebraPartMap q) (pullback.snd _ _ ≫ deltaOpArrowEnd 1)
      (pullback.fst q assToLM ≫ q) lcutGammaNerve := by
  rw [pullback.condition]
  exact (isPullback_algebraPartMap_snd q).paste_vert isPullback_cutMap

end InfinityCat.LMLinear
