import Canon.Lemmas.FurtherTheory.StolzTeichner.Cylinder
import Canon.Lemmas.FurtherTheory.StolzTeichner.LabelTwist

/-!
# The circle and the twist of a set of labels

The twist of a set of `n` labels gives the circle an algebra with a basis of `n` orthogonal
idempotents.

## Main results

* `FurtherTheory.exists_idempotents`
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory

open ModuleSheaf Bordism FiniteCovering

variable {S : CSManifold.{0}} {F : Type} [Finite F] {n : ℕ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

/-- The labelling of the core of a bordism by one label. -/
def Bordism.constLabel {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) (a : F) : (B.labels F).Section ⊤ :=
  ⟨fun _ => ⟨fun _ => a, .const a⟩, .const a⟩

/-- If the core of a collar is connected over every parameter, then the algebra of the collar for
the twist of a set of `n` labels has a basis of `n` orthogonal idempotents. -/
theorem exists_idempotents (a : Fin n ≃ F) (A : Collar.Over I X S)
    (h : ∀ s, ConnectedSpace ((Bordism.refl A.1).CoreAt s)) :
    ∃ e : Fin n → ((labelTwist F I X).obj (Over.refl A)).sections ⊤, IsFrame _ e ∧
      ∀ i j, ((labelTwist F I X).glue (.reflLeft (Over.refl A))).app ⊤ (e i) (e j) =
        if i = j then e i else 0 := by
  have x : ∀ s, (Bordism.refl A.1).CoreAt s := fun s => (h s).toNonempty.some
  refine ⟨fun i => delta ((Bordism.refl A.1).constLabel (a i)), isFrame_delta fun t =>
    ⟨fun i j hij => a.injective (congrFun (congrArg Subtype.val hij) (x t)), fun l => ?_⟩,
    fun i j => ?_⟩
  · have : ConnectedSpace ((Over.refl A).toBordism.CoreAt t.1) := h t
    obtain ⟨i, hi⟩ := a.surjective (l.1 (x t))
    exact ⟨i, Subtype.ext (funext fun y => hi.trans (l.2.apply_eq_of_preconnectedSpace _ _))⟩
  · by_cases hij : i = j
    · subst hij
      refine Eq.trans ?_ (if_pos rfl).symm
      exact mul_delta (r₂ := (isGluing_reflLeft (Bordism.refl A.1)).onSecond)
        (r₁ := (isGluing_reflLeft (Bordism.refl A.1)).onFirst)
        (fun s l l' hl => congrArg Prod.fst hl) ((Bordism.refl A.1).constLabel (a i))
    · refine Eq.trans ?_ (if_neg hij).symm
      exact mul_delta_eq_zero fun t l h₂ h₁ => hij (a.injective
        ((congrFun (congrArg Subtype.val h₂) (x t)).symm.trans
          (congrFun (congrArg Subtype.val h₁) (x t))))

namespace SuperCylinder

variable {p : ℕ} (V : Opens (EuclideanSpace ℝ (Fin p))) (q : ℕ)

/-- The circle is connected. -/
theorem connectedSpace_circle (s : (CSManifold.superDomain p q V).space) :
    ConnectedSpace ((Bordism.refl (circle V q)).CoreAt s) := by
  have e := (core_refl (circle V q)).trans (range_incl_circle V q)
  let s : V := s
  let f (t : ℝ) : (Bordism.refl (circle V q)).CoreAt s := ⟨⟨cover (s, (t : ℂ)), e.superset
    ((cylinderHeight_cover (s, (t : ℂ))).trans (Complex.ofReal_im t))⟩, param_cover (s, (t : ℂ))⟩
  have hf : Continuous f := ((continuous_cover.comp
    (continuous_const.prodMk Complex.continuous_ofReal)).subtype_mk _).subtype_mk _
  refine Function.Surjective.connectedSpace (f := f) ?_ hf
  rintro ⟨⟨y, hy⟩, hs⟩
  obtain ⟨⟨s', z⟩, rfl⟩ := surjective_cover y
  obtain rfl : s' = s := (param_cover (s', z)).symm.trans hs
  have hz : z.im = 0 := (cylinderHeight_cover (s', z)).symm.trans (e.subset hy)
  exact ⟨z.re, Subtype.ext (Subtype.ext (congrArg (fun z => cover (s', z))
    (Complex.ext rfl hz.symm)))⟩

end SuperCylinder

end FurtherTheory

end
