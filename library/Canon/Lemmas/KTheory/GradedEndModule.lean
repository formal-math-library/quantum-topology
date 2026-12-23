import Canon.Lemmas.KTheory.GradedEndBundle

/-!
# The endomorphisms of a graded vector bundle

They form a bundle of central simple superalgebras over which the vector bundle is a graded module.
-/

noncomputable section

open Bundle Topology TensorProduct KTheory KTheory.AlgebraTwist

namespace Supplements.AlgebraClasses

/-- Linear functions of a continuous family of endomorphisms are continuous. -/
theorem continuous_functional {Z F : Type*} [TopologicalSpace Z] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {B : Z → Module.End ℂ F}
    (hB : ∀ v, Continuous fun z => B z v) (f : Module.End ℂ F →ₗ[ℂ] ℂ) :
    Continuous fun z => f (B z) := by
  have h : Continuous fun z => LinearMap.toContinuousLinearMap (B z) := continuous_clm_apply.2 hB
  let g := f ∘ₗ LinearMap.toContinuousLinearMap.symm.toLinearMap
  exact (g.continuous_of_finiteDimensional.comp h).congr fun z =>
    congrArg f (LinearEquiv.symm_apply_apply _ _)

variable {X : Type} [TopologicalSpace X] {ξ : ComplexVectorBundle X}

/-- The coordinates over a point of the domain of a chart. -/
def LocalChart.equiv (c : LocalChart ξ) {x : X} (hx : x ∈ c.dom) : ξ.E x ≃ₗ[ℂ] (Fin c.rank → ℂ) :=
  .ofLinearMap (c.coord x) (c.vec x) (LinearMap.ext (c.coord_vec x hx))
    (LinearMap.ext (c.vec_coord x hx))

variable {γ : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x} (hγ : ∀ x v, γ x (γ x v) = v)
  (hc : Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, γ p.proj p.snd⟩ : TotalSpace ℂ ξ.E))

/-- Coordinates around a point in which the gradation is constant. -/
def gradedChart (x₀ : X) : LocalChart ξ := (exists_gradedChart hγ hc x₀).choose

/-- **The endomorphisms of a graded vector bundle**, as a bundle of graded algebras. -/
def endBundle : GradedAlgebraBundle X where
  fiber x := endSuperalgebra (hγ x)
  Chart := X
  dom x := (gradedChart hγ hc x).dom
  isOpen_dom x := (gradedChart hγ hc x).isOpen_dom
  exists_mem_dom x := ⟨x, (exists_gradedChart hγ hc x).choose_spec.choose_spec.1⟩
  model x := endSuperalgebra (exists_gradedChart hγ hc x).choose_spec.choose_spec.2.1
  finite_model x := inferInstanceAs (Module.Finite ℂ (Module.End ℂ (Fin _ → ℂ)))
  triv x s hs := ((gradedChart hγ hc x).equiv hs).conjAlgEquiv ℂ
  map_grading x s hs i := map_involutionGrading (((gradedChart hγ hc x).equiv hs).conjAlgEquiv ℂ)
    (fun a => LinearMap.ext fun v => by
      have h := (exists_gradedChart hγ hc x).choose_spec.choose_spec.2.2 s hs
      obtain ⟨u, rfl⟩ := ((gradedChart hγ hc x).equiv hs).surjective v
      have h₁ : (exists_gradedChart hγ hc x).choose_spec.choose ((gradedChart hγ hc x).equiv hs u) =
        (gradedChart hγ hc x).equiv hs (γ s u) := (h u).symm
      have h₂ : ∀ (b : Module.End ℂ (ξ.E s)) w, ((gradedChart hγ hc x).equiv hs).conjAlgEquiv ℂ b
          ((gradedChart hγ hc x).equiv hs w) = (gradedChart hγ hc x).equiv hs (b w) := fun b w =>
        congrArg (fun w => (gradedChart hγ hc x).equiv hs (b w)) (LinearEquiv.symm_apply_apply _ w)
      refine (congrArg _ ((congrArg _ h₁).trans (h₂ a (γ s u)))).trans ((h _).symm.trans ?_)
      exact (h₂ (conjInvolution (hγ s) a) u).symm) i
  continuous_transition x y a f := continuous_functional (fun v =>
    continuous_iff_continuousAt.2 fun s => by
      have h₁ := (((gradedChart hγ hc x).continuousAt_iff s.2.1).1
        ((gradedChart hγ hc y).continuousAt_vec (b := Subtype.val) s.2.2
          continuous_subtype_val.continuousAt (continuousAt_const (y := v)))).2
      exact (((gradedChart hγ hc y).continuousAt_iff s.2.2).1
        ((gradedChart hγ hc x).continuousAt_vec (b := Subtype.val) s.2.1
          continuous_subtype_val.continuousAt ((LinearMap.continuous_of_finiteDimensional
            (show (Fin (gradedChart hγ hc x).rank → ℂ) →ₗ[ℂ] _ from a)).continuousAt.comp h₁))).2) f

/-- **Endomorphisms of a graded vector bundle**: for the group with one element, a graded vector
bundle without zero fibres is a graded module over a bundle of graded algebras that gives all its
endomorphisms. -/
theorem exists_endomorphisms {τ : EquivariantTwist} [Subsingleton τ.sym]
    (F : GradedTwistedBundle τ (.trivial τ)) (hF : ∀ x, Nontrivial (F.bundle.E x)) :
    ∃ (A : AlgebraTwist τ) (W : GradedTwistedBundle τ A) (f : ∀ x, F.bundle.E x ≃ₗ[ℂ] W.bundle.E x),
      IsHomeomorph (fun p : TotalSpace ℂ F.bundle.E =>
        (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ W.bundle.E)) ∧
      (∀ x v, W.grading.toFun x (f x v) = f x (F.grading.toFun x v)) ∧
      ∀ x, Function.Bijective (W.moduleStructure.smul x) := by
  have := finite_fibre F.bundle
  let B := endBundle F.grading.toFun_toFun F.grading.continuous_toFun
  have h₃ : ∀ x (i : ZMod 2), ∀ a ∈ (B.fiber x).grading i, ∀ v : F.bundle.E x,
      F.grading.toFun x ((show Module.End ℂ (F.bundle.E x) from a) v) =
        (-1 : ℂ) ^ i.val • (show Module.End ℂ (F.bundle.E x) from a) (F.grading.toFun x v) :=
    fun x i a ha v => by
      have h := LinearMap.congr_fun (mem_involutionGrading.1 ha) (F.grading.toFun x v)
      exact (congrArg (fun w => F.grading.toFun x ((show Module.End ℂ (F.bundle.E x) from a) w))
        (F.grading.toFun_toFun x v)).symm.trans h
  have h₄ : ∀ (c : B.Chart) (a : (B.model c).carrier),
      Continuous fun p : {p : TotalSpace ℂ F.bundle.E // p.proj ∈ B.dom c} =>
        (⟨p.1.proj,
          (show Module.End ℂ (F.bundle.E p.1.proj) from (B.triv c _ p.2).symm a) p.1.snd⟩ :
          TotalSpace ℂ F.bundle.E) := fun c a => continuous_iff_continuousAt.2 fun p => by
    have h := (LocalChart.continuousAt_iff (gradedChart F.grading.toFun_toFun
      F.grading.continuous_toFun c)
      (b := fun p : {p : TotalSpace ℂ F.bundle.E // p.proj ∈ B.dom c} => p.1.proj)
      (s := fun p => p.1.snd) p.2).1 continuous_subtype_val.continuousAt
    exact LocalChart.continuousAt_vec _ p.2 h.1 ((LinearMap.continuous_of_finiteDimensional
      (show (Fin (gradedChart F.grading.toFun_toFun F.grading.continuous_toFun c).rank → ℂ) →ₗ[ℂ] _
        from a)).continuousAt.comp h.2)
  obtain ⟨W, f, hf, hg, hs⟩ := exists_graded_action
    (.ofBundle B fun x => isCentralSimple_endSuperalgebra _) F.bundle F.grading.toFun
    (fun x => AlgHom.id ℂ (Module.End ℂ (F.bundle.E x))) ⟨F.grading.toFun_toFun,
      F.grading.continuous_toFun, h₃, h₄⟩
  refine ⟨_, W, f, hf, hg, fun x => ⟨fun a b hab => ?_, fun b => ?_⟩⟩
  · refine LinearMap.ext fun v => (f x).injective ?_
    exact (hs x a v).symm.trans ((LinearMap.congr_fun hab _).trans (hs x b v))
  · refine ⟨(f x).symm.toLinearMap ∘ₗ b ∘ₗ (f x).toLinearMap, LinearMap.ext fun w => ?_⟩
    obtain ⟨v, rfl⟩ := (f x).surjective w
    exact (hs x _ v).trans ((f x).apply_symm_apply _)

end Supplements.AlgebraClasses
