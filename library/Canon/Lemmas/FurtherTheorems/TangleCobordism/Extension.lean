import Canon.Lemmas.FurtherTheorems.TangleCobordism.Glue

/-!
# The identity outside tensored with a map inside

A map of the chains of marked tangle diagrams that is linear over the end points extends to the
chains of their unions with one outside.

## Main definitions

* `FurtherTheorems.TangleCobordism.ClosureDatum.Extends`: the extension of a map.

## Main results

* `FurtherTheorems.TangleCobordism.ClosureDatum.exists_extends`,
  `FurtherTheorems.TangleCobordism.ClosureDatum.Extends.unique`: existence and uniqueness.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial TensorProduct
  FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism.ClosureDatum

variable {a b n : ℕ} {X X' : Σ P : Diagram.PD, P.Orientation} {ε : Fin a ⊕ Fin b → Bool}
  {D₀ D₁ D₁' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking X'}
  (c : ClosureDatum D₀ D₁ m)
  (c' : ClosureDatum D₀ D₁' m')

/-- The map `f` of the chains of two unions with the same outside is the identity outside tensored
with the map `g` of the chains inside. -/
def Extends (g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n) (f : m.Chain n →ₗ[ℚ] m'.Chain n) :
    Prop :=
  ∀ (γ : MirrorIndex n D₀) (q : MvPolynomial D₀.Mark ℚ) (v : D₁.Chain n),
    f (c.glue γ q v) = c'.glue γ q (g v)

/-- A map of chains inside that is linear over the end points extends. -/
theorem exists_extends (g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n)
    (hg : ∀ p v, g ((MvPolynomial.X (D₁.marking.boundaryMark D₁.orientation p) :
      MvPolynomial D₁.Mark ℚ) • v) =
        (MvPolynomial.X (D₁'.marking.boundaryMark D₁'.orientation p) : MvPolynomial D₁'.Mark ℚ) •
          g v) :
    ∃ f, c.Extends c' g f := by
  let S := MvPolynomial (Fin a ⊕ Fin b) ℚ
  let α := D₀.marking.boundaryMark D₀.orientation
  let β := D₁.marking.boundaryMark D₁.orientation
  let β' := D₁'.marking.boundaryMark D₁'.orientation
  let : Algebra S (MvPolynomial D₀.Mark ℚ) :=
    (rename α : S →ₐ[ℚ] MvPolynomial D₀.Mark ℚ).toRingHom.toAlgebra
  let : Algebra S (MvPolynomial D₁.Mark ℚ) :=
    (rename β : S →ₐ[ℚ] MvPolynomial D₁.Mark ℚ).toRingHom.toAlgebra
  let : Algebra S (MvPolynomial D₁'.Mark ℚ) :=
    (rename β' : S →ₐ[ℚ] MvPolynomial D₁'.Mark ℚ).toRingHom.toAlgebra
  have e₁ : ∀ (p : S) (v : D₁.Chain n),
      p • v = (rename β p : MvPolynomial D₁.Mark ℚ) • v := fun p v =>
    (algebraMap_smul (MvPolynomial D₁.Mark ℚ) p v).symm
  have e₁' : ∀ (p : S) (v : D₁'.Chain n),
      p • v = (rename β' p : MvPolynomial D₁'.Mark ℚ) • v := fun p v =>
    (algebraMap_smul (MvPolynomial D₁'.Mark ℚ) p v).symm
  have hs : ∀ (p : S) (v : D₁.Chain n), g (p • v) = p • g v := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      intro v
      rw [e₁, e₁', rename_C, rename_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
        algebraMap_smul, algebraMap_smul, map_smul]
    | add p q hp hq =>
      intro v
      rw [add_smul, add_smul, map_add, hp, hq]
    | mul_X p i hp =>
      intro v
      rw [mul_smul, mul_smul, hp, e₁ (MvPolynomial.X i), e₁' (MvPolynomial.X i), rename_X, rename_X,
        hg]
  let gS : D₁.Chain n →ₗ[S] D₁'.Chain n :=
    { toFun := g, map_add' := map_add g, map_smul' := hs }
  obtain ⟨Θ, hΘ⟩ := c.exists_tensorEquiv (n := n) (f₀ := α) (f₁ := β) (fun _ => rfl)
    (fun _ => rfl) fun _ _ => Iff.rfl
  obtain ⟨Θ', hΘ'⟩ := c'.exists_tensorEquiv (n := n) (f₀ := α) (f₁ := β') (fun _ => rfl)
    (fun _ => rfl) fun _ _ => Iff.rfl
  let F : m.Chain n →+ m'.Chain n := Θ'.toAddMonoidHom.comp
    ((AddMonoidHom.compLeft (gS.lTensor (MvPolynomial D₀.Mark ℚ)).toAddMonoidHom _).comp
      Θ.symm.toAddMonoidHom)
  refine ⟨F.toRatLinearMap, fun γ q v => ?_⟩
  rw [← hΘ, ← hΘ']
  refine congrArg Θ' (funext fun δ => ?_)
  show gS.lTensor _ (Θ.symm (Θ (Pi.single γ (q ⊗ₜ v))) δ) = _
  rw [AddEquiv.symm_apply_apply, Pi.single_apply, Pi.single_apply]
  split_ifs
  · rfl
  · exact map_zero _

/-- There is only one extension. -/
theorem Extends.unique {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n}
    {f f' : m.Chain n →ₗ[ℚ] m'.Chain n} (h : c.Extends c' g f) (h' : c.Extends c' g f') : f = f' :=
  LinearMap.ext fun v => by
    induction v using c.glue_induction with
    | h₀ => rw [map_zero, map_zero]
    | h₁ v w hv hw => rw [map_add, map_add, hv, hw]
    | h₂ γ q v => rw [h, h']

theorem extends_id : c.Extends c (LinearMap.id : D₁.Chain n →ₗ[ℚ] _) LinearMap.id :=
  fun _ _ _ => rfl

variable {c c'}

theorem Extends.comp {X'' : Σ P : Diagram.PD, P.Orientation} {D₁'' : MarkedCode ε}
    {m'' : LinkMarking X''}
    {c'' : ClosureDatum D₀ D₁'' m''}
    {g' : D₁'.Chain n →ₗ[ℚ] D₁''.Chain n} {f' : m'.Chain n →ₗ[ℚ] m''.Chain n}
    (h' : c'.Extends c'' g' f') {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (h : c.Extends c' g f) :
    c.Extends c'' (g' ∘ₗ g) (f' ∘ₗ f) := fun γ q v => by
  rw [LinearMap.comp_apply, h, h', LinearMap.comp_apply]

theorem Extends.add {g g' : D₁.Chain n →ₗ[ℚ] D₁'.Chain n}
    {f f' : m.Chain n →ₗ[ℚ] m'.Chain n} (h : c.Extends c' g f) (h' : c.Extends c' g' f') :
    c.Extends c' (g + g') (f + f') := fun γ q v => by
  rw [LinearMap.add_apply, h, h', LinearMap.add_apply, map_add]

theorem Extends.smul {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (h : c.Extends c' g f) (r : ℚ) :
    c.Extends c' (r • g) (r • f) := fun γ q v => by
  rw [LinearMap.smul_apply, h, LinearMap.smul_apply, map_smul]

end FurtherTheorems.TangleCobordism.ClosureDatum
