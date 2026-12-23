/-
Points as Hamiltonian algebras of powers of a group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.Hamiltonian.Level
import Canon.Lemmas.Hamiltonian.TrivialGroup
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The point

The one-point Hamiltonian algebras compose and multiply to points.  For the trivial group the
point is the cotangent bundle, for the torus it is not.

## Main results

* `HamiltonianWitness.isCotangent_point`: for the trivial group the point is the cotangent bundle.
* `HamiltonianWitness.components_bijective`: the components of a disjoint union.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup

namespace HamiltonianWitness

variable {α β γ : Type}

/-- The point as a Hamiltonian algebra of a power of `G`. -/
abbrev point' (G : ComplexAlgebraicGroup) (α : Type) : HamiltonianAlgebra fun _ : α ↦ G :=
  onePoint fun _ ↦ G

/-- Points act trivially on the point. -/
theorem act_point' (G : ComplexAlgebraicGroup) (a : α) (g : G.Point) (x : ℂ) :
    ((point' G α).action a).act g x = x := by
  refine (HamiltonianAction.act_apply (trivialAction (PoissonPlane.zeroBracket ℂ ℂ) G) g x).trans ?_
  change (RightComodule.trivialAlgebra ℂ G.functions ℂ).formAction g.toLinearMap x = x
  rw [formAction_trivialAlgebra, AlgHom.toLinearMap_apply, map_one, one_smul]

/-- Every bracket on a product of points vanishes. -/
theorem bracket_point_tensor (u v : ℂ ⊗[ℂ] ℂ) :
    Algebra.TensorProduct.rid ℂ ℂ ℂ
      (((PoissonPlane.zeroBracket ℂ ℂ).tensorProduct (PoissonPlane.zeroBracket ℂ ℂ)).bracket u v) =
      0 :=
  rid_bracket _ u v

/-- The product of points is the point. -/
theorem isProduct_point (G : ComplexAlgebraicGroup) {p : α → γ} {q : β → γ}
    (h : Function.Bijective (Sum.elim p q)) :
    HamiltonianAlgebra.IsProduct (K := fun _ ↦ G) (p := p) (q := q) (point' G α) (point' G β)
      (point' G γ) := by
  let e : ℂ ⊗[ℂ] ℂ ≃ₐ[ℂ] ℂ := Algebra.TensorProduct.rid ℂ ℂ ℂ
  refine HamiltonianAlgebra.isProduct_iff_tmul.2
    ⟨h, e, fun u v ↦ bracket_point_tensor u v, ?_, ?_, ?_, ?_⟩
  · intro i g a b
    exact (congrArg (fun x ↦ e (x ⊗ₜ[ℂ] b)) (act_point' G i g a)).trans
      (act_point' G (p i) g (e (a ⊗ₜ[ℂ] b))).symm
  · intro j g a b
    exact (congrArg (fun x ↦ e (a ⊗ₜ[ℂ] x)) (act_point' G j g b)).trans
      (act_point' G (q j) g (e (a ⊗ₜ[ℂ] b))).symm
  · exact fun i ξ ↦ (congrArg e (zero_tmul ℂ (1 : ℂ))).trans (map_zero e)
  · exact fun j ξ ↦ (congrArg e (tmul_zero ℂ (1 : ℂ))).trans (map_zero e)

/-- A relabelled point is the point. -/
theorem isomorphic_point (G : ComplexAlgebraicGroup) (e : α ≃ β) :
    (point' G α).Isomorphic ((point' G β).reindex e) :=
  HamiltonianAlgebra.isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun a g x ↦
    (act_point' G a g x).trans (act_point' G (e a) g x).symm, fun _ _ ↦ rfl⟩

/-- The composite of points at an ideal with no nonzero element is the point. -/
theorem isCompositeAt_point (G : ComplexAlgebraicGroup)
    (I : Ideal (ℂ ⊗[ℂ] ℂ)) (hI : ∀ x ∈ I, x = 0) :
    HamiltonianAlgebra.IsCompositeAt (point' G (α ⊕ β)).split (point' G (β ⊕ γ)).split
      (point' G (α ⊕ γ)).split I := by
  let e : ℂ ⊗[ℂ] ℂ ≃ₐ[ℂ] ℂ := Algebra.TensorProduct.rid ℂ ℂ ℂ
  have hfix : ∀ p : ℂ ⊗[ℂ] ℂ,
      p ∈ HamiltonianAlgebra.invariantsModulo (point' G (α ⊕ β)).split (point' G (β ⊕ γ)).split
        I := by
    intro p b g
    have hd : HamiltonianAlgebra.diagonalAct (point' G (α ⊕ β)).split (point' G (β ⊕ γ)).split
        b g p = p := by
      induction p using TensorProduct.induction_on with
      | zero => exact map_zero _
      | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
      | tmul x y =>
        exact congrArg₂ (fun u v : ℂ ↦ u ⊗ₜ[ℂ] v) (act_point' (α := α ⊕ β) G (.inr b) g x)
          (act_point' (α := β ⊕ γ) G (.inl b) g y)
    exact (sub_eq_zero.2 hd).symm ▸ Ideal.zero_mem _
  have hleft : ∀ (a : α) (g : G.Point) (p : ℂ ⊗[ℂ] ℂ),
      e (Algebra.TensorProduct.map (((point' G (α ⊕ β)).action (.inl a)).act g) (AlgHom.id ℂ ℂ) p) =
        ((point' G (α ⊕ γ)).action (.inl a)).act g (e p) := by
    intro a g p
    refine Eq.trans ?_ (act_point' (α := α ⊕ γ) G (.inl a) g (e p)).symm
    induction p using TensorProduct.induction_on with
    | zero => exact congrArg e (map_zero _)
    | add x y hx hy =>
      exact (congrArg e (map_add _ x y)).trans
        ((map_add e _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add e x y).symm))
    | tmul x y => exact congrArg (fun z ↦ e (z ⊗ₜ[ℂ] y)) (act_point' (α := α ⊕ β) G (.inl a) g x)
  have hright : ∀ (c : γ) (g : G.Point) (p : ℂ ⊗[ℂ] ℂ),
      e (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (((point' G (β ⊕ γ)).action (.inr c)).act g) p) =
        ((point' G (α ⊕ γ)).action (.inr c)).act g (e p) := by
    intro c g p
    refine Eq.trans ?_ (act_point' (α := α ⊕ γ) G (.inr c) g (e p)).symm
    induction p using TensorProduct.induction_on with
    | zero => exact congrArg e (map_zero _)
    | add x y hx hy =>
      exact (congrArg e (map_add _ x y)).trans
        ((map_add e _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add e x y).symm))
    | tmul x y => exact congrArg (fun z ↦ e (x ⊗ₜ[ℂ] z)) (act_point' (α := β ⊕ γ) G (.inr c) g y)
  exact ⟨e.toAlgHom.comp (HamiltonianAlgebra.invariantsModulo (point' G (α ⊕ β)).split
      (point' G (β ⊕ γ)).split I).val,
    fun x ↦ ⟨⟨e.symm x, hfix _⟩, e.apply_symm_apply x⟩,
    fun z ↦ ⟨fun h0 ↦ (e.injective (h0.trans (map_zero e).symm) : z.1 = 0) ▸ Ideal.zero_mem _,
      fun h0 ↦ (congrArg e (hI z.1 h0)).trans (map_zero e)⟩,
    fun z w ↦ ⟨⟨_, hfix _⟩, rfl, bracket_point_tensor z.1 w.1⟩,
    fun a g z ↦ ⟨⟨_, hfix _⟩, rfl, hleft a g z.1⟩,
    fun c g z ↦ ⟨⟨_, hfix _⟩, rfl, hright c g z.1⟩,
    fun a ξ ↦ ⟨⟨_, hfix _⟩, rfl, (congrArg e (zero_tmul ℂ (1 : ℂ))).trans (map_zero e)⟩,
    fun c ξ ↦ ⟨⟨_, hfix _⟩, rfl, (congrArg e (tmul_zero ℂ (1 : ℂ))).trans (map_zero e)⟩⟩

/-- The moment map of points vanishes. -/
theorem momentIdeal_point (G : ComplexAlgebraicGroup) :
    ∀ x : ℂ ⊗[ℂ] ℂ, x ∈ HamiltonianAlgebra.momentIdeal (point' G (α ⊕ β)).split
      (point' G (β ⊕ γ)).split → x = 0 := by
  intro x hx
  refine Ideal.mem_bot.1 ((Ideal.span_le.2 ?_) hx)
  rintro _ ⟨⟨b, ξ⟩, rfl⟩
  refine Ideal.mem_bot.2 ?_
  change (0 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) + (1 : ℂ) ⊗ₜ[ℂ] (0 : ℂ) = 0
  rw [zero_tmul, tmul_zero, add_zero]

/-- The composite of points is the point. -/
theorem isComposite_point (G : ComplexAlgebraicGroup) :
    HamiltonianAlgebra.IsComposite (point' G (α ⊕ β)).split (point' G (β ⊕ γ)).split
      (point' G (α ⊕ γ)).split :=
  isCompositeAt_point G _ (momentIdeal_point G)

/-- The composite of points through the reduced zero locus is the point. -/
theorem isReducedComposite_point (G : ComplexAlgebraicGroup) :
    HamiltonianAlgebra.IsReducedComposite (point' G (α ⊕ β)).split (point' G (β ⊕ γ)).split
      (point' G (α ⊕ γ)).split := by
  have h : (HamiltonianAlgebra.momentIdeal (point' G (α ⊕ β)).split
      (point' G (β ⊕ γ)).split).IsRadical := fun x ⟨n, hn⟩ ↦ by
    have h0 := congrArg (Algebra.TensorProduct.rid ℂ ℂ ℂ) (momentIdeal_point G _ hn)
    rw [map_zero] at h0
    have hx : x = 0 := (Algebra.TensorProduct.rid ℂ ℂ ℂ).injective
      ((eq_zero_of_pow_eq_zero ((map_pow _ x n).symm.trans h0)).trans (map_zero _).symm)
    exact hx ▸ Ideal.zero_mem _
  obtain ⟨π, hπ, hker, hbr, hrest⟩ := isComposite_point (α := α) (β := β) (γ := γ) G
  rw [HamiltonianAlgebra.IsReducedComposite, h.radical]
  exact ⟨π, hπ, hker, ⟨fun z ↦ ⟨z, z.2, rfl⟩, fun z w _ _ ↦ hbr z w⟩, hrest⟩

/-- The functions on the cotangent bundle of the trivial group. -/
def cotangentTrivialGroup : trivialGroup.CotangentFunctions ≃ₐ[ℂ] ℂ :=
  AlgEquiv.ofAlgHom
    ((SymmetricAlgebra.lift (0 : trivialGroup.LieAlg →ₗ[ℂ] ℂ)).comp
      (restrictFibre (Bialgebra.counitAlgHom ℂ trivialGroup.functions)))
    (Algebra.ofId ℂ _) (Subsingleton.elim _ _)
    (Algebra.TensorProduct.ext (algHom_trivialGroup _ _)
      (SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ by
        rw [eq_zero_of_trivialGroup ξ]
        simp)))

/-- For the trivial group the point is the cotangent bundle. -/
theorem isCotangent_point (e : Unit ⊕ Unit ≃ α) :
    (((point' trivialGroup α).reindex e).split).IsCotangent := by
  refine ⟨cotangentTrivialGroup, fun f f' ↦ rfl, fun η f ↦ ?_, fun η η' ↦ ?_, fun g f ↦ ?_,
    fun g η ↦ ?_, fun g f ↦ ?_, fun g η ↦ ?_, fun g ξ ↦ ?_, fun η ↦ ?_⟩
  · rw [eq_zero_of_trivialGroup η]
    refine Eq.trans ?_ (neg_zero (G := ℂ)).symm |>.trans (congrArg Neg.neg ?_)
    · rfl
    · simp [baseFunction]
      exact (map_zero cotangentTrivialGroup).symm
  · rw [eq_zero_of_trivialGroup ⁅η, η'⁆]
    refine Eq.trans ?_ (neg_zero (G := ℂ)).symm |>.trans (congrArg Neg.neg ?_)
    · rfl
    · simp [fibreFunction]
      exact (map_zero cotangentTrivialGroup).symm
  · refine (act_point' trivialGroup (e (.inl ())) g _).trans ?_
    rw [show leftShift (pointInv g) = AlgHom.id ℂ trivialGroup.functions from
      algHom_trivialGroup _ _]
    rfl
  · exact act_point' trivialGroup (e (.inl ())) g _
  · refine (act_point' trivialGroup (e (.inr ())) g _).trans ?_
    rw [show rightShift g = AlgHom.id ℂ trivialGroup.functions from algHom_trivialGroup _ _]
    rfl
  · rw [eq_zero_of_trivialGroup (PointDerivation.adjoint g η), eq_zero_of_trivialGroup η]
    exact act_point' trivialGroup (e (.inr ())) g _
  · rw [eq_zero_of_trivialGroup (PointDerivation.adjoint (pointInv g) ξ), map_zero]
    exact (congrArg (restrictFibre g) (map_zero cotangentTrivialGroup.symm)).trans (map_zero _)
  · rw [eq_zero_of_trivialGroup η]
    simp [fibreFunction]
    exact (neg_zero (G := ℂ)).symm.trans (congrArg Neg.neg (map_zero cotangentTrivialGroup).symm)

/-- For the torus the point is not the cotangent bundle. -/
theorem not_isCotangent_point (e : Unit ⊕ Unit ≃ α) :
    ¬ (((point' multiplicativeGroup α).reindex e).split).IsCotangent := by
  rintro ⟨ε, -⟩
  let π : multiplicativeGroup.CotangentFunctions →ₐ[ℂ] multiplicativeGroup.functions :=
    (Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id ℂ _)
      (SymmetricAlgebra.lift (0 : multiplicativeGroup.LieAlg →ₗ[ℂ] ℂ)))
  let c : ℂ := ε (baseFunction (character 1))
  have h : baseFunction (character 1) = algebraMap ℂ multiplicativeGroup.CotangentFunctions c :=
    ε.injective (ε.commutes c).symm
  have h' : character 1 = algebraMap ℂ multiplicativeGroup.functions c := by
    have := congrArg π h
    rw [AlgHom.commutes] at this
    rw [← this]
    simp [π, baseFunction]
  have h1 := congrArg (point 1) h'
  have h2 := congrArg (point (Units.mk0 (2 : ℂ) two_ne_zero)) h'
  rw [AlgHom.commutes, point_character] at h1 h2
  norm_num at h1 h2
  rw [← h1] at h2
  norm_num at h2

/-- The components of a disjoint union are those of the summands. -/
theorem components_bijective (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    Function.Bijective (Sum.elim
      (continuous_inl : Continuous (Sum.inl : X → X ⊕ Y)).connectedComponentsMap
      (continuous_inr : Continuous (Sum.inr : Y → X ⊕ Y)).connectedComponentsMap) := by
  have hc : Continuous (Sum.map ((↑) : X → ConnectedComponents X)
      ((↑) : Y → ConnectedComponents Y)) :=
    Continuous.sumMap ConnectedComponents.continuous_coe ConnectedComponents.continuous_coe
  refine Function.bijective_iff_has_inverse.2 ⟨hc.connectedComponentsLift, fun c ↦ ?_, fun c ↦ ?_⟩
  · rcases c with c | c <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    · exact hc.connectedComponentsLift_apply_coe (Sum.inl x)
    · exact hc.connectedComponentsLift_apply_coe (Sum.inr x)
  · obtain ⟨x | y, rfl⟩ := ConnectedComponents.surjective_coe c
    · exact congrArg _ (hc.connectedComponentsLift_apply_coe (Sum.inl x))
    · exact congrArg _ (hc.connectedComponentsLift_apply_coe (Sum.inr y))

/-- The factors at the ends of a disjoint union of bordisms are those of the two bordisms. -/
theorem bijective_ends (M N M' N' : Type) [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace M'] [TopologicalSpace N'] :
    Function.Bijective (Sum.elim
      (Sum.map (continuous_inl : Continuous (Sum.inl : M → M ⊕ M')).connectedComponentsMap
        (continuous_inl : Continuous (Sum.inl : N → N ⊕ N')).connectedComponentsMap)
      (Sum.map (continuous_inr : Continuous (Sum.inr : M' → M ⊕ M')).connectedComponentsMap
        (continuous_inr : Continuous (Sum.inr : N' → N ⊕ N')).connectedComponentsMap)) := by
  let a := Equiv.ofBijective _ (components_bijective M M')
  let b := Equiv.ofBijective _ (components_bijective N N')
  have key := ((Equiv.sumSumSumComm (ConnectedComponents M) (ConnectedComponents N)
    (ConnectedComponents M') (ConnectedComponents N')).trans (a.sumCongr b)).bijective
  convert key using 1
  funext x
  rcases x with (x | x) | (x | x) <;> rfl

end HamiltonianWitness

end
