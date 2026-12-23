import Canon.Lemmas.KTheory.AlgebraTwist
import Canon.Lemmas.Superalgebra.CliffordCentralSimple

/-!
# Graded Clifford modules

The graded bundles twisted by the bundle of Clifford algebras of a virtual Euclidean bundle `P - N`
are the graded bundles with an odd action of the vectors of `P` and `N` that squares to the form.

## Main results

* `KTheory.AlgebraTwist.cliffordLift`: operators that square to a real quadratic form give a
  representation of its complexified Clifford algebra.
* `KTheory.AlgebraTwist.exists_iff_clifford_action`: the bundles twisted by Clifford algebras.
-/

noncomputable section

open Bundle TenfoldWay AltlandZirnbauer TensorProduct

namespace KTheory.AlgebraTwist

section Lift

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V} {E : Type}
  [AddCommGroup E] [Module ℂ E]

theorem liftBaseChange_mul_self {c : V →ₗ[ℝ] Module.End ℂ E}
    (hc : ∀ v w, c v (c v w) = (Q v : ℂ) • w) (x : ℂ ⊗[ℝ] V) :
    c.liftBaseChange ℂ x * c.liftBaseChange ℂ x = algebraMap ℂ _ (Q.baseChange ℂ x) := by
  have h : LinearMap.BilinMap.toQuadraticMap
      ((LinearMap.mul ℂ (Module.End ℂ E)).compl₁₂ (c.liftBaseChange ℂ) (c.liftBaseChange ℂ)) =
      (Algebra.linearMap ℂ (Module.End ℂ E)).compQuadraticMap (Q.baseChange ℂ) :=
    baseChange_ext fun v => LinearMap.ext fun w => by simp [hc]
  exact congrArg (fun q => q x) h

/-- A real linear map into the operators of a complex vector space that squares to a quadratic form
extends to the complexified Clifford algebra. -/
def cliffordLift (c : V →ₗ[ℝ] Module.End ℂ E) (hc : ∀ v w, c v (c v w) = (Q v : ℂ) • w) :
    CliffordAlgebra (Q.baseChange ℂ) →ₐ[ℂ] Module.End ℂ E :=
  CliffordAlgebra.lift _ ⟨c.liftBaseChange ℂ, liftBaseChange_mul_self hc⟩

theorem cliffordLift_ι (c : V →ₗ[ℝ] Module.End ℂ E) (hc : ∀ v w, c v (c v w) = (Q v : ℂ) • w)
    (v : V) : cliffordLift c hc (CliffordAlgebra.ι _ (1 ⊗ₜ v)) = c v := by
  rw [cliffordLift, CliffordAlgebra.lift_ι_apply, LinearMap.liftBaseChange_tmul, one_smul]

/-- Operators that anticommute with an involution are graded for it. -/
theorem graded_of_anticommute {ε : E →ₗ[ℂ] E} (hε : ∀ w, ε (ε w) = w)
    {ρ : CliffordAlgebra (Q.baseChange ℂ) →ₐ[ℂ] Module.End ℂ E}
    (h : ∀ v w, ε (ρ (CliffordAlgebra.ι _ (1 ⊗ₜ v)) w) = -ρ (CliffordAlgebra.ι _ (1 ⊗ₜ v)) (ε w))
    (i : ZMod 2) {a : CliffordAlgebra (Q.baseChange ℂ)}
    (ha : a ∈ CliffordAlgebra.evenOdd (Q.baseChange ℂ) i) (w : E) :
    ε (ρ a w) = (-1 : ℂ) ^ i.val • ρ a (ε w) := by
  have key : ((LinearEquiv.ofInvolutive ε hε).conjAlgEquiv ℂ).toAlgHom.comp ρ =
      ρ.comp CliffordAlgebra.involute := by
    ext v w
    have h₁ := h v (ε w)
    rw [hε] at h₁
    exact h₁.trans (by simp)
  have h₁ : ε (ρ a (ε (ε w))) = ρ (CliffordAlgebra.involute a) (ε w) :=
    congrArg (fun f : _ →ₐ[ℂ] Module.End ℂ E => f a (ε w)) key
  rw [hε] at h₁
  rw [h₁]
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
  · rw [CliffordAlgebra.involute_eq_of_mem_even ha, ZMod.val_zero, pow_zero, one_smul]
  · rw [CliffordAlgebra.involute_eq_of_mem_odd ha, ZMod.val_one, pow_one, neg_one_smul, map_neg]
    rfl

end Lift

/-- Representations of a Clifford algebra on the fibres over a set are continuous if the vectors act
continuously. -/
theorem continuous_clifford_action {S V : Type} [TopologicalSpace S] [AddCommGroup V] [Module ℝ V]
    {Q : QuadraticForm ℝ V} (ξ : ComplexVectorBundle S) {U : Set S}
    (ρ : ∀ s : U, CliffordAlgebra (Q.baseChange ℂ) →ₐ[ℂ] Module.End ℂ (ξ.E s))
    (h : ∀ v : V, Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
      (⟨p.1.proj, ρ ⟨_, p.2⟩ (CliffordAlgebra.ι _ (1 ⊗ₜ v)) p.1.snd⟩ : TotalSpace ℂ ξ.E))
    (a : CliffordAlgebra (Q.baseChange ℂ)) :
    Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
      (⟨p.1.proj, ρ ⟨_, p.2⟩ a p.1.snd⟩ : TotalSpace ℂ ξ.E) := by
  have hp : Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} => p.1.proj :=
    ξ.continuous_proj.comp continuous_subtype_val
  have hs : ∀ (z : ℂ) (a : CliffordAlgebra (Q.baseChange ℂ)),
      (Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
        (⟨p.1.proj, ρ ⟨_, p.2⟩ a p.1.snd⟩ : TotalSpace ℂ ξ.E)) →
      Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
        (⟨p.1.proj, ρ ⟨_, p.2⟩ (z • a) p.1.snd⟩ : TotalSpace ℂ ξ.E) := fun z a ha =>
    (continuous_total_lincomb ξ hp (continuous_const (y := z)) (continuous_const (y := 0)) ha
      ha).congr fun p => congrArg (TotalSpace.mk _) (by simp)
  have hadd : ∀ a b : CliffordAlgebra (Q.baseChange ℂ),
      (Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
        (⟨p.1.proj, ρ ⟨_, p.2⟩ a p.1.snd⟩ : TotalSpace ℂ ξ.E)) →
      (Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
        (⟨p.1.proj, ρ ⟨_, p.2⟩ b p.1.snd⟩ : TotalSpace ℂ ξ.E)) →
      Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
        (⟨p.1.proj, ρ ⟨_, p.2⟩ (a + b) p.1.snd⟩ : TotalSpace ℂ ξ.E) := fun a b ha hb =>
    (continuous_total_lincomb ξ hp (continuous_const (y := 1)) (continuous_const (y := 1)) ha
      hb).congr fun p => congrArg (TotalSpace.mk _) (by simp)
  have h1 : Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
      (⟨p.1.proj, ρ ⟨_, p.2⟩ 1 p.1.snd⟩ : TotalSpace ℂ ξ.E) :=
    continuous_subtype_val.congr fun p => congrArg (TotalSpace.mk p.1.proj) (by simp)
  induction a using CliffordAlgebra.induction with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact hs r 1 h1
  | ι x =>
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, ← zero_smul ℂ (1 : CliffordAlgebra (Q.baseChange ℂ))]; exact hs 0 1 h1
    | tmul z v =>
      rw [← mul_one z, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul]
      exact hs z _ (h v)
    | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | mul a b ha hb =>
    refine (ha.comp (f := fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ U} =>
      ⟨⟨p.1.proj, ρ ⟨_, p.2⟩ b p.1.snd⟩, p.2⟩) (hb.subtype_mk _)).congr
        fun p => congrArg (TotalSpace.mk p.1.proj) ?_
    rw [map_mul]
    rfl
  | add a b ha hb => exact hadd a b ha hb

/-- The vectors in the trivialisations of the Clifford twisting. -/
theorem cliffordTwisting_triv_symm_ι {S : Type} [TopologicalSpace S] {P N : S → Type}
    [∀ s, AddCommGroup (P s)] [∀ s, Module ℝ (P s)] [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)]
    {A : LinearAtlas P} {B : LinearAtlas N} (hA : A.IsOrthogonal) (hB : B.IsOrthogonal)
    (i : A.Chart) (j : B.Chart) (s : S) (hs : s ∈ A.dom i ∩ B.dom j)
    (v : (Fin (A.rank i) → ℝ) × (Fin (B.rank j) → ℝ)) :
    (LinearAtlas.cliffordTriv hA hB i j s hs).symm
        (CliffordAlgebra.ι ((LinearAtlas.modelForm (A.rank i) (B.rank j)).baseChange ℂ) (1 ⊗ₜ v)) =
      CliffordAlgebra.ι ((LinearAtlas.virtualForm A B s).baseChange ℂ)
        (1 ⊗ₜ (A.frame i s hs.1 v.1, B.frame j s hs.2 v.2)) := by
  simp only [LinearAtlas.cliffordTriv, CliffordAlgebra.equivOfIsometry_symm,
    CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  rfl

section Module

variable {τ : EquivariantTwist} {P N : τ.space → Type}
  [∀ s, AddCommGroup (P s)] [∀ s, Module ℝ (P s)] [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)]
  {A : LinearAtlas P} {B : LinearAtlas N} (hA : A.IsOrthogonal) (hB : B.IsOrthogonal)

/-- The twisting by the Clifford algebras of a virtual bundle `P - N`, for the group with one
element. -/
abbrev clifford [Subsingleton τ.sym] : AlgebraTwist τ :=
  .ofBundle (LinearAtlas.cliffordTwisting hA hB)
    (LinearAtlas.isCentralSimple_cliffordTwisting hA hB)

/-- **Graded Clifford modules**: the graded bundles twisted by the Clifford algebras of a virtual
bundle `P - N` are the graded bundles with an odd action of the vectors of `P` and `N` that squares
to the squared length on `P` and to its negative on `N`. -/
theorem exists_iff_clifford_action [Subsingleton τ.sym] (ξ : ComplexVectorBundle τ.space)
    (ε : ∀ s, ξ.E s →ₗ[ℂ] ξ.E s) (c : ∀ s, P s × N s →ₗ[ℝ] Module.End ℂ (ξ.E s)) :
    (∃ (T : GradedTwistedBundle τ (.clifford hA hB))
        (f : ∀ s, ξ.E s ≃ₗ[ℂ] T.toTwistedBundle.bundle.E s),
      IsHomeomorph (fun p : TotalSpace ℂ ξ.E =>
        (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ T.toTwistedBundle.bundle.E)) ∧
      (∀ s w, T.grading.toFun s (f s w) = f s (ε s w)) ∧
      ∀ s v w, T.moduleStructure.smul s
        (CliffordAlgebra.ι ((LinearAtlas.virtualForm A B s).baseChange ℂ) (1 ⊗ₜ v)) (f s w) =
          f s (c s v w)) ↔
      (∀ s w, ε s (ε s w) = w) ∧
      Continuous (fun p : TotalSpace ℂ ξ.E => (⟨p.proj, ε p.proj p.snd⟩ : TotalSpace ℂ ξ.E)) ∧
      (∀ s v w, ε s (c s v w) = -c s v (ε s w)) ∧
      (∀ s v w, c s v (c s v w) = (LinearAtlas.virtualForm A B s v : ℂ) • w) ∧
      ∀ (i : A.Chart) (j : B.Chart) (v : (Fin (A.rank i) → ℝ) × (Fin (B.rank j) → ℝ)),
        Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ A.dom i ∩ B.dom j} =>
          (⟨p.1.proj, c _ (A.frame i _ p.2.1 v.1, B.frame j _ p.2.2 v.2) p.1.snd⟩ :
            TotalSpace ℂ ξ.E) := by
  constructor
  · rintro ⟨T, f, hf, hε, hc⟩
    let ρ : ∀ s, CliffordAlgebra ((LinearAtlas.virtualForm A B s).baseChange ℂ) →ₐ[ℂ]
        Module.End ℂ (ξ.E s) :=
      fun s => ((f s).symm.conjAlgEquiv ℂ).toAlgHom.comp (T.moduleStructure.smul s)
    have hρ : ∀ s a w, T.moduleStructure.smul s a (f s w) = f s (ρ s a w) := fun s a w =>
      ((f s).apply_symm_apply _).symm
    have hcρ : ∀ s v w, c s v w = ρ s (CliffordAlgebra.ι _ (1 ⊗ₜ v)) w := fun s v w =>
      (f s).injective ((hc s v w).symm.trans (hρ s _ w))
    obtain ⟨h₁, h₂, h₃, h₄⟩ :=
      (exists_iff_graded_action (LinearAtlas.cliffordTwisting hA hB) _ ξ ε ρ).1 ⟨T, f, hf, hε, hρ⟩
    refine ⟨h₁, h₂, fun s v w => ?_, fun s v w => ?_, fun i j v => ?_⟩
    · rw [hcρ, hcρ]
      refine (h₃ s 1 _ (CliffordAlgebra.ι_mem_evenOdd_one _ _) w).trans ?_
      rw [ZMod.val_one, pow_one, neg_one_smul]
      rfl
    · rw [hcρ, hcρ, ← Module.End.mul_apply, ← map_mul, CliffordAlgebra.ι_sq_scalar,
        QuadraticForm.baseChange_tmul, AlgHom.commutes]
      simp
    · refine (h₄ (i, j) (CliffordAlgebra.ι _ (1 ⊗ₜ v))).congr fun p => congrArg (TotalSpace.mk _) ?_
      rw [hcρ, ← cliffordTwisting_triv_symm_ι hA hB i j _ p.2]
      rfl
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    let ρ : ∀ s, CliffordAlgebra ((LinearAtlas.virtualForm A B s).baseChange ℂ) →ₐ[ℂ]
        Module.End ℂ (ξ.E s) := fun s => cliffordLift (c s) (h₄ s)
    have hρ : ∀ s v, ρ s (CliffordAlgebra.ι _ (1 ⊗ₜ v)) = c s v := fun s =>
      cliffordLift_ι (c s) (h₄ s)
    have hk : ∀ (k : A.Chart × B.Chart)
        (a : CliffordAlgebra ((LinearAtlas.modelForm (A.rank k.1) (B.rank k.2)).baseChange ℂ)),
        Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ A.dom k.1 ∩ B.dom k.2} =>
          (⟨p.1.proj, ρ _ ((LinearAtlas.cliffordTriv hA hB k.1 k.2 _ p.2).symm a) p.1.snd⟩ :
            TotalSpace ℂ ξ.E) := fun k a =>
      continuous_clifford_action ξ (U := A.dom k.1 ∩ B.dom k.2)
        (fun s => (ρ s).comp (LinearAtlas.cliffordTriv hA hB k.1 k.2 s.1 s.2).symm.toAlgHom)
        (fun v => (h₅ k.1 k.2 v).congr fun p => congrArg (TotalSpace.mk p.1.proj) (by
          rw [← hρ, ← cliffordTwisting_triv_symm_ι hA hB k.1 k.2 _ p.2]
          rfl)) a
    obtain ⟨T, f, hf, hε, hT⟩ :=
      (exists_iff_graded_action (LinearAtlas.cliffordTwisting hA hB) _ ξ ε ρ).2
        ⟨h₁, h₂, fun s i a ha w => graded_of_anticommute (h₁ s) (fun v w => by
          rw [hρ, h₃]) i ha w, hk⟩
    exact ⟨T, f, hf, hε, fun s v w => (hT s _ w).trans
      (congrArg (fun g : Module.End ℂ (ξ.E s) => f s (g w)) (hρ s v))⟩

end Module

end KTheory.AlgebraTwist

end
