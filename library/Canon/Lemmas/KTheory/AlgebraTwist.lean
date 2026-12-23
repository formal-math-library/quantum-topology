import Canon.Lemmas.KTheory.KaroubiInverse
import Canon.Lemmas.KTheory.TwistedGroupAlgebra

/-!
# Bundles twisted by algebras

Over the group with one element a graded twisted bundle with a bundle of graded algebras `A` is a
graded vector bundle with a structure of graded `A`-module, as for Donovan and Karoubi.

## Main definitions

* `KTheory.GradedAlgebraBundle.ofBundle`: the bundles of graded algebras of
  `Bundle.GradedAlgebraBundle` as bundles with charts.
* `KTheory.EquivariantTwist.ofSpace`: the twisting of a space by the group with one element.
* `KTheory.AlgebraTwist.ofBundle`: over such a group, a bundle of graded algebras on the space as
  one on the groupoid.

## Main results

* `KTheory.AlgebraTwist.exists_iff_graded_action`: the graded twisted bundles over the group with
  one element.
* `KTheory.AlgebraTwist.exists_twistedVectorBundle_iff_exists_graded`: they are the bundles of
  `Bundle.TwistedVectorBundle`.
-/

noncomputable section

open Bundle TenfoldWay AltlandZirnbauer

namespace KTheory.AlgebraTwist

section Involution

variable {A : Type} [Ring A] [Algebra ℂ A] {α : A ≃ₐ[ℂ] A}

/-- The part of degree `i` for a grade involution `α`: `α` is `1` on the even part and `-1` on the
odd part. -/
def involutionGrading (α : A ≃ₐ[ℂ] A) (i : ZMod 2) : Submodule ℂ A :=
  LinearMap.ker (α.toLinearMap - (-1 : ℂ) ^ i.val • LinearMap.id)

theorem mem_involutionGrading {i : ZMod 2} {a : A} :
    a ∈ involutionGrading α i ↔ α a = (-1 : ℂ) ^ i.val • a := by
  rw [involutionGrading, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

theorem mem_involutionGrading_zero {a : A} : a ∈ involutionGrading α 0 ↔ α a = a := by
  rw [mem_involutionGrading, ZMod.val_zero, pow_zero, one_smul]

theorem mem_involutionGrading_one {a : A} : a ∈ involutionGrading α 1 ↔ α a = -a := by
  rw [mem_involutionGrading, ZMod.val_one, pow_one, neg_one_smul]

/-- An algebra with a grade involution as a superalgebra. -/
def superAlgebraOfInvolution (α : A ≃ₐ[ℂ] A) (hα : ∀ a, α (α a) = a) : SuperAlgebra ℂ where
  carrier := A
  grading := involutionGrading α
  gradedAlgebra :=
    have := IsAddTorsionFree.of_isTorsionFree ℂ A
    { DirectSum.IsInternal.chooseDecomposition _
        ((DirectSum.isInternal_submodule_iff_isCompl (involutionGrading α) (i := 0) (j := 1)
          (by decide) (Set.ext (by decide))).2
          ⟨Submodule.disjoint_def.2 fun a h₀ h₁ => self_eq_neg.1
              ((mem_involutionGrading_zero.1 h₀).symm.trans (mem_involutionGrading_one.1 h₁)),
            codisjoint_iff_le_sup.2 fun a _ => Submodule.mem_sup.2
              ⟨(2⁻¹ : ℂ) • (a + α a), by simp [mem_involutionGrading_zero, hα, add_comm],
                (2⁻¹ : ℂ) • (a - α a), by simp [mem_involutionGrading_one, hα],
                by module⟩⟩) with
      one_mem := mem_involutionGrading_zero.2 (map_one α)
      mul_mem := fun i j a b ha hb => by
        rw [mem_involutionGrading] at ha hb ⊢
        rw [map_mul, ha, hb, smul_mul_smul_comm, ← pow_add, neg_one_pow_congr]
        exact (by decide : ∀ i j : ZMod 2, Even (i.val + j.val) ↔ Even (i + j).val) i j }

theorem map_involutionGrading {B : Type} [Ring B] [Algebra ℂ B] {β : B ≃ₐ[ℂ] B} (e : A ≃ₐ[ℂ] B)
    (h : ∀ a, β (e a) = e (α a)) (i : ZMod 2) :
    (involutionGrading α i).map e.toLinearMap = involutionGrading β i := by
  ext b
  refine ⟨?_, fun hb => ⟨e.symm b, mem_involutionGrading.2 (e.injective ?_), e.apply_symm_apply b⟩⟩
  · rintro ⟨a, ha, rfl⟩
    refine mem_involutionGrading.2 ((h a).trans ?_)
    rw [mem_involutionGrading.1 ha, map_smul]
    rfl
  · rw [← h, map_smul, e.apply_symm_apply, mem_involutionGrading.1 hb]

end Involution

section Bundle

variable {M FA : Type} [TopologicalSpace M] [NormedAddCommGroup FA] [NormedSpace ℂ FA]
  {A : M → Type} [∀ x, Ring (A x)] [∀ x, Algebra ℂ (A x)] [TopologicalSpace (TotalSpace FA A)]
  [∀ x, TopologicalSpace (A x)] [FiberBundle FA A] [VectorBundle ℂ FA A]

/-- Linear functionals on the fibres of a bundle of finite rank are continuous. -/
theorem continuous_fibreFunctional [FiniteDimensional ℂ FA] (x : M) (f : A x →ₗ[ℂ] ℂ) :
    Continuous f := by
  let e := (trivializationAt FA A x).continuousLinearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt FA A x)
  refine ((LinearMap.continuous_of_finiteDimensional (f.comp e.symm.toLinearMap)).comp
    e.continuous).congr fun a => ?_
  exact congrArg f (e.symm_apply_apply a)

variable (G : Bundle.GradedAlgebraBundle FA A)

/-- The open set over which the chosen trivialisation at a point is defined. -/
def trivDom (x₀ : M) : Set M :=
  (G.exists_local_triv x₀).choose

/-- The trivialisation at a point. -/
def trivAt (x₀ : M) (x : trivDom G x₀) : A x₀ ≃ₐ[ℂ] A x :=
  (G.exists_local_triv x₀).choose_spec.2.2.choose x

theorem gradeInvolution_trivAt (x₀ : M) (x : trivDom G x₀) (a : A x₀) :
    G.gradeInvolution x (trivAt G x₀ x a) = trivAt G x₀ x (G.gradeInvolution x₀ a) :=
  (G.exists_local_triv x₀).choose_spec.2.2.choose_spec.1 x a

theorem gradeInvolution_trivAt_symm (x₀ : M) (x : trivDom G x₀) (a : A x) :
    G.gradeInvolution x₀ ((trivAt G x₀ x).symm a) =
      (trivAt G x₀ x).symm (G.gradeInvolution x a) := by
  rw [AlgEquiv.eq_symm_apply, ← gradeInvolution_trivAt, AlgEquiv.apply_symm_apply]

theorem isHomeomorph_trivAt (x₀ : M) : IsHomeomorph fun q : trivDom G x₀ × A x₀ =>
    (⟨⟨q.1, trivAt G x₀ q.1 q.2⟩, q.1.2⟩ :
      ↥(TotalSpace.proj ⁻¹' trivDom G x₀ : Set (TotalSpace FA A))) :=
  (G.exists_local_triv x₀).choose_spec.2.2.choose_spec.2

theorem continuous_trivAt (x₀ : M) (a : A x₀) :
    Continuous fun x : trivDom G x₀ => (⟨x, trivAt G x₀ x a⟩ : TotalSpace FA A) :=
  continuous_subtype_val.comp ((isHomeomorph_trivAt G x₀).continuous.comp
    (continuous_id.prodMk continuous_const))

theorem continuous_trivAt_symm (x₀ : M) :
    Continuous fun p : ↥(TotalSpace.proj ⁻¹' trivDom G x₀ : Set (TotalSpace FA A)) =>
      (trivAt G x₀ ⟨p.1.proj, p.2⟩).symm p.1.snd := by
  refine (continuous_snd.comp ((isHomeomorph_trivAt G x₀).homeomorph _).symm.continuous).congr
    fun p => ?_
  have h : ((isHomeomorph_trivAt G x₀).homeomorph _).symm p =
      (⟨p.1.proj, p.2⟩, (trivAt G x₀ ⟨p.1.proj, p.2⟩).symm p.1.snd) := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (congrArg (TotalSpace.mk p.1.proj) (AlgEquiv.apply_symm_apply _ _).symm)
  exact congrArg Prod.snd h

/-- A bundle of graded algebras in the sense of `Bundle.GradedAlgebraBundle` as one with charts:
the charts are the trivialisations at the points. -/
def _root_.KTheory.GradedAlgebraBundle.ofBundle [FiniteDimensional ℂ FA] :
    GradedAlgebraBundle M where
  fiber x := superAlgebraOfInvolution (G.gradeInvolution x) (G.gradeInvolution_gradeInvolution x)
  Chart := M
  dom := trivDom G
  isOpen_dom x₀ := (G.exists_local_triv x₀).choose_spec.1
  exists_mem_dom x₀ := ⟨x₀, (G.exists_local_triv x₀).choose_spec.2.1⟩
  model x := superAlgebraOfInvolution (G.gradeInvolution x) (G.gradeInvolution_gradeInvolution x)
  finite_model x := Module.Finite.equiv ((trivializationAt FA A x).continuousLinearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt FA A x)).symm.toLinearEquiv
  triv x₀ x hx := (trivAt G x₀ ⟨x, hx⟩).symm
  map_grading x₀ x hx i :=
    map_involutionGrading (trivAt G x₀ ⟨x, hx⟩).symm (gradeInvolution_trivAt_symm G x₀ ⟨x, hx⟩) i
  continuous_transition x₀ x₁ a f := (continuous_fibreFunctional (FA := FA) x₁ f).comp
    ((continuous_trivAt_symm G x₁).comp (((continuous_trivAt G x₀ a).comp
      (continuous_subtype_val.subtype_mk fun s => s.2.1)).subtype_mk fun s => s.2.2))

section Module

variable {FE : Type} [NormedAddCommGroup FE] [NormedSpace ℂ FE] {E : M → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace FE E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle FE E] [VectorBundle ℂ FE E]

/-- An action of a bundle of algebras on a vector bundle is continuous on the fibre product if and
only if the elements that are constant in the trivialisations act continuously. -/
theorem continuous_act_iff [FiniteDimensional ℂ FA] (ρ : ∀ x, A x →ₐ[ℂ] Module.End ℂ (E x)) :
    Continuous (fun p : TotalSpace (FA × FE) (A ×ᵇ E) =>
        (⟨p.proj, ρ p.proj p.snd.1 p.snd.2⟩ : TotalSpace FE E)) ↔
      ∀ (x₀ : M) (a : A x₀), Continuous fun p : {p : TotalSpace FE E // p.proj ∈ trivDom G x₀} =>
        (⟨p.1.proj, ρ _ (trivAt G x₀ ⟨_, p.2⟩ a) p.1.snd⟩ : TotalSpace FE E) := by
  have hd := FiberBundle.Prod.isInducing_diag FA A FE E
  constructor
  · intro h x₀ a
    refine h.comp (f := fun p : {p : TotalSpace FE E // p.proj ∈ trivDom G x₀} =>
      (⟨p.1.proj, (trivAt G x₀ ⟨_, p.2⟩ a, p.1.snd)⟩ : TotalSpace (FA × FE) (A ×ᵇ E))) ?_
    exact hd.continuous_iff.2 (((continuous_trivAt G x₀ a).comp
      (((FiberBundle.continuous_proj FE E).comp continuous_subtype_val).subtype_mk
        fun p => p.2)).prodMk continuous_subtype_val)
  · intro h
    refine continuous_iff_continuousAt.2 fun q₀ => ContinuousOn.continuousAt
      (s := TotalSpace.proj ⁻¹' trivDom G q₀.proj) ?_
      (((G.exists_local_triv q₀.proj).choose_spec.1.preimage
        (FiberBundle.continuous_proj (FA × FE) (A ×ᵇ E))).mem_nhds
          (G.exists_local_triv q₀.proj).choose_spec.2.1)
    have : Module.Finite ℂ (A q₀.proj) := (GradedAlgebraBundle.ofBundle G).finite_model q₀.proj
    let b := Module.finBasis ℂ (A q₀.proj)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine (GroupAlgebra.continuous_combination Finset.univ
      (b := fun q : ↥(TotalSpace.proj ⁻¹' trivDom G q₀.proj :
        Set (TotalSpace (FA × FE) (A ×ᵇ E))) => q.1.proj)
      (s := fun i q => ρ _ (trivAt G q₀.proj ⟨_, q.2⟩ (b i)) q.1.snd.2)
      (c := fun i q => b.coord i ((trivAt G q₀.proj ⟨_, q.2⟩).symm q.1.snd.1)) ?_ ?_ ?_).congr ?_
    · exact (FiberBundle.continuous_proj (FA × FE) (A ×ᵇ E)).comp continuous_subtype_val
    · intro i _
      exact (h q₀.proj (b i)).comp ((hd.continuous.snd.comp continuous_subtype_val).subtype_mk
        fun q => q.2)
    · intro i _
      exact (continuous_fibreFunctional (FA := FA) q₀.proj (b.coord i)).comp
        ((continuous_trivAt_symm G q₀.proj).comp
          ((hd.continuous.fst.comp continuous_subtype_val).subtype_mk fun q => q.2))
    · intro q
      let L : A q₀.proj →ₗ[ℂ] E q.1.proj := ((ρ q.1.proj).toLinearMap.comp
        (trivAt G q₀.proj ⟨_, q.2⟩).toLinearMap).flip q.1.snd.2
      refine congrArg (TotalSpace.mk q.1.proj) ((?_ : _ = L _).trans
        (congrArg (fun a => ρ q.1.proj a q.1.snd.2)
          ((trivAt G q₀.proj ⟨_, q.2⟩).apply_symm_apply q.1.snd.1)))
      conv_rhs => rw [← b.sum_repr ((trivAt G q₀.proj ⟨_, q.2⟩).symm q.1.snd.1), map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul L _ _).symm

/-- A grading and an action of a bundle of graded algebras make a vector bundle a twisted vector
bundle if and only if they are continuous, the action in the trivialisations of the algebras, and
odd elements of the algebras, but not even ones, exchange the two parts. -/
theorem exists_twistedVectorBundle_iff [FiniteDimensional ℂ FA] (ε : ∀ x, E x →ₗ[ℂ] E x)
    (ρ : ∀ x, A x →ₐ[ℂ] Module.End ℂ (E x)) :
    (∃ T : TwistedVectorBundle FA A G FE E, T.gradeInvolution = ε ∧ T.act = ρ) ↔
      (∀ x v, ε x (ε x v) = v) ∧
      Continuous (fun p : TotalSpace FE E => (⟨p.proj, ε p.proj p.snd⟩ : TotalSpace FE E)) ∧
      (∀ x (i : ZMod 2), ∀ a ∈ involutionGrading (G.gradeInvolution x) i, ∀ v,
        ε x (ρ x a v) = (-1 : ℂ) ^ i.val • ρ x a (ε x v)) ∧
      ∀ (x₀ : M) (a : A x₀), Continuous fun p : {p : TotalSpace FE E // p.proj ∈ trivDom G x₀} =>
        (⟨p.1.proj, ρ _ (trivAt G x₀ ⟨_, p.2⟩ a) p.1.snd⟩ : TotalSpace FE E) := by
  rw [← continuous_act_iff]
  constructor
  · rintro ⟨T, rfl, rfl⟩
    refine ⟨T.gradeInvolution_gradeInvolution, T.continuous_gradeInvolution, fun x i a ha v => ?_,
      T.continuous_act⟩
    rw [← T.act_gradeInvolution, mem_involutionGrading.1 ha, map_smul]
    rfl
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨⟨ε, h₁, h₂, ρ, fun x a v => ?_, h₄⟩, rfl, rfl⟩
    have h₀ := h₃ x 0 (a + G.gradeInvolution x a) (mem_involutionGrading_zero.2 (by
      rw [map_add, G.gradeInvolution_gradeInvolution, add_comm])) v
    have h₁ := h₃ x 1 (a - G.gradeInvolution x a) (mem_involutionGrading_one.2 (by
      rw [map_sub, G.gradeInvolution_gradeInvolution, neg_sub])) v
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, ZMod.val_zero,
      ZMod.val_one, pow_zero, pow_one] at h₀ h₁
    linear_combination (norm := module) (-2⁻¹ : ℂ) • h₀ + (-2⁻¹ : ℂ) • h₁

end Module

end Bundle

/-- The twisting of a space by the group with one element. -/
abbrev _root_.KTheory.EquivariantTwist.ofSpace (X : Type) [TopologicalSpace X] :
    EquivariantTwist where
  space := X
  sym := PUnit
  antilinearSign := 1
  paritySign := 1
  extension :=
    { carrier := Circle
      ext :=
        { inl := MonoidHom.id Circle
          rightHom := 1
          inl_injective := Function.injective_id
          range_inl_eq_ker_rightHom := Subgroup.ext fun z => ⟨fun _ => rfl, fun _ => ⟨z, rfl⟩⟩
          rightHom_surjective := fun _ => ⟨1, rfl⟩ }
      conj_inl := fun e z => by simp [signAct] }
  act _ := ContinuousMap.id X
  act_one _ := rfl
  act_mul _ _ _ := rfl
  kernel := ⊥
  act_kernel _ _ _ := rfl
  lift := 1
  rightHom_lift _ := rfl
  scalar _ := 1
  scalar_mul _ _ _ := (mul_one 1).symm
  normal := inferInstance
  antilinearSign_kernel _ _ := rfl
  paritySign_kernel _ _ := rfl
  conj_lift _ _ := by simp
  scalar_conj _ _ _ := by simp [signAct]

section OneElement

variable {τ : EquivariantTwist} [Subsingleton τ.sym]

theorem act_eq_self (g : τ.sym) (x : τ.space) : τ.act g x = x := by
  rw [Subsingleton.elim g 1, τ.act_one]

theorem signConj_eq_self (g : τ.sym) (z : ℂ) : signConj (τ.antilinearSign g) z = z := by
  rw [Subsingleton.elim g 1, map_one]
  rfl

/-- The identity between the fibres of a bundle of algebras over equal points. -/
def fibreMap {S : Type} [TopologicalSpace S] (B : GradedAlgebraBundle S) {x y : S} (h : y = x) :
    (B.fiber x).carrier →ₐ[ℂ] (B.fiber y).carrier :=
  h ▸ AlgHom.id ℂ _

/-- A bundle of central simple graded algebras on the space, as one on the groupoid of the group
with one element. -/
def ofBundle (B : GradedAlgebraBundle τ.space)
    (hB : ∀ x, BrauerWall.IsCentralSimple (B.fiber x).grading) : AlgebraTwist τ where
  toGradedAlgebraBundle := B
  isCentralSimple := hB
  act g x y h := (fibreMap B (h.trans (act_eq_self g x))).toRingHom
  act_smul g x y h z a := by
    rw [signConj_eq_self]
    exact map_smul (fibreMap B _) z a
  act_mem g x y h i a ha := by
    obtain rfl := h.trans (act_eq_self g x)
    exact ha
  act_mul g k x y z h h' h'' a := by
    obtain rfl := h.trans (act_eq_self k x)
    obtain rfl := h'.trans (act_eq_self g y)
    rfl
  act_kernel n hn x h a := rfl
  continuous_act g c c' a f := by
    have key : ∀ {x y : τ.space} (h : y = x) (hx : x ∈ B.dom c') (hy : y ∈ B.dom c') b,
        B.triv c' y hy (fibreMap B h b) = B.triv c' x hx b := by
      rintro x _ rfl hx hy b
      rfl
    have hc : ∀ s : {s : τ.space // s ∈ B.dom c ∧ τ.act g s ∈ B.dom c'}, s.1 ∈ B.dom c' :=
      fun s => (act_eq_self g s.1) ▸ s.2.2
    refine ((B.continuous_transition c c' a f).comp (f := fun s : {s : τ.space // s ∈ B.dom c ∧
      τ.act g s ∈ B.dom c'} => (⟨s.1, s.2.1, hc s⟩ : ↥(B.dom c ∩ B.dom c')))
      (continuous_subtype_val.subtype_mk _)).congr fun s => congrArg f (key _ _ _ _).symm

/-- **Over the group with one element** a graded twisted bundle is a graded vector bundle with a
continuous graded action of the bundle of algebras. -/
theorem exists_iff_graded_action (B : GradedAlgebraBundle τ.space)
    (hB : ∀ x, BrauerWall.IsCentralSimple (B.fiber x).grading) (ξ : ComplexVectorBundle τ.space)
    (ε : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x) (ρ : ∀ x, (B.fiber x).carrier →ₐ[ℂ] Module.End ℂ (ξ.E x)) :
    (∃ (P : GradedTwistedBundle τ (.ofBundle B hB))
        (f : ∀ x, ξ.E x ≃ₗ[ℂ] P.toTwistedBundle.bundle.E x),
      IsHomeomorph (fun p : TotalSpace ℂ ξ.E =>
        (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
      (∀ x v, P.grading.toFun x (f x v) = f x (ε x v)) ∧
      ∀ x (a : (B.fiber x).carrier) v, P.moduleStructure.smul x a (f x v) = f x (ρ x a v)) ↔
      (∀ x v, ε x (ε x v) = v) ∧
      Continuous (fun p : TotalSpace ℂ ξ.E => (⟨p.proj, ε p.proj p.snd⟩ : TotalSpace ℂ ξ.E)) ∧
      (∀ x (i : ZMod 2), ∀ a ∈ (B.fiber x).grading i, ∀ v,
        ε x (ρ x a v) = (-1 : ℂ) ^ i.val • ρ x a (ε x v)) ∧
      ∀ (c : B.Chart) (a : (B.model c).carrier),
        Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ B.dom c} =>
          (⟨p.1.proj, ρ _ ((B.triv c _ p.2).symm a) p.1.snd⟩ : TotalSpace ℂ ξ.E) := by
  constructor
  · rintro ⟨P, f, hf, hε, hρ⟩
    let F : TotalSpace ℂ ξ.E ≃ₜ TotalSpace ℂ P.toTwistedBundle.bundle.E := hf.homeomorph _
    have hF : ∀ x v, F.symm ⟨x, v⟩ = ⟨x, (f x).symm v⟩ := fun x v => by
      rw [F.symm_apply_eq]
      exact congrArg (TotalSpace.mk x) ((f x).apply_symm_apply v).symm
    refine ⟨fun x v => (f x).injective ?_, ?_, fun x i a ha v => (f x).injective ?_, fun c a => ?_⟩
    · rw [← hε, ← hε, P.grading.toFun_toFun]
    · refine (F.symm.continuous.comp (P.grading.continuous_toFun.comp F.continuous)).congr
        fun p => ((hF _ _).trans (congrArg (TotalSpace.mk p.proj) ?_))
      exact (f p.proj).symm_apply_eq.2 (hε _ _)
    · rw [← hε, map_smul, ← hρ, ← hρ, ← hε]
      exact P.moduleStructure.toFun_smul x i a ha (f x v)
    · refine (F.symm.continuous.comp ((P.moduleStructure.continuous_smul c a).comp
        (f := fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ B.dom c} =>
          (⟨F p.1, p.2⟩ : {p : TotalSpace ℂ P.toTwistedBundle.bundle.E // p.proj ∈ B.dom c}))
        ((F.continuous.comp continuous_subtype_val).subtype_mk _))).congr
        fun p => ((hF _ _).trans (congrArg (TotalSpace.mk p.1.proj) ?_))
      exact (f p.1.proj).symm_apply_eq.2 (hρ _ _ _)
  · rintro ⟨hε₁, hε₂, hρ₁, hρ₂⟩
    have hz : ∀ e, ∃ z, τ.extension.ext.inl z = e := fun e => by
      have : e ∈ τ.extension.ext.inl.range := by
        rw [τ.extension.ext.range_inl_eq_ker_rightHom]
        exact Subsingleton.elim _ _
      exact this
    choose z hz using hz
    have hz₁ : ∀ w, z (τ.extension.ext.inl w) = w := fun w => τ.extension.ext.inl_injective (hz _)
    have hz₂ : ∀ e e', z (e * e') = z e * z e' := fun e e' => τ.extension.ext.inl_injective (by
      rw [map_mul, hz, hz, hz])
    have hL : ∀ e x {y : τ.space}, y = x →
        ∃ L : ξ.E x →ₛₗ[signConj (τ.antilinearSign (τ.extension.ext.rightHom e))] ξ.E y,
          ∀ v : ξ.E x, (⟨x, (z e : ℂ) • v⟩ : TotalSpace ℂ ξ.E) = ⟨y, L v⟩ ∧
            (⟨x, (z e : ℂ) • ε x v⟩ : TotalSpace ℂ ξ.E) =
              ⟨y, ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • ε y (L v)⟩ := by
      rintro e x _ rfl
      refine ⟨⟨⟨fun v => (z e : ℂ) • v, smul_add _⟩, fun c v => ?_⟩, fun v => ⟨rfl, ?_⟩⟩
      · rw [signConj_eq_self]
        exact smul_comm _ _ _
      · rw [Subsingleton.elim (τ.extension.ext.rightHom e) 1, map_one, Units.val_one, Int.cast_one,
          one_smul]
        exact congrArg (TotalSpace.mk _) (map_smul (ε _) _ _).symm
    have hN : τ.kernel = ⊥ := Subgroup.eq_bot_of_subsingleton _
    have hP := (GroupAlgebra.exists_iff_action ξ ε fun e p => ⟨p.1, (z e : ℂ) • p.2⟩).2
      ⟨fun e => by
          refine (continuous_total_lincomb ξ ξ.continuous_proj (continuous_const (y := (z e : ℂ)))
            (continuous_const (y := 0)) continuous_id continuous_id).congr fun p => ?_
          exact congrArg (TotalSpace.mk p.1) (by rw [zero_smul, add_zero]),
        fun e e' p => congrArg (TotalSpace.mk p.1) (by rw [hz₂, Circle.coe_mul, mul_smul]),
        fun e x => hL e x (act_eq_self _ x),
        fun w x v => congrArg (TotalSpace.mk x) (by rw [hz₁]),
        fun n x v => congrArg (TotalSpace.mk x) (by
          rw [(GroupAlgebra.lift_eq_one hN n x).1, (GroupAlgebra.lift_eq_one hN n x).2,
            ← map_one τ.extension.ext.inl, hz₁]), hε₂, hε₁⟩
    obtain ⟨P, f, hf, hε, ha⟩ := hP
    let F : TotalSpace ℂ ξ.E ≃ₜ TotalSpace ℂ P.toTwistedBundle.bundle.E := hf.homeomorph _
    have hF : ∀ x v, F.symm ⟨x, v⟩ = ⟨x, (f x).symm v⟩ := fun x v => by
      rw [F.symm_apply_eq]
      exact congrArg (TotalSpace.mk x) ((f x).apply_symm_apply v).symm
    have hop : ∀ e {x : τ.space} (h : x = τ.act (τ.extension.ext.rightHom e) x) w,
        P.toTwistedBundle.op e h w = (z e : ℂ) • w := fun e x h w => by
      have h₁ : (z e : ℂ) • (f x).symm w =
          (f x).symm (P.toTwistedBundle.op e h (f x ((f x).symm w))) := by
        simpa using ha e h ((f x).symm w)
      rw [(f x).apply_symm_apply, ← map_smul] at h₁
      exact ((f x).symm.injective h₁).symm
    let ρ' : ∀ x, (B.fiber x).carrier →ₐ[ℂ] Module.End ℂ (P.toTwistedBundle.bundle.E x) :=
      fun x => ((f x).conjAlgEquiv ℂ).toAlgHom.comp (ρ x)
    have hρ' : ∀ x a v, ρ' x a (f x v) = f x (ρ x a v) := fun x a v =>
      congrArg (fun v => f x (ρ x a v)) ((f x).symm_apply_apply v)
    have h₁ : ∀ x (i : ZMod 2), ∀ a ∈ (B.fiber x).grading i, ∀ v,
        P.grading.toFun x (ρ' x a v) = (-1 : ℂ) ^ i.val • ρ' x a (P.grading.toFun x v) := by
      intro x i a ha v
      obtain ⟨v, rfl⟩ := (f x).surjective v
      rw [hρ', hε, hε, hρ', hρ₁ x i a ha, map_smul]
    have h₂ : ∀ e {x y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x)
        (a : (B.fiber x).carrier) v, P.toTwistedBundle.op e h (ρ' x a v) =
          ρ' y (fibreMap B (h.trans (act_eq_self _ x)) a) (P.toTwistedBundle.op e h v) := by
      intro e x y h a v
      obtain rfl := h.trans (act_eq_self _ x)
      rw [hop, hop]
      exact ((ρ' _ a).map_smul _ _).symm
    have h₃ : ∀ (c : B.Chart) (a : (B.model c).carrier), Continuous
        fun p : {p : TotalSpace ℂ P.toTwistedBundle.bundle.E // p.proj ∈ B.dom c} =>
          (⟨p.1.proj, ρ' _ ((B.triv c _ p.2).symm a) p.1.snd⟩ :
            TotalSpace ℂ P.toTwistedBundle.bundle.E) := by
      intro c a
      have hp : ∀ p, (F.symm p).proj = p.proj := fun p => congrArg TotalSpace.proj (hF p.proj p.snd)
      refine ((F.continuous.comp (hρ₂ c a)).comp
        (f := fun p : {p : TotalSpace ℂ P.toTwistedBundle.bundle.E // p.proj ∈ B.dom c} =>
          (⟨F.symm p.1, (hp p.1).symm ▸ p.2⟩ : {p : TotalSpace ℂ ξ.E // p.proj ∈ B.dom c}))
        ((F.symm.continuous.comp continuous_subtype_val).subtype_mk _)).congr ?_
      rintro ⟨p, hc⟩
      obtain ⟨q, rfl⟩ := F.surjective p
      exact (congrArg (F ∘ fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ B.dom c} =>
        (⟨p.1.proj, ρ _ ((B.triv c _ p.2).symm a) p.1.snd⟩ : TotalSpace ℂ ξ.E))
        (Subtype.ext (F.symm_apply_apply q) : _ = ⟨q, hc⟩)).trans
          (congrArg (TotalSpace.mk q.proj) (hρ' _ _ _).symm)
    let Q : GradedTwistedBundle τ (.ofBundle B hB) :=
      { toTwistedBundle := P.toTwistedBundle
        grading := P.grading
        moduleStructure := ⟨ρ', h₁, h₃⟩
        op_smul := h₂ }
    exact ⟨Q, f, hf, hε, hρ'⟩

/-- **Bundles twisted by algebras**: over the group with one element the graded twisted bundles are
the twisted vector bundles of `Bundle.TwistedVectorBundle`. -/
theorem exists_twistedVectorBundle_iff_exists_graded {FA FE : Type} [NormedAddCommGroup FA]
    [NormedSpace ℂ FA] [FiniteDimensional ℂ FA] {A : τ.space → Type} [∀ x, Ring (A x)]
    [∀ x, Algebra ℂ (A x)] [TopologicalSpace (TotalSpace FA A)] [∀ x, TopologicalSpace (A x)]
    [FiberBundle FA A] [VectorBundle ℂ FA A] (G : Bundle.GradedAlgebraBundle FA A)
    (hG : ∀ x, BrauerWall.IsCentralSimple ((GradedAlgebraBundle.ofBundle G).fiber x).grading)
    [NormedAddCommGroup FE] [NormedSpace ℂ FE] [FiniteDimensional ℂ FE] {E : τ.space → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace FE E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle FE E] [VectorBundle ℂ FE E]
    (ε : ∀ x, E x →ₗ[ℂ] E x) (ρ : ∀ x, A x →ₐ[ℂ] Module.End ℂ (E x)) :
    (∃ T : TwistedVectorBundle FA A G FE E, T.gradeInvolution = ε ∧ T.act = ρ) ↔
      ∃ (P : GradedTwistedBundle τ (.ofBundle (.ofBundle G) hG))
        (f : ∀ x, E x ≃ₗ[ℂ] P.toTwistedBundle.bundle.E x),
        IsHomeomorph (fun p : TotalSpace FE E =>
          (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
        (∀ x v, P.grading.toFun x (f x v) = f x (ε x v)) ∧
        ∀ x (a : A x) v, P.moduleStructure.smul x a (f x v) = f x (ρ x a v) := by
  let ξ := ComplexVectorBundle.ofVectorBundle FE E
  have hi : Topology.IsInducing fun p : TotalSpace ℂ ξ.E => (⟨p.1, p.2⟩ : TotalSpace FE E) :=
    Topology.IsInducing.induced _
  let e : TotalSpace ℂ ξ.E ≃ TotalSpace FE E :=
    ⟨fun p => ⟨p.1, p.2⟩, fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  let k : TotalSpace ℂ ξ.E ≃ₜ TotalSpace FE E := e.toHomeomorphOfIsInducing hi
  rw [exists_twistedVectorBundle_iff]
  refine Iff.trans ?_ ((exists_iff_graded_action (.ofBundle G) hG ξ ε ρ).symm.trans ?_)
  · refine and_congr_right' (and_congr ?_ (and_congr_right' (forall₂_congr fun x₀ a => ?_)))
    · exact ⟨fun h => hi.continuous_iff.2 (h.comp hi.continuous),
        fun h => k.continuous.comp (h.comp k.symm.continuous)⟩
    · let j : {p : TotalSpace ℂ ξ.E // p.proj ∈ trivDom G x₀} →
          {p : TotalSpace FE E // p.proj ∈ trivDom G x₀} := fun p => ⟨k p.1, p.2⟩
      let j' : {p : TotalSpace FE E // p.proj ∈ trivDom G x₀} →
          {p : TotalSpace ℂ ξ.E // p.proj ∈ trivDom G x₀} := fun p => ⟨k.symm p.1, p.2⟩
      exact ⟨fun h => hi.continuous_iff.2 (h.comp (f := j)
          ((k.continuous.comp continuous_subtype_val).subtype_mk _)),
        fun h => k.continuous.comp (h.comp (f := j')
          ((k.symm.continuous.comp continuous_subtype_val).subtype_mk _))⟩
  · refine exists_congr fun P => exists_congr fun f => and_congr_left' ⟨fun h => ?_, fun h => ?_⟩
    · exact h.comp k.symm.isHomeomorph
    · exact h.comp k.isHomeomorph

end OneElement

end KTheory.AlgebraTwist

end
