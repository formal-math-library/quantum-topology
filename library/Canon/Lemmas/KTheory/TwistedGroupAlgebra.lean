import Canon.KTheory.TwistedBundle
import Canon.Lemmas.Topology.TrivializationOfSections
import Canon.Topology.VectorBundle.TwistedVectorBundle

/-!
# Twisted bundles and the twisted group algebra

A graded twisted bundle is a graded vector bundle with an action of the extended group on the total
space. If a finite group acts trivially on the space and no element is antilinear, it is also a
bundle of graded modules over the twisted group algebra.

## Main results

* `KTheory.GroupAlgebra.exists_iff_action`: graded twisted bundles by actions on the total space.
* `KTheory.GroupAlgebra.exists_groupAlgebra`: the twisted group algebra of a finite group.
* `KTheory.GroupAlgebra.exists_graded_of_algebra`, `KTheory.GroupAlgebra.exists_algebra_of_graded`:
  its bundles of graded modules are the graded twisted bundles.
-/

noncomputable section

open Bundle AltlandZirnbauer

namespace KTheory.GroupAlgebra

/-- **Actions on the total space**: a graded twisted bundle is a vector bundle with a grading and an
action of the extended group on the total space that covers the action on the space, is linear or
antilinear on the fibres by `φ`, is scalar on the circle and on the distinguished lifts, and keeps
or reverses the grading by `c`. -/
theorem exists_iff_action {τ : EquivariantTwist} (ξ : ComplexVectorBundle τ.space)
    (ε : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x)
    (a : τ.extension.carrier → TotalSpace ℂ ξ.E → TotalSpace ℂ ξ.E) :
    (∃ (P : GradedTwistedBundle τ (.trivial τ)) (f : ∀ x, ξ.E x ≃ₗ[ℂ] P.toTwistedBundle.bundle.E x),
      IsHomeomorph (fun p : TotalSpace ℂ ξ.E =>
        (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
      (∀ x v, P.grading.toFun x (f x v) = f x (ε x v)) ∧
      ∀ e {x y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x) v,
        a e ⟨x, v⟩ = ⟨y, (f y).symm (P.toTwistedBundle.op e h (f x v))⟩) ↔
      (∀ e, Continuous (a e)) ∧ (∀ e e' p, a (e * e') p = a e (a e' p)) ∧
      (∀ e x, ∃ L : ξ.E x →ₛₗ[signConj (τ.antilinearSign (τ.extension.ext.rightHom e))]
          ξ.E (τ.act (τ.extension.ext.rightHom e) x),
        ∀ v, a e ⟨x, v⟩ = ⟨_, L v⟩ ∧
          a e ⟨x, ε x v⟩ = ⟨_, ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • ε _ (L v)⟩) ∧
      (∀ (z : Circle) x v, a (τ.extension.ext.inl z) ⟨x, v⟩ = ⟨x, (z : ℂ) • v⟩) ∧
      (∀ n x v, a (τ.lift n) ⟨x, v⟩ = ⟨x, (τ.scalar n x : ℂ) • v⟩) ∧
      Continuous (fun p : TotalSpace ℂ ξ.E => (⟨p.proj, ε p.proj p.snd⟩ : TotalSpace ℂ ξ.E)) ∧
      ∀ x v, ε x (ε x v) = v := by
  have inj : ∀ {x : τ.space} {v w : ξ.E x},
      (⟨x, v⟩ : TotalSpace ℂ ξ.E) = ⟨x, w⟩ → v = w := fun h => by simpa using h
  constructor
  · rintro ⟨P, f, hf, hε, key⟩
    let F : TotalSpace ℂ ξ.E ≃ₜ TotalSpace ℂ P.toTwistedBundle.bundle.E := hf.homeomorph _
    have hF : ∀ x v, F.symm ⟨x, v⟩ = ⟨x, (f x).symm v⟩ := fun x v => by
      rw [F.symm_apply_eq]
      exact congrArg (TotalSpace.mk x) ((f x).apply_symm_apply v).symm
    have hε' : ∀ x v, (f x).symm (P.grading.toFun x v) = ε x ((f x).symm v) := fun x v => by
      rw [LinearEquiv.symm_apply_eq, ← hε, LinearEquiv.apply_symm_apply]
    refine ⟨fun e => ?_, fun e e' p => ?_, fun e x => ?_, fun z x v => ?_, fun n x v => ?_, ?_,
      fun x v => ?_⟩
    · refine (F.symm.continuous.comp
        ((P.toTwistedBundle.continuous_op e).comp F.continuous)).congr fun p => ?_
      exact (hF _ _).trans (key e rfl p.snd).symm
    · have h : τ.act (τ.extension.ext.rightHom e) (τ.act (τ.extension.ext.rightHom e') p.proj) =
          τ.act (τ.extension.ext.rightHom (e * e')) p.proj := by
        rw [map_mul, τ.act_mul]
      refine (key (e * e') h p.snd).trans (((congrArg (a e) (key e' rfl p.snd)).trans
        (key e rfl _)).trans ?_).symm
      rw [(f _).apply_symm_apply, P.toTwistedBundle.op_mul e e' rfl rfl h]
    · refine ⟨(f _).symm.toLinearMap.comp ((P.toTwistedBundle.op e rfl).comp (f x).toLinearMap),
        fun v => ⟨key e rfl v, (key e rfl _).trans (congrArg (TotalSpace.mk _) ?_)⟩⟩
      rw [← hε, P.grading.op_toFun, map_smul, hε']
      rfl
    · have h : x = τ.act (τ.extension.ext.rightHom (τ.extension.ext.inl z)) x := by
        rw [τ.extension.ext.rightHom_inl, τ.act_one]
      refine (key _ h v).trans (congrArg (TotalSpace.mk x) ?_)
      rw [P.toTwistedBundle.op_inl, map_smul, (f x).symm_apply_apply]
    · have h : x = τ.act (τ.extension.ext.rightHom (τ.lift n)) x := by
        rw [τ.rightHom_lift, τ.act_kernel n n.2]
      refine (key _ h v).trans (congrArg (TotalSpace.mk x) ?_)
      rw [P.toTwistedBundle.op_lift, map_smul, (f x).symm_apply_apply]
    · refine (F.symm.continuous.comp (P.grading.continuous_toFun.comp F.continuous)).congr
        fun p => (hF _ _).trans (congrArg (TotalSpace.mk p.proj) ?_)
      exact (hε' _ _).trans (congrArg _ ((f p.proj).symm_apply_apply p.snd))
    · apply (f x).injective
      rw [← hε, ← hε, P.grading.toFun_toFun]
  · rintro ⟨ha₁, ha₂, ha₃, ha₄, ha₅, hε₁, hε₂⟩
    choose L hL using ha₃
    let op : ∀ (e : τ.extension.carrier) {x y : τ.space},
        y = τ.act (τ.extension.ext.rightHom e) x →
          (ξ.E x →ₛₗ[signConj (τ.antilinearSign (τ.extension.ext.rightHom e))] ξ.E y) :=
      fun e x y h => h ▸ L e x
    have key : ∀ e {x y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x) v,
        a e ⟨x, v⟩ = ⟨y, op e h v⟩ := by
      rintro e x _ rfl v
      exact (hL e x v).1
    let E : TwistedBundle τ :=
      { bundle := ξ
        op := op
        op_mul := fun e e' {x y z} h h' h'' v => inj
          ((key _ h'' v).symm.trans ((ha₂ e e' _).trans ((congrArg (a e) (key e' h v)).trans
            (key e h' _))))
        op_inl := fun z {x} h v => inj ((key _ h v).symm.trans (ha₄ z x v))
        op_lift := fun n {x} h v => inj ((key _ h v).symm.trans (ha₅ n x v))
        continuous_op := fun e => (ha₁ e).congr fun p => key e rfl p.snd }
    refine ⟨.ofGradation (E := E) ⟨ε, hε₂, hε₁, fun e {x y} h v => ?_⟩,
      fun x => LinearEquiv.refl ℂ (ξ.E x), (Homeomorph.refl _).isHomeomorph, fun x v => rfl,
      fun e {x y} h v => key e h v⟩
    subst h
    exact inj ((key e rfl _).symm.trans (hL e x v).2)

/-- Where the subgroup that acts trivially is the trivial one, its lifts and phases are trivial. -/
theorem lift_eq_one {τ : EquivariantTwist} (hN : τ.kernel = ⊥) (n : τ.kernel) (x : τ.space) :
    τ.lift n = 1 ∧ τ.scalar n x = 1 := by
  have h : n = 1 := Subtype.ext ((Subgroup.mem_bot).1 (hN ▸ n.2))
  have h₁ := τ.scalar_mul 1 1 x
  rw [one_mul] at h₁
  exact ⟨by rw [h, map_one], by rw [h]; exact mul_eq_left.1 h₁.symm⟩

section Combination

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℂ F E]

/-- Linear combinations of vectors of a vector bundle depend continuously on everything. -/
theorem continuous_combination {Y ι : Type} [TopologicalSpace Y] {b : Y → X} (S : Finset ι)
    {s : ι → ∀ y, E (b y)} {c : ι → Y → ℂ} (hb : Continuous b)
    (hs : ∀ i ∈ S, Continuous fun y => (⟨b y, s i y⟩ : TotalSpace F E))
    (hc : ∀ i ∈ S, Continuous (c i)) :
    Continuous fun y => (⟨b y, ∑ i ∈ S, c i y • s i y⟩ : TotalSpace F E) := by
  refine continuous_iff_continuousAt.2 fun y₀ =>
    (FiberBundle.continuousAt_totalSpace F _).2 ⟨hb.continuousAt, ?_⟩
  refine ContinuousAt.congr (f := fun y => ∑ i ∈ S, c i y •
    (trivializationAt F E (b y₀) ⟨b y, s i y⟩).2) (tendsto_finsetSum S fun i hi =>
      (hc i hi).continuousAt.smul
        ((FiberBundle.continuousAt_totalSpace F _).1 ((hs i hi).continuousAt (x := y₀))).2) ?_
  filter_upwards [hb.continuousAt ((trivializationAt F E (b y₀)).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt F E (b y₀)))] with y hy
  have hl := (trivializationAt F E (b y₀)).coe_linearMapAt_of_mem (R := ℂ) hy
  have h : ∀ v, (trivializationAt F E (b y₀) ⟨b y, v⟩).2 =
      (trivializationAt F E (b y₀)).linearMapAt ℂ (b y) v := fun v => (congrFun hl v).symm
  simp only [h, map_sum, map_smul]

end Combination

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]

/-- The trivial bundle of graded algebras with fibre `A` and grade involution `α`. -/
def trivialAlgebra (X : Type) [TopologicalSpace X] (α : A ≃ₐ[ℂ] A) (hα : ∀ a, α (α a) = a) :
    Bundle.GradedAlgebraBundle A (Trivial X A) where
  gradeInvolution _ := α
  gradeInvolution_gradeInvolution _ a := hα a
  continuous_gradeInvolution := by
    have hi := Trivial.isInducing_toProd X A
    exact hi.continuous_iff.2 ((continuous_fst.comp hi.continuous).prodMk
      ((LinearMap.continuous_of_finiteDimensional α.toLinearMap).comp
        (continuous_snd.comp hi.continuous)))
  continuous_mul := by
    have hi := Trivial.isInducing_toProd X A
    have hd := (FiberBundle.Prod.isInducing_diag A (Trivial X A) A (Trivial X A)).continuous
    have h₁ := continuous_snd.comp (hi.continuous.comp hd.fst)
    have h₂ := continuous_snd.comp (hi.continuous.comp hd.snd)
    exact hi.continuous_iff.2
      ((continuous_fst.comp (hi.continuous.comp hd.fst)).prodMk (Continuous.mul h₁ h₂))
  continuous_one := (Trivial.isInducing_toProd X A).continuous_iff.2
    (continuous_id.prodMk (continuous_const (y := (1 : A))))
  exists_local_triv x₀ := ⟨Set.univ, isOpen_univ, Set.mem_univ x₀, fun _ => AlgEquiv.refl,
    fun _ _ => rfl, isHomeomorph_of_continuous_sections (fun _ => AlgEquiv.refl.toLinearEquiv)
      fun a => (Trivial.isInducing_toProd X A).continuous_iff.2
        (continuous_subtype_val.prodMk (continuous_const (y := (a : A))))⟩


section Twist

variable {τ : EquivariantTwist} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {E : τ.space → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℂ F E]

/-- A bundle of graded modules over the twisted group algebra is a graded twisted bundle. -/
theorem exists_graded_of_algebra (hφ : ∀ g, τ.antilinearSign g = 1) (hact : ∀ g x, τ.act g x = x)
    (hN : τ.kernel = ⊥) (u : τ.extension.carrier →* A)
    (hu : ∀ z : Circle, u (τ.extension.ext.inl z) = algebraMap ℂ A z) (α : A ≃ₐ[ℂ] A)
    (hα : ∀ a, α (α a) = a)
    (hαu : ∀ e, α (u e) = ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • u e)
    (T : TwistedVectorBundle A (Trivial τ.space A) (trivialAlgebra τ.space α hα) F E) :
    ∃ (P : GradedTwistedBundle τ (.trivial τ)) (f : ∀ x, E x ≃ₗ[ℂ] P.toTwistedBundle.bundle.E x),
      IsHomeomorph (fun p : TotalSpace F E =>
        (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
      (∀ x v, P.grading.toFun x (f x v) = f x (T.gradeInvolution x v)) ∧
      ∀ e x v, P.toTwistedBundle.op e (hact _ x).symm (f x v) = f x (T.act x (u e) v) := by
  let ξ := ComplexVectorBundle.ofVectorBundle F E
  have hi : Topology.IsInducing fun p : TotalSpace ℂ ξ.E => (⟨p.1, p.2⟩ : TotalSpace F E) :=
    Topology.IsInducing.induced _
  have inj : ∀ {x : τ.space} {v w : ξ.E x},
      (⟨x, v⟩ : TotalSpace ℂ ξ.E) = ⟨x, w⟩ → v = w := fun h => by simpa using h
  have hact' : ∀ e, Continuous fun p : TotalSpace F E =>
      (⟨p.proj, T.act p.proj (u e) p.snd⟩ : TotalSpace F E) := fun e =>
    T.continuous_act.comp (f := fun p : TotalSpace F E =>
      (⟨p.proj, (u e, p.snd)⟩ : TotalSpace (A × F) (Trivial τ.space A ×ᵇ E)))
      ((FiberBundle.Prod.isInducing_diag A (Trivial τ.space A) F E).continuous_iff.2
        (((Trivial.isInducing_toProd τ.space A).continuous_iff.2
          ((FiberBundle.continuous_proj F E).prodMk continuous_const)).prodMk continuous_id))
  have hε : ∀ e x v, T.act x (u e) (T.gradeInvolution x v) =
      ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
        T.gradeInvolution x (T.act x (u e) v) := fun e x v => by
    have h := T.act_gradeInvolution x (α (u e)) v
    have h' : (trivialAlgebra τ.space α hα).gradeInvolution x (α (u e)) = u e := hα _
    rw [h', hαu, map_smul, LinearMap.smul_apply, map_smul] at h
    exact h
  have hL : ∀ e x {y : τ.space}, y = x →
      ∃ L : ξ.E x →ₛₗ[signConj (τ.antilinearSign (τ.extension.ext.rightHom e))] ξ.E y,
        ∀ v : E x, (⟨x, T.act x (u e) v⟩ : TotalSpace ℂ ξ.E) = ⟨y, L v⟩ ∧
          (⟨x, T.act x (u e) (T.gradeInvolution x v)⟩ : TotalSpace ℂ ξ.E) =
            ⟨y, ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
              T.gradeInvolution y (L v)⟩ := by
    rintro e x _ rfl
    refine ⟨⟨⟨T.act _ (u e), map_add _⟩, fun c v => (map_smul (T.act _ (u e)) c v).trans ?_⟩,
      fun v => ⟨rfl, congrArg (TotalSpace.mk _) (hε e _ v)⟩⟩
    rw [hφ]
    rfl
  obtain ⟨P, f, hf, hε', ha⟩ := (exists_iff_action (τ := τ) ξ T.gradeInvolution
    fun e p => ⟨p.1, T.act p.1 (u e) p.2⟩).2
    ⟨fun e => hi.continuous_iff.2 ((hact' e).comp hi.continuous),
      fun e e' p => congrArg (TotalSpace.mk p.1) (by rw [map_mul, map_mul]; rfl),
      fun e x => hL e x (hact _ x),
      fun z x v => congrArg (TotalSpace.mk x) (by rw [hu, AlgHom.commutes]; rfl),
      fun n x v => congrArg (TotalSpace.mk x) (by
        rw [(lift_eq_one hN n x).1, (lift_eq_one hN n x).2, map_one, map_one]
        exact (one_smul ℂ v).symm),
      hi.continuous_iff.2 (T.continuous_gradeInvolution.comp hi.continuous),
      T.gradeInvolution_gradeInvolution⟩
  let e : TotalSpace ℂ ξ.E ≃ TotalSpace F E :=
    ⟨fun p => ⟨p.1, p.2⟩, fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨P, f, hf.comp (e.toHomeomorphOfIsInducing hi).symm.isHomeomorph, hε', fun e x v => ?_⟩
  exact ((LinearEquiv.eq_symm_apply (f x)).1 (inj (ha e (hact _ x).symm v))).symm

omit [FiniteDimensional ℂ F] in
/-- A graded twisted bundle is a bundle of graded modules over the twisted group algebra. -/
theorem exists_algebra_of_graded (hφ : ∀ g, τ.antilinearSign g = 1) (hact : ∀ g x, τ.act g x = x)
    (u : τ.extension.carrier →* A)
    (hu : ∀ z : Circle, u (τ.extension.ext.inl z) = algebraMap ℂ A z) (b : Module.Basis τ.sym ℂ A)
    (hb : ∀ g, ∃ e, τ.extension.ext.rightHom e = g ∧ b g = u e) (α : A ≃ₐ[ℂ] A)
    (hα : ∀ a, α (α a) = a)
    (hαu : ∀ e, α (u e) = ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • u e)
    (P : GradedTwistedBundle τ (.trivial τ)) (f : ∀ x, E x ≃ₗ[ℂ] P.toTwistedBundle.bundle.E x)
    (hf : IsHomeomorph (fun p : TotalSpace F E =>
      (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E))) :
    ∃ T : TwistedVectorBundle A (Trivial τ.space A) (trivialAlgebra τ.space α hα) F E,
      (∀ x v, P.grading.toFun x (f x v) = f x (T.gradeInvolution x v)) ∧
      ∀ e x v, P.toTwistedBundle.op e (hact _ x).symm (f x v) = f x (T.act x (u e) v) := by
  have : Finite τ.sym := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite τ.sym
  choose s hs hbs using hb
  let k : TotalSpace F E ≃ₜ TotalSpace ℂ P.toTwistedBundle.bundle.E := hf.homeomorph _
  have hk : ∀ (x : τ.space) (w : P.toTwistedBundle.bundle.E x), k.symm ⟨x, w⟩ = ⟨x, (f x).symm w⟩ :=
    fun x w => by
      rw [k.symm_apply_eq]
      exact congrArg (TotalSpace.mk x) ((f x).apply_symm_apply w).symm
  let M : τ.extension.carrier → ∀ x, Module.End ℂ (E x) := fun e x =>
    ⟨⟨fun v => (f x).symm (P.toTwistedBundle.op e (hact _ x).symm (f x v)), fun v w => by simp⟩,
      fun c v => by
        have h : signConj (τ.antilinearSign (τ.extension.ext.rightHom e)) c = c := by
          rw [hφ]
          rfl
        show (f x).symm (P.toTwistedBundle.op e (hact _ x).symm (f x (c • v))) = c • (f x).symm _
        rw [map_smul, LinearMap.map_smulₛₗ, h, map_smul]⟩
  have hM : ∀ e x v, f x (M e x v) = P.toTwistedBundle.op e (hact _ x).symm (f x v) :=
    fun e x v => (f x).apply_symm_apply _
  have hmul : ∀ e e' x, M (e * e') x = M e x * M e' x := fun e e' x => LinearMap.ext fun v => by
    apply (f x).injective
    rw [Module.End.mul_apply, hM, hM, hM, P.toTwistedBundle.op_mul e e']
  have hinl : ∀ (z : Circle) x, M (τ.extension.ext.inl z) x = (z : ℂ) • 1 := fun z x =>
    LinearMap.ext fun v => by
      apply (f x).injective
      rw [hM, P.toTwistedBundle.op_inl, LinearMap.smul_apply, map_smul]
      rfl
  have hy : ∀ e x v {y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x),
      (⟨_, (f _).symm (P.toTwistedBundle.op e rfl (f x v))⟩ : TotalSpace F E) =
        ⟨y, (f y).symm (P.toTwistedBundle.op e h (f x v))⟩ := by
    rintro e x v _ rfl
    rfl
  let Ψ : ∀ x, A →ₗ[ℂ] Module.End ℂ (E x) := fun x => b.constr ℂ fun g => M (s g) x
  have hΨ : ∀ e x, Ψ x (u e) = M e x := fun e x => by
    obtain ⟨z, hz⟩ : e * (s (τ.extension.ext.rightHom e))⁻¹ ∈ τ.extension.ext.inl.range := by
      rw [τ.extension.ext.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hs,
        mul_inv_cancel]
    rw [mul_inv_eq_iff_eq_mul.1 hz.symm, map_mul, hu, ← Algebra.smul_def, hmul, hinl, map_smul,
      ← hbs, smul_mul_assoc, one_mul]
    exact congrArg _ (b.constr_basis ℂ _ _)
  have hone : ∀ x, Ψ x 1 = 1 := fun x => by
    rw [← map_one u, hΨ, ← map_one τ.extension.ext.inl, hinl]
    exact one_smul ℂ _
  have hΨmul : ∀ x a a', Ψ x (a * a') = Ψ x a * Ψ x a' := fun x a a' => by
    have h : (LinearMap.mul ℂ A).compr₂ (Ψ x) =
        (LinearMap.mul ℂ (Module.End ℂ (E x))).compl₁₂ (Ψ x) (Ψ x) :=
      b.ext fun g => b.ext fun g' => by
        show Ψ x (b g * b g') = Ψ x (b g) * Ψ x (b g')
        rw [hbs, hbs, ← map_mul, hΨ, hΨ, hΨ, hmul]
    exact congrArg (fun B => B a a') h
  have hε : ∀ e x v, M e x ((f x).symm.conj (P.grading.toFun x) v) =
      ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
        (f x).symm.conj (P.grading.toFun x) (M e x v) := fun e x v => by
    apply (f x).injective
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, hM, map_smul,
      LinearEquiv.apply_symm_apply]
    exact P.grading.op_toFun e _ _
  refine ⟨⟨fun x => (f x).symm.conj (P.grading.toFun x), fun x v => ?_, ?_,
    fun x => AlgHom.ofLinearMap (Ψ x) (hone x) (hΨmul x), fun x a v => ?_, ?_⟩, fun x v => ?_,
    fun e x v => ?_⟩
  · simp [LinearEquiv.conj_apply_apply, P.grading.toFun_toFun]
  · exact (k.symm.continuous.comp (P.grading.continuous_toFun.comp k.continuous)).congr
      fun p => hk _ _
  · have h : ((Ψ x).comp α.toLinearMap).flip ((f x).symm.conj (P.grading.toFun x) v) =
        ((f x).symm.conj (P.grading.toFun x)).comp ((Ψ x).flip v) := b.ext fun g => by
      show Ψ x (α (b g)) _ = (f x).symm.conj (P.grading.toFun x) (Ψ x (b g) v)
      rw [hbs, hαu, map_smul, hΨ, LinearMap.smul_apply, hε, smul_smul, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
    exact congrArg (fun B : A →ₗ[ℂ] E x => B a) h
  · have hd := (FiberBundle.Prod.isInducing_diag A (Trivial τ.space A) F E).continuous
    have ha := continuous_snd.comp ((Trivial.isInducing_toProd τ.space A).continuous.comp hd.fst)
    refine (continuous_combination Finset.univ
      (b := fun p : TotalSpace (A × F) (Trivial τ.space A ×ᵇ E) => p.proj)
      (s := fun g p => M (s g) p.proj p.snd.2) (c := fun g p => b.equivFun p.snd.1 g)
      ((FiberBundle.continuous_proj F E).comp hd.snd) (fun g _ => ?_) fun g _ => ?_).congr
      fun p => ?_
    · exact ((k.symm.continuous.comp ((P.toTwistedBundle.continuous_op (s g)).comp
        k.continuous)).comp hd.snd).congr fun p => (hk _ _).trans (hy _ _ _ (hact _ _).symm)
    · exact (continuous_apply g).comp
        ((LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap).comp ha)
    · refine congrArg (TotalSpace.mk p.proj) (Eq.symm ?_)
      refine (congrArg (fun B : Module.End ℂ (E p.proj) => B p.snd.2)
        (b.constr_apply_fintype ℂ (fun g => M (s g) p.proj) p.snd.1)).trans ?_
      exact LinearMap.sum_apply _ _ _
  · simp [LinearEquiv.conj_apply_apply]
  · exact (hM e x v).symm.trans (congrArg (fun B : Module.End ℂ (E x) => f x (B v)) (hΨ e x).symm)

end Twist

/-- The algebra spanned by a projective representation, with the grading by an involution. -/
theorem exists_spanned_algebra {K G B : Type} [Group K] [NormedRing B] [NormedAlgebra ℂ B]
    (v : K →* B) (s : G → K) (r : K → G) (hli : LinearIndependent ℂ fun g => v (s g))
    (hr : ∀ e, ∃ z : ℂ, v e = z • v (s (r e))) {D : B} (hD : D * D = 1) {c : K → ℂ}
    (hc : ∀ e, D * v e * D = c e • v e) :
    ∃ (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℂ A) (u : K →* A) (b : Module.Basis G ℂ A)
      (α : A ≃ₐ[ℂ] A), (∀ (z : ℂ) e, v e = algebraMap ℂ B z → u e = algebraMap ℂ A z) ∧
      (∀ g, b g = u (s g)) ∧ (∀ a, α (α a) = a) ∧ ∀ e, α (u e) = c e • u e := by
  let A := Algebra.adjoin ℂ (Set.range v)
  have hA : ∀ e, v e ∈ A := fun e => Algebra.subset_adjoin ⟨e, rfl⟩
  let u : K →* A := v.codRestrict A hA
  have hli' : LinearIndependent ℂ fun g => u (s g) :=
    LinearIndependent.of_comp A.val.toLinearMap hli
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun g => u (s g)) := by
    rintro ⟨a, ha⟩ -
    have h : a ∈ Submodule.span ℂ (Set.range v) := by
      have h₁ : a ∈ Subalgebra.toSubmodule A := ha
      rwa [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at h₁
    have h₂ : ∀ b (hb : b ∈ Submodule.span ℂ (Set.range v)), ∃ h : b ∈ A,
        (⟨b, h⟩ : A) ∈ Submodule.span ℂ (Set.range fun g => u (s g)) := fun b hb => by
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨e, rfl⟩ := hx
        obtain ⟨z, hz⟩ := hr e
        refine ⟨hA e, ?_⟩
        have h₃ : (⟨v e, hA e⟩ : A) = z • u (s (r e)) := Subtype.ext hz
        rw [h₃]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      | zero => exact ⟨A.zero_mem, Submodule.zero_mem _⟩
      | add x y _ _ hx hy =>
        exact ⟨A.add_mem hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
      | smul z x _ hx => exact ⟨A.smul_mem hx.1 z, Submodule.smul_mem _ z hx.2⟩
    exact (h₂ a h).2
  let C : B →ₐ[ℂ] B := AlgHom.ofLinearMap ((LinearMap.mulLeft ℂ D).comp (LinearMap.mulRight ℂ D))
    (by show D * (1 * D) = 1; rw [one_mul, hD])
    fun a b => by
      show D * (a * b * D) = D * (a * D) * (D * (b * D))
      rw [mul_assoc D (a * D), mul_assoc a D, ← mul_assoc D D, hD, one_mul, mul_assoc a b]
  have hC : ∀ a, C a = D * (a * D) := fun a => rfl
  have hCv : ∀ e, C (v e) = c e • v e := fun e => by rw [hC, ← mul_assoc, hc]
  have hCA : ∀ a : A, (C.comp A.val) a ∈ A := fun a => by
    have h : A ≤ A.comap C := Algebra.adjoin_le (by
      rintro _ ⟨e, rfl⟩
      show C (v e) ∈ A
      rw [hCv]
      exact A.smul_mem (hA e) _)
    exact h a.2
  let α₀ : A →ₐ[ℂ] A := (C.comp A.val).codRestrict A hCA
  have hα : ∀ a, α₀ (α₀ a) = a := fun a => Subtype.ext (by
    show D * (D * (a * D) * D) = a
    rw [mul_assoc D (a * D : B), mul_assoc (a : B), hD, mul_one, ← mul_assoc, hD, one_mul])
  exact ⟨A, inferInstance, inferInstance, u, Module.Basis.mk hli' hsp,
    AlgEquiv.ofAlgHom α₀ α₀ (AlgHom.ext hα) (AlgHom.ext hα), fun z e h => Subtype.ext h,
    fun g => by rw [Module.Basis.mk_apply], hα, fun e => Subtype.ext (hCv e)⟩

/-- **The twisted group algebra** of a finite group: a graded algebra with a multiplicative map from
the extended group that is scalar on the circle, representatives of the elements of the group giving
a basis. An element is even or odd by `c`. -/
theorem exists_groupAlgebra {τ : EquivariantTwist} [Finite τ.sym]
    (hφ : ∀ g, τ.antilinearSign g = 1) :
    ∃ (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℂ A) (u : τ.extension.carrier →* A)
      (b : Module.Basis τ.sym ℂ A) (α : A ≃ₐ[ℂ] A),
      (∀ z : Circle, u (τ.extension.ext.inl z) = algebraMap ℂ A z) ∧
      (∀ g, ∃ e, τ.extension.ext.rightHom e = g ∧ b g = u e) ∧ (∀ a, α (α a) = a) ∧
      ∀ e, α (u e) = ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • u e := by
  let _ := Fintype.ofFinite τ.sym
  classical
  let r := τ.extension.ext.rightHom
  choose s hs using τ.extension.ext.rightHom_surjective
  have hκ : ∀ h e, ∃ z : Circle, τ.extension.ext.inl z = s h * e * (s (h * r e))⁻¹ := fun h e => by
    have : s h * e * (s (h * r e))⁻¹ ∈ τ.extension.ext.inl.range := by
      rw [τ.extension.ext.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
        hs, hs, mul_inv_cancel]
    exact this
  choose κ hκ using hκ
  have hκmul : ∀ h e e', κ h (e * e') = κ h e * κ (h * r e) e' := fun h e e' => by
    apply τ.extension.ext.inl_injective
    rw [map_mul, hκ, hκ, hκ, map_mul]
    group
  have hκinl : ∀ h z, κ h (τ.extension.ext.inl z) = z := fun h z => by
    apply τ.extension.ext.inl_injective
    have h₁ : r (τ.extension.ext.inl z) = 1 := τ.extension.ext.rightHom_inl z
    rw [hκ, h₁, mul_one, τ.extension.conj_inl, hφ, signAct, Units.val_one, zpow_one]
  let W := τ.sym → ℂ
  let v : τ.extension.carrier → W →L[ℂ] W := fun e => LinearMap.toContinuousLinearMap
    (LinearMap.pi fun h => (κ h e : ℂ) • LinearMap.proj (h * r e))
  have hv : ∀ e (f : W) h, v e f h = κ h e * f (h * r e) := fun e f h => rfl
  have hvmul : ∀ e e', v (e * e') = v e * v e' := fun e e' => by
    ext f h
    rw [mul_apply_eq_comp, hv, hv, hv, hκmul, map_mul, mul_assoc h]
    push_cast
    ring
  have hvinl : ∀ z : Circle, v (τ.extension.ext.inl z) = (z : ℂ) • 1 := fun z => by
    ext f h
    have h₁ : r (τ.extension.ext.inl z) = 1 := τ.extension.ext.rightHom_inl z
    rw [hv, hκinl, h₁, mul_one]
    rfl
  let D : W →L[ℂ] W := LinearMap.toContinuousLinearMap
    (LinearMap.pi fun h => ((τ.paritySign h : ℤ) : ℂ) • LinearMap.proj h)
  have hD : ∀ (f : W) h, D f h = (τ.paritySign h : ℤ) * f h := fun f h => rfl
  have hDD : D * D = 1 := by
    ext f h
    rw [mul_apply_eq_comp, hD, hD, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
    rfl
  have hDv : ∀ e, D * v e * D = ((τ.paritySign (r e) : ℤ) : ℂ) • v e := fun e => by
    ext f h
    have h₁ : ((τ.paritySign h : ℤ) : ℂ) * (τ.paritySign h : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have h₂ : (D * v e * D) f h = (τ.paritySign h : ℤ) * (κ h e * ((τ.paritySign (h * r e) : ℤ) *
        f (h * r e))) := rfl
    rw [h₂, map_mul, Units.val_mul, Int.cast_mul]
    refine Eq.trans ?_ (one_mul (((τ.paritySign (r e) : ℤ) : ℂ) * (κ h e * f (h * r e))))
    rw [← h₁]
    ring
  let v' : τ.extension.carrier →* (W →L[ℂ] W) :=
    { toFun := v
      map_one' := by rw [← map_one τ.extension.ext.inl, hvinl]; exact one_smul ℂ _
      map_mul' := hvmul }
  have hus : ∀ e, ∃ z : ℂ, v' e = z • v' (s (r e)) := fun e => by
    obtain ⟨z, hz⟩ : e * (s (r e))⁻¹ ∈ τ.extension.ext.inl.range := by
      rw [τ.extension.ext.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hs,
        mul_inv_cancel]
    refine ⟨z, ?_⟩
    show v e = (z : ℂ) • v (s (r e))
    have h : v e = v (τ.extension.ext.inl z) * v (s (r e)) := by
      rw [← hvmul, hz, inv_mul_cancel_right]
    rw [h, hvinl]
    rfl
  have hli : LinearIndependent ℂ fun g => v' (s g) := by
    refine Fintype.linearIndependent_iff.2 fun c hc k => ?_
    have h : ∑ g, c g * (κ 1 (s g) * (Pi.single k 1 : W) g) = 0 := by
      have h' := congrArg (fun a : W →L[ℂ] W => a (Pi.single k 1) 1) hc
      rw [sum_apply, Finset.sum_apply] at h'
      refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h'
      show _ = c g * (κ 1 (s g) * (Pi.single k 1 : W) (1 * r (s g)))
      rw [one_mul, hs]
    rw [Finset.sum_eq_single k (fun g _ hg => by rw [Pi.single_eq_of_ne hg, mul_zero, mul_zero])
      (fun hk => absurd (Finset.mem_univ k) hk), Pi.single_eq_same, mul_one] at h
    exact (mul_eq_zero.1 h).resolve_right (Circle.coe_ne_zero _)
  obtain ⟨A, hA₁, hA₂, u, b, α, hu, hb, hα, hαu⟩ :=
    exists_spanned_algebra v' s r hli hus hDD (c := fun e => ((τ.paritySign (r e) : ℤ) : ℂ)) hDv
  exact ⟨A, hA₁, hA₂, u, b, α,
    fun z => hu z _ ((hvinl z).trans (Algebra.algebraMap_eq_smul_one _).symm),
    fun g => ⟨s g, hs g, hb g⟩, hα, hαu⟩

end KTheory.GroupAlgebra

end
