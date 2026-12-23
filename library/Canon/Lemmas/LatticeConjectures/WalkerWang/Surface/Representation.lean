import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.LatticeConjectures.Modular.GroundTrace
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Lifting
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.FixedSpace
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The plaquette operators of a pointed model as a representation

Let the loop operators of a pointed model move lifted labels by a boundary `bd` and multiply them
by phases `φ` that obey the cocycle law. Then the products of loop operators, cut down to the
admissible configurations, form a representation of the group `P → A ⧸ kernel`, and the ground
space is its fixed space. No phase on the quotient is needed: each lift gives the same operator.

## Main definitions

* `LatticeConjectures.PointedLift.LiftsTo`: lifted labels of a configuration without outflow.
* `LatticeConjectures.PointedLift.labelOf`: the label of a class modulo the kernel.
* `LatticeConjectures.PointedLift.gaugeOp`: the operator of a family of classes.

## Main results

* `LatticeConjectures.PointedLift.gaugeOp_single`: the operator on a configuration.
* `LatticeConjectures.PointedLift.gaugeOp_comp`: the law of a representation.
* `LatticeConjectures.PointedLift.plaquetteOp_apply_eq_average`: the plaquette operator is an
  average of operators of the representation on admissible vectors.
* `LatticeConjectures.PointedLift.groundSpace_eq_fixedSpace`: the ground space.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)

/-- The label of a class modulo the kernel. -/
def labelOf : A ⧸ K.kernel → M :=
  Quotient.lift K.proj fun _ _ h =>
    K.proj_eq_iff.2 ((QuotientAddGroup.eq_iff_sub_mem).1 (Quotient.sound h))

/-- The label of the class of an element is the label of the element. -/
theorem labelOf_mk (x : A) : K.labelOf (x : A ⧸ K.kernel) = K.proj x :=
  rfl

/-- The classes modulo the kernel are the labels. -/
theorem labelOf_bijective : Function.Bijective K.labelOf := by
  refine ⟨fun a b h => ?_, fun m => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact QuotientAddGroup.eq_iff_sub_mem.2 (K.proj_eq_iff.1 h)
  · obtain ⟨x, rfl⟩ := K.proj_surjective m
    exact ⟨(x : A ⧸ K.kernel), rfl⟩

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}

/-- The chain `lam` lifts the labels of the configuration `c` and has no outflow. -/
def LiftsTo (dir : E → D) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (lam : E → A) : Prop :=
  (∀ e, T.dartLabel Γ c (dir e) = K.proj (lam e)) ∧ outflow Γ dir lam = 0

variable {P : Type*} [Fintype P] [DecidableEq P] (L : PlaquetteCurves Γ P)
  (b : {dir : E → D // Γ.IsBranching dir})

/-- The operator of a family of classes: the projection to the admissible configurations followed
by the loop operators of all plaquettes. -/
noncomputable def gaugeOp (k : P → A ⧸ K.kernel) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →ₗ[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  ((Finset.univ.toList.map fun p => L.loopOp T B b p (K.labelOf (k p))).prod).toLinearMap ∘ₗ
    Modular.admissibleProjection T b

variable (bd : (P → A) →+ (E → A)) (φ : (P → A) → (E → A) → Circle)
  (hφ : ∀ σ τ lam, φ (σ + τ) lam = φ σ (lam + bd τ) * φ τ lam)
  (hcol : ∀ p (s : A) c lam, K.LiftsTo b.1 c lam →
    ∃ c', K.LiftsTo b.1 c' (lam + bd (Pi.single p s)) ∧
      L.loopOp T B b p (K.proj s) (EuclideanSpace.single c 1) =
        (φ (Pi.single p s) lam : ℂ) • EuclideanSpace.single c' 1)

/-- A diagonal matrix scales each standard basis vector. -/
theorem toEuclideanCLM_diagonal_single {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ)
    (i : ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal f) (EuclideanSpace.single i 1) =
      f i • EuclideanSpace.single i (1 : ℂ) := by
  ext j
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, Pi.single_apply]
  split_ifs with h <;> simp [h]

omit [DecidableEq P] in
/-- The operator vanishes on configurations that are not admissible. -/
theorem gaugeOp_single_of_not (k : P → A ⧸ K.kernel) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ¬∀ v, T.IsAdmissibleAt Γ b.1 c v) :
    K.gaugeOp L b k (EuclideanSpace.single c 1) = 0 := by
  simp [gaugeOp, Modular.admissibleProjection, toEuclideanCLM_diagonal_single, hc]

include K in
omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A configuration with lifted labels without outflow is admissible. -/
theorem isAdmissibleAt_of_liftsTo (hΓ : Γ.IsTrivalent) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {lam : E → A} (hc : K.LiftsTo b.1 c lam) (v : V) : T.IsAdmissibleAt Γ b.1 c v := by
  rw [K.isAdmissibleAt_iff b.2 hΓ hc.1 v, hc.2]
  exact zero_mem _

omit [Fintype E] [DecidableEq E] in
/-- An admissible configuration has lifted labels without outflow. -/
theorem exists_liftsTo (hΓ : Γ.IsTrivalent) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v) : ∃ lam, K.LiftsTo b.1 c lam := by
  obtain ⟨lam, hl, hbal⟩ := K.exists_balanced_lift b.2 hΓ c hc
  refine ⟨lam, hl, funext fun v => ?_⟩
  obtain ⟨r, ⟨rfl, hr⟩, -⟩ := IsBranching.existsUnique_isRoot b.2 hΓ v
  exact (isBalancedAt_iff hΓ lam hr).1 (hbal r hr)

omit [Fintype P] in
include hφ hcol in
/-- A product of loop operators moves lifted labels by the boundary and multiplies by the phase. -/
theorem list_prod_loopOp_single (σ : P → A) (l : List P) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {lam : E → A} (hc : K.LiftsTo b.1 c lam) :
    ∃ c', K.LiftsTo b.1 c' (lam + bd (l.map fun p => Pi.single p (σ p)).sum) ∧
      (l.map fun p => L.loopOp T B b p (K.proj (σ p))).prod (EuclideanSpace.single c 1) =
        (φ (l.map fun p => Pi.single p (σ p)).sum lam : ℂ) • EuclideanSpace.single c' 1 := by
  induction l with
  | nil =>
    refine ⟨c, by simpa using hc, ?_⟩
    have h := hφ 0 0 lam
    rw [add_zero, map_zero, add_zero, eq_comm, mul_eq_left] at h
    simp [h]
  | cons p l ih =>
    obtain ⟨c₁, h₁, e₁⟩ := ih
    obtain ⟨c₂, h₂, e₂⟩ := hcol p (σ p) c₁ _ h₁
    refine ⟨c₂, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, map_add, add_left_comm, add_comm (bd (Pi.single p (σ p)))]
      exact h₂
    · rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, hφ, Circle.coe_mul,
        mul_apply_eq_comp, e₁, map_smul, e₂, smul_smul, mul_comm]

include hφ hcol in
/-- **The operator of a family of classes on a configuration**: from any lifts of the classes and
of the labels. -/
theorem gaugeOp_single (σ : P → A) {c : (x : E ⊕ V) → T.SiteBasis Γ x} {lam : E → A}
    (hc : K.LiftsTo b.1 c lam) :
    ∃ c', K.LiftsTo b.1 c' (lam + bd σ) ∧
      K.gaugeOp L b (fun p => (σ p : A ⧸ K.kernel)) (EuclideanSpace.single c 1) =
        (φ σ lam : ℂ) • EuclideanSpace.single c' 1 := by
  obtain ⟨c', h, e⟩ := K.list_prod_loopOp_single L b bd φ hφ hcol σ Finset.univ.toList hc
  rw [Finset.sum_map_toList, Finset.univ_sum_single] at h e
  refine ⟨c', h, ?_⟩
  simp only [gaugeOp, Modular.admissibleProjection, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, toEuclideanCLM_diagonal_single,
    if_pos (K.isAdmissibleAt_of_liftsTo b L.trivalent hc), one_smul,
    labelOf_mk]
  exact e

include hφ hcol in
/-- The operators form a representation. -/
theorem gaugeOp_comp (j k : P → A ⧸ K.kernel) :
    K.gaugeOp L b j ∘ₗ K.gaugeOp L b k = K.gaugeOp L b (j + k) := by
  refine (EuclideanSpace.basisFun _ ℂ).toBasis.ext fun c => ?_
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply]
  by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
  · obtain ⟨lam, hlam⟩ := K.exists_liftsTo b L.trivalent hc
    choose σ hσ using fun p => QuotientAddGroup.mk_surjective (j p)
    choose τ hτ using fun p => QuotientAddGroup.mk_surjective (k p)
    obtain rfl : (fun p => (σ p : A ⧸ K.kernel)) = j := funext hσ
    obtain rfl : (fun p => (τ p : A ⧸ K.kernel)) = k := funext hτ
    obtain ⟨c₁, h₁, e₁⟩ := K.gaugeOp_single L b bd φ hφ hcol τ hlam
    obtain ⟨c₂, h₂, e₂⟩ := K.gaugeOp_single L b bd φ hφ hcol σ h₁
    obtain ⟨c₃, h₃, e₃⟩ := K.gaugeOp_single L b bd φ hφ hcol (σ + τ) hlam
    have h23 : c₂ = c₃ := (K.config_eq_iff b.2 c₂ c₃).2 fun e => by
      rw [h₂.1, h₃.1, map_add, add_assoc, add_comm (bd τ)]
    rw [e₁, map_smul, e₂, smul_smul, h23, mul_comm, ← Circle.coe_mul, ← hφ, ← e₃]
    rfl
  · rw [K.gaugeOp_single_of_not L b k hc, K.gaugeOp_single_of_not L b (j + k) hc, map_zero]

include hφ hcol in
/-- The operator of the zero family is the projection to the admissible configurations. -/
theorem gaugeOp_zero : K.gaugeOp L b 0 = (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal
    fun c : (x : E ⊕ V) → T.SiteBasis Γ x =>
      if ∀ v, T.IsAdmissibleAt Γ b.1 c v then (1 : ℂ) else 0)).toLinearMap :=
  (EuclideanSpace.basisFun _ ℂ).toBasis.ext fun c => by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    simp only [ContinuousLinearMap.coe_coe, toEuclideanCLM_diagonal_single]
    by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · obtain ⟨lam, hlam⟩ := K.exists_liftsTo b L.trivalent hc
      obtain ⟨c', h', e'⟩ := K.gaugeOp_single L b bd φ hφ hcol 0 hlam
      have hφ0 := hφ 0 0 lam
      rw [add_zero, map_zero, add_zero, eq_comm, mul_eq_left] at hφ0
      have hcc : c' = c := (K.config_eq_iff b.2 c' c).2 fun e => by
        rw [h'.1, hlam.1, map_zero, add_zero]
      rw [hcc, hφ0, Circle.coe_one] at e'
      rw [if_pos hc]
      exact e'
    · rw [K.gaugeOp_single_of_not L b 0 hc, if_neg hc, zero_smul]

include hφ hcol in
/-- The operator of the zero family fixes exactly the vectors that every vertex projection
fixes. -/
theorem gaugeOp_zero_eq_self_iff (w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    K.gaugeOp L b 0 w = w ↔ ∀ v, T.vertexProj Γ b v w = w := by
  rw [K.gaugeOp_zero L b bd φ hφ hcol]
  simp only [FusionTheory.vertexProj, ContinuousLinearMap.coe_coe, PiLp.ext_iff,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  refine ⟨fun h v c => ?_, fun h c => ?_⟩
  · by_cases hv : T.IsAdmissibleAt Γ b.1 c v
    · simp [hv]
    · have := h c
      rw [if_neg fun h' => hv (h' v), zero_mul] at this
      simp [← this]
  · by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · simp [hc]
    · obtain ⟨v, hv⟩ := not_forall.1 hc
      have := h v c
      rw [if_neg hv, zero_mul] at this
      simp [← this]

include hφ hcol in
/-- On an admissible vector the plaquette operator is the average over the classes of the
operators of one plaquette. -/
theorem plaquetteOp_apply_eq_average [Fintype (A ⧸ K.kernel)] (p : P)
    {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hw : ∀ v, T.vertexProj Γ b v w = w) :
    L.plaquetteOp T B b p w = (Fintype.card (A ⧸ K.kernel) : ℂ)⁻¹ •
      ∑ g, K.gaugeOp L b (Pi.single p g) w := by
  let Q := (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal
    fun c : (x : E ⊕ V) → T.SiteBasis Γ x =>
      if ∀ v, T.IsAdmissibleAt Γ b.1 c v then (1 : ℂ) else 0)).toLinearMap
  have hsingle : ∀ g, K.gaugeOp L b (Pi.single p g) =
      (L.loopOp T B b p (K.labelOf g)).toLinearMap ∘ₗ Q := fun g => by
    refine (EuclideanSpace.basisFun _ ℂ).toBasis.ext fun c => ?_
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    simp only [Q, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      toEuclideanCLM_diagonal_single]
    by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · obtain ⟨lam, hlam⟩ := K.exists_liftsTo b L.trivalent hc
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective g
      obtain ⟨c', h', e'⟩ := K.gaugeOp_single L b bd φ hφ hcol (Pi.single p x) hlam
      obtain ⟨c'', h'', e''⟩ := hcol p x c lam hlam
      have hcc : c' = c'' := (K.config_eq_iff b.2 c' c'').2 fun e => by rw [h'.1, h''.1]
      have harg : (fun q => ((Pi.single p x : P → A) q : A ⧸ K.kernel)) =
          Pi.single p (x : A ⧸ K.kernel) := funext fun q => by
        rcases eq_or_ne q p with rfl | hq <;> simp [*]
      rw [harg, hcc] at e'
      rw [e', if_pos hc, one_smul, labelOf_mk, e'']
    · rw [K.gaugeOp_single_of_not L b _ hc, if_neg hc, zero_smul, map_zero]
  have hq : Q w = w := by
    simpa only [K.gaugeOp_zero L b bd φ hφ hcol] using
      (K.gaugeOp_zero_eq_self_iff L b bd φ hφ hcol w).2 hw
  have hM : ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ) = Fintype.card (A ⧸ K.kernel) := by
    simp [K.qdim_eq_one, Fintype.card_of_bijective K.labelOf_bijective]
  rw [PlaquetteCurves.plaquetteOp, hM]
  simp only [smul_apply, sum_apply, hsingle, LinearMap.comp_apply, hq, K.qdim_eq_one,
    Complex.ofReal_one, one_smul, ContinuousLinearMap.coe_coe]
  congr 1
  exact (Fintype.sum_bijective K.labelOf K.labelOf_bijective _
    (fun s => L.loopOp T B b p s w) fun _ => rfl).symm

include hφ hcol in
/-- **The ground space is the fixed space of the representation.** -/
theorem groundSpace_eq_fixedSpace [Fintype (A ⧸ K.kernel)] :
    L.groundSpace T B b = MonomialRep.fixedSpace (K.gaugeOp L b) := by
  ext w
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf,
    Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
    ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨hq, hp⟩ k
    exact MonomialRep.forall_fixed_of_single_averages _ (K.gaugeOp_comp L b bd φ hφ hcol)
      ((K.gaugeOp_zero_eq_self_iff L b bd φ hφ hcol w).2 hq)
      (fun p => (K.plaquetteOp_apply_eq_average L b bd φ hφ hcol p hq).symm.trans (hp p)) k
  · intro h
    have hq := (K.gaugeOp_zero_eq_self_iff L b bd φ hφ hcol w).1 (h 0)
    refine ⟨hq, fun p => ?_⟩
    rw [K.plaquetteOp_apply_eq_average L b bd φ hφ hcol p hq]
    simp only [h, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

end LatticeConjectures.PointedLift
