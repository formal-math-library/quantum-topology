/-
Properties of the differential of a representation of a linear Lie group.
-/
import Canon.Lie.CompactForm.Differential
import Canon.Lemmas.FurtherTheory.CompactFormWeights
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The differential of a representation of a linear Lie group

* `FurtherTheory.exists_differential_of_units`: the differential of a continuous homomorphism of a
  group closed among the units of an algebra.
* `FurtherTheory.IsDifferentialRepresentation.unique`: there is at most one differential.
* `FurtherTheory.IsDifferentialRepresentation.map_lie_differential`: it is a representation of the
  Lie algebra.
* `FurtherTheory.IsDifferentialRepresentation.hasDerivAt`: it is the derivative at the identity.
* `FurtherTheory.existsUnique_differentialRepresentation`: every continuous representation has
  exactly one, on the Lie algebra and on its complexification.
* `FurtherTheory.isDifferentialRepresentation_iff_hasDerivAt`: the differential is the linear map
  with these derivatives as values.
* `FurtherTheory.eq_zero_of_I_smul_mem_lieAlgebra`: the Lie algebra of a compact group meets `i`
  times itself in zero.
-/

noncomputable section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace FurtherTheory

section Units

variable {𝔸 𝔹 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹] {G : Submonoid 𝔸}

/-- **The differential of a continuous homomorphism**, for a group closed among the units: the Lie
algebra is a real subspace closed under commutators, and the homomorphism has a real linear
differential that takes commutators to commutators. -/
theorem exists_differential_of_units (hcl : ∀ g ∈ closure (G : Set 𝔸), IsUnit g → g ∈ G)
    (hinv : ∀ g ∈ G, ∃ h ∈ G, h * g = 1 ∧ g * h = 1) (π : G →* 𝔹) (hπ : Continuous π) :
    ∃ (𝔤 : Submodule ℝ 𝔸) (ψ : 𝔸 →ₗ[ℝ] 𝔹), (∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra G) ∧
      (∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤) ∧
      (∀ X (hX : X ∈ Gauge.lieAlgebra G) (t : ℝ),
        π ⟨exp (t • X), hX t⟩ = exp (t • ψ X)) ∧
      ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, ψ (X * Y - Y * X) = ψ X * ψ Y - ψ Y * ψ X := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have : FiniteDimensional ℝ 𝔸ᵐᵒᵖ := .of_surjective (MulOpposite.opLinearEquiv ℝ).toLinearMap
    (MulOpposite.opLinearEquiv ℝ).surjective
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸ᵐᵒᵖ := .restrictScalars ℚ ℝ 𝔸ᵐᵒᵖ
  let +nondep : NormedAlgebra ℚ (𝔸 × 𝔸ᵐᵒᵖ) := .restrictScalars ℚ ℝ _
  -- the pairs of an element of the group with its inverse form a closed group
  let Γ : Submonoid (𝔸 × 𝔸ᵐᵒᵖ) :=
    { carrier := {p | p.1 ∈ G ∧ p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1}
      one_mem' := ⟨one_mem G, by simp, by simp⟩
      mul_mem' := fun {p q} hp hq => ⟨mul_mem hp.1 hq.1, by
        simp only [Prod.fst_mul, Prod.snd_mul, MulOpposite.unop_mul]
        rw [mul_assoc, ← mul_assoc q.1, hq.2.1, one_mul, hp.2.1], by
        simp only [Prod.fst_mul, Prod.snd_mul, MulOpposite.unop_mul]
        rw [mul_assoc, ← mul_assoc _ p.1, hp.2.2, one_mul, hq.2.2]⟩ }
  have hΓcl : IsClosed (Γ : Set (𝔸 × 𝔸ᵐᵒᵖ)) := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have h1 : p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1 := by
      have hc : IsClosed {p : 𝔸 × 𝔸ᵐᵒᵖ | p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1} :=
        (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd))
          continuous_const).inter (isClosed_eq
          ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst) continuous_const)
      exact hc.closure_subset_iff.2 (fun q hq => hq.2) hp
    refine ⟨hcl _ ?_ ⟨⟨_, _, h1.1, h1.2⟩, rfl⟩, h1⟩
    exact map_mem_closure continuous_fst hp fun q hq => hq.1
  have hΓinv : ∀ p ∈ Γ, ∃ q ∈ Γ, p * q = 1 := by
    rintro ⟨a, c⟩ ⟨ha, h1, h2⟩
    obtain ⟨i, hi, hia, hai⟩ := hinv a ha
    have hc : c.unop = i := (left_inv_eq_right_inv h2 hai)
    refine ⟨(i, MulOpposite.op a), ⟨hi, hia, hai⟩, Prod.ext hai ?_⟩
    exact MulOpposite.unop_injective (by simpa [hc] using hai)
  let π' : Γ →* 𝔹 :=
    { toFun := fun p => π ⟨p.1.1, p.2.1⟩
      map_one' := map_one π
      map_mul' := fun p q => map_mul π ⟨p.1.1, p.2.1⟩ ⟨q.1.1, q.2.1⟩ }
  have hπ' : Continuous π' :=
    hπ.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p => p.2.1)
  -- the graph of `X ↦ -X`
  let e : 𝔸 →ₗ[ℝ] 𝔸 × 𝔸ᵐᵒᵖ :=
    LinearMap.id.prod (-(MulOpposite.opLinearEquiv ℝ).toLinearMap)
  have hexp : ∀ (X : 𝔸) (t : ℝ),
      exp (t • e X) = (exp (t • X), MulOpposite.op (exp (-(t • X)))) := by
    intro X t
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_exp]; rfl
    · rw [Prod.snd_exp, ← exp_op]
      congr 1
      simp [e]
  have hmem : ∀ X, e X ∈ Gauge.lieAlgebra Γ ↔ X ∈ Gauge.lieAlgebra G := fun X =>
    forall_congr' fun t => by
      rw [hexp]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
      · exact exp_mul_exp_neg _
      · exact exp_neg_mul_exp _
  have hbr : ∀ X Y : 𝔸, e (X * Y - Y * X) = e X * e Y - e Y * e X := fun X Y => by
    refine Prod.ext rfl (MulOpposite.unop_injective ?_)
    simp [e]
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hΓcl
  obtain ⟨ψ, hψ, hψb⟩ := exists_differential hΓcl hΓinv π' hπ'
  have hm : ∀ X, X ∈ 𝔤.comap e ↔ X ∈ Gauge.lieAlgebra G := fun X => (h𝔤 _).trans (hmem X)
  refine ⟨𝔤.comap e, ψ ∘ₗ e, hm, fun X hX Y hY => ?_, fun X hX t => ?_, fun X hX Y hY => ?_⟩
  · rw [Submodule.mem_comap, hbr, h𝔤]
    exact JonesRep.lieSet_bracket_mem hΓcl (fun _ ha _ hc => mul_mem ha hc) ((h𝔤 _).1 hX)
      ((h𝔤 _).1 hY)
  · rw [LinearMap.comp_apply, ← hψ _ ((hmem X).2 hX) t]
    exact congrArg π (Subtype.ext (congrArg Prod.fst (hexp X t)).symm)
  · rw [LinearMap.comp_apply, hbr]
    exact hψb _ ((h𝔤 _).1 hX) _ ((h𝔤 _).1 hY)

end Units

/-- A real number in `𝕜` acts on complex matrices as the real number. -/
theorem ofReal_smul_matrix {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] {m : Type*} (r : ℝ)
    (M : Matrix m m ℂ) : (r : 𝕜) • M = r • M := by
  let f : ℝ →+ ℂ := (algebraMap 𝕜 ℂ : 𝕜 →+ ℂ).comp (algebraMap ℝ 𝕜 : ℝ →+ 𝕜)
  have hf : Continuous f := (algebraMapCLM 𝕜 ℂ).continuous.comp RCLike.continuous_ofReal
  have h : algebraMap 𝕜 ℂ (r : 𝕜) = r := by simpa [f] using map_real_smul f hf r 1
  ext i j
  simp [Algebra.smul_def, h]

/-- Multiplication by a scalar on a vector split as `y + i z`. -/
theorem smul_add_I_smul {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V] (c : 𝕜)
    (y z : V) : c • (y + (RCLike.I : 𝕜) • z) =
      ((RCLike.re c : 𝕜) • y + (-RCLike.im c : 𝕜) • z) +
        (RCLike.I : 𝕜) • ((RCLike.re c : 𝕜) • z + (RCLike.im c : 𝕜) • y) := by
  have hII : (RCLike.im c : 𝕜) * (RCLike.I * RCLike.I) = -(RCLike.im c : 𝕜) := by
    obtain h | h := RCLike.I_mul_I (K := 𝕜)
    · simp [RCLike.im_eq_zero h c]
    · simp [h]
  rw [← hII]
  nth_rw 1 [← RCLike.re_add_im c]
  module

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {L : Type*} [LieRing L] [LieAlgebra 𝕜 L]
  {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[𝕜] Matrix n n ℂ} {π : G →* Matrix m m ℂ}

/-- Two matrices with the same one-parameter group are equal. -/
theorem matrix_eq_of_exp_smul_eq {A B : Matrix m m ℂ}
    (hAB : ∀ t : ℝ, exp (t • A) = exp (t • B)) : A = B := by
  have hA := hasDerivAt_exp_smul_const A (0 : ℝ)
  rw [funext hAB] at hA
  simpa using hA.unique (hasDerivAt_exp_smul_const B (0 : ℝ))

/-- The elements mapped into the Lie algebra of the group span `g`. -/
theorem span_preimage_lieAlgebra (hinj : Function.Injective φ)
    (hrange : LinearMap.range φ = Submodule.span 𝕜 (Gauge.lieAlgebra G)) :
    Submodule.span 𝕜 {x | φ x ∈ Gauge.lieAlgebra G} = ⊤ := by
  refine Submodule.map_injective_of_injective hinj ?_
  rw [Submodule.map_span, Submodule.map_top, hrange]
  congr 1
  ext X
  refine ⟨?_, fun hX => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · obtain ⟨x, rfl⟩ := (hrange ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
    exact ⟨x, hX, rfl⟩

namespace IsDifferentialRepresentation

variable {ρ : L →ₗ[𝕜] Matrix m m ℂ} (hρ : IsDifferentialRepresentation G φ π ρ)

include hρ in
/-- A representation has at most one differential. -/
theorem unique {ρ' : L →ₗ[𝕜] Matrix m m ℂ} (hρ' : IsDifferentialRepresentation G φ π ρ') :
    ρ = ρ' :=
  LinearMap.ext_on (span_preimage_lieAlgebra hρ.injective hρ.range_eq) fun x hx =>
    matrix_eq_of_exp_smul_eq fun t => (hρ.map_exp x hx t).symm.trans (hρ'.map_exp x hx t)

include hρ in
/-- The differential is the derivative of the representation along one-parameter groups. -/
theorem hasDerivAt (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) :
    HasDerivAt (fun t : ℝ => π ⟨exp (t • φ x), hx t⟩) (ρ x) 0 := by
  simpa [funext fun t => hρ.map_exp x hx t] using hasDerivAt_exp_smul_const (ρ x) (0 : ℝ)

include hρ in
/-- The differential takes brackets to commutators. -/
theorem map_lie_differential (x y : L) : ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x := by
  obtain ⟨𝔤, ψ, h𝔤, hlie, hψ, hbr⟩ :=
    exists_differential_of_units hρ.mem_of_closure hρ.exists_inv π hρ.continuous
  have he : ∀ x, φ x ∈ Gauge.lieAlgebra G → ρ x = ψ (φ x) := fun x hx =>
    matrix_eq_of_exp_smul_eq fun t => (hρ.map_exp x hx t).symm.trans (hψ _ hx t)
  have hspan := span_preimage_lieAlgebra hρ.injective hρ.range_eq
  have hx : x ∈ Submodule.span 𝕜 {x | φ x ∈ Gauge.lieAlgebra G} := hspan ▸ Submodule.mem_top
  induction hx using Submodule.span_induction generalizing y with
  | zero => simp
  | add x₁ x₂ _ _ h₁ h₂ => rw [add_lie, map_add, h₁, h₂, map_add]; noncomm_ring
  | smul c x _ hx =>
    rw [smul_lie, map_smul, hx, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
  | mem x hx =>
    have hy : y ∈ Submodule.span 𝕜 {x | φ x ∈ Gauge.lieAlgebra G} := hspan ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add, map_add, h₁, h₂, map_add]; noncomm_ring
    | smul c y _ hy =>
      rw [lie_smul, map_smul, hy, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
    | mem y hy =>
      have hxy : φ ⁅x, y⁆ ∈ Gauge.lieAlgebra G := by
        rw [hρ.map_lie]
        exact (h𝔤 _).1 (hlie _ ((h𝔤 _).2 hx) _ ((h𝔤 _).2 hy))
      rw [he _ hxy, he x hx, he y hy, hρ.map_lie]
      exact hbr _ ((h𝔤 _).2 hx) _ ((h𝔤 _).2 hy)

end IsDifferentialRepresentation

/-- Every continuous representation of a linear Lie group has exactly one differential on the Lie
algebra, and, when that meets `i` times itself in zero, on its complexification. -/
theorem existsUnique_differentialRepresentation
    (hinv : ∀ g ∈ G, ∃ h ∈ G, h * g = 1 ∧ g * h = 1)
    (hcl : ∀ g ∈ closure (G : Set (Matrix n n ℂ)), IsUnit g → g ∈ G)
    (hlie : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (hinj : Function.Injective φ)
    (hrange : LinearMap.range φ = Submodule.span 𝕜 (Gauge.lieAlgebra G))
    (htot : ∀ X ∈ Gauge.lieAlgebra G, (RCLike.I : 𝕜) • X ∈ Gauge.lieAlgebra G →
      (RCLike.I : 𝕜) • X = 0)
    (π : G →* Matrix m m ℂ) (hπ : Continuous π) :
    ∃! ρ, IsDifferentialRepresentation G φ π ρ := by
  obtain ⟨𝔤, ψ, h𝔤, -, hψ, -⟩ := exists_differential_of_units hcl hinv π hπ
  -- the differential on the real form of `g`
  let f : L → Matrix m m ℂ := fun x => ψ (φ x)
  have hadd : ∀ x y, f (x + y) = f x + f y := fun x y => by simp [f]
  have hφ : ∀ (r : ℝ) x, φ ((r : 𝕜) • x) = r • φ x := fun r x => by
    rw [map_smul, ofReal_smul_matrix]
  have hf : ∀ (r : ℝ) x, f ((r : 𝕜) • x) = (r : 𝕜) • f x := fun r x => by
    rw [ofReal_smul_matrix]
    simp only [f, hφ, map_smul]
  have hK : ∀ x : L, ∃ y z : L, φ y ∈ 𝔤 ∧ φ z ∈ 𝔤 ∧ y + (RCLike.I : 𝕜) • z = x := by
    intro x
    have hx : x ∈ Submodule.span 𝕜 {x | φ x ∈ Gauge.lieAlgebra G} :=
      span_preimage_lieAlgebra hinj hrange ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨x, 0, (h𝔤 _).2 hx, by simp, by simp⟩
    | zero => exact ⟨0, 0, by simp, by simp, by simp⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨y, z, hy, hz, rfl⟩ := hx
      obtain ⟨y', z', hy', hz', rfl⟩ := hx'
      exact ⟨y + y', z + z', by simpa using 𝔤.add_mem hy hy', by simpa using 𝔤.add_mem hz hz',
        by rw [smul_add]; abel⟩
    | smul c x _ hx =>
      obtain ⟨y, z, hy, hz, rfl⟩ := hx
      refine ⟨_, _, ?_, ?_, (smul_add_I_smul c y z).symm⟩
      · rw [map_add, hφ, ← map_neg (algebraMap ℝ 𝕜), hφ]
        exact 𝔤.add_mem (𝔤.smul_mem _ hy) (𝔤.smul_mem _ hz)
      · rw [map_add, hφ, hφ]
        exact 𝔤.add_mem (𝔤.smul_mem _ hz) (𝔤.smul_mem _ hy)
  have hzero : ∀ y z : L, φ y ∈ 𝔤 → φ z ∈ 𝔤 → y + (RCLike.I : 𝕜) • z = 0 →
      f y + (RCLike.I : 𝕜) • f z = 0 := by
    intro y z hy hz h
    have h1 : φ y = -((RCLike.I : 𝕜) • φ z) := by
      rw [← map_smul, ← map_neg, eq_neg_of_add_eq_zero_left h]
    have h2 : (RCLike.I : 𝕜) • φ z = 0 :=
      htot _ ((h𝔤 _).1 hz) ((h𝔤 _).1 (by simpa [h1] using 𝔤.neg_mem hy))
    obtain h3 | h3 := smul_eq_zero.1 h2
    · simp [f, h1, h3]
    · simp [f, h1, h3]
  choose y z hy hz hx using hK
  have hval : ∀ x a b : L, φ a ∈ 𝔤 → φ b ∈ 𝔤 → a + (RCLike.I : 𝕜) • b = x →
      f (y x) + (RCLike.I : 𝕜) • f (z x) = f a + (RCLike.I : 𝕜) • f b := by
    intro x a b ha hb h
    have h1 := hzero (y x - a) (z x - b) (by simpa using 𝔤.sub_mem (hy x) ha)
      (by simpa using 𝔤.sub_mem (hz x) hb) (by
        rw [smul_sub, sub_add_sub_comm, hx, h, sub_self])
    have h2 : ∀ a b : L, f (a - b) = f a - f b := fun a b => by simp [f]
    rwa [h2, h2, smul_sub, sub_add_sub_comm, sub_eq_zero] at h1
  let ρ : L →ₗ[𝕜] Matrix m m ℂ :=
    { toFun := fun x => f (y x) + (RCLike.I : 𝕜) • f (z x)
      map_add' := fun x x' => by
        rw [hval (x + x') (y x + y x') (z x + z x') (by simpa using 𝔤.add_mem (hy x) (hy x'))
          (by simpa using 𝔤.add_mem (hz x) (hz x')) (by
            rw [smul_add, add_add_add_comm, hx, hx]), hadd, hadd, smul_add, add_add_add_comm]
      map_smul' := fun c x => by
        have hneg : (-RCLike.im c : 𝕜) = ((-RCLike.im c : ℝ) : 𝕜) := by simp
        rw [RingHom.id_apply, smul_add_I_smul, hval (c • x) _ _ ?_ ?_
          ((smul_add_I_smul c (y x) (z x)).symm.trans (by rw [hx])), hadd, hadd, hneg, hf, hf, hf,
          hf]
        · rw [map_add, hφ, hneg, hφ]
          exact 𝔤.add_mem (𝔤.smul_mem _ (hy x)) (𝔤.smul_mem _ (hz x))
        · rw [map_add, hφ, hφ]
          exact 𝔤.add_mem (𝔤.smul_mem _ (hz x)) (𝔤.smul_mem _ (hy x)) }
  have hρ : IsDifferentialRepresentation G φ π ρ :=
    ⟨hinv, hcl, hlie, hinj, hrange, htot, hπ, fun x hx t => by
      have h : ρ x = ψ (φ x) :=
        (hval x x 0 ((h𝔤 _).2 hx) (by simp) (by simp)).trans (by simp [f])
      rw [h, hψ _ hx t]⟩
  exact ⟨ρ, hρ, fun ρ' hρ' => hρ'.unique hρ⟩

/-- **The differential is the derivative at the identity.**  For a continuous representation `π` of
a linear Lie group, `ρ` is the differential exactly when `ρ x` is the derivative of `π (exp (t X))`
at `t = 0` whenever `X = φ x` lies in the Lie algebra of the group. -/
theorem isDifferentialRepresentation_iff_hasDerivAt
    (hinv : ∀ g ∈ G, ∃ h ∈ G, h * g = 1 ∧ g * h = 1)
    (hcl : ∀ g ∈ closure (G : Set (Matrix n n ℂ)), IsUnit g → g ∈ G)
    (hlie : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (hinj : Function.Injective φ)
    (hrange : LinearMap.range φ = Submodule.span 𝕜 (Gauge.lieAlgebra G))
    (htot : ∀ X ∈ Gauge.lieAlgebra G, (RCLike.I : 𝕜) • X ∈ Gauge.lieAlgebra G →
      (RCLike.I : 𝕜) • X = 0)
    (π : G →* Matrix m m ℂ) (hπ : Continuous π) (ρ : L →ₗ[𝕜] Matrix m m ℂ) :
    IsDifferentialRepresentation G φ π ρ ↔ ∀ x (hx : φ x ∈ Gauge.lieAlgebra G),
      HasDerivAt (fun t : ℝ => π ⟨exp (t • φ x), hx t⟩) (ρ x) 0 := by
  refine ⟨fun h => h.hasDerivAt, fun h => ?_⟩
  obtain ⟨ρ', hρ', -⟩ :=
    existsUnique_differentialRepresentation hinv hcl hlie hinj hrange htot π hπ
  rwa [LinearMap.ext_on (span_preimage_lieAlgebra hinj hrange)
    fun x hx => (h x hx).unique (hρ'.hasDerivAt x hx)]

/-- The Lie algebra of a compact group of matrices meets `i` times itself in zero: for `X` in both
the entire function `exp (z X)` is bounded, hence constant. -/
theorem eq_zero_of_I_smul_mem_lieAlgebra {G : Submonoid (Matrix n n ℂ)}
    (hG : IsCompact (G : Set (Matrix n n ℂ))) {X : Matrix n n ℂ} (hX : X ∈ Gauge.lieAlgebra G)
    (hIX : Complex.I • X ∈ Gauge.lieAlgebra G) : X = 0 := by
  have hd : Differentiable ℂ fun z : ℂ => exp (z • X) :=
    fun z => (hasDerivAt_exp_smul_const X z).differentiableAt
  have hb : Bornology.IsBounded (Set.range fun z : ℂ => exp (z • X)) := by
    refine hG.isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    have hz : z • X = (z.re : ℝ) • X + (z.im : ℝ) • (Complex.I • X) := by
      conv_lhs => rw [← Complex.re_add_im z, add_smul, mul_smul]
      simp [Complex.coe_smul]
    show exp (z • X) ∈ (G : Set (Matrix n n ℂ))
    rw [hz, Matrix.exp_add_of_commute _ _
      ((((Commute.refl X).smul_right Complex.I).smul_right z.im).smul_left z.re)]
    exact mul_mem (hX _) (hIX _)
  refine matrix_eq_of_exp_smul_eq fun t => ?_
  rw [smul_zero, exp_zero, ← Complex.coe_smul, hd.apply_eq_apply_of_bounded hb t 0, zero_smul,
    exp_zero]

end FurtherTheory

end
