/-
Duality between highest ℓ-weights at the parameters q and 1/q.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.Monomial
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Borel.InvertParameter
import Canon.Lemmas.GarsideBaxter.Loop.BorelHopf
import Canon.Lemmas.GarsideBaxter.Prefundamental.Pairing
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelModules

/-!
# Duality between the parameters `q` and `q⁻¹`

Let `q q' = 1`, let `S` be an antipode of the Borel algebra at `q'` with `S e = -k⁻¹ e`, and `ι` the
anti-isomorphism of the Borel algebras that fixes the generators. The isomorphism `β = S ∘ ι`
inverts each `k_i`, so it pulls the simple module of highest ℓ-weight `Ψ'` at `q'` back to a simple
module whose weights are the inverse ones. Its pairing with the linear dual of the first module,
on which the Borel algebra at `q` acts through `ι`, shows that its highest ℓ-weight is `Ψ'⁻¹`.

## Main definitions

* `GarsideBaxter.Borel.antipodeTwist`: the isomorphism `β`.

## Main statements

* `GarsideBaxter.Prefundamental.exists_inverse_lWeight`.
* `GarsideBaxter.Prefundamental.exists_prefundamental_pos`: `L^+_{i,a}` from `L^-_{i,a}` at `q⁻¹`,
  with the Hopf structure supplied by `GarsideBaxter.Borel.exists_borelAntipode`.
-/

open Module MulOpposite QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q q' : ℂˣ}

namespace Borel

/-- `k_i^s k_i^{-s} = 1` in the Borel algebra. -/
theorem borel_k_mul_k_neg (s : ℤˣ) (i : I) :
    QuantumAffine.Borel.k C q s i * QuantumAffine.Borel.k C q (-s) i = 1 := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, Subalgebra.coe_one]
  exact (map_mul (toLoop C q) _ _).symm.trans
    ((congrArg (toLoop C q) (QuantumAffine.k_mul_k_neg s i)).trans (map_one _))

/-- `k_0 k_0^{-1} = 1` in the Borel algebra. -/
theorem kZero_mul_kZero_neg :
    QuantumAffine.Borel.kZero C q 1 * QuantumAffine.Borel.kZero C q (-1) = 1 := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, Subalgebra.coe_one]
  refine (map_mul (toLoop C q) _ _).symm.trans ?_
  have h : (Finsupp.equivFunOnFinite.symm fun i : I => -((1 : ℤˣ) : ℤ) * C.highestRoot i) +
      (Finsupp.equivFunOnFinite.symm fun i : I => -((-1 : ℤˣ) : ℤ) * C.highestRoot i) =
        (0 : I →₀ ℤ) := by
    ext j
    simp
  rw [← Units.val_mul, ← kMonomial_add, h, kMonomial_zero, Units.val_one, map_one]

/-- The anti-isomorphism fixes the `k_i^s`. -/
theorem unop_invertBorel_k (hqq : q * q' = 1) (hqq' : q' * q = 1) (s : ℤˣ) (i : I) :
    unop (invertBorel hqq hqq' (QuantumAffine.Borel.k C q s i)) =
      QuantumAffine.Borel.k C q' s i :=
  Subtype.ext ((coe_unop_invertBorel hqq hqq' _).trans (congrArg unop (invertLoop_k hqq s i)))

/-- The anti-isomorphism fixes the `e_i`. -/
theorem unop_invertBorel_e (hqq : q * q' = 1) (hqq' : q' * q = 1) (i : I) :
    unop (invertBorel hqq hqq' (QuantumAffine.Borel.e C q i)) = QuantumAffine.Borel.e C q' i :=
  Subtype.ext ((coe_unop_invertBorel hqq hqq' _).trans (congrArg unop (invertLoop_x hqq 1 i 0)))

/-- The anti-isomorphism fixes `k_0^{±1}`. -/
theorem unop_invertBorel_kZero (hqq : q * q' = 1) (hqq' : q' * q = 1) (s : ℤˣ) :
    unop (invertBorel hqq hqq' (QuantumAffine.Borel.kZero C q s)) =
      QuantumAffine.Borel.kZero C q' s :=
  Subtype.ext ((coe_unop_invertBorel hqq hqq' _).trans
    (congrArg unop (invertLoop_kMonomial hqq _)))

/-- The anti-isomorphism takes `e_0` along a path to a multiple of it. -/
theorem exists_unop_invertBorel_eNought (hqq : q * q' = 1) (hqq' : q' * q = 1)
    (p : {p : List I × I // IsHighestRootPath C p.1 p.2}) :
    ∃ d : ℂ, unop (invertBorel hqq hqq' (eNought C q p)) = d • eNought C q' p := by
  obtain ⟨d, hd⟩ := invertLoop_eZero (C := C) hqq p.1.1 p.1.2
  exact ⟨d, Subtype.ext ((coe_unop_invertBorel hqq hqq' _).trans (congrArg unop hd))⟩

/-- The isomorphism `S ∘ ι` of the Borel algebras at `q` and `q' = q⁻¹`. -/
noncomputable def antipodeTwist (hqq : q * q' = 1) (hqq' : q' * q = 1)
    (S : borel C q' ≃ₐ[ℂ] (borel C q')ᵐᵒᵖ) : borel C q ≃ₐ[ℂ] borel C q' :=
  (invertBorel hqq hqq').trans ((AlgEquiv.op S).trans (AlgEquiv.opOp ℂ (borel C q')).symm)

/-- The values of `antipodeTwist`. -/
theorem antipodeTwist_apply (hqq : q * q' = 1) (hqq' : q' * q = 1)
    (S : borel C q' ≃ₐ[ℂ] (borel C q')ᵐᵒᵖ) (b : borel C q) :
    antipodeTwist hqq hqq' S b = unop (S (unop (invertBorel hqq hqq' b))) :=
  rfl

omit [DecidableEq I] in
/-- Root weights at `q⁻¹` are the inverse ones. -/
theorem rootWeight_eq_inv (hqq : q * q' = 1) (β : I → ℤ) :
    rootWeight C q' β = (rootWeight C q β)⁻¹ := by
  ext j
  simp [rootWeight_apply, qPow_eq_inv C hqq]

end Borel

namespace Prefundamental

open Borel

/-- The representation at `q` on the linear dual of a module at `q'`, through `ι`. -/
noncomputable def dualRep (hqq : q * q' = 1) (hqq' : q' * q = 1) (L : Type*) [AddCommGroup L]
    [Module ℂ L] [Module (borel C q') L] [IsScalarTower ℂ (borel C q') L] :
    borel C q →ₐ[ℂ] End ℂ (Dual ℂ L) :=
  AlgHom.ofLinearMap
    { toFun := fun b => (Algebra.lsmul ℂ ℂ L (unop (invertBorel hqq hqq' b))).dualMap
      map_add' := fun a b => by
        ext f x
        simp
      map_smul' := fun c b => by
        ext f x
        simp }
    (by ext f x; simp)
    fun a b => by
      ext f x
      simp

/-- The values of `dualRep`. -/
@[simp]
theorem dualRep_apply (hqq : q * q' = 1) (hqq' : q' * q = 1) (L : Type*) [AddCommGroup L]
    [Module ℂ L] [Module (borel C q') L] [IsScalarTower ℂ (borel C q') L] (b : borel C q)
    (f : Dual ℂ L) (x : L) :
    dualRep hqq hqq' L b f x = f (unop (invertBorel hqq hqq' b) • x) :=
  rfl

variable {S : borel C q' ≃ₐ[ℂ] (borel C q')ᵐᵒᵖ}
  (hSk : ∀ s i, S (QuantumAffine.Borel.k C q' s i) = op (QuantumAffine.Borel.k C q' (-s) i))
  (hSe : ∀ i, S (QuantumAffine.Borel.e C q' i) =
    op (-(QuantumAffine.Borel.k C q' (-1) i * QuantumAffine.Borel.e C q' i)))
  (hS0 : ∀ p, S (eNought C q' p) =
    op (-(QuantumAffine.Borel.kZero C q' (-1) * eNought C q' p)))
include hSk

/-- The weight spaces of the pullback along `S ∘ ι` are the ones of the inverse weights. -/
theorem weightSpace_antipodeTwist (hqq : q * q' = 1) (hqq' : q' * q = 1) {L : Type*}
    [AddCommGroup L] [Module ℂ L] [Module (borel C q') L] [IsScalarTower ℂ (borel C q') L]
    {N : Type*} [AddCommGroup N] [Module ℂ N] [Module (borel C q) N]
    [IsScalarTower ℂ (borel C q) N] (e : L ≃ₗ[ℂ] N)
    (he : ∀ b x, b • e x = e (antipodeTwist hqq hqq' S b • x)) (ω : I → ℂˣ) :
    QuantumAffine.Borel.weightSpace C q N ω =
      (QuantumAffine.Borel.weightSpace C q' L ω⁻¹).map e.toLinearMap := by
  refine Submodule.ext fun y => ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  have hmap : e x ∈ (QuantumAffine.Borel.weightSpace C q' L ω⁻¹).map e.toLinearMap ↔
      x ∈ QuantumAffine.Borel.weightSpace C q' L ω⁻¹ := by simp
  rw [hmap, GarsideBaxter.Borel.mem_weightSpace_iff, GarsideBaxter.Borel.mem_weightSpace_iff]
  refine forall_congr' fun i => ?_
  rw [he, antipodeTwist_apply, unop_invertBorel_k, hSk, unop_op, ← map_smul, e.injective.eq_iff,
    Pi.inv_apply]
  constructor <;> intro h
  · conv_lhs => rw [show x = ((ω i)⁻¹ : ℂˣ).1 • ((ω i : ℂ) • x) by simp [smul_smul]]
    rw [← h, smul_comm, ← mul_smul, borel_k_mul_k_neg, one_smul]
  · have h' := congrArg (QuantumAffine.Borel.k C q' (-1) i • ·) h
    simp only [← mul_smul] at h'
    rw [show QuantumAffine.Borel.k C q' (-1) i * QuantumAffine.Borel.k C q' 1 i = 1 by
      simpa using borel_k_mul_k_neg (C := C) (q := q') (-1) i, one_smul, smul_comm] at h'
    conv_rhs => rw [h', smul_smul, Units.mul_inv, one_smul]

include hSe hS0

/-- The highest series of a module pulled back along `S ∘ ι` is inverse to the original one. -/
theorem mul_eq_one_of_antipodeTwist (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hqq : q * q' = 1) (hqq' : q' * q = 1)
    {Δ : borel C q →ₐ[ℂ] TensorProduct ℂ (borel C q) (borel C q)}
    (hΔ : ∀ a, Δ (generatorMap C q a) = comulGen C q a) {L : Type*}
    [AddCommGroup L] [Module ℂ L] [Module (borel C q') L] [IsScalarTower ℂ (borel C q') L]
    {N : Type*} [AddCommGroup N] [Module ℂ N] [Module (borel C q) N]
    [IsScalarTower ℂ (borel C q) N] (e : L ≃ₗ[ℂ] N)
    (he : ∀ b x, b • e x = e (antipodeTwist hqq hqq' S b • x)) {a : I → ℂˣ} {v : L}
    (hv0 : v ≠ 0) (hv : e v ∈ QuantumAffine.Borel.weightSpace C q N a)
    (hbelow : ∀ b, QuantumAffine.Borel.weightSpace C q N b ≠ ⊥ → Below C q b a) (i : I)
    {c d : PowerSeries ℂ} (hc : ∀ n, phiPlus C q N i n (e v) = PowerSeries.coeff n c • e v)
    (hd : ∀ n, phiPlus C q' L i n v = PowerSeries.coeff n d • v) : c * d = 1 := by
  obtain ⟨g₀, hg₀⟩ := Module.Projective.exists_dual_ne_zero ℂ hv0
  set g : Dual ℂ L := (g₀ v)⁻¹ • g₀
  have hg : g v = 1 := by simp [g, hg₀]
  let ρ : borel C q →ₐ[ℂ] End ℂ (Dual ℂ L) := dualRep hqq hqq' L
  let of' : Dual ℂ L ≃ₗ[ℂ] RepModule ρ := RepModule.of ρ
  let P : N →ₗ[ℂ] RepModule ρ →ₗ[ℂ] ℂ :=
    LinearMap.compl₂ ((Dual.eval ℂ L).comp e.symm.toLinearMap) of'.symm.toLinearMap
  have hP : ∀ x f, P (e x) (of' f) = f x := fun x f => by
    simp only [P, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Dual.eval_apply]
  have hsmul : ∀ b f x, P (e x) (b • of' f) = f (unop (invertBorel hqq hqq' b) • x) :=
    fun b f x => (congrArg (P (e x)) (RepModule.smul_of ρ b f)).trans
      ((hP x (ρ b f)).trans (dualRep_apply hqq hqq' L b f x))
  have hkey : ∀ (x : L) (f : Dual ℂ L) (k k' m : borel C q'), k * k' = 1 →
      f (k • -(k' * m) • x) + f (m • x) = 0 := fun x f k k' m h => by
    rw [← mul_smul, mul_neg, ← mul_assoc, h, one_mul, neg_smul, map_neg, neg_add_cancel]
  refine mul_eq_one_of_pairing hC hind hq hΔ P (fun s j y z => ?_) (fun j y z => ?_)
    (fun p y z => ?_) hv hbelow (g := of' g) ((hP v g).trans hg) i hc fun n => ?_
  · obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨f, rfl⟩ := of'.surjective z
    rw [he, hsmul, hP, antipodeTwist_apply, unop_invertBorel_k, hSk, unop_op, ← mul_smul,
      borel_k_mul_k_neg, one_smul]
  · obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨f, rfl⟩ := of'.surjective z
    rw [he, hsmul, hsmul, antipodeTwist_apply, unop_invertBorel_e, hSe, unop_op,
      unop_invertBorel_k]
    exact hkey x f _ _ _ (borel_k_mul_k_neg 1 j)
  · obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨f, rfl⟩ := of'.surjective z
    obtain ⟨r, hr⟩ := exists_unop_invertBorel_eNought hqq hqq' p
    rw [he, hsmul, hsmul, antipodeTwist_apply, hr, map_smul S r, hS0, unop_smul, unop_op, smul_neg,
      ← mul_smul_comm, unop_invertBorel_kZero]
    exact hkey x f _ _ _ kZero_mul_kZero_neg
  · have hφ := phi_mem_borel hC hind hq i n
    have hφ' : toLoop C q' (phi C q' 1 i n) ∈ borel C q' :=
      phi_mem_borel hC hind (by rwa [eq_inv_of_mul_eq_one_right hqq, isOfFinOrder_inv_iff]) i n
    have hu : unop (invertBorel hqq hqq' (⟨_, hφ⟩ : borel C q)) = ⟨_, hφ'⟩ :=
      Subtype.ext ((coe_unop_invertBorel hqq hqq' _).trans
        (congrArg unop (invertLoop_phi hqq 1 i n)))
    rw [phiPlus, act_apply hφ, hsmul, hu, ← act_apply hφ']
    exact (congrArg g (hd n)).trans (by rw [map_smul, hg, smul_eq_mul, mul_one])

/-- **Duality**: the pullback of a simple module of highest ℓ-weight `Ψ'` at `q' = q⁻¹` along
`S ∘ ι` is a simple module of highest ℓ-weight `Ψ'⁻¹` at `q` with the inverse weights. -/
theorem exists_inverse_lWeight (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hqq : q * q' = 1)
    {Δ : borel C q →ₐ[ℂ] TensorProduct ℂ (borel C q) (borel C q)}
    (hΔ : ∀ a, Δ (generatorMap C q a) = comulGen C q a) {Ψ' : I → PowerSeries ℂ}
    (L : ModuleCat.{0} (borel C q'))
    (hL : QuantumAffine.Borel.IsSimpleOfLWeight C q' L Ψ') :
    ∃ (N : ModuleCat.{0} (borel C q)) (e : L ≃ₗ[ℂ] N) (Ψ : I → PowerSeries ℂ),
      (∀ b x, b • e x = e (antipodeTwist hqq ((mul_comm q' q).trans hqq) S b • x)) ∧
      QuantumAffine.Borel.IsSimpleOfLWeight C q N Ψ ∧ (∀ i, Ψ i * Ψ' i = 1) ∧
      (∀ ω, Module.finrank ℂ (QuantumAffine.Borel.weightSpace C q N ω) =
        Module.finrank ℂ (QuantumAffine.Borel.weightSpace C q' L ω⁻¹)) ∧
      (QuantumAffine.Borel.IsCategoryO C q' L → QuantumAffine.Borel.IsCategoryO C q N) := by
  classical
  have hqq' : q' * q = 1 := (mul_comm q' q).trans hqq
  have hq' : ¬ IsOfFinOrder q' := by
    rw [eq_inv_of_mul_eq_one_right hqq, isOfFinOrder_inv_iff]
    exact hq
  set β := antipodeTwist hqq hqq' S
  let τ : borel C q →ₐ[ℂ] End ℂ L := (Algebra.lsmul ℂ ℂ L).comp β.toAlgHom
  set N := RepModule.cat τ
  set e : L ≃ₗ[ℂ] N := RepModule.toCat τ
  have he : ∀ b x, b • e x = e (β b • x) := fun b x => RepModule.smul_toCat τ b x
  have hws := weightSpace_antipodeTwist hSk hqq hqq' e he
  obtain ⟨hsimp, hhigh⟩ := hL
  have := IsSimpleModule.nontrivial (borel C q') L
  obtain ⟨ω, v, hv0, -, -, hvω, hvx, hvφ, htop⟩ := exists_highestVector hC hind hq' hhigh
  -- the pullback is simple
  have hspan : ∀ y : N, y ≠ 0 → Submodule.span (borel C q) {y} = ⊤ := by
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨w, rfl⟩ := e.surjective z
    have hxs : Submodule.span (borel C q') {x} = ⊤ :=
      IsSimpleModule.span_singleton_eq_top _ fun h => hy (by rw [h, map_zero])
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
      (hxs.symm ▸ Submodule.mem_top : w ∈ Submodule.span (borel C q') {x})
    exact Submodule.mem_span_singleton.2 ⟨β.symm b, by rw [he, β.apply_symm_apply, hb]⟩
  have hev0 : e v ≠ 0 := fun h => hv0 ((LinearEquiv.map_eq_zero_iff e).1 h)
  have hNsimple : IsSimpleModule (borel C q) N := by
    have : Nontrivial N := ⟨⟨_, _, hev0⟩⟩
    refine { eq_bot_or_eq_top := fun P => ?_ }
    refine (eq_or_ne P ⊥).imp_right fun hP => ?_
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    rw [eq_top_iff, ← hspan y hy0, Submodule.span_singleton_le_iff_mem]
    exact hy
  -- the top line
  have hvN : e v ∈ QuantumAffine.Borel.weightSpace C q N ω⁻¹ := by
    rw [hws, inv_inv]
    exact ⟨v, hvω, rfl⟩
  have hline : QuantumAffine.Borel.weightSpace C q N ω⁻¹ = ℂ ∙ e v := by
    rw [hws, inv_inv, weightSpace_top_eq_span hC hq' hvω htop, Submodule.map_span,
      Set.image_singleton]
    rfl
  have hbelow : ∀ b, QuantumAffine.Borel.weightSpace C q N b ≠ ⊥ → Below C q b ω⁻¹ := by
    intro b hb
    rw [hws] at hb
    obtain ⟨m, hm⟩ := below_of_weightSpace_ne_bot hvω htop
      fun h => hb (by rw [h, Submodule.map_bot])
    refine ⟨m, ?_⟩
    rw [hm, rootWeight_eq_inv hqq, mul_inv, inv_inv, inv_inv]
  have hφ : ∀ (i : I) (n : ℕ), toLoop C q (phi C q 1 i n) ∈ borel C q :=
    fun i n => phi_mem_borel hC hind hq i n
  have hscalar : ∀ i (n : ℕ), ∃ c : ℂ, c • e v = phiPlus C q N i n (e v) := fun i n =>
    Submodule.mem_span_singleton.1
      (hline ▸ QChar.phiPlus_mem_weightSpace hφ (i, n) hvN)
  choose c hc using hscalar
  refine ⟨N, e, fun i => PowerSeries.mk (c i), he,
    ⟨hNsimple, isHighestLWeight_of_generator hev0 (hspan _ hev0) (fun i => ?_)
      fun i n => ⟨hφ i n, ?_⟩⟩, fun i => ?_, fun ν => ?_, fun hO => ?_⟩
  · rw [he, antipodeTwist_apply, unop_invertBorel_e, hSe, unop_op, neg_smul, mul_smul,
      ← xPlus_zero_apply, show xPlus C q' L i 0 v = 0 from hvx i 0, smul_zero, neg_zero, map_zero]
  · rw [PowerSeries.coeff_mk, hc, phiPlus, act_apply (hφ i n)]
  · exact mul_eq_one_of_antipodeTwist hSk hSe hS0 hC hind hq hqq hqq' hΔ e he hv0 hvN hbelow i
      (fun n => by rw [PowerSeries.coeff_mk, hc]) fun n => hvφ i n
  · rw [hws]
    exact (e.submoduleMap _).finrank_eq.symm
  · obtain ⟨h1, h2, T, hT⟩ := hO
    refine ⟨?_, fun ν => ?_, T.image fun t => t⁻¹, fun ν hν => ?_⟩
    · simp only [hws, ← Submodule.map_iSup]
      rw [show (⨆ ν : I → ℂˣ, QuantumAffine.Borel.weightSpace C q' L ν⁻¹) =
        ⨆ ν, QuantumAffine.Borel.weightSpace C q' L ν from (Equiv.inv (I → ℂˣ)).iSup_comp, h1,
        Submodule.map_top, LinearEquiv.range]
    · rw [hws]
      have := h2 ν⁻¹
      exact Module.Finite.map _ _
    · rw [hws] at hν
      obtain ⟨t, ht, n, hn⟩ := hT ν⁻¹ fun h => hν (by rw [h, Submodule.map_bot])
      refine ⟨t⁻¹, Finset.mem_image_of_mem _ ht, n, ?_⟩
      rw [Finset.prod_inv_distrib, ← rootWeight_natCast] at hn ⊢
      rw [← inv_inv ν, hn, rootWeight_eq_inv hqq, mul_inv, inv_inv]

omit hSk hSe hS0

/-- The simple module `L^-_{i,a}` at `q' = q⁻¹` gives `L^+_{i,a}` at `q`, with the inverse
weights. -/
theorem exists_prefundamental_pos (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hqq : q * q' = 1) (i : I) (a : ℂˣ)
    (L : ModuleCat.{0} (borel C q'))
    (hL : QuantumAffine.Borel.IsSimpleOfLWeight C q' L
      (QuantumAffine.Borel.prefundamentalLWeight i a (-1))) :
    ∃ N : ModuleCat.{0} (borel C q),
      QuantumAffine.Borel.IsSimpleOfLWeight C q N
          (QuantumAffine.Borel.prefundamentalLWeight i a 1) ∧
      (∀ ω, Module.finrank ℂ (QuantumAffine.Borel.weightSpace C q N ω) =
        Module.finrank ℂ (QuantumAffine.Borel.weightSpace C q' L ω⁻¹)) ∧
      (QuantumAffine.Borel.IsCategoryO C q' L → QuantumAffine.Borel.IsCategoryO C q N) := by
  obtain ⟨Δ, hΔ⟩ := exists_coproduct hC hind hq
  obtain ⟨S, hSk, hSe, hS0⟩ := exists_borelAntipode hC hind (q := q')
    (by rwa [eq_inv_of_mul_eq_one_right hqq, isOfFinOrder_inv_iff])
  obtain ⟨N, -, Ψ, -, hN, hΨ, hdim, hO⟩ :=
    exists_inverse_lWeight hSk hSe hS0 hC hind hq hqq hΔ L hL
  have h : Ψ = QuantumAffine.Borel.prefundamentalLWeight i a 1 :=
    left_inv_eq_right_inv (funext hΨ)
      ((mul_comm _ _).trans (Baxter.prefundamentalLWeight_mul_neg i a))
  exact ⟨N, h ▸ hN, hdim, hO⟩

end Prefundamental

end GarsideBaxter
