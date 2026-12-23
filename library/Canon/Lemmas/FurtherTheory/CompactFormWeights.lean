/-
Differentials and highest weights of the representations of matrix groups.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.Height
import Canon.Lemmas.Lie.HighestWeightCharacter.WeightSpace
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Canon.Lemmas.Lie.MatrixGroup.ConnectedGenerated
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Differentials and highest weights of representations of matrix groups

A continuous homomorphism of a closed matrix group has a differential: the Lie algebra of its
graph, which is a closed group in the product of the two algebras, is the graph of a real linear
map that takes commutators to commutators.  A finite-dimensional representation of a semisimple
Lie algebra has a vector of weight killed by the positive root spaces.

## Main results

* `FurtherTheory.exists_differential`
* `FurtherTheory.exists_highest_vector`
* `FurtherTheory.forall_of_generated`
-/

noncomputable section

open Filter NormedSpace Set
open scoped Topology

namespace FurtherTheory

section Differential

variable {𝔸 𝔹 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹] {G : Submonoid 𝔸}

/-- **The differential of a continuous homomorphism.**  A continuous homomorphism of a closed
group of units has a real linear differential that takes commutators to commutators. -/
theorem exists_differential (hcl : IsClosed (G : Set 𝔸)) (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1)
    (π : G →* 𝔹) (hπ : Continuous π) :
    ∃ ψ : 𝔸 →ₗ[ℝ] 𝔹,
      (∀ X (hX : X ∈ Gauge.lieAlgebra G) (t : ℝ),
        π ⟨exp (t • X), hX t⟩ = exp (t • ψ X)) ∧
      ∀ X ∈ Gauge.lieAlgebra G, ∀ Y ∈ Gauge.lieAlgebra G,
        ψ (X * Y - Y * X) = ψ X * ψ Y - ψ Y * ψ X := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have : CompleteSpace 𝔹 := FiniteDimensional.complete ℝ 𝔹
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔹 := .restrictScalars ℚ ℝ 𝔹
  let +nondep : NormedAlgebra ℚ (𝔸 × 𝔹) := .restrictScalars ℚ ℝ _
  -- the graph of `π`
  let Γ : Submonoid (𝔸 × 𝔹) :=
    { carrier := {p | ∃ h : p.1 ∈ G, π ⟨p.1, h⟩ = p.2}
      one_mem' := ⟨one_mem G, map_one π⟩
      mul_mem' := fun {p q} hp hq => ⟨mul_mem hp.1 hq.1, by
        rw [Prod.snd_mul, ← hp.2, ← hq.2, ← map_mul]; rfl⟩ }
  have hmemΓ : ∀ g : G, ((g : 𝔸), π g) ∈ Γ := fun g => ⟨g.2, rfl⟩
  have hΓcl : IsClosed (Γ : Set (𝔸 × 𝔹)) := by
    refine isSeqClosed_iff_isClosed.1 fun x p hx hlim => ?_
    have h1 := (continuous_fst.tendsto p).comp hlim
    have hp : p.1 ∈ G := hcl.mem_of_tendsto h1 (Eventually.of_forall fun j => (hx j).1)
    have h2 : Tendsto (fun j => (⟨(x j).1, (hx j).1⟩ : G)) atTop (𝓝 ⟨p.1, hp⟩) :=
      tendsto_subtype_rng.2 h1
    exact ⟨hp, tendsto_nhds_unique (((hπ.tendsto _).comp h2).congr fun j => (hx j).2)
      ((continuous_snd.tendsto p).comp hlim)⟩
  have hΓinv : ∀ p ∈ Γ, ∃ q ∈ Γ, p * q = 1 := by
    rintro ⟨a, c⟩ ⟨ha, hc⟩
    obtain ⟨i, hi, hai⟩ := hinv a ha
    refine ⟨(i, π ⟨i, hi⟩), hmemΓ ⟨i, hi⟩, Prod.ext hai ?_⟩
    show c * π ⟨i, hi⟩ = 1
    rw [← show π ⟨a, ha⟩ = c from hc, ← map_mul,
      show (⟨a, ha⟩ : G) * ⟨i, hi⟩ = 1 from Subtype.ext hai, map_one]
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
  obtain ⟨𝔥, h𝔥⟩ := Gauge.exists_submodule_lieAlgebra hΓcl
  have hfst : ∀ p ∈ 𝔥, p.1 ∈ 𝔤 ∧ ∀ (hp : p.1 ∈ Gauge.lieAlgebra G) (t : ℝ),
      π ⟨exp (t • p.1), hp t⟩ = exp (t • p.2) := by
    intro p hp
    have h : ∀ t : ℝ, ∃ hm : exp (t • p.1) ∈ G, π ⟨exp (t • p.1), hm⟩ = exp (t • p.2) := fun t => by
      obtain ⟨hm, he⟩ := (h𝔥 p).1 hp t
      simp only [Prod.fst_exp, Prod.snd_exp, Prod.smul_fst, Prod.smul_snd] at hm he
      exact ⟨hm, he⟩
    exact ⟨(h𝔤 _).2 fun t => (h t).1, fun _ t => (h t).2⟩
  have huniq : ∀ A B : 𝔹, (∀ t : ℝ, exp (t • A) = exp (t • B)) → A = B := fun A B h => by
    have hA := hasDerivAt_exp_smul_const A (0 : ℝ)
    rw [funext h] at hA
    simpa using hA.unique (hasDerivAt_exp_smul_const B (0 : ℝ))
  have hex : ∀ X ∈ 𝔤, ∃ A, (X, A) ∈ 𝔥 := by
    intro X hX
    obtain ⟨logG, -, -, hlogG, -, -⟩ := Gauge.exists_log hcl hinv 𝔤 h𝔤
    obtain ⟨logΓ, hmem, hlog1, -, hexp, hdiff⟩ := Gauge.exists_log hΓcl hΓinv 𝔥 h𝔥
    let γ : ℝ → G := fun t => ⟨exp (t • X), (h𝔤 X).1 hX t⟩
    have hγ : Continuous γ :=
      (exp_continuous.comp (continuous_id.smul continuous_const)).subtype_mk _
    have hγ0 : γ 0 = 1 := Subtype.ext (by simp [γ])
    have hlim : Tendsto (fun t => ((γ t : 𝔸), π (γ t))) (𝓝 0) (𝓝 (1 : 𝔸 × 𝔹)) :=
      ((continuous_subtype_val.comp hγ).prodMk (hπ.comp hγ)).tendsto' 0 1
        (by simp only [Function.comp_apply, hγ0, map_one]; rfl)
    have hl : Tendsto logΓ (𝓝 1) (𝓝 0) := hlog1 ▸ hdiff.self_of_nhds.continuousAt
    have hX0 : Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' 0 0 (by simp)
    have key : ∀ᶠ t : ℝ in 𝓝[≠] 0, (logΓ ((γ t : 𝔸), π (γ t))).1 = t • X ∧ t ≠ 0 := by
      refine Filter.Eventually.and ?_ self_mem_nhdsWithin
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      have hZ := ((continuous_fst.tendsto' (0 : 𝔸 × 𝔹) 0 rfl).comp (hl.comp hlim)).eventually hlogG
      filter_upwards [hlim.eventually hexp, hZ, hX0.eventually hlogG] with t ht hZt hXt
      have h1 : (exp (logΓ ((γ t : 𝔸), π (γ t)))).1 = exp (t • X) :=
        congrArg Prod.fst (ht (hmemΓ _))
      rw [Prod.fst_exp] at h1
      exact ((hZt (hfst _ (hmem _)).1).symm.trans (congrArg logG h1)).trans (hXt (𝔤.smul_mem t hX))
    obtain ⟨t, ht, ht0⟩ := key.exists
    refine ⟨t⁻¹ • (logΓ ((γ t : 𝔸), π (γ t))).2, ?_⟩
    convert 𝔥.smul_mem t⁻¹ (hmem ((γ t : 𝔸), π (γ t))) using 1
    refine Prod.ext ?_ rfl
    rw [Prod.smul_fst, ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  choose f hf using fun X : 𝔤 => hex X X.2
  have hval : ∀ (X : 𝔤) (A : 𝔹), ((X : 𝔸), A) ∈ 𝔥 → f X = A := fun X A hA =>
    huniq _ _ fun t => ((hfst _ (hf X)).2 ((h𝔤 _).1 X.2) t).symm.trans
      ((hfst _ hA).2 ((h𝔤 _).1 X.2) t)
  let f' : 𝔤 →ₗ[ℝ] 𝔹 :=
    { toFun := f
      map_add' := fun X Y => hval _ _ (𝔥.add_mem (hf X) (hf Y))
      map_smul' := fun c X => hval _ _ (𝔥.smul_mem c (hf X)) }
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend f'
  have hψ' : ∀ X : 𝔤, ψ X = f X := fun X => LinearMap.congr_fun hψ X
  refine ⟨ψ, fun X hX t => ?_, fun X hX Y hY => ?_⟩
  · rw [hψ' ⟨X, (h𝔤 X).2 hX⟩]
    exact (hfst _ (hf ⟨X, (h𝔤 X).2 hX⟩)).2 hX t
  · have hb := JonesRep.lieSet_bracket_mem hΓcl (fun _ ha _ hc => mul_mem ha hc)
      ((h𝔥 _).1 (hf ⟨X, (h𝔤 X).2 hX⟩)) ((h𝔥 _).1 (hf ⟨Y, (h𝔤 Y).2 hY⟩))
    have hb' := (h𝔥 _).2 hb
    have h1 : X * Y - Y * X ∈ 𝔤 := (hfst _ hb').1
    rw [hψ' ⟨X, (h𝔤 X).2 hX⟩, hψ' ⟨Y, (h𝔤 Y).2 hY⟩, hψ' ⟨_, h1⟩]
    exact hval ⟨_, h1⟩ _ hb'

end Differential

open LieModule Module LieAlgebra LieAlgebra.IsKilling

attribute [local instance 100] LieRing.ofAssociativeRing

section Highest

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {k : ℕ} {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ}

open formalCharacter UniversalEnvelopingAlgebra in
/-- A finite-dimensional representation on a non-zero space has a weight vector that every
positive root space kills. -/
theorem exists_highest_vector (b : (rootSystem H).Base) (hk : 0 < k)
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) :
    ∃ (μ : Dual ℂ H) (v : Fin k → ℂ), v ≠ 0 ∧
      (∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → ℂ), (ρ x).mulVec v = 0) ∧
      ∀ h : H, (ρ (h : L)).mulVec v = μ h • v := by
  let ψ : L →ₗ⁅ℂ⁆ Module.End ℂ (Fin k → ℂ) :=
    { Matrix.toLinAlgEquiv'.toLinearMap ∘ₗ ρ with
      map_lie' := fun {x y} => by
        change Matrix.toLinAlgEquiv' (ρ ⁅x, y⁆) = _
        rw [hρ, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
        rfl }
  let _ := LieRingModule.compLieHom (Fin k → ℂ) ψ
  have _ : LieModule ℂ L (Fin k → ℂ) := LieModule.compLieHom (R := ℂ) (Fin k → ℂ) ψ
  let _ : Module (UniversalEnvelopingAlgebra ℂ L) (Fin k → ℂ) :=
    Module.compHom _ (UniversalEnvelopingAlgebra.lift ℂ ψ).toRingHom
  have : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ L) (Fin k → ℂ) :=
    ⟨fun c u w => LinearMap.congr_fun (map_smul (UniversalEnvelopingAlgebra.lift ℂ ψ) c u) w⟩
  have hact : ∀ (x : L) (w : Fin k → ℂ), ι ℂ x • w = (ρ x).mulVec w := fun x w =>
    LinearMap.congr_fun (lift_ι_apply ℂ ψ x) w
  have : Nontrivial (Fin k → ℂ) :=
    ⟨⟨0, fun _ => 1, fun h => zero_ne_one (congrFun h ⟨0, hk⟩)⟩⟩
  -- the weights
  let S : Set (Dual ℂ H) := {ν | formalCharacter.weightSpace H (Fin k → ℂ) ν ≠ ⊥}
  have hS : S.Finite := finite_setOf_weightSpace_ne_bot
  obtain ⟨χ, hχ⟩ : ∃ χ : Dual ℂ H, χ ∈ S := by
    obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isNilpotent ℂ H (Fin k → ℂ)
    obtain ⟨w, hw⟩ := exists_ne (0 : LieModule.weightSpace (Fin k → ℂ) χ)
    refine ⟨χ, fun hbot => hw (Subtype.ext ((Submodule.eq_bot_iff _).1 hbot w.1 ?_))⟩
    exact formalCharacter.mem_weightSpace_iff.2 fun h =>
      (hact _ _).trans ((LieModule.mem_weightSpace _ _).1 w.2 h)
  obtain ⟨μ, hμ, hmax⟩ := hS.exists_maximalFor (fun ν => (ν (sumPosCoroot H b)).re) S ⟨χ, hχ⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  refine ⟨μ, v, hv0, fun α hα x hx => ?_, fun h => ?_⟩
  · rw [← hact]
    by_contra hne
    have hmem : μ + (rootSystem H).root α ∈ S := fun hbot =>
      hne ((Submodule.eq_bot_iff _).1 hbot _ (formalCharacter.ι_smul_mem_weightSpace hx hv))
    have hpos : 0 < b.height α := hα
    have hgt : (μ (sumPosCoroot H b)).re < ((μ + (rootSystem H).root α) (sumPosCoroot H b)).re := by
      rw [LinearMap.add_apply, root_apply_sum_coroot, Complex.add_re]
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.intCast_re, Complex.im_ofNat,
        Complex.intCast_im, mul_zero, sub_zero, lt_add_iff_pos_right]
      exact mul_pos two_pos (by exact_mod_cast hpos)
    exact (lt_irrefl _) (hgt.trans_le (hmax hmem hgt.le))
  · exact (hact _ v).symm.trans (formalCharacter.mem_weightSpace_iff.1 hv h)

end Highest

section Generated

open scoped Matrix.Norms.L2Operator

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- A relation with a representation that holds on the exponentials of the Lie algebra and is
multiplicative holds on the group that they generate. -/
theorem forall_of_generated (hgen : Submonoid.closure (exp '' Gauge.lieAlgebra G) = G)
    (hrange : LinearMap.range φ = Submodule.span ℂ (Gauge.lieAlgebra G)) {P : G → Prop}
    (h1 : P 1) (hmul : ∀ g h, P g → P h → P (g * h))
    (hexp : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G), P ⟨exp ((1 : ℝ) • φ x), hx 1⟩)
    (g : G) : P g := by
  obtain ⟨g, hg⟩ := g
  have hg' : g ∈ Submonoid.closure (exp '' Gauge.lieAlgebra G) := hgen.symm ▸ hg
  suffices ∀ a (ha : a ∈ Submonoid.closure (exp '' Gauge.lieAlgebra G)),
      ∀ haG : a ∈ G, P ⟨a, haG⟩ from this g hg' hg
  intro a ha
  induction ha using Submonoid.closure_induction with
  | mem a ha =>
    obtain ⟨X, hX, rfl⟩ := ha
    obtain ⟨x, rfl⟩ := (hrange ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
    intro haG
    simpa only [one_smul] using hexp x hX
  | one => exact fun _ => h1
  | mul a c ha hc iha ihc =>
    intro _
    exact hmul _ _ (iha (hgen ▸ ha)) (ihc (hgen ▸ hc))

end Generated

end FurtherTheory

end
