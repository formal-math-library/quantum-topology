/-
Algebras with five basis elements like the principal block: finite global dimension.
-/
import Canon.Lemmas.FloerLinks.Webster.MinusculeGlobalDimension
import Canon.Lemmas.FloerLinks.Webster.MinusculeRings
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The global dimension of a two-step quasi-hereditary algebra

An algebra over a field spanned by two orthogonal idempotents `e`, `f` with sum `1`, arrows
`a : e → f`, `b : f → e` and the loop `a b` at `f`, with `b a = 0`, has global dimension at
most two: a module killed by `e` is a sum of copies of the simple module at `f`, whose projective
cover has the kernel `A b ≅ A e`, and a module is an extension of such a module by a quotient of
copies of `A e` by such a module.

## Main results

* `KhovanovStudies.WebsterCapValue.TwoStep.hasFiniteGlobalDimension`
-/

universe u v

open CategoryTheory FloerLinks.Webster

noncomputable section

namespace KhovanovStudies.WebsterCapValue

/-- Two orthogonal idempotents with two arrows between them and one loop, as an algebra. -/
structure TwoStep (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A] where
  /-- The idempotent without a loop. -/
  e : A
  /-- The idempotent with the loop. -/
  f : A
  /-- The arrow from `e` to `f`. -/
  a : A
  /-- The arrow from `f` to `e`. -/
  b : A
  add_eq_one : e + f = 1
  e_e : e * e = e
  e_f : e * f = 0
  f_e : f * e = 0
  a_e : a * e = a
  f_a : f * a = a
  b_f : b * f = b
  e_b : e * b = b
  b_a : b * a = 0
  spans : ∀ x : A, ∃ α β γ δ ε : k, x = α • e + β • a + γ • b + δ • f + ε • (a * b)
  indep : ∀ α β : k, α • b + β • (a * b) = 0 → α = 0 ∧ β = 0

namespace TwoStep

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] (T : TwoStep k A)

/-- The idempotent with the loop is idempotent. -/
theorem f_f : T.f * T.f = T.f := by
  have h : T.f * (T.e + T.f) = T.f := by rw [T.add_eq_one, mul_one]
  rwa [mul_add, T.f_e, zero_add] at h

/-- An element acts on a module killed by `e` through its coefficient at `f`. -/
theorem smul_of_killed {V : Type u} [AddCommGroup V] [Module A V] [Module k V]
    [IsScalarTower k A V] (hV : ∀ v : V, T.e • v = 0) (α β γ δ ε : k) (v : V) :
    (α • T.e + β • T.a + γ • T.b + δ • T.f + ε • (T.a * T.b)) • v = δ • v := by
  have ha : ∀ w : V, T.a • w = 0 := fun w => by
    rw [← T.a_e, mul_smul, hV, smul_zero]
  have hb : ∀ w : V, T.b • w = 0 := fun w => by
    rw [← T.e_b, mul_smul, hV]
  have hf : T.f • v = v := by
    have h := congrArg (· • v) T.add_eq_one
    simpa [add_smul, hV] using h
  simp only [add_smul, smul_assoc, mul_smul, hV, ha, hb, hf, smul_zero, zero_add, add_zero]

/-- The left ideal `A e` is projective. -/
theorem projective_span {e : A} (he : e * e = e) : Module.Projective A (A ∙ e) :=
  Module.Projective.of_split (Submodule.subtype _)
    ((LinearMap.toSpanSingleton A A e).codRestrict (A ∙ e) fun x =>
      Submodule.mem_span_singleton.2 ⟨x, rfl⟩)
    (LinearMap.ext fun y => Subtype.ext (by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 y.2
      show (y : A) * e = y
      rw [← hc, smul_eq_mul, mul_assoc, he]))

/-- A projective module has projective dimension `< 1`. -/
theorem hasProjectiveDimensionLT_one (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Projective A M] : HasProjectiveDimensionLT (ModuleCat.of A M) 1 :=
  projective_iff_hasProjectiveDimensionLT_one.1
    ((IsProjective.iff_projective (R := A) M).1 inferInstance)

/-- Copies of a projective module form a projective module. -/
theorem projective_finsupp (ι : Type u) (P : Type u) [AddCommGroup P] [Module A P]
    [Module.Projective A P] : Module.Projective A (ι →₀ P) := by
  classical
  exact Module.Projective.of_equiv (finsuppLequivDFinsupp A (ι := ι) (M := P)).symm

include T in
/-- A module killed by `e` has projective dimension at most one. -/
theorem hasProjectiveDimensionLT_of_killed {V : Type u} [AddCommGroup V] [Module A V]
    (hV : ∀ v : V, T.e • v = 0) : HasProjectiveDimensionLT (ModuleCat.of A V) 2 := by
  classical
  let _ : Module k V := Module.compHom V (algebraMap k A)
  have : IsScalarTower k A V := ⟨fun r x v => by
    show (r • x) • v = algebraMap k A r • x • v
    rw [Algebra.smul_def, mul_smul]⟩
  let B := Module.Basis.ofVectorSpace k V
  let ι := Module.Basis.ofVectorSpaceIndex k V
  have hP : Module.Projective A (A ∙ T.f) := projective_span T.f_f
  let ev : (ι →₀ (A ∙ T.f)) →ₗ[A] V :=
    Finsupp.lsum ℕ fun i => (LinearMap.toSpanSingleton A V (B i)) ∘ₗ (A ∙ T.f).subtype
  have hev : ∀ z, ev z = z.sum fun i x => (x : A) • B i := fun z => rfl
  have hf : ∀ v : V, T.f • v = v := fun v => by
    have h := congrArg (· • v) T.add_eq_one
    simpa [add_smul, hV] using h
  have hsurj : Function.Surjective ev := fun v => by
    refine ⟨(B.repr v).mapRange (fun r : k => ⟨algebraMap k A r * T.f,
      Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩) (Subtype.ext (by simp)), ?_⟩
    rw [hev, Finsupp.sum_mapRange_index fun i => zero_smul A (B i)]
    conv_rhs => rw [← B.linearCombination_repr v, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun i _ => ?_
    show (algebraMap k A _ * T.f) • B i = _
    rw [mul_smul, hf, algebraMap_smul]
  let coef : A →ₗ[A] A := LinearMap.toSpanSingleton A A T.b
  let emb : (ι →₀ (A ∙ T.e)) →ₗ[A] (ι →₀ (A ∙ T.f)) :=
    Finsupp.mapRange.linearMap ((coef ∘ₗ (A ∙ T.e).subtype).codRestrict (A ∙ T.f) fun x =>
      Submodule.mem_span_singleton.2 ⟨(x : A) * T.b, by
        show (x : A) * T.b * T.f = (x : A) * T.b
        rw [mul_assoc, T.b_f]⟩)
  have hembi : ∀ (z : ι →₀ (A ∙ T.e)) (i : ι), ((emb z i : A ∙ T.f) : A) = (z i : A) * T.b :=
    fun z i => rfl
  have hform : ∀ x : A ∙ T.e, ∃ α β : k, (x : A) = α • T.e + β • T.a := fun x => by
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 x.2
    obtain ⟨α, β, γ, δ, ε, rfl⟩ := T.spans y
    refine ⟨α, β, ?_⟩
    rw [← hy, smul_eq_mul]
    simp only [add_mul, smul_mul_assoc, T.e_e, T.a_e, mul_assoc, T.f_e,
      show T.b * T.e = 0 by rw [← T.b_f, mul_assoc, T.f_e, mul_zero], mul_zero, smul_zero,
      add_zero]
  have hinj : Function.Injective emb := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun z hz => Finsupp.ext fun i => ?_)
    obtain ⟨α, β, hx⟩ := hform (z i)
    have h : (z i : A) * T.b = 0 := by
      rw [← hembi z i, hz]
      rfl
    rw [hx, add_mul, smul_mul_assoc, smul_mul_assoc, T.e_b] at h
    obtain ⟨rfl, rfl⟩ := T.indep α β h
    refine Subtype.ext ?_
    rw [hx, zero_smul, zero_smul, add_zero]
    rfl
  have hker : LinearMap.ker ev = LinearMap.range emb := by
    refine le_antisymm (fun z hz => ?_) ?_
    · have hcoef : ∀ x : A ∙ T.f, ∃ γ δ ε : k,
          (x : A) = γ • T.b + δ • T.f + ε • (T.a * T.b) := fun x => by
        obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 x.2
        obtain ⟨α, β, γ, δ, ε, rfl⟩ := T.spans y
        refine ⟨γ, δ, ε, ?_⟩
        rw [← hy, smul_eq_mul]
        simp only [add_mul, smul_mul_assoc, T.e_f, T.b_f, T.f_f, mul_assoc,
          show T.a * T.f = 0 by rw [← T.a_e, mul_assoc, T.e_f, mul_zero], smul_zero, zero_add]
      choose γ δ ε hx using fun i => hcoef (z i)
      have hsum : ∀ i, (z i : A) • B i = δ i • B i := fun i => by
        rw [hx, ← T.smul_of_killed hV 0 0 (γ i) (δ i) (ε i) (B i), zero_smul, zero_smul,
          zero_add, zero_add]
      have hδ : ∀ i ∈ z.support, δ i = 0 := fun i hi => by
        have h0 : ∑ j ∈ z.support, δ j • B j = 0 := by
          rw [← LinearMap.mem_ker.1 hz, hev, Finsupp.sum]
          exact Finset.sum_congr rfl fun j _ => (hsum j).symm
        exact linearIndependent_iff'.1 B.linearIndependent _ _ h0 i hi
      refine ⟨Finsupp.onFinset z.support (fun i => if i ∈ z.support then
          (⟨(γ i • (1 : A) + ε i • T.a) * T.e, Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩ : A ∙ T.e)
          else 0) (fun i hi => by_contra fun h => hi (if_neg h)),
        Finsupp.ext fun i => Subtype.ext ?_⟩
      rw [hembi, Finsupp.onFinset_apply]
      split_ifs with h
      · show (γ i • (1 : A) + ε i • T.a) * T.e * T.b = _
        rw [hx, hδ i h, zero_smul, add_zero, mul_assoc, T.e_b, add_mul, smul_mul_assoc,
          smul_mul_assoc, one_mul]
      · rw [Finsupp.notMem_support_iff.1 h]
        exact zero_mul _
    · rintro _ ⟨z, rfl⟩
      refine LinearMap.mem_ker.2 ((hev _).trans (Finset.sum_eq_zero fun i _ => ?_))
      show (((emb z) i : A ∙ T.f) : A) • B i = 0
      rw [hembi, mul_smul, show T.b • B i = 0 by rw [← T.e_b, mul_smul, hV], smul_zero]
  have hPe : Module.Projective A (A ∙ T.e) := projective_span T.e_e
  have := projective_finsupp (A := A) ι (A ∙ T.e)
  have := projective_finsupp (A := A) ι (A ∙ T.f)
  have hK : Module.Projective A (LinearMap.ker ev) := by
    rw [hker]
    exact Module.Projective.of_equiv (LinearEquiv.ofInjective emb hinj)
  have := hasProjectiveDimensionLT_one (A := A) (ι →₀ (A ∙ T.f))
  exact hasProjectiveDimensionLT_of_surjective ev hsurj 1 (hasProjectiveDimensionLT_one _)
    (hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num))

include T in
/-- **The algebra has finite global dimension.** -/
theorem hasFiniteGlobalDimension : HasFiniteGlobalDimension A := by
  classical
  refine ⟨2, fun M _ _ _ => ?_⟩
  let _ : Module k M := Module.compHom M (algebraMap k A)
  have : IsScalarTower k A M := ⟨fun r x v => by
    show (r • x) • v = algebraMap k A r • x • v
    rw [Algebra.smul_def, mul_smul]⟩
  let W : Submodule k M :=
    { carrier := {m | T.e • m = m}
      add_mem' := fun {x y} hx hy => (smul_add T.e x y).trans (congrArg₂ (· + ·) hx hy)
      zero_mem' := smul_zero _
      smul_mem' := fun r m hm => (smul_comm T.e r m).trans (congrArg (r • ·) hm) }
  let B := Module.Basis.ofVectorSpace k W
  let ι := Module.Basis.ofVectorSpaceIndex k W
  have hPe : Module.Projective A (A ∙ T.e) := projective_span T.e_e
  let g : (ι →₀ (A ∙ T.e)) →ₗ[A] M :=
    Finsupp.lsum ℕ fun i => (LinearMap.toSpanSingleton A M (B i : M)) ∘ₗ (A ∙ T.e).subtype
  have hg : ∀ z, g z = z.sum fun i x => (x : A) • (B i : M) := fun z => rfl
  have hker : ∀ z : LinearMap.ker g, T.e • z = 0 := fun z => by
    have hcoef : ∀ i, ∃ α : k, T.e * ((z : ι →₀ (A ∙ T.e)) i : A) = α • T.e := fun i => by
      obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 ((z : ι →₀ (A ∙ T.e)) i).2
      obtain ⟨α, β, γ, δ, ε, rfl⟩ := T.spans y
      refine ⟨α, ?_⟩
      rw [← hy, smul_eq_mul]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, T.e_e, T.a_e, T.f_e,
        mul_assoc, show T.b * T.e = 0 by rw [← T.b_f, mul_assoc, T.f_e, mul_zero],
        show T.e * T.a = 0 by rw [← T.f_a, ← mul_assoc, T.e_f, zero_mul], mul_zero, smul_zero,
        add_zero]
    choose α hα using hcoef
    have hsum : ∑ i ∈ (z : ι →₀ (A ∙ T.e)).support, α i • B i = 0 := by
      refine Subtype.ext ?_
      rw [Submodule.coe_sum, Submodule.coe_zero]
      refine Eq.trans ?_ ((congrArg (T.e • ·) (LinearMap.mem_ker.1 z.2)).trans (smul_zero _))
      show _ = T.e • g z
      rw [hg, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, hα, smul_assoc, show T.e • (B i : M) = (B i : M) from (B i).2]
      rfl
    refine Subtype.ext (Finsupp.ext fun i => Subtype.ext ?_)
    show T.e * ((z : ι →₀ (A ∙ T.e)) i : A) = 0
    rw [hα]
    by_cases hi : i ∈ (z : ι →₀ (A ∙ T.e)).support
    · rw [linearIndependent_iff'.1 B.linearIndependent _ _ hsum i hi, zero_smul]
    · rw [← hα, Finsupp.notMem_support_iff.1 hi]
      exact mul_zero _
  have := projective_finsupp (A := A) ι (A ∙ T.e)
  have hfix : ∀ m : M, T.e • m ∈ LinearMap.range g := fun m => by
    let w : W := ⟨T.e • m, show T.e • T.e • m = T.e • m by rw [smul_smul, T.e_e]⟩
    refine ⟨(B.repr w).mapRange (fun r : k => ⟨algebraMap k A r * T.e,
      Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩) (Subtype.ext (by simp)), ?_⟩
    rw [hg, Finsupp.sum_mapRange_index fun i => zero_smul A (B i : M)]
    have hw : T.e • m = ∑ i ∈ (B.repr w).support, B.repr w i • (B i : M) := by
      refine (congrArg Subtype.val (B.linearCombination_repr w).symm).trans ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
      rfl
    rw [hw, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (algebraMap k A _ * T.e) • (B i : M) = _
    rw [mul_smul, show T.e • (B i : M) = (B i : M) from (B i).2, algebraMap_smul]
  refine hasProjectiveDimensionLT_of_submodule (LinearMap.range g) 3 ?_ ?_
  · refine hasProjectiveDimensionLT_of_surjective g.rangeRestrict g.surjective_rangeRestrict 2 ?_ ?_
    · rw [LinearMap.ker_rangeRestrict]
      exact T.hasProjectiveDimensionLT_of_killed hker
    · have := hasProjectiveDimensionLT_one (A := A) (ι →₀ (A ∙ T.e))
      exact hasProjectiveDimensionLT_of_ge _ 1 3 (by norm_num)
  · refine @hasProjectiveDimensionLT_of_ge _ _ _ _ 2 3 (by norm_num)
      (T.hasProjectiveDimensionLT_of_killed fun v => ?_)
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ v
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 (hfix m)

end TwoStep

end KhovanovStudies.WebsterCapValue
