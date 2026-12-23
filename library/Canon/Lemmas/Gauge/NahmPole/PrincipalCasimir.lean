/-
The Casimir of a principal triple in the Lie algebra of a compact simple matrix group.
-/
import Canon.Gauge.PrincipalTriple
import Canon.Lemmas.Analysis.NahmPole.CasimirPrincipal
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Casimir of a principal triple

The Lie algebra of a compact simple group of unitary matrices is a real subspace of skew-Hermitian
matrices, closed under the commutator, without centre, and with the invariant inner product
`re tr (Xᴴ Y)`.  Its complex span consists of the `p + i q`, so the centraliser of `a + i b` there
is a kernel on pairs, and a principal triple has `t₁ + i t₂` with the least such kernel.  So the
Casimir of the triple on the Lie algebra is at least two.

## Main results

* `Gauge.eq_zero_of_commute_lieAlgebra`: the Lie algebra has no centre.
* `Gauge.two_mul_re_trace_le_casimir`: the Casimir of a principal triple is at least two.
-/

open Module Matrix
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace Gauge

section Core

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The operator `f + i g` on the pairs that stand for `p + i q`. -/
def pairOperator (f g : V →ₗ[ℝ] V) : Module.End ℝ (V × V) :=
  (f ∘ₗ LinearMap.fst ℝ V V - g ∘ₗ LinearMap.snd ℝ V V).prod
    (f ∘ₗ LinearMap.snd ℝ V V + g ∘ₗ LinearMap.fst ℝ V V)

/-- The Casimir bound for an inner product given by its values alone. -/
theorem two_mul_core_le_casimir [FiniteDimensional ℝ V] (core : InnerProductSpace.Core ℝ V)
    {β : V →ₗ[ℝ] V →ₗ[ℝ] V} (hskew : ∀ x p q, core.inner (β x p) q = -core.inner p (β x q))
    (hjac : ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z))
    (hcentre : ∀ z, (∀ y, β z y = 0) → z = 0) {t : Fin 3 → V}
    (hb : β (t 0) * β (t 1) - β (t 1) * β (t 0) = β (t 2) ∧
      β (t 1) * β (t 2) - β (t 2) * β (t 1) = β (t 0) ∧
      β (t 2) * β (t 0) - β (t 0) * β (t 2) = β (t 1))
    (hprinc : ∀ y, finrank ℝ (LinearMap.ker (pairOperator (β (t 0)) (β (t 1)))) ≤
      2 * finrank ℝ (LinearMap.ker (β y))) (p : V) :
    2 * core.inner p p ≤ core.inner p (-∑ a, β (t a) (β (t a) p)) := by
  let instN : NormedAddCommGroup V := core.toNormedAddCommGroup
  let instI : InnerProductSpace ℝ V := .ofCore core.toCore
  exact NahmPole.two_mul_le_casimir_of_principal (β := β) (t := t) hskew hjac hcentre hb hprinc p

end Core

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}

/-- The Lie algebra of a closed group of matrices is its own real span. -/
theorem mem_span_lieAlgebra_iff (hcl : IsClosed (G : Set (Matrix n n ℂ))) {X : Matrix n n ℂ} :
    X ∈ Submodule.span ℝ (lieAlgebra G) ↔ X ∈ lieAlgebra G := by
  obtain ⟨p, hp⟩ := exists_submodule_lieAlgebra hcl
  refine ⟨fun h => (hp X).1 ?_, fun h => Submodule.subset_span h⟩
  exact Submodule.span_le.2 (fun Y hY => (hp Y).2 hY) h

/-- The commutator of two elements of the Lie algebra lies in it. -/
theorem commutator_mem_lieAlgebra (hcl : IsClosed (G : Set (Matrix n n ℂ))) {X Y : Matrix n n ℂ}
    (hX : X ∈ lieAlgebra G) (hY : Y ∈ lieAlgebra G) : X * Y - Y * X ∈ lieAlgebra G :=
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℝ _
  JonesRep.lieSet_bracket_mem hcl (fun _ ha _ hb => mul_mem ha hb) hX hY

/-- The Lie algebra of a group of unitary matrices consists of skew-Hermitian matrices. -/
theorem conjTranspose_eq_neg_of_mem_lieAlgebra (hG : ∀ g ∈ G, g ∈ unitaryGroup n ℂ)
    {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra G) : Xᴴ = -X :=
  conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => hG _ (hX t)

/-- The Lie algebra of a compact simple group has no centre. -/
theorem eq_zero_of_commute_lieAlgebra (hG : IsCompactSimpleUnitaryGroup G) {z : Matrix n n ℂ}
    (hz : z ∈ lieAlgebra G) (hc : ∀ Y ∈ lieAlgebra G, z * Y = Y * z) : z = 0 := by
  set I : Submodule ℝ (Matrix n n ℂ) :=
    Submodule.span ℝ {z | z ∈ lieAlgebra G ∧ ∀ Y ∈ lieAlgebra G, z * Y = Y * z} with hI
  have hmem : ∀ Z ∈ I, Z ∈ lieAlgebra G ∧ ∀ Y ∈ lieAlgebra G, Z * Y = Y * Z := by
    intro Z hZ
    refine ⟨(mem_span_lieAlgebra_iff hG.isClosed).1
      (Submodule.span_mono (fun W (hW : W ∈ lieAlgebra G ∧ _) => hW.1) hZ), fun Y hY => ?_⟩
    induction hZ using Submodule.span_induction with
    | mem W hW => exact hW.2 Y hY
    | zero => simp
    | add W W' _ _ h h' => rw [add_mul, mul_add, h, h']
    | smul r W _ h => rw [smul_mul_assoc, mul_smul_comm, h]
  rcases hG.eq_bot_or_eq_of_ideal I (fun Z hZ => (hmem Z hZ).1) (fun X hX Y hY => by
    rw [(hmem Y hY).2 X hX, sub_self]
    exact zero_mem _) with h | h
  · exact (Submodule.mem_bot ℝ).1 (h ▸ Submodule.subset_span ⟨hz, hc⟩)
  · obtain ⟨X, hX, Y, hY, hne⟩ := hG.exists_mul_ne_mul
    exact absurd ((hmem X (h.ge hX)).2 Y hY) hne

omit [Fintype n] [DecidableEq n] in
/-- The pairs of elements of a real subspace of skew-Hermitian matrices are the elements of its
complex span. -/
theorem exists_pairEquiv (S : Submodule ℝ (Matrix n n ℂ)) (hS : ∀ X ∈ S, Xᴴ = -X) :
    ∃ e : (S × S) ≃ₗ[ℝ] (Submodule.span ℂ (S : Set (Matrix n n ℂ))).restrictScalars ℝ,
      ∀ p, (e p : Matrix n n ℂ) = p.1 + Complex.I • (p.2 : Matrix n n ℂ) := by
  set C := Submodule.span ℂ (S : Set (Matrix n n ℂ))
  let f : S × S →ₗ[ℝ] C.restrictScalars ℝ :=
    { toFun := fun p => ⟨(p.1 : Matrix n n ℂ) + Complex.I • (p.2 : Matrix n n ℂ),
        add_mem (Submodule.subset_span p.1.2) (C.smul_mem _ (Submodule.subset_span p.2.2))⟩
      map_add' := fun p q => Subtype.ext <| by simp [smul_add]; abel
      map_smul' := fun r p => Subtype.ext <| by simp [smul_comm Complex.I r, smul_add] }
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩, fun p => rfl⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨p, hp⟩, q, hq⟩ h
    have h : p + Complex.I • q = 0 := congrArg Subtype.val h
    have h1 : -p + Complex.I • q = 0 := by
      have := congrArg conjTranspose h
      simpa [hS p hp, hS q hq, conjTranspose_smul] using this
    have hp0 : p = 0 := by
      have h2 : (p + Complex.I • q) - (-p + Complex.I • q) = 0 := by rw [h, h1, sub_self]
      have h3 : (2 : ℝ) • p = 0 := by rw [two_smul, ← h2]; abel
      exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
    subst hp0
    rw [zero_add, smul_eq_zero] at h
    simp [h.resolve_left Complex.I_ne_zero]
  · rintro ⟨X, hX⟩
    suffices ∃ p ∈ S, ∃ q ∈ S, p + Complex.I • q = X by
      obtain ⟨p, hp, q, hq, h⟩ := this
      exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), Subtype.ext h⟩
    induction hX using Submodule.span_induction with
    | mem W hW => exact ⟨W, hW, 0, zero_mem _, by simp⟩
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    | add W W' _ _ h h' =>
      obtain ⟨p, hp, q, hq, rfl⟩ := h
      obtain ⟨p', hp', q', hq', rfl⟩ := h'
      exact ⟨p + p', S.add_mem hp hp', q + q', S.add_mem hq hq', by rw [smul_add]; abel⟩
    | smul r W _ h =>
      obtain ⟨p, hp, q, hq, rfl⟩ := h
      refine ⟨r.re • p - r.im • q, S.sub_mem (S.smul_mem _ hp) (S.smul_mem _ hq),
        r.im • p + r.re • q, S.add_mem (S.smul_mem _ hp) (S.smul_mem _ hq), ?_⟩
      ext i j
      simp [Complex.ext_iff]
      constructor <;> ring

/-- The adjoint action of a skew-Hermitian matrix is skew for `re tr (Pᴴ Q)`. -/
theorem re_trace_commutator {X P Q : Matrix n n ℂ} (hX : Xᴴ = -X) :
    ((X * P - P * X)ᴴ * Q).trace.re = -(Pᴴ * (X * Q - Q * X)).trace.re := by
  have h : (Pᴴ * (Q * X)).trace = (X * Pᴴ * Q).trace := by
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
  simp [conjTranspose_mul, hX, mul_sub, add_mul, h, mul_assoc]
  ring

/-- **The Casimir of a principal triple.**  On the Lie algebra of a compact simple group the sum
`-∑ (ad tₐ)²` of a principal triple is at least two for `re tr (Xᴴ Y)`. -/
theorem two_mul_re_trace_le_casimir (hG : IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : IsPrincipalTriple G t) {p : Matrix n n ℂ}
    (hp : p ∈ Submodule.span ℝ (lieAlgebra G)) :
    2 * (pᴴ * p).trace.re ≤
      -∑ a, (pᴴ * (t a * (t a * p - p * t a) - (t a * p - p * t a) * t a)).trace.re := by
  set S := Submodule.span ℝ (lieAlgebra G) with hSdef
  have hSm : ∀ {X}, X ∈ S ↔ X ∈ lieAlgebra G := mem_span_lieAlgebra_iff hG.isClosed
  have hSk : ∀ X ∈ S, Xᴴ = -X := fun X hX =>
    conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup (hSm.1 hX)
  let core : InnerProductSpace.Core ℝ S :=
    { inner := fun X Y => ((X : Matrix n n ℂ)ᴴ * Y).trace.re
      conj_inner_symm := fun X Y => by
        simp only [conj_trivial]
        rw [← Complex.conj_re, starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul,
          conjTranspose_conjTranspose]
      re_inner_nonneg := fun X => by
        simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag, mul_apply, conjTranspose_apply,
          Complex.re_sum]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          simp [Complex.mul_re]; nlinarith
      definite := fun X h => by
        simp only [Matrix.trace, Matrix.diag, mul_apply, conjTranspose_apply, Complex.re_sum] at h
        refine Subtype.ext (Matrix.ext fun i j => ?_)
        have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          simp [Complex.mul_re]; nlinarith).1 h j (Finset.mem_univ _)
        have h'' := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
          simp [Complex.mul_re]; nlinarith).1 h' i (Finset.mem_univ _)
        simp [Complex.mul_re] at h''
        simp [Complex.ext_iff]
        constructor <;> nlinarith
      add_left := fun X Y Z => by simp [add_mul]
      smul_left := fun X Y r => by simp }
  have hbr : ∀ X Y : S, (X : Matrix n n ℂ) * Y - Y * X ∈ S := fun X Y =>
    hSm.2 (commutator_mem_lieAlgebra hG.isClosed (hSm.1 X.2) (hSm.1 Y.2))
  let β : S →ₗ[ℝ] S →ₗ[ℝ] S := LinearMap.mk₂ ℝ (fun X Y => ⟨_, hbr X Y⟩)
    (fun X X' Y => Subtype.ext <| by simp [add_mul, mul_add]; abel)
    (fun r X Y => Subtype.ext <| by simp [smul_sub])
    (fun X Y Y' => Subtype.ext <| by simp [add_mul, mul_add]; abel)
    (fun r X Y => Subtype.ext <| by simp [smul_sub])
  let T : Fin 3 → S := fun a => ⟨t a, hSm.2 (ht.1 a)⟩
  have hskew : ∀ X P Q : S, core.inner (β X P) Q = -core.inner P (β X Q) := fun X P Q =>
    re_trace_commutator (hSk X X.2)
  have hjac : ∀ X Y Z : S, β X (β Y Z) = β (β X Y) Z + β Y (β X Z) := fun X Y Z =>
    Subtype.ext <| by simp [β, mul_sub, sub_mul, mul_assoc]; abel
  have hcentre : ∀ Z : S, (∀ Y, β Z Y = 0) → Z = 0 := fun Z hZ => Subtype.ext <|
    eq_zero_of_commute_lieAlgebra hG (hSm.1 Z.2) fun Y hY =>
      sub_eq_zero.1 (congrArg Subtype.val (hZ ⟨Y, hSm.2 hY⟩))
  have hb : β (T 0) * β (T 1) - β (T 1) * β (T 0) = β (T 2) ∧
      β (T 1) * β (T 2) - β (T 2) * β (T 1) = β (T 0) ∧
      β (T 2) * β (T 0) - β (T 0) * β (T 2) = β (T 1) := by
    obtain ⟨h2, h0, h1⟩ := ht.2.1
    have hbc : ∀ a b, β (T a) * β (T b) - β (T b) * β (T a) = β (β (T a) (T b)) := fun a b =>
      LinearMap.ext fun X => by
        rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hjac (T a) (T b) X,
          add_sub_cancel_right]
    simp only [hbc]
    exact ⟨congrArg β (Subtype.ext h2), congrArg β (Subtype.ext h0), congrArg β (Subtype.ext h1)⟩
  -- centralisers in the complex span are kernels on pairs
  obtain ⟨e, he⟩ := exists_pairEquiv S hSk
  have hspan : Submodule.span ℂ (S : Set (Matrix n n ℂ)) = Submodule.span ℂ (lieAlgebra G) := by
    rw [hSdef, show ((Submodule.span ℝ (lieAlgebra G) : Submodule ℝ (Matrix n n ℂ)) :
      Set (Matrix n n ℂ)) = lieAlgebra G from Set.ext fun X => hSm]
  have hker : ∀ a b : S,
      finrank ℝ (LinearMap.ker (pairOperator (β a) (β b))) =
        2 * finrank ℂ (complexCentralizer G (a + Complex.I • (b : Matrix n n ℂ))) := by
    intro a b
    set x := (a : Matrix n n ℂ) + Complex.I • (b : Matrix n n ℂ)
    have key : ∀ z : S × S, (e (pairOperator (β a) (β b) z) : Matrix n n ℂ) =
        x * e z - e z * x := by
      intro z
      simp only [he, pairOperator, β, x, LinearMap.prod_apply, Function.prod_apply,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.mk₂_apply, Submodule.coe_sub,
        Submodule.coe_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub,
        smul_smul, Complex.I_mul_I]
      module
    set Z := (complexCentralizer G x).restrictScalars ℝ
    let g : LinearMap.ker (pairOperator (β a) (β b)) →ₗ[ℝ] Z :=
      { toFun := fun z => ⟨e z, hspan ▸ (e z).2, by
          show (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) (e z : Matrix n n ℂ) = 0
          rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← key,
            LinearMap.mem_ker.1 z.2, map_zero]
          rfl⟩
        map_add' := fun z w => Subtype.ext <| by simp
        map_smul' := fun r z => Subtype.ext <| by simp }
    have hg : Function.Bijective g := by
      refine ⟨fun z w h => Subtype.ext (e.injective (Subtype.ext (congrArg (fun v : Z => v.1) h))),
        fun ⟨X, hX, hX'⟩ => ?_⟩
      rw [← hspan] at hX
      refine ⟨⟨e.symm ⟨X, hX⟩, ?_⟩, Subtype.ext ?_⟩
      · refine e.injective (Subtype.ext ?_)
        rw [key, map_zero, e.apply_symm_apply]
        simpa using hX'
      · show (e (e.symm ⟨X, hX⟩) : Matrix n n ℂ) = X
        rw [e.apply_symm_apply]
    rw [(LinearEquiv.ofBijective g hg).finrank_eq]
    exact finrank_real_of_complex (complexCentralizer G x)
  have hprinc : ∀ Y : S, finrank ℝ (LinearMap.ker (pairOperator (β (T 0)) (β (T 1)))) ≤
      2 * finrank ℝ (LinearMap.ker (β Y)) := by
    intro Y
    have h1 := hker (T 0) (T 1)
    have h2 := hker Y 0
    rw [show (Y : Matrix n n ℂ) + Complex.I • ((0 : S) : Matrix n n ℂ) = Y by simp] at h2
    have h3 := ht.2.2 (Y : Matrix n n ℂ) (Submodule.subset_span (hSm.1 Y.2))
    have h4 : LinearMap.ker (pairOperator (β Y) (β 0)) =
        (LinearMap.ker (β Y)).prod (LinearMap.ker (β Y)) := by
      ext z
      simp [pairOperator]
    have hi : Function.Injective ((LinearMap.ker (β Y)).subtype.prodMap
        (LinearMap.ker (β Y)).subtype) :=
      (LinearMap.ker (β Y)).injective_subtype.prodMap (LinearMap.ker (β Y)).injective_subtype
    have h5 := LinearMap.finrank_range_of_inj hi
    have hf : Module.Free ℝ (LinearMap.ker (β Y)) :=
      Module.Free.of_divisionRing (K := ℝ) (V := LinearMap.ker (β Y))
    rw [LinearMap.range_prodMap, Submodule.range_subtype, ← h4, h2, Module.finrank_prod] at h5
    rw [h1]
    simp only [T] at *
    omega
  have h := two_mul_core_le_casimir core hskew hjac hcentre hb hprinc
    ⟨p, hp⟩
  change 2 * (pᴴ * p).trace.re ≤ (pᴴ * (-∑ a, β (T a) (β (T a) ⟨p, hp⟩) : S)).trace.re at h
  simp [β, T, Matrix.mul_sum, trace_sum, Complex.re_sum, mul_sub, sub_mul,
    Finset.sum_sub_distrib] at h ⊢
  linarith

end Gauge
