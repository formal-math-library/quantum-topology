/-
Balanced triples in the two parts of the library.
-/
import Canon.Crystal.Lattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Assembly
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Balanced

/-!
# Balanced triples in the two parts of the library

A balanced triple `(V_A, L, L')` in a `ℚ(q)`-space is defined in this library with a lattice `V_A`
over `ℚ[q, q⁻¹]`, and in the other one with a submodule `V_A` that only spans the space over
`ℚ(q)`. The two notions agree, in any dimension: by the other conditions a `ℚ`-basis of
`V_A ∩ L ∩ L'` is a basis of the space over `ℚ(q)` and of `V_A` over `ℚ[q, q⁻¹]`.

## Main statements

* `Published3.Links.BalancedTriple.free_and_isBaseChange_iff`: the two forms of a lattice.
* `Published3.Links.BalancedTriple.isLatticeOver_form`: the form of a balanced triple is a lattice.
* `Published3.Links.BalancedTriple.isBalanced_iff`: the two notions of a balanced triple agree.
-/

noncomputable section

namespace Published3.Links.BalancedTriple

open Canon.CrystalLattice

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]

/-- A submodule over a subring `R` of `ℚ(q)` is free with base change the whole space exactly when
it is the span over `R` of a basis of the space. -/
theorem free_and_isBaseChange_iff {R : Subalgebra ℚ (RatFunc ℚ)} (N : Submodule R M) :
    (Module.Free R N ∧ IsBaseChange (RatFunc ℚ) N.subtype) ↔
      Crystal.IsLatticeOver R (N : Set M) := by
  constructor
  · rintro ⟨hfree, hbc⟩
    let b := Module.Free.chooseBasis R N
    refine ⟨Set.range (hbc.basis b), (hbc.basis b).linearIndependent.linearIndepOn_id,
      (hbc.basis b).span_eq, ?_⟩
    have h : Set.range (hbc.basis b) = N.subtype '' Set.range b := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun i => hbc.basis_apply b i)
    rw [h, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  · rintro ⟨S, hS, hspan, hN⟩
    obtain rfl : N = Submodule.span R S := SetLike.coe_injective hN
    have h := free_and_isBaseChange_span_basis
      (Module.Basis.mk hS (by rw [Subtype.range_coe, hspan])) R
    rwa [Module.Basis.coe_mk, Subtype.range_coe] at h

/-- The function `q⁻¹` is regular at infinity. -/
theorem inv_X_mem_regularAtInfty : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ Canon.regularAtInfty := by
  change (RatFunc.X⁻¹ : RatFunc ℚ).intDegree ≤ 0
  rw [RatFunc.intDegree_inv, RatFunc.intDegree_X]
  omega

/-- The function `q⁻¹` is a Laurent polynomial. -/
theorem inv_X_mem_rationalLaurent : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ Canon.rationalLaurent :=
  Algebra.subset_adjoin (by simp)

/-- A rational function is the sum of a Laurent polynomial that is regular at infinity and a
function regular at zero. -/
theorem exists_principalPart (f : RatFunc ℚ) :
    ∃ g ∈ Canon.rationalLaurent, g ∈ Canon.regularAtInfty ∧ f - g ∈ Canon.regularAtZero := by
  obtain ⟨m, hm⟩ := exists_X_pow_mul_mem f
  induction m generalizing f with
  | zero => exact ⟨0, zero_mem _, zero_mem _, by simpa using hm⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_isSmall hm
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have e : (RatFunc.X : RatFunc ℚ) ^ m *
        (f - algebraMap ℚ (RatFunc ℚ) c * RatFunc.X⁻¹ ^ (m + 1)) =
        (RatFunc.X ^ (m + 1) * f - algebraMap ℚ (RatFunc ℚ) c) / RatFunc.X := by
      rw [inv_pow]
      field_simp
      ring
    obtain ⟨g, hgA, hg, hfg⟩ := ih (f - algebraMap ℚ (RatFunc ℚ) c * RatFunc.X⁻¹ ^ (m + 1))
      (e ▸ hc)
    refine ⟨g + algebraMap ℚ (RatFunc ℚ) c * RatFunc.X⁻¹ ^ (m + 1), add_mem hgA ?_,
      add_mem hg ?_, ?_⟩
    · exact mul_mem (Subalgebra.algebraMap_mem _ c) (pow_mem inv_X_mem_rationalLaurent _)
    · exact mul_mem (Subalgebra.algebraMap_mem _ c) (pow_mem inv_X_mem_regularAtInfty _)
    · rwa [add_comm, ← sub_sub]

/-- A power of `q⁻¹` takes a given vector into a given lattice over the functions regular at
infinity. -/
theorem exists_inv_pow_smul_mem {N : Submodule Canon.regularAtInfty M}
    (hN : IsBaseChange (RatFunc ℚ) N.subtype) (y : M) :
    ∃ k : ℕ, (RatFunc.X : RatFunc ℚ)⁻¹ ^ k • y ∈ N := by
  induction y using hN.inductionOn with
  | zero => exact ⟨0, by simp⟩
  | tmul m => exact ⟨0, by simp⟩
  | smul c y hy =>
    obtain ⟨k, hk⟩ := hy
    obtain ⟨l, hl⟩ := exists_X_pow_mul_mem (Canon.barQ c)
    rw [← barQ_mem_regularAtInfty_iff, map_mul, map_pow, Canon.barQ_X, Canon.barQ_barQ] at hl
    refine ⟨l + k, ?_⟩
    rw [pow_add, smul_smul, mul_right_comm, ← smul_smul]
    exact N.smul_mem ⟨_, hl⟩ hk
  | add y z hy hz =>
    obtain ⟨k, hk⟩ := hy
    obtain ⟨l, hl⟩ := hz
    refine ⟨l + k, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [pow_add, ← smul_smul]
      exact N.smul_mem ⟨_, pow_mem inv_X_mem_regularAtInfty l⟩ hk
    · rw [pow_add, mul_comm, ← smul_smul]
      exact N.smul_mem ⟨_, pow_mem inv_X_mem_regularAtInfty k⟩ hl

/-- Let `E` represent all classes of a lattice `L` modulo `q`. Then every vector is the sum of a
vector of `L` and a combination of vectors in `E`. -/
theorem exists_sub_mem_span {L : Submodule Canon.regularAtZero M} (hL : IsLattice L) {E : Set M}
    (hE : ∀ y ∈ L, ∃ x ∈ E, y - x ∈ qMul L) (m : M) :
    ∃ s ∈ Submodule.span (RatFunc ℚ) E, m - s ∈ L := by
  have key : ∀ (k : ℕ), ∀ y ∈ L, ∃ s ∈ Submodule.span (RatFunc ℚ) E,
      (RatFunc.X : RatFunc ℚ)⁻¹ ^ k • (y - s) ∈ L := fun k => by
    induction k with
    | zero => exact fun y hy => ⟨0, zero_mem _, by simpa using hy⟩
    | succ k ih =>
      intro y hy
      obtain ⟨s, hs, hys⟩ := ih y hy
      obtain ⟨x, hx, hxs⟩ := hE _ hys
      refine ⟨s + (RatFunc.X : RatFunc ℚ) ^ k • x,
        add_mem hs (Submodule.smul_mem _ _ (Submodule.subset_span hx)), ?_⟩
      rw [mem_qMul] at hxs
      rwa [pow_succ', ← smul_smul, ← sub_sub, smul_sub (_ ^ k), smul_smul (_ ^ k), ← mul_pow,
        inv_mul_cancel₀ RatFunc.X_ne_zero, one_pow, one_smul]
  obtain ⟨k, hk⟩ := exists_pow_smul_mem hL m
  obtain ⟨s, hs, hms⟩ := key k _ hk
  refine ⟨(RatFunc.X : RatFunc ℚ)⁻¹ ^ k • s, Submodule.smul_mem _ _ hs, ?_⟩
  rwa [smul_sub, smul_smul, ← mul_pow, inv_mul_cancel₀ RatFunc.X_ne_zero, one_pow, one_smul] at hms

/-- A combination over `ℚ(q)` of elements of a lattice whose rational combinations vanish as soon
as they lie in `qL` vanishes only if its coefficients do. -/
theorem coeff_eq_zero {L : Submodule Canon.regularAtZero M} {ι : Type*} {e : ι → M}
    (he : ∀ j, e j ∈ L) {s : Finset ι}
    (hs : ∀ r : ι → ℚ, ∑ j ∈ s, algebraMap ℚ (RatFunc ℚ) (r j) • e j ∈ qMul L →
      ∀ j ∈ s, r j = 0) {c : ι → RatFunc ℚ} (hc : ∑ j ∈ s, c j • e j = 0) :
    ∀ j ∈ s, c j = 0 := by
  have key : ∀ d : ι → RatFunc ℚ, ∑ j ∈ s, d j • e j = 0 →
      (∀ j ∈ s, d j ∈ Canon.regularAtZero) → ∀ j ∈ s, IsSmall (d j) := by
    intro d hd hmem
    have h : ∀ j, ∃ r : ℚ, j ∈ s → IsSmall (d j - algebraMap ℚ (RatFunc ℚ) r) := fun j => by
      by_cases hj : j ∈ s
      · obtain ⟨r, hr⟩ := exists_sub_algebraMap_isSmall (hmem j hj)
        exact ⟨r, fun _ => hr⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose r hr using h
    have h0 := hs r (by
      have e1 : ∑ j ∈ s, algebraMap ℚ (RatFunc ℚ) (r j) • e j =
          -∑ j ∈ s, (d j - algebraMap ℚ (RatFunc ℚ) (r j)) • e j := by
        simp only [sub_smul, Finset.sum_sub_distrib, hd, zero_sub, neg_neg]
      rw [e1]
      refine neg_mem (sum_mem fun j hj => ?_)
      rw [mem_qMul, smul_smul, ← div_eq_inv_mul]
      exact L.smul_mem ⟨_, hr j hj⟩ (he j))
    intro j hj
    simpa [h0 j hj] using hr j hj
  have key' : ∀ d : ι → RatFunc ℚ, ∑ j ∈ s, d j • e j = 0 → ∀ j ∈ s, d j ∈ Canon.regularAtZero :=
    fun d hd => mem_of_forall_isSmall_pow_mul fun m hm => key _ (by
      simp only [mul_smul, ← Finset.smul_sum, hd, smul_zero]) hm
  intro j hj
  exact eq_zero_of_forall_pow_mul_mem fun k => key' (fun j => RatFunc.X⁻¹ ^ k * c j) (by
    simp only [mul_smul, ← Finset.smul_sum, hc, smul_zero]) j hj

section Form

variable {VA : Submodule Canon.rationalLaurent M} {L : Submodule Canon.regularAtZero M}
  {N : Submodule Canon.regularAtInfty M} (hL : IsLattice L)
  (hE : ∀ y ∈ L, ∃ x ∈ {x | x ∈ VA ∧ x ∈ L ∧ x ∈ N}, y - x ∈ qMul L)
include hL hE

/-- A vector of the form and of the lattice at infinity is a combination of vectors in the
intersection of the three, with Laurent polynomials as coefficients. -/
theorem mem_span_of_mem_of_mem {y : M} (hyA : y ∈ VA) (hyN : y ∈ N) :
    y ∈ Submodule.span Canon.rationalLaurent {x | x ∈ VA ∧ x ∈ L ∧ x ∈ N} := by
  obtain ⟨s, hs, hys⟩ := exists_sub_mem_span hL hE y
  obtain ⟨g, hg, hgN, hsg⟩ : ∃ g ∈ Submodule.span Canon.rationalLaurent
      {x | x ∈ VA ∧ x ∈ L ∧ x ∈ N}, g ∈ N ∧ s - g ∈ L := by
    clear hys
    induction hs using Submodule.closure_induction with
    | zero => exact ⟨0, zero_mem _, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨g, hg, hgN, hag⟩ := ha
      obtain ⟨h, hh, hhN, hbh⟩ := hb
      exact ⟨g + h, add_mem hg hh, add_mem hgN hhN, by
        rw [add_sub_add_comm]
        exact add_mem hag hbh⟩
    | smul_mem f x hx =>
      obtain ⟨g, hgA, hg, hfg⟩ := exists_principalPart f
      refine ⟨g • x, Submodule.smul_mem _ (⟨g, hgA⟩ : Canon.rationalLaurent)
        (Submodule.subset_span hx), N.smul_mem ⟨g, hg⟩ hx.2.2, ?_⟩
      rw [← sub_smul]
      exact L.smul_mem ⟨_, hfg⟩ hx.2.1
  have hgA : g ∈ VA := (Submodule.span_le (p := VA)).2 (fun x hx => hx.1) hg
  have hyg : y - g ∈ L := by
    rw [← sub_add_sub_cancel y s g]
    exact add_mem hys hsg
  rw [← sub_add_cancel y g]
  exact add_mem (Submodule.subset_span ⟨sub_mem hyA hgA, hyg, sub_mem hyN hgN⟩) hg

/-- The form is the span of its intersection with the two lattices. -/
theorem span_eq (hN : IsBaseChange (RatFunc ℚ) N.subtype) :
    Submodule.span Canon.rationalLaurent {x | x ∈ VA ∧ x ∈ L ∧ x ∈ N} = VA := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => hx.1) fun x hx => ?_
  obtain ⟨k, hk⟩ := exists_inv_pow_smul_mem hN x
  have h := mem_span_of_mem_of_mem hL hE
    (VA.smul_mem ⟨_, pow_mem inv_X_mem_rationalLaurent k⟩ hx) hk
  have h2 := Submodule.smul_mem _ (⟨RatFunc.X ^ k, pow_mem (Algebra.subset_adjoin (by simp)) k⟩ :
    Canon.rationalLaurent) h
  change (RatFunc.X : RatFunc ℚ) ^ k • (RatFunc.X : RatFunc ℚ)⁻¹ ^ k • x ∈ _ at h2
  rwa [smul_smul, ← mul_pow, mul_inv_cancel₀ RatFunc.X_ne_zero, one_pow, one_smul] at h2

/-- In a balanced triple the form is a lattice over the ring of Laurent polynomials. -/
theorem isLatticeOver_form (hspan : Submodule.span (RatFunc ℚ) (VA : Set M) = ⊤)
    (hN : IsBaseChange (RatFunc ℚ) N.subtype)
    (hinj : ∀ x ∈ {x | x ∈ VA ∧ x ∈ L ∧ x ∈ N}, x ∈ qMul L → x = 0) :
    Crystal.IsLatticeOver Canon.rationalLaurent (VA : Set M) := by
  let _ : Module ℚ M := Module.compHom M (algebraMap ℚ (RatFunc ℚ))
  let E : Submodule ℚ M :=
    { carrier := {x | x ∈ VA ∧ x ∈ L ∧ x ∈ N}
      zero_mem' := ⟨zero_mem _, zero_mem _, zero_mem _⟩
      add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, add_mem hx.2.1 hy.2.1, add_mem hx.2.2 hy.2.2⟩
      smul_mem' := fun r x hx =>
        ⟨VA.smul_mem (algebraMap ℚ Canon.rationalLaurent r) hx.1,
          L.smul_mem (algebraMap ℚ Canon.regularAtZero r) hx.2.1,
          N.smul_mem (algebraMap ℚ Canon.regularAtInfty r) hx.2.2⟩ }
  let b := Module.Basis.ofVectorSpace ℚ E
  have hli : LinearIndependent (RatFunc ℚ) fun j => (b j : M) := by
    refine linearIndependent_iff'.2 fun s c hc => coeff_eq_zero (fun j => (b j).2.2.1)
      (fun r hr => ?_) hc
    have e : ∑ j ∈ s, algebraMap ℚ (RatFunc ℚ) (r j) • (b j : M) =
        ((∑ j ∈ s, r j • b j : E) : M) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [e] at hr
    exact linearIndependent_iff'.1 b.linearIndependent s r
      (Subtype.ext (hinj _ (∑ j ∈ s, r j • b j).2 hr))
  have hA : (VA : Set M) = Submodule.span Canon.rationalLaurent (Set.range fun j => (b j : M)) := by
    refine congrArg _ ((span_eq hL hE hN).symm.trans (le_antisymm (Submodule.span_le.2 ?_)
      (Submodule.span_mono ?_)))
    · intro x hx
      obtain ⟨y, rfl⟩ : ∃ y : E, (y : M) = x := ⟨⟨x, hx⟩, rfl⟩
      clear hx
      induction b.mem_span y using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul r y _ hy => exact Submodule.smul_mem _ (algebraMap ℚ Canon.rationalLaurent r) hy
    · rintro _ ⟨j, rfl⟩
      exact (b j).2
  refine ⟨_, hli.linearIndepOn_id, ?_, hA⟩
  rw [eq_top_iff, ← hspan, hA, Submodule.span_le]
  exact Submodule.span_subset_span _ _ _

end Form

open scoped Pointwise

/-- The multiples of `q` in a lattice. -/
theorem mem_qMul_iff {L : Submodule Canon.regularAtZero M} {x : M} :
    x ∈ qMul L ↔ x ∈ (RatFunc.X : RatFunc ℚ) • L := by
  rw [mem_qMul, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun h => ⟨_, h, by rw [smul_smul, mul_inv_cancel₀ RatFunc.X_ne_zero, one_smul]⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rwa [smul_smul, inv_mul_cancel₀ RatFunc.X_ne_zero, one_smul]

/-- The natural map from the intersection of three subsets to `L / qL` is bijective exactly when
every class of `L` modulo `qL` has exactly one representative in the intersection. -/
theorem bijective_reduce_iff {L : Submodule Canon.regularAtZero M} {S T : Set M} :
    (Function.Bijective fun x : {x : L // (x : M) ∈ S ∧ (x : M) ∈ T} => reduce x.1) ↔
      ∀ y ∈ L, ∃! x, x ∈ S ∧ x ∈ L ∧ x ∈ T ∧ x - y ∈ (RatFunc.X : RatFunc ℚ) • L := by
  constructor
  · intro h y hy
    obtain ⟨⟨x, hxS, hxT⟩, hx⟩ := h.2 (reduce ⟨y, hy⟩)
    refine ⟨x, ⟨hxS, x.2, hxT, mem_qMul_iff.1 (reduce_eq_reduce_iff.1 hx)⟩, ?_⟩
    rintro z ⟨hzS, hzL, hzT, hz⟩
    exact congrArg (fun x => ((x.1 : L) : M)) (h.1 (a₁ := ⟨⟨z, hzL⟩, hzS, hzT⟩)
      (a₂ := ⟨x, hxS, hxT⟩) ((reduce_eq_reduce_iff.2 (mem_qMul_iff.2 hz)).trans hx.symm))
  · intro h
    constructor
    · rintro ⟨x, hxS, hxT⟩ ⟨y, hyS, hyT⟩ hxy
      refine Subtype.ext (Subtype.ext ((h y y.2).unique ⟨hxS, x.2, hxT,
        mem_qMul_iff.1 (reduce_eq_reduce_iff.1 hxy)⟩ ⟨hyS, y.2, hyT, ?_⟩))
      rw [sub_self]
      exact zero_mem _
    · intro z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨x, ⟨hxS, hxL, hxT, hx⟩, -⟩ := h y y.2
      exact ⟨⟨⟨x, hxL⟩, hxS, hxT⟩, reduce_eq_reduce_iff.2 (mem_qMul_iff.2 hx)⟩

/-- A triple `(V_A, L, L')` is balanced in the sense of the other part of the library, where `V_A` is only
asked to span the space over `ℚ(q)`, exactly when it is balanced in the sense of this one, where
`V_A` is a lattice over `ℚ[q, q⁻¹]`. -/
theorem isBalanced_iff (VA : Submodule Canon.rationalLaurent M)
    (L : Submodule Canon.regularAtZero M) (L' : AddSubgroup M) :
    IsBalanced VA L (L' : Set M) ↔ Crystal.IsBalanced VA.toAddSubgroup L L' := by
  constructor
  · rintro ⟨hL, hspan, ⟨N, hN, hfree, hbc⟩, hbij⟩
    have hex := bijective_reduce_iff.1 hbij
    have hNL : ∀ x, x ∈ N ↔ x ∈ L' := Set.ext_iff.1 hN
    refine ⟨isLatticeOver_form (N := N) hL (fun y hy => ?_) hspan hbc fun x hx hxq => ?_,
      (free_and_isBaseChange_iff L).1 hL, hN ▸ (free_and_isBaseChange_iff N).1 ⟨hfree, hbc⟩, hex⟩
    · obtain ⟨x, ⟨hxA, hxL, hx', hxy⟩, -⟩ := hex y hy
      refine ⟨x, ⟨hxA, hxL, (hNL x).2 hx'⟩, ?_⟩
      rw [← neg_sub]
      exact neg_mem (mem_qMul_iff.2 hxy)
    · refine (hex 0 (zero_mem _)).unique ⟨hx.1, hx.2.1, (hNL x).1 hx.2.2, ?_⟩
        ⟨zero_mem _, zero_mem _, zero_mem _, ?_⟩
      · rw [sub_zero]
        exact mem_qMul_iff.1 hxq
      · rw [sub_zero]
        exact zero_mem _
  · rintro ⟨hVA, hL, hL', hex⟩
    obtain ⟨S, hS, hspan, hSA⟩ := hVA
    obtain ⟨T, hT, hspanT, hTL⟩ := hL'
    refine ⟨(free_and_isBaseChange_iff L).2 hL, ?_, ⟨Submodule.span Canon.regularAtInfty T,
      hTL.symm, (free_and_isBaseChange_iff _).2 ⟨T, hT, hspanT, rfl⟩⟩, bijective_reduce_iff.2 hex⟩
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    change S ⊆ (VA.toAddSubgroup : Set M)
    rw [hSA]
    exact Submodule.subset_span

end Published3.Links.BalancedTriple
