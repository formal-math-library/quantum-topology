/-
Adding and leaving out a class with its kernel module.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Change
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.ClassKernel

/-!
# Adding and leaving out a class

For a class `ψ` with kernel module `L`: when `Ext(k, V)` is finite over `χ'` together with `ψ`,
then `Ext(k, L ⊗ V)` is finite over `χ'` alone; and when `Ext(k, L ⊗ V)` is finite over a family
containing `ψ`, so is `Ext(k, V)`.

## Main results

* `GarsideBaxter.FiniteGeneration.IsClassKernel.isFiniteOver_drop`.
* `GarsideBaxter.FiniteGeneration.IsClassKernel.isFiniteOver_of_tensorObj`.
-/

noncomputable section

universe u v w

open CategoryTheory Abelian Limits Bialgebra
open scoped TensorProduct ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The maps between finite-dimensional modules form a finite-dimensional space. -/
theorem finiteDimensional_hom (M N : ModuleCat.{u} H) [FiniteDimensional k M]
    [FiniteDimensional k N] : FiniteDimensional k (M ⟶ N) :=
  Module.Finite.of_injective
    ({ toFun := fun φ => φ.hom.restrictScalars k
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (M ⟶ N) →ₗ[k] M →ₗ[k] N)
    fun _ _ h => ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun h x)

/-- Each cohomology group with finite-dimensional coefficients is finite-dimensional. -/
theorem finite_ext [FiniteDimensional k H] (V : ModuleCat.{u} H) [FiniteDimensional k V] (n : ℕ) :
    Module.Finite k (Ext.{u} (trivialModule k H) V n) := by
  obtain ⟨Ω, e, he⟩ := IsSyzygyClass.exists_of_degree (k := k) (H := H) n
  have := he.finiteDimensional
  have := finiteDimensional_hom (k := k) Ω V
  have : Module.Finite k (Ext.{u} Ω V 0) :=
    Module.Finite.equiv (Ext.linearEquiv₀ (R := k)).symm
  exact Module.Finite.of_surjective (Ext.precompOfLinear e k V (add_zero n))
    fun x => he.exists_comp_eq V (add_zero n) x

variable {ι : Type v} {κ : Type w} {χ : ι → EvenClass k H} {χ' : κ → EvenClass k H}
  {V W : ModuleCat.{u} H}

/-- A class of positive degree whose square kills the high degrees can be left out. -/
theorem IsFiniteOver.of_sq_eq_zero (ψ : EvenClass k H) (hd : 0 < ψ.degree)
    (hχ : ∀ i, (∃ j, (χ' j).element = (χ i).element) ∨ (χ i).element = ψ.element) (N : ℕ)
    (hkill : ∀ m, N < m → ∀ x : Ext.{u} (trivialModule k H) V m,
      ψ.cls.comp (ψ.cls.comp x rfl) rfl = 0)
    (h : IsFiniteOver χ V) : IsFiniteOver χ' V := by
  classical
  obtain ⟨G, hG⟩ := Module.finite_def.1 h
  let A₀ : ExtModule χ' V →ₗ[k] ExtModule χ' V := precomp ψ.cls V
  have hA₀ : ∀ (j : κ) x, A₀ ((MvPolynomial.X j : MvPolynomial κ k) • x) =
      (MvPolynomial.X j : MvPolynomial κ k) • A₀ x := fun j x => by
    rw [ExtModule.X_smul, ExtModule.X_smul, EvenClass.element, ExtModule.actionBy_of]
    exact LinearMap.congr_fun (commute_precomp ψ (χ' j) V).eq x
  let A := ExtModule.linearMapOfCommute A₀ hA₀
  have hA : ∀ m x, A (ExtModule.of m x) = ExtModule.of (ψ.degree + m) (ψ.cls.comp x rfl) :=
    fun m x => precomp_of ψ.cls m x
  have hdeg : ∀ (e m : ℕ) (x : Ext.{u} (trivialModule k H) V m),
      ∃ y, (A ^ e) (ExtModule.of m x) = ExtModule.of (e * ψ.degree + m) y := by
    intro e
    induction e with
    | zero =>
      intro m x
      have : 0 * ψ.degree + m = m := by lia
      rw [this]
      exact ⟨x, rfl⟩
    | succ e ih =>
      intro m x
      obtain ⟨y, hy⟩ := ih m x
      have : (e + 1) * ψ.degree + m = ψ.degree + (e * ψ.degree + m) := by lia
      rw [this]
      exact ⟨ψ.cls.comp y rfl, by rw [pow_succ', Module.End.mul_apply, hy, hA]⟩
  have hnil : ∀ z, (A ^ (2 + (N + 1))) z = 0 := by
    intro z
    induction z using ExtModule.induction_on with
    | h0 => exact map_zero _
    | hadd a b ha hb => rw [map_add, ha, hb, add_zero]
    | hof m x =>
      obtain ⟨y, hy⟩ := hdeg (N + 1) m x
      rw [pow_add, Module.End.mul_apply, hy, pow_two, Module.End.mul_apply, hA, hA,
        hkill _ (by nlinarith) y, map_zero]
  let c := ExtModule.change χ' χ V
  let T : Set (ExtModule χ' V) :=
    (fun q : Fin (2 + (N + 1)) × G => (A ^ (q.1 : ℕ)) (c q.2)) '' Set.univ
  have hT : T.Finite := Set.finite_univ.image _
  let U := Submodule.span (MvPolynomial κ k) T
  have hAU : ∀ z ∈ U, A z ∈ U := by
    intro z hz
    have hle : U ≤ U.comap A := Submodule.span_le.2 (by
      rintro _ ⟨⟨e, g⟩, -, rfl⟩
      show A ((A ^ (e : ℕ)) (c g)) ∈ U
      rw [← Module.End.mul_apply, ← pow_succ']
      rcases (Nat.succ_le_of_lt e.isLt).lt_or_eq with hlt | heq
      · exact Submodule.subset_span ⟨(⟨(e : ℕ) + 1, hlt⟩, g), trivial, rfl⟩
      · rw [show (e : ℕ) + 1 = 2 + (N + 1) from heq, hnil]
        exact zero_mem _)
    exact hle hz
  refine Module.finite_def.2 ⟨hT.toFinset, eq_top_iff.2 fun x hx => ?_⟩
  clear hx
  rw [hT.coe_toFinset]
  obtain ⟨y, rfl⟩ := c.surjective x
  have hy : y ∈ Submodule.span (MvPolynomial ι k) (G : Set (ExtModule χ V)) :=
    hG.symm ▸ Submodule.mem_top
  induction hy using ExtModule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨(⟨0, by lia⟩, ⟨z, hz⟩), trivial, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r z _ hz => rw [map_smul]; exact Submodule.smul_of_tower_mem _ r hz
  | variable_smul i z _ hz =>
    rcases hχ i with ⟨j, hj⟩ | hi
    · rw [show c ((MvPolynomial.X i : MvPolynomial ι k) • z) =
          (MvPolynomial.X j : MvPolynomial κ k) • c z by
        rw [ExtModule.X_smul, ExtModule.X_smul, hj]
        rfl]
      exact Submodule.smul_mem _ _ hz
    · rw [show c ((MvPolynomial.X i : MvPolynomial ι k) • z) = A (c z) by
        rw [ExtModule.X_smul, hi, EvenClass.element, ExtModule.actionBy_of]
        rfl]
      exact hAU _ hz

/-- If `Ext(k, W)` is finite over `χ` and what a class `δ` of degree `e` from `V` to `W` kills in
high degrees is divisible by one of the `χ`, then `Ext(k, V)` is finite over `χ`. -/
theorem IsFiniteOver.of_divisible [Finite ι] {e : ℕ} (δ : Ext.{u} V W e) (i : ι)
    (hd : 0 < (χ i).degree) (N : ℕ)
    (hfin : ∀ n, Module.Finite k (Ext.{u} (trivialModule k H) V n))
    (hdiv : ∀ {m : ℕ}, N < m → ∀ x : Ext.{u} (trivialModule k H) V m, x.comp δ rfl = 0 →
      ∃ (n : ℕ) (hn : (χ i).degree + n = m) (y : Ext.{u} (trivialModule k H) V n),
        (χ i).cls.comp y hn = x)
    (h : IsFiniteOver χ W) : IsFiniteOver χ V := by
  classical
  let P := ExtModule.postcomp (χ := χ) δ
  let Homog : Set (ExtModule χ V) := {z | ∃ n y, ExtModule.of n y = z}
  have hfg : (Submodule.span (MvPolynomial ι k) (P '' Homog)).FG := IsNoetherian.noetherian _
  obtain ⟨G₁, hG₁, hG₁'⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.1 hfg
  obtain ⟨G₀, hG₀, rfl⟩ := Finset.subset_set_image_iff.1 hG₁
  choose B hB using fun n => Module.finite_def.1 (hfin n)
  let G : Finset (ExtModule χ V) :=
    G₀ ∪ (Finset.range (N + 1)).biUnion fun n => (B n).image (ExtModule.of (χ := χ) n)
  let R := Submodule.span (MvPolynomial ι k) (G : Set (ExtModule χ V))
  have hGhom : ∀ g ∈ G, g ∈ Homog := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · exact hG₀ hg
    · obtain ⟨n, -, hg⟩ := Finset.mem_biUnion.1 hg
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨n, b, rfl⟩
  have hcomp : ∀ r ∈ R, ∀ n, ExtModule.of n (ExtModule.component n r) ∈ R := by
    intro r hr
    induction hr using ExtModule.span_induction with
    | zero => intro n; rw [map_zero, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => intro n; rw [map_add, map_add]; exact add_mem (ha n) (hb n)
    | mem g hg =>
      intro n
      obtain ⟨m, y, rfl⟩ := hGhom g hg
      rcases eq_or_ne n m with rfl | hne
      · rw [ExtModule.component_of_self]
        exact Submodule.subset_span hg
      · rw [ExtModule.component_of_ne hne, map_zero]
        exact zero_mem _
    | smul s z _ hz =>
      intro n
      rw [map_smul, map_smul]
      exact Submodule.smul_of_tower_mem _ s (hz n)
    | variable_smul j z _ hz =>
      intro n
      rw [show z = ∑ m ∈ DFinsupp.support z, ExtModule.of m (ExtModule.component m z) from
        (DirectSum.sum_support_of z).symm, Finset.smul_sum, map_sum, map_sum]
      refine Submodule.sum_mem _ fun m _ => ?_
      have hm := Submodule.smul_mem _ (MvPolynomial.X j : MvPolynomial ι k) (hz m)
      rw [ExtModule.X_smul_of] at hm ⊢
      rcases eq_or_ne n ((χ j).degree + m) with rfl | hne
      · rwa [ExtModule.component_of_self]
      · rw [ExtModule.component_of_ne hne, map_zero]
        exact zero_mem _
  have hall : ∀ n (x : Ext.{u} (trivialModule k H) V n), ExtModule.of n x ∈ R := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x
      rcases le_or_gt n N with hn | hn
      · have hx : x ∈ Submodule.span k (B n : Set _) := (hB n).symm ▸ Submodule.mem_top
        induction hx using Submodule.span_induction with
        | zero => rw [map_zero]; exact zero_mem _
        | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
        | smul s a _ ha => rw [map_smul]; exact Submodule.smul_of_tower_mem _ s ha
        | mem b hb =>
          refine Submodule.subset_span (Finset.mem_union_right _ ?_)
          exact Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (by lia),
            Finset.mem_image.2 ⟨b, hb, rfl⟩⟩
      · have hmem : P (ExtModule.of n x) ∈ Submodule.map P R := by
          have h₁ : P (ExtModule.of n x) ∈ Submodule.span (MvPolynomial ι k) (P '' Homog) :=
            Submodule.subset_span ⟨_, ⟨n, x, rfl⟩, rfl⟩
          rw [hG₁', Finset.coe_image, ← Submodule.map_span] at h₁
          exact Submodule.map_mono (Submodule.span_mono (Finset.coe_subset.2
            Finset.subset_union_left)) h₁
        obtain ⟨r, hr, hrx⟩ := hmem
        have h₁ := congrArg (ExtModule.component (n + e)) hrx
        rw [ExtModule.component_postcomp, ExtModule.component_postcomp,
          ExtModule.component_of_self] at h₁
        obtain ⟨m, hm, y, hy⟩ := hdiv hn (x - ExtModule.component n r)
          (by rw [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, h₁, add_neg_cancel])
        have hx : x = ExtModule.component n r + (χ i).cls.comp y hm := by rw [hy]; abel
        rw [hx, map_add]
        refine add_mem (hcomp r hr n) ?_
        subst hm
        rw [← ExtModule.X_smul_of]
        exact Submodule.smul_mem _ _ (ih m (by lia) y)
  refine Module.finite_def.2 ⟨G, eq_top_iff.2 fun z _ => ?_⟩
  induction z using ExtModule.induction_on with
  | h0 => exact zero_mem _
  | hof n y => exact hall n y
  | hadd a b ha hb => exact add_mem (ha trivial) (hb trivial)

namespace IsClassKernel

variable [FiniteDimensional k H] {ψ : EvenClass k H} {L : ModuleCat.{u} H}
  [FiniteDimensional k V]

/-- The kernel module of a class takes that class off the family. -/
theorem isFiniteOver_drop [Finite ι] (hL : IsClassKernel ψ L) (hd : 0 < ψ.degree)
    (hχ : ∀ i, (∃ j, (χ' j).element = (χ i).element) ∨ (χ i).element = ψ.element)
    (h : IsFiniteOver χ V) : IsFiniteOver χ' ((tensorRightFunctor k V).obj L) :=
  (hL.isFiniteOver_tensorObj h).of_sq_eq_zero ψ hd hχ ψ.degree
    fun _ hm z => hL.comp_comp_eq_zero hm z rfl

/-- Finiteness after tensoring with the kernel module of one of the classes gives finiteness. -/
theorem isFiniteOver_of_tensorObj [Finite ι] {i : ι} (hL : IsClassKernel (χ i) L)
    (hd : 0 < (χ i).degree) (h : IsFiniteOver χ ((tensorRightFunctor k V).obj L)) :
    IsFiniteOver χ V := by
  obtain ⟨δ, -, hdiv, -⟩ := hL.exists_connecting V
  exact IsFiniteOver.of_divisible δ i hd (χ i).degree (finite_ext V) (fun hm => hdiv hm) h

end IsClassKernel

end GarsideBaxter.FiniteGeneration
