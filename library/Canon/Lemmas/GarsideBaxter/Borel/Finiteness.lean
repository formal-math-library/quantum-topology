/-
Finite-dimensional weight spaces of highest ℓ-weight modules with rational highest ℓ-weight.
-/
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Borel.Exchange
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Borel.Recurrence
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finiteness of the weight spaces for a rational highest ℓ-weight

Let `V` be the orbit of a weight vector `v` of weight `ω` under the lowering part, on which the
series `φ^+_i(z)` act on `v` by rational series, and in which a vector of weight below `ω` killed
by all `x^+_{i,m}`, `m ≥ 0`, is zero.  By induction on `β` the weight space of `ω ᾱ^{-β}` is
finite-dimensional, the sequence `n ↦ φ^+_{j,n}` on it is recurrent, and so is
`r ↦ x^-_{i,r+1}`:

* the weight space is spanned by the images of smaller ones under the `x^-_{i,r+1}`, which span
  finite-dimensional spaces of maps, and under finitely many iterated brackets;
* `s ↦ x^+_{l,s}` between two finite-dimensional weight spaces is the orbit of a linear map, so
  some polynomial kills it, and the exchange relation turns this into recurrence of
  `n ↦ x^+_{l,s} φ^+_{j,n}`;
* the commutator with `x^+_{l,s}` reduces the recurrence of `r ↦ x^-_{i,r+1}` to the two others.

## Main statements

* `GarsideBaxter.Borel.finite_weightSpace_of_rational`
* `GarsideBaxter.Borel.finite_and_recurrent`
* `GarsideBaxter.Borel.isCategoryO_of_rational`
* `GarsideBaxter.Borel.IsSimpleOfLWeight.isCategoryO`
-/

open Module Polynomial QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Borel

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- The weight `ω ᾱ^{-β}`. -/
def lowerWeight (ω : I → ℂˣ) (β : I → ℕ) : I → ℂˣ :=
  ω * rootWeight C q (-fun i => (β i : ℤ))

/-- The weight space of `ω ᾱ^{-β}`. -/
noncomputable def lowerSpace (ω : I → ℂˣ) (β : I → ℕ) : Submodule ℂ V :=
  QuantumAffine.Borel.weightSpace C q V (lowerWeight C q ω β)

/-- The element `∑_{a ∈ l} α_a + α_j`, with natural coefficients. -/
def wordHeight (l : List I) (j : I) : I → ℕ :=
  fun a => l.count a + if a = j then 1 else 0

/-- The images in the weight space of `ω ᾱ^{-β}` of the higher weight spaces under the generators
of the lowering part. -/
noncomputable def lowerImage (ω : I → ℂˣ) (β : I → ℕ) : Submodule ℂ V :=
  (⨆ (i : I) (_ : Pi.single i 1 ≤ β) (r : ℕ),
      (lowerSpace C q V ω (β - Pi.single i 1)).map (xMinus C q V i (r + 1 : ℕ))) ⊔
    ⨆ (p : {p : List I × I // wordHeight p.1 p.2 ≤ β}),
      (lowerSpace C q V ω (β - wordHeight p.1.1 p.1.2)).map
        (act C q V (lowerWord C q p.1.1 p.1.2))

variable {C q V}

omit [Fintype I] in
/-- `∑_{a ∈ l} α_a + α_j` as an element of the root lattice. -/
theorem natCast_wordHeight (l : List I) (j : I) :
    (fun a => (wordHeight l j a : ℤ)) = fun a => (l.count a : ℤ) + if a = j then 1 else 0 := by
  funext a
  simp [wordHeight]

omit [DecidableEq I] in
/-- The weight of `0` is `ω`. -/
@[simp]
theorem lowerWeight_zero (ω : I → ℂˣ) : lowerWeight C q ω 0 = ω := by
  rw [lowerWeight, show (-fun i => (((0 : I → ℕ) i : ℤ))) = 0 from funext fun i => by simp,
    rootWeight_zero, mul_one]

omit [DecidableEq I] in
/-- Adding `γ` lowers the weight by `γ`. -/
theorem lowerWeight_add (ω : I → ℂˣ) (β γ : I → ℕ) :
    lowerWeight C q ω (β + γ) = lowerWeight C q ω β * rootWeight C q (-fun i => (γ i : ℤ)) := by
  rw [lowerWeight, lowerWeight, mul_assoc, ← rootWeight_add]
  congr 2
  funext i
  simp only [Pi.neg_apply, Pi.add_apply, Nat.cast_add]
  ring

omit [DecidableEq I] in
/-- Different `β` give different weights. -/
theorem lowerWeight_injective (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (ω : I → ℂˣ) :
    Function.Injective (lowerWeight C q ω) := fun β γ h => funext fun i => by
  simpa using congrFun (rootWeight_injective hC hq (mul_left_cancel h)) i

/-- The modes of `x^-_i` lower by `α_i`. -/
theorem xMinus_apply_mem_lowerSpace {i : I} {r : ℤ}
    (hm : toLoop C q (x C q (-1) i r) ∈ borel C q) {ω : I → ℂˣ} {β : I → ℕ} {w : V}
    (hw : w ∈ lowerSpace C q V ω β) :
    xMinus C q V i r w ∈ lowerSpace C q V ω (β + Pi.single i 1) := by
  rw [lowerSpace, lowerWeight_add,
    show (fun a => ((Pi.single i 1 : I → ℕ) a : ℤ)) = Pi.single i 1 from
      funext fun a => by simp [Pi.single_apply]]
  exact xMinus_apply_mem_weightSpace hm hw

/-- The iterated brackets lower by their height. -/
theorem lowerWord_apply_mem_lowerSpace {l : List I} {j : I}
    (hm : lowerWord C q l j ∈ borel C q) {ω : I → ℂˣ} {β : I → ℕ} {w : V}
    (hw : w ∈ lowerSpace C q V ω β) :
    act C q V (lowerWord C q l j) w ∈ lowerSpace C q V ω (β + wordHeight l j) := by
  rw [lowerSpace, lowerWeight_add, natCast_wordHeight]
  exact act_apply_mem_weightSpace hm (fun i => mem_adWeight.1 (lowerWord_mem_adWeight l j) i) hw

/-- The modes of `x^+_l` raise by `α_l`. -/
theorem xPlus_apply_mem_lowerSpace {l : I} {r : ℤ} (hm : toLoop C q (x C q 1 l r) ∈ borel C q)
    {ω : I → ℂˣ} {β : I → ℕ} (hl : Pi.single l 1 ≤ β) {w : V}
    (hw : w ∈ lowerSpace C q V ω β) :
    xPlus C q V l r w ∈ lowerSpace C q V ω (β - Pi.single l 1) := by
  have h : lowerWeight C q ω β * rootWeight C q (Pi.single l 1) =
      lowerWeight C q ω (β - Pi.single l 1) := by
    nth_rw 1 [← tsub_add_cancel_of_le hl]
    rw [lowerWeight_add, mul_assoc, ← rootWeight_add,
      show (fun a => ((Pi.single l 1 : I → ℕ) a : ℤ)) = Pi.single l 1 from
        funext fun a => by simp [Pi.single_apply], neg_add_cancel, rootWeight_zero, mul_one]
  rw [lowerSpace, ← h]
  exact xPlus_apply_mem_weightSpace hm hw

/-- An independent family is the only family below it with the same sum. -/
theorem le_of_iSupIndep_of_iSup_eq_top {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {W F : ι → Submodule R M} (hW : iSupIndep W) (hFW : ∀ a, F a ≤ W a) (hF : ⨆ a, F a = ⊤)
    (a : ι) : W a ≤ F a := by
  have h : W a = W a ⊓ (F a ⊔ ⨆ (b) (_ : b ≠ a), F b) := by
    rw [← iSup_split_single F a, hF, inf_top_eq]
  rw [h, inf_comm, sup_inf_assoc_of_le _ (hFW a)]
  refine sup_le le_rfl ?_
  refine le_trans (le_of_eq ?_) bot_le
  exact ((hW a).mono_right (iSup₂_mono fun b _ => hFW b)).symm.eq_bot

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
variable {ω : I → ℂˣ} {v : V} (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω)
  (hgen : ∀ w : V, ∃ g ∈ loweringPart C q, act C q V g v = w)

include hC hind hq hv hgen

omit hgen in
/-- The images lie in the weight space of their weight. -/
theorem image_le_lowerSpace (β : I → ℕ) :
    (if β = 0 then ℂ ∙ v else ⊥) ⊔ lowerImage C q V ω β ≤ lowerSpace C q V ω β := by
  refine sup_le ?_ (sup_le (iSup_le fun i => iSup_le fun hi => iSup_le fun r => ?_)
    (iSup_le fun p => ?_))
  · split_ifs with h
    · subst h
      simpa [lowerSpace, Submodule.span_le] using hv
    · exact bot_le
  · rintro _ ⟨w, hw', rfl⟩
    have hmem := xMinus_apply_mem_lowerSpace
      (xMinus_mem_borel hC hind hq i (r := (r + 1 : ℕ)) (by omega)) hw'
    rwa [tsub_add_cancel_of_le hi] at hmem
  · rintro _ ⟨w, hw', rfl⟩
    have hmem := lowerWord_apply_mem_lowerSpace
      (lowerWord_mem_borel hC hind hq p.1.1 p.1.2) hw'
    rwa [tsub_add_cancel_of_le p.2] at hmem

/-- The line of `v` and the images under the generators of the lowering part make up `V`. -/
theorem iSup_image_eq_top :
    ⨆ β : I → ℕ, ((if β = 0 then ℂ ∙ v else ⊥) ⊔ lowerImage C q V ω β) = ⊤ := by
  set F : (I → ℕ) → Submodule ℂ V := fun β =>
    (if β = 0 then ℂ ∙ v else ⊥) ⊔ lowerImage C q V ω β with hF
  have hFW : ∀ β, F β ≤ lowerSpace C q V ω β := image_le_lowerSpace hC hind hq hv
  have hvN : v ∈ ⨆ β, F β := Submodule.mem_iSup_of_mem (0 : I → ℕ)
    (Submodule.mem_sup_left (by simp [Submodule.mem_span_singleton_self]))
  have hGb : loweringPart C q ≤ borel C q := loweringPart_le_borel hC hind hq
  suffices h : ∀ g ∈ loweringPart C q, ∀ w ∈ ⨆ β, F β, act C q V g w ∈ ⨆ β, F β by
    refine Submodule.eq_top_iff'.2 fun w => ?_
    obtain ⟨g, hg, rfl⟩ := hgen w
    exact h g hg v hvN
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem y hy =>
    intro w hw'
    have hle : (⨆ β, F β).map (act C q V y) ≤ ⨆ β, F β := by
      rw [Submodule.map_iSup]
      refine iSup_le fun β => (Submodule.map_mono (hFW β)).trans ?_
      rcases hy with ⟨i, r, hr, rfl⟩ | ⟨l, j, rfl⟩
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = (m + 1 : ℕ) := ⟨(r - 1).toNat, by omega⟩
        refine le_trans ?_ (le_iSup F (β + Pi.single i 1))
        refine le_trans ?_ (le_sup_right.trans' (le_sup_left.trans'
          (le_iSup₂_of_le i (le_add_self) (le_iSup_of_le m le_rfl))))
        rw [add_tsub_cancel_right]
        rfl
      · refine le_trans ?_ (le_iSup F (β + wordHeight l j))
        refine le_trans ?_ (le_sup_right.trans' (le_sup_right.trans'
          (le_iSup_of_le ⟨(l, j), le_add_self⟩ le_rfl)))
        rw [add_tsub_cancel_right]
    exact hle (Submodule.mem_map_of_mem hw')
  | algebraMap c =>
    intro w hw'
    rw [Algebra.algebraMap_eq_smul_one, act_smul c (one_mem _), act_one]
    exact Submodule.smul_mem _ c hw'
  | add a b ha hb iha ihb =>
    intro w hw'
    rw [act_add (hGb ha) (hGb hb)]
    exact add_mem (iha w hw') (ihb w hw')
  | mul a b ha hb iha ihb =>
    intro w hw'
    rw [act_mul (hGb ha) (hGb hb)]
    exact iha _ (ihb w hw')

/-- The weight spaces `ω ᾱ^{-β}` are spanned by the images of the higher ones. -/
theorem lowerSpace_le_image (β : I → ℕ) :
    lowerSpace C q V ω β ≤ (if β = 0 then ℂ ∙ v else ⊥) ⊔ lowerImage C q V ω β := by
  refine le_of_iSupIndep_of_iSup_eq_top
    (W := lowerSpace C q V ω)
    ((iSupIndep_weightSpace C q V).comp (lowerWeight_injective hC hq ω))
    (image_le_lowerSpace hC hind hq hv) (iSup_image_eq_top hC hind hq hv hgen) β

/-- The weight spaces below `ω` make up `V`. -/
theorem iSup_lowerSpace_eq_top : ⨆ β, lowerSpace C q V ω β = ⊤ := by
  exact top_unique ((iSup_image_eq_top hC hind hq hv hgen).ge.trans
    (iSup_mono (image_le_lowerSpace hC hind hq hv)))

/-- The other weight spaces are zero. -/
theorem weightSpace_eq_bot_of_forall_ne {μ : I → ℂˣ} (hμ : ∀ β, μ ≠ lowerWeight C q ω β) :
    QuantumAffine.Borel.weightSpace C q V μ = ⊥ := by
  have h : ⨆ β, lowerSpace C q V ω β ≤
      ⨆ (ν) (_ : ν ≠ μ), QuantumAffine.Borel.weightSpace C q V ν :=
    iSup_le fun β => le_iSup₂_of_le (lowerWeight C q ω β) (hμ β).symm le_rfl
  rw [iSup_lowerSpace_eq_top hC hind hq hv hgen] at h
  have := (iSupIndep_weightSpace C q V μ).mono_right h
  rwa [disjoint_top] at this

/-- The modes of `x^+_l` kill the weight spaces without `α_l`. -/
theorem xPlus_lowerSpace_eq_zero {l : I} (m : ℕ) {β : I → ℕ} (hl : ¬ Pi.single l 1 ≤ β) {w : V}
    (hw : w ∈ lowerSpace C q V ω β) : xPlus C q V l m w = 0 := by
  have h := xPlus_apply_mem_weightSpace
    (xPlus_mem_borel hC hind hq l (Int.natCast_nonneg m)) hw
  rw [weightSpace_eq_bot_of_forall_ne hC hind hq hv hgen fun γ hγ => hl ?_, Submodule.mem_bot] at h
  · exact h
  · rw [lowerWeight, lowerWeight, mul_assoc, mul_right_inj, ← rootWeight_add] at hγ
    intro a
    have := congrFun (rootWeight_injective hC hq hγ) a
    by_cases ha : a = l
    · subst ha
      simp at this ⊢
      omega
    · simp [ha]

variable {Ψ : I → PowerSeries ℂ}
  (hψ : ∀ i (n : ℕ), phiPlus C q V i n v = PowerSeries.coeff n (Ψ i) • v)
  (hrat : ∀ i, (fun n => PowerSeries.coeff n (Ψ i)) ∈ recurrent ℂ ℂ)
  (hzero : ∀ β : I → ℕ, β ≠ 0 → ∀ w ∈ lowerSpace C q V ω β,
    (∀ (i : I) (m : ℕ), xPlus C q V i m w = 0) → w = 0)

/-- A weight space is finite-dimensional when the `x^-_{i,r+1}` from the higher ones span
finite-dimensional spaces. -/
theorem finite_lowerSpace_of_lt {β : I → ℕ}
    (hfin : ∀ γ, γ < β → Module.Finite ℂ (lowerSpace C q V ω γ))
    (hX : ∀ γ, γ < β → ∀ i, (fun r : ℕ =>
      xMinus C q V i (r + 1 : ℕ) ∘ₗ (lowerSpace C q V ω γ).subtype) ∈ recurrent ℂ _) :
    Module.Finite ℂ (lowerSpace C q V ω β) := by
  suffices hfg : ((if β = 0 then ℂ ∙ v else ⊥) ⊔ lowerImage C q V ω β).FG by
    have := Module.Finite.iff_fg.2 hfg
    exact Submodule.finiteDimensional_of_le (lowerSpace_le_image hC hind hq hv hgen β)
  refine (?_ : Submodule.FG _).sup (Submodule.FG.sup ?_ ?_)
  · split_ifs
    exacts [Submodule.fg_span_singleton v, Submodule.fg_bot]
  · refine Submodule.fg_iSup _ fun i => ?_
    by_cases hi : Pi.single i 1 ≤ β
    · rw [iSup_pos hi]
      set γ := β - Pi.single i 1 with hγ
      have hlt : γ < β := by
        refine lt_of_le_of_ne tsub_le_self fun h => ?_
        have hi' := hi i
        have := congrFun h i
        simp only [hγ, Pi.sub_apply, Pi.single_eq_same] at this hi'
        omega
      have := hfin γ hlt
      set a : ℕ → (lowerSpace C q V ω γ →ₗ[ℂ] V) := fun r =>
        xMinus C q V i (r + 1 : ℕ) ∘ₗ (lowerSpace C q V ω γ).subtype with ha
      have := finiteDimensional_span_of_recurrent (hX γ hlt i)
      have hfg : (Submodule.map₂ LinearMap.id (Submodule.span ℂ (Set.range a))
          (⊤ : Submodule ℂ (lowerSpace C q V ω γ))).FG :=
        Submodule.FG.map₂ _ (Module.Finite.iff_fg.1 this) Module.Finite.fg_top
      have := Module.Finite.iff_fg.2 hfg
      refine Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (S₂ := Submodule.map₂
        (LinearMap.id : (lowerSpace C q V ω γ →ₗ[ℂ] V) →ₗ[ℂ] _)
        (Submodule.span ℂ (Set.range a)) ⊤) (iSup_le fun r => ?_))
      rintro _ ⟨w, hw, rfl⟩
      exact Submodule.apply_mem_map₂ (LinearMap.id : (lowerSpace C q V ω γ →ₗ[ℂ] V) →ₗ[ℂ] _)
        (m := a r) (n := (⟨w, hw⟩ : lowerSpace C q V ω γ))
        (Submodule.subset_span ⟨r, rfl⟩) Submodule.mem_top
    · rw [iSup_neg hi]
      exact Submodule.fg_bot
  · have : Finite {p : List I × I // wordHeight p.1 p.2 ≤ β} := by
      refine Set.Finite.to_subtype (((List.finite_length_le I (∑ a, β a)).prod
        (Set.finite_univ (α := I))).subset ?_)
      rintro ⟨l, j⟩ hlj
      refine ⟨?_, Set.mem_univ _⟩
      change l.length ≤ ∑ a, β a
      calc l.length = ∑ a, l.count a := by
            rw [← Multiset.coe_card, ← Multiset.sum_count_eq_card (s := Finset.univ)
              (fun a _ => Finset.mem_univ a)]
            simp only [Multiset.coe_count]
        _ ≤ ∑ a, β a := Finset.sum_le_sum fun a _ => le_trans (Nat.le_add_right _ _) (hlj a)
    refine Submodule.fg_iSup _ fun p => ?_
    have := hfin (β - wordHeight p.1.1 p.1.2) <| by
      refine lt_of_le_of_ne tsub_le_self fun h => ?_
      have h' := p.2 p.1.2
      have := congrFun h p.1.2
      simp only [Pi.sub_apply, wordHeight, if_true] at this h'
      omega
    exact (Module.Finite.iff_fg.1 this).map _

include hψ hrat hzero

/-- **Finiteness and recurrence on every weight space**, by induction from the top. -/
theorem finite_and_recurrent (β : I → ℕ) :
    Module.Finite ℂ (lowerSpace C q V ω β) ∧
      (∀ j, (fun n : ℕ => phiPlus C q V j n ∘ₗ (lowerSpace C q V ω β).subtype) ∈
        recurrent ℂ (lowerSpace C q V ω β →ₗ[ℂ] V)) ∧
      ∀ i, (fun r : ℕ => xMinus C q V i (r + 1 : ℕ) ∘ₗ (lowerSpace C q V ω β).subtype) ∈
        recurrent ℂ (lowerSpace C q V ω β →ₗ[ℂ] V) := by
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  have hxp : ∀ i (m : ℕ), toLoop C q (x C q 1 i m) ∈ borel C q :=
    fun i m => xPlus_mem_borel hC hind hq i (Int.natCast_nonneg m)
  have hxm : ∀ i (r : ℕ), toLoop C q (x C q (-1) i (r + 1 : ℕ)) ∈ borel C q :=
    fun i r => xMinus_mem_borel hC hind hq i (by omega)
  have hφ : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q :=
    fun i m => phi_mem_borel hC hind hq i m
  have hlt : ∀ l, Pi.single l 1 ≤ β → β - Pi.single l 1 < β := fun l hl => by
    refine lt_of_le_of_ne tsub_le_self fun h => ?_
    have hl' := hl l
    have := congrFun h l
    simp only [Pi.sub_apply, Pi.single_eq_same] at this hl'
    omega
  have hW : Module.Finite ℂ (lowerSpace C q V ω β) :=
    finite_lowerSpace_of_lt hC hind hq hv hgen (fun γ h => (ih γ h).1) fun γ h => (ih γ h).2.2
  set W := lowerSpace C q V ω β with hWdef
  -- the restriction of the `φ^+` to the weight space
  let Φ : I → ℕ → Module.End ℂ W := fun j n => (phiPlus C q V j n).restrict
    fun w hw => QChar.phiPlus_mem_weightSpace hφ (j, n) hw
  have hΦrec : ∀ j, (fun n : ℕ => phiPlus C q V j n ∘ₗ W.subtype) ∈
      recurrent ℂ (W →ₗ[ℂ] V) := by
    intro j
    by_cases hβ : β = 0
    · subst hβ
      have hline : ∀ w : W, ∃ c : ℂ, c • v = (w : V) := fun w => by
        have h := lowerSpace_le_image hC hind hq hv hgen 0 w.2
        have hbot : lowerImage C q V ω 0 = ⊥ := by
          refine eq_bot_iff.2 (sup_le (iSup₂_le fun i hi => ?_) (iSup_le fun p => ?_))
          · exact absurd (hi i) (by simp)
          · exact absurd (p.2 p.1.2) (by simp [wordHeight])
        rw [if_pos rfl, hbot, sup_bot_eq] at h
        exact Submodule.mem_span_singleton.1 h
      have heq : (fun n : ℕ => phiPlus C q V j n ∘ₗ W.subtype) =
          fun n => LinearMap.toSpanSingleton ℂ _ W.subtype (PowerSeries.coeff n (Ψ j)) := by
        funext n
        ext w
        obtain ⟨c, hc⟩ := hline w
        simp [← hc, hψ j n, smul_comm c]
      rw [heq]
      exact map_mem_recurrent _ (hrat j)
    · -- the images under every `x^+_{l,s}` are recurrent
      have hcomp : ∀ (l : I) (s : ℕ),
          (fun n : ℕ => (xPlus C q V l s ∘ₗ W.subtype) ∘ₗ Φ j n) ∈ recurrent ℂ (W →ₗ[ℂ] V) := by
        intro l
        by_cases hl : Pi.single l 1 ≤ β
        swap
        · intro s
          have h0 : xPlus C q V l s ∘ₗ W.subtype = 0 := LinearMap.ext fun w =>
            xPlus_lowerSpace_eq_zero hC hind hq hv hgen s hl w.2
          simp only [h0, LinearMap.zero_comp]
          exact zero_mem _
        obtain ⟨hfin', hΦ', -⟩ := ih _ (hlt l hl)
        set W' := lowerSpace C q V ω (β - Pi.single l 1) with hW'def
        let A : ℕ → (W →ₗ[ℂ] W') := fun s => (xPlus C q V l s).restrict
          fun w hw => xPlus_apply_mem_lowerSpace (hxp l s) hl hw
        let P' : Module.End ℂ W' := (phiPlus C q V l 1).restrict
          fun w hw => QChar.phiPlus_mem_weightSpace hφ (l, 1) hw
        set ν : ℂ := (lowerWeight C q ω β l : ℂ) with hν
        set t : ℂ := ((qPow C q l ^ C.cartan l l : ℂˣ) : ℂ) with ht
        let T : Module.End ℂ (W →ₗ[ℂ] W') := (ν * (t ^ 2 - 1))⁻¹ •
          (LinearMap.llcomp ℂ W W' W' P' - t • LinearMap.lcomp ℂ W' (Φ l 1))
        have ht1 : t ^ 2 - 1 ≠ 0 := fun h => not_isOfFinOrder_qPow hq l <| by
          refine isOfFinOrder_iff_pow_eq_one.2 ⟨4, by omega, ?_⟩
          rw [sub_eq_zero, ht, C.cartan_diag] at h
          ext
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
          simpa using h
        have hstep : ∀ s, A (s + 1) = T (A s) := by
          intro s
          ext w
          have h := LinearMap.congr_fun
            (phiPlus_exchange (V := V) hxp hφ l l 0 s) (w : V)
          have hk : phiPlus C q V l 0 (xPlus C q V l (s + 1 : ℕ) w) =
              (ν * t) • xPlus C q V l (s + 1 : ℕ) w := by
            rw [phiPlus_zero_apply, mem_weightSpace_iff.1
              (xPlus_apply_mem_weightSpace (hxp l (s + 1)) w.2) l, Pi.mul_apply, Units.val_mul]
            simp [hν, ht, rootWeight_apply, C.toWeight_apply, Pi.single_apply]
          have hk' : phiPlus C q V l 0 (w : V) = ν • (w : V) := by
            rw [phiPlus_zero_apply]
            exact mem_weightSpace_iff.1 w.2 l
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.mul_apply, zero_add, hk, hk',
            map_smul, ← ht] at h
          have hν0 : ν * (t ^ 2 - 1) ≠ 0 := mul_ne_zero (Units.ne_zero _) ht1
          simp only [T, A, P', Φ, LinearMap.smul_apply, LinearMap.sub_apply,
            LinearMap.llcomp_apply, LinearMap.lcomp_apply, Submodule.coe_smul,
            AddSubgroupClass.coe_sub, LinearMap.coe_restrict_apply]
          rw [eq_comm, inv_smul_eq_iff₀ hν0]
          change phiPlus C q V l 1 (xPlus C q V l s (w : V)) -
              t • xPlus C q V l s (phiPlus C q V l 1 (w : V)) =
            (ν * (t ^ 2 - 1)) • xPlus C q V l (s + 1 : ℕ) (w : V)
          linear_combination (norm := module) h
        have hA : ∀ s, A s = (T ^ s) (A 0) := fun s => by
          induction s with
          | zero => rfl
          | succ s ihs => rw [hstep, ihs, pow_succ', End.mul_apply]
        obtain ⟨Q, hQ, hQA⟩ : A ∈ recurrent ℂ (W →ₗ[ℂ] W') := by
          rw [funext hA]
          exact pow_apply_mem_recurrent T (A 0)
        refine mem_recurrent_of_exchange
          (g := fun s n => (xPlus C q V l s ∘ₗ W.subtype) ∘ₗ Φ j n)
          (Units.ne_zero (qPow C q j ^ C.cartan j l)) (fun s => ?_) hQ ?_
        · set b := ((qPow C q j ^ C.cartan j l : ℂˣ) : ℂ) with hb
          set e : ℕ → ℕ → (W →ₗ[ℂ] V) := fun k n =>
            LinearMap.lcomp ℂ V (A k) (phiPlus C q V j n ∘ₗ W'.subtype) with he
          have hmem : b • e (s + 1) - seqShift ℂ _ (e s) ∈ recurrent ℂ (W →ₗ[ℂ] V) :=
            sub_mem (Submodule.smul_mem _ b (map_mem_recurrent _ (hΦ' j)))
              (seqShift_mem_recurrent (map_mem_recurrent _ (hΦ' j)))
          convert hmem using 1
          funext n
          ext w
          have h := LinearMap.congr_fun
            (phiPlus_exchange (V := V) hxp hφ l j n s) (w : V)
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.mul_apply, ← hb] at h
          simp only [Φ, A, he, seqShift, Pi.sub_apply, Pi.smul_apply, LinearMap.funLeft_apply,
            LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
            LinearMap.lcomp_apply, Submodule.coe_subtype, LinearMap.coe_restrict_apply,
            Nat.succ_eq_add_one]
          change xPlus C q V l (s + 1 : ℕ) (phiPlus C q V j n (w : V)) -
              b • xPlus C q V l s (phiPlus C q V j (n + 1) (w : V)) =
            b • phiPlus C q V j n (xPlus C q V l (s + 1 : ℕ) (w : V)) -
              phiPlus C q V j (n + 1) (xPlus C q V l s (w : V))
          linear_combination (norm := module) h
        · funext n
          ext w
          have h : (Q.sum fun s c => c • A s) (Φ j n w) = 0 := by
            have := congrFun hQA 0
            simp only [aeval_seqShift_apply, zero_add, Pi.zero_apply] at this
            rw [this, LinearMap.zero_apply]
          have := congrArg Subtype.val h
          simp only [Polynomial.sum, LinearMap.sum_apply, LinearMap.smul_apply,
            AddSubmonoidClass.coe_finsetSum,
            Submodule.coe_smul, A, LinearMap.coe_restrict_apply, ZeroMemClass.coe_zero] at this
          simpa only [Polynomial.sum, Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply,
            LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype, Pi.zero_apply,
            LinearMap.zero_apply] using this
      have h := mem_recurrent_of_forall_apply (M := Module.End ℂ W) (N := W →ₗ[ℂ] V)
        (fun p : I × ℕ => LinearMap.llcomp ℂ W W V (xPlus C q V p.1 p.2 ∘ₗ W.subtype))
        (fun f hf => LinearMap.ext fun w => Subtype.ext <|
          hzero β hβ _ (f w).2 fun i m => LinearMap.congr_fun (hf (i, m)) w)
        (a := Φ j) fun p => hcomp p.1 p.2
      have h2 := map_mem_recurrent (LinearMap.llcomp ℂ W W V W.subtype) h
      exact h2
  refine ⟨hW, hΦrec, fun i => ?_⟩
  -- the currents of `x^-`
  choose Pφ hPφ hPφ0 using fun j => mem_recurrent.1 (hΦrec j)
  have hXl : ∀ l, ∃ P : ℂ[X], P ≠ 0 ∧ ∀ s : ℕ, aeval (seqShift ℂ (W →ₗ[ℂ] V)) P
      (fun r : ℕ => (xMinus C q V i (r + 1 : ℕ) ∘ₗ xPlus C q V l s) ∘ₗ W.subtype) = 0 := by
    intro l
    by_cases hl : Pi.single l 1 ≤ β
    · obtain ⟨P, hP, hP0⟩ := mem_recurrent.1 ((ih _ (hlt l hl)).2.2 i)
      refine ⟨P, hP, fun s => funext fun r => ?_⟩
      let A : W →ₗ[ℂ] lowerSpace C q V ω (β - Pi.single l 1) := (xPlus C q V l s).restrict
        fun w hw => xPlus_apply_mem_lowerSpace (hxp l s) hl hw
      have := map_aeval_seqShift (LinearMap.lcomp ℂ V A) P (fun r : ℕ =>
        xMinus C q V i (r + 1 : ℕ) ∘ₗ (lowerSpace C q V ω (β - Pi.single l 1)).subtype) r
      rw [hP0, Pi.zero_apply, map_zero] at this
      exact this.symm
    · refine ⟨1, one_ne_zero, fun s => ?_⟩
      have h0 : xPlus C q V l s ∘ₗ W.subtype = 0 := LinearMap.ext fun w =>
        xPlus_lowerSpace_eq_zero hC hind hq hv hgen s hl w.2
      simp only [LinearMap.comp_assoc, h0, LinearMap.comp_zero]
      exact map_zero _
  choose Px hPx hPx0 using hXl
  refine ⟨Pφ i * ∏ l, Px l, mul_ne_zero (hPφ i) (Finset.prod_ne_zero_iff.2 fun l _ => hPx l),
    funext fun r => LinearMap.ext fun w => ?_⟩
  set P := Pφ i * ∏ l, Px l with hP
  set a : ℕ → (W →ₗ[ℂ] V) := fun r : ℕ => xMinus C q V i (r + 1 : ℕ) ∘ₗ W.subtype with ha
  have hkill : ∀ (l : I) (s : ℕ), aeval (seqShift ℂ (W →ₗ[ℂ] V)) P
      (fun r => xPlus C q V l s ∘ₗ a r) = 0 := by
    intro l s
    set c : ℂ := if l = i then ((qPow C q l : ℂ) - ((qPow C q l)⁻¹ : ℂˣ))⁻¹ else 0 with hc
    have hsplit : (fun r => xPlus C q V l s ∘ₗ a r) =
        (fun r : ℕ => (xMinus C q V i (r + 1 : ℕ) ∘ₗ xPlus C q V l s) ∘ₗ W.subtype) +
          c • (seqShift ℂ _ ^ (s + 1)) (fun n : ℕ => phiPlus C q V i n ∘ₗ W.subtype) := by
      funext r
      ext w
      have h := LinearMap.congr_fun (xPlus_mul_xMinus (V := V) hxp hxm hφ l i s r) (w : V)
      simp only [End.mul_apply, LinearMap.add_apply] at h
      simp only [ha, LinearMap.comp_apply, Pi.add_apply, Pi.smul_apply, seqShift_pow_apply,
        LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_subtype, h]
      rw [hc]
      split_ifs with hli
      · subst hli
        rw [LinearMap.smul_apply, show s + (r + 1) = r + (s + 1) by omega]
      · simp
    rw [hsplit, map_add, map_smul, hP,
      ← Finset.mul_prod_erase Finset.univ Px (Finset.mem_univ l)]
    have h1 : aeval (seqShift ℂ (W →ₗ[ℂ] V)) (Pφ i * (Px l * ∏ x ∈ Finset.univ.erase l, Px x))
        (fun r : ℕ => (xMinus C q V i (r + 1 : ℕ) ∘ₗ xPlus C q V l s) ∘ₗ W.subtype) = 0 := by
      rw [← mul_assoc, mul_comm (Pφ i), mul_assoc, mul_comm (Px l), map_mul, End.mul_apply,
        hPx0 l s, map_zero]
    have h2 : aeval (seqShift ℂ (W →ₗ[ℂ] V)) (Pφ i * (Px l * ∏ x ∈ Finset.univ.erase l, Px x))
        ((seqShift ℂ _ ^ (s + 1)) (fun n : ℕ => phiPlus C q V i n ∘ₗ W.subtype)) = 0 := by
      rw [← aeval_X_pow (R := ℂ) (seqShift ℂ (W →ₗ[ℂ] V)), ← End.mul_apply, ← map_mul,
        mul_assoc, mul_comm, map_mul, End.mul_apply, hPφ0 i, map_zero]
    rw [h1, h2, smul_zero, add_zero]
  have hne : β + Pi.single i 1 ≠ 0 := fun h => by simpa using congrFun h i
  refine hzero _ hne _ ?_ fun l s => ?_
  · rw [aeval_seqShift_apply, Polynomial.sum, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (xMinus_apply_mem_lowerSpace (hxm i _) w.2)
  · have := congrArg (fun f : W →ₗ[ℂ] V => f w)
      (map_aeval_seqShift (LinearMap.llcomp ℂ W V V (xPlus C q V l s)) P a r)
    refine this.trans ?_
    have h0 := congrFun (hkill l s) r
    exact LinearMap.congr_fun h0 w

/-- **Every weight space is finite-dimensional.** -/
theorem finite_weightSpace_of_rational (μ : I → ℂˣ) :
    Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q V μ) := by
  by_cases h : ∃ β, μ = lowerWeight C q ω β
  · obtain ⟨β, rfl⟩ := h
    exact (finite_and_recurrent hC hind hq hv hgen hψ hrat hzero β).1
  · rw [weightSpace_eq_bot_of_forall_ne hC hind hq hv hgen (not_exists.1 h)]
    infer_instance

/-- **A rational highest ℓ-weight gives an object of category `O`.** -/
theorem isCategoryO_of_rational : QuantumAffine.Borel.IsCategoryO C q V := by
  refine ⟨top_unique ((iSup_lowerSpace_eq_top hC hind hq hv hgen).ge.trans
    (iSup_le fun β => le_iSup (QuantumAffine.Borel.weightSpace C q V) _)),
    finite_weightSpace_of_rational hC hind hq hv hgen hψ hrat hzero, {ω}, fun μ hμ => ?_⟩
  obtain ⟨β, rfl⟩ : ∃ β, μ = lowerWeight C q ω β := by
    by_contra h
    exact hμ (weightSpace_eq_bot_of_forall_ne hC hind hq hv hgen (not_exists.1 h))
  exact ⟨ω, Finset.mem_singleton_self ω, β, by
    rw [lowerWeight, rootWeight_neg, rootWeight_natCast, Finset.prod_inv_distrib]⟩

omit hv hgen hψ hrat hzero in
/-- **The simple module of a rational highest ℓ-weight lies in category `O`.** -/
theorem IsSimpleOfLWeight.isCategoryO (hΨ : QuantumAffine.Borel.IsRationalLWeight Ψ)
    (hV : QuantumAffine.Borel.IsSimpleOfLWeight C q V Ψ) :
    QuantumAffine.Borel.IsCategoryO C q V := by
  obtain ⟨hsimple, hh⟩ := hV
  have := IsSimpleModule.nontrivial (borel C q) V
  obtain ⟨ω, v, hv0, hspan, -, hv, hx, hψ, htop⟩ := exists_highestVector hC hind hq hh
  have hgen : ∀ w : V, ∃ g ∈ loweringPart C q, act C q V g v = w := fun w => by
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1
      (hspan.symm ▸ Submodule.mem_top : w ∈ Submodule.span (borel C q) {v})
    obtain ⟨g, hg, he⟩ := exists_act_eq_act_loweringPart hC hind hq (fun i => hx i 0)
      (fun i n => ⟨_, hψ i n⟩) b.2
    exact ⟨g, hg, by rw [← he, act_coe]; rfl⟩
  have hrat : ∀ i, (fun n => PowerSeries.coeff n (Ψ i)) ∈ recurrent ℂ ℂ :=
    fun i => (coeff_mem_recurrent_iff (Ψ i)).2 (hΨ i).2
  have hzero : ∀ β : I → ℕ, β ≠ 0 → ∀ w ∈ lowerSpace C q V ω β,
      (∀ (i : I) (m : ℕ), xPlus C q V i m w = 0) → w = 0 := fun β hβ w hw hk =>
    eq_zero_of_forall_xPlus hC hind hq hv0 hv htop
      (fun h => hβ (lowerWeight_injective hC hq ω (h.trans (lowerWeight_zero ω).symm))) hw hk
  exact isCategoryO_of_rational hC hind hq hv hgen hψ hrat hzero

end GarsideBaxter.Borel
