/-
Type one modules detect the radical of the form of the affine datum.
-/
import Canon.Lemmas.GarsideBaxter.Loop.TypeOneLetters
import Canon.Lemmas.QuantumAffine.TrivialModule
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Type one modules detect the radical of the affine form

A combination of normal words `∑ μ, x_μ k^μ` that kills all type one modules has every `x_μ` in
the radical of Lusztig's form of the affine datum: the components of the coproduct along
`1 ⊗ e_a` are skew derivatives, and the weights separate the torus.  In particular every relation
of the affine letters lies in the radical, and the square of a letter is not zero.

## Main statements

* `GarsideBaxter.Loop.killedWords_le_radical`, `mem_radical_of_forall_typeOne`.
* `GarsideBaxter.Loop.mem_radical_of_eval_eq_zero`.
* `GarsideBaxter.Loop.nodeLetter_mul_self_ne_zero`.
-/

open Module Finsupp TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open GarsideBaxter.Presentation

namespace GarsideBaxter.Loop

open Borel (borelEnd)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (p : {p : List I × I // IsHighestRootPath C p.1 p.2})

/-- The combinations of affine letters that act as zero on every type one module. -/
noncomputable def killedWords : Submodule ℂ (List (Option I) →₀ ℂ) :=
  ⨅ V : TypeOneModule C q, LinearMap.ker (Words.eval (letterEnd p V))

variable {p}

/-- Membership of `killedWords`. -/
theorem mem_killedWords {u : List (Option I) →₀ ℂ} :
    u ∈ killedWords (q := q) p ↔ ∀ V : TypeOneModule C q, Words.eval (letterEnd p V) u = 0 := by
  simp [killedWords]

omit [Fintype I] [DecidableEq I] in
/-- A map on a type one module that vanishes on the weight vectors is zero. -/
theorem end_eq_zero_of_weight {V : TypeOneModule C q} {f : End ℂ V}
    (h : ∀ y, ∀ v ∈ weightSpace C q V y, f v = 0) : f = 0 := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ y, weightSpace C q V y := V.typeOne.2 ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem y v hv => exact h y v hv
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]; simp

/-- Normal words on a weight vector. -/
theorem borelEnd_normalEval_apply {V : TypeOneModule C q} {y : I → ℤ} {v : V}
    (hv : v ∈ weightSpace C q V y) (x : (I → ℤ) →₀ List (Option I) →₀ ℂ) :
    borelEnd V (normalEval (GarsideBaxter.Borel.nodeLetter p) (Transfer.torus C q) x) v =
      x.sum fun μ u => ((q ^ C.form μ y : ℂˣ) : ℂ) • Words.eval (letterEnd p V) u v := by
  rw [map_normalEval]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, hx, hx', Finsupp.sum_add_index' (by simp)]
    intro μ u u'
    simp [smul_add]
  | single μ u =>
    rw [normalEval_single, End.mul_apply, torus_smul hv, map_smul,
      Finsupp.sum_single_index (by simp)]
    rfl

omit [Fintype I] [DecidableEq I] in
/-- The characters `n ↦ q ^ (g, n)` of the dominant weights are distinct. -/
theorem form_natCast_injective [Fintype I] (hq : ¬ IsOfFinOrder q) {g g' : I → ℤ}
    (h : ∀ n : I → ℕ, q ^ C.form g (fun i => (n i : ℤ)) = q ^ C.form g' fun i => (n i : ℤ)) :
    g = g' := by
  classical
  funext i
  have h' : C.form g (fun m => ((Pi.single i 1 : I → ℕ) m : ℤ)) =
      C.form g' (fun m => ((Pi.single i 1 : I → ℕ) m : ℤ)) :=
    injective_zpow_iff_not_isOfFinOrder.2 hq (h _)
  simp [CartanDatum.form, Pi.single_apply, (C.d_pos i).ne'] at h'
  exact h'

/-- Vectors indexed by a lattice element and a word, of weight the root of the word: if all their
sums twisted by the dominant characters of the total degree vanish, so does each fibre. -/
theorem sum_fibre_eq_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {V : TypeOneModule C q}
    {z : I → ℤ} {S : Finset ((I → ℤ) × List (Option I))}
    {f : (I → ℤ) × List (Option I) → V}
    (hy : ∀ n : I → ℕ, ∑ s ∈ S,
      ((q ^ C.form (s.1 + wordRoot C s.2) (fun i => (n i : ℤ)) : ℂˣ) : ℂ) • f s = 0)
    (hf : ∀ s, f s ∈ weightSpace C q V (z + C.toWeight (wordRoot C s.2))) (g μ₀ : I → ℤ) :
    ∑ s ∈ S.filter (fun s => s.1 + wordRoot C s.2 = g ∧ s.1 = μ₀), f s = 0 := by
  classical
  set γ : (I → ℤ) × List (Option I) → (I → ℤ) := fun s => s.1 + wordRoot C s.2
  set S' := S.filter (fun s => γ s = g)
  have hchar : ∑ s ∈ S', f s = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ψ
    let χ : (I → ℤ) → Multiplicative (I → ℕ) →* ℂ := fun g =>
      { toFun := fun n => ((q ^ C.form g (fun i => (n.toAdd i : ℤ)) : ℂˣ) : ℂ)
        map_one' := by simp [CartanDatum.form]
        map_mul' := fun n m => by
          rw [← Units.val_mul, ← zpow_add, ← C.form_add_right]
          rfl }
    have hχ : Function.Injective χ := fun g g' h => form_natCast_injective hq fun n =>
      Units.ext (DFunLike.congr_fun h (Multiplicative.ofAdd n))
    have hli := (linearIndependent_monoidHom (Multiplicative (I → ℕ)) ℂ).comp χ hχ
    by_cases hg : g ∈ S.image γ
    · exact linearIndependent_iff'.1 hli (S.image γ)
        (fun g => ψ (∑ s ∈ S.filter (fun s => γ s = g), f s)) (funext fun n => by
          have hn := congrArg ψ (hy n.toAdd)
          rw [map_zero, ← Finset.sum_fiberwise_of_maps_to (g := γ) (fun s hs =>
            Finset.mem_image_of_mem γ hs), map_sum] at hn
          rw [Finset.sum_apply]
          refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) hn
          simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, χ, MonoidHom.coe_mk,
            OneHom.coe_mk, map_sum, Finset.sum_mul, map_smul]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [← (Finset.mem_filter.1 hs).2, mul_comm]) g hg
    · rw [show S' = ∅ from
        Finset.filter_eq_empty_iff.2 fun s hs h => hg (Finset.mem_image.2 ⟨s, hs, h⟩)]
      simp
  set T := insert μ₀ (S'.image Prod.fst)
  set h : (I → ℤ) → V := fun μ => ∑ s ∈ S'.filter (fun s => s.1 = μ), f s
  have hmem : ∀ μ ∈ T, h μ ∈ weightSpace C q V (z + C.toWeight (g - μ)) := fun μ _ => by
    refine sum_mem fun s hs => ?_
    simp only [S', Finset.mem_filter] at hs
    have hg : wordRoot C s.2 = g - μ := by rw [← hs.1.2, ← hs.2]; simp [γ]
    exact hg ▸ hf s
  have hinj : Function.Injective fun μ => z + C.toWeight (g - μ) := fun μ μ' h => by
    simpa using hC.toWeight_injective (add_left_cancel h)
  have hsum : ∑ μ ∈ T, h μ = 0 := by
    refine Eq.trans ?_ hchar
    exact Finset.sum_fiberwise_of_maps_to (fun s hs =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hs)) f
  have h0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
    ((iSupIndep_typeOne hq V).comp hinj) T h hmem hsum μ₀ (Finset.mem_insert_self _ _)
  simpa only [h, S', Finset.filter_filter] using h0

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  (hpath : GarsideBaxter.Borel.PathsProportional C q)
include hC hind hq hpath

/-- Normal words killing all type one modules kill the twisted tensor products. -/
theorem eval_tensorLetter_eq_zero {x : (I → ℤ) →₀ List (Option I) →₀ ℂ}
    (hx : ∀ V : TypeOneModule C q,
      borelEnd V (normalEval (GarsideBaxter.Borel.nodeLetter p) (Transfer.torus C q) x) = 0)
    {V W : TypeOneModule C q} {z y : I → ℤ} {v : V} {w : W} (hv : v ∈ weightSpace C q V z)
    (hw : w ∈ weightSpace C q W y) (b : ℂˣ) :
    Words.eval (tensorLetter (letterEnd p V) (letterEnd p W) (nodeKEnd W) b)
      (x.sum fun μ u => ((q ^ C.form μ (z + y) : ℂˣ) : ℂ) • u) (v ⊗ₜ w) = 0 := by
  obtain ⟨T, φ, hφ, hwt⟩ := exists_tensor_twist p hC hind hq hpath V W b
  apply φ.injective
  rw [map_zero]
  refine (LinearMap.congr_fun (comp_eval_of_intertwines hφ _) (v ⊗ₜ w)).trans ?_
  have h := LinearMap.congr_fun (hx T) (φ (v ⊗ₜ w))
  rw [borelEnd_normalEval_apply (hwt z y v w hv hw)] at h
  rw [map_finsuppSum, LinearMap.comp_apply, Finsupp.sum, LinearMap.sum_apply]
  simpa [Finsupp.sum] using h

/-- A killed combination kills the twisted tensor products. -/
theorem eval_tensorLetter_of_killed {u : List (Option I) →₀ ℂ} (hu : u ∈ killedWords (q := q) p)
    {V W : TypeOneModule C q} {z y : I → ℤ} {v : V} {w : W} (hv : v ∈ weightSpace C q V z)
    (hw : w ∈ weightSpace C q W y) (b : ℂˣ) :
    Words.eval (tensorLetter (letterEnd p V) (letterEnd p W) (nodeKEnd W) b) u (v ⊗ₜ w) = 0 := by
  have h := eval_tensorLetter_eq_zero hC hind hq hpath (x := single (0 : I → ℤ) u) (fun U => by
    rw [normalEval_single, Transfer.torus_zero, mul_one, Words.map_eval]
    exact mem_killedWords.1 hu U) hv hw b
  simpa [C.form_zero_left] using h

/-- The diagonal operators of the weights that occur preserve the killed combinations. -/
theorem charTwist_mem_killedWords {W : TypeOneModule C q} {y : I → ℤ} {w : W}
    (hw : w ∈ weightSpace C q W y) (hne : w ≠ 0) {u : List (Option I) →₀ ℂ}
    (hu : u ∈ killedWords (q := q) p) : charTwist C q y u ∈ killedWords (q := q) p :=
  mem_killedWords.2 fun _ => end_eq_zero_of_weight fun _ v hv =>
    eval_charTwist_eq_zero (hC := hC) (hind := hind) letterEnd_mem_weightSpace nodeKEnd_apply
      (iSupIndep_typeOne hq W) hw hne v fun b =>
        eval_tensorLetter_of_killed hC hind hq hpath hu hv hw b

/-- The skew derivatives preserve the killed combinations. -/
theorem derL_mem_killedWords (a : Option I) {u : List (Option I) →₀ ℂ}
    (hu : u ∈ killedWords (q := q) p) :
    Words.derL q (affineDatum hC hind) a u ∈ killedWords (q := q) p := by
  classical
  obtain ⟨W, y, w, hw, hne⟩ := exists_letterEnd_ne_zero p hC hind hq a
  set d := Words.derL q (affineDatum hC hind) a u
  set T := charTwist C q y
  have hT : T d ∈ killedWords (q := q) p :=
    mem_killedWords.2 fun V => end_eq_zero_of_weight fun z v hv =>
      eval_charTwist_derL_eq_zero letterEnd_mem_weightSpace nodeKEnd_apply (iSupIndep_typeOne hq W)
        hw a hne v fun b => eval_tensorLetter_of_killed hC hind hq hpath hu hv hw b
  have hTapply : ∀ (z : List (Option I) →₀ ℂ) r,
      T z r = ((q ^ C.form (wordRoot C r) y : ℂˣ) : ℂ) * z r := fun z r => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z z' hz hz' => simp [map_add, hz, hz', mul_add]
    | single m c =>
      simp only [T, charTwist_single, Finsupp.single_apply]
      split_ifs with h
      · subst h; ring
      · simp
  have hinj : Function.Injective T := fun z z' h => Finsupp.ext fun r => by
    have h' := DFunLike.congr_fun h r
    rw [hTapply, hTapply] at h'
    exact mul_left_cancel₀ (Units.ne_zero _) h'
  -- the killed combinations on the support of `d` form a finite-dimensional stable space
  set J := killedWords (q := q) p ⊓ Finsupp.supported ℂ ℂ (↑d.support : Set (List (Option I)))
  have hsupp : ∀ z : List (Option I) →₀ ℂ,
      z ∈ Finsupp.supported ℂ ℂ (↑d.support : Set (List (Option I))) →
        T z ∈ Finsupp.supported ℂ ℂ (↑d.support : Set (List (Option I))) := fun z hz =>
    (Finsupp.mem_supported' ℂ _).2 fun r hr => by
      rw [hTapply, (Finsupp.mem_supported' ℂ _).1 hz r hr, mul_zero]
  have hw' : w ≠ 0 := fun h => hne (by rw [h, map_zero])
  have hle : J.map T ≤ J := by
    rintro _ ⟨z, ⟨hzJ, hzS⟩, rfl⟩
    exact ⟨charTwist_mem_killedWords hC hind hq hpath hw hw' hzJ, hsupp z hzS⟩
  have : FiniteDimensional ℂ
      (Finsupp.supported ℂ ℂ (↑d.support : Set (List (Option I)))) :=
    Module.Finite.equiv
      (Finsupp.supportedEquivFinsupp (↑d.support : Set (List (Option I)))).symm
  have hfin : FiniteDimensional ℂ J := Submodule.finiteDimensional_of_le (inf_le_right : J ≤ _)
  have heq : J.map T = J := Submodule.eq_of_le_of_finrank_eq hle
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective T hinj J)).symm
  have hd : T d ∈ J := ⟨hT, hsupp d ((Finsupp.mem_supported ℂ d).2 subset_rfl)⟩
  rw [← heq] at hd
  obtain ⟨z, ⟨hz, -⟩, hzd⟩ := hd
  exact hinj hzd ▸ hz

omit hC hind hq hpath in
/-- The empty word is not in a killed combination. -/
theorem killedWords_apply_nil {u : List (Option I) →₀ ℂ} (hu : u ∈ killedWords (q := q) p) :
    u [] = 0 := by
  obtain ⟨V, hV1, hV⟩ := exists_isTrivialModule (C := C) (q := q)
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    exact exists_ne 0
  have hzero : ∀ (a : Option I) (t : V), letterEnd p V a t = 0 := by
    intro a t
    cases a with
    | some i => exact (Baxter.loopEnd_toLoop_apply V _ t).trans ((hV t i).2 1 0)
    | none =>
      refine (Baxter.loopEnd_toLoop_apply V _ t).trans ?_
      rw [eZero, mul_smul]
      generalize kTheta C q p.1.1 p.1.2 (-1) • t = t'
      induction p.1.1 generalizing t' with
      | nil => exact (hV t' p.1.2).2 (-1) 1
      | cons i l ih => simp only [List.foldr_cons, wOperator, sub_smul, mul_smul, ih, (hV _ i).2,
          smul_zero, sub_zero]
  have h := LinearMap.congr_fun (mem_killedWords.1 hu V) v
  rw [Words.eval, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.zero_apply] at h
  rw [Finset.sum_eq_single ([] : List (Option I))] at h
  · simpa [smul_eq_zero, hv] using h
  · intro r _ hr
    obtain ⟨a, r', rfl⟩ := List.exists_cons_of_ne_nil hr
    simp [hzero]
  · intro h'
    simp [Finsupp.notMem_support_iff.1 h']

/-- **A killed combination lies in the radical.** -/
theorem killedWords_le_radical :
    killedWords (q := q) p ≤ Words.radical q (affineDatum hC hind) := by
  intro u hu
  rw [Words.radical, LinearMap.mem_ker]
  refine LinearMap.ext fun z => ?_
  rw [Words.form_symm]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => rw [map_add, LinearMap.add_apply, hz, hz']; simp
  | single w c =>
    rw [show single w c = c • single w (1 : ℂ) by simp, map_smul, LinearMap.smul_apply,
      LinearMap.zero_apply]
    suffices h : Words.form q (affineDatum hC hind) (single w 1) u = 0 by rw [h, smul_zero]
    clear c
    simp only [Words.form, Finsupp.linearCombination_single, one_smul]
    induction w generalizing u with
    | nil => exact killedWords_apply_nil hu
    | cons i w ih =>
      simp only [Words.formWord, LinearMap.smul_apply, LinearMap.comp_apply,
        ih (derL_mem_killedWords hC hind hq hpath i hu), smul_zero]

/-- **Each torus component of normal words that kill all type one modules is killed.** -/
theorem mem_killedWords_of_normal {x : (I → ℤ) →₀ List (Option I) →₀ ℂ}
    (hx : ∀ V : TypeOneModule C q,
      borelEnd V (normalEval (GarsideBaxter.Borel.nodeLetter p) (Transfer.torus C q) x) = 0)
    (μ₀ : I → ℤ) : x μ₀ ∈ killedWords (q := q) p := by
  classical
  refine mem_killedWords.2 fun V => end_eq_zero_of_weight fun z v hv => ?_
  set E := letterEnd p V
  -- the summands, indexed by the torus component and the weight of the word
  set S : Finset ((I → ℤ) × List (Option I)) := x.support.biUnion fun μ =>
    (x μ).support.image fun r => (μ, r) with hS
  set f : (I → ℤ) × List (Option I) → V := fun s =>
    (((q ^ C.form s.1 z : ℂˣ) : ℂ) * x s.1 s.2) • (s.2.map E).prod v with hf
  set γ : (I → ℤ) × List (Option I) → (I → ℤ) := fun s => s.1 + wordRoot C s.2
  -- the identity tested against every dominant weight
  have hy : ∀ n : I → ℕ,
      ∑ s ∈ S, ((q ^ C.form (γ s) (fun i => (n i : ℤ)) : ℂˣ) : ℂ) • f s = 0 := by
    intro n
    obtain ⟨W, w, hne, hw, -⟩ := exists_highest_of_dominant hC hq n
    set y : I → ℤ := fun i => (n i : ℤ)
    have h := eval_charTwist_eq_zero (hC := hC) (hind := hind) (E := E) letterEnd_mem_weightSpace
      nodeKEnd_apply (iSupIndep_typeOne hq W) hw hne v
      fun b => eval_tensorLetter_eq_zero hC hind hq hpath hx hv hw b
    refine Eq.trans ?_ h
    rw [Finset.sum_biUnion (by
      intro a _ b _ hab
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
      rintro s ⟨r, -, rfl⟩ ⟨r', -, h'⟩
      exact hab (Prod.ext_iff.1 h').1.symm)]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_image (fun r _ r' _ h' => (Prod.ext_iff.1 h').2)]
    conv_rhs => rw [← Finsupp.sum_single (x μ)]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.smul_sum, charTwist_single,
      Words.eval_single, LinearMap.smul_apply, smul_smul, hf]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    simp only [γ, C.form_add_left, C.form_add_right, zpow_add, Units.val_mul]
    ring
  -- the characters separate `μ` plus the weight of the word, then the weights separate `μ`
  have hsep : ∀ g, ∑ s ∈ S.filter (fun s => γ s = g ∧ s.1 = μ₀), f s = 0 := fun g =>
    sum_fibre_eq_zero hC hq hy
      (fun s => Submodule.smul_mem _ _ (prod_map_mem letterEnd_mem_weightSpace _ hv)) g μ₀
  have hfib : ∑ s ∈ S.filter (fun s => s.1 = μ₀), f s = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := γ) (t := S.image γ) (fun s hs =>
      Finset.mem_image_of_mem γ (Finset.filter_subset _ _ hs))]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Finset.filter_filter]
    refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) (hsep g)
    exact Finset.filter_congr fun s _ => and_comm
  have heq : S.filter (fun s => s.1 = μ₀) = (x μ₀).support.image fun r => (μ₀, r) := by
    ext ⟨μ, r⟩
    simp only [hS, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq,
      Finsupp.mem_support_iff]
    constructor
    · rintro ⟨⟨μ', -, r', hr', rfl, rfl⟩, rfl⟩; exact ⟨r', hr', rfl, rfl⟩
    · rintro ⟨r', hr', rfl, rfl⟩
      exact ⟨⟨μ₀, fun h => hr' (by simp [h]), r', hr', rfl, rfl⟩, rfl⟩
  rw [heq, Finset.sum_image (fun r _ r' _ h' => (Prod.ext_iff.1 h').2)] at hfib
  simp only [hf, mul_smul, ← Finset.smul_sum, smul_eq_zero, Units.ne_zero, false_or] at hfib
  refine Eq.trans ?_ hfib
  rw [Words.eval, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  rfl

/-- **Normal words that kill all type one modules lie componentwise in the radical.** -/
theorem mem_radical_of_forall_typeOne {x : (I → ℤ) →₀ List (Option I) →₀ ℂ}
    (hx : ∀ V : TypeOneModule C q, V.loopEnd
      (normalEval (GarsideBaxter.Borel.nodeLetter (q := q) p) (Transfer.torus C q) x :
        QuantumLoop C q) = 0)
    (μ : I → ℤ) : x μ ∈ Words.radical q (affineDatum hC hind) :=
  killedWords_le_radical hC hind hq hpath (mem_killedWords_of_normal hC hind hq hpath hx μ)

/-- A relation of the affine letters lies in the radical. -/
theorem mem_radical_of_eval_eq_zero {u : List (Option I) →₀ ℂ}
    (hu : Words.eval (GarsideBaxter.Borel.nodeLetter (q := q) p) u = 0) :
    u ∈ Words.radical q (affineDatum hC hind) := by
  refine killedWords_le_radical (p := p) hC hind hq hpath (mem_killedWords.2 fun V => ?_)
  have h := congrArg (borelEnd V) hu
  rw [Words.map_eval, map_zero] at h
  exact h

/-- The square of the letter of an affine node is not zero in the Borel algebra. -/
theorem nodeLetter_mul_self_ne_zero (a : Option I) :
    GarsideBaxter.Borel.nodeLetter (q := q) p a * GarsideBaxter.Borel.nodeLetter p a ≠ 0 := by
  intro h
  have hrad := mem_radical_of_eval_eq_zero (p := p) hC hind hq hpath
    (u := single [a, a] 1) (by simpa using h)
  set D := affineDatum hC hind
  have hqn : ∀ n : ℤ, n ≠ 0 → ((q ^ n : ℂˣ) : ℂ) ≠ 1 := fun n hn h1 => hn
    (injective_zpow_iff_not_isOfFinOrder.2 hq ((Units.ext h1).trans (zpow_zero q).symm))
  have hd : (D.d a : ℤ) ≠ 0 := by exact_mod_cast (D.d_pos a).ne'
  have hcst : Words.cst q D a ≠ 0 := inv_ne_zero <| sub_ne_zero.2 fun h1 => hqn _
    (mul_ne_zero two_ne_zero hd) (by
      rw [two_mul, zpow_add, zpow_natCast, Units.val_mul]
      nth_rw 1 [h1]
      exact Units.inv_mul _)
  have h2 := LinearMap.congr_fun hrad (single [a, a] 1)
  simp [Words.form, Words.formWord, Words.derL_single, Words.derLWord, hcst] at h2
  rw [show D.pairing a a = 2 * (D.d a : ℤ) by simp [CartanDatum.pairing, D.cartan_diag, mul_comm],
    ← Units.val_zpow_eq_zpow_val] at h2
  exact hqn (4 * D.d a) (mul_ne_zero four_ne_zero hd) (by
    rw [show (4 : ℤ) * D.d a = 2 * D.d a + 2 * D.d a by ring, zpow_add, Units.val_mul]
    linear_combination (((q ^ (2 * (D.d a : ℤ)) : ℂˣ) : ℂ) - 1) * h2)

end GarsideBaxter.Loop
