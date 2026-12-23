/-
The relations of a cap hold for the diagrams of its box.
-/
import Canon.Lemmas.FurtherTheory.Webster.BoxExchange
import Canon.Lemmas.FurtherTheory.Webster.PolynomialPassing
import Canon.Lemmas.FurtherNotions.WebsterBox.CapVectors

/-!
# The relations of a cap hold for the diagrams of its box

If the diagrams of a box are vectors for all places of it, and strands that pass the box lead from
one place to the next one, then the diagrams with a cap act on the sum of these vectors, and the
relations of Webster's bimodule hold.

## Main definitions

* `FurtherNotions.Webster.capVector`: the vectors.
* `FurtherNotions.Webster.capVectors`: their sum.

## Main results

* `FurtherNotions.Webster.capAct_eq_zero`: the relations.
-/

namespace FurtherNotions.Webster

open FoamCat.Webster KLR FurtherTheory.Webster FloerLinks.Webster.InsertDescent
open KLRAlgebra (Seq psi)
open scoped TensorProduct

variable {I k N : Type*} [Field k] [AddCommGroup N] [Module k N] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} [hQ : Fact (IsParameterPolynomials C Q)] {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν g : Multiset I}

attribute [local instance] cutsFintype

section Sum

/-- The cap with its maximum at `x` and a diagram of its box. -/
noncomputable def capVector (Φ : ℕ → Seq ν → KLRAlgebra Q g →ₗ[k] N) (x : CapPlace lamPlus j ν) :
    KLRAlgebra Q g →ₗ[k] Cuts l ν → Cuts (l + 2) (ν + g) → N :=
  cutVector k x.triple.kappa (belowCut g x) ∘ₗ Φ x.pos x.triple.seq

variable (lamPlus j) in
/-- The sum of all caps. -/
noncomputable def capVectors (Φ : ℕ → Seq ν → KLRAlgebra Q g →ₗ[k] N) :
    Cuts l ν → Cuts (l + 2) (ν + g) → N :=
  ∑ᶠ x : CapPlace lamPlus j ν, capVector Φ x 1

variable {w : List I} {ρ : KLRAlgebra Q (ν + capContent C w lamPlus j) →ₐ[k] Module.End k N}
  {σ : KLRAlgebra Q ν →ₐ[k] Module.End k N}
  {Φ : ℕ → Seq ν → KLRAlgebra Q (capContent C w lamPlus j) →ₗ[k] N}

/-- **Diagrams above and below a cap.** -/
theorem capAct_capTensor (hρσ : ∀ x y, Commute (ρ x) (σ y))
    (hΦ : ∀ q ≤ Multiset.card ν, IsBoxFamily ρ σ q (Φ q))
    (a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν) (x : CapPlace lamPlus j ν)
    (z : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capAct C lamPlus j hρσ (Stendhal.capTensor C Q w a x z) (capVectors lamPlus j Φ) =
      aboveAct C lamPlus j σ a
        (belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus z) (capVector Φ x 1)) := by
  have key : aboveAct C lamPlus j σ (StendhalAlgebra.idem Q _ x.triple) (belowAct C lamPlus j ρ
      (StendhalAlgebra.flip Q lamPlus (Stendhal.capIdem C Q w x)) (capVectors lamPlus j Φ)) =
        capVector Φ x 1 := by
    classical
    have : Finite (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
    have : Fintype (CapPlace lamPlus j ν) := Fintype.ofFinite _
    have h1 : psi Q _ (∑ s, KLRAlgebra.idem Q (insertSeq x.triple.seq x.pos s)) =
        ∑ s : Seq (capContent C w lamPlus j),
          KLRAlgebra.idem Q (insertSeq x.triple.seq x.pos s) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => KLRAlgebra.psi_idem Q _
    rw [capVectors, finsum_eq_sum_of_fintype, map_sum, map_sum, Finset.sum_eq_single x
      (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h]
    · have h2 := belowAct_flip_single ρ (cutRep_capIdem (· = j.succ) w x) x.triple.kappa
        (belowCut _ x) (Φ x.pos x.triple.seq 1)
      rw [if_pos rfl, h1, ((hΦ _ (pos_le x)).map _).sum_idem] at h2
      refine (congrArg _ h2).trans ((aboveAct_single σ (cutRep_idem C Q _ _ _) _ _ _).trans ?_)
      rw [if_pos rfl, (hΦ _ (pos_le x)).idem]
      rfl
    · have h2 := belowAct_flip_single ρ (cutRep_capIdem (· = j.succ) w x) y.triple.kappa
        (belowCut _ y) (Φ y.pos y.triple.seq 1)
      refine (congrArg _ h2).trans ?_
      split_ifs with h3
      · refine (aboveAct_single σ (cutRep_idem C Q _ _ _) _ _ _).trans ?_
        split_ifs with h4
        · have h5 : x.pos = y.pos := by rw [← belowCut_castSucc x, h3, belowCut_castSucc]
          have h6 : x.triple.seq ≠ y.triple.seq := fun h => hy
            (Subtype.ext (Prod.ext (StendhalTriple.ext h h4).symm (Fin.ext h5.symm)))
          have h7 : σ (KLRAlgebra.idem Q x.triple.seq) (Φ y.pos y.triple.seq 1) = 0 := by
            rw [← (hΦ _ (pos_le y)).idem, ← Module.End.mul_apply, ← map_mul,
              KLRAlgebra.idem_mul_idem_of_ne Q h6, map_zero, LinearMap.zero_apply]
          have h8 : ∀ c, σ (KLRAlgebra.idem Q x.triple.seq) (ρ c (Φ y.pos y.triple.seq 1)) = 0 :=
            fun c => by
              have h9 := LinearMap.congr_fun (hρσ c (KLRAlgebra.idem Q x.triple.seq)).eq
                (Φ y.pos y.triple.seq 1)
              rw [Module.End.mul_apply, Module.End.mul_apply, h7, map_zero] at h9
              exact h9.symm
          exact (congrArg _ (h8 _)).trans (map_zero _)
        · rfl
      · exact map_zero _
  rw [Stendhal.capTensor, capAct_tmul, StendhalAlgebra.flip_mul, map_mul, map_mul,
    Module.End.mul_apply, Module.End.mul_apply, ← key]
  exact congrArg _ (LinearMap.congr_fun (commute_aboveAct_belowAct C lamPlus j hρσ _ _).eq _)

end Sum

section Outer

variable {w : List I} {ρ : KLRAlgebra Q (ν + capContent C w lamPlus j) →ₐ[k] Module.End k N}
  {σ : KLRAlgebra Q ν →ₐ[k] Module.End k N} (hρσ : ∀ x y, Commute (ρ x) (σ y))
  {Φ : ℕ → Seq ν → KLRAlgebra Q (capContent C w lamPlus j) →ₗ[k] N}
  (hΦ : ∀ q ≤ Multiset.card ν, IsBoxFamily ρ σ q (Φ q))
include hρσ hΦ

omit hQ in
/-- What lies above a box does not change the labels below it. -/
theorem sum_idem_above (x : CapPlace lamPlus j ν) (c : KLRAlgebra Q ν)
    (d : KLRAlgebra Q (capContent C w lamPlus j)) :
    ρ (∑ s, KLRAlgebra.idem Q (insertSeq x.triple.seq x.pos s)) (σ c (Φ x.pos x.triple.seq d)) =
      σ c (Φ x.pos x.triple.seq d) := by
  have h := LinearMap.congr_fun (hρσ (∑ s, KLRAlgebra.idem Q (insertSeq x.triple.seq x.pos s)) c).eq
    (Φ x.pos x.triple.seq d)
  rwa [Module.End.mul_apply, Module.End.mul_apply, ((hΦ _ (pos_le x)).map _).sum_idem] at h

/-- A dot outside the cap passes its maximum. -/
theorem aboveAct_dot (x : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν)) :
    aboveAct C lamPlus j σ (StendhalAlgebra.dot Q _ b x.triple) (capVector Φ x 1) =
      belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus
        (Stendhal.dotAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) *
          Stendhal.capIdem C Q w x)) (capVector Φ x 1) := by
  have hx := hΦ _ (pos_le x)
  refine ((aboveAct_single σ (cutRep_dot C Q _ _ _ _) _ _ _).trans (if_pos rfl)).trans
    (.trans (congrArg _ ?_) (belowAct_flip_mul_capIdem ρ _ x _ _ _).symm)
  have h1 : σ (KLRAlgebra.dot Q b x.triple.seq) (Φ x.pos x.triple.seq 1) =
      σ (KLRAlgebra.dotAt Q ν b) (Φ x.pos x.triple.seq 1) := by
    rw [← KLRAlgebra.dotSum_mul_idem, map_mul, Module.End.mul_apply, hx.idem, KLRAlgebra.dotAt_val]
  have h2 := psi_dotAt_pow (ν := ν + capContent C w lamPlus j) Q
    (outerPlace x (capContent C w lamPlus j) b) 1
  rw [pow_one] at h2
  rw [h1, ← sum_idem_above hρσ hΦ, hx.dot x.triple.seq b b.isLt,
    cutRep_dotAt Q _ (KhovanovStudies.WebsterCapDegree.outerPlace_lt x b), Matrix.diagonal_apply_eq,
    h2]
  rfl

/-- A crossing on one side of the cap passes its maximum. -/
theorem aboveAct_cross {x y : CapPlace lamPlus j ν} {b : Fin (Multiset.card ν - 1)}
    (h : x.triple.Adjacent b) (hy : y.triple = x.triple.swap b) (hpos : y.pos = x.pos)
    (hb : x.SameSide b) :
    aboveAct C lamPlus j σ (StendhalAlgebra.cross Q _ b x.triple h) (capVector Φ x 1) =
      belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus
        (Stendhal.crossAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) *
          Stendhal.capIdem C Q w x)) (capVector Φ y 1) := by
  have hx := hΦ _ (pos_le x)
  have h0 : belowCut (capContent C w lamPlus j) y = belowCut _ x :=
    (congrArg StendhalTriple.kappa (insertTriple_outer_swap hb hy hpos _)).trans rfl
  have h1 : capVector Φ y 1 = cutVector k x.triple.kappa (belowCut _ x)
      (Φ x.pos (x.triple.seq.swap b) 1) := by
    show cutVector k y.triple.kappa (belowCut _ y) (Φ y.pos y.triple.seq 1) = _
    rw [h0, hpos, hy]
  rw [h1]
  refine ((aboveAct_single σ (cutRep_cross C Q _ _ _ _ _) _ _ _).trans (if_pos rfl)).trans
    (.trans (congrArg _ ?_) (belowAct_flip_mul_capIdem ρ _ x _ _ _).symm)
  have h2 : σ (KLRAlgebra.cross Q b x.triple.seq) (Φ x.pos x.triple.seq 1) =
      σ (KLRAlgebra.tau Q ν b) (Φ x.pos x.triple.seq 1) := by
    rw [← KLRAlgebra.crossSum_mul_idem, map_mul, Module.End.mul_apply, hx.idem,
      KLRAlgebra.tau_of_lt Q b.isLt]
  have h3 : ∀ m, (belowCut (capContent C w lamPlus j) x m : ℕ) ≠ outerPlace x _ b + 1 :=
    adjacent_outerPair hb h _
  rw [h2, ← sum_idem_above hρσ hΦ, hx.tau x.triple.seq b b.isLt hb,
    cutRep_crossAt Q _ (show outerPlace x (capContent C w lamPlus j) b < _ from
      (outerPair x b).isLt), Matrix.diagonal_apply_eq, if_pos h3,
    KLRAlgebra.psi_tau]
  rfl

omit hρσ in
/-- A strand that crosses a red strand outside the cap to the left passes its maximum. -/
theorem aboveAct_up {x y : CapPlace lamPlus j ν} {m : Fin l} (h : x.triple.Step m y.triple)
    (hpos : y.pos = x.pos) :
    aboveAct C lamPlus j σ (StendhalAlgebra.up Q _ h) (capVector Φ x 1) =
      belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus
        (Stendhal.redAt Q lamPlus (gapSkip j m) * Stendhal.capIdem C Q w x)) (capVector Φ y 1) := by
  have hm : gapSkip j m ≠ j.succ := fun e => by
    have h1 := congrArg Fin.val e
    rw [gapSkip_val, Fin.val_succ] at h1
    split_ifs at h1 <;> omega
  have hx := hΦ _ (pos_le x)
  refine ((aboveAct_single σ (cutRep_up C Q _ _ _) _ _ _).trans (if_pos rfl)).trans
    (.trans (congrArg _ ?_) (belowAct_flip_mul_capIdem ρ _ x _ _ _).symm)
  have h1 := (cutRep_redAt_apply (C := C) Q (· = j.succ) (step_gapSkip h hpos (between lamPlus j
    (KLRAlgebra.Seq.nonempty (capContent C w lamPlus j)).some))).1
  rw [if_neg hm, strandDots_zero] at h1
  rw [if_neg id, pow_zero, one_mul, hx.idem, hpos, h.1]
  refine .trans ?_ (congrArg (fun c => ρ _ (ρ (psi Q _ c) _)) h1.symm)
  rw [KLRAlgebra.psi_one, map_one ρ, Module.End.one_apply, (hx.map _).sum_idem]

/-- A strand that crosses a red strand outside the cap to the right passes its maximum. -/
theorem aboveAct_down {x y : CapPlace lamPlus j ν} {m : Fin l} (h : x.triple.Step m y.triple)
    (hpos : y.pos = x.pos) :
    aboveAct C lamPlus j σ (StendhalAlgebra.down Q _ h) (capVector Φ y 1) =
      belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus
        (Stendhal.redAt Q lamPlus (gapSkip j m) * Stendhal.capIdem C Q w y)) (capVector Φ x 1) := by
  have hm : gapSkip j m ≠ j.succ := fun e => by
    have h1 := congrArg Fin.val e
    rw [gapSkip_val, Fin.val_succ] at h1
    split_ifs at h1 <;> omega
  have hx := hΦ _ (pos_le x)
  refine ((aboveAct_single σ (cutRep_down C Q _ _ _) _ _ _).trans (if_pos rfl)).trans
    (.trans (congrArg _ ?_) (belowAct_flip_mul_capIdem ρ _ y _ _ _).symm)
  have hstep := step_gapSkip h hpos (between lamPlus j
    (KLRAlgebra.Seq.nonempty (capContent C w lamPlus j)).some)
  have h1 := (cutRep_redAt_apply (C := C) Q (· = j.succ) hstep).2
  rw [if_neg hm] at h1
  have h2 : (hstep.strand : ℕ) = outerPlace x (capContent C w lamPlus j) (x.triple.kappa m) := by
    have h3 := gapSkip_val j m
    have h4 : (y.triple.kappa m : ℕ) = x.triple.kappa m + 1 := h.2.1
    have h5 : (m : ℕ) < j → (y.triple.kappa m : ℕ) ≤ y.pos := (y.2 m).1
    have h6 : (j : ℕ) ≤ m → x.pos ≤ (x.triple.kappa m : ℕ) := (x.2 m).2
    show insertKappa x _ (gapSkip j m) = _
    unfold insertKappa outerPlace
    split_ifs at h3 with hj
    · rw [dif_pos (by omega), if_pos (by have := h5 hj; omega)]
      simp only [h3, Fin.eta]
    · rw [dif_neg (by omega), dif_neg (by omega), if_neg (by have := h6 (by omega); omega)]
      simp only [h3, Nat.add_sub_cancel, Fin.eta]
  have h7 : ∀ s : Seq (capContent C w lamPlus j), insertSeq x.triple.seq x.pos s hstep.strand =
      x.triple.seq h.strand := fun s =>
    KhovanovStudies.WebsterCapDegree.seq_outerPlace x (between lamPlus j s) h2
  rw [if_neg id]
  refine .trans ?_ (congrArg (fun c => ρ _ (ρ (psi Q _ c) _)) h1.symm)
  rw [psi_strandDots, hpos, h.1, ← Module.End.mul_apply (ρ _) (ρ _), ← map_mul,
    sum_idem_mul_strandDots Q _ h7, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply,
    hx.idem, ← sum_idem_above hρσ hΦ, hx.dotAt_pow hρσ _ (show
      (x.triple.kappa m : ℕ) < _ from h.strand.isLt), h2]
  rfl

end Outer

section Under

/-- A strand that moves under a cap passes its red ends one after the other. Between them it stands
next to the strands of the box. -/
theorem exists_between_cuts {x y : CapPlace lamPlus j ν} (hy : y.triple = x.triple)
    {b : Fin (Multiset.card ν)} (hyp : y.pos = b) (hxp : x.pos = b + 1) (i : Seq (ν + g)) :
    ∃ κ : Cuts (l + 2) (ν + g),
      StendhalTriple.Step (lam := lamPlus) ⟨i, belowCut g y⟩ j.succ ⟨i, κ⟩ ∧
      StendhalTriple.Step (lam := lamPlus) ⟨i, κ⟩ j.castSucc ⟨i, belowCut g x⟩ ∧
        ∀ c < Multiset.card g, ∀ m, (κ m : ℕ) ≠ b + c + 1 := by
  have hb := b.isLt
  have h0 := fun z : CapPlace lamPlus j ν => belowCut_castSucc (g := g) z
  have h1 := fun z : CapPlace lamPlus j ν => belowCut_succ (g := g) z
  have h2 : ∀ r, r ≠ j.castSucc → r ≠ j.succ → belowCut g x r = belowCut g y r :=
    fun r hr hr' => Fin.ext <| by
      have h3 : (r : ℕ) ≠ j := fun e => hr (Fin.ext e)
      have h4 : (r : ℕ) ≠ j + 1 := fun e => hr' (Fin.ext e)
      show insertKappa x _ r = insertKappa y _ r
      unfold insertKappa
      split_ifs
      · rw [hy]
      · omega
      · rw [hy]
  obtain ⟨⟨i', κ⟩, hs⟩ := (⟨i, belowCut g y⟩ : StendhalTriple lamPlus (ν + g)).exists_step j.succ
    (by rw [h1, Multiset.card_add]; omega) fun r hr => by
      have h3 : (j : ℕ) + 1 < r := hr
      have h4 := (x.2 ⟨r - 2, by omega⟩).2 (by simp only; omega)
      have h5 : (belowCut g x r : ℕ) = x.triple.kappa ⟨r - 2, by omega⟩ + Multiset.card g := by
        show insertKappa x _ r = _
        rw [insertKappa, dif_neg (by omega), dif_neg (by omega)]
      rw [Fin.lt_def, h1, ← h2 r (fun e => by simp [e] at h3) hr.ne', h5]
      have h6 : x.pos ≤ (x.triple.kappa ⟨r - 2, by omega⟩ : ℕ) := h4
      omega
  obtain rfl : i' = i := hs.1
  have h7 : (κ j.castSucc : ℕ) = b := by
    rw [hs.kappa_eq_of_ne (Fin.castSucc_lt_succ).ne, h0, hyp]
  have h8 : (κ j.succ : ℕ) = b + Multiset.card g + 1 := by rw [hs.kappa_eq, h1, hyp]
  refine ⟨κ, hs, ⟨rfl, ?_, fun r hr => ?_⟩, fun c hc m => ?_⟩
  · rw [h0, h7, hxp]
  · rcases eq_or_ne r j.succ with rfl | hr'
    · refine Fin.ext ?_
      rw [h1, h8, hxp]
      omega
    · rw [hs.kappa_eq_of_ne hr', h2 r hr hr']
  · rcases le_or_gt m j.castSucc with hm | hm
    · have h9 : (κ m : ℕ) ≤ κ j.castSucc := κ.monotone hm
      omega
    · have h9 : (κ j.succ : ℕ) ≤ κ m := κ.monotone (Fin.castSucc_lt_iff_succ_le.1 hm)
      omega

variable {w : List I} {ρ : KLRAlgebra Q (ν + capContent C w lamPlus j) →ₐ[k] Module.End k N}
  {σ : KLRAlgebra Q ν →ₐ[k] Module.End k N}
  {Φ : ℕ → Seq ν → KLRAlgebra Q (capContent C w lamPlus j) →ₗ[k] N}
  (hΦ : ∀ q ≤ Multiset.card ν, IsBoxFamily ρ σ q (Φ q)) {x y : CapPlace lamPlus j ν}
  (hy : y.triple = x.triple) {b : Fin (Multiset.card ν)}
include hΦ hy

/-- **A strand that crosses under a cap to its left.** -/
theorem belowAct_chainLeft (hyp : y.pos = b) (hxp : x.pos = b + 1)
    {c : k} {d : KLRAlgebra Q (capContent C w lamPlus j)}
    (h : pass (rowOps ρ b) (Multiset.card (capContent C w lamPlus j))
      (lamPlus j.succ (x.triple.seq b)) (Φ (b + 1) x.triple.seq d) = c • Φ b x.triple.seq d) :
    belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus (Stendhal.redAt Q lamPlus j.castSucc *
        ((List.range (Multiset.card (capContent C w lamPlus j))).map
          fun i => Stendhal.crossAt Q lamPlus (y.pos + i)).prod *
        Stendhal.redAt Q lamPlus j.succ * Stendhal.capIdem C Q w y)) (capVector Φ x d) =
      c • capVector Φ y d := by
  have hb := b.isLt
  obtain ⟨i₀⟩ := KLRAlgebra.Seq.nonempty (ν + capContent C w lamPlus j)
  obtain ⟨κ, h1, h2, h3⟩ := exists_between_cuts hy hyp hxp i₀
  refine (belowAct_flip_mul_capIdem ρ _ y _ _ _).trans ?_
  rw [map_mul, map_mul, cutRep_crossAt_prod Q _ fun i hi => by
      have := List.mem_range.1 hi
      rw [Multiset.card_add]
      omega]
  rw [mul_diagonal_mul_apply fun κ' hκ => redAt_eq_zero_or Q _ (Fin.castSucc_lt_succ).ne
      (fun i hi => h2.kappa_eq_of_ne hi) (fun i hi => (h1.kappa_eq_of_ne hi).symm) hκ,
    (cutRep_redAt_apply Q _ h2).1, (cutRep_redAt_apply Q _ h1).1,
    if_neg (Fin.castSucc_lt_succ : j.castSucc < _).ne, if_pos rfl, strandDots_zero, one_mul,
    List.map_congr_left fun i hi => if_pos (hyp.symm ▸ h3 i (List.mem_range.1 hi)),
    KLRAlgebra.psi_mul, psi_strandDots, (psi_prod_tau Q _ _).1]
  have h4 : (h1.strand : ℕ) = b + Multiset.card (capContent C w lamPlus j) :=
    (belowCut_succ y).trans (by rw [hyp])
  have h5 : ∀ s : Seq (capContent C w lamPlus j), insertSeq y.triple.seq y.pos s h1.strand =
      y.triple.seq b := fun s => KhovanovStudies.WebsterCapDegree.seq_outerPlace y
    (between lamPlus j s) (h4.trans (if_neg (by omega)).symm)
  rw [← Module.End.mul_apply (ρ _) (ρ _), ← map_mul, ← mul_assoc, sum_idem_mul_strandDots Q _ h5,
    mul_assoc, map_mul, Module.End.mul_apply, h4, hxp, hyp, ← pass_rowOps, hy, h, map_smul, ← hyp,
    ← hy, ((hΦ _ (pos_le y)).map _).sum_idem, map_smul]
  rfl

/-- **A strand that crosses under a cap to its right.** -/
theorem belowAct_chainRight (hxp : x.pos = b) (hyp : y.pos = b + 1)
    {d : KLRAlgebra Q (capContent C w lamPlus j)}
    (h : passLeft (rowOps ρ b) (Multiset.card (capContent C w lamPlus j))
      (lamPlus j.castSucc (x.triple.seq b)) (Φ b x.triple.seq d) = Φ (b + 1) x.triple.seq d) :
    belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus (Stendhal.redAt Q lamPlus j.succ *
        ((List.range (Multiset.card (capContent C w lamPlus j))).reverse.map
          fun i => Stendhal.crossAt Q lamPlus (x.pos + i)).prod *
        Stendhal.redAt Q lamPlus j.castSucc * Stendhal.capIdem C Q w y)) (capVector Φ x d) =
      capVector Φ y d := by
  have hb := b.isLt
  obtain ⟨i₀⟩ := KLRAlgebra.Seq.nonempty (ν + capContent C w lamPlus j)
  obtain ⟨κ, h1, h2, h3⟩ := exists_between_cuts hy.symm hxp hyp i₀
  refine (belowAct_flip_mul_capIdem ρ _ y _ _ _).trans ?_
  rw [map_mul, map_mul, cutRep_crossAt_prod Q _ fun i hi => by
      have := List.mem_range.1 (List.mem_reverse.1 hi)
      rw [Multiset.card_add]
      omega]
  rw [mul_diagonal_mul_apply fun κ' hκ => redAt_eq_zero_or Q _ (Fin.castSucc_lt_succ).ne'
      (fun i hi => (h1.kappa_eq_of_ne hi).symm) (fun i hi => h2.kappa_eq_of_ne hi) hκ,
    (cutRep_redAt_apply Q _ h1).2, (cutRep_redAt_apply Q _ h2).2,
    if_neg (Fin.castSucc_lt_succ : j.castSucc < _).ne, if_pos rfl, strandDots_zero, one_mul,
    List.map_congr_left fun i hi => if_pos (hxp.symm ▸ h3 i (List.mem_range.1
      (List.mem_reverse.1 hi))),
    KLRAlgebra.psi_mul, psi_strandDots, (psi_prod_tau Q _ _).2]
  have h4 : (h2.strand : ℕ) = b := by
    show (κ j.castSucc : ℕ) = b
    rw [h1.kappa_eq_of_ne (Fin.castSucc_lt_succ).ne]
    exact (belowCut_castSucc x).trans hxp
  have h5 : ∀ s : Seq (capContent C w lamPlus j), insertSeq y.triple.seq y.pos s h2.strand =
      y.triple.seq b := fun s => KhovanovStudies.WebsterCapDegree.seq_outerPlace y
    (between lamPlus j s) (h4.trans (if_pos (by omega)).symm)
  rw [← Module.End.mul_apply (ρ _) (ρ _), ← map_mul, ← mul_assoc, sum_idem_mul_strandDots Q _ h5,
    mul_assoc, map_mul, Module.End.mul_apply, h4, hxp, ← passLeft_rowOps, hy, h, ← hyp, ← hy,
    ((hΦ _ (pos_le y)).map _).sum_idem]
  rfl

end Under

section Relations

variable [DecidableEq I] {D : ℕ} {w : List I}
  {ρ : KLRAlgebra Q (ν + capContent C w lamPlus j) →ₐ[k] Module.End k N}
  {σ : KLRAlgebra Q ν →ₐ[k] Module.End k N} (hρσ : ∀ x y, Commute (ρ x) (σ y))
  {Φ : ℕ → Seq ν → KLRAlgebra Q (capContent C w lamPlus j) →ₗ[k] N}

/-- **The relations of a cap hold for the diagrams of its box**, if a strand that passes the box
leads to the next place. -/
theorem capAct_eq_zero (hΦ : ∀ q ≤ Multiset.card ν, IsBoxFamily ρ σ q (Φ q))
    (hJ : ∀ q ≤ Multiset.card ν, ∀ i, ∀ d ∈ betweenIdeal (boxKernel C Q D w lamPlus j), Φ q i d = 0)
    (hl : ∀ (i : Seq ν) (b : Fin (Multiset.card ν)) d,
      pass (rowOps ρ b) (Multiset.card (capContent C w lamPlus j)) (lamPlus j.succ (i b))
        (Φ (b + 1) i d) = capScalar C Q w lamPlus j (i b) • Φ b i d)
    (hr : ∀ (i : Seq ν) (b : Fin (Multiset.card ν)) d,
      passLeft (rowOps ρ b) (Multiset.card (capContent C w lamPlus j)) (lamPlus j.castSucc (i b))
        (Φ b i d) = Φ (b + 1) i d)
    {t : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (ht : IsStendhalCapRelation C Q D w t) :
    capAct C lamPlus j hρσ t (capVectors lamPlus j Φ) = 0 := by
  classical
  have hK := fun s hs y => idem_mul_mem_boxKernel (C := C) (Q := Q) (D := D) (w := w)
    (lamPlus := lamPlus) (j := j) s hs y
  have hins := fun (x : CapPlace lamPlus j ν) v d => belowAct_flip_insertDiagram (C := C)
    ((hΦ _ (pos_le x)).map x.triple.seq) (isBoxIdeal_betweenIdeal hK) (hJ _ (pos_le x) _)
      x.triple.kappa v d
  have h1 : ∀ a (x : CapPlace lamPlus j ν), capAct C lamPlus j hρσ (Stendhal.capTensor C Q w a x 1)
      (capVectors lamPlus j Φ) = aboveAct C lamPlus j σ a (capVector Φ x 1) := fun a x => by
    rw [capAct_capTensor hρσ hΦ, StendhalAlgebra.flip_one, map_one (belowAct C lamPlus j ρ),
      Module.End.one_apply]
  have h2 : ∀ (x : CapPlace lamPlus j ν) z, capAct C lamPlus j hρσ (Stendhal.capTensor C Q w 1 x z)
      (capVectors lamPlus j Φ) =
        belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus z) (capVector Φ x 1) := fun x z => by
    rw [capAct_capTensor hρσ hΦ, map_one (aboveAct C lamPlus j σ), Module.End.one_apply]
  have hsub : ∀ {t t'}, capAct C lamPlus j hρσ t (capVectors lamPlus j Φ) =
      capAct C lamPlus j hρσ t' (capVectors lamPlus j Φ) →
        capAct C lamPlus j hρσ (t - t') (capVectors lamPlus j Φ) = 0 := fun h => by
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  cases ht with
  | unit =>
    refine hsub ?_
    have : Finite (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
    have : Fintype (CapPlace lamPlus j ν) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, map_one (capAct C lamPlus j hρσ), Module.End.one_apply, map_sum,
      LinearMap.sum_apply]
    refine (finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun x _ => ?_)
    rw [h1, map_one (aboveAct C lamPlus j σ), Module.End.one_apply]
  | box x v hv =>
    have h3 := (boxElement_eq_zero_iff v).1 hv
    rw [TensorProductAlgebra.flip_mk] at h3
    rw [h2]
    refine (hins x v 1).trans ?_
    rw [mul_one, hJ _ (pos_le x) _ _ ((mem_iff_mem_betweenIdeal hK v).1 h3), map_zero]
  | dot x b => exact hsub ((h1 _ x).trans ((aboveAct_dot hρσ hΦ x b).trans (h2 _ _).symm))
  | cross x y b h hy hpos hb =>
    exact hsub ((h1 _ x).trans ((aboveAct_cross hρσ hΦ h hy hpos hb).trans (h2 _ _).symm))
  | up x y m h hpos => exact hsub ((h1 _ x).trans ((aboveAct_up hΦ h hpos).trans (h2 _ _).symm))
  | down x y m h hpos =>
    exact hsub ((h1 _ y).trans ((aboveAct_down hρσ hΦ h hpos).trans (h2 _ _).symm))
  | fromLeft x y b hy hp v =>
    refine hsub ?_
    rw [h2, StendhalAlgebra.flip_mul, map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply,
      h2]
    refine (congrArg _ (hins x v 1)).trans ((belowAct_chainLeft hΦ hy hp.1 hp.2
      (hl x.triple.seq b _)).trans (congrArg _ (hins y v 1).symm))
  | fromRight x y b hy hp v =>
    refine hsub ?_
    rw [h2, StendhalAlgebra.flip_mul, map_mul, Module.End.mul_apply, h2]
    exact (congrArg _ (hins x v 1)).trans ((belowAct_chainRight hΦ hy hp.1 hp.2
      (hr x.triple.seq b _)).trans (hins y v 1).symm)

end Relations

end FurtherNotions.Webster
