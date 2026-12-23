/-
Splitting a strand off each of two blocks by the crossings of that strand alone.
-/
import Canon.Lemmas.FoamCategories.Rickard.SplitCancel
import Canon.Lemmas.KLR.NilHeckeDrag

/-!
# Splitting a strand off a block by the crossings of that strand

Between the idempotent of `m + 1` parallel strands and that of `m` of them, the `m` crossings
that carry the remaining strand across the others do the same as the crossing of all the strands
followed by the staircase of the `m` (`FoamCat.seqIdem_innerPass_capGen_seqIdem`). This is the
way of splitting a thin strand off a thick one.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody
open KLRAlgebra (nilLong nilStair nilCyc nilCycUp nilLong_congr nilStair_congr)

namespace KLRAlgebra.IsNilHecke

variable {A : Type*} [Ring A] {X T : ℕ → A} {N : ℕ}

/-- The longest crossing of `n + 1` strands is that of the last `n` followed on the right by the
word `T 0 * ⋯ * T (n - 1)`. -/
theorem nilLong_succ_eq_shift_mul_nilCycUp (h : IsNilHecke X T N) {n : ℕ} (hn : n + 1 ≤ N) :
    nilLong T (n + 1) = nilLong (fun r => T (r + 1)) n * nilCycUp T n := by
  have hcyc : ∀ j, j < n → nilCycUp T n * nilCyc T j =
      nilCyc (fun r => T (r + 1)) j * nilCycUp T n := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [nilCyc_succ, nilCyc_succ, ← mul_assoc, h.nilCycUp_mul_cross hj (by omega), mul_assoc,
        ih (by omega), mul_assoc]
  have key : ∀ m, m ≤ n → nilCycUp T n * nilLong T m =
      nilLong (fun r => T (r + 1)) m * nilCycUp T n := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [nilLong_succ, nilLong_succ, ← mul_assoc, ih (by omega), mul_assoc, hcyc m (by omega),
        mul_assoc]
  rw [h.nilLong_succ_eq_nilCycUp_mul hn, key n le_rfl]

end KLRAlgebra.IsNilHecke

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

variable (k α) in
/-- The last of `m + 1` strands of sign `ε` beside the word `v` carried across the other `m`,
with the sign `(-1) ^ m` on downward strands: `m` crossings. -/
def innerPassLeft (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  (if ε = 1 then (1 : k) else (-1) ^ m) • ((List.range m).map fun r =>
    strandCross k α lam ε i (List.replicate r (ε, i)) (List.replicate (m - 1 - r) (ε, i) ++ v)).prod

variable (k α) in
/-- The first of `m + 1` strands of sign `ε` beside the word `u` carried across the other `m`,
with the sign `(-1) ^ m` on downward strands: `m` crossings. -/
def innerPassRight (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u : List (Letter I)) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  (if ε = 1 then (1 : k) else (-1) ^ m) • ((List.range m).reverse.map fun r =>
    strandCross k α lam ε i (u ++ List.replicate r (ε, i)) (List.replicate (m - 1 - r) (ε, i))).prod

variable {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R}
  {f f' : a ⟶ b} {ε : ℤˣ} {i : I} {p q : ℕ}

/-- The crossing words with all crossings multiplied by a scalar. -/
theorem nilCyc_smul {A : Type*} [Ring A] [Algebra k A] (s : k) (T : ℕ → A) (j : ℕ) :
    nilCyc (fun r => s • T r) j = s ^ j • nilCyc T j ∧
      nilCycUp (fun r => s • T r) j = s ^ j • nilCycUp T j := by
  induction j with
  | zero => simp [nilCycUp]
  | succ j ih =>
    rw [KLRAlgebra.nilCyc_succ, KLRAlgebra.nilCyc_succ, KLRAlgebra.nilCycUp_succ,
      KLRAlgebra.nilCycUp_succ, ih.1, ih.2, smul_mul_smul_comm, smul_mul_smul_comm,
      ← pow_succ', ← pow_succ]
    exact ⟨rfl, rfl⟩

/-- The strand carried across a block is a span of diagrams, and as a 2-endomorphism the word
`T (m - 1) * ⋯ * T 0` in the signed crossings. -/
theorem innerPassLeft_eq (f : a ⟶ b) (ε : ℤˣ) (i : I) (m : ℕ) (v : List (Letter I))
    (hf : f.1 = [] ++ List.replicate (m + 1) (ε, i) ++ v) :
    innerPassLeft k α a.as ε i m v ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) a.as f.1 f.1 ∧
      toEnd f (innerPassLeft k α a.as ε i m v) =
        nilCyc (blockNilCross f ε i [] v (m + 1)) m := by
  have hmem : ∀ x ∈ (List.range m).map (fun r => strandCross k α a.as ε i
      (List.replicate r (ε, i)) (List.replicate (m - 1 - r) (ε, i) ++ v)),
      x ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f.1 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have hr' := List.mem_range.1 hr
    have h := strandCross_mem_of_eq f ε i [] v (m + 1) hf (r := r) (by omega)
    rwa [List.nil_append, show m + 1 - 2 - r = m - 1 - r by omega] at h
  have hp : ((List.range m).map (fun r => strandCross k α a.as ε i
      (List.replicate r (ε, i)) (List.replicate (m - 1 - r) (ε, i) ++ v))).prod ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f.1 :=
    list_prod_mem_cells _ hmem
  refine ⟨Submodule.smul_mem _ _ hp, ?_⟩
  rw [innerPassLeft, toEnd_smul f _ hp, toEnd_list_prod f _ hmem, List.map_map,
    KLRAlgebra.nilCyc_congr (U := fun r => (if ε = 1 then (1 : k) else -1) •
      blockCross f ε i [] v (m + 1) r) fun r _ => blockNilCross_eq_smul f ε i [] v (m + 1) r,
    (nilCyc_smul _ _ m).1, nilCyc_eq_reverse_prod]
  congr 1
  split_ifs <;> simp

/-- The strand carried across a block is a span of diagrams, and as a 2-endomorphism the word
`T 0 * ⋯ * T (m - 1)` in the signed crossings. -/
theorem innerPassRight_eq (f : a ⟶ b) (ε : ℤˣ) (i : I) (m : ℕ) (u : List (Letter I))
    (hf : f.1 = u ++ List.replicate (m + 1) (ε, i) ++ []) :
    innerPassRight k α a.as ε i m u ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) a.as f.1 f.1 ∧
      toEnd f (innerPassRight k α a.as ε i m u) =
        nilCycUp (blockNilCross f ε i u [] (m + 1)) m := by
  have hmem : ∀ x ∈ (List.range m).reverse.map (fun r => strandCross k α a.as ε i
      (u ++ List.replicate r (ε, i)) (List.replicate (m - 1 - r) (ε, i))),
      x ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f.1 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have hr' := List.mem_range.1 (List.mem_reverse.1 hr)
    have h := strandCross_mem_of_eq f ε i u [] (m + 1) hf (r := r) (by omega)
    rwa [List.append_nil, show m + 1 - 2 - r = m - 1 - r by omega] at h
  have hp : ((List.range m).reverse.map (fun r => strandCross k α a.as ε i
      (u ++ List.replicate r (ε, i)) (List.replicate (m - 1 - r) (ε, i)))).prod ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f.1 :=
    list_prod_mem_cells _ hmem
  have hup : ∀ (T : ℕ → End f) (j : ℕ), nilCycUp T j = ((List.range j).map T).prod := by
    intro T j
    induction j with
    | zero => simp [nilCycUp]
    | succ j ih => rw [KLRAlgebra.nilCycUp_succ, ih, List.range_succ, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton]
  have hcongr : ∀ {T U : ℕ → End f} (j : ℕ), (∀ r < j, T r = U r) →
      nilCycUp T j = nilCycUp U j := fun j h => by
    rw [hup, hup, List.map_congr_left fun r hr => h r (List.mem_range.1 hr)]
  refine ⟨Submodule.smul_mem _ _ hp, ?_⟩
  rw [innerPassRight, toEnd_smul f _ hp, toEnd_list_prod f _ hmem, List.map_map,
    hcongr (U := fun r => (if ε = 1 then (1 : k) else -1) •
      blockCross f ε i u [] (m + 1) r) m fun r _ => blockNilCross_eq_smul f ε i u [] (m + 1) r,
    (nilCyc_smul _ _ m).2, hup, List.map_reverse, List.reverse_reverse]
  congr 1
  · split_ifs <;> simp
  · congr 1
    refine List.map_congr_left fun r hr => ?_
    simp only [Function.comp_apply, blockCross, List.append_nil]
    rw [show m + 1 - 2 - r = m - 1 - r by have := List.mem_range.1 hr; omega]

variable {Q : I → I → MvPolynomial (Fin 2) k} [hcore : HasCoreRel α Q R] (hQ0 : Q i i = 0)
  (hf : f.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i))
  (hf' : f'.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i))
  (hg : gen k α a.as (List.replicate p (ε, i)) (capGen ε i) (List.replicate q (-ε, i)) ∈
    cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f'.1)
  (hc : capDiagram k α a.as ε i p q ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) a.as f.1 f'.1)

include hcore hQ0 hf hf'

/-- Between the idempotents of the blocks, carrying the strand of each block next to the other
block across the rest of its block and closing the two by a cap is the middle part of a
differential with a cap. -/
theorem seqIdem_innerPass_capGen_seqIdem :
    (toEnd f (seqIdem k α a.as (twoBlock ε i (p + 1) (q + 1)) []) : f ⟶ f) ≫
      (toEnd f (innerPassLeft k α a.as ε i p (List.replicate (q + 1) (-ε, i)) *
        innerPassRight k α a.as (-ε) i q (List.replicate (p + 1) (ε, i))) : f ⟶ f) ≫
      cell f f' _ hg ≫ (toEnd f' (seqIdem k α a.as (twoBlock ε i p q) []) : f' ⟶ f') =
    cell f f' _ hc := by
  have hL := isBlockFamily_signedLong (I := I) (k := k) (α := α)
  have hS := isBlockFamily_stairDots (I := I) (k := k) (α := α)
  have hB := isBlockFamily_blockIdem (I := I) (k := k) (α := α) (regEx := leftReg)
    (domEx := leftDom) (codEx := leftCod)
  have hl₁ : f.1 = [] ++ List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i) := hf
  have hr₁ : f.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i) ++ [] := by
    rw [hf, List.append_nil]
  have hpair : f.1 = List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] ++
      List.replicate q (-ε, i) := by rw [hf, replicate_pair]
  have hu : List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] =
      List.replicate (p + 1) (ε, i) ++ List.replicate 1 (-ε, i) := by
    simp [List.replicate_succ' (n := p)]
  have hv : [(ε, i), (-ε, i)] ++ List.replicate q (-ε, i) =
      List.replicate 1 (ε, i) ++ List.replicate (q + 1) (-ε, i) := by
    simp [List.replicate_succ (n := q)]
  have hl : f.1 = [] ++ List.replicate p (ε, i) ++
      ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i)) := by rw [hpair]; simp
  have hr : f.1 = List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] ++
      List.replicate q (-ε, i) ++ [] := by rw [hpair, List.append_nil]
  have hNL := isNilHecke_block Q hcore.sub f ε i [] (List.replicate (q + 1) (-ε, i)) (p + 1)
    hQ0 hl₁
  have hNR := isNilHecke_block Q hcore.sub f (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1)
    hQ0 hr₁
  -- the inner parts of the blocks
  have hLi : nilLong (blockNilCross f ε i [] ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i)) p) p =
      nilLong (blockNilCross f ε i [] (List.replicate (q + 1) (-ε, i)) (p + 1)) p := by
    rw [hv]
    refine nilLong_congr fun r hr' => ?_
    have h1 := blockNilCross_sub f ε i [] (List.replicate (q + 1) (-ε, i))
      (s := 0) (m := p) (t := 1) hr'
    simpa using h1
  have hRi : nilLong (blockNilCross f (-ε) i (List.replicate p (ε, i) ++ [(ε, i), (-ε, i)])
      [] q) q =
      nilLong (fun r => blockNilCross f (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1) (r + 1))
        q := by
    rw [hu]
    refine nilLong_congr fun r hr' => ?_
    have h1 := blockNilCross_sub f (-ε) i (List.replicate (p + 1) (ε, i)) []
      (s := 1) (m := q) (t := 0) hr'
    simpa [show 1 + q + 0 = q + 1 by omega] using h1
  obtain ⟨hcl, ecl⟩ := innerPassLeft_eq f ε i p (List.replicate (q + 1) (-ε, i)) hl₁
  obtain ⟨hcr, ecr⟩ := innerPassRight_eq f (-ε) i q (List.replicate (p + 1) (ε, i)) hr₁
  -- the smaller idempotents move through the cap
  have hmove := toEnd_blocks_comp_gen (R := R) hB hB (g := capGen ε i)
    (fun lam u v => gen_capGen_mem_cells lam ε i u v)
    (fun μ => wordAct_pair (α := α) ε i μ) ε (-ε) i p q (f := f) (f' := f') hpair
    (by rw [hf', List.append_nil]) hg
  simp only [List.nil_append, List.append_nil] at hmove
  rw [← seqIdem_twoBlock] at hmove
  have hmoveS := toEnd_blocks_comp_gen (R := R) hS hS (g := capGen ε i)
    (fun lam u v => gen_capGen_mem_cells lam ε i u v)
    (fun μ => wordAct_pair (α := α) ε i μ) ε (-ε) i p q (f := f) (f' := f') hpair
    (by rw [hf', List.append_nil]) hg
  simp only [List.nil_append, List.append_nil] at hmoveS
  have key : toEnd f (blockIdem k α a.as ε i p [] ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i)) *
          blockIdem k α a.as (-ε) i q (List.replicate p (ε, i) ++ [(ε, i), (-ε, i)]) []) *
        toEnd f (innerPassLeft k α a.as ε i p (List.replicate (q + 1) (-ε, i)) *
          innerPassRight k α a.as (-ε) i q (List.replicate (p + 1) (ε, i))) *
        toEnd f (seqIdem k α a.as (twoBlock ε i (p + 1) (q + 1)) []) =
      toEnd f (stairDots k α a.as ε i p [] ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i)) *
          stairDots k α a.as (-ε) i q (List.replicate p (ε, i) ++ [(ε, i), (-ε, i)]) []) *
        toEnd f (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i)) *
          signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) []) := by
    have hcomm : ∀ {y : End f}, IsRightPart f (List.replicate (p + 1) (ε, i))
        (List.replicate (q + 1) (-ε, i)) y →
        ∀ r, r + 1 < p + 1 → Commute (blockNilCross f ε i [] (List.replicate (q + 1) (-ε, i))
          (p + 1) r) y := by
      intro y hy r hr'
      rw [blockNilCross_eq_smul]
      exact ((isLeftPart_blockCross f ε i (p + 1) _ hr').commute hf hy).smul_left _
    have hcy : ∀ {y : End f}, IsRightPart f (List.replicate (p + 1) (ε, i))
        (List.replicate (q + 1) (-ε, i)) y →
        Commute (nilCyc (blockNilCross f ε i [] (List.replicate (q + 1) (-ε, i)) (p + 1)) p) y :=
      fun {y} hy => KLRAlgebra.nilCyc_mul_comm _ fun r hr' => (hcomm hy r (by omega)).eq
    have hrI : IsRightPart f (List.replicate (p + 1) (ε, i)) (List.replicate (q + 1) (-ε, i))
        (toEnd f (blockIdem k α a.as (-ε) i q
          (List.replicate p (ε, i) ++ [(ε, i), (-ε, i)]) [])) := by
      refine ⟨blockIdem k α a.as (-ε) i q [(-ε, i)] [], ?_, ?_⟩
      · simpa [List.replicate_succ] using hB.mem_cells a.as (-ε) i q [(-ε, i)] []
      · rw [hB.whisk_eq (lam := a.as) (mu := a.as) (-ε) i q _ [] _ [] rfl, hu]
        rfl
    have hlI : IsLeftPart f (List.replicate (p + 1) (ε, i)) (List.replicate (q + 1) (-ε, i))
        (toEnd f (blockIdem k α a.as ε i p []
          ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i)))) := by
      refine ⟨blockIdem k α (wordAct (act α) (List.replicate (q + 1) (-ε, i)) a.as) ε i p []
        [(ε, i)], ?_, ?_⟩
      · simpa [List.replicate_succ' (n := p)] using hB.mem_cells
          (wordAct (act α) (List.replicate (q + 1) (-ε, i)) a.as) ε i p [] [(ε, i)]
      · rw [hB.whisk_eq ε i p [] _ [] [(ε, i)] rfl, hv]
        rfl
    rw [toEnd_mul f (hB.mem_of_eq f ε i _ [] _ hl) (hB.mem_of_eq f (-ε) i _ _ [] hr),
      toEnd_mul f (hS.mem_of_eq f ε i _ [] _ hl) (hS.mem_of_eq f (-ε) i _ _ [] hr),
      toEnd_mul f hcl hcr, ecl, ecr, seqIdem_twoBlock,
      toEnd_two_blocks hB hB f hf, toEnd_two_blocks hL hL f hf]
    have hcyR : IsRightPart f (List.replicate (p + 1) (ε, i)) (List.replicate (q + 1) (-ε, i))
        (toEnd f (blockIdem k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) [])) :=
      isRightPart_block f (-ε) i (q + 1) _ hB
    have hcu : Commute (toEnd f (blockIdem k α a.as ε i p []
        ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i))))
        (nilCycUp (blockNilCross f (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1)) q) := by
      refine (KLRAlgebra.nilCycUp_mul_comm _ fun r hr' => ?_).symm
      rw [blockNilCross_eq_smul]
      exact ((hlI.commute hf (isRightPart_blockCross f (-ε) i (q + 1) _
        (by omega))).symm.smul_left _).eq
    rw [hcu.mul_mul_mul_comm, ((hlI.commute hf hcyR).mul_left (hcy hcyR)).mul_mul_mul_comm]
    have eL : toEnd f (blockIdem k α a.as ε i p []
          ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i))) *
          nilCyc (blockNilCross f ε i [] (List.replicate (q + 1) (-ε, i)) (p + 1)) p *
        toEnd f (blockIdem k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i))) =
        toEnd f (stairDots k α a.as ε i p [] ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i))) *
          toEnd f (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i))) := by
      rw [toEnd_blockIdem_eq_nil f ε i [] _ p hl, toEnd_blockIdem_eq_nil f ε i [] _ _ hl₁,
        toEnd_stairDots f ε i [] _ p hl, toEnd_signedLong f ε i [] _ hl₁, hLi,
        mul_assoc (nilStair _ p) (nilLong _ p), ← KLRAlgebra.nilLong_succ, mul_assoc,
        ← mul_assoc (nilLong _ (p + 1)),
        hNL.nilLong_mul_nilStair_mul _ fun r hr' => hNL.cross_mul_nilLong hr' le_rfl]
    have eR : toEnd f (blockIdem k α a.as (-ε) i q
          (List.replicate p (ε, i) ++ [(ε, i), (-ε, i)]) []) *
          nilCycUp (blockNilCross f (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1)) q *
        toEnd f (blockIdem k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) []) =
        toEnd f (stairDots k α a.as (-ε) i q
          (List.replicate p (ε, i) ++ [(ε, i), (-ε, i)]) []) *
          toEnd f (signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) []) := by
      rw [toEnd_blockIdem_eq_nil f (-ε) i _ [] q hr, toEnd_blockIdem_eq_nil f (-ε) i _ [] _ hr₁,
        toEnd_stairDots f (-ε) i _ [] q hr, toEnd_signedLong f (-ε) i _ [] hr₁, hRi,
        mul_assoc (nilStair _ q) (nilLong _ q),
        ← hNR.nilLong_succ_eq_shift_mul_nilCycUp le_rfl, mul_assoc,
        ← mul_assoc (nilLong _ (q + 1)),
        hNR.nilLong_mul_nilStair_mul _ fun r hr' => hNR.cross_mul_nilLong hr' le_rfl]
    rw [eL, eR]
    have hcS : Commute (toEnd f (stairDots k α a.as ε i p []
          ([(ε, i), (-ε, i)] ++ List.replicate q (-ε, i))))
        (toEnd f (signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) [])) := by
      refine IsLeftPart.commute hf ?_ (isRightPart_block f (-ε) i (q + 1) _ hL)
      refine ⟨stairDots k α (wordAct (act α) (List.replicate (q + 1) (-ε, i)) a.as) ε i p []
        [(ε, i)], ?_, ?_⟩
      · simpa [List.replicate_succ' (n := p)] using hS.mem_cells
          (wordAct (act α) (List.replicate (q + 1) (-ε, i)) a.as) ε i p [] [(ε, i)]
      · rw [hS.whisk_eq ε i p [] _ [] [(ε, i)] rfl, hv]
        rfl
    rw [hcS.mul_mul_mul_comm]
  rw [cell_capDiagram hf hf' hc hg]
  simp only [End.mul_def] at key
  rw [← hmove, ← hmoveS]
  rw [reassoc_of% key]

end FoamCat
