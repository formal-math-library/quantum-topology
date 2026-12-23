/-
A cap or a cup between two blocks can be freed from the crossings of the blocks.
-/
import Canon.Lemmas.FoamCategories.Rickard.LongSpans
import Canon.Lemmas.FoamCategories.Rickard.Square

/-!
# A cap or a cup between two blocks freed from the crossings of the blocks

The dots on the strands of two blocks other than the two that a cap between the blocks joins move
through the cap, and the longest crossing of a block spans the unit with these dots
(`KLRAlgebra.IsNilHecke.one_mem_closure_dots_mul_long_mul`). So if the crossings of all the
strands of two blocks, the cap between them and the staircases of the strands that remain vanish,
the cap alone vanishes (`FoamCat.cap_eq_zero_of_capDiagram_eq_zero`), and if a cup between two
blocks vanishes against the idempotents of the blocks, the cup alone vanishes
(`FoamCat.cup_eq_zero_of_cup_idem_eq_zero`). The relations used are those of a nilHecke ring on
each block and the interchange law.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody
open KLRAlgebra (nilLong)

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- The 2-endomorphisms of the source that a 2-morphism turns into 2-endomorphisms of the
target. -/
def passingBefore {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) R} {f f' : a ⟶ b} (G : f ⟶ f') : Subring (End f) where
  carrier := {x | ∃ x' : End f', (x : f ⟶ f) ≫ G = G ≫ (x' : f' ⟶ f')}
  one_mem' := ⟨1, by simp [End.one_def]⟩
  zero_mem' := ⟨0, by rw [Limits.zero_comp, Limits.comp_zero]⟩
  mul_mem' := by
    rintro x y ⟨x', hx⟩ ⟨y', hy⟩
    exact ⟨x' * y', by simp only [End.mul_def, Category.assoc, hx, reassoc_of% hy]⟩
  add_mem' := by
    rintro x y ⟨x', hx⟩ ⟨y', hy⟩
    exact ⟨x' + y', by rw [Preadditive.add_comp, Preadditive.comp_add, hx, hy]⟩
  neg_mem' := by
    rintro x ⟨x', hx⟩
    exact ⟨-x', by rw [Preadditive.neg_comp, Preadditive.comp_neg, hx]⟩

/-- The 2-endomorphisms of the target that a 2-morphism turns into 2-endomorphisms of the
source. -/
def passingAfter {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) R} {f f' : a ⟶ b} (G : f ⟶ f') : Subring (End f') where
  carrier := {x | ∃ x' : End f, (x' : f ⟶ f) ≫ G = G ≫ (x : f' ⟶ f')}
  one_mem' := ⟨1, by simp [End.one_def]⟩
  zero_mem' := ⟨0, by rw [Limits.zero_comp, Limits.comp_zero]⟩
  mul_mem' := by
    rintro x y ⟨x', hx⟩ ⟨y', hy⟩
    exact ⟨x' * y', by simp only [End.mul_def, Category.assoc, hx, reassoc_of% hy]⟩
  add_mem' := by
    rintro x y ⟨x', hx⟩ ⟨y', hy⟩
    exact ⟨x' + y', by rw [Preadditive.add_comp, Preadditive.comp_add, hx, hy]⟩
  neg_mem' := by
    rintro x ⟨x', hx⟩
    exact ⟨-x', by rw [Preadditive.neg_comp, Preadditive.comp_neg, hx]⟩

/-- The diagram `1` forms a family of diagrams on blocks. -/
theorem isBlockFamily_one : IsBlockFamily α leftReg leftDom leftCod
    (fun _ _ _ _ _ _ => (1 : PreCell k (Letter I) (Gen I X (LeftGen I X)))) where
  mem_cells _ _ _ _ _ _ := one_mem_cells _ _
  whisk_eq _ _ _ _ _ _ _ _ := map_one _

/-- The dots on the strand number `r` form a family of diagrams on blocks, completed by `1` on
blocks with no such strand. -/
theorem isBlockFamily_dotAt (r : ℕ) : IsBlockFamily α leftReg leftDom leftCod
    (fun lam ε i m u v => if r < m then strandDot k α lam ε i (u ++ List.replicate r (ε, i))
      (List.replicate (m - 1 - r) (ε, i) ++ v) else
        (1 : PreCell k (Letter I) (Gen I X (LeftGen I X)))) where
  mem_cells lam ε i m u v := by
    split_ifs with hr
    · have h := strandDot_block_mem (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod) lam ε i u v r (m - 1 - r)
      rwa [show r + 1 + (m - 1 - r) = m by omega] at h
    · exact one_mem_cells _ _
  whisk_eq ε i m u' v' u v hv := by
    split_ifs with hr
    · rw [whisk_strandDot_of_eq ε i u' v' _ _ hv, List.append_assoc, List.append_assoc]
    · exact map_one _

variable {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
  (Gen.cod leftCod) R} {ε : ℤˣ} {i : I} {p q : ℕ}

/-- The dot on a strand of the left block stands on that block however the rest is written. -/
theorem dot_left_eq (m : ℕ) {r : ℕ} (hr : r < p) (hm : m = p + 1) (w : List (Letter I))
    (lam : X) :
    strandDot k α lam ε i (List.replicate r (ε, i))
        (List.replicate (p - 1 - r) (ε, i) ++ ([(ε, i), (-ε, i)] ++ w)) =
      (strandDot k α lam ε i ([] ++ List.replicate r (ε, i))
        (List.replicate (m - 1 - r) (ε, i) ++ ((-ε, i) :: w)) :
          PreCell k (Letter I) (Gen I X (LeftGen I X))) := by
  subst hm
  rw [show p + 1 - 1 - r = p - 1 - r + 1 by omega, List.replicate_succ']
  simp

/-- The dot on a strand of the right block stands on that block however the rest is written. -/
theorem dot_right_eq (m : ℕ) {r : ℕ} (hr : r < q) (hm : m = q + 1) (lam : X) :
    strandDot k α lam (-ε) i
        (List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] ++ List.replicate r (-ε, i))
        (List.replicate (q - 1 - r) (-ε, i)) =
      (strandDot k α lam (-ε) i (List.replicate (p + 1) (ε, i) ++ List.replicate (r + 1) (-ε, i))
        (List.replicate (m - 1 - (r + 1)) (-ε, i) ++ []) :
          PreCell k (Letter I) (Gen I X (LeftGen I X))) := by
  subst hm
  rw [show q + 1 - 1 - (r + 1) = q - 1 - r by omega, List.replicate_succ' (n := p),
    List.replicate_succ (n := r)]
  simp

section Cap

variable {f f' : a ⟶ b}
  (hf : f.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i))
  (hf' : f'.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i))
  (hg : gen k α a.as (List.replicate p (ε, i)) (capGen ε i) (List.replicate q (-ε, i)) ∈
    cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f'.1)

include hf hf'

/-- The dots on the strands that a cap between two blocks leaves alone pass the cap. -/
theorem blockDot_mem_passingBefore :
    (∀ r < p, blockDot f ε i [] (List.replicate (q + 1) (-ε, i)) (p + 1) r ∈
        passingBefore (cell f f' _ hg)) ∧
      ∀ r < q, blockDot f (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1) (r + 1) ∈
        passingBefore (cell f f' _ hg) := by
  have hpair : f.1 = List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] ++
      List.replicate q (-ε, i) := by rw [hf, replicate_pair]
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h := toEnd_blocks_comp_gen (R := R) (isBlockFamily_dotAt r) isBlockFamily_one
      (g := capGen ε i) (fun lam u v => gen_capGen_mem_cells lam ε i u v)
      (fun μ => wordAct_pair (α := α) ε i μ) ε (-ε) i p q (f := f) (f' := f') hpair
      (by rw [hf', List.append_nil]) hg
    simp only [hr, if_true, mul_one, List.nil_append] at h
    rw [dot_left_eq (p + 1) hr rfl] at h
    exact ⟨_, h⟩
  · have h := toEnd_blocks_comp_gen (R := R) isBlockFamily_one (isBlockFamily_dotAt r)
      (g := capGen ε i) (fun lam u v => gen_capGen_mem_cells lam ε i u v)
      (fun μ => wordAct_pair (α := α) ε i μ) ε (-ε) i p q (f := f) (f' := f') hpair
      (by rw [hf', List.append_nil]) hg
    simp only [hr, if_true, one_mul, List.append_nil] at h
    rw [dot_right_eq (q + 1) hr rfl] at h
    exact ⟨_, h⟩

variable {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} [hcore : HasCoreRel α Q R]
  (hQ0 : Q i i = 0)

include hcore hQ0

/-- If the crossings of all the strands of two blocks, the cap between them and the staircases
of the remaining strands vanish, then the cap vanishes. -/
theorem cap_eq_zero_of_capDiagram_eq_zero
    (hc : capDiagram k α a.as ε i p q ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f'.1)
    (h0 : cell f f' _ hc = 0) : cell f f' _ hg = 0 := by
  have hL := isBlockFamily_signedLong (I := I) (k := k) (α := α)
  have hS := isBlockFamily_stairDots (I := I) (k := k) (α := α)
  have hpair : f.1 = List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] ++
      List.replicate q (-ε, i) := by rw [hf, replicate_pair]
  have hr₁ : f.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i) ++ [] := by
    rw [hf, List.append_nil]
  have hr₀ : f'.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i) ++ [] := by
    rw [hf', List.append_nil]
  set G := cell f f' _ hg with hG
  -- the staircases can be left out
  have hmove := toEnd_blocks_comp_gen (R := R) (hS.mul hL) (hS.mul hL) (g := capGen ε i)
    (fun lam u v => gen_capGen_mem_cells lam ε i u v)
    (fun μ => wordAct_pair (α := α) ε i μ) ε (-ε) i p q (f := f) (f' := f') hpair
    (by rw [hf', List.append_nil]) hg
  simp only [List.nil_append, List.append_nil] at hmove
  rw [← long_idem_stair_blocks hQ0 f' hf'] at hmove
  rw [cell_capDiagram hf hf' hc hg] at h0
  simp only [End.mul_def, Category.assoc, ← hG] at hmove
  have h1 : (toEnd f (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i)) *
      signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) []) : f ⟶ f) ≫ G = 0 := by
    rw [← long_absorb_blocks hQ0 f hpair, End.mul_def, Category.assoc, hmove, reassoc_of% h0,
      Limits.zero_comp]
  -- the crossings can be left out
  set LL := toEnd f (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i))) with hLL
  set LR := toEnd f (signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) [])
    with hLR
  rw [toEnd_two_blocks hL hL f hf, ← hLL, ← hLR, End.mul_def, Category.assoc] at h1
  obtain ⟨hl, hr⟩ := blockDot_mem_passingBefore hf hf' hg
  have hNL := isNilHecke_block Q hcore.sub f ε i [] (List.replicate (q + 1) (-ε, i)) (p + 1) hQ0 hf
  have hNR := isNilHecke_block Q hcore.sub f (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1)
    hQ0 hr₁
  have h2 : (LR : f ⟶ f) ≫ G = 0 := by
    let K : AddSubgroup (End f) :=
      { carrier := {x | (x : f ⟶ f) ≫ LR ≫ G = 0}
        zero_mem' := Limits.zero_comp
        add_mem' := fun {x y} (hx : _ = 0) (hy : _ = 0) =>
          show ((x : f ⟶ f) + y) ≫ _ = 0 by rw [Preadditive.add_comp, hx, hy, add_zero]
        neg_mem' := fun {x} (hx : _ = 0) =>
          show (-(x : f ⟶ f)) ≫ _ = 0 by rw [Preadditive.neg_comp, hx, neg_zero] }
    have h3 := (AddSubgroup.closure_le K).2 ?_ (hNL.one_mem_closure_dots_mul_long_mul
      (passingBefore G ⊓ Subring.centralizer {LR}) fun r hr' => ⟨hl r hr', ?_⟩)
    · exact (Category.id_comp _).symm.trans (show (𝟙 f) ≫ LR ≫ G = 0 from h3)
    · rintro x ⟨y, ⟨⟨y', hy⟩, hyc⟩, z, rfl⟩
      have hc' : LR * y = y * LR := Subring.mem_centralizer_iff.1 hyc LR rfl
      show (y * nilLong _ (p + 1) * z : End f) ≫ (LR : f ⟶ f) ≫ G = 0
      rw [← toEnd_signedLong f ε i [] _ hf, ← hLL]
      simp only [End.mul_def, Category.assoc] at hc' ⊢
      rw [reassoc_of% hc', hy, reassoc_of% h1, Limits.zero_comp, Limits.comp_zero]
    · refine Subring.mem_centralizer_iff.2 fun g hgm => ?_
      obtain rfl : g = LR := hgm
      exact ((isLeftPart_blockDot f ε i (p + 1) _ (by omega)).commute hf
        (isRightPart_block f (-ε) i (q + 1) _ hL)).eq.symm
  -- the second crossing, read from the other end
  have hflip := hNR.flip
  have hLR' : LR = nilLong (blockNilCross f (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1))
      (q + 1) := toEnd_signedLong f (-ε) i _ [] hr₁
  set LR' := nilLong (fun r => -blockNilCross f (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1)
    (q + 1 - 2 - r)) (q + 1) with hLR''
  have hTL : ∀ r, r + 1 < q + 1 → blockNilCross f (-ε) i (List.replicate (p + 1) (ε, i)) []
      (q + 1) r * LR' = 0 := by
    intro r hr'
    have h4 := hflip.cross_mul_nilLong (a := q + 1 - 2 - r) (by omega) le_rfl
    simp only [show q + 1 - 2 - (q + 1 - 2 - r) = r by omega, neg_mul, neg_eq_zero] at h4
    exact h4
  have h5 : (LR' : f ⟶ f) ≫ G = 0 := by
    rw [← hNR.nilLong_mul_nilStair_mul LR' hTL, ← hLR']
    simp only [End.mul_def, Category.assoc, h2, Limits.comp_zero]
  let K' : AddSubgroup (End f) :=
    { carrier := {x | (x : f ⟶ f) ≫ G = 0}
      zero_mem' := Limits.zero_comp
      add_mem' := fun {x y} (hx : _ = 0) (hy : _ = 0) =>
        show ((x : f ⟶ f) + y) ≫ _ = 0 by rw [Preadditive.add_comp, hx, hy, add_zero]
      neg_mem' := fun {x} (hx : _ = 0) =>
        show (-(x : f ⟶ f)) ≫ _ = 0 by rw [Preadditive.neg_comp, hx, neg_zero] }
  have h6 := (AddSubgroup.closure_le K').2 ?_
    (hflip.one_mem_closure_dots_mul_long_mul (passingBefore G) fun r hr' => ?_)
  · exact (Category.id_comp _).symm.trans (show (𝟙 f) ≫ G = 0 from h6)
  · rintro x ⟨y, ⟨y', hy⟩, z, rfl⟩
    show (y * LR' * z : End f) ≫ G = 0
    simp only [End.mul_def, Category.assoc, hy, reassoc_of% h5, Limits.zero_comp, Limits.comp_zero]
  · have := hr (q - 1 - r) (by omega)
    rwa [show q - 1 - r + 1 = q + 1 - 1 - r by omega] at this

end Cap

section Cup

variable {f f' : a ⟶ b}
  (hf : f.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i))
  (hf' : f'.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i))
  (hg : cupDiagram k α a.as ε i p q ∈
    cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f'.1)

include hf hf'

/-- The dots on the strands that a cup between two blocks leaves alone pass the cup. -/
theorem blockDot_mem_passingAfter :
    (∀ r < p, blockDot f' ε i [] (List.replicate (q + 1) (-ε, i)) (p + 1) r ∈
        passingAfter (cell f f' _ hg)) ∧
      ∀ r < q, blockDot f' (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1) (r + 1) ∈
        passingAfter (cell f f' _ hg) := by
  have hpair : f'.1 = List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] ++
      List.replicate q (-ε, i) := by rw [hf', replicate_pair]
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h := toEnd_blocks_comp_gen (R := R) (isBlockFamily_dotAt r) isBlockFamily_one
      (g := cupGen ε i) (fun lam u v => gen_cupGen_mem_cells lam ε i u v)
      (fun μ => (wordAct_pair (α := α) ε i μ).symm) ε (-ε) i p q (f := f) (f' := f')
      (by rw [hf, List.append_nil]) hpair hg
    simp only [hr, if_true, mul_one, List.nil_append] at h
    rw [dot_left_eq (p + 1) hr rfl] at h
    exact ⟨_, h⟩
  · have h := toEnd_blocks_comp_gen (R := R) isBlockFamily_one (isBlockFamily_dotAt r)
      (g := cupGen ε i) (fun lam u v => gen_cupGen_mem_cells lam ε i u v)
      (fun μ => (wordAct_pair (α := α) ε i μ).symm) ε (-ε) i p q (f := f) (f' := f')
      (by rw [hf, List.append_nil]) hpair hg
    simp only [hr, if_true, one_mul, List.append_nil] at h
    rw [dot_right_eq (q + 1) hr rfl] at h
    exact ⟨_, h⟩

variable {Q : I → I → MvPolynomial (Fin 2) k} [hcore : HasCoreRel α Q R] (hQ0 : Q i i = 0)

include hcore hQ0

/-- If a cup between two blocks vanishes against the idempotents of the blocks, then the cup
vanishes. -/
theorem cup_eq_zero_of_cup_idem_eq_zero
    (h0 : cell f f' _ hg ≫
      (toEnd f' (seqIdem k α a.as (twoBlock ε i (p + 1) (q + 1)) []) : f' ⟶ f') = 0) :
    cell f f' _ hg = 0 := by
  have hL := isBlockFamily_signedLong (I := I) (k := k) (α := α)
  have hl₁ : f'.1 = [] ++ List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i) := hf'
  have hr₁ : f'.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i) ++ [] := by
    rw [hf', List.append_nil]
  set G := cell f f' _ hg with hG
  obtain ⟨hl, hr⟩ := blockDot_mem_passingAfter hf hf' hg
  have hNL := isNilHecke_block Q hcore.sub f' ε i [] (List.replicate (q + 1) (-ε, i)) (p + 1)
    hQ0 hl₁
  have hNR := isNilHecke_block Q hcore.sub f' (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1)
    hQ0 hr₁
  set LL := toEnd f' (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i))) with hLL
  set LR := toEnd f' (signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) [])
    with hLR
  set eL := toEnd f' (blockIdem k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i))) with heL
  set eR := toEnd f' (blockIdem k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) [])
    with heR
  have e1 : LL * eL = LL := by
    rw [hLL, heL, toEnd_signedLong f' ε i [] _ hl₁, toEnd_blockIdem_eq_nil f' ε i [] _ _ hl₁,
      ← mul_assoc, hNL.nilLong_mul_nilStair_mul _ fun r hr' => hNL.cross_mul_nilLong hr' le_rfl]
  have e2 : LR * eR = LR := by
    rw [hLR, heR, toEnd_signedLong f' (-ε) i _ [] hr₁,
      toEnd_blockIdem_eq_nil f' (-ε) i _ [] _ hr₁, ← mul_assoc,
      hNR.nilLong_mul_nilStair_mul _ fun r hr' => hNR.cross_mul_nilLong hr' le_rfl]
  have hll := isLeftPart_block f' ε i (p + 1) (List.replicate (q + 1) (-ε, i)) hL
  have hcomm := hll.commute hf' (isRightPart_block f' (-ε) i (q + 1) _ isBlockFamily_blockIdem)
  have h1 : G ≫ (LL : f' ⟶ f') ≫ LR = 0 := by
    have e3 : LR * LL * (eR * eL) = LR * LL := by rw [hcomm.mul_mul_mul_comm, e1, e2]
    rw [seqIdem_twoBlock, toEnd_two_blocks isBlockFamily_blockIdem isBlockFamily_blockIdem f' hf',
      ← heL, ← heR, End.mul_def] at h0
    simp only [End.mul_def, Category.assoc] at e3
    rw [← e3, reassoc_of% h0, Limits.zero_comp]
  have hLRLL : LL * LR = LR * LL :=
    (hll.commute hf' (isRightPart_block f' (-ε) i (q + 1) _ hL)).eq
  have h2 : G ≫ (LR : f' ⟶ f') = 0 := by
    let K : AddSubgroup (End f') :=
      { carrier := {x | G ≫ (LR : f' ⟶ f') ≫ x = 0}
        zero_mem' := by show _ ≫ _ ≫ _ = 0; rw [Limits.comp_zero, Limits.comp_zero]
        add_mem' := fun {x y} (hx : _ = 0) (hy : _ = 0) =>
          show G ≫ (LR : f' ⟶ f') ≫ ((x : f' ⟶ f') + y) = 0 by
            rw [Preadditive.comp_add, Preadditive.comp_add, hx, hy, add_zero]
        neg_mem' := fun {x} (hx : _ = 0) =>
          show G ≫ (LR : f' ⟶ f') ≫ (-(x : f' ⟶ f')) = 0 by
            rw [Preadditive.comp_neg, Preadditive.comp_neg, hx, neg_zero] }
    have h3 := (AddSubgroup.closure_le K).2 ?_ (hNL.one_mem_closure_mul_long_mul_dots le_rfl
      (passingAfter G ⊓ Subring.centralizer {LR}) fun r hr' => ⟨hl r hr', ?_⟩)
    · simpa [End.one_def] using (show G ≫ (LR : f' ⟶ f') ≫ (1 : End f') = 0 from h3)
    · rintro x ⟨y, z, ⟨⟨z', hz⟩, hzc⟩, rfl⟩
      have hc' : LR * z = z * LR := Subring.mem_centralizer_iff.1 hzc LR rfl
      show G ≫ (LR : f' ⟶ f') ≫ (y * nilLong _ (p + 1) * z : End f') = 0
      rw [← toEnd_signedLong f' ε i [] _ hl₁, ← hLL]
      simp only [End.mul_def] at hc' hLRLL ⊢
      rw [← reassoc_of% hc', ← reassoc_of% hz, reassoc_of% hLRLL, reassoc_of% h1,
        Limits.zero_comp, Limits.comp_zero]
    · refine Subring.mem_centralizer_iff.2 fun g hgm => ?_
      obtain rfl : g = LR := hgm
      exact ((isLeftPart_blockDot f' ε i (p + 1) _ (by omega)).commute hf'
        (isRightPart_block f' (-ε) i (q + 1) _ hL)).eq.symm
  -- the second crossing, read from the other end
  have hflip := hNR.flip
  have hLR' : LR = nilLong (blockNilCross f' (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1))
      (q + 1) := toEnd_signedLong f' (-ε) i _ [] hr₁
  set LR' := nilLong (fun r => -blockNilCross f' (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1)
    (q + 1 - 2 - r)) (q + 1) with hLR''
  have h5 : G ≫ (LR' : f' ⟶ f') = 0 := by
    rw [← hNR.mul_nilStair_mul_nilLong le_rfl LR' fun r hr' => ?_, ← hLR']
    · simp only [End.mul_def, reassoc_of% h2, Limits.zero_comp]
    · have h4 := hflip.nilLong_mul_cross (a := q + 1 - 2 - r) (by omega) le_rfl
      simp only [show q + 1 - 2 - (q + 1 - 2 - r) = r by omega, mul_neg, neg_eq_zero] at h4
      exact h4
  let K' : AddSubgroup (End f') :=
    { carrier := {x | G ≫ (x : f' ⟶ f') = 0}
      zero_mem' := Limits.comp_zero
      add_mem' := fun {x y} (hx : _ = 0) (hy : _ = 0) =>
        show G ≫ ((x : f' ⟶ f') + y) = 0 by rw [Preadditive.comp_add, hx, hy, add_zero]
      neg_mem' := fun {x} (hx : _ = 0) =>
        show G ≫ (-(x : f' ⟶ f')) = 0 by rw [Preadditive.comp_neg, hx, neg_zero] }
  have h6 := (AddSubgroup.closure_le K').2 ?_
    (hflip.one_mem_closure_mul_long_mul_dots le_rfl (passingAfter G) fun r hr' => ?_)
  · exact (Category.comp_id _).symm.trans (show G ≫ 𝟙 f' = 0 from h6)
  · rintro x ⟨y, z, ⟨z', hz⟩, rfl⟩
    show G ≫ (y * LR' * z : End f') = 0
    simp only [End.mul_def, ← reassoc_of% hz, reassoc_of% h5, Limits.zero_comp,
      Limits.comp_zero]
  · have := hr (q - 1 - r) (by omega)
    rwa [show q - 1 - r + 1 = q + 1 - 1 - r by omega] at this

end Cup

section Idempotents

variable {Q : I → I → MvPolynomial (Fin 2) k} [hcore : HasCoreRel α Q R] (hQ0 : Q i i = 0)

include hcore hQ0

omit hcore hQ0 in
/-- The idempotent of two blocks after their staircases is their staircases and crossings
followed by the staircases. -/
theorem stairDots_comp_seqIdem (f : a ⟶ b)
    (hf : f.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i)) :
    toEnd f (seqIdem k α a.as (twoBlock ε i p q) []) *
        toEnd f (stairDots k α a.as ε i p [] (List.replicate q (-ε, i)) *
          stairDots k α a.as (-ε) i q (List.replicate p (ε, i)) []) =
      toEnd f (stairDots k α a.as ε i p [] (List.replicate q (-ε, i)) *
          stairDots k α a.as (-ε) i q (List.replicate p (ε, i)) []) *
        toEnd f (stairDots k α a.as ε i p [] (List.replicate q (-ε, i)) *
          signedLong k α a.as ε i p [] (List.replicate q (-ε, i)) *
        (stairDots k α a.as (-ε) i q (List.replicate p (ε, i)) [] *
          signedLong k α a.as (-ε) i q (List.replicate p (ε, i)) [])) := by
  have hL := isBlockFamily_signedLong (I := I) (k := k) (α := α)
  have hS := isBlockFamily_stairDots (I := I) (k := k) (α := α)
  have hl : f.1 = [] ++ List.replicate p (ε, i) ++ List.replicate q (-ε, i) := hf
  have hr : f.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i) ++ [] := by
    rw [hf, List.append_nil]
  have hsl := isLeftPart_block f ε i p (List.replicate q (-ε, i)) hS
  have hll := isLeftPart_block f ε i p (List.replicate q (-ε, i)) hL
  have hsr := isRightPart_block f (-ε) i q (List.replicate p (ε, i)) hS
  have hlr := isRightPart_block f (-ε) i q (List.replicate p (ε, i)) hL
  rw [seqIdem_twoBlock, toEnd_two_blocks isBlockFamily_blockIdem isBlockFamily_blockIdem f hf,
    toEnd_two_blocks hS hS f hf, toEnd_two_blocks (hS.mul hL) (hS.mul hL) f hf,
    toEnd_mul f (hS.mem_of_eq f ε i _ [] _ hl) (hL.mem_of_eq f ε i _ [] _ hl),
    toEnd_mul f (hS.mem_of_eq f (-ε) i _ _ [] hr) (hL.mem_of_eq f (-ε) i _ _ [] hr),
    blockIdem_eq_signedLong_mul, blockIdem_eq_signedLong_mul,
    toEnd_mul f (hL.mem_of_eq f ε i _ [] _ hl) (hS.mem_of_eq f ε i _ [] _ hl),
    toEnd_mul f (hL.mem_of_eq f (-ε) i _ _ [] hr) (hS.mem_of_eq f (-ε) i _ _ [] hr),
    ((hsl.commute hf hsr).mul_left (hll.commute hf hsr)).mul_mul_mul_comm,
    ((hsl.commute hf hlr).mul_right (hsl.commute hf hsr)).mul_mul_mul_comm]
  simp only [mul_assoc]

variable {f f' : a ⟶ b}
  (hf : f.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i))
  (hf' : f'.1 = List.replicate p (ε, i) ++ List.replicate q (-ε, i))
  (hc : capDiagram k α a.as ε i p q ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) a.as f.1 f'.1)

include hf hf'

/-- The idempotents of the blocks before and after the splitting of a strand off each block
closed by a cap can be left out: they fix it. -/
theorem seqIdem_capDiagram_seqIdem :
    (toEnd f (seqIdem k α a.as (twoBlock ε i (p + 1) (q + 1)) []) : f ⟶ f) ≫ cell f f' _ hc ≫
        (toEnd f' (seqIdem k α a.as (twoBlock ε i p q) []) : f' ⟶ f') = cell f f' _ hc := by
  have hL := isBlockFamily_signedLong (I := I) (k := k) (α := α)
  have hS := isBlockFamily_stairDots (I := I) (k := k) (α := α)
  have hl₁ : f.1 = [] ++ List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i) := hf
  have hr₁ : f.1 = List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i) ++ [] := by
    rw [hf, List.append_nil]
  have hpair : f.1 = List.replicate p (ε, i) ++ [(ε, i), (-ε, i)] ++
      List.replicate q (-ε, i) := by rw [hf, replicate_pair]
  have hg : gen k α a.as (List.replicate p (ε, i)) (capGen ε i) (List.replicate q (-ε, i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f'.1 := by
    have h := gen_capGen_mem_cells (k := k) (α := α) a.as ε i (List.replicate p (ε, i))
      (List.replicate q (-ε, i))
    rw [replicate_pair, List.append_nil] at h
    rwa [hf, hf']
  have hNL := isNilHecke_block Q hcore.sub f ε i [] (List.replicate (q + 1) (-ε, i)) (p + 1)
    hQ0 hl₁
  have hNR := isNilHecke_block Q hcore.sub f (-ε) i (List.replicate (p + 1) (ε, i)) [] (q + 1)
    hQ0 hr₁
  have hbefore : toEnd f (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i)) *
        signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) []) *
        toEnd f (seqIdem k α a.as (twoBlock ε i (p + 1) (q + 1)) []) =
      toEnd f (signedLong k α a.as ε i (p + 1) [] (List.replicate (q + 1) (-ε, i)) *
        signedLong k α a.as (-ε) i (q + 1) (List.replicate (p + 1) (ε, i)) []) := by
    rw [seqIdem_twoBlock, toEnd_two_blocks hL hL f hf,
      toEnd_two_blocks isBlockFamily_blockIdem isBlockFamily_blockIdem f hf,
      ((isLeftPart_block f ε i (p + 1) _ hL).commute hf
        (isRightPart_block f (-ε) i (q + 1) _ isBlockFamily_blockIdem)).mul_mul_mul_comm,
      toEnd_signedLong f ε i [] _ hl₁, toEnd_signedLong f (-ε) i _ [] hr₁,
      toEnd_blockIdem_eq_nil f ε i [] _ _ hl₁, toEnd_blockIdem_eq_nil f (-ε) i _ [] _ hr₁,
      ← mul_assoc (nilLong (blockNilCross f (-ε) i _ [] (q + 1)) (q + 1)),
      ← mul_assoc (nilLong (blockNilCross f ε i [] _ (p + 1)) (p + 1)),
      hNR.nilLong_mul_nilStair_mul _ fun r hr' => hNR.cross_mul_nilLong hr' le_rfl,
      hNL.nilLong_mul_nilStair_mul _ fun r hr' => hNL.cross_mul_nilLong hr' le_rfl]
  have hmove := toEnd_blocks_comp_gen (R := R) (hS.mul hL) (hS.mul hL) (g := capGen ε i)
    (fun lam u v => gen_capGen_mem_cells lam ε i u v)
    (fun μ => wordAct_pair (α := α) ε i μ) ε (-ε) i p q (f := f) (f' := f') hpair
    (by rw [hf', List.append_nil]) hg
  simp only [List.nil_append, List.append_nil] at hmove
  have hafter := stairDots_comp_seqIdem (R := R) (k := k) f' hf'
  rw [cell_capDiagram hf hf' hc hg]
  simp only [End.mul_def] at hbefore hafter
  simp only [Category.assoc, hafter, reassoc_of% hbefore]
  rw [← reassoc_of% hmove, ← Category.assoc, ← End.mul_def, long_absorb_blocks hQ0 f hpair]

end Idempotents

end FoamCat
