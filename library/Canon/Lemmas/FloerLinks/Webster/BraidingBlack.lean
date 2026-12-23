import Canon.Lemmas.FloerLinks.Webster.BraidingCompose

/-!
# Black pieces over and under crossed red strands

A stack of pieces of Stendhal diagrams over a list of pieces acts on `B_w` as an element of the
algebra at the top, a stack below as one at the bottom, and lists of pieces that differ by an
exchange of heights or by a move through a crossing of red strands have one class in every
context.

## Main definitions

* `FloerLinks.Webster.braidingProduct`: the span of the products `B_σ × B_τ → B_(τσ)`.

## Main results

* `braidingClass_prepend_mem`, `braidingClass_underRaw_mem`: black pieces keep a subspace that
  the two algebras keep.
* `exchange_redCross`: a piece of a Stendhal diagram slides through a crossing of red strands
  whose places it does not move.
-/

universe u v

open MulOpposite

namespace FloerLinks.Webster

open KLR KLR.WStendhalDiagram
open KLRAlgebra (lo hi)
open StendhalAlgebra (Gen genTop genBottom)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} {lam lam' : Fin l → I → ℕ}
  {ν : Multiset I}

/-- A valid piece of a Stendhal diagram is that of a generating diagram. -/
theorem exists_gen_genPieces (lam' : Fin l → I → ℕ) {p : StendhalDiagram.Piece lam ν}
    (hp : p.IsValid) :
    ∃ g : Gen lam' ν, genPieces lam g = [p] ∧ (genTop g).relabel lam = p.top ∧
      (genBottom g).relabel lam = p.bottom := by
  rcases p with ⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩
  · exact ⟨Sum3.in₁ (a, s.relabel lam'), rfl, rfl, rfl⟩
  · exact ⟨Sum3.in₂ (Sum3.in₀ ⟨(a, s.relabel lam'), StendhalTriple.adjacent_of_neighbours hp⟩),
      rfl, rfl, rfl⟩
  · exact ⟨Sum3.in₂ (Sum3.in₁ ⟨(m, s.relabel lam', t.relabel lam'), hp⟩), rfl, rfl, rfl⟩
  · exact ⟨Sum3.in₂ (Sum3.in₂ ⟨(m, s.relabel lam', t.relabel lam'), hp⟩), rfl, rfl, rfl⟩

variable (lam) in
/-- A generating diagram is straight or is one valid piece between its two triples. -/
theorem genPieces_cases (g : Gen lam' ν) :
    (genPieces lam g = [] ∧ genBottom g = genTop g) ∨
      ∃ p : StendhalDiagram.Piece lam ν, genPieces lam g = [p] ∧ p.IsValid ∧
        (genTop g).relabel lam = p.top ∧ (genBottom g).relabel lam = p.bottom := by
  have h := isStack_genPieces lam g
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, hg⟩ | ⟨⟨m, s, t⟩, hg⟩ | ⟨⟨m, s, t⟩, hg⟩
  · exact Or.inl ⟨rfl, rfl⟩
  all_goals exact Or.inr ⟨_, rfl, h.1, h.2.1.symm, rfl⟩

/-- The straight diagram put over lists is the empty list put over them. -/
theorem rawGen_idem (t : StendhalTriple lam' ν) (y : Raw lam ν →₀ k) :
    rawGen (Sum3.in₀ t : Gen lam' ν) y = prepend [] (t.relabel lam) y := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := rawGen (Sum3.in₀ t : Gen lam' ν))
    (g := prepend [] (t.relabel lam)) fun ⟨a, D, b⟩ => ?_) y
  simp only [rawGen, prepend, Finsupp.linearCombination_single, one_smul, IsStack]
  rfl

/-- A valid piece put over lists is put after the stack below it. -/
theorem prepend_cons {p : StendhalDiagram.Piece lam ν} {g : Gen lam' ν}
    (hg : genPieces lam g = [p]) (hgt : (genTop g).relabel lam = p.top)
    (hgb : (genBottom g).relabel lam = p.bottom) (D : List (StendhalDiagram.Piece lam ν))
    (y : Raw lam ν →₀ k) :
    prepend ((p :: D).map Sum.inl) p.top y =
      rawGen g (prepend (D.map Sum.inl) p.bottom y) := by
  classical
  rw [rawGen_prepend, if_pos hgb.symm, hgt, hg]
  rfl

/-- Putting a stack of black pieces over lists is a word in the generating diagrams. -/
theorem exists_rawWord_eq_prepend (lam' : Fin l → I → ℕ)
    (D : List (StendhalDiagram.Piece lam ν)) {b t : StendhalTriple lam ν}
    (hD : IsStack (D.map Sum.inl) b t) :
    ∃ P : FreeAlgebra k (Gen lam' ν), ∀ y : Raw lam ν →₀ k,
      rawWord P y = prepend (D.map Sum.inl) t y := by
  induction D generalizing t with
  | nil =>
    refine ⟨FreeAlgebra.ι k (Sum3.in₀ (t.relabel lam')), fun y => ?_⟩
    rw [rawWord, FreeAlgebra.lift_ι_apply, rawGen_idem]
    rfl
  | cons p D ih =>
    obtain ⟨hp, rfl, hD⟩ := hD
    obtain ⟨g, hg, hgt, hgb⟩ := exists_gen_genPieces lam' hp
    obtain ⟨P, hP⟩ := ih hD
    refine ⟨FreeAlgebra.ι k g * P, fun y => ?_⟩
    rw [map_mul, Module.End.mul_apply, hP, rawWord, FreeAlgebra.lift_ι_apply]
    exact (prepend_cons hg hgt hgb D y).symm

variable (Q : I → I → MvPolynomial (Fin 2) k) {w : Equiv.Perm (Fin l)}

/-- A generating diagram at the top acts on the class of lists. -/
theorem gen_smul_braidingClass (g : Gen lam ν) (y : Raw lam ν →₀ k) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) •
        braidingClass Q lam w ν (toSpan w y) =
      braidingClass Q lam w ν (toSpan w (rawGen g y)) := by
  rw [← topGen_toSpan]
  exact BraidingBimodule.gen_smul_mk g _

/-- A generating diagram at the bottom acts on the class of lists. -/
theorem op_gen_smul_braidingClass (g : Gen (lam ∘ ⇑w⁻¹) ν) (y : Raw lam ν →₀ k) :
    op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹)
        (StendhalAlgebra.mk Q (lam ∘ ⇑w⁻¹) (FreeAlgebra.ι k g))) •
        braidingClass Q lam w ν (toSpan w y) =
      braidingClass Q lam w ν (toSpan w (rawGenBottom g y)) := by
  rw [← bottomGen_toSpan]
  exact BraidingBimodule.op_gen_smul_mk g _

variable {Q} {N : Submodule k (BraidingBimodule Q lam w ν)}

/-- Black pieces above keep a subspace that the algebra at the top keeps. -/
theorem braidingClass_prepend_mem
    (htop : ∀ a : TensorProductAlgebra Q lam ν, ∀ x ∈ N, a • x ∈ N)
    (D : List (StendhalDiagram.Piece lam ν)) {b t : StendhalTriple lam ν}
    (hD : IsStack (D.map Sum.inl) b t) {y : Raw lam ν →₀ k}
    (hy : braidingClass Q lam w ν (toSpan w y) ∈ N) :
    braidingClass Q lam w ν (toSpan w (prepend (D.map Sum.inl) t y)) ∈ N := by
  induction D generalizing t with
  | nil =>
    rw [show prepend ([].map Sum.inl) t y = rawGen (Sum3.in₀ t : Gen lam ν) y from
      (rawGen_idem t y).symm, ← gen_smul_braidingClass]
    exact htop _ _ hy
  | cons p D ih =>
    obtain ⟨hp, rfl, hD⟩ := hD
    obtain ⟨g, hg, hgt, hgb⟩ := exists_gen_genPieces lam hp
    rw [show prepend ((p :: D).map Sum.inl) (Piece.top (Sum.inl p)) y = _ from
      prepend_cons hg hgt hgb D y, ← gen_smul_braidingClass]
    exact htop _ _ (ih hD)

/-- Black pieces below keep a subspace that the algebra at the bottom keeps. -/
theorem braidingClass_underRaw_mem
    (hbot : ∀ a : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν, ∀ x ∈ N, op a • x ∈ N)
    (D : List (StendhalDiagram.Piece lam ν)) {s c : StendhalTriple lam ν}
    (hD : IsStack (D.map Sum.inl) s c) {y : Raw lam ν →₀ k}
    (hy : braidingClass Q lam w ν (toSpan w y) ∈ N) :
    braidingClass Q lam w ν (toSpan w (underRaw s c (D.map Sum.inl) y)) ∈ N := by
  classical
  induction D generalizing c y with
  | nil =>
    obtain rfl : s = c := hD
    have e : underRaw s s ([].map Sum.inl) y =
        rawGenBottom (Sum3.in₀ (s.relabel _) : Gen (lam ∘ ⇑w⁻¹) ν) y := by
      refine LinearMap.congr_fun (raw_ext (f := underRaw s s ([].map Sum.inl))
        (g := rawGenBottom (Sum3.in₀ (s.relabel _) : Gen (lam ∘ ⇑w⁻¹) ν))
        fun ⟨a, D, b⟩ => ?_) y
      simp only [underRaw, rawGenBottom, Finsupp.linearCombination_single, one_smul]
      rfl
    rw [e, ← op_gen_smul_braidingClass]
    exact hbot _ _ hy
  | cons p D ih =>
    obtain ⟨hp, rfl, hD⟩ := hD
    obtain ⟨g, hg, hgt, hgb⟩ := exists_gen_genPieces (lam ∘ ⇑w⁻¹) hp
    have e : underRaw s p.top ((p :: D).map Sum.inl) y =
        underRaw s p.bottom (D.map Sum.inl) (rawGenBottom g y) := by
      refine LinearMap.congr_fun (raw_ext (f := underRaw s p.top ((p :: D).map Sum.inl))
        (g := underRaw s p.bottom (D.map Sum.inl) ∘ₗ rawGenBottom g) fun ⟨a, E, b⟩ => ?_) y
      simp only [LinearMap.comp_apply, underRaw, rawGenBottom, Finsupp.linearCombination_single,
        one_smul, hg, hgt, hgb]
      by_cases ha : a = p.top
      · rw [if_pos ha, if_pos ha, Finsupp.linearCombination_single, one_smul, if_pos rfl]
        simp
      · rw [if_neg ha, if_neg ha, map_zero]
    exact e ▸ ih hD (by rw [← op_gen_smul_braidingClass]; exact hbot _ _ hy)

/-! ### Lists with one class in every context -/

/-- A piece that keeps the places of two joined red strands slides through their crossing. -/
theorem exchange_redCross (a : Fin (l - 1)) {p : StendhalDiagram.Piece lam ν} (hp : p.IsValid)
    (hlo : p.bottom.kappa (lo a) = p.top.kappa (lo a))
    (hhi : p.bottom.kappa (hi a) = p.top.kappa (hi a)) :
    Exchange [redCross a p.top, Sum.inl p] [Sum.inl p, redCross a p.bottom] := by
  rcases p with ⟨c, s⟩ | ⟨c, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩
  · exact Or.inr (Or.inl ⟨a, c, s, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, c, s, rfl, rfl⟩))
  · have hst : s.Step m t := hp
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a, m, s, t, ?_, ?_, rfl, rfl⟩))) <;> rintro rfl <;>
      have := hst.2.1
    · have h : (s.kappa (lo a) : ℕ) = t.kappa (lo a) := congrArg Fin.val hlo
      omega
    · have h : (s.kappa (hi a) : ℕ) = t.kappa (hi a) := congrArg Fin.val hhi
      omega
  · have hst : s.Step m t := hp
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, m, s, t, ?_, ?_, rfl, rfl⟩)))) <;>
      rintro rfl <;> have := hst.2.1
    · have h : (t.kappa (lo a) : ℕ) = s.kappa (lo a) := congrArg Fin.val hlo
      omega
    · have h : (t.kappa (hi a) : ℕ) = s.kappa (hi a) := congrArg Fin.val hhi
      omega

/-- Exchanged stacks give one diagram. -/
theorem toSpan_slide {D E : List (Piece lam ν)} {a t : StendhalTriple lam ν}
    (hD : IsStack D a t) (hE : IsStack E a t)
    (hr : IsReducedFor w D ↔ IsReducedFor w E) (h : Slide D E) :
    toSpan (k := k) w (Finsupp.single (a, D, t) 1) = toSpan w (Finsupp.single (a, E, t) 1) := by
  by_cases h' : IsReducedFor w D
  · rw [toSpan_of hD h', toSpan_of hE (hr.1 h')]
    exact congrArg (fun d => WStendhalModule.of ⟨a.relabel _, t, d⟩) (Quot.sound h)
  · rw [toSpan_of_not fun e => h' e.2, toSpan_of_not fun e => h' (hr.2 e.2)]

/-- Reducedness only depends on the permutation and on the number of red crossings. -/
theorem isReducedFor_congr {D E : List (Piece lam ν)} (h1 : redPerm D = redPerm E)
    (h2 : (D.map Piece.redCount).sum = (E.map Piece.redCount).sum) :
    IsReducedFor w D ↔ IsReducedFor w E := by
  rw [IsReducedFor, IsReducedFor, h1, h2]

/-- An exchange below any lists of pieces keeps the diagram. -/
theorem toSpan_underRaw_exchange {D E : List (Piece lam ν)} {a c : StendhalTriple lam ν}
    (hD : IsStack D a c) (hE : IsStack E a c) (h1 : redPerm D = redPerm E)
    (h2 : (D.map Piece.redCount).sum = (E.map Piece.redCount).sum) (h : Slide D E)
    (y : Raw lam ν →₀ k) :
    toSpan w (underRaw a c D y) = toSpan w (underRaw a c E y) := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := toSpan w ∘ₗ underRaw a c D)
    (g := toSpan w ∘ₗ underRaw a c E) fun ⟨b, F, t⟩ => ?_) y
  simp only [LinearMap.comp_apply, underRaw_single]
  split_ifs with hb
  · subst hb
    by_cases hF : IsStack F b t
    · exact toSpan_slide (hF.append hD) (hF.append hE)
        (isReducedFor_congr (by rw [redPerm_append, redPerm_append, h1])
          (by simp [h2])) (h.append_left F)
    · rw [toSpan_of_not fun e => hF ((isStack_append_iff_left hD).1 e.1),
        toSpan_of_not fun e => hF ((isStack_append_iff_left hE).1 e.1)]
  · rfl

/-- An exchange above any lists of pieces keeps the diagram. -/
theorem toSpan_prepend_exchange {D E : List (Piece lam ν)} {a t : StendhalTriple lam ν}
    (hD : IsStack D a t) (hE : IsStack E a t) (h1 : redPerm D = redPerm E)
    (h2 : (D.map Piece.redCount).sum = (E.map Piece.redCount).sum) (h : Slide D E)
    (y : Raw lam ν →₀ k) :
    toSpan w (prepend D t y) = toSpan w (prepend E t y) := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := toSpan w ∘ₗ prepend D t)
    (g := toSpan w ∘ₗ prepend E t) fun ⟨b, F, c⟩ => ?_) y
  simp only [LinearMap.comp_apply, prepend, Finsupp.linearCombination_single, one_smul]
  by_cases hc : c = a
  · subst hc
    rw [if_pos hD, if_pos hE]
    by_cases hF : IsStack F b c
    · exact toSpan_slide (hD.append hF) (hE.append hF)
        (isReducedFor_congr (by rw [redPerm_append, redPerm_append, h1])
          (by simp [h2])) (h.append_right F)
    · rw [toSpan_of_not fun e => hF ((isStack_append_iff_right hD).1 e.1),
        toSpan_of_not fun e => hF ((isStack_append_iff_right hE).1 e.1)]
  · rw [if_neg fun e => hc (e.bottom_unique hD), if_neg fun e => hc (e.bottom_unique hE)]

/-- A move through a crossing of red strands below any lists of pieces keeps the class. -/
theorem braidingClass_underRaw_crossingMove (p q : List (Piece lam ν))
    (h : CrossingMove p q) (a c : StendhalTriple lam ν) (y : Raw lam ν →₀ k) :
    braidingClass Q lam w ν (toSpan w (underRaw a c p y)) =
      braidingClass Q lam w ν (toSpan w (underRaw a c q y)) := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := braidingClass Q lam w ν ∘ₗ toSpan w ∘ₗ underRaw a c p)
    (g := braidingClass Q lam w ν ∘ₗ toSpan w ∘ₗ underRaw a c q) fun ⟨b, F, t⟩ => ?_) y
  simp only [LinearMap.comp_apply, underRaw_single]
  split_ifs with hb
  · rw [← sub_eq_zero, ← map_sub, ← map_sub]
    refine LinearMap.mem_ker.1 (le_ker_braidingClass Q (Submodule.mem_sup_left
      (Submodule.subset_span (Or.inr ⟨F, [], p, q, a, t, h, ?_⟩))))
    simp
  · simp

/-! ### The span of the products -/

variable {σ τ : Equiv.Perm (Fin l)} (hlen : inversions (τ * σ) = inversions σ + inversions τ)

variable (Q lam ν) in
/-- The span of the products of diagrams of `B_σ` over diagrams of `B_τ`. -/
noncomputable def braidingProduct : Submodule k (BraidingBimodule Q lam (τ * σ) ν) :=
  Submodule.span k (Set.range fun p : BraidingBimodule Q lam σ ν ×
    BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν => composeBraiding hlen Q p.1 p.2)

/-- The algebra at the top keeps the span of the products. -/
theorem smul_mem_braidingProduct (a : TensorProductAlgebra Q lam ν)
    {x : BraidingBimodule Q lam (τ * σ) ν} (hx : x ∈ braidingProduct lam ν Q hlen) :
    a • x ∈ braidingProduct lam ν Q hlen := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨p, rfl⟩ := h
    exact Submodule.subset_span ⟨(a • p.1, p.2), composeBraiding_smul hlen Q a p.1 p.2⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [← algebraMap_smul_braiding, ← BraidingBimodule.top_mul_smul, ← Algebra.commutes,
      BraidingBimodule.top_mul_smul, algebraMap_smul_braiding]
    exact Submodule.smul_mem _ r hx

/-- The algebra at the bottom keeps the span of the products. -/
theorem op_smul_mem_braidingProduct (a : TensorProductAlgebra Q (lam ∘ ⇑(τ * σ)⁻¹) ν)
    {x : BraidingBimodule Q lam (τ * σ) ν} (hx : x ∈ braidingProduct lam ν Q hlen) :
    op a • x ∈ braidingProduct lam ν Q hlen := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨p, rfl⟩ := h
    exact Submodule.subset_span ⟨(p.1, op (show TensorProductAlgebra Q
      ((lam ∘ ⇑σ⁻¹) ∘ ⇑τ⁻¹) ν from a) • p.2), composeBraiding_op_smul hlen Q _ p.1 p.2⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [← op_algebraMap_smul_braiding, ← BraidingBimodule.bottom_mul_smul, Algebra.commutes,
      BraidingBimodule.bottom_mul_smul, op_algebraMap_smul_braiding]
    exact Submodule.smul_mem _ r hx

/-- A list under a stack that is reduced for `σ` has its class in the span of the products. -/
theorem braidingClass_append_mem {D D' : List (Piece lam ν)} {s c t : StendhalTriple lam ν}
   
    (hD : IsStack D c t) (hr : IsReducedFor σ D) :
    braidingClass Q lam (τ * σ) ν (toSpan (τ * σ) (Finsupp.single (s, D ++ D', t) 1)) ∈
      braidingProduct lam ν Q hlen := by
  classical
  refine Submodule.subset_span ⟨(braidingClass Q lam σ ν
      (WStendhalModule.of ⟨c.relabel _, t, WStendhalDiagram.mk D hD hr⟩),
    braidingClass Q (lam ∘ ⇑σ⁻¹) τ ν (toSpan τ (Finsupp.single
      (s.relabel _, D'.map (relabelPiece _), c.relabel _) 1))), ?_⟩
  dsimp only
  rw [composeBraiding_class, composeSpan_toSpan_right]
  congr 2
  rw [overRaw, LinearMap.comp_apply, relabelRaw_single]
  simp only [prepend, Finsupp.linearCombination_single, one_smul]
  rw [if_pos hD]
  congr 2
  simp [List.map_map, Function.comp_def, relabelPiece_relabelPiece]

end FloerLinks.Webster
