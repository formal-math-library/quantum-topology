import Canon.Lemmas.FurtherTheory.KacMoody.BubbleSlides
import Canon.Lemmas.KacMoody.Spanning.BubbleSlideWrap
import Canon.Published3.KacMoody.BubbleSlide

/-!
# Bubble slides as operators

The proof that the diagrams of Khovanov and Lauda span the 2-morphisms of their 2-category moves
bubbles from the left of a strand to its right, for the strands `E_j` and for the strands `F_j` and
with any words around.  The official bubble slides move bubbles from both sides of a strand `E_j` to
the other, with no words around.  Both say the same, because `F_j` is dual to `E_j`.

## Main results

* `Published3.Links.SlidingBubbles.bubbleSlide_iff`: the two forms of the bubble slides.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

noncomputable section

namespace Published3.Links.SlidingBubbles

open KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

variable (R) in
/-- The endomorphisms of the strand `E_j` with the weight `lam` on its right. -/
abbrev StrandEnd (j : I) (lam : X) : Type (max u v w) :=
  End (Presented.E j lam : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
    (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk (lam + α j))

/-- The operator `T` composes with the endomorphism `x` of a strand `E_j` that stands between the
words `ur.reverse` and `v`. -/
def Draws (j : I) (a : X) (ur v : List (Letter I)) (T : Module.End k (UFam k α R a))
    (x : StrandEnd (α := α) R j (wordAct (act α) v a)) : Prop :=
  ∃ m hm, x = Hom₂.mk R (x := [(1, j)]) (y := [(1, j)]) m hm ∧
    ∀ f, T (P a ur ((1, j) :: v) f) = P a ur ((1, j) :: v)
      (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k ur.reverse v m) f)

variable {j : I} {a : X} {ur v : List (Letter I)} {T T' : Module.End k (UFam k α R a)}
  {x x' : StrandEnd (α := α) R j (wordAct (act α) v a)}

/-- Scalars draw scalars. -/
theorem draws_algebraMap (r : k) :
    Draws (α := α) (R := R) j a ur v (algebraMap k _ r) (algebraMap k _ r) :=
  ⟨r • 1, Submodule.smul_mem _ r (one_mem_cells _ _), Algebra.algebraMap_eq_smul_one r, fun f => by
    simp⟩

/-- Sums draw sums. -/
theorem Draws.add (h : Draws j a ur v T x) (h' : Draws j a ur v T' x') :
    Draws j a ur v (T + T') (x + x') := by
  obtain ⟨m, hm, rfl, h⟩ := h
  obtain ⟨m', hm', rfl, h'⟩ := h'
  exact ⟨m + m', add_mem hm hm', rfl, fun f => by
    rw [LinearMap.add_apply, h, h', map_add, map_add, LinearMap.add_apply, map_add]⟩

/-- Products draw products in the opposite order. -/
theorem Draws.mul (h : Draws j a ur v T x) (h' : Draws j a ur v T' x') :
    Draws j a ur v (T * T') (x' * x) := by
  obtain ⟨m, hm, rfl, h⟩ := h
  obtain ⟨m', hm', rfl, h'⟩ := h'
  exact ⟨m * m', mul_mem_cells hm hm', rfl, fun f => by
    rw [Module.End.mul_apply, h', h, map_mul, map_mul, Module.End.mul_apply]⟩

/-- Two operators that draw the same endomorphism agree at the word of the strand. -/
theorem Draws.unique (h : Draws j a ur v T x) (h' : Draws j a ur v T' x) (f : UFam k α R a) :
    T (P a ur ((1, j) :: v) f) = T' (P a ur ((1, j) :: v) f) := by
  obtain ⟨m, hm, hx, h⟩ := h
  obtain ⟨m', hm', hx', h'⟩ := h'
  have h1 := wordProj_rep_whisk_eq_zero (R := R) ur.reverse v rfl
    (Hom₂.mk_eq_mk_iff.1 (hx.symm.trans hx')) f
  rw [map_sub, map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h1
  rw [h, h']
  simpa [P] using h1

/-- Without words around, two endomorphisms drawn by operators that agree at the strand are
equal. -/
theorem draws_injective {x x' : StrandEnd (α := α) R j a} (h : Draws j a [] [] T x)
    (h' : Draws j a [] [] T' x')
    (hT : ∀ f, T (P a [] [(1, j)] f) = T' (P a [] [(1, j)] f)) : x = x' := by
  obtain ⟨m, hm, rfl, h⟩ := h
  obtain ⟨m', hm', rfl, h'⟩ := h'
  refine Hom₂.mk_eq_mk_iff.2 ((mem_ideal_iff_wordProj_rep (sub_mem hm hm')).2 fun f => ?_)
  have h1 := (h f).symm.trans ((hT f).trans (h' f))
  rw [List.reverse_nil, whisk_nil, whisk_nil] at h1
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero]
  exact h1

/-- The polynomials in operators draw polynomials. -/
theorem exists_drawn {O : Set (Module.End k (UFam k α R a))}
    {S : Set (StrandEnd (α := α) R j (wordAct (act α) v a))}
    (hO : ∀ T ∈ O, ∃ x ∈ S, Draws j a ur v T x) (hT : T ∈ Algebra.adjoin k O) :
    ∃ x ∈ Algebra.adjoin k S, Draws j a ur v T x := by
  induction hT using Algebra.adjoin_induction with
  | mem T hT =>
    obtain ⟨x, hx, h⟩ := hO T hT
    exact ⟨x, Algebra.subset_adjoin hx, h⟩
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, draws_algebraMap r⟩
  | add T T' _ _ hT hT' =>
    obtain ⟨x, hx, h⟩ := hT
    obtain ⟨x', hx', h'⟩ := hT'
    exact ⟨x + x', add_mem hx hx', h.add h'⟩
  | mul T T' _ _ hT hT' =>
    obtain ⟨x, hx, h⟩ := hT
    obtain ⟨x', hx', h'⟩ := hT'
    exact ⟨x' * x, mul_mem hx' hx, h.mul h'⟩

/-- The polynomials in drawn endomorphisms are drawn by polynomials. -/
theorem exists_draws {O : Set (Module.End k (UFam k α R a))}
    {S : Set (StrandEnd (α := α) R j (wordAct (act α) v a))}
    (hS : ∀ x ∈ S, ∃ T ∈ O, Draws j a ur v T x) (hx : x ∈ Algebra.adjoin k S) :
    ∃ T ∈ Algebra.adjoin k O, Draws j a ur v T x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨T, hT, h⟩ := hS x hx
    exact ⟨T, Algebra.subset_adjoin hT, h⟩
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, draws_algebraMap r⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨T, hT, h⟩ := hx
    obtain ⟨T', hT', h'⟩ := hx'
    exact ⟨T + T', add_mem hT hT', h.add h'⟩
  | mul x x' _ _ hx hx' =>
    obtain ⟨T, hT, h⟩ := hx
    obtain ⟨T', hT', h'⟩ := hx'
    exact ⟨T' * T, mul_mem hT' hT, h'.mul h⟩

/-- The dot on the strand. -/
theorem draws_dot (j : I) (a : X) (ur v : List (Letter I)) :
    Draws (α := α) (R := R) j a ur v (Zdot a ur j v) (Presented.dot j _) := by
  refine ⟨_, gen_dot_mem_cells _ [] j [], Presented.dot_eq_cell _ _, fun f => ?_⟩
  rw [rep_whisk_gen k α a _ _ _ _ _ _ rfl, Zgen_dot, List.reverse_reverse, List.reverse_nil,
    List.nil_append, List.nil_append, Zdot_P _ _ _ _ _ _ rfl, P_Zdot _ _ _ _ _ _ rfl]

/-- A closed diagram on the right of the strand. -/
theorem draws_drawRight (j : I) (a : X) (ur v : List (Letter I))
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wordAct (act α) v a) [] []) {T : Module.End k (UFam k α R a)}
    (hT : rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (whisk k ((1, j) :: ur).reverse v m) = T)
    (hP : ∀ f, T (P a ((1, j) :: ur) v f) = P a ((1, j) :: ur) v (T f)) :
    Draws (α := α) (R := R) j a ur v T (drawRight (Presented.E j _) (cell (𝟙 _) (𝟙 _) m hm)) := by
  have hm' : whisk k [(1, j)] [] m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) (wordAct (act α) v a) [(1, j)] [(1, j)] := by
    simpa using whisk_left_mem_cells [(1, j)] hm
  refine ⟨_, hm', ?_, fun f => ?_⟩
  · rw [drawRight, Iso.conj_apply, cell_whiskerRight, leftUnitor_hom_eq_cell,
      leftUnitor_inv_eq_cell, cell_comp_cell, cell_comp_cell]
    exact cell_congr (by simp; rfl)
  · rw [whisk_whisk, List.nil_append, ← List.reverse_cons, hT, ← P_cons, hP]

/-- A closed diagram on the left of the strand. -/
theorem draws_drawLeft (j : I) (a : X) (ur v : List (Letter I))
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wordAct (act α) v a + α j) [] []) {T : Module.End k (UFam k α R a)}
    (hT : rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (whisk k ur.reverse ((1, j) :: v) m) = T)
    (hP : ∀ f, T (P a ur ((1, j) :: v) f) = P a ur ((1, j) :: v) (T f)) :
    Draws (α := α) (R := R) j a ur v T (drawLeft (Presented.E j _) (cell (𝟙 _) (𝟙 _) m hm)) := by
  refine ⟨_, FurtherTheory.BubbleSlides.whisk_left_mem_cells hm, ?_, fun f => ?_⟩
  · rw [drawLeft, Iso.conj_apply, whiskerLeft_cell, rightUnitor_hom_eq_cell,
      rightUnitor_inv_eq_cell, cell_comp_cell, cell_comp_cell]
    exact cell_congr (by simp; rfl)
  · rw [whisk_whisk, List.append_nil, List.singleton_append, hT, hP]

/-- The bubbles on the right of the strand. -/
theorem draws_right (i j : I) (a : X) (ur v : List (Letter I)) (m : ℕ) :
    Draws (α := α) (R := R) j a ur v (ZbubCW a ((1, j) :: ur) i m v)
        (drawRight (Presented.E j _) (bubblePair i _ m).1) ∧
      Draws (α := α) (R := R) j a ur v (ZbubCCW a ((1, j) :: ur) i m v)
        (drawRight (Presented.E j _) (bubblePair i _ m).2) := by
  constructor
  · refine draws_drawRight j a ur v (bubbleCW_mem_cells _ i m) ?_ fun f =>
      (Spanning.P_apply_of_mem_bubAt ⟨m, Or.inl rfl⟩ f).symm
    rw [rep_whisk_bubbleCW k α a _ _ _ _ _ rfl, List.reverse_reverse]
  · refine draws_drawRight j a ur v (bubbleCCW_mem_cells _ i m) ?_ fun f =>
      (Spanning.P_apply_of_mem_bubAt ⟨m, Or.inr rfl⟩ f).symm
    rw [rep_whisk_bubbleCCW k α a _ _ _ _ _ rfl, List.reverse_reverse]

/-- The bubbles on the left of the strand. -/
theorem draws_left (i j : I) (a : X) (ur v : List (Letter I)) (m : ℕ) :
    Draws (α := α) (R := R) j a ur v (ZbubCW a ur i m ((1, j) :: v))
        (drawLeft (Presented.E j _) (bubblePair i _ m).1) ∧
      Draws (α := α) (R := R) j a ur v (ZbubCCW a ur i m ((1, j) :: v))
        (drawLeft (Presented.E j _) (bubblePair i _ m).2) := by
  constructor
  · refine draws_drawLeft j a ur v (bubbleCW_mem_cells _ i m) ?_ fun f =>
      (Spanning.P_apply_of_mem_bubAt ⟨m, Or.inl rfl⟩ f).symm
    rw [rep_whisk_bubbleCW k α a _ _ _ _ _ (by rw [wordAct_cons, act_one]), List.reverse_reverse]
  · refine draws_drawLeft j a ur v (bubbleCCW_mem_cells _ i m) ?_ fun f =>
      (Spanning.P_apply_of_mem_bubAt ⟨m, Or.inr rfl⟩ f).symm
    rw [rep_whisk_bubbleCCW k α a _ _ _ _ _ (by rw [wordAct_cons, act_one]), List.reverse_reverse]

/-- The dot on the strand and the bubbles on its right, as operators and as endomorphisms. -/
theorem right_pairs (i j : I) (a : X) (ur v : List (Letter I)) :
    (∀ T ∈ insert (Zdot a ur j v) (Spanning.bubAt k α R a ((1, j) :: ur) i v),
      ∃ x ∈ insert (Presented.dot j _) (drawRight (Presented.E j _) ''
        bubbles α R i (wordAct (act α) v a)), Draws j a ur v T x) ∧
    ∀ x ∈ insert (Presented.dot j _) (drawRight (Presented.E j _) ''
        bubbles α R i (wordAct (act α) v a)),
      ∃ T ∈ insert (Zdot a ur j v) (Spanning.bubAt k α R a ((1, j) :: ur) i v),
        Draws j a ur v T x := by
  constructor
  · rintro T (rfl | ⟨m, rfl | rfl⟩)
    · exact ⟨_, Set.mem_insert _ _, draws_dot j a ur v⟩
    · exact ⟨_, Or.inr ⟨_, ⟨m, Or.inl rfl⟩, rfl⟩, (draws_right i j a ur v m).1⟩
    · exact ⟨_, Or.inr ⟨_, ⟨m, Or.inr rfl⟩, rfl⟩, (draws_right i j a ur v m).2⟩
  · rintro x (rfl | ⟨b, ⟨m, rfl | rfl⟩, rfl⟩)
    · exact ⟨_, Set.mem_insert _ _, draws_dot j a ur v⟩
    · exact ⟨_, Or.inr ⟨m, Or.inl rfl⟩, (draws_right i j a ur v m).1⟩
    · exact ⟨_, Or.inr ⟨m, Or.inr rfl⟩, (draws_right i j a ur v m).2⟩

/-- The dot on the strand and the bubbles on its left, as operators and as endomorphisms. -/
theorem left_pairs (i j : I) (a : X) (ur v : List (Letter I)) :
    (∀ T ∈ insert (Zdot a ur j v) (Spanning.bubAt k α R a ur i ((1, j) :: v)),
      ∃ x ∈ insert (Presented.dot j _) (drawLeft (Presented.E j _) ''
        bubbles α R i (wordAct (act α) v a + α j)), Draws j a ur v T x) ∧
    ∀ x ∈ insert (Presented.dot j _) (drawLeft (Presented.E j _) ''
        bubbles α R i (wordAct (act α) v a + α j)),
      ∃ T ∈ insert (Zdot a ur j v) (Spanning.bubAt k α R a ur i ((1, j) :: v)),
        Draws j a ur v T x := by
  constructor
  · rintro T (rfl | ⟨m, rfl | rfl⟩)
    · exact ⟨_, Set.mem_insert _ _, draws_dot j a ur v⟩
    · exact ⟨_, Or.inr ⟨_, ⟨m, Or.inl rfl⟩, rfl⟩, (draws_left i j a ur v m).1⟩
    · exact ⟨_, Or.inr ⟨_, ⟨m, Or.inr rfl⟩, rfl⟩, (draws_left i j a ur v m).2⟩
  · rintro x (rfl | ⟨b, ⟨m, rfl | rfl⟩, rfl⟩)
    · exact ⟨_, Set.mem_insert _ _, draws_dot j a ur v⟩
    · exact ⟨_, Or.inr ⟨m, Or.inl rfl⟩, (draws_left i j a ur v m).1⟩
    · exact ⟨_, Or.inr ⟨m, Or.inr rfl⟩, (draws_left i j a ur v m).2⟩

/-- A bubble only sees the entries at its word. -/
theorem bubAt_P {i : I} {B : Module.End k (UFam k α R a)} (hB : B ∈ Spanning.bubAt k α R a ur i v)
    (f : UFam k α R a) : B (P a ur v f) = B f := by
  obtain ⟨T, hT, rfl, -⟩ := Spanning.exists_isSpanOp_of_mem_bubAt hB
  exact hT.sees ur v f

/-- The official bubble slides give those of the operators, from the left of `E_j` to its right. -/
theorem slide_right {i j : I} (h : BubbleSlide α R i j (wordAct (act α) v a))
    {B : Module.End k (UFam k α R a)} (hB : B ∈ Spanning.bubAt k α R a ur i ((1, j) :: v)) :
    ∃ D ∈ Algebra.adjoin k (insert (Zdot a ur j v) (Spanning.bubAt k α R a ((1, j) :: ur) i v)),
      ∀ f, B f = D (P a ur ((1, j) :: v) f) := by
  obtain ⟨x, hx, hBx⟩ : ∃ x ∈ bubbles α R i (wordAct (act α) v a + α j),
      Draws j a ur v B (drawLeft (Presented.E j _) x) := by
    obtain ⟨m, rfl | rfl⟩ := hB
    · exact ⟨_, ⟨m, Or.inl rfl⟩, (draws_left i j a ur v m).1⟩
    · exact ⟨_, ⟨m, Or.inr rfl⟩, (draws_left i j a ur v m).2⟩
  obtain ⟨D, hD, hDx⟩ := exists_draws (right_pairs i j a ur v).2 (h.1 x hx)
  exact ⟨D, hD, fun f => (bubAt_P hB f).symm.trans (hBx.unique hDx f)⟩

/-- The official bubble slides give those of the operators, from the right of `E_j` to its left. -/
theorem slide_left {i j : I} (h : BubbleSlide α R i j (wordAct (act α) v a))
    {B : Module.End k (UFam k α R a)} (hB : B ∈ Spanning.bubAt k α R a ((1, j) :: ur) i v) :
    ∃ D ∈ Algebra.adjoin k (insert (Zdot a ur j v) (Spanning.bubAt k α R a ur i ((1, j) :: v))),
      ∀ f, B f = D (P a ur ((1, j) :: v) f) := by
  obtain ⟨x, hx, hBx⟩ : ∃ x ∈ bubbles α R i (wordAct (act α) v a),
      Draws j a ur v B (drawRight (Presented.E j _) x) := by
    obtain ⟨m, rfl | rfl⟩ := hB
    · exact ⟨_, ⟨m, Or.inl rfl⟩, (draws_right i j a ur v m).1⟩
    · exact ⟨_, ⟨m, Or.inr rfl⟩, (draws_right i j a ur v m).2⟩
  obtain ⟨D, hD, hDx⟩ := exists_draws (left_pairs i j a ur v).2 (h.2 x hx)
  refine ⟨D, hD, fun f => (bubAt_P hB f).symm.trans ?_⟩
  rw [P_cons]
  exact hBx.unique hDx f

/-- The slides of the operators give the official bubble slides. -/
theorem bubbleSlide_of_slides {i j : I}
    (h1 : ∀ B ∈ Spanning.bubAt k α R a [] i [(1, j)], ∃ D ∈ Algebra.adjoin k
      (insert (Zdot a [] j []) (Spanning.bubAt k α R a [(1, j)] i [])),
        ∀ f, B f = D (P a [] [(1, j)] f))
    (h2 : ∀ B ∈ Spanning.bubAt k α R a [(1, j)] i [], ∃ D ∈ Algebra.adjoin k
      (insert (Zdot a [] j []) (Spanning.bubAt k α R a [] i [(1, j)])),
        ∀ f, B f = D (P a [] [(1, j)] f)) : BubbleSlide α R i j a := by
  have key {O : Set (Module.End k (UFam k α R a))} {S : Set (StrandEnd (α := α) R j a)}
      {B : Module.End k (UFam k α R a)} {x : StrandEnd (α := α) R j a}
      (hO : ∀ T ∈ O, ∃ y ∈ S, Draws j a [] [] T y) (hB : Draws j a [] [] B x)
      (h : ∃ D ∈ Algebra.adjoin k O, ∀ f, B f = D (P a [] [(1, j)] f)) :
      x ∈ Algebra.adjoin k S := by
    obtain ⟨D, hD, h⟩ := h
    obtain ⟨y, hy, hDy⟩ := exists_drawn (ur := []) (v := []) hO hD
    exact draws_injective hB hDy (fun f => (h _).trans (by rw [P_P])) ▸ hy
  constructor
  · rintro _ ⟨m, rfl | rfl⟩
    · exact key (right_pairs i j a [] []).1 (draws_left i j a [] [] m).1 (h1 _ ⟨m, Or.inl rfl⟩)
    · exact key (right_pairs i j a [] []).1 (draws_left i j a [] [] m).2 (h1 _ ⟨m, Or.inr rfl⟩)
  · rintro _ ⟨m, rfl | rfl⟩
    · exact key (left_pairs i j a [] []).1 (draws_right i j a [] [] m).1 (h2 _ ⟨m, Or.inl rfl⟩)
    · exact key (left_pairs i j a [] []).1 (draws_right i j a [] [] m).2 (h2 _ ⟨m, Or.inr rfl⟩)

variable {Q : I → I → MvPolynomial (Fin 2) k}

/-- Between a cup `η_j` and the cap `ε_j` of a strand `E_j` on its left, a polynomial in the dot on
the leg `F_j` and the bubbles inside the cup is a polynomial in the dot on the strand `E_j` and the
bubbles on its left, applied after the cap. -/
theorem exists_adjoin_of_cup [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) {D' : Module.End k (UFam k α R a)}
    (hD' : D' ∈ Algebra.adjoin k (insert (ZdotF a ((1, j) :: ur) j ((1, j) :: v))
      (Spanning.bubAt k α R a ((-1, j) :: (1, j) :: ur) i ((1, j) :: v)))) :
    ∃ D ∈ Algebra.adjoin k (insert (Zdot a ur j v) (Spanning.bubAt k α R a ur i ((1, j) :: v))),
      ∀ G ∈ Algebra.adjoin k (insert (ZdotF a ((1, j) :: ur) j ((1, j) :: v))
        (Spanning.bubAt k α R a ((-1, j) :: (1, j) :: ur) i ((1, j) :: v))), ∀ f : UFam k α R a,
        Zunit a ((1, j) :: ur) j v (D' (G (Zcounit a ur j ((1, j) :: v) f))) =
          Zunit a ((1, j) :: ur) j v (G (Zcounit a ur j ((1, j) :: v) (D f))) := by
  induction hD' using Algebra.adjoin_induction with
  | mem B hB =>
    rcases hB with rfl | hB
    · -- the dot moves to the other leg of the cup, then past the cap
      refine ⟨Zdot a ur j v, Algebra.subset_adjoin (Set.mem_insert _ _), fun G hG f => ?_⟩
      have hc : Commute (Zdot a ((-1, j) :: (1, j) :: ur) j v) G :=
        Algebra.commute_of_mem_adjoin_of_forall_mem_commute hG fun s hs => by
          rcases hs with rfl | hs
          · exact LinearMap.ext fun g =>
              ((Spanning.isCellOp_dotF a j).exch (Spanning.isCellOp_dotU a j)
                ((1, j) :: ur) [] v g).symm
          · obtain ⟨T, hT, rfl, -⟩ := Spanning.exists_isSpanOp_of_mem_bubAt hs
            exact LinearMap.ext fun g =>
              (hT.exch (Spanning.isCellOp_dotU a j).isSpanOp ((-1, j) :: (1, j) :: ur) [] v g).symm
      rw [Zunit_ZdotF, ← Module.End.mul_apply (Zdot a ((-1, j) :: (1, j) :: ur) j v) G,
        hc.eq, Module.End.mul_apply]
      congr 2
      exact ((Spanning.isCellOp_counitU a j).exch (Spanning.isCellOp_dotU a j) ur [] v f).symm
    · -- a bubble moves past the cap
      obtain ⟨T, hT, rfl, hTmem⟩ := Spanning.exists_isSpanOp_of_mem_bubAt hB
      refine ⟨T ur ((1, j) :: v),
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hTmem _ _)), fun G hG f => ?_⟩
      have hc : Commute (T ((-1, j) :: (1, j) :: ur) ((1, j) :: v)) G :=
        Algebra.commute_of_mem_adjoin_of_forall_mem_commute hG fun s hs => by
          rcases hs with rfl | hs
          · exact LinearMap.ext fun g =>
              ((Spanning.isCellOp_dotF a j).isSpanOp.exch hT ((1, j) :: ur) [] ((1, j) :: v)
                g).symm
          · obtain ⟨T₂, hT₂, rfl, -⟩ := Spanning.exists_isSpanOp_of_mem_bubAt hs
            exact LinearMap.ext fun g =>
              hT.exch hT₂ ((-1, j) :: (1, j) :: ur) [] ((1, j) :: v) g
      rw [← Module.End.mul_apply (T ((-1, j) :: (1, j) :: ur) ((1, j) :: v)) G, hc.eq,
        Module.End.mul_apply]
      congr 2
      exact ((Spanning.isCellOp_counitU a j).isSpanOp.exch hT ur [] ((1, j) :: v) f).symm
  | algebraMap r =>
    exact ⟨algebraMap k _ r, Subalgebra.algebraMap_mem _ r, fun G hG f => by
      simp only [Module.algebraMap_end_apply, map_smul]⟩
  | add D₁ D₂ _ _ ih₁ ih₂ =>
    obtain ⟨E₁, hE₁, h₁⟩ := ih₁
    obtain ⟨E₂, hE₂, h₂⟩ := ih₂
    exact ⟨E₁ + E₂, add_mem hE₁ hE₂, fun G hG f => by
      simp only [LinearMap.add_apply, map_add, h₁ G hG, h₂ G hG]⟩
  | mul D₁ D₂ _ hD₂ ih₁ ih₂ =>
    obtain ⟨E₁, hE₁, h₁⟩ := ih₁
    obtain ⟨E₂, hE₂, h₂⟩ := ih₂
    refine ⟨E₂ * E₁, mul_mem hE₂ hE₁, fun G hG f => ?_⟩
    rw [Module.End.mul_apply, ← Module.End.mul_apply D₂ G, h₁ (D₂ * G) (mul_mem hD₂ hG),
      Module.End.mul_apply, h₂ G hG, Module.End.mul_apply]

/-- The slide from the right of a strand `E_j` to its left follows from the slide from the left of a
strand `F_j` to its right: the strand `E_j` is the composite `(E_j η_j) ; (ε_j E_j)`. -/
theorem slide_left_of_F [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I))
    (H : ∀ B' ∈ Spanning.bubAt k α R a ((1, j) :: ur) i ((-1, j) :: (1, j) :: v),
      ∃ D' ∈ Algebra.adjoin k (insert (ZdotF a ((1, j) :: ur) j ((1, j) :: v))
          (Spanning.bubAt k α R a ((-1, j) :: (1, j) :: ur) i ((1, j) :: v))),
        ∀ g, B' g = D' (P a ((1, j) :: ur) ((-1, j) :: (1, j) :: v) g))
    (B : Module.End k (UFam k α R a)) (hB : B ∈ Spanning.bubAt k α R a ((1, j) :: ur) i v) :
    ∃ D ∈ Algebra.adjoin k (insert (Zdot a ur j v) (Spanning.bubAt k α R a ur i ((1, j) :: v))),
      ∀ f, B f = D (P a ur ((1, j) :: v) f) := by
  obtain ⟨T, hT, rfl, hTmem⟩ := Spanning.exists_isSpanOp_of_mem_bubAt hB
  obtain ⟨D', hD', hD'f⟩ := H (T ((1, j) :: ur) ((-1, j) :: (1, j) :: v)) (hTmem _ _)
  obtain ⟨D, hD, hDf⟩ := exists_adjoin_of_cup a ur i j v hD'
  refine ⟨D, hD, fun f => ?_⟩
  have ex : T ((1, j) :: ur) v (Zunit a ((1, j) :: ur) j v (Zcounit a ur j ((1, j) :: v) f)) =
      Zunit a ((1, j) :: ur) j v (T ((1, j) :: ur) ((-1, j) :: (1, j) :: v)
        (Zcounit a ur j ((1, j) :: v) f)) :=
    hT.exch (Spanning.isCellOp_unitU a j).isSpanOp ((1, j) :: ur) [] v _
  have hP : P a ur ((1, j) :: v) (D f) = D (P a ur ((1, j) :: v) f) :=
    Spanning.P_apply_of_mem_adjoin a ur ((1, j) :: v) (fun s hs g => by
      rcases hs with rfl | hs
      · rw [P_Zdot a ur ur j v _ rfl, Zdot_P a ur ur j v _ rfl]
      · exact Spanning.P_apply_of_mem_bubAt hs g) hD f
  have h1 := hDf 1 (Subalgebra.one_mem _) f
  rw [Module.End.one_apply, Module.End.one_apply, Zunit_Zcounit] at h1
  calc T ((1, j) :: ur) v f = T ((1, j) :: ur) v (P a ((1, j) :: ur) v f) :=
        (hT.sees ((1, j) :: ur) v f).symm
    _ = Zunit a ((1, j) :: ur) j v (T ((1, j) :: ur) ((-1, j) :: (1, j) :: v)
          (Zcounit a ur j ((1, j) :: v) f)) := by rw [← ex, Zunit_Zcounit, P_cons]
    _ = Zunit a ((1, j) :: ur) j v (D' (Zcounit a ur j ((1, j) :: v) f)) := by
        rw [hD'f, P_Zcounit a _ _ _ _ _ (by simp)]
    _ = P a ur ((1, j) :: v) (D f) := h1
    _ = D (P a ur ((1, j) :: v) f) := hP

/-- The bubble slides of the proof, from the left to the right of every strand and with any words
around, are the official bubble slides of all bubbles through all strands `E_j`. -/
theorem bubbleSlide_iff [HasCoreRel α Q R] :
    (∀ a, Spanning.BubbleSlide k α R a) ↔ ∀ i j lam, BubbleSlide α R i j lam := by
  constructor
  · intro h i j lam
    refine bubbleSlide_of_slides (fun B hB => ?_) fun B hB =>
      slide_left_of_F lam [] i j [] (fun B' hB' => ?_) B hB
    · have h1 := h lam [] i (1, j) [] B hB
      rwa [Spanning.ZdotL_E] at h1
    · have h1 := h lam [(1, j)] i (-1, j) [(1, j)] B' hB'
      rwa [Spanning.ZdotL_F] at h1
  · rintro h a ur i ⟨s, j⟩ v B hB
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [Spanning.ZdotL_E]
      exact slide_right (h i j _) hB
    · exact Spanning.bubbleSlide_F_of_E a ur i j v (fun B' hB' => slide_left (h i j _) hB') B hB

end Published3.Links.SlidingBubbles
