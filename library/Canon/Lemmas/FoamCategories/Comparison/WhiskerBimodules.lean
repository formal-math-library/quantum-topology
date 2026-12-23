/-
The maps of bimodules of a foam inside a larger web.
-/
import Canon.Lemmas.FoamCategories.Comparison.LatticeBimodules

/-!
# A whiskered foam on the bimodules of webs

For a word `u ++ X ++ v` the segments of each of the three words are segments of the whole, with
their regions moved along.  A foam between `X` and `X₁` whiskered by `u` and `v` acts on a product
of a polynomial outside `X` and a polynomial of `X` by acting on the second factor.

* `FoamCat.subwordVar`: the variables of a part of a word among those of the word.
* `FoamCat.OuterVar`, `FoamCat.outerVar`: the variables outside the middle of a word.
* `FoamCat.middleVar`: the variables of the middle of a word.
* `FoamCat.foamQuotMap_whisk`: the map of a whiskered combination of foams.
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory SymModel

variable {n : ℕ} {u v X X₁ x w : List WebStep} {l m m₁ l₁ : List ℕ}

/-- A word keeps the sum of the labels. -/
theorem sum_eq_of_wordAct_webAct {l' : List ℕ}
    (h : wordAct (webAct n) w (some l) = some l') : l'.sum = l.sum := by
  induction w generalizing l' with
  | nil =>
    cases h
    rfl
  | cons s w ih =>
    have h' : webAct n s (wordAct (webAct n) w (some l)) = some l' := h
    cases e : wordAct (webAct n) w (some l) with
    | none =>
      rw [e] at h'
      cases h'
    | some l'' =>
      rw [e] at h'
      refine Eq.trans ?_ (ih e)
      have := congrArg List.sum (map_sum_stepOuts (s := s) (l := l'') (l' := l') h')
      rwa [← List.sum_flatten, ← List.sum_flatten, flatten_stepOuts, flatten_stepIns] at this

/-- The place of a segment is in a region of its word and inside it. -/
theorem segmentPlace_lt (hx : wordAct (webAct n) x (some m) = some m₁)
    (g : WordSegment n x m m₁) : (segmentPlace g).1 < x.length + 1 ∧
      (segmentPlace g).2 < (regionLabels n x m (segmentPlace g).1).length := by
  rcases g with (i | i) | ⟨r, p⟩
  · exact ⟨Nat.lt_succ_self _, by simp [segmentPlace, regionLabels_length]⟩
  · exact ⟨Nat.succ_pos _, by simp [segmentPlace, regionLabels_zero hx]⟩
  · exact ⟨r.isLt, by simp [segmentPlace]⟩

/-- The label of a segment is the label at its place. -/
theorem segmentLabel_eq_getD (hx : wordAct (webAct n) x (some m) = some m₁)
    (g : WordSegment n x m m₁) : segmentLabel n x m m₁ g =
      (regionLabels n x m (segmentPlace g).1).getD (segmentPlace g).2 0 := by
  rcases g with (i | i) | ⟨r, p⟩ <;>
    simp [segmentPlace, segmentLabel, endColour, regionLabels_length, regionLabels_zero hx]

/-- The word `x` stands in `w` from the region `o` on, with the same labels. -/
structure IsSubwordAt (n o : ℕ) (x w : List WebStep) (m l : List ℕ) : Prop where
  /-- Its regions are regions of the word. -/
  le : o + x.length ≤ w.length
  /-- They carry the same labels. -/
  labels : ∀ r ≤ x.length, regionLabels n w l (o + r) = regionLabels n x m r

/-- The middle of a word stands in it. -/
theorem isSubwordAt_middle (hv : wordAct (webAct n) v (some l) = some m) :
    IsSubwordAt n u.length X (u ++ X ++ v) m l := by
  refine ⟨by simp only [List.length_append]; omega, fun r hr => ?_⟩
  rw [regionLabels, regionLabels, List.append_assoc, List.drop_append, List.drop_append,
    show u.length + r - u.length = r by omega, List.drop_eq_nil_of_le (by omega),
    List.nil_append, show r - X.length = 0 by omega, List.drop_zero,
    PresentedBicategory.wordAct_append, hv]

/-- The left part of a word stands in it. -/
theorem isSubwordAt_left (hX : wordAct (webAct n) X (some m) = some m₁)
    (hv : wordAct (webAct n) v (some l) = some m) :
    IsSubwordAt n 0 u (u ++ X ++ v) m₁ l := by
  refine ⟨by simp only [List.length_append]; omega, fun r hr => ?_⟩
  rw [regionLabels, regionLabels, List.append_assoc, List.drop_append,
    show 0 + r - u.length = 0 by omega, Nat.zero_add, List.drop_zero,
    PresentedBicategory.wordAct_append, PresentedBicategory.wordAct_append, hv, hX]

/-- The right part of a word stands in it. -/
theorem isSubwordAt_right : IsSubwordAt n (u.length + X.length) v (u ++ X ++ v) l l := by
  refine ⟨by simp only [List.length_append]; omega, fun r _ => ?_⟩
  rw [regionLabels, regionLabels, List.drop_append, List.length_append,
    show u.length + X.length + r - (u.length + X.length) = r by omega,
    List.drop_eq_nil_of_le (by simp only [List.length_append]; omega), List.nil_append]

/-- A segment of a part of a word as a segment of the word: its place moved along. -/
def subwordSegment {o : ℕ} (hs : IsSubwordAt n o x w m l)
    (hx : wordAct (webAct n) x (some m) = some m₁) (g : WordSegment n x m m₁) :
    WordSegment n w l l₁ :=
  Sum.inr ⟨⟨o + (segmentPlace g).1, by have := (segmentPlace_lt hx g).1; have := hs.le; omega⟩,
    ⟨(segmentPlace g).2, by
      rw [hs.labels _ (Nat.le_of_lt_succ (segmentPlace_lt hx g).1)]
      exact (segmentPlace_lt hx g).2⟩⟩

/-- It has the same label. -/
theorem segmentLabel_subwordSegment {o : ℕ} (hs : IsSubwordAt n o x w m l)
    (hx : wordAct (webAct n) x (some m) = some m₁) (g : WordSegment n x m m₁) :
    segmentLabel n w l l₁ (subwordSegment hs hx g) = segmentLabel n x m m₁ g := by
  rw [segmentLabel_eq_getD hx g, ← hs.labels _ (Nat.le_of_lt_succ (segmentPlace_lt hx g).1),
    List.getD_eq_getElem]
  rfl

/-- The variables of a part of a word among those of the word. -/
def subwordVar {o : ℕ} (hs : IsSubwordAt n o x w m l)
    (hx : wordAct (webAct n) x (some m) = some m₁)
    (h : wordAct (webAct n) w (some l) = some l₁) (a : (wordWeb hx).Var) : (wordWeb h).Var :=
  ⟨subwordSegment (l₁ := l₁) hs hx a.1,
    Fin.cast (segmentLabel_subwordSegment (l₁ := l₁) hs hx a.1).symm a.2⟩

variable (hu : wordAct (webAct n) u (some m₁) = some l₁)
  (hX : wordAct (webAct n) X (some m) = some m₁)
  (hX₁ : wordAct (webAct n) X₁ (some m) = some m₁)
  (hv : wordAct (webAct n) v (some l) = some m)
  (h : wordAct (webAct n) (u ++ X ++ v) (some l) = some l₁)
  (h₁ : wordAct (webAct n) (u ++ X₁ ++ v) (some l) = some l₁)

/-- The variables outside the middle of a word: those of the two ends and of the two outer
parts. -/
abbrev OuterVar : Type :=
  (Σ b, Fin (endColour l l₁ b)) ⊕ (wordWeb hu).Var ⊕ (wordWeb hv).Var

/-- The variables outside the middle among those of the word. -/
def outerVar : OuterVar hu hv → (wordWeb h).Var :=
  Sum.elim (fun a => ⟨Sum.inl a.1, a.2⟩)
    (Sum.elim (subwordVar (isSubwordAt_left hX hv) hu h) (subwordVar isSubwordAt_right hv h))

/-- The variables of the middle among those of the word. -/
def middleVar : (wordWeb hX).Var → (wordWeb h).Var :=
  subwordVar (isSubwordAt_middle hv) hX h

section Lists

variable {Λ : Type*}

/-- The entries of the middle of a list. -/
theorem getD_append_middle {pre T post : List Λ} (d : Λ) {r : ℕ} (hr : r < T.length) :
    (pre ++ T ++ post).getD (pre.length + r) d = T.getD r d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
    Nat.add_sub_cancel_left]

/-- The entries up to the start of the middle see of it only its head. -/
theorem getD_append_left_eq {pre T T' post post' : List Λ} (d : Λ) {r : ℕ}
    (hr : r ≤ pre.length) (hT : T ≠ []) (e : T.head? = T'.head?) :
    (pre ++ T ++ post).getD r d = (pre ++ T' ++ post').getD r d := by
  obtain ⟨a, S, rfl⟩ := List.exists_cons_of_ne_nil hT
  obtain ⟨S', rfl⟩ : ∃ S', T' = a :: S' := by
    cases T' with
    | nil => simp at e
    | cons b S' => exact ⟨S', by simp at e; rw [e]⟩
  rw [List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD]
  rcases hr.lt_or_eq with hlt | rfl
  · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [List.getElem?_append_right le_rfl, List.getElem?_append_right le_rfl]
    simp

/-- The entries from the end of the middle on see of it only its last one. -/
theorem getD_append_right_eq {pre T T' post : List Λ} {p q : ℕ} (d : Λ) (r : ℕ)
    (hp : T.length = p + 1) (hq : T'.length = q + 1) (e : T.getLast? = T'.getLast?) :
    (pre ++ T ++ post).getD (pre.length + p + r) d =
      (pre ++ T' ++ post).getD (pre.length + q + r) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
    List.append_assoc, Nat.add_assoc, Nat.add_assoc,
    List.getElem?_append_right (l₁ := pre) (Nat.le_add_right _ _),
    List.getElem?_append_right (l₁ := pre) (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left]
  cases r with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero, List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega)]
    rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, hp, hq, Nat.add_sub_cancel,
      Nat.add_sub_cancel] at e
    rw [e]
  | succ r =>
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show p + (r + 1) - T.length = r by omega, show q + (r + 1) - T'.length = r by omega]

/-- Writing fixed lists around lists is injective. -/
theorem injective_append_around (pre post : List Λ) :
    Function.Injective fun T : List Λ => pre ++ T ++ post := fun _ _ e =>
  List.append_cancel_left (List.append_cancel_right e)

variable {L G : Type*} {k : Type*} [CommRing k] (loc : G → List Λ → (List Λ →₀ k))

/-- The operator of a whiskered combination, seen between fixed lists, is the operator of the
combination. -/
theorem lcomapDomain_stateOp_whisk {u v : List L} {pre post : List Λ}
    (hpre : pre.length = u.length) (hpost : post.length = v.length) (M : PreCell k L G)
    {V : List Λ →₀ k}
    (hV : V ∈ Finsupp.supported k k {s : List Λ | u.length + v.length ≤ s.length}) :
    Finsupp.lcomapDomain (R := k) (fun T => pre ++ T ++ post) (injective_append_around pre post)
        (stateOp loc (whisk k u v M) V) =
      stateOp loc M (Finsupp.lcomapDomain (R := k) (fun T => pre ++ T ++ post)
        (injective_append_around pre post) V) := by
  let R : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k) :=
    Finsupp.lcomapDomain (fun T => pre ++ T ++ post) (injective_append_around pre post)
  refine map_eq_of_forall_single (R ∘ₗ stateOp loc (whisk k u v M)) (stateOp loc M ∘ₗ R)
    (fun s hs => ?_) hV
  obtain ⟨pre', T, post', rfl, hpre', hpost'⟩ := exists_eq_append_append s hs
  have hop := LinearMap.congr_fun (stateOp_whisk_comp_embed loc u v hpre' hpost' M)
    (Finsupp.single T 1)
  simp only [LinearMap.comp_apply, embed_single] at hop ⊢
  rw [hop, ← embed_single pre' post' T (1 : k)]
  by_cases e : pre' = pre ∧ post' = post
  · obtain ⟨rfl, rfl⟩ := e
    have hR : ∀ y, R (embed k pre' post' y) = y := fun y => Finsupp.ext fun S =>
      Finsupp.mapDomain_apply (injective_append_around pre' post') y S
    rw [hR, hR]
  · have hR : ∀ y, R (embed k pre' post' y) = 0 := fun y => Finsupp.ext fun S =>
      Finsupp.mapDomain_of_notMem_range y _ fun ⟨S', e'⟩ => e (by
        obtain ⟨h₁, h₂⟩ := List.append_inj (by simpa [List.append_assoc] using e' :
          pre' ++ (S' ++ post') = pre ++ (S ++ post)) (hpre'.trans hpre.symm)
        exact ⟨h₁, (List.append_inj' h₂ (hpost'.trans hpost.symm)).2⟩)
    rw [hR, hR, map_zero]

end Lists

section Values

variable {k : Type} [Field k] {K : Type*} [Field K] [Algebra k K] (y : Fin n → K)

/-- The value of a variable of a part of a word is read at its place moved along. -/
theorem colourPoint_subwordVar {o : ℕ} (hs : IsSubwordAt n o x w m l)
    (hx : wordAct (webAct n) x (some m) = some m₁)
    (hw : wordAct (webAct n) w (some l) = some l₁) (s : List (List (Finset (Fin n))))
    (a : (wordWeb hx).Var) :
    (wordWeb hw).colourPoint y (pathColouring s) (subwordVar hs hx hw a) =
      elemOn y ((s.getD (o + (segmentPlace a.1).1) []).getD (segmentPlace a.1).2 ∅)
        ((a.2 : ℕ) + 1) :=
  rfl

variable {pre T T₁ post : List (List (Finset (Fin n)))}

/-- The values of the variables of the middle are those on the middle of a path. -/
theorem pathEval_rename_middleVar (Q : MvPolynomial (wordWeb hX).Var k)
    (hs : pre ++ T ++ post ∈ disjointStates (some l) (u ++ X ++ v))
    (hT : T ∈ disjointStates (some m) X) (hpre : pre.length = u.length) :
    pathEval h y (rename (middleVar hX hv h) Q) ⟨_, hs⟩ = pathEval hX y Q ⟨T, hT⟩ := by
  rw [pathEval_apply, pathEval_apply, aeval_rename]
  refine congrArg (fun p => aeval p Q) (funext fun a => ?_)
  rw [Function.comp_apply, middleVar, colourPoint_subwordVar, ← hpre, getD_append_middle]
  · rfl
  · obtain ⟨_, _, -, hp⟩ := hT
    rw [hp.length_eq]
    exact (segmentPlace_lt hX a.1).1

/-- The values of the variables outside the middle see of the middle only its two ends. -/
theorem pathEval_rename_outerVar (p : MvPolynomial (OuterVar hu hv) k)
    (hs : pre ++ T ++ post ∈ disjointStates (some l) (u ++ X ++ v))
    (ht : pre ++ T₁ ++ post ∈ disjointStates (some l) (u ++ X₁ ++ v))
    (hpre : pre.length = u.length) (hT : T.length = X.length + 1)
    (hT₁ : T₁.length = X₁.length + 1) (hh : T.head? = T₁.head?)
    (hlast : T.getLast? = T₁.getLast?) :
    pathEval h y (rename (outerVar hu hX hv h) p) ⟨_, hs⟩ =
      pathEval h₁ y (rename (outerVar hu hX₁ hv h₁) p) ⟨_, ht⟩ := by
  have hne : T ≠ [] := fun e => by simp [e] at hT
  rw [pathEval_apply, pathEval_apply, aeval_rename, aeval_rename]
  refine congrArg (fun f => aeval f p) (funext fun a => ?_)
  rcases a with ⟨i | i, j⟩ | a | a
  · show elemOn y (((pre ++ T ++ post).getD (u ++ X ++ v).length []).getD i ∅) ((j : ℕ) + 1) =
      elemOn y (((pre ++ T₁ ++ post).getD (u ++ X₁ ++ v).length []).getD i ∅) ((j : ℕ) + 1)
    rw [List.length_append, List.length_append, List.length_append, List.length_append, ← hpre,
      getD_append_right_eq [] v.length hT hT₁ hlast]
  · show elemOn y (((pre ++ T ++ post).getD 0 []).getD i ∅) ((j : ℕ) + 1) =
      elemOn y (((pre ++ T₁ ++ post).getD 0 []).getD i ∅) ((j : ℕ) + 1)
    rw [getD_append_left_eq [] (Nat.zero_le _) hne hh]
  · rw [Function.comp_apply, Function.comp_apply]
    show (wordWeb h).colourPoint y _ (subwordVar _ hu h a) =
      (wordWeb h₁).colourPoint y _ (subwordVar _ hu h₁ a)
    have := (segmentPlace_lt hu a.1).1
    rw [colourPoint_subwordVar, colourPoint_subwordVar,
      getD_append_left_eq [] (by omega) hne hh]
  · rw [Function.comp_apply, Function.comp_apply]
    show (wordWeb h).colourPoint y _ (subwordVar _ hv h a) =
      (wordWeb h₁).colourPoint y _ (subwordVar _ hv h₁ a)
    rw [colourPoint_subwordVar, colourPoint_subwordVar, ← hpre,
      getD_append_right_eq [] _ hT hT₁ hlast]

end Values

include hv in
/-- The middle of a path of a word is a path of the middle word. -/
theorem middle_mem_disjointStates {pre T post : List (List (Finset (Fin n)))}
    (hpre : pre.length = u.length) (hpost : post.length = v.length)
    (hs : pre ++ T ++ post ∈ disjointStates (some l) (u ++ X ++ v)) :
    T ∈ disjointStates (some m) X := by
  obtain ⟨c, c₁, c₂, c₃, pre', T', post', e, hpre', hpost', -, hc₁, -, hx, -⟩ :=
    IsPathState.exists_context stepsAllowed_disjointOk hs
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨-, e⟩ := List.append_inj e (hpre.trans hpre'.symm)
  obtain ⟨rfl, -⟩ := List.append_inj' e (hpost.trans hpost'.symm)
  exact ⟨c₁, c₂, hv ▸ hc₁, hx⟩

/-- Another middle with the same two ends gives a path. -/
theorem append_mem_disjointStates {pre T T₁ post : List (List (Finset (Fin n)))}
    (hpre : pre.length = u.length) (hpost : post.length = v.length)
    (ht : pre ++ T₁ ++ post ∈ disjointStates (some l) (u ++ X₁ ++ v))
    (hT : T ∈ disjointStates (some m) X) (hh : T.head? = T₁.head?)
    (hlast : T.getLast? = T₁.getLast?) :
    pre ++ T ++ post ∈ disjointStates (some l) (u ++ X ++ v) := by
  obtain ⟨c, c₁, c₂, c₃, pre', T', post', e, hpre', hpost', hc, -, hu', hx', hv'⟩ :=
    IsPathState.exists_context stepsAllowed_disjointOk ht
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨rfl, e'⟩ := List.append_inj e (hpre.trans hpre'.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj' e' (hpost.trans hpost'.symm)
  obtain ⟨d, d', -, hx⟩ := hT
  obtain ⟨S, hS⟩ := hx.exists_cons
  obtain ⟨S', hS'⟩ := hx'.exists_cons
  obtain ⟨P, hP⟩ := hx.exists_concat
  obtain ⟨P', hP'⟩ := hx'.exists_concat
  obtain rfl : d' = c₂ := by simpa [hS, hS'] using hh
  obtain rfl : d = c₁ := by simpa [hP, hP'] using hlast
  refine ⟨c, c₃, hc, ?_⟩
  rw [List.append_assoc]
  subst hP
  refine isPath_append.2 ⟨d', pre, P ++ [d] ++ post, hu', ?_, by simp⟩
  exact isPath_append.2 ⟨d, P, d :: post, hx, hv', by simp⟩

variable {k : Type} [Field k] [CharZero k] {K : Type*} [Field K] [Algebra k K] {y : Fin n → K}
  {hy : AlgebraicIndependent k y}

/-- **A whiskered combination of foams acts on the middle.** -/
theorem foamQuotMap_whisk {hm : m.sum ≤ n} {hl : l.sum ≤ n} (N : ℕ) {ρ : FoamCell k}
    {hρ : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some m) X X₁}
    {hw : whisk k u v ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l)
      (u ++ X ++ v) (u ++ X₁ ++ v)}
    {Q : MvPolynomial (wordWeb hX).Var k} {Q₁ : MvPolynomial (wordWeb hX₁).Var k}
    (e : foamQuotMap hX hX₁ hy hm N ρ hρ (bimoduleClass hX N Q) = bimoduleClass hX₁ N Q₁)
    (p : MvPolynomial (OuterVar hu hv) k) :
    foamQuotMap h h₁ hy hl N (whisk k u v ρ) hw
        (bimoduleClass h N (rename (outerVar hu hX hv h) p * rename (middleVar hX hv h) Q)) =
      bimoduleClass h₁ N
        (rename (outerVar hu hX₁ hv h₁) p * rename (middleVar hX₁ hv h₁) Q₁) := by
  classical
  have hQ₁ : ∀ T₁, pathEval hX₁ y Q₁ T₁ = modelOp y ρ (latticeVector hX y Q) T₁.1 := by
    obtain ⟨Q', hQ'⟩ := exists_pathEval_eq_modelOp hX hX₁ hy hρ Q
    rw [foamQuotMap_eq_of hX hX₁ N hQ'] at e
    have hz := (pathEval_eq_zero_iff hX₁ hy hm).2 ((Submodule.Quotient.eq _).1 e)
    intro T₁
    rw [← hQ']
    have := congrFun hz T₁
    change pathEval hX₁ y (Q' - Q₁) T₁ = 0 at this
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at this
    exact this.symm
  refine foamQuotMap_eq_of h h₁ N fun ⟨t, ht⟩ => ?_
  obtain ⟨c, c₁, c₂, c₃, pre, T₁, post, rfl, hpre, hpost, -, hc₁, -, hx₁, -⟩ :=
    IsPathState.exists_context stepsAllowed_disjointOk ht
  have hT₁ : T₁ ∈ disjointStates (some m) X₁ := ⟨c₁, c₂, hv ▸ hc₁, hx₁⟩
  set b := pathEval h₁ y (rename (outerVar hu hX₁ hv h₁) p) ⟨_, ht⟩
  set φ : List (List (Finset (Fin n))) → K :=
    fun T => if T.head? = T₁.head? ∧ T.getLast? = T₁.getLast? then 1 else 0 with hφdef
  have hφ : SeesOnlyEnds φ := fun s s' e₁ e₂ => by simp only [hφdef, e₁, e₂]
  have hends := fun {V} (hV : V ∈ Finsupp.supported K K (disjointStates (some m) X)) =>
    stateOp_scalePaths stepsAllowed_disjointOk
      (show KeepsEnds (succStep webSucc) disjointOk FoamGen.reg FoamGen.dom FoamGen.cod
        (foamLoc y) from
        keepsEnds_weightLoc webSucc FoamGen.cod disjointOk FoamGen.reg FoamGen.dom (foamWeight y))
      hφ (BaseChange.map_mem_cells (fun _ => FreeAlgebra.lift_ι_apply _ _) hρ) hV
  set W := latticeVector hX y Q
  set V := latticeVector h y (rename (outerVar hu hX hv h) p * rename (middleVar hX hv h) Q)
  have hW := (mem_webLattice.1 (latticeVector_mem hX y Q)).1
  have hV := (mem_webLattice.1 (latticeVector_mem h y
    (rename (outerVar hu hX hv h) p * rename (middleVar hX hv h) Q))).1
  set R : (List (List (Finset (Fin n))) →₀ K) →ₗ[K] (List (List (Finset (Fin n))) →₀ K) :=
    Finsupp.lcomapDomain (fun T => pre ++ T ++ post) (injective_append_around pre post)
  have hRV : R V ∈ Finsupp.supported K K (disjointStates (some m) X) :=
    (Finsupp.mem_supported' K _).2 fun T hT => (Finsupp.mem_supported' K V).1 hV _ fun hs =>
      hT (middle_mem_disjointStates hv hpre hpost hs)
  have hscale : scalePaths φ (R V) = b • scalePaths φ W := by
    ext T
    rw [scalePaths_apply, Finsupp.smul_apply, scalePaths_apply, smul_eq_mul,
      show R V T = V (pre ++ T ++ post) from rfl]
    by_cases hφT : T.head? = T₁.head? ∧ T.getLast? = T₁.getLast?
    · rw [show φ T = 1 from if_pos hφT, one_mul, one_mul]
      by_cases hT : T ∈ disjointStates (some m) X
      · have hs := append_mem_disjointStates hpre hpost ht hT hφT.1 hφT.2
        rw [show V (pre ++ T ++ post) = _ from latticeVector_apply h y _ ⟨_, hs⟩,
          show W T = _ from latticeVector_apply hX y Q ⟨T, hT⟩, map_mul, Pi.mul_apply,
          pathEval_rename_middleVar hX hv h y Q hs hT hpre]
        congr 1
        obtain ⟨_, _, -, hp⟩ := hT
        exact pathEval_rename_outerVar hu hX hX₁ hv h h₁ y p hs ht hpre hp.length_eq
          hx₁.length_eq hφT.1 hφT.2
      · rw [(Finsupp.mem_supported' K W).1 hW T hT, mul_zero,
          (Finsupp.mem_supported' K V).1 hV _ fun hs =>
            hT (middle_mem_disjointStates hv hpre hpost hs)]
    · rw [show φ T = 0 from if_neg hφT, zero_mul, zero_mul, mul_zero]
  have hlen : V ∈ Finsupp.supported K K
      {s : List (List (Finset (Fin n))) | u.length + v.length ≤ s.length} :=
    Finsupp.supported_mono (fun s (hs : s ∈ disjointStates (some l) (u ++ X ++ v)) => by
      obtain ⟨_, _, -, hp⟩ := hs
      show u.length + v.length ≤ s.length
      rw [hp.length_eq, List.length_append, List.length_append]
      omega) hV
  have hφ₁ : φ T₁ = 1 := if_pos ⟨rfl, rfl⟩
  rw [map_mul, Pi.mul_apply, pathEval_rename_middleVar hX₁ hv h₁ y Q₁ ht hT₁ hpre, hQ₁]
  symm
  rw [modelOp, BaseChange.map_whisk (fun _ => FreeAlgebra.lift_ι_apply _ _)]
  calc stateOp (foamLoc y) (whisk K u v (FreeAlgebra.lift k (FreeAlgebra.ι K) ρ)) V
        (pre ++ T₁ ++ post)
      = R (stateOp (foamLoc y) (whisk K u v (FreeAlgebra.lift k (FreeAlgebra.ι K) ρ)) V) T₁ :=
        rfl
    _ = scalePaths φ (stateOp (foamLoc y) (FreeAlgebra.lift k (FreeAlgebra.ι K) ρ) (R V)) T₁ := by
        rw [scalePaths_apply, hφ₁, one_mul,
          lcomapDomain_stateOp_whisk (foamLoc y) hpre hpost _ hlen]
    _ = b * modelOp y ρ W T₁ := by
        rw [← hends hRV, hscale, map_smul, hends hW, Finsupp.smul_apply, scalePaths_apply, hφ₁,
          one_mul, smul_eq_mul]
        rfl

end FoamCat

end
