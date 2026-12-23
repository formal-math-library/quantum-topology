/-
Diagrams with boxes on some of their arcs.
-/
import Canon.Lemmas.FurtherTheory.ColouredLink.SideBox

/-!
# Boxes on some arcs

In the cable of a diagram whose arcs carry boxes, a box goes into the disk of the crossing at an
end of its arc.  If a box before a crossing absorbs one behind it on the same strand, all boxes can
be left out but those of a set that is reached from each of them by following the strands back.

## Main definitions

* `FurtherTheory.ColouredLink.keptComplex`: the complex of the cable with the boxes of a set.
* `FurtherTheory.ColouredLink.Absorbs`: a box before a crossing absorbs one behind it.

## Main results

* `FurtherTheory.ColouredLink.nonempty_homotopyEquiv_keptComplex_erase`: a box goes into a disk.
* `FurtherTheory.ColouredLink.nonempty_homotopyEquiv_keptComplex_univ`: one box on each strand is
  enough.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan BarNatan.ArcDiagram CategoryTheory

/-- **Leaving out one by one** what follows the kept elements. -/
theorem of_forall_erase {κ : Type*} [Fintype κ] [DecidableEq κ] (prev : κ → κ) {S₀ : Finset κ}
    (h : ∀ j, ∃ n, prev^[n] j ∈ S₀) {P : Finset κ → Prop} (h₀ : P S₀)
    (step : ∀ S, ∀ j ∈ S, j ∉ S₀ → prev j ∈ S → j ≠ prev j → P (S.erase j) → P S) :
    P Finset.univ := by
  -- the number of steps back to `S₀`
  have lt : ∀ j ∉ S₀, Nat.find (h (prev j)) < Nat.find (h j) := fun j hj => by
    have hs := Nat.find_spec (h j)
    rcases hn : Nat.find (h j) with - | n
    · rw [hn] at hs
      exact absurd hs hj
    · rw [hn] at hs
      exact Nat.lt_succ_of_le (Nat.find_le hs)
  suffices H : ∀ S : Finset κ, S₀ ⊆ S → (∀ j ∈ S, j ∉ S₀ → prev j ∈ S) → P S from
    H _ (Finset.subset_univ _) fun _ _ _ => Finset.mem_univ _
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS hc
    rcases (S \ S₀).eq_empty_or_nonempty with he | hne
    · rwa [Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 he) hS]
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (S \ S₀) (fun j => Nat.find (h j)) hne
      rw [Finset.mem_sdiff] at hj
      refine step S j hj.1 hj.2 (hc j hj.1 hj.2) (fun e => absurd (lt j hj.2) (e ▸ lt_irrefl _))
        (ih _ (Finset.erase_ssubset hj.1) (fun a ha => Finset.mem_erase.2 ⟨?_, hS ha⟩) ?_)
      · rintro rfl
        exact hj.2 ha
      · intro a ha ha'
        refine Finset.mem_erase.2 ⟨fun e => ?_, hc a (Finset.mem_of_mem_erase ha) ha'⟩
        have h₁ := lt a ha'
        have h₂ := hmax a (Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase ha, ha'⟩)
        rw [e] at h₁
        exact absurd h₂ (not_le.2 h₁)

noncomputable section

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [LinearOrder κ] {k : ℕ}
  {A : ArcDiagram ι (fun _ => 4) k} {b : κ → Option (Fin 1 → ArcEnd ι (fun _ => 4) k)}

omit [Fintype ι] [LinearOrder ι] [LinearOrder κ] in
/-- Fewer arcs are cut. -/
theorem isCut_kept (hb : IsCut (n := fun _ : κ => 1) A b) (S : Finset κ) :
    IsCut (n := fun _ : {x // x ∈ S} => 1) A fun x => b x.1 :=
  ⟨fun ⟨z, p⟩ ⟨z', p'⟩ x h h' => by
    obtain rfl : z = z' := Subtype.ext (congrArg Sigma.fst
      (hb.inj (z := ⟨z.1, p⟩) (z' := ⟨z'.1, p'⟩) h h'))
    rw [Subsingleton.elim p p'],
  fun z z' x h h' => hb.ne_pair (z := ⟨z.1.1, z.2⟩) (z' := ⟨z'.1.1, z'.2⟩) h h'⟩

omit [Fintype ι] [LinearOrder ι] [LinearOrder κ] in
/-- They form bands of one arc each. -/
theorem isParallel_kept (hb : IsCut (n := fun _ : κ => 1) A b) (S : Finset κ) :
    IsParallel (n := fun _ : {x // x ∈ S} => 1) A fun x => b x.1 where
  isCut := isCut_kept hb S
  next a a' _ h := absurd h (by omega)
  side_ne a a' _ h := absurd h (by omega)

/-- The diagram with the boxes of `S`. -/
def keptArcs (hb : IsCut (n := fun _ : κ => 1) A b) (S : Finset κ) :
    ArcDiagram (ι ⊕ₗ {x // x ∈ S}) (cutSizes (fun _ => 4) fun _ => 1) k :=
  cutBands A (fun x : {x // x ∈ S} => b x.1) (isCut_kept hb S)

/-- It is planar. -/
theorem isDrawable_keptArcs (hb : IsCut (n := fun _ : κ => 1) A b) (hA : A.IsDrawable)
    (S : Finset κ) : (keptArcs hb S).IsDrawable :=
  isDrawable_cutBands (isParallel_kept hb S) hA

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} (hc : StepsByOne sh) {m : ℕ}

/-- Its complex, with `K` in the holes and `C` in the boxes. -/
def keptComplex (hb : IsCut (n := fun _ : κ => 1) A b) (hA : A.IsDrawable) (S : Finset κ)
    (K : ι → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh) (hK : ∀ i, boundedAbove (K i))
    (C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh) (hC : boundedAbove C) :
    HomologicalComplex (Mat_ (ShiftedDotted R (k * m))) sh :=
  (boxedCable (fun _ => rfl) (keptArcs hb S)).aboveComplexOp
    (isDrawable_cable _ (isDrawable_keptArcs hb hA S)) hc (boxFill K C)
    (boundedAbove_boxFill hK hC)

section Univ

variable [Fintype κ]

omit [Fintype ι] [LinearOrder ι] [LinearOrder κ] in
/-- The holes and boxes, all boxes being kept. -/
def univSlots : ι ⊕ₗ {x : κ // x ∈ Finset.univ} ≃ ι ⊕ₗ κ :=
  ofLex.trans ((Equiv.sumCongr (Equiv.refl ι)
    (Equiv.subtypeUnivEquiv Finset.mem_univ)).trans toLex)

omit [Fintype ι] [LinearOrder ι] [LinearOrder κ] in
/-- Their sizes. -/
theorem univSlots_sizes : ∀ i,
    cutSizes (fun _ : ι => 4) (fun _ : {x : κ // x ∈ Finset.univ} => 1) i =
      cutSizes (fun _ : ι => 4) (fun _ : κ => 1) (univSlots i) := by
  rintro (i | x) <;> rfl

omit [Fintype ι] in
/-- Keeping all boxes changes only their names. -/
theorem cutBands_pair_movedEnd (hb : IsCut (n := fun _ : κ => 1) A b)
    (x : BoxedEnd ι {x : κ // x ∈ Finset.univ} (fun _ => 4) k) :
    (cutBands A b hb).pair (movedEnd univSlots univSlots_sizes x) =
      movedEnd univSlots univSlots_sizes ((keptArcs hb Finset.univ).pair x) := by
  have hU := isCut_kept hb Finset.univ
  have hold : ∀ u : ArcEnd ι (fun _ => 4) k, movedEnd univSlots univSlots_sizes
      (oldEnd (κ := {x : κ // x ∈ Finset.univ}) u) = oldEnd (κ := κ) u := by
    rintro (q | ⟨i, p⟩) <;> rfl
  have hbox : ∀ (x : {x : κ // x ∈ Finset.univ}) (q : Fin 2), movedEnd univSlots univSlots_sizes
      (cutBox (fun _ => 1) (fun _ : ι => 4) k x q) = cutBox (fun _ => 1) (fun _ => 4) k x.1 q :=
    fun _ _ => rfl
  induction x using cut_cases with
  | old u =>
    rw [hold]
    rcases given_or_pair_given_or_not_cut (A := A) (fun x : {x : κ // x ∈ Finset.univ} => b x.1) u
      with ⟨x, g, hg, t, rfl⟩ | ⟨x, g, hg, t, rfl⟩ | ⟨h₁, h₂⟩
    · refine (cutPair_of_given hb hg t).trans ((hbox x _).symm.trans (congrArg _ ?_))
      exact (cutPair_of_given hU hg t).symm
    · refine (cutPair_of_pair_given hb hg t).trans ((hbox x _).symm.trans (congrArg _ ?_))
      exact (cutPair_of_pair_given hU hg t).symm
    · refine (cutPair_of_not_cut hb (fun z => h₁ ⟨⟨z.1, Finset.mem_univ _⟩, z.2⟩)
        fun z => h₂ ⟨⟨z.1, Finset.mem_univ _⟩, z.2⟩).trans ((hold _).symm.trans (congrArg _ ?_))
      exact (cutPair_of_not_cut hU h₁ h₂).symm
  | box x q =>
    rw [hbox]
    rcases hx : b x.1 with - | g
    · refine (cutPair_cutBox_none hb hx q).trans ((hbox x _).symm.trans (congrArg _ ?_))
      exact (cutPair_cutBox_none hU (j := x) hx q).symm
    · rcases boxBottom_or_boxTop (a := 1) q with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · refine (cutPair_boxBottom hb hx t).trans ((hold _).symm.trans (congrArg _ ?_))
        exact (cutPair_boxBottom hU (j := x) hx t).symm
      · refine (cutPair_boxTop hb hx t).trans ((hold _).symm.trans (congrArg _ ?_))
        exact (cutPair_boxTop hU (j := x) hx t).symm

/-- **The diagram with all its boxes.** -/
theorem nonempty_keptComplex_univ_iso (hb : IsCut (n := fun _ : κ => 1) A b) (hA : A.IsDrawable)
    (hD : (boxedCable (m := m) (ksm := fun _ => 4 * m) (fun _ => rfl)
      (cutBands A b hb)).IsDrawable)
    (K : ι → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh) (hK : ∀ i, boundedAbove (K i))
    (C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh) (hC : boundedAbove C) :
    Nonempty ((boxedCable (fun _ => rfl) (cutBands A b hb)).aboveComplexOp hD hc (boxFill K C)
      (boundedAbove_boxFill hK hC) ≅ keptComplex hc hb hA Finset.univ K hK C hC) :=
  nonempty_aboveComplexOp_renameCable (boxedCable_sizes fun _ => rfl)
    (boxedCable_sizes fun _ => rfl) univSlots univSlots_sizes (keptArcs hb Finset.univ)
    (isDrawable_cable _ (isDrawable_keptArcs hb hA _)) (cutBands A b hb) hD
    (cutBands_pair_movedEnd hb) rfl hc (boxFill K C) (boundedAbove_boxFill hK hC) (boxFill K C)
    (boundedAbove_boxFill hK hC) (by rintro (i | x) <;> exact HEq.rfl)

end Univ

section Erase

variable (S : Finset κ) {j : κ} (hj : j ∈ S) (c : ι)

/-- The holes and boxes when a box is put into the hole `c`. -/
def eraseSlots : {i : ι ⊕ₗ {x // x ∈ S.erase j} // i ≠ toLex (Sum.inl c)} ⊕ (Fin 1 ⊕ₗ Fin 1) ≃
    ι ⊕ₗ {x // x ∈ S} where
  toFun := fun
    | Sum.inl ⟨Sum.inl i, _⟩ => toLex (Sum.inl i)
    | Sum.inl ⟨Sum.inr x, _⟩ => toLex (Sum.inr ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
    | Sum.inr (Sum.inl _) => toLex (Sum.inl c)
    | Sum.inr (Sum.inr _) => toLex (Sum.inr ⟨j, hj⟩)
  invFun := fun
    | Sum.inl i => if h : i = c then Sum.inr (toLex (Sum.inl 0)) else
        Sum.inl ⟨toLex (Sum.inl i), fun e => h (Sum.inl_injective (toLex.injective e))⟩
    | Sum.inr x => if h : x.1 = j then Sum.inr (toLex (Sum.inr 0)) else
        Sum.inl ⟨toLex (Sum.inr ⟨x.1, Finset.mem_erase.2 ⟨h, x.2⟩⟩), fun e =>
          Sum.inr_ne_inl (toLex.injective e)⟩
  left_inv := by
    rintro (⟨i | x, hi⟩ | i | x)
    · exact dif_neg fun e : i = c => hi (congrArg (fun i => toLex (Sum.inl i)) e)
    · exact dif_neg (Finset.ne_of_mem_erase x.2)
    · refine (dif_pos rfl).trans ?_
      rw [Subsingleton.elim i 0]
      rfl
    · refine (dif_pos rfl).trans ?_
      rw [Subsingleton.elim x 0]
      rfl
  right_inv := by
    rintro (i | x)
    · by_cases h : i = c
      · subst h
        simp
        rfl
      · simp [h]
        rfl
    · by_cases h : x.1 = j
      · subst h
        simp
        rfl
      · simp [h]
        rfl

omit [Fintype ι] in
/-- Their sizes. -/
theorem eraseSlots_sizes : ∀ x, Sum.elim
      (fun i : {i : ι ⊕ₗ {x // x ∈ S.erase j} // i ≠ toLex (Sum.inl c)} =>
        cutSizes (fun _ : ι => 4) (fun _ : {x // x ∈ S.erase j} => 1) i.1)
      (cutSizes (fun _ : Fin 1 => 4) fun _ : Fin 1 => 1) x =
      cutSizes (fun _ : ι => 4) (fun _ : {x // x ∈ S} => 1) (eraseSlots S hj c x) := by
  rintro (⟨i | x, hi⟩ | i | x) <;> rfl

/-- The point of the box that faces away from the hole. -/
abbrev farPoint (out : Bool) : Fin 2 := if out then 1 else 0

/-- The point of the box that faces the hole. -/
abbrev nearPoint (out : Bool) : Fin 2 := if out then 0 else 1

variable (hb : IsCut (n := fun _ : κ => 1) A b) {f : Fin 1 → ArcEnd ι (fun _ => 4) k}
  (hf : b j = some f) {out : Bool} {p : Fin 4}
  (hcp : (if out then f 0 else A.pair (f 0)) = Sum.inr ⟨c, p⟩)

include hf hcp in
omit [Fintype ι] [LinearOrder κ] in
/-- The arc between the hole and its box. -/
theorem keptArcs_pair_near : (keptArcs hb S).pair (oldEnd (Sum.inr ⟨c, p⟩)) =
    cutBox (fun _ : {x // x ∈ S} => 1) (fun _ => 4) k ⟨j, hj⟩ (nearPoint out) := by
  rw [← hcp]
  cases out
  · exact cutPair_of_pair_given (isCut_kept hb S) (j := ⟨j, hj⟩) hf 0
  · exact cutPair_of_given (isCut_kept hb S) (j := ⟨j, hj⟩) hf 0

include hf hcp in
omit [Fintype ι] [LinearOrder κ] in
/-- The arc on the other side of the box. -/
theorem keptArcs_pair_far : (keptArcs hb S).pair
      (cutBox (fun _ : {x // x ∈ S} => 1) (fun _ => 4) k ⟨j, hj⟩ (farPoint out)) =
    oldEnd (A.pair (Sum.inr ⟨c, p⟩)) := by
  rw [← hcp]
  cases out
  · refine (cutPair_boxBottom (isCut_kept hb S) (j := ⟨j, hj⟩) hf 0).trans ?_
    exact congrArg oldEnd (A.pair_pair _).symm
  · exact cutPair_boxTop (isCut_kept hb S) (j := ⟨j, hj⟩) hf 0

/-- A marked point of the diagram without the box, among those with the box. -/
abbrev erasedEnd (out : Bool) (p : Fin 4) (x : BoxedEnd ι {x // x ∈ S.erase j} (fun _ => 4) k) :
    BoxedEnd ι {x // x ∈ S} (fun _ => 4) k :=
  refinedEnd (eraseSlots S hj c) (eraseSlots_sizes S hj c) (sidePin 0 out p) x

omit [Fintype ι] in
/-- At the side of the box an arc is led to the box. -/
theorem erasedEnd_self : erasedEnd (k := k) S hj c out p (oldEnd (Sum.inr ⟨c, p⟩)) =
    cutBox (fun _ : {x // x ∈ S} => 1) (fun _ => 4) k ⟨j, hj⟩ (farPoint out) := by
  refine (refinedEnd_self _ _ _ _).trans ?_
  rw [sidePin, if_pos rfl]
  rfl

omit [Fintype ι] in
/-- The other points of the diagram stay. -/
theorem erasedEnd_of_ne {u : ArcEnd ι (fun _ => 4) k} (hu : u ≠ Sum.inr ⟨c, p⟩) :
    erasedEnd S hj c out p (oldEnd u) = oldEnd u := by
  rcases u with q | ⟨i, q⟩
  · rfl
  · by_cases hi : i = c
    · subst hi
      refine (refinedEnd_self _ _ _ _).trans ?_
      rw [sidePin, if_neg fun e => hu (by rw [e]), add_zero]
      rfl
    · exact refinedEnd_of_ne _ _ _ (fun e => hi (Sum.inl_injective (toLex.injective e))) _

omit [Fintype ι] in
/-- The points of the other boxes stay. -/
theorem erasedEnd_box (x : {x // x ∈ S.erase j}) (q : Fin 2) :
    erasedEnd S hj c out p (cutBox (fun _ => 1) (fun _ => 4) k x q) =
      cutBox (fun _ => 1) (fun _ => 4) k ⟨x.1, Finset.mem_of_mem_erase x.2⟩ q :=
  refinedEnd_of_ne _ _ _ (fun e => Sum.inr_ne_inl (toLex.injective e)) _

include hf hcp in
omit [Fintype ι] in
/-- Without the box the arc runs straight to the hole. -/
theorem keptArcs_pair_erasedEnd (x : BoxedEnd ι {x // x ∈ S.erase j} (fun _ => 4) k) :
    (keptArcs hb S).pair (erasedEnd S hj c out p x) =
      erasedEnd S hj c out p ((keptArcs hb (S.erase j)).pair x) := by
  have hS := isCut_kept hb S
  have hE := isCut_kept hb (S.erase j)
  -- the condition at one end of an arc is that at the other
  have swap : ∀ y, (keptArcs hb S).pair (erasedEnd S hj c out p y) =
      erasedEnd S hj c out p ((keptArcs hb (S.erase j)).pair y) →
      (keptArcs hb S).pair (erasedEnd S hj c out p ((keptArcs hb (S.erase j)).pair y)) =
        erasedEnd S hj c out p ((keptArcs hb (S.erase j)).pair
          ((keptArcs hb (S.erase j)).pair y)) := fun y h => by
    rw [← h, ArcDiagram.pair_pair, ArcDiagram.pair_pair]
  -- the arcs of the other boxes do not end at `p`
  have other : ∀ (x : {x // x ∈ S.erase j}) g, b x.1 = some g →
      g 0 ≠ Sum.inr ⟨c, p⟩ ∧ A.pair (g 0) ≠ Sum.inr ⟨c, p⟩ := fun x g hg => by
    have hx : (⟨x.1, 0⟩ : Σ _ : κ, Fin 1) ≠ ⟨j, 0⟩ := fun e =>
      Finset.ne_of_mem_erase x.2 (congrArg Sigma.fst e)
    have h₁ := cutPoint_of_eq_some (n := fun _ : κ => 1) hg 0
    have h₂ := cutPoint_of_eq_some (n := fun _ : κ => 1) hf 0
    have key : ∀ y, (y = g 0 ∨ y = A.pair (g 0)) → y ≠ f 0 ∧ y ≠ A.pair (f 0) := by
      rintro y (rfl | rfl)
      · exact ⟨fun e => hx (hb.inj (e ▸ h₁) h₂), fun e => hb.ne_pair h₂ (e ▸ h₁)⟩
      · refine ⟨fun e => hb.ne_pair h₁ (e ▸ h₂), fun e => hx (hb.inj h₁ ?_)⟩
        rw [← A.pair_pair (g 0), e, A.pair_pair]
        exact h₂
    rw [← hcp]
    obtain ⟨k₁, k₂⟩ := key _ (Or.inl rfl)
    obtain ⟨k₃, k₄⟩ := key _ (Or.inr rfl)
    cases out
    · exact ⟨k₂, k₄⟩
    · exact ⟨k₁, k₃⟩
  have box : ∀ (x : {x // x ∈ S.erase j}) (q : Fin 2), (keptArcs hb S).pair
      (erasedEnd S hj c out p (cutBox (fun _ => 1) (fun _ => 4) k x q)) =
      erasedEnd S hj c out p ((keptArcs hb (S.erase j)).pair
        (cutBox (fun _ => 1) (fun _ => 4) k x q)) := fun x q => by
    rw [erasedEnd_box]
    rcases hx : b x.1 with - | g
    · refine (cutPair_cutBox_none hS (j := ⟨x.1, Finset.mem_of_mem_erase x.2⟩) hx q).trans ?_
      refine (erasedEnd_box S hj c x _).symm.trans (congrArg _ ?_)
      exact (cutPair_cutBox_none hE (j := x) hx q).symm
    · rcases boxBottom_or_boxTop (a := 1) q with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
        obtain rfl : t = 0 := Subsingleton.elim _ _
      · refine (cutPair_boxBottom hS (j := ⟨x.1, Finset.mem_of_mem_erase x.2⟩) hx 0).trans ?_
        refine (erasedEnd_of_ne S hj c (other x g hx).1).symm.trans (congrArg _ ?_)
        exact (cutPair_boxBottom hE (j := x) hx 0).symm
      · refine (cutPair_boxTop hS (j := ⟨x.1, Finset.mem_of_mem_erase x.2⟩) hx 0).trans ?_
        refine (erasedEnd_of_ne S hj c (other x g hx).2).symm.trans (congrArg _ ?_)
        exact (cutPair_boxTop hE (j := x) hx 0).symm
  induction x using cut_cases with
  | box x q => exact box x q
  | old u =>
    have uncut : ∀ u, (∀ z, cutPoint (fun x : {x // x ∈ S.erase j} => b x.1) z ≠ some u) →
        (∀ z, cutPoint (fun x : {x // x ∈ S.erase j} => b x.1) z ≠ some (A.pair u)) →
        A.pair u ≠ Sum.inr ⟨c, p⟩ → (keptArcs hb S).pair (erasedEnd S hj c out p (oldEnd u)) =
          erasedEnd S hj c out p ((keptArcs hb (S.erase j)).pair (oldEnd u)) := by
      intro u h₁ h₂ hne
      refine Eq.trans ?_ (congrArg _ (cutPair_of_not_cut hE h₁ h₂).symm)
      rw [erasedEnd_of_ne S hj c hne]
      by_cases hu : u = Sum.inr ⟨c, p⟩
      · rw [hu, erasedEnd_self]
        exact keptArcs_pair_far S hj c hb hf hcp
      · rw [erasedEnd_of_ne S hj c hu]
        have key : ∀ v, (v = u ∨ v = A.pair u) → (∀ z, cutPoint
            (fun x : {x // x ∈ S.erase j} => b x.1) z ≠ some v) →
            ∀ z, cutPoint (fun x : {x // x ∈ S} => b x.1) z ≠ some v := by
          rintro v hv h ⟨x, t⟩ e
          by_cases hx : x.1 = j
          · obtain ⟨g, hg, rfl⟩ := cutPoint_eq_some_iff.1 e
            obtain rfl : g = f := Option.some_injective _ (hg.symm.trans (hx ▸ hf))
            obtain rfl : t = 0 := Subsingleton.elim _ _
            exfalso
            rcases hv with h₃ | h₃ <;> rw [h₃] at hcp <;> cases out
            · exact hne hcp
            · exact hu hcp
            · exact hu ((A.pair_pair u).symm.trans hcp)
            · exact hne hcp
          · exact h ⟨⟨x.1, Finset.mem_erase.2 ⟨hx, x.2⟩⟩, t⟩ e
        exact cutPair_of_not_cut hS (key _ (Or.inl rfl) h₁) (key _ (Or.inr rfl) h₂)
    rcases given_or_pair_given_or_not_cut (A := A) (fun x : {x // x ∈ S.erase j} => b x.1) u with
      ⟨x, g, hg, t, rfl⟩ | ⟨x, g, hg, t, rfl⟩ | ⟨h₁, h₂⟩
    · have h := swap _ (box x (boxBottom t))
      rwa [show (keptArcs hb (S.erase j)).pair (cutBox (fun _ => 1) (fun _ => 4) k x
        (boxBottom t)) = oldEnd (g t) from cutPair_boxBottom hE hg t] at h
    · have h := swap _ (box x (boxTop t))
      rwa [show (keptArcs hb (S.erase j)).pair (cutBox (fun _ => 1) (fun _ => 4) k x
        (boxTop t)) = oldEnd (A.pair (g t)) from cutPair_boxTop hE hg t] at h
    · by_cases hne : A.pair u = Sum.inr ⟨c, p⟩
      · have h := swap _ (uncut (A.pair u) h₂ (by rwa [A.pair_pair]) (by
          rw [A.pair_pair]
          exact fun e => A.pair_ne u (hne.trans e.symm)))
        rwa [show (keptArcs hb (S.erase j)).pair (oldEnd (A.pair u)) = oldEnd u from
          (cutPair_of_not_cut hE h₂ (by rwa [A.pair_pair])).trans
            (congrArg oldEnd (A.pair_pair u))] at h
      · exact uncut u h₁ h₂ hne

include hf hcp in
omit [Fintype ι] in
/-- The arc between the hole and its box, as one beside the hole. -/
theorem keptArcs_pair_newEnd (y y') (h : (sideBox out p).pair (Sum.inr y) = Sum.inr y') :
    (keptArcs hb S).pair (newEnd (ks := cutSizes (fun _ => 4) fun _ => 1) (eraseSlots S hj c)
        (eraseSlots_sizes S hj c) y) =
      newEnd (ks := cutSizes (fun _ => 4) fun _ => 1) (eraseSlots S hj c)
        (eraseSlots_sizes S hj c) y' := by
  have near := keptArcs_pair_near S hj c hb hf hcp
  rcases sideBox_pair_inner out p y y' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact near
  · exact (congrArg _ near.symm).trans ((keptArcs hb S).pair_pair _)

omit [Fintype ι] in
/-- A changed complex is bounded above. -/
theorem boundedAbove_update {K : ι → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
    (hK : ∀ i, boundedAbove (K i)) {X : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
    (hX : boundedAbove X) (i : ι) : boundedAbove (Function.update K c X i) := by
  by_cases h : i = c
  · subst h
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact hK i

include hj hf hcp in
/-- **A box on an arc goes into the hole** where the arc ends. -/
theorem nonempty_homotopyEquiv_keptComplex_erase (hA : A.IsDrawable)
    (K : ι → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh) (hK : ∀ i, boundedAbove (K i))
    (C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh) (hC : boundedAbove C) :
    Nonempty (HomotopyEquiv (keptComplex hc hb hA S K hK C hC)
      (keptComplex hc hb hA (S.erase j)
        (Function.update K c (attach hc out p (K c) (hK c) C hC))
        (boundedAbove_update c hK (boundedAbove_attach hc out p (hK c) hC)) C hC)) :=
  nonempty_homotopyEquiv_refineCable
    (boxedCable_sizes (m := m) (ksm := fun _ : ι => 4 * m) fun _ => rfl)
    (boxedCable_sizes (m := m) (ksm := fun _ : ι => 4 * m) fun _ => rfl)
    (boxedCable_sizes (m := m) (ksm := fun _ : Fin 1 => 4 * m) fun _ => rfl)
    (eraseSlots S hj c) (eraseSlots_sizes S hj c) (keptArcs hb (S.erase j))
    (isDrawable_cable _ (isDrawable_keptArcs hb hA _)) (sideBox out p) _ HEq.rfl
    (isDrawable_cable _ (isDrawable_turnedSideBox 0 out p)) (sidePin 0 out p)
    (turnedSideBox_pair_outer 0 out p) (keptArcs hb S)
    (isDrawable_cable _ (isDrawable_keptArcs hb hA _)) (keptArcs_pair_erasedEnd S hj c hb hf hcp)
    (keptArcs_pair_newEnd S hj c hb hf hcp) rfl hc _ _ (boxFill (fun _ => K c) C)
    (boundedAbove_boxFill (fun _ => hK c) hC) (boxFill K C) (boundedAbove_boxFill hK hC)
    (by
      rintro ⟨i | x, hi⟩
      · exact heq_of_eq (Function.update_of_ne
          (fun e => hi (congrArg (fun i => toLex (Sum.inl i)) e)) _ _)
      · exact HEq.rfl)
    (by
      rintro (i | x) <;> exact HEq.rfl)
    ⟨HomotopyEquiv.ofIso (eqToIso (Function.update_self c _ K))⟩

end Erase

section Chain

variable (hb : IsCut (n := fun _ : κ => 1) A b) (hA : A.IsDrawable)

/-- Equivalent complexes in the holes. -/
theorem nonempty_homotopyEquiv_keptComplex (S : Finset κ)
    {K K' : ι → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
    (hK : ∀ i, boundedAbove (K i)) (hK' : ∀ i, boundedAbove (K' i))
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh} (hC : boundedAbove C)
    (h : ∀ i, Nonempty (HomotopyEquiv (K i) (K' i))) :
    Nonempty (HomotopyEquiv (keptComplex hc hb hA S K hK C hC)
      (keptComplex hc hb hA S K' hK' C hC)) :=
  nonempty_homotopyEquiv_aboveComplexOp _ _ hc _ _ fun
    | Sum.inl i => h i
    | Sum.inr _ => ⟨HomotopyEquiv.refl _⟩

/-- A box `C` before each of the crossings `X` absorbs one behind it on the same strand. -/
def Absorbs (X : Bool → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh)
    (hX : ∀ o, boundedAbove (X o)) (C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh)
    (hC : boundedAbove C) : Prop :=
  ∀ (p : Fin 4) (o : Bool), Nonempty (HomotopyEquiv
    (attach hc true p (attach hc false (p + 2) (X o) (hX o) C hC)
      (boundedAbove_attach hc false _ (hX o) hC) C hC)
    (attach hc false (p + 2) (X o) (hX o) C hC))

variable {X : Bool → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
  {hX : ∀ o, boundedAbove (X o)} {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh}
  {hC : boundedAbove C} (hs : Absorbs hc X hX C hC) (o : ι → Bool)

include hs in
/-- **The box behind a crossing can be left out** when there is one before it on the strand. -/
theorem nonempty_homotopyEquiv_keptComplex_next {S : Finset κ} {j j' : κ} (hj : j ∈ S)
    (hj' : j' ∈ S) (hne : j ≠ j') {f f' : Fin 1 → ArcEnd ι (fun _ => 4) k} (hf : b j = some f)
    (hf' : b j' = some f') {c : ι} {p : Fin 4} (h : f 0 = Sum.inr ⟨c, p⟩)
    (h' : A.pair (f' 0) = Sum.inr ⟨c, (p + 2 : Fin 4)⟩) :
    Nonempty (HomotopyEquiv (keptComplex hc hb hA S (fun i => X (o i)) (fun i => hX (o i)) C hC)
      (keptComplex hc hb hA (S.erase j) (fun i => X (o i)) (fun i => hX (o i)) C hC)) := by
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_keptComplex_erase hc S hj' c hb hf' (out := false) h' hA
    (fun i => X (o i)) (fun i => hX (o i)) C hC
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_keptComplex_erase hc (S.erase j')
    (Finset.mem_erase.2 ⟨hne, hj⟩) c hb hf (out := true) h hA _
    (boundedAbove_update c (fun i => hX (o i)) (boundedAbove_attach hc false (p + 2) (hX (o c)) hC))
    C hC
  obtain ⟨e₃⟩ := nonempty_homotopyEquiv_keptComplex_erase hc (S.erase j)
    (Finset.mem_erase.2 ⟨hne.symm, hj'⟩) c hb hf' (out := false) h' hA
    (fun i => X (o i)) (fun i => hX (o i)) C hC
  have absorb : ∀ Z (hZ : boundedAbove Z), Z = attach hc false (p + 2) (X (o c)) (hX (o c)) C hC →
      Nonempty (HomotopyEquiv (attach hc true p Z hZ C hC) Z) := by
    rintro Z hZ rfl
    exact hs p (o c)
  rw [Finset.erase_right_comm] at e₂
  obtain ⟨e₄⟩ := nonempty_homotopyEquiv_keptComplex hc hb hA ((S.erase j).erase j')
    (boundedAbove_update c (boundedAbove_update c (fun i => hX (o i))
      (boundedAbove_attach hc false (p + 2) (hX (o c)) hC)) (boundedAbove_attach hc true p _ hC))
    (boundedAbove_update c (fun i => hX (o i))
      (boundedAbove_attach hc false (p + 2) (hX (o c)) hC)) hC fun i => by
    by_cases hi : i = c
    · subst hi
      rw [Function.update_self]
      exact absorb _ _ (Function.update_self _ _ _)
    · rw [Function.update_of_ne hi]
      exact ⟨HomotopyEquiv.refl _⟩
  exact ⟨e₁.trans (e₂.trans (e₄.trans e₃.symm))⟩

include hs in
/-- **One box on each strand is enough**: a box may be left out when following the strands back
leads to a kept one. -/
theorem nonempty_homotopyEquiv_keptComplex_univ [Fintype κ] (prev : κ → κ) {S₀ : Finset κ}
    (h : ∀ j, ∃ n, prev^[n] j ∈ S₀) (hprev : ∀ j ∉ S₀, ∃ f f' c p, b j = some f ∧
      b (prev j) = some f' ∧ f 0 = Sum.inr ⟨c, p⟩ ∧ A.pair (f' 0) = Sum.inr ⟨c, (p + 2 : Fin 4)⟩) :
    Nonempty (HomotopyEquiv
      (keptComplex hc hb hA Finset.univ (fun i => X (o i)) (fun i => hX (o i)) C hC)
      (keptComplex hc hb hA S₀ (fun i => X (o i)) (fun i => hX (o i)) C hC)) := by
  refine of_forall_erase prev h (P := fun S => Nonempty (HomotopyEquiv
    (keptComplex hc hb hA S (fun i => X (o i)) (fun i => hX (o i)) C hC)
    (keptComplex hc hb hA S₀ (fun i => X (o i)) (fun i => hX (o i)) C hC)))
    ⟨HomotopyEquiv.refl _⟩ fun S j hj hj₀ hj' hne ⟨e⟩ => ?_
  obtain ⟨f, f', c, p, hf, hf', hc, hc'⟩ := hprev j hj₀
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_keptComplex_next _ hb hA hs o hj hj' hne hf hf' hc hc'
  exact ⟨e'.trans e⟩

end Chain

end

end ColouredLink

end FurtherTheory
