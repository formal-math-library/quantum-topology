/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.EnvelopingAlgebra.Trace
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.BarConstruction
import Canon.Lemmas.InfinityCat.HochschildTrace.SelfPair

/-!
# The circles of the trace and the two-sided bar construction

The trace of an associative algebra `T` is defined by the values of `T` at circles with `2 n + 2`
cells.  The circle is the double of the family `(M, A, …, A, N)` with `n` copies of an algebra, and
folding it puts the two points of every member together.  So the diagram of the trace is the
two-sided bar construction of the right and the left module `T` over `T ⊗ T^op`.

## Main results

* `InfinityCat.TraceDouble.fibre_circleCell`
* `InfinityCat.IsSelfPair.exists_folding`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherTheory ComparisonTheorems.IntervalAlgebra ComparisonTheorems.IntervalModules AssocRL AssocRL.Operators
  SimplexCategory.Circle HigherCat

noncomputable section

namespace InfinityCat

namespace TraceDouble

/-- The elements below the image of `x` are those with a value below `x`. -/
theorem lt_map'_iff {m n : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (x : Fin (m + 2)) (y : Fin (n + 1)) :
    (y : ℕ) < SimplexCategory.II.map' f x ↔ (f y : ℕ) < x := by
  obtain ⟨z, hz⟩ | hz := Fin.eq_castSucc_or_eq_last (SimplexCategory.II.map' f x)
  · obtain ⟨h₁, h₂⟩ := (SimplexCategory.II.map'_eq_castSucc_iff f x z).1 hz
    rw [hz, Fin.val_castSucc]
    refine ⟨fun h => h₂ y h, fun h => lt_of_not_ge fun h' => ?_⟩
    exact (h₁.trans (Fin.castSucc_le_castSucc_iff.2 (f.monotone (Fin.le_def.2 h')))).not_gt h
  · rw [hz, Fin.val_last]
    exact iff_of_true y.2 ((SimplexCategory.II.map'_eq_last_iff f x).1 hz y)

/-- The number of elements of the double of an interval with a value below a point. -/
theorem card_eq {v : ℕ → ℕ} {a b i w c N : ℕ} {s : Bool} (hv : ∀ j, v j ≤ a) (hi : i ≤ a + 1)
    (hs : s = true → 0 < i ∧ i < a + 1) (hw : w ≤ b + 1) (hvw : ∀ j ≤ b, j < w ↔ v j < i)
    (hN : N ≤ 2 * b + 2) (hc : c = if s then 2 * a + 2 - i else i)
    (hvN : ∀ x ≤ 2 * b + 1, (if x ≤ b then v x else 2 * a + 1 - v (2 * b + 1 - x)) < c ↔ x < N) :
    N = if s then 2 * b + 2 - w else w := by
  cases s
  · obtain rfl : c = i := hc
    change N = w
    refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
    · have h₁ := (hvN w (by omega)).2 h
      split_ifs at h₁ with h₂
      · exact lt_irrefl w ((hvw w h₂).2 h₁)
      · have := hv (2 * b + 1 - w)
        omega
    · have h₁ := hvN N (by omega)
      rw [if_pos (by omega)] at h₁
      exact lt_irrefl N (h₁.1 ((hvw N (by omega)).1 h))
  · obtain rfl : c = 2 * a + 2 - i := hc
    obtain ⟨h₀, h₀'⟩ := hs rfl
    change N = 2 * b + 2 - w
    refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
    · have h₁ := (hvN (2 * b + 2 - w) (by omega)).2 h
      have h₂ := (hvw (w - 1) (by omega)).1 (by omega)
      rw [if_neg (by omega), show 2 * b + 1 - (2 * b + 2 - w) = w - 1 by omega] at h₁
      omega
    · have h₁ := hvN N (by omega)
      have h₂ := hvN b (by omega)
      have := hv b
      rw [if_pos le_rfl] at h₂
      rw [if_neg (by omega)] at h₁
      have h₃ := hvw (2 * b + 1 - N) (by omega)
      have := hv (2 * b + 1 - N)
      omega

theorem barColour_eq_M_iff {n : ℕ} {i : Fin (n + 2)} :
    barColour i = .M ↔ 0 < (i : ℕ) ∧ (i : ℕ) < n + 1 := by
  rw [barColour]
  split_ifs with h h'
  · exact iff_of_false (by decide) fun h' => h'.1.ne (congrArg Fin.val h).symm
  · exact iff_of_false (by decide) fun h => h.2.ne (congrArg Fin.val h')
  · exact iff_of_true rfl ⟨Fin.pos_iff_ne_zero.2 h, lt_of_le_of_ne i.is_le fun e => h' (Fin.ext e)⟩

/-- The points of the double of `(M, A, …, A, N)` are the cells of the circle made from the double
of `[n]`. -/
def circleCell {n : ℕ} (p : Point (of.{u} (barColour (a := n)))) : Fin (2 * n + 1 + 1) :=
  ⟨if p.back then 2 * n + 2 - p.member else p.member, by
    have := p.member.is_le
    have := fun h => barColour_eq_M_iff.1 (p.colour_eq h)
    split_ifs with h
    · have := this h
      omega
    · omega⟩

theorem circleCell_bijective (n : ℕ) : Function.Bijective (circleCell.{u} (n := n)) := by
  refine ⟨fun p p' h => ?_, fun i => ?_⟩
  · have h : (if p.back then 2 * n + 2 - (p.member : ℕ) else p.member) =
      if p'.back then 2 * n + 2 - (p'.member : ℕ) else p'.member := congrArg Fin.val h
    have h₁ := p.member.is_le
    have h₁' := p'.member.is_le
    have h₂ := fun h => barColour_eq_M_iff.1 (p.colour_eq h)
    have h₂' := fun h => barColour_eq_M_iff.1 (p'.colour_eq h)
    refine Point.ext (Fin.ext ?_) ?_
    all_goals cases hb : p.back <;> cases hb' : p'.back <;> simp [hb, hb'] at h h₂ h₂' ⊢ <;> omega
  · by_cases h : (i : ℕ) ≤ n + 1
    · exact ⟨⟨(⟨i, by omega⟩ : Fin (n + 2)), false, nofun⟩, rfl⟩
    · refine ⟨⟨(⟨2 * n + 2 - i, by omega⟩ : Fin (n + 2)), true, fun _ => barColour_eq_M_iff.2
        ⟨?_, ?_⟩⟩, Fin.ext ?_⟩
      · change 0 < 2 * n + 2 - (i : ℕ)
        omega
      · change 2 * n + 2 - (i : ℕ) < n + 1
        omega
      · change 2 * n + 2 - (2 * n + 2 - (i : ℕ)) = i
        omega

variable {a b : SimplexCategory}

/-- The morphism of the families `(M, A, …, A, N)` of a map of intervals. -/
abbrev barHom (g : b ⟶ a) :
    of.{u} (barColour (a := a.len)) ⟶ of.{u} (barColour (a := b.len)) :=
  ⟨_, isHom_bar g.toOrderHom⟩

/-- A cell of the circle goes to the cell that its point becomes a factor of. -/
theorem cutIndex_circleCell (g : b ⟶ a) {p : Point (of.{u} (barColour (a := a.len)))}
    {r : Point (of.{u} (barColour (a := b.len)))} (h : value (barHom g) p = some r) :
    cutIndex (DeltaN.doubleMap g).toOrderHom (circleCell p) = circleCell r := by
  obtain ⟨h₁, h₂⟩ := value_eq_some_iff.1 h
  have h₁ : SimplexCategory.II.map' g.toOrderHom p.member = r.member := Option.some_inj.1 h₁
  have hN := card_eq (v := DeltaN.valFn g) (a := a.len) (b := b.len) (i := p.member)
    (w := r.member) (c := circleCell p)
    (N := (Finset.univ.filter fun i => (DeltaN.doubleMap g).toOrderHom i < circleCell p).card)
    (s := p.back) (DeltaN.valFn_le g) p.member.is_le
    (fun h => barColour_eq_M_iff.1 (p.colour_eq h)) r.member.is_le (fun j hj => ?_) ?_ rfl
    fun x hx => ?_
  · have hc := val_cutIndex (DeltaN.doubleMap g).toOrderHom (circleCell p)
    rw [hN] at hc
    have hr : (circleCell r : ℕ) = if r.back then 2 * b.len + 2 - r.member else r.member := rfl
    refine Fin.ext ?_
    rw [hr, ← h₂]
    have hM : (of.{u} (barColour (a := b.len))).colour r.member = .M ↔ _ :=
      barColour_eq_M_iff (n := b.len)
    have := r.member.is_le
    cases hb : p.back
    · rw [hb] at hc
      simp only [Bool.false_eq_true, if_false, Bool.false_and] at hc ⊢
      omega
    · rw [hb] at hc
      simp only [if_true, Bool.true_and, decide_eq_true_eq, hM] at hc ⊢
      split_ifs <;> omega
  · rw [← h₁]
    exact (lt_map'_iff g.toOrderHom p.member ⟨j, Nat.lt_succ_of_le hj⟩).trans
      (iff_of_eq (congrArg (· < (p.member : ℕ)) (DeltaN.valFn_eq g ⟨j, Nat.lt_succ_of_le hj⟩).symm))
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
  · exact (iff_of_eq (congrArg (· < (circleCell p : ℕ)) (DeltaN.doubleMap_val g
      ⟨x, Nat.lt_succ_of_le hx⟩).symm)).trans
        (lt_iff_val_lt_card (DeltaN.doubleMap g).toOrderHom (circleCell p) _)

theorem circleCell_of_forward {n : ℕ} {p : Point (of.{u} (barColour (a := n)))}
    (h : p.back = false) : (circleCell p : ℕ) = p.member :=
  if_neg (h ▸ Bool.false_ne_true)

theorem circleCell_of_backward {n : ℕ} {p : Point (of.{u} (barColour (a := n)))}
    (h : p.back = true) : (circleCell p : ℕ) = 2 * n + 2 - p.member :=
  if_pos h

/-- The cells on one side of a vertex come in their order. -/
theorem pairwise_before {n s : ℕ} {L : List (Fin n)} (h : L.Pairwise (· < ·))
    (hs : (∀ c ∈ L, (c : ℕ) ≤ s) ∨ ∀ c ∈ L, s < c) :
    L.Pairwise fun c c' : Fin n => Before s c c' :=
  h.imp_of_mem fun {c c'} hc hc' h => .inr ⟨h, fun h' => by
    rcases hs with hs | hs
    · exact absurd h' (hs c' hc').not_gt
    · exact hs c hc⟩

/-- The factors of a point of the double come in the order of the cells on the circle. -/
theorem pairwise_factors_barHom (g : b ⟶ a) (r : Point (of.{u} (barColour (a := b.len)))) :
    ((factors (barHom g) r).map circleCell).Pairwise fun c c' : Fin (2 * a.len + 1 + 1) =>
      Before ((DeltaN.doubleMap g).toOrderHom (Fin.last (2 * b.len + 1))) c c' := by
  have h : (Hom.fibre (barHom.{u} g) r.member).Pairwise (· < ·) := pairwise_sortedFibre _ r.member
  have hf : ((forwards (Hom.fibre (barHom.{u} g) r.member)).map circleCell).Pairwise (· < ·) :=
    pairwise_forwards (fun hp hp' h => by
      rw [Fin.lt_def, circleCell_of_forward hp, circleCell_of_forward hp']
      exact h) h
  have hb : ((backwards (Hom.fibre (barHom.{u} g) r.member)).map circleCell).Pairwise (· < ·) :=
    pairwise_backwards (fun {p p'} hp hp' h => by
      have h₁ := barColour_eq_M_iff.1 (p.colour_eq hp)
      have h : (p'.member : ℕ) < p.member := h
      rw [Fin.lt_def, circleCell_of_backward hp, circleCell_of_backward hp']
      omega) h
  have hs : ((DeltaN.doubleMap g).toOrderHom (Fin.last (2 * b.len + 1)) : ℕ) =
      2 * a.len + 1 - DeltaN.valFn g 0 := by
    rw [DeltaN.doubleMap_val, Fin.val_last, if_neg (by omega), Nat.sub_self]
  have h₀ := DeltaN.valFn_le g 0
  have hw {i} (hi : i ∈ Hom.fibre (barHom.{u} g) r.member) :
      0 < (r.member : ℕ) ↔ DeltaN.valFn g 0 < (i : ℕ) := by
    rw [← (mem_sortedFibre.1 hi : SimplexCategory.II.map' g.toOrderHom i = r.member)]
    exact (lt_map'_iff g.toOrderHom i 0).trans
      (iff_of_eq (congrArg (· < (i : ℕ)) (DeltaN.valFn_eq g 0).symm))
  have hfs : ∀ c ∈ (forwards (Hom.fibre (barHom.{u} g) r.member)).map circleCell,
      (c : ℕ) ≤ (DeltaN.doubleMap g).toOrderHom (Fin.last (2 * b.len + 1)) := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    have := p.member.is_le
    rw [circleCell_of_forward (mem_forwards.1 hp).2, hs]
    omega
  have hbs : ∀ c ∈ (backwards (Hom.fibre (barHom.{u} g) r.member)).map circleCell,
      0 < (r.member : ℕ) ↔
        (c : ℕ) ≤ (DeltaN.doubleMap g).toOrderHom (Fin.last (2 * b.len + 1)) := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hp, hp'⟩ := mem_backwards.1 hp
    have := barColour_eq_M_iff.1 (p.colour_eq hp')
    rw [circleCell_of_backward hp', hs, hw hp]
    omega
  rw [factors]
  split_ifs with h₁ h₂ h₃
  · exact pairwise_before hb (.inl fun c hc => (hbs c hc).1 (barColour_eq_M_iff.1 h₁).1)
  · exact pairwise_before hf (.inl hfs)
  · have h₀ : ¬ 0 < (r.member : ℕ) := fun h' => by
      change (if r.member = 0 then Colour.L else _) = _ at h₃
      rw [if_neg (Fin.pos_iff_ne_zero.1 h')] at h₃
      split_ifs at h₃
    rw [List.map_append, List.pairwise_append]
    have hbs := fun c hc => lt_of_not_ge (mt (hbs c hc).2 h₀)
    exact ⟨pairwise_before hb (.inr hbs), pairwise_before hf (.inl hfs),
      fun c hc c' hc' => .inl ⟨hbs c hc, hfs c' hc'⟩⟩
  · have h₀ : 0 < (r.member : ℕ) := Fin.pos_iff_ne_zero.2 fun h' => h₃ (if_pos h')
    rw [List.map_append]
    refine pairwise_before (List.pairwise_append.2 ⟨hf, hb, fun c hc c' hc' => ?_⟩) (.inl ?_)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hc'
      have h₁ := (mem_backwards.1 hp').2
      have := barColour_eq_M_iff.1 (p'.colour_eq h₁)
      have := p.member.is_le
      rw [Fin.lt_def, circleCell_of_forward (mem_forwards.1 hp).2, circleCell_of_backward h₁]
      omega
    · exact fun c hc => (List.mem_append.1 hc).elim (hfs c) fun hc => (hbs c hc).1 h₀

/-- The double of the family `(M, A, …, A, N)` is the circle made from the double of the
interval. -/
theorem fibre_circleCell (g : b ⟶ a) (r : Point (of.{u} (barColour (a := b.len)))) :
    (SimplexCategory.Circle.map (DeltaN.doubleMap g).toOrderHom).fibre (circleCell r) =
      (factors (barHom g) r).map circleCell := by
  refine List.Perm.eq_of_pairwise (fun c c' _ _ h h' => absurd h' (not_before_of_before h))
    ((pairwise_cellsFrom _).filter _) (pairwise_factors_barHom g r) ((List.perm_ext_iff_of_nodup
      (Ass.Hom.nodup _ _) ((nodup_factors _ _).map (circleCell_bijective _).1)).2 fun c => ?_)
  obtain ⟨p, rfl⟩ := (circleCell_bijective.{u} a.len).2 c
  rw [List.mem_map_of_injective (circleCell_bijective _).1, mem_factors]
  refine (Ass.Hom.mem_fibre _ _ _).trans (Option.some_inj.trans ⟨fun h => ?_,
    cutIndex_circleCell g⟩)
  obtain ⟨r', hr'⟩ : ∃ r', value (barHom g) p = some r' := ⟨_, rfl⟩
  rw [hr', (circleCell_bijective _).1 ((cutIndex_circleCell g hr').symm.trans h)]

/-- The points of the double of `(M, A, …, A, N)` are numbered by the cells of the circle. -/
def circleEquiv (X : (DeltaN.{u} 1)ᵒᵖ) : Point ((toSmallSimplex ⋙ barFunctor).obj X) ≃
    Fin (2 * (X.unop.shape 0).len + 1 + 1) :=
  Equiv.ofBijective circleCell (circleCell_bijective _)

theorem fibre_circleEquiv {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y)
    (r : Point ((toSmallSimplex ⋙ barFunctor).obj Y)) :
    Ass.Hom.fibre (DeltaN.doubleCircle.map f) (circleEquiv Y r) =
      (factors ((toSmallSimplex ⋙ barFunctor).map f) r).map (circleEquiv X) :=
  fibre_circleCell (f.unop 0) r

/-- The circles are the doubles of the families `(M, A, …, A, N)`. -/
def circleDouble : DeltaN.doubleCircle.{u} ⟶ (toSmallSimplex ⋙ barFunctor) ⋙ functor :=
  toDouble circleEquiv fibre_circleEquiv

/-- The members of the families `(M, A, …, A, N)` are the cells of the intervals `[n + 2]`. -/
theorem cutMap_barMap (g : b ⟶ a) (i : Fin (a.len + 2)) :
    SimplexCategory.cutMap (DeltaN.barMap g).toOrderHom i =
      some (SimplexCategory.II.map' g.toOrderHom i) := by
  have h (j : ℕ) (hj : j ≤ b.len) : j < SimplexCategory.II.map' g.toOrderHom i ↔
      DeltaN.valFn g j < i :=
    (lt_map'_iff g.toOrderHom i ⟨j, Nat.lt_succ_of_le hj⟩).trans
      (iff_of_eq (congrArg (· < (i : ℕ)) (DeltaN.valFn_eq g ⟨j, Nat.lt_succ_of_le hj⟩).symm))
  have hw := (SimplexCategory.II.map' g.toOrderHom i).is_le
  refine (AssociativeCut.cutMap_eq_some_iff _ _ _).2 ?_
  rw [Fin.le_def, Fin.le_def, DeltaN.barMap_val, DeltaN.barMap_val]
  generalize SimplexCategory.II.map' g.toOrderHom i = w at *
  rw [Fin.val_castSucc, Fin.val_castSucc, Fin.val_succ, Fin.val_succ]
  have h₁ (h' : ¬ (w : ℕ) = 0) := (h (w - 1) (by omega)).1 (by omega)
  have h₂ (h' : (w : ℕ) ≤ b.len) := not_lt.1 fun h'' => lt_irrefl _ ((h w h').2 h'')
  have := i.is_le
  rw [Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero _)]
  constructor
  · split_ifs with h₀
    · exact Nat.zero_le _
    · exact h₁ h₀
  · split_ifs with h₀
    · exact Nat.succ_le_succ (h₂ (Nat.le_of_succ_le_succ h₀))
    · omega

theorem barFunctor_comp_forget : (toSmallSimplex.{u} ⋙ barFunctor) ⋙ forget =
    (DeltaN.bar.{u} ⋙ (DeltaN.cellular DeltaN.two).ι ⋙ Over.forget _).op ⋙ DeltaN.cut 1 := by
  rw [AssociativeCut.cut_eq]
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq (funext fun i => ?_)
  exact (cutMap_barMap (f.unop 0) i).symm

/-- Folding a circle puts the two points of a member together. -/
theorem foldCell_circleCell {n : ℕ} (p : Point (of.{u} (barColour (a := n)))) :
    DeltaN.foldCell n (circleCell p) = p.member := by
  refine Fin.ext ?_
  change min (circleCell p : ℕ) (2 * n + 2 - circleCell p) = p.member
  have := p.member.is_le
  cases h : p.back
  · rw [circleCell_of_forward h]
    omega
  · have := barColour_eq_M_iff.1 (p.colour_eq h)
    rw [circleCell_of_backward h]
    omega

/-- Putting the two points of a member together is the folding of the circles. -/
theorem nerveHomotopy_circleDouble_folding :
    nerveHomotopy (Functor.whiskerRight circleDouble AssociativeCut.forgetOrders.{u} ≫
      Functor.whiskerLeft (toSmallSimplex ⋙ barFunctor) folding) =
        nerveHomotopy DeltaN.circleFolding := by
  have hN (X : DeltaN.{u} 1) : (X.shape 0).len + 2 =
      DeltaN.numCells fun _ : Fin 1 => ⦋(X.shape 0).len + 2⦌ :=
    (Fin.prod_univ_one fun _ : Fin 1 => (X.shape 0).len + 2).symm
  refine nerveHomotopy_congr rfl barFunctor_comp_forget fun X => MirroredPair.heq_of_values.{u} rfl
    (hN X.unop) fun i j => ?_
  obtain ⟨p, rfl⟩ := (circleEquiv X).surjective i
  have hp : (p.member : ℕ) = DeltaN.cellEquiv (fun _ : Fin 1 => ⦋(X.unop.shape 0).len + 2⦌)
      fun _ => DeltaN.foldCell (X.unop.shape 0).len (circleCell p) :=
    Eq.symm (Eq.trans (DeltaN.cellEquiv_one _ _)
      (congrArg (Fin.val (n := (X.unop.shape 0).len + 2)) (foldCell_circleCell p)))
  exact (Eq.congr_left (toDouble_folding fibre_circleEquiv X p)).trans
    ⟨fun h => congrArg some (Fin.ext (hp.symm.trans
        (congrArg Fin.val (Option.some_injective _ h)))),
      fun h => congrArg some (Fin.ext (hp.trans (congrArg Fin.val (Option.some_injective _ h))))⟩

end TraceDouble

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {T : assNerve.{u} ⟶ V} {E : assocRL.{u}.1 ⟶ V}

/-- **The diagram of the trace is the two-sided bar construction**: folding the circles carries the
values of `T` to the families `(T, T ⊗ T^op, …, T ⊗ T^op, T)` of the pair of modules. -/
theorem IsSelfPair.exists_folding [hq : IsSymmetricMonoidal q]
    (hT : IsOperadMap AssociativeCut.forgetMap q T) (h : IsSelfPair q T E) :
    ∃ k : nerve (DeltaN.{u} 1)ᵒᵖ ⊗ Δ[1] ⟶ V, k ≫ q = nerveHomotopy DeltaN.circleFolding ∧
      ι₀ ≫ k = doubleCircleMap ≫ T ∧ ι₁ ≫ k = simplexMap ≫ barFamilies ≫ E ∧
        ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ k)) := by
  obtain ⟨k, hkq, hk⟩ := (MirroredPair.isTransport_homotopy TraceDouble.circleDouble hT
    (TraceDouble.exists_fibre_toDouble TraceDouble.fibre_circleEquiv)).trans
      hq.isCoCartesianFibration.1 (h.restrict (toSmallSimplex ⋙ barFunctor))
  exact ⟨k, hkq.trans TraceDouble.nerveHomotopy_circleDouble_folding, hk⟩

end InfinityCat
