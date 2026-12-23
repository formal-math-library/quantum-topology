/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.Operad
import Canon.Lemmas.InfinityCat.HochschildTrace.SelfPair

/-!
# The left module of an algebra over its enveloping algebra

The algebra `T ⊗ T^op` with its left module `T` has the families `(A, …, A, N)` with `n` copies of
the algebra.  The double of such a family is the double of the interval `[n]`, so the left module is
`T` as a bimodule over itself.

## Main definitions and results

* `InfinityCat.TraceDouble.leftFamilies`: the families `(A, …, A, N)`.
* `InfinityCat.IsSelfPair.exists_isRegularBimodule`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherTheory ComparisonTheorems.IntervalAlgebra AssocRL AssocRL.Operators

noncomputable section

namespace InfinityCat

namespace TraceDouble

/-- The colours of the family `(A, …, A, N)` with `n` copies of the algebra `A`. -/
def leftColour {n : ℕ} (i : Fin (n + 1)) : Colour :=
  if i = Fin.last n then .R else .M

variable {a b : SimplexCategory}

/-- The cells under a map of intervals with a marked vertex added. -/
theorem mem_under_addTop {g : b ⟶ a} {x : Fin (a.len + 1)} {y : Fin (b.len + 1)} :
    x ∈ MirroredPair.under (SimplexCategory.addTop.map g) y ↔
      DeltaN.valFn g y ≤ x ∧ (x : ℕ) + 1 ≤ if (y : ℕ) + 1 ≤ b.len then DeltaN.valFn g (y + 1)
        else a.len + 1 := by
  refine MirroredPair.mem_under.trans ((AssociativeCut.cutMap_eq_some_iff _ _ _).trans ?_)
  refine and_congr (iff_of_eq (congrArg (· ≤ (x : ℕ)) ((DeltaN.addTop_map_val g
    (y.castSucc : Fin (b.len + 1 + 1))).trans (if_pos y.is_le))))
    (iff_of_eq (congrArg ((x : ℕ) + 1 ≤ ·) (DeltaN.addTop_map_val g
      (y.succ : Fin (b.len + 1 + 1)))))

/-- The cells under the double of a map of intervals. -/
theorem mem_under_doubleMap {g : b ⟶ a} {x : Fin (2 * a.len + 1)} {y : Fin (2 * b.len + 1)} :
    x ∈ MirroredPair.under (DeltaN.doubleMap g) y ↔
      (if (y : ℕ) ≤ b.len then DeltaN.valFn g y
          else 2 * a.len + 1 - DeltaN.valFn g (2 * b.len + 1 - y)) ≤ x ∧
        (x : ℕ) + 1 ≤ if (y : ℕ) + 1 ≤ b.len then DeltaN.valFn g (y + 1)
          else 2 * a.len + 1 - DeltaN.valFn g (2 * b.len + 1 - (y + 1)) := by
  refine MirroredPair.mem_under.trans ((AssociativeCut.cutMap_eq_some_iff _ _ _).trans ?_)
  refine and_congr (iff_of_eq (congrArg (· ≤ (x : ℕ)) (DeltaN.doubleMap_val g
    (y.castSucc : Fin (2 * b.len + 1 + 1)))))
    (iff_of_eq (congrArg ((x : ℕ) + 1 ≤ ·) (DeltaN.doubleMap_val g
      (y.succ : Fin (2 * b.len + 1 + 1)))))

/-- The greatest number in an increasing list stands last. -/
theorem getLast?_eq_some_last {n : ℕ} {L : List (Fin (n + 1))} (hL : L.Pairwise (· < ·))
    (h : Fin.last n ∈ L) : L.getLast? = some (Fin.last n) := by
  rcases L.eq_nil_or_concat' with rfl | ⟨L, i, rfl⟩
  · exact absurd h List.not_mem_nil
  · rw [List.getLast?_concat]
    rcases List.mem_append.1 h with h | h
    · exact absurd ((List.pairwise_append.1 hL).2.2 _ h i (List.mem_singleton_self i))
        (Fin.le_last i).not_gt
    · exact congrArg some (List.mem_singleton.1 h).symm

/-- Products of neighbours are multimorphisms of `AssocRL`. -/
theorem isHom_left (g : b ⟶ a) :
    IsHom (of.{u} (leftColour (n := a.len))) (of.{u} (leftColour (n := b.len)))
      (SimplexCategory.cutMap (SimplexCategory.addTop.map g).toOrderHom,
        MirroredPair.under (SimplexCategory.addTop.map g)) := fun j =>
  ⟨(MirroredPair.pairwise_under _ j).imp ne_of_lt, fun i => MirroredPair.mem_under, fun i hi => by
    by_cases h : i = Fin.last a.len
    · subst h
      have hj : j = Fin.last b.len := by
        have h := (mem_under_addTop.1 hi).2
        have := DeltaN.valFn_le g (j + 1)
        have := j.is_le
        rw [Fin.val_last] at h
        refine Fin.ext ?_
        rw [Fin.val_last]
        split_ifs at h <;> omega
      exact ⟨.inr ((if_pos rfl).trans (if_pos hj).symm),
        fun h => absurd ((if_pos rfl).symm.trans h) (by decide),
        fun _ => getLast?_eq_some_last (MirroredPair.pairwise_under _ j) hi⟩
    · exact ⟨.inl (if_neg h), fun h' => absurd ((if_neg h).symm.trans h') (by decide),
        fun h' => absurd ((if_neg h).symm.trans h') (by decide)⟩⟩

/-- The families `(A, …, A, N)` with `n` copies of the algebra `A`. -/
def leftFamilies : (DeltaN.{u} 1)ᵒᵖ ⥤ Operators.{u} where
  obj X := of (leftColour (n := (X.unop.shape 0).len))
  map f := ⟨_, isHom_left (f.unop 0)⟩
  map_id X := hom_ext_fibre (congrArg Ass.Hom.fibre
    ((DeltaN.addMarked.op ⋙ MirroredPair.cells).map_id X))
  map_comp f g := hom_ext_fibre (congrArg Ass.Hom.fibre
    ((DeltaN.addMarked.op ⋙ MirroredPair.cells).map_comp f g))

theorem leftFamilies_comp_forget :
    leftFamilies.{u} ⋙ forget = DeltaN.addMarked.op ⋙ DeltaN.cut 1 := by
  rw [AssociativeCut.cut_eq]
  rfl

/-- A member with a backward point is not the marked one. -/
theorem member_lt {n : ℕ} {p : Point (of.{u} (leftColour (n := n)))} (h : p.back = true) :
    (p.member : ℕ) < n :=
  lt_of_le_of_ne p.member.is_le fun h' => absurd ((if_pos (Fin.ext h')).symm.trans (p.colour_eq h))
    (by decide)

/-- The points of the double of `(A, …, A, N)` are the cells of the double of `[n]`. -/
def leftCell {n : ℕ} (p : Point (of.{u} (leftColour (n := n)))) : Fin (2 * n + 1) :=
  ⟨if p.back then 2 * n - p.member else p.member, by
    have := p.member.is_le
    split_ifs <;> omega⟩

theorem leftCell_bijective (n : ℕ) : Function.Bijective (leftCell.{u} (n := n)) := by
  refine ⟨fun p p' h => ?_, fun i => ?_⟩
  · have h : (if p.back then 2 * n - (p.member : ℕ) else p.member) =
      if p'.back then 2 * n - (p'.member : ℕ) else p'.member := congrArg Fin.val h
    have h₁ := p.member.is_le
    have h₁' := p'.member.is_le
    have h₂ := member_lt (p := p)
    have h₂' := member_lt (p := p')
    refine Point.ext (Fin.ext ?_) ?_
    all_goals cases hb : p.back <;> cases hb' : p'.back <;> simp [hb, hb'] at h h₂ h₂' ⊢ <;> omega
  · by_cases h : (i : ℕ) ≤ n
    · exact ⟨⟨(⟨i, by omega⟩ : Fin (n + 1)), false, nofun⟩, rfl⟩
    · refine ⟨⟨(⟨2 * n - i, by omega⟩ : Fin (n + 1)), true, fun _ => if_neg fun h' => ?_⟩,
        Fin.ext ?_⟩
      · have := congrArg Fin.val h'
        rw [Fin.val_last] at this
        change 2 * n - (i : ℕ) = n at this
        omega
      · change 2 * n - (2 * n - (i : ℕ)) = i
        omega

/-- The morphism of the families of a map of intervals. -/
abbrev leftHom (g : b ⟶ a) :
    of.{u} (leftColour (n := a.len)) ⟶ of.{u} (leftColour (n := b.len)) :=
  ⟨_, isHom_left g⟩

/-- The cells under a double, by the cells under the map. -/
theorem covers_iff {v : ℕ → ℕ} {a b x y c d : ℕ} {s t : Bool} (hv : ∀ i, v i ≤ a) (hx : x ≤ a)
    (hy : y ≤ b) (hs : s = true → x < a) (ht : t = true → y < b)
    (hc : c = if t then 2 * b - y else y) (hd : d = if s then 2 * a - x else x) :
    ((v y ≤ x ∧ x + 1 ≤ if y + 1 ≤ b then v (y + 1) else a + 1) ∧ (s && decide (y < b)) = t) ↔
      (if c ≤ b then v c else 2 * a + 1 - v (2 * b + 1 - c)) ≤ d ∧
        d + 1 ≤ if c + 1 ≤ b then v (c + 1) else 2 * a + 1 - v (2 * b + 1 - (c + 1)) := by
  have h₁ := hv y
  have h₂ := hv (y + 1)
  have h₃ := hv b
  cases t
  · obtain rfl : c = y := hc
    rw [if_pos hy]
    rcases hy.lt_or_eq with h | rfl
    · rw [if_pos (by omega), if_pos (by omega), decide_eq_true h]
      cases s <;> simp at hd hs ⊢ <;> omega
    · rw [if_neg (by omega), if_neg (by omega), decide_eq_false (by omega),
        show 2 * c + 1 - (c + 1) = c by omega]
      cases s <;> simp at hd hs ⊢ <;> omega
  · obtain rfl : c = 2 * b - y := hc
    have h := ht rfl
    rw [if_neg (by omega : ¬ 2 * b - y ≤ b), if_neg (by omega : ¬ 2 * b - y + 1 ≤ b),
      if_pos (by omega), decide_eq_true h, show 2 * b + 1 - (2 * b - y) = y + 1 by omega,
      show 2 * b + 1 - (2 * b - y + 1) = y by omega]
    cases s <;> simp at hd hs ⊢ <;> omega

/-- The cells under the double of a map are the factors of the double of the family. -/
theorem mem_factors_leftHom {g : b ⟶ a} {r : Point (of.{u} (leftColour (n := b.len)))}
    {p : Point (of.{u} (leftColour (n := a.len)))} :
    p ∈ factors (leftHom g) r ↔
      leftCell p ∈ MirroredPair.under (DeltaN.doubleMap g) (leftCell r) := by
  rw [mem_factors, value_eq_some_iff, ← Hom.mem_fibre]
  refine (and_congr_left' mem_under_addTop).trans (Iff.trans ?_ mem_under_doubleMap.symm)
  have hM : decide ((of.{u} (leftColour (n := b.len))).colour r.member = .M) =
      decide ((r.member : ℕ) < b.len) := by
    refine decide_eq_decide.2 ⟨fun h => lt_of_le_of_ne r.member.is_le fun h' => ?_,
      fun h => if_neg fun h' => absurd (congrArg Fin.val h') h.ne⟩
    exact absurd ((if_pos (Fin.ext h')).symm.trans h) (by decide)
  rw [hM]
  exact covers_iff (DeltaN.valFn_le g) p.member.is_le r.member.is_le member_lt member_lt rfl rfl

theorem leftCell_of_forward {n : ℕ} {p : Point (of.{u} (leftColour (n := n)))}
    (h : p.back = false) : (leftCell p : ℕ) = p.member :=
  if_neg (h ▸ Bool.false_ne_true)

theorem leftCell_of_backward {n : ℕ} {p : Point (of.{u} (leftColour (n := n)))}
    (h : p.back = true) : (leftCell p : ℕ) = 2 * n - p.member :=
  if_pos h

/-- The factors of a point of the double are listed in the order of the cells. -/
theorem pairwise_factors_leftHom (g : b ⟶ a) (r : Point (of.{u} (leftColour (n := b.len)))) :
    ((factors (leftHom g) r).map leftCell).Pairwise (· < ·) := by
  have h := MirroredPair.pairwise_under (SimplexCategory.addTop.map g) r.member
  have hf : ((forwards (Hom.fibre (leftHom.{u} g) r.member)).map leftCell).Pairwise (· < ·) :=
    pairwise_forwards (fun hp hp' h => by
      rw [Fin.lt_def, leftCell_of_forward hp, leftCell_of_forward hp']
      exact h) h
  have hb : ((backwards (Hom.fibre (leftHom.{u} g) r.member)).map leftCell).Pairwise (· < ·) :=
    pairwise_backwards (fun {p p'} hp hp' h => by
      have h₁ := member_lt hp
      have h : (p'.member : ℕ) < p.member := h
      rw [Fin.lt_def, leftCell_of_backward hp, leftCell_of_backward hp']
      omega) h
  rw [factors]
  split_ifs with h₁ h₂ h₃
  · exact hb
  · exact hf
  · change (if r.member = Fin.last _ then Colour.R else .M) = _ at h₃
    split_ifs at h₃
  · rw [List.map_append, List.pairwise_append]
    refine ⟨hf, hb, fun i hi i' hi' => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hi'
    have h₀ := (mem_backwards.1 hp').2
    have h₁ := member_lt h₀
    have := p.member.is_le
    rw [Fin.lt_def, leftCell_of_forward (mem_forwards.1 hp).2, leftCell_of_backward h₀]
    omega

/-- The double of the family `(A, …, A, N)` is the double of the interval. -/
theorem under_doubleMap_leftCell (g : b ⟶ a) (r : Point (of.{u} (leftColour (n := b.len)))) :
    MirroredPair.under (DeltaN.doubleMap g) (leftCell r) =
      (factors (leftHom g) r).map leftCell := by
  refine MirroredPair.eq_of_pairwise_lt (MirroredPair.pairwise_under _ _)
    (pairwise_factors_leftHom g r) fun i => ?_
  obtain ⟨p, rfl⟩ := (leftCell_bijective _).2 i
  rw [List.mem_map_of_injective (leftCell_bijective _).1, mem_factors_leftHom]

/-- The points of the double of a family are numbered by the cells of the double of the interval. -/
def leftEquiv (X : (DeltaN.{u} 1)ᵒᵖ) :
    Point (leftFamilies.obj X) ≃ Fin (2 * (X.unop.shape 0).len + 1) :=
  Equiv.ofBijective leftCell (leftCell_bijective _)

theorem fibre_leftEquiv {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) (r : Point (leftFamilies.obj Y)) :
    Ass.Hom.fibre ((DeltaN.double.op ⋙ MirroredPair.cells).map f) (leftEquiv Y r) =
      (factors (leftFamilies.map f) r).map (leftEquiv X) :=
  under_doubleMap_leftCell (f.unop 0) r

/-- The cells of the double of an interval are the points of the double of its family. -/
def leftDouble : DeltaN.double.{u}.op ⋙ MirroredPair.cells ⟶ leftFamilies ⋙ functor :=
  toDouble leftEquiv fibre_leftEquiv

/-- The pairing of the cells sends a cell to the smaller of it and its mirror image. -/
theorem pairing_eq_some_iff {X : (DeltaN.{u} 1)ᵒᵖ}
    {i : Fin (DeltaN.numCells (DeltaN.double.obj X.unop).shape)}
    {j : Fin (DeltaN.numCells (DeltaN.addMarked.obj X.unop).shape)} :
    DeltaN.pairing.app X i = some j ↔ min (i : ℕ) (2 * (X.unop.shape 0).len - i) = j := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv (DeltaN.double.obj X.unop).shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv (DeltaN.addMarked.obj X.unop).shape).surjective j
  rw [DeltaN.cellEquiv_one, DeltaN.cellEquiv_one]
  have h : DeltaN.pairing.app X (DeltaN.cellEquiv (DeltaN.double.obj X.unop).shape c) =
      some (DeltaN.cellEquiv (DeltaN.addMarked.obj X.unop).shape fun k =>
        DeltaN.pairCell (X.unop.shape k).len (c k)) :=
    congrArg (fun c' : DeltaN.Cell (DeltaN.double.obj X.unop).shape => some (DeltaN.cellEquiv
      (DeltaN.addMarked.obj X.unop).shape fun k => DeltaN.pairCell (X.unop.shape k).len (c' k)))
      (Equiv.symm_apply_apply _ c)
  refine (Eq.congr_left h).trans (Option.some_inj.trans ((Equiv.apply_eq_iff_eq _).trans
    ⟨fun h => congrArg (fun d : DeltaN.Cell (DeltaN.addMarked.obj X.unop).shape => (d 0 : ℕ)) h,
      fun h => funext fun k => ?_⟩))
  obtain rfl := Subsingleton.elim k 0
  exact Fin.ext h

/-- Putting the two points of a member together pairs the mirrored cells. -/
theorem nerveHomotopy_leftDouble_folding :
    nerveHomotopy (Functor.whiskerRight leftDouble AssociativeCut.forgetOrders.{u} ≫
      Functor.whiskerLeft leftFamilies folding) = nerveHomotopy DeltaN.pairing := by
  have hN (X : DeltaN.{u} 1) : (X.shape 0).len = DeltaN.numCells X.shape :=
    (Fin.prod_univ_one fun k => (X.shape k).len).symm
  refine nerveHomotopy_congr (congrArg (DeltaN.double.op ⋙ ·) AssociativeCut.cut_eq.symm)
    leftFamilies_comp_forget fun X => MirroredPair.heq_of_values.{u} (hN (DeltaN.double.obj X.unop))
      (hN (DeltaN.addMarked.obj X.unop)) fun i j => ?_
  obtain ⟨p, rfl⟩ := (leftCell_bijective.{u} (X.unop.shape 0).len).2 i
  refine Iff.trans ?_ pairing_eq_some_iff.symm
  refine (Eq.congr_left (toDouble_folding fibre_leftEquiv X p)).trans (Option.some_inj.trans
    (Fin.ext_iff.trans (Eq.congr_left ?_)))
  change (p.member : ℕ) = min (leftCell p : ℕ) (2 * (X.unop.shape 0).len - leftCell p)
  have := p.member.is_le
  cases h : p.back
  · rw [leftCell_of_forward h]
    omega
  · have := member_lt h
    rw [leftCell_of_backward h]
    omega

end TraceDouble

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {T : assNerve.{u} ⟶ V} {E : assocRL.{u}.1 ⟶ V}

/-- The start of the family of arrows that a left module is. -/
theorem source_eq_start
    {M : NDelta.{u} 1 ⟶ (selfTensored (pullback.snd q (NDelta.cut.{u} 1)) : SSet.{u})}
    {G : NDelta.{u} 1 ⊗ Δ[1] ⟶ V}
    (h : MonoidalClosed.uncurry (M ≫ Subcomplex.ι _) ≫ pullback.fst q (NDelta.cut.{u} 1) =
      lift (snd _ _) (fst _ _) ≫ G) :
    M ≫ selfTensored.source _ ≫ pullback.fst q (NDelta.cut.{u} 1) = ι₀ ≫ G := by
  have h' := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ·) h
  rw [← Category.assoc, lift_const_uncurry, ← Category.assoc, comp_lift, lift_snd, lift_fst,
    Category.assoc, Category.assoc] at h'
  rw [selfTensored.source, Category.assoc]
  exact h'

/-- **The left module is the algebra as a bimodule over itself.** -/
theorem IsSelfPair.exists_isRegularBimodule [hq : IsSymmetricMonoidal q]
    (hT : IsOperadMap AssociativeCut.forgetMap q T) (h : IsSelfPair q T E)
    (B : {B : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) B})
    (hB : B.1 ≫ pullback.fst q (NDelta.cut.{u} 1) = AssociativeCut.simplexMap ≫ cutNerve ≫ T) :
    ∃ N, IsRegularBimodule q B N ∧
      N.1 ≫ selfTensored.source _ ≫ pullback.fst q (NDelta.cut.{u} 1) =
        nerveMap TraceDouble.leftFamilies ≫ E := by
  obtain ⟨G₁, hG₁q, hG₁, hG₁', hc₁⟩ := (MirroredPair.isTransport_homotopy TraceDouble.leftDouble hT
    (TraceDouble.exists_fibre_toDouble TraceDouble.fibre_leftEquiv)).trans
      hq.isCoCartesianFibration.1 (h.restrict TraceDouble.leftFamilies)
  have hG₁q := hG₁q.trans TraceDouble.nerveHomotopy_leftDouble_folding
  have hS : (ι₁ ≫ G₁) ≫ q = NDelta.addMarked.{u} ≫ NDelta.cut.{u} 1 := by
    rw [Category.assoc, hG₁q]
    exact ι₁_nerveHomotopy DeltaN.pairing.{u}
  obtain ⟨G₂, hG₂q, hG₂, hc₂⟩ := hq.isCoCartesianFibration.exists_coCartesian_homotopy (ι₁ ≫ G₁)
    (nerveHomotopy (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _) ≫ NDelta.cut.{u} 1)
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ NDelta.cut.{u} 1) (ι₀_nerveHomotopy _))).trans hS.symm)
  obtain ⟨N, hN, hNG⟩ := FoundationalLemmas.RegularBimodule.exists_regularBimodule_of_homotopies q B
    G₁ G₂ hG₁q (hG₁.trans (congrArg (nerveMap DeltaN.double.op ≫ ·) hB).symm) hG₂q hG₂ hc₁ hc₂
  exact ⟨N, hN, (source_eq_start hNG).trans (hG₂.trans hG₁')⟩

end InfinityCat
