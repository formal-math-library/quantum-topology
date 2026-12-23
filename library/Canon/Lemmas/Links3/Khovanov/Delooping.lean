/-
Removing the loops of a smoothing, over Wehrli's category of dotted cobordisms.
-/
import Canon.Khovanov.Mutation
import Canon.Lemmas.Links3.Khovanov.ArcDisks

/-!
# Cutting the cylinders over the loops of a smoothing

In Wehrli's category of dotted cobordisms a cylinder over a loop is the sum of its two cuttings,
each with one dot.  Cutting the cylinders over all loops of a smoothing `O` writes the identity of
`O` as a sum of families of dotted disks, one for each set of loops.

## Main results

* `Published3.Delooping.sum_loopCaps_comp_loopCups`: the identity of a smoothing as a sum over the
  sets of its loops, each summand going through the arcs alone.
* `Published3.Delooping.loopCups_comp_self`, `Published3.Delooping.loopCups_comp_of_ne`: the other
  composites are the identity for equal sets and zero for different ones.
-/

open CategoryTheory BarNatan BarNatan.Cobordism Finset Published3.ArcDisks
open KhovanovB.Wehrli (CobEll)

namespace Published3.Delooping

variable {k : ℕ} {O O' : Smoothing k}

/-! ### The local relations -/

/-- A formal combination listed among the local relations is zero. -/
theorem quotient_map_eq_zero {x : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O'}
    (hx : x ∈ KhovanovB.Wehrli.localGen O O') : (CobEll.quotient k).map x = 0 := by
  have h : KhovanovB.Wehrli.localRel k x 0 := AddSubgroup.subset_closure
    ⟨O, O', 𝟙 _, x, 𝟙 _, hx, by rw [sub_zero, Category.comp_id, Category.id_comp]⟩
  exact (CategoryTheory.Quotient.sound (KhovanovB.Wehrli.localRel k) h).trans
    ((CobEll.quotient k).map_zero _ _)

/-- A cobordism with a sphere without dots is zero. -/
theorem homMk_eq_zero (C : DottedCobordism O O') (h : (0, 0) ∈ C.closed) : CobEll.homMk C = 0 :=
  quotient_map_eq_zero (Or.inl ⟨C, h, rfl⟩)

/-- A sphere with one dot may be removed. -/
theorem homMk_addClosed_one (C : DottedCobordism O O') :
    CobEll.homMk (C.addClosed 0 1) = CobEll.homMk C := by
  have h := quotient_map_eq_zero (Or.inr (Or.inl ⟨C, rfl⟩) : _ ∈ KhovanovB.Wehrli.localGen O O')
  rwa [Functor.map_sub, sub_eq_zero] at h

/-- A tube is the sum of its two cuttings. -/
theorem homMk_neckOff (D : DottedCobordism (O.addLoops 2) O') :
    CobEll.homMk D.neckOff =
      CobEll.homMk (D.capOff ![1, 0]) + CobEll.homMk (D.capOff ![0, 1]) := by
  have h := quotient_map_eq_zero (Or.inr (Or.inr ⟨D, rfl⟩) : _ ∈ KhovanovB.Wehrli.localGen O O')
  rw [Functor.map_sub, Functor.map_add, sub_eq_zero, DottedCobordism.neck_comp,
    DottedCobordism.caps_comp, DottedCobordism.caps_comp] at h
  exact h

/-! ### Cutting cylinders -/

/-- The component of a port when the cylinders over the loops of `T` are cut. -/
def cutLabel (O : Smoothing k) (T : Finset O.Loop) : Port O O → Fin k ⊕ O.Loop ⊕ O.Loop
  | Sum.inl i => Sum.inl (min i (O.pair i))
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr l) => Sum.inr (if l ∈ T then Sum.inr l else Sum.inl l)

/-- The dots when the cylinders over the loops of `T` are cut: the dot of a cut cylinder lies on
its upper disk for the loops of `S`, and on its lower disk for the others. -/
def cutDots (O : Smoothing k) (T S : Finset O.Loop) : Port O O → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl l) => if l ∈ T ∧ l ∉ S then 1 else 0
  | Sum.inr (Sum.inr l) => if l ∈ T ∧ l ∈ S then 1 else 0

/-- The product cobordism of `O` with the cylinders over the loops of `T` cut, one of the two disks
of each carrying a dot. -/
def cutLoops (O : Smoothing k) (T S : Finset O.Loop) : DottedCobordism O O where
  rel := Setoid.ker (cutLabel O T)
  decRel := fun x y => inferInstanceAs (Decidable (cutLabel O T x = cutLabel O T y))
  rel_pair := (Cobordism.id O).rel_pair
  rel_pair' := (Cobordism.id O).rel_pair
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := cutDots O T S
  dots_congr := by
    rintro (i | l | l) (j | m | m) h <;> replace h : cutLabel O T _ = cutLabel O T _ := h <;>
      simp only [cutLabel, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;>
      (try split_ifs at h) <;> simp_all [cutDots]
  closed := 0

/-- The ports on a cylinder that is not cut. -/
theorem cutLoops_rel_iff {T S : Finset O.Loop} {l : O.Loop} (hl : l ∉ T) (y : Port O O) :
    (cutLoops O T S).rel.r (Sum.inr (Sum.inl l)) y ↔
      y = Sum.inr (Sum.inl l) ∨ y = Sum.inr (Sum.inr l) := by
  change cutLabel O T _ = cutLabel O T _ ↔ _
  rcases y with i | m | m
  · simp [cutLabel]
  · simp [cutLabel, eq_comm]
  · by_cases hm : m ∈ T
    · have : m ≠ l := fun h => hl (h ▸ hm)
      simp [cutLabel, hm, this]
    · simp [cutLabel, hm, eq_comm]

/-- The pieces of the surface with one more cylinder cut. -/
theorem splitLabel_cutLoops {T S : Finset O.Loop} {l : O.Loop} (hl : l ∉ T) :
    (cutLoops O T S).splitLabel (Sum.inr (Sum.inl l)) (Sum.inr (Sum.inl l)) = Sum.inl true ∧
      (cutLoops O T S).splitLabel (Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr l)) = Sum.inl false ∧
      ∀ y, ¬ (cutLoops O T S).rel.r (Sum.inr (Sum.inl l)) y →
        (cutLoops O T S).splitLabel (Sum.inr (Sum.inl l)) y =
          Sum.inr ((cutLoops O T S).toCobordism.cls y) := by
  refine ⟨DottedCobordism.splitLabel_self _ _, ?_, fun y hy => if_neg hy⟩
  unfold DottedCobordism.splitLabel
  rw [if_pos ((cutLoops_rel_iff hl _).2 (Or.inr rfl))]
  exact congrArg Sum.inl (decide_eq_false fun h => Sum.inl_ne_inr h)

/-- Cutting one more cylinder: the dot is put on the upper disk if `l` lies in `S'`. -/
theorem capOff_cutCircle {T S S' : Finset O.Loop} {l : O.Loop} (hl : l ∉ T)
    (hS : ∀ m, m ≠ l → (m ∈ S' ↔ m ∈ S)) {e : Fin 2 → ℕ} (h0 : e 0 = if l ∈ S' then 0 else 1)
    (h1 : e 1 = if l ∈ S' then 1 else 0) :
    ((cutLoops O T S).cutCircle (Sum.inr (Sum.inl l))).capOff e = cutLoops O (insert l T) S' := by
  obtain ⟨s1, s2, s3⟩ := splitLabel_cutLoops (S := S) hl
  have hx := cutLoops_rel_iff (S := S) hl
  have hlab : ∀ y, ¬ (cutLoops O T S).rel.r (Sum.inr (Sum.inl l)) y →
      cutLabel O (insert l T) y = cutLabel O T y := by
    rintro (i | m | m) hy
    · rfl
    · rfl
    · have : m ≠ l := fun h => hy ((hx _).2 (Or.inr (by rw [h])))
      simp [cutLabel, this]
  have hrel : ∀ y z, cutLabel O (insert l T) y = cutLabel O (insert l T) z →
      (cutLoops O T S).rel.r y z := fun y z h => by
    have hψ : ∀ y, cutLabel O T y = Sum.map id (Sum.elim Sum.inl fun m =>
        if m ∈ T then Sum.inr m else Sum.inl m) (cutLabel O (insert l T) y) := by
      rintro (i | m | m)
      · rfl
      · rfl
      · by_cases hm : m ∈ T <;> by_cases hml : m = l <;> simp [cutLabel, hm, hml]
    exact (hψ y).trans ((congrArg _ h).trans (hψ z).symm)
  refine DottedCobordism.ext' (fun y z => ?_) (fun y => ?_) (fun y => ?_) ?_
  · change (cutLoops O T S).cutLabel _ (oldPort 2 y) = (cutLoops O T S).cutLabel _ (oldPort 2 z) ↔
      cutLabel O (insert l T) y = cutLabel O (insert l T) z
    rw [DottedCobordism.cutLabel_oldPort, DottedCobordism.cutLabel_oldPort]
    have hyz : (cutLoops O T S).splitLabel (Sum.inr (Sum.inl l)) y =
        (cutLoops O T S).splitLabel (Sum.inr (Sum.inl l)) z ∨
        cutLabel O (insert l T) y = cutLabel O (insert l T) z → (cutLoops O T S).rel.r y z :=
      fun h => h.elim (DottedCobordism.rel_of_splitLabel_eq _) (hrel y z)
    by_cases hy : (cutLoops O T S).rel.r (Sum.inr (Sum.inl l)) y
    · by_cases hz : (cutLoops O T S).rel.r (Sum.inr (Sum.inl l)) z
      · rcases (hx y).1 hy with rfl | rfl <;> rcases (hx z).1 hz with rfl | rfl <;>
          simp [s1, s2, cutLabel]
      · have := fun h => hz ((cutLoops O T S).rel.trans hy (hyz h))
        exact ⟨fun h => (this (Or.inl h)).elim, fun h => (this (Or.inr h)).elim⟩
    · refine ⟨fun h => ?_, fun h => DottedCobordism.splitLabel_eq_of_not_rel _ hy (hyz (Or.inr h))⟩
      have h' := hyz (Or.inl h)
      rw [hlab y hy, hlab z fun hz => hy ((cutLoops O T S).rel.trans hz
        ((cutLoops O T S).rel.symm h'))]
      exact h'
  · change (cutLoops O T S).cutGenus _ ((cutLoops O T S).cutLabel _ (oldPort 2 y)) = 0
    rcases (cutLoops O T S).cutLabel _ (oldPort 2 y) with b | K
    · exact ite_self 0
    · exact Nat.le_zero.1 (Finset.sup_le fun _ _ => le_rfl)
  · change (cutLoops O T S).cutDots _ ((cutLoops O T S).cutLabel _ (oldPort 2 y)) +
      ∑ j ∈ univ.filter (fun j => newPort O O j ∈
        ((cutLoops O T S).cutCircle (Sum.inr (Sum.inl l))).toCobordism.cls (oldPort 2 y)), e j =
      cutDots O (insert l T) S' y
    have hfil : ∀ j : Fin 2, newPort O O j ∈
        ((cutLoops O T S).cutCircle (Sum.inr (Sum.inl l))).toCobordism.cls (oldPort 2 y) ↔
        (cutLoops O T S).splitLabel (Sum.inr (Sum.inl l)) y = Sum.inl (decide (j = 0)) := by
      intro j
      rw [mem_cls]
      change (cutLoops O T S).cutLabel _ (oldPort 2 y) = (cutLoops O T S).cutLabel _ _ ↔ _
      rw [DottedCobordism.cutLabel_oldPort, DottedCobordism.cutLabel_newPort]
    simp only [hfil, DottedCobordism.cutLabel_oldPort]
    by_cases hy : (cutLoops O T S).rel.r (Sum.inr (Sum.inl l)) y
    · rcases (hx y).1 hy with rfl | rfl
      · have hf : (univ.filter fun j : Fin 2 => (Sum.inl true : Bool ⊕ Finset (Port O O)) =
            Sum.inl (decide (j = 0))) = {0} := by
          ext j
          fin_cases j <;> simp
        rw [s1, hf, sum_singleton, h0]
        simp [DottedCobordism.cutDots, cutDots]
      · have hf : (univ.filter fun j : Fin 2 => (Sum.inl false : Bool ⊕ Finset (Port O O)) =
            Sum.inl (decide (j = 0))) = {1} := by
          ext j
          fin_cases j <;> simp
        rw [s2, hf, sum_singleton, h1]
        simp [DottedCobordism.cutDots, cutDots, cutLoops, hl]
    · rw [s3 y hy, filter_false_of_mem fun _ _ => Sum.inr_ne_inl, sum_empty, add_zero]
      refine (DottedCobordism.sup_dots_cls _ y).trans ?_
      change cutDots O T S y = _
      rcases y with i | m | m
      · rfl
      · have hm : m ≠ l := fun h => hy ((hx _).2 (Or.inl (by rw [h])))
        simp [cutDots, hm, hS m hm]
      · have hm : m ≠ l := fun h => hy ((hx _).2 (Or.inr (by rw [h])))
        simp [cutDots, hm, hS m hm]
  · have hf : ((univ.image
        ((cutLoops O T S).cutCircle (Sum.inr (Sum.inl l))).toCobordism.cls).filter
          fun K => ∀ y, oldPort 2 y ∉ K) = ∅ := by
      refine filter_eq_empty_iff.2 fun K hK h => ?_
      obtain ⟨p, -, rfl⟩ := mem_image.1 hK
      rcases exists_oldPort_or_newPort p with ⟨y, rfl⟩ | ⟨j, rfl⟩
      · exact h y (mem_cls _ |>.2 (DottedCobordism.rel _ |>.refl _))
      · refine h (if j = 0 then Sum.inr (Sum.inl l) else Sum.inr (Sum.inr l)) ((mem_cls _).2 ?_)
        change (cutLoops O T S).cutLabel _ _ = (cutLoops O T S).cutLabel _ _
        rw [DottedCobordism.cutLabel_newPort, DottedCobordism.cutLabel_oldPort]
        fin_cases j
        exacts [s1.symm, s2.symm]
    change 0 + Multiset.map _ (Finset.val _) = 0
    rw [hf]
    rfl

/-- Cutting the cylinders over the loops of `T` writes the identity as a sum. -/
theorem id_eq_sum_cutLoops (O : Smoothing k) (T : Finset O.Loop) :
    𝟙 (CobEll.of O) = ∑ S ∈ T.powerset, CobEll.homMk (cutLoops O T S) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [powerset_empty, sum_singleton, ← CobEll.homMk_id]
    refine congrArg CobEll.homMk (DottedCobordism.ext' (fun x y => ?_) (fun _ => rfl) ?_ rfl)
    · have h : ∀ x, cutLabel O ∅ x = idLabel O x := by
        rintro (i | l | l) <;> simp [cutLabel, idLabel]
      change idLabel O x = idLabel O y ↔ cutLabel O ∅ x = cutLabel O ∅ y
      rw [h, h]
    · rintro (i | l | l) <;>
        simp [DottedCobordism.id, DottedCobordism.ofCobordism, cutLoops, cutDots]
  | insert l T hl ih =>
    rw [sum_powerset_insert hl, ih, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    have hlS : l ∉ S := fun h => hl (mem_powerset.1 hS h)
    rw [← (cutLoops O T S).neckOff_cutCircle (Sum.inr (Sum.inl l)), homMk_neckOff,
      capOff_cutCircle (S' := S) hl (fun _ _ => Iff.rfl) (by simp [hlS]) (by simp [hlS]),
      capOff_cutCircle (S' := insert l S) hl (fun m hm => by simp [hm]) (by simp) (by simp)]

/-! ### Capping off all loops -/

variable {O₀ : Smoothing k} [IsEmpty O₀.Loop]

/-- The disks on the loops of `O`, with a dot on each loop outside `S`. -/
def loopCaps (O O₀ : Smoothing k) [IsEmpty O₀.Loop] (S : Finset O.Loop) : DottedCobordism O O₀ :=
  loopDisks O O₀ (Sum.elim (fun l => if l ∈ S then 0 else 1) isEmptyElim)

/-- The disks under the loops of `O`, with a dot on each loop of `S`. -/
def loopCups (O O₀ : Smoothing k) [IsEmpty O₀.Loop] (S : Finset O.Loop) : DottedCobordism O₀ O :=
  loopDisks O₀ O (Sum.elim isEmptyElim fun l => if l ∈ S then 1 else 0)

/-- The degree of the caps of a set of loops. -/
theorem deg_loopCaps (h : O₀.pair = O.pair) (S : Finset O.Loop) :
    (loopCaps O O₀ S).deg = -((Fintype.card O.Loop : ℤ) - 2 * S.card) := by
  rw [loopCaps, deg_loopDisks h, Fintype.sum_sum_type, univ_eq_empty (α := O₀.Loop), sum_empty,
    add_zero]
  have hS : ∀ l, (1 - 2 * ((if l ∈ S then 0 else 1 : ℕ) : ℤ)) = 2 * (if l ∈ S then 1 else 0) - 1 :=
    fun l => by split_ifs <;> simp
  simp only [Sum.elim_inl, hS]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, filter_univ_mem]
  simp

/-- The degree of the cups of a set of loops. -/
theorem deg_loopCups (h : O₀.pair = O.pair) (S : Finset O.Loop) :
    (loopCups O O₀ S).deg = (Fintype.card O.Loop : ℤ) - 2 * S.card := by
  rw [loopCups, deg_loopDisks h.symm, Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
  have hS : ∀ l, (1 - 2 * ((if l ∈ S then 1 else 0 : ℕ) : ℤ)) = 1 - 2 * (if l ∈ S then 1 else 0) :=
    fun l => by split_ifs <;> simp
  simp only [Sum.elim_inr, hS]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, filter_univ_mem]
  simp

/-- **The identity of a smoothing** is the sum, over the sets `S` of loops, of the caps and cups
of `S`. -/
theorem sum_loopCaps_comp_loopCups (h : O₀.pair = O.pair) :
    ∑ S, CobEll.homMk (loopCaps O O₀ S) ≫ CobEll.homMk (loopCups O O₀ S) = 𝟙 (CobEll.of O) := by
  rw [id_eq_sum_cutLoops O univ, powerset_univ]
  refine sum_congr rfl fun S _ => (CobEll.homMk_comp _ _).trans (congrArg CobEll.homMk ?_)
  rw [loopCaps, loopCups, loopDisks_comp h rfl]
  have hf := isFamily_weigh (O := O) (O' := O) rfl (fun _ => 0) 0
  refine DottedCobordism.ext' (fun x y => ?_) (fun _ => rfl) ?_ ?_
  · have hl : ∀ x, cutLabel O univ x = arcLabel O x := by
      rintro (i | l | l) <;> simp [cutLabel, arcLabel]
    change O.OnCircle O x y ↔ cutLabel O univ x = cutLabel O univ y
    rw [hl, hl]
    exact hf.rel_iff x y
  · rintro (i | l | l) <;>
      simp [DottedCobordism.withClosed, loopDisks, DottedCobordism.disks, cutLoops, cutDots]
  · change Multiset.map _ (univ : Finset O₀.Loop).val = 0
    rw [univ_eq_empty]
    rfl

/-- Spheres with one dot each may be removed. -/
theorem homMk_withClosed (C : DottedCobordism O O') (n : ℕ) :
    CobEll.homMk (C.withClosed (Multiset.replicate n (0, 1))) = CobEll.homMk (C.withClosed 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (homMk_addClosed_one (C.withClosed (Multiset.replicate n (0, 1)))).trans ih

/-- The spheres made of the cups of `S` and the caps of `S'`. -/
theorem loopCups_comp (h : O₀.pair = O.pair) (S S' : Finset O.Loop) :
    (loopCups O O₀ S).comp (loopCaps O O₀ S') = (DottedCobordism.id O₀).withClosed
      (univ.val.map fun l => (0, (if l ∈ S then 1 else 0) + if l ∈ S' then 0 else 1)) := by
  rw [loopCaps, loopCups, loopDisks_comp h.symm rfl]
  have hf := isFamily_weigh (O := O₀) (O' := O₀) rfl (fun _ => 0) 0
  refine DottedCobordism.ext' (fun x y => ?_) (fun _ => rfl) ?_ rfl
  · have hl : ∀ x, idLabel O₀ x = arcLabel O₀ x := by
      rintro (i | l | l)
      exacts [rfl, isEmptyElim l, isEmptyElim l]
    change O₀.OnCircle O₀ x y ↔ idLabel O₀ x = idLabel O₀ y
    rw [hl, hl]
    exact hf.rel_iff x y
  · rintro (i | l | l)
    exacts [rfl, isEmptyElim l, isEmptyElim l]

/-- The cups and caps of one set of loops cancel. -/
theorem loopCups_comp_self (h : O₀.pair = O.pair) (S : Finset O.Loop) :
    CobEll.homMk (loopCups O O₀ S) ≫ CobEll.homMk (loopCaps O O₀ S) = 𝟙 (CobEll.of O₀) := by
  rw [CobEll.homMk_comp, loopCups_comp h, ← CobEll.homMk_id]
  refine Eq.trans (congrArg CobEll.homMk (congrArg _ ?_))
    (homMk_withClosed (DottedCobordism.id O₀) (Fintype.card O.Loop))
  rw [Multiset.eq_replicate, Multiset.card_map]
  refine ⟨rfl, fun b hb => ?_⟩
  obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hb
  by_cases h : l ∈ S <;> simp [h]

/-- A loop in `S'` but not in `S` becomes a sphere without dots. -/
theorem loopCups_comp_of_mem (h : O₀.pair = O.pair) {S S' : Finset O.Loop} {l : O.Loop}
    (hl : l ∈ S') (hl' : l ∉ S) :
    CobEll.homMk (loopCups O O₀ S) ≫ CobEll.homMk (loopCaps O O₀ S') = 0 := by
  rw [CobEll.homMk_comp, loopCups_comp h]
  exact homMk_eq_zero _ (Multiset.mem_map.2 ⟨l, mem_univ l, by simp [hl, hl']⟩)

/-- **The cups of a set of loops and the caps of another compose to zero.** -/
theorem loopCups_comp_of_ne (h : O₀.pair = O.pair) {S S' : Finset O.Loop} (hS : S ≠ S') :
    CobEll.homMk (loopCups O O₀ S) ≫ CobEll.homMk (loopCaps O O₀ S') = 0 := by
  -- a sphere with two dots is zero, as the composites make an idempotent unitriangular matrix
  induction hn : (S \ S').card using Nat.strong_induction_on generalizing S S' with
  | _ n ih =>
    have hsub : ∀ T T' : Finset O.Loop, ¬ T' ⊆ T →
        CobEll.homMk (loopCups O O₀ T) ≫ CobEll.homMk (loopCaps O O₀ T') = 0 := fun T T' hT => by
      obtain ⟨l, hl, hl'⟩ := not_subset.1 hT
      exact loopCups_comp_of_mem h hl hl'
    by_cases hSS : S' ⊆ S
    · have key : CobEll.homMk (loopCups O O₀ S) ≫ CobEll.homMk (loopCaps O O₀ S') =
          ∑ T, (CobEll.homMk (loopCups O O₀ S) ≫ CobEll.homMk (loopCaps O O₀ T)) ≫
            CobEll.homMk (loopCups O O₀ T) ≫ CobEll.homMk (loopCaps O O₀ S') := by
        conv_lhs => rw [← Category.id_comp (CobEll.homMk (loopCaps O O₀ S')),
          ← sum_loopCaps_comp_loopCups h, Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
      rw [Fintype.sum_eq_add S S' hS fun T hT => ?_, loopCups_comp_self h, loopCups_comp_self h,
        Category.id_comp, Category.comp_id, left_eq_add] at key
      · exact key
      · by_cases hTS : T ⊆ S
        · by_cases hST : S' ⊆ T
          · rw [ih _ (hn ▸ card_lt_card ?_) hT.1.symm rfl, Limits.zero_comp]
            refine ⟨sdiff_subset_sdiff subset_rfl hST,
              fun hlt => hT.2 (hST.antisymm' fun l hl => ?_)⟩
            by_contra hl'
            exact (mem_sdiff.1 (hlt (mem_sdiff.2 ⟨hTS hl, hl'⟩))).2 hl
          · rw [hsub T S' hST, Limits.comp_zero]
        · rw [hsub S T hTS, Limits.zero_comp]
    · exact hsub S S' hSS

end Published3.Delooping
