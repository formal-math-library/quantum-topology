/-
Disks between smoothings with the same arcs.
-/
import Canon.Lemmas.BarNatan.DottedGrading
import Canon.Lemmas.BarNatan.DottedSpan
import Canon.Lemmas.BarNatan.PlanarTube

/-!
# Disks between smoothings with the same arcs

Let `O₁`, `O₂`, `O₃` be smoothings with the same arcs.  The dotted cobordism made of disks from
`O₁` to `O₂` has a curtain over every arc and a disk on every loop.  Two such families placed
atop each other are again such a family, beside one sphere for every loop of `O₂`, which carries
the dots of its two halves.

## Main results

* `Published3.ArcDisks.loopDisks_comp`: the composite of two families of disks.
* `Published3.ArcDisks.deg_loopDisks`: the degree of a family of disks.
-/

open BarNatan BarNatan.Cobordism Finset

namespace Published3.ArcDisks

variable {k : ℕ} {O O' O₁ O₂ O₃ : Smoothing k}

/-- The name of a port among curtains and disks: a boundary point is named by the first end of
its arc, a loop by itself. -/
def arcLabel (O : Smoothing k) {L : Type} : Fin k ⊕ L → Fin k ⊕ L :=
  Sum.map (fun i => min i (O.pair i)) id

theorem arcLabel_inl (O : Smoothing k) {L : Type} (i j : Fin k) :
    arcLabel O (Sum.inl i : Fin k ⊕ L) = arcLabel O (Sum.inl j) ↔ j = i ∨ j = O.pair i :=
  Sum.inl_injective.eq_iff.trans (min_pair_eq_iff O i j)

/-- A cobordism with a curtain over every arc and a surface of its own on every loop. -/
structure IsFamily (C : Cobordism O O') : Prop where
  rel_iff : ∀ x y, C.rel.r x y ↔ arcLabel O x = arcLabel O y
  genus_inl : ∀ i, C.genus (Sum.inl i) = 0

theorem IsFamily.weight_inl {C : Cobordism O O'} (h : IsFamily C) (i : Fin k) :
    C.weight (Sum.inl i) = 0 :=
  weight_eq_zero_of_arc C i (h.genus_inl i)
    (fun j hj => (arcLabel_inl O i j).1 ((h.rel_iff _ _).1 hj))
    fun _ hl => Sum.inl_ne_inr ((h.rel_iff _ _).1 hl)

theorem IsFamily.cls_inr {C : Cobordism O O'} (h : IsFamily C) (l : O.Loop ⊕ O'.Loop) :
    C.cls (Sum.inr l) = {Sum.inr l} := by
  ext x
  rw [mem_cls, h.rel_iff, mem_singleton]
  rcases x with i | m
  · simp [arcLabel]
  · simp [arcLabel, eq_comm]

theorem IsFamily.weight_inr {C : Cobordism O O'} (h : IsFamily C) (l : O.Loop ⊕ O'.Loop) :
    C.weight (Sum.inr l) = 1 - 2 * (C.genus (Sum.inr l) : ℤ) := by
  have h1 : (univ.filter fun i : Fin k =>
      (Sum.inl i : Port O O') ∈ ({Sum.inr l} : Finset (Port O O'))) = ∅ :=
    filter_eq_empty_iff.2 fun i _ => by simp
  have h2 : (univ.filter fun m : O.Loop ⊕ O'.Loop =>
      (Sum.inr m : Port O O') ∈ ({Sum.inr l} : Finset (Port O O'))) = {l} := by
    ext m
    simp
  unfold weight partWeight circleCount pointCount
  rw [h.cls_inr, h1, h2]
  simp
  ring

section Comp

variable {C : Cobordism O₁ O₂} {C' : Cobordism O₂ O₃}

/-- Two ports of a stack of two families are glued exactly when they lie over the same arc or are
the same loop. -/
theorem IsFamily.glue_iff (h : O₂.pair = O₁.pair) (hC : IsFamily C) (hC' : IsFamily C')
    (z w : Mid O₁ O₂ O₃) : (C.glue C').r z w ↔ arcLabel O₁ z = arcLabel O₁ w := by
  refine glue_iff_of_label C C' (arcLabel O₁) id (fun p q hpq => ?_) (fun p q hpq => ?_)
    (fun z => ?_) z w
  · have := congrArg (lowPort O₃) ((hC.rel_iff p q).1 hpq)
    rcases p with i | l | l <;> rcases q with j | m | m <;> exact this
  · have := congrArg (upPort O₁) ((hC'.rel_iff p q).1 hpq)
    unfold arcLabel at this ⊢
    rw [h] at this
    rcases p with i | l | l <;> rcases q with j | m | m <;> exact this
  · rcases z with i | l
    · change (C.glue C').r (Sum.inl i) (Sum.inl (min i (O₁.pair i)))
      rcases min_choice i (O₁.pair i) with h' | h' <;> rw [h']
      exact C.glue_lowPort C' (C.rel_pair i)
    · exact (C.glue C').refl _

/-- The ports of the lower family on a glued component. -/
theorem IsFamily.filter_lowPort (h : O₂.pair = O₁.pair) (hC : IsFamily C) (hC' : IsFamily C')
    (p : Port O₁ O₂) :
    (univ.filter fun q => lowPort O₃ q ∈ C.glueCls C' (lowPort O₃ p)) = C.cls p := by
  ext q
  rw [mem_filter, mem_glueCls, hC.glue_iff h hC', mem_cls, hC.rel_iff]
  rcases p with i | l | l <;> rcases q with j | m | m <;> simp [arcLabel, lowPort]

/-- The ports of the upper family on a glued component. -/
theorem IsFamily.filter_upPort (h : O₂.pair = O₁.pair) (hC : IsFamily C) (hC' : IsFamily C')
    (p : Port O₂ O₃) :
    (univ.filter fun q => upPort O₁ q ∈ C.glueCls C' (upPort O₁ p)) = C'.cls p := by
  ext q
  rw [mem_filter, mem_glueCls, hC.glue_iff h hC', mem_cls, hC'.rel_iff]
  rcases p with i | l | l <;> rcases q with j | m | m <;> simp [arcLabel, upPort, h]

/-- **Two families placed atop each other** are a family beside one closed surface for every loop
in the middle, made of its two surfaces. -/
theorem IsFamily.comp_eq (h : O₂.pair = O₁.pair) (hC : IsFamily C) (hC' : IsFamily C')
    {E : Cobordism O₁ O₃} (hE : IsFamily E)
    (hb : ∀ l, E.genus (Sum.inr (Sum.inl l)) = C.genus (Sum.inr (Sum.inl l)))
    (ht : ∀ l, E.genus (Sum.inr (Sum.inr l)) = C'.genus (Sum.inr (Sum.inr l)))
    (hc : E.closed = C.closed + C'.closed + univ.val.map fun l : O₂.Loop =>
      C.genus (Sum.inr (Sum.inr l)) + C'.genus (Sum.inr (Sum.inl l))) :
    C.comp C' = E := by
  have hup : ∀ l : O₁.Loop, (univ.filter fun q =>
      upPort O₁ q ∈ C.glueCls C' (Sum.inr (Sum.inl l))) = ∅ := fun l =>
    filter_eq_empty_iff.2 fun q _ hq => by
      rw [mem_glueCls, hC.glue_iff h hC'] at hq
      rcases q with j | m | m <;> simp [arcLabel, upPort] at hq
  have hlow : ∀ l : O₃.Loop, (univ.filter fun q =>
      lowPort O₃ q ∈ C.glueCls C' (Sum.inr (Sum.inr (Sum.inr l)))) = ∅ := fun l =>
    filter_eq_empty_iff.2 fun q _ hq => by
      rw [mem_glueCls, hC.glue_iff h hC'] at hq
      rcases q with j | m | m <;> simp [arcLabel, lowPort] at hq
  refine ext_of_weight (fun x y => ?_) (fun x => ?_) ?_
  · change (C.glue C').r _ _ ↔ _
    rw [hC.glue_iff h hC', hE.rel_iff]
    rcases x with i | l | l <;> rcases y with j | m | m <;> simp [arcLabel, keepPort]
  · rw [weight_comp]
    unfold glueWeight
    rcases x with i | l | l
    · rw [hE.weight_inl]
      have h1 := hC.filter_lowPort h hC' (Sum.inl i)
      have h2 := hC.filter_upPort h hC' (Sum.inl i)
      change (∑ r ∈ (univ.filter fun q => lowPort O₃ q ∈ C.glueCls C' (Sum.inl i)).image C.cls, _) +
        (∑ r ∈ (univ.filter fun q => upPort O₁ q ∈ C.glueCls C' (Sum.inl i)).image C'.cls, _) = 0
      erw [h1, h2]
      rw [sum_partWeight_cls, sum_partWeight_cls, hC.weight_inl, hC'.weight_inl, add_zero]
    · have h1 := hC.filter_lowPort h hC' (Sum.inr (Sum.inl l))
      erw [h1, hup l]
      rw [sum_partWeight_cls, image_empty, sum_empty, add_zero, hC.weight_inr, hE.weight_inr, hb]
    · have h2 := hC.filter_upPort h hC' (Sum.inr (Sum.inr l))
      erw [h2, hlow l]
      rw [sum_partWeight_cls, image_empty, sum_empty, zero_add, hC'.weight_inr, hE.weight_inr, ht]
  · let mid : O₂.Loop → Mid O₁ O₂ O₃ := fun l => Sum.inr (Sum.inr (Sum.inl l))
    have hkeep : ∀ l x, keepPort O₂ x ∉ C.glueCls C' (mid l) := fun l x hx => by
      rw [mem_glueCls, hC.glue_iff h hC'] at hx
      rcases x with i | m | m <;> simp [mid, arcLabel, keepPort] at hx
    have hfil : ((univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O₂ x ∉ K) =
        univ.image fun l => C.glueCls C' (mid l) := by
      ext K
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨z, rfl⟩, hz⟩
        rcases z with i | l | l | l
        · exact absurd ((mem_glueCls C C').2 ((C.glue C').refl _)) (hz (Sum.inl i))
        · exact absurd ((mem_glueCls C C').2 ((C.glue C').refl _)) (hz (Sum.inr (Sum.inl l)))
        · exact ⟨l, rfl⟩
        · exact absurd ((mem_glueCls C C').2 ((C.glue C').refl _)) (hz (Sum.inr (Sum.inr l)))
      · rintro ⟨l, rfl⟩
        exact ⟨⟨_, rfl⟩, hkeep l⟩
    change C.closed + C'.closed + _ = _
    rw [hc, hfil, image_val_of_injOn fun l _ m _ hlm => ?_, Multiset.map_map]
    · congr 1
      refine Multiset.map_congr rfl fun l _ => ?_
      have h1 := hC.filter_lowPort h hC' (Sum.inr (Sum.inr l))
      have h2 := hC.filter_upPort h hC' (Sum.inr (Sum.inl l))
      have h3 := C.two_mul_glueGenus C' (mid l)
      have h4 : (univ.filter fun x => keepPort O₂ x ∈ C.glueCls C' (mid l)) = ∅ :=
        filter_eq_empty_iff.2 fun x _ => hkeep l x
      have h5 : pointCount (C.glueCls C' (mid l)) = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => hkeep l (Sum.inl i))
      unfold glueWeight at h3
      erw [h1, h2, h4, h5] at h3
      rw [sum_partWeight_cls, sum_partWeight_cls, hC.weight_inr, hC'.weight_inr] at h3
      have h6 : circleCount O₁ O₃ ∅ = 0 := by simp [circleCount]
      rw [h6] at h3
      change C.glueGenus C' (C.glueCls C' (mid l)) = _
      omega
    · have := (C.glueCls_eq_iff C').1 hlm
      rw [hC.glue_iff h hC'] at this
      simpa [mid, arcLabel] using this

end Comp

/-- The degree of a family without closed components. -/
theorem IsFamily.degree_eq {C : Cobordism O O'} (h : IsFamily C) (hc : C.closed = 0) :
    C.degree = ∑ l, (1 - 2 * (C.genus (Sum.inr l) : ℤ)) := by
  unfold Cobordism.degree
  rw [C.sum_partWeight_univ, hc, Multiset.map_zero, Multiset.sum_zero, add_zero,
    Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) (sum_eq_zero fun i _ => ?_) (sum_congr rfl fun l _ => ?_)).trans
    (zero_add _)
  · unfold mass
    rw [h.weight_inl, ite_self]
  · have hout : (Quotient.mk C.rel (Sum.inr l)).out = Sum.inr l := by
      have := C.mem_cls.2 (C.rel.symm (Quotient.mk_out (s := C.rel) (Sum.inr l)))
      rwa [h.cls_inr, mem_singleton] at this
    unfold mass
    rw [if_pos hout, h.weight_inr]

/-! ### Families of dotted disks -/

/-- The dotted cobordism from `O` to `O'` made of disks, one bounded by each circle of the boundary
curve: the disk on the loop `l` carries `d l` dots, the other disks carry none.  Between smoothings
with the same arcs it is the product cobordism over the arcs beside a disk on each loop. -/
def loopDisks (O O' : Smoothing k) (d : O.Loop ⊕ O'.Loop → ℕ) : DottedCobordism O O' :=
  DottedCobordism.disks O O' (Sum.elim (fun _ => 0) d) (by
    rintro (i | l) (j | m) h
    exacts [rfl, h.elim, h.elim, congrArg d h])

/-- Between smoothings with the same arcs the disks with handles for dots are a family. -/
theorem isFamily_weigh (h : O'.pair = O.pair) (d : O.Loop ⊕ O'.Loop → ℕ) (N : ℕ) :
    IsFamily ((loopDisks O O' d).weigh N) where
  rel_iff x y := by
    change O.OnCircle O' x y ↔ _
    have h' : ∀ i j, O.SameCircle O' i j ↔ j = i ∨ j = O.pair i := fun i j => by
      rw [← O.sameCircle_self_iff i j]
      unfold Smoothing.SameCircle Smoothing.turn
      rw [h]
    rcases x with i | l <;> rcases y with j | m
    · exact (h' i j).trans (arcLabel_inl O i j).symm
    · exact ⟨False.elim, fun h => Sum.inl_ne_inr h⟩
    · exact ⟨False.elim, fun h => Sum.inr_ne_inl h⟩
    · exact ⟨congrArg Sum.inr, fun h => Sum.inr_injective h⟩
  genus_inl _ := mul_zero N

/-- **Two families of dotted disks placed atop each other**, between smoothings with the same arcs:
the loops of the middle smoothing become spheres, which carry the dots of their two halves. -/
theorem loopDisks_comp (h₁ : O₂.pair = O₁.pair) (h₂ : O₃.pair = O₁.pair)
    (d : O₁.Loop ⊕ O₂.Loop → ℕ) (d' : O₂.Loop ⊕ O₃.Loop → ℕ) :
    (loopDisks O₁ O₂ d).comp (loopDisks O₂ O₃ d') =
      (loopDisks O₁ O₃ (Sum.elim (fun l => d (Sum.inl l)) fun l => d' (Sum.inr l))).withClosed
        (univ.val.map fun l => (0, d (Sum.inr l) + d' (Sum.inl l))) := by
  refine DottedCobordism.eq_of_weigh_eq fun N => ?_
  have hE := isFamily_weigh h₂ (Sum.elim (fun l => d (Sum.inl l)) fun l => d' (Sum.inr l)) N
  rw [DottedCobordism.weigh_comp]
  refine (isFamily_weigh h₁ d N).comp_eq h₁ (isFamily_weigh (h₂.trans h₁.symm) d' N)
    ⟨hE.rel_iff, hE.genus_inl⟩ (fun _ => rfl) (fun _ => rfl) ?_
  change Multiset.map _ (Multiset.map _ _) = 0 + 0 + _
  rw [Multiset.map_map, add_zero, zero_add]
  refine Multiset.map_congr rfl fun l _ => ?_
  change 0 + N * (d (Sum.inr l) + d' (Sum.inl l)) =
    0 + N * d (Sum.inr l) + (0 + N * d' (Sum.inl l))
  ring

/-- The degree of a family of dotted disks. -/
theorem deg_loopDisks (h : O'.pair = O.pair) (d : O.Loop ⊕ O'.Loop → ℕ) :
    (loopDisks O O' d).deg = ∑ l, (1 - 2 * (d l : ℤ)) := by
  rw [DottedCobordism.deg_eq_degree]
  refine ((isFamily_weigh h d 1).degree_eq rfl).trans (sum_congr rfl fun l _ => ?_)
  change 1 - 2 * ((0 + 1 * d l : ℕ) : ℤ) = _
  rw [zero_add, one_mul]

end Published3.ArcDisks
