/-
Surfaces of the greatest degree are disks, and those of the next one are disks and one tube.
-/
import Canon.Lemmas.FoamCategories.Kirby.AnnulusCut
import Canon.Lemmas.FoamCategories.Kirby.ExtremalHoms

/-!
# The degree of a surface and its circles

A cobordism without closed components has the degree of the bare disks, less twice its genus and
twice the number of circles in excess of its components.  So it is the bare disks in that degree;
two degrees below, if it joins two circles, it is one tube between them and disks on the others,
which neck cutting turns into the disks with a dot on the first plus those with a dot on the
second.

## Main results

* `FoamCat.eq_bareDisks_of_degree_eq`: the greatest degree.
* `FoamCat.homMk_eq_add_of_degree_eq`: a surface two degrees below that joins two circles.
-/

open CategoryTheory BarNatan Finset

namespace FoamCat

variable {k : ℕ} {O O' : Smoothing k}

/-- The components of a surface are among the images of the circles. -/
theorem image_cls_eq_image_diskCls (C : Cobordism O O') :
    ∃ f : Finset (Port O O') → Finset (Port O O'),
      (∀ x, f (diskCls x) = C.cls x) ∧ univ.image C.cls = (univ.image diskCls).image f := by
  have h : ∀ r : Finset (Port O O'), ∀ x, diskCls x = r → r.biUnion C.cls = C.cls x := by
    rintro r x rfl
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨y, hy, hzy⟩ := mem_biUnion.1 hz
      have hxy : C.rel.r x y :=
        (DottedCobordism.ofCobordism C).rel_of_onCircle (mem_filter.1 hy).2
      rwa [C.cls_eq_of_rel hxy]
    · exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, O.onCircle_refl O' x⟩, hz⟩
  refine ⟨fun r => r.biUnion C.cls, fun x => h _ x rfl, ?_⟩
  rw [image_image]
  exact image_congr fun x _ => (h _ x rfl).symm

/-- The components of the bare disks are the circles. -/
theorem cls_bareDisks : (bareDisks O O').toCobordism.cls = diskCls := funext fun x => by
  ext y
  simp only [Cobordism.cls, mem_filter, mem_univ, true_and]
  exact Iff.rfl

/-- **The degree of a surface without closed component**, from its genus and its circles. -/
theorem degree_add_excess (C : Cobordism O O') (hc : C.closed = 0) :
    C.degree + 2 * (∑ r ∈ univ.image C.cls, r.sup C.genus : ℕ) +
        2 * (#((univ : Finset (Port O O')).image diskCls) : ℤ) =
      (bareDisks O O').toCobordism.degree + 2 * (#(univ.image C.cls) : ℤ) := by
  have hg : ∑ r ∈ univ.image diskCls, r.sup (bareDisks O O').toCobordism.genus = 0 :=
    sum_eq_zero fun r _ => Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
  unfold Cobordism.degree
  rw [C.sum_partWeight univ fun _ _ y _ => mem_univ y,
    (bareDisks O O').toCobordism.sum_partWeight univ fun _ _ y _ => mem_univ y, cls_bareDisks, hg,
    hc, show (bareDisks O O').toCobordism.closed = 0 from rfl]
  simp only [Multiset.map_zero, Multiset.sum_zero, add_zero, Nat.cast_zero, mul_zero, sub_zero]
  ring

/-- The genus of a component is part of the total. -/
theorem genus_le_sum (C : Cobordism O O') (x : Port O O') :
    C.genus x ≤ ∑ r ∈ univ.image C.cls, r.sup C.genus :=
  (le_sup (f := C.genus) ((Cobordism.mem_cls C).2 (C.rel.refl x))).trans
    (single_le_sum (f := fun r : Finset (Port O O') => r.sup C.genus) (fun _ _ => Nat.zero_le _)
      (mem_image_of_mem _ (mem_univ x)))

/-- **A surface without closed component of the degree of the bare disks is the bare disks.** -/
theorem eq_bareDisks_of_degree_eq (C : Cobordism O O') (hc : C.closed = 0)
    (hd : C.degree = (bareDisks O O').toCobordism.degree) :
    DottedCobordism.ofCobordism C = bareDisks O O' := by
  obtain ⟨f, hf, himg⟩ := image_cls_eq_image_diskCls C
  have h := degree_add_excess C hc
  have hle : #(univ.image C.cls) ≤ #((univ : Finset (Port O O')).image diskCls) := by
    rw [himg]
    exact card_image_le
  have hg : ∑ r ∈ univ.image C.cls, r.sup C.genus = 0 := by omega
  have hinj : Set.InjOn f ↑((univ : Finset (Port O O')).image diskCls) :=
    card_image_iff.1 (le_antisymm card_image_le (by rw [← himg]; omega))
  refine DottedCobordism.ext' (fun x y => ?_) (fun x => ?_) (fun _ => rfl) ?_
  · refine ⟨fun hxy => diskCls_eq_iff.1 (hinj (mem_image_of_mem _ (mem_univ x))
      (mem_image_of_mem _ (mem_univ y)) ?_),
      fun hxy => (DottedCobordism.ofCobordism C).rel_of_onCircle hxy⟩
    rw [hf, hf]
    exact C.cls_eq_of_rel hxy
  · exact Nat.eq_zero_of_le_zero ((genus_le_sum C x).trans_eq hg)
  · exact (congrArg (Multiset.map _) hc).trans (Multiset.map_zero _)

/-- **Two degrees below the bare disks**, a surface that joins two circles has genus `0` and
joins no others. -/
theorem rel_iff_of_degree_eq (C : Cobordism O O') (hc : C.closed = 0)
    (hd : C.degree + 2 = (bareDisks O O').toCobordism.degree) {x y : Port O O'}
    (hxy : ¬ O.OnCircle O' x y) (hr : C.rel.r x y) :
    (∀ z, C.genus z = 0) ∧ ∀ u v, C.rel.r u v ↔ O.OnCircle O' u v ∨
      (O.OnCircle O' x u ∨ O.OnCircle O' y u) ∧ (O.OnCircle O' x v ∨ O.OnCircle O' y v) := by
  obtain ⟨f, hf, himg⟩ := image_cls_eq_image_diskCls C
  set N := (univ : Finset (Port O O')).image diskCls with hN
  have hy : diskCls y ∈ N := mem_image_of_mem _ (mem_univ y)
  have hne : diskCls x ≠ diskCls y := fun e => hxy (diskCls_eq_iff.1 e)
  have himg' : univ.image C.cls = (N.erase (diskCls y)).image f := by
    refine himg.trans (Subset.antisymm (fun r hr' => ?_) (image_subset_image (erase_subset _ _)))
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hr'
    by_cases e : s = diskCls y
    · refine mem_image.2 ⟨diskCls x, mem_erase.2 ⟨hne, mem_image_of_mem _ (mem_univ x)⟩, ?_⟩
      rw [e, hf, hf]
      exact C.cls_eq_of_rel hr
    · exact mem_image_of_mem _ (mem_erase.2 ⟨e, hs⟩)
  have h := degree_add_excess C hc
  have hle : #(univ.image C.cls) ≤ #(N.erase (diskCls y)) := by
    rw [himg']
    exact card_image_le
  rw [card_erase_of_mem hy] at hle
  have hpos : 0 < N.card := card_pos.2 ⟨_, hy⟩
  have hg : ∑ r ∈ univ.image C.cls, r.sup C.genus = 0 := by
    simp only [← hN] at h
    omega
  have hinj : Set.InjOn f ↑(N.erase (diskCls y)) :=
    card_image_iff.1 (le_antisymm card_image_le (by
      rw [← himg', card_erase_of_mem hy]
      simp only [← hN] at h
      omega))
  refine ⟨fun z => Nat.eq_zero_of_le_zero ((genus_le_sum C z).trans_eq hg), fun u v => ?_⟩
  have red : ∀ u : Port O O', ∃ u', C.rel.r u u' ∧ ¬ O.OnCircle O' y u' ∧
      (O.OnCircle O' y u ∧ u' = x ∨ ¬ O.OnCircle O' y u ∧ u' = u) := fun u => by
    by_cases hu : O.OnCircle O' y u
    · exact ⟨x, C.rel.trans (C.rel.symm
        ((DottedCobordism.ofCobordism C).rel_of_onCircle hu)) (C.rel.symm hr),
        fun e => hxy (O.onCircle_symm O' e), Or.inl ⟨hu, rfl⟩⟩
    · exact ⟨u, C.rel.refl u, hu, Or.inr ⟨hu, rfl⟩⟩
  have mem : ∀ {u}, ¬ O.OnCircle O' y u → diskCls u ∈ N.erase (diskCls y) := fun {u} hu =>
    mem_erase.2 ⟨fun e => hu (O.onCircle_symm O' (diskCls_eq_iff.1 e)),
      mem_image_of_mem _ (mem_univ u)⟩
  constructor
  · intro huv
    obtain ⟨u', hu, hu', cu⟩ := red u
    obtain ⟨v', hv, hv', cv⟩ := red v
    have e : O.OnCircle O' u' v' := diskCls_eq_iff.1 (hinj (mem hu') (mem hv') (by
      rw [hf, hf]
      exact C.cls_eq_of_rel (C.rel.trans (C.rel.symm hu) (C.rel.trans huv hv))))
    rcases cu with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases cv with ⟨a', rfl⟩ | ⟨a', rfl⟩
    · exact Or.inl (O.onCircle_trans O' (O.onCircle_symm O' a) a')
    · exact Or.inr ⟨Or.inr a, Or.inl e⟩
    · exact Or.inr ⟨Or.inl (O.onCircle_symm O' e), Or.inr a'⟩
    · exact Or.inl e
  · rintro (h₁ | ⟨hu, hv⟩)
    · exact (DottedCobordism.ofCobordism C).rel_of_onCircle h₁
    · have hx : ∀ {u}, O.OnCircle O' x u ∨ O.OnCircle O' y u → C.rel.r x u := fun {u} h' =>
        h'.elim (fun e => (DottedCobordism.ofCobordism C).rel_of_onCircle e)
          fun e => C.rel.trans hr ((DottedCobordism.ofCobordism C).rel_of_onCircle e)
      exact C.rel.trans (C.rel.symm (hx hu)) (hx hv)

section Tube

open BarNatan.Cobordism (oldPort newPort)
open BarNatan.DottedCobordism

variable (C : Cobordism O O') {x y : Port O O'}

/-- A tube between two circles and disks on the others, cut and capped off with dots. -/
theorem capOff_cutCircle_tube (hc : C.closed = 0) (hxy : ¬ O.OnCircle O' x y)
    (hg : ∀ z, C.genus z = 0) (hrel : ∀ u v, C.rel.r u v ↔ O.OnCircle O' u v ∨
      (O.OnCircle O' x u ∨ O.OnCircle O' y u) ∧ (O.OnCircle O' x v ∨ O.OnCircle O' y v)) :
    ((ofCobordism C).cutCircle x).capOff ![1, 0] = disksDotAt O O' x ∧
      ((ofCobordism C).cutCircle x).capOff ![0, 1] = disksDotAt O O' y := by
  classical
  set D := ofCobordism C
  have hx : ∀ z, D.rel.r x z ↔ O.OnCircle O' x z ∨ O.OnCircle O' y z := fun z =>
    (hrel x z).trans ⟨fun h => h.elim Or.inl And.right,
      fun h => Or.inr ⟨Or.inl (O.onCircle_refl O' x), h⟩⟩
  have hno : ∀ {z}, O.OnCircle O' y z → ¬ O.OnCircle O' x z := fun hz h =>
    hxy (O.onCircle_trans O' h (O.onCircle_symm O' hz))
  have h0 : ∀ z j, newPort O O' j ∈ (D.cutCircle x).toCobordism.cls (oldPort 2 z) ↔
      D.splitLabel x z = Sum.inl (decide (j = 0)) := fun z j => by
    rw [Cobordism.mem_cls]
    change D.cutLabel x (oldPort 2 z) = D.cutLabel x (newPort O O' j) ↔ _
    rw [cutLabel_oldPort, cutLabel_newPort]
  have hclosed : ∀ e, ((D.cutCircle x).capOff e).closed = 0 := fun e => by
    change D.closed + _ = 0
    rw [show D.closed = 0 from (congrArg (Multiset.map _) hc).trans (Multiset.map_zero _), zero_add,
      filter_false_of_mem, empty_val, Multiset.map_zero]
    intro K hK hall
    obtain ⟨p, -, rfl⟩ := mem_image.1 hK
    have : ∃ z, D.cutLabel x p = D.cutLabel x (oldPort 2 z) := by
      rcases Cobordism.exists_oldPort_or_newPort p with ⟨z, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨z, rfl⟩
      · rw [cutLabel_newPort]
        by_cases hj : j = 0
        · exact ⟨x, by rw [cutLabel_oldPort, splitLabel_self, decide_eq_true hj]⟩
        · exact ⟨y, by rw [cutLabel_oldPort, splitLabel, if_pos ((hx y).2 (Or.inr
            (O.onCircle_refl O' y))), decide_eq_false hj, decide_eq_false hxy]⟩
    obtain ⟨z, hz⟩ := this
    exact hall z ((Cobordism.mem_cls _).2 hz)
  have hr : ∀ e a b, ((D.cutCircle x).capOff e).rel.r a b ↔ O.OnCircle O' a b := fun e a b => by
    change D.cutLabel x (oldPort 2 a) = D.cutLabel x (oldPort 2 b) ↔ _
    rw [cutLabel_oldPort, cutLabel_oldPort]
    refine ⟨fun h => ?_, fun h => D.splitLabel_eq_of_onCircle x h⟩
    rcases (hrel a b).1 (D.rel_of_splitLabel_eq h) with hab | ⟨ha, hb⟩
    · exact hab
    · rw [splitLabel, splitLabel, if_pos ((hx a).2 ha), if_pos ((hx b).2 hb), Sum.inl.injEq,
        decide_eq_decide] at h
      rcases ha with ha | ha
      · exact O.onCircle_trans O' (O.onCircle_symm O' ha) (h.1 ha)
      · exact O.onCircle_trans O' (O.onCircle_symm O' ha)
          (hb.resolve_left fun hb => hno ha (h.2 hb))
  have hgen : ∀ e a, ((D.cutCircle x).capOff e).genus a = 0 := fun e a => by
    change D.cutGenus x (D.cutLabel x (oldPort 2 a)) = 0
    rw [cutLabel_oldPort, splitLabel]
    split_ifs
    · exact ite_eq_left_iff.2 fun _ => hg x
    · exact (Cobordism.sup_genus_cls _ a).trans (hg a)
  have hdot : ∀ e a, ((D.cutCircle x).capOff e).dots a =
      if O.OnCircle O' x a then e 0 else if O.OnCircle O' y a then e 1 else 0 := fun e a => by
    change D.cutDots x (D.cutLabel x (oldPort 2 a)) + _ = _
    rw [sum_filter, Fin.sum_univ_two, cutLabel_oldPort]
    simp only [h0]
    by_cases ha : D.rel.r x a
    · rw [splitLabel, if_pos ha]
      have hd : D.cutDots x (Sum.inl (decide (O.OnCircle O' x a))) = 0 :=
        ite_eq_left_iff.2 fun _ => rfl
      rw [hd]
      by_cases ha' : O.OnCircle O' x a
      · simp [ha']
      · simp [ha', ((hx a).1 ha).resolve_left ha']
    · have hd : D.cutDots x (Sum.inr (D.toCobordism.cls a)) = 0 :=
        Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
      rw [splitLabel, if_neg ha, hd]
      rw [if_neg fun h => ha ((hx a).2 (Or.inl h)), if_neg fun h => ha ((hx a).2 (Or.inr h))]
      simp
  constructor <;> refine ext' (hr _) (hgen _) (fun a => ?_) (hclosed _) <;> rw [hdot] <;>
    change _ = ite _ 1 0 <;> by_cases ha : O.OnCircle O' x a
  · simp [ha]
  · simp [ha]
  · rw [if_pos ha, if_neg fun h => hno h ha]
    rfl
  · rw [if_neg ha]
    rfl

/-- **A surface two degrees below the bare disks that joins two circles** is the sum of the disks
with a dot on the first and of those with a dot on the second. -/
theorem homMk_eq_add_of_degree_eq (R : Type) [CommRing R] (hc : C.closed = 0)
    (hd : C.degree + 2 = (bareDisks O O').toCobordism.degree) (hxy : ¬ O.OnCircle O' x y)
    (hr : C.rel.r x y) :
    Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) =
      Cob3Dotl.homMk R (disksDotAt O O' x) + Cob3Dotl.homMk R (disksDotAt O O' y) := by
  obtain ⟨hg, hrel⟩ := rel_iff_of_degree_eq C hc hd hxy hr
  obtain ⟨h₁, h₂⟩ := capOff_cutCircle_tube C hc hxy hg hrel
  rw [← h₁, ← h₂, ← Cob3Dotl.homMk_neckOff, neckOff_cutCircle]

end Tube

end FoamCat
