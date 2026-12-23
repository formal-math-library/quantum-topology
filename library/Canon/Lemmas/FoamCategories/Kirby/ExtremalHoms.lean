/-
The morphisms of the top degree between two shifted smoothings.
-/
import Canon.Lemmas.BarNatan.SaddleRigid
import Canon.Lemmas.FoamCategories.Kirby.DiskTorsionFree

/-!
# Morphisms of the top degree

The disks without dots, one bounded by each circle of the boundary curve of two smoothings, have
the greatest degree among the families of dotted disks between them.  So the morphisms of that
degree between shifted smoothings are the multiples of this one family, freely.  Births of
circles, saddles between pairings that differ in two arcs, and endomorphisms of pairings are the
three cases met in movies.

## Main results

* `FoamCat.exists_free_generator`: one free generator in the top degree.
* `FoamCat.exists_free_generator_of_pair_eq`: equal pairings, with new circles at the top.
-/

open CategoryTheory BarNatan Finset

namespace FoamCat

variable {k : ℕ}

/-- The disks without dots between two smoothings. -/
abbrev bareDisks (O O' : Smoothing k) : DottedCobordism O O' :=
  DottedCobordism.disks O O' (fun _ => 0) fun _ _ _ => rfl

/-- The number of circles through boundary points of the closed curve of two smoothings. -/
abbrev arcCircles (O O' : Smoothing k) : ℕ :=
  #((univ : Finset (Fin k)).image fun i => univ.filter (O.SameCircle O' i))

/-- The degree of a family of disks: the circles, less half the points and twice the dots. -/
theorem deg_disks (O O' : Smoothing k) (δ : Port O O' → ℕ)
    (hδ : ∀ x y, O.OnCircle O' x y → δ x = δ y) :
    (DottedCobordism.disks O O' δ hδ).deg =
      arcCircles O O' + Fintype.card O.Loop + Fintype.card O'.Loop -
        #{i : Fin k | Even (i : ℕ)} -
        2 * ((∑ r ∈ univ.image diskCls, r.sup δ : ℕ) : ℤ) := by
  set C := DottedCobordism.disks O O' δ hδ
  have hcls : (C.weigh 1).cls = diskCls := funext fun x => by
    ext y
    simp only [Cobordism.cls, mem_filter, mem_univ, true_and]
    exact Iff.rfl
  have hgen : (C.weigh 1).genus = δ := funext fun x => (Nat.zero_add _).trans (Nat.one_mul _)
  have hclosed : (C.weigh 1).closed = 0 := rfl
  rw [DottedCobordism.deg_eq_degree]
  unfold DottedCobordism.degree Cobordism.degree
  rw [(C.weigh 1).sum_partWeight univ fun _ _ y _ => mem_univ y, hcls, hgen, hclosed,
    Multiset.map_zero, Multiset.sum_zero, add_zero]
  simp only [mem_univ, filter_true, and_true, card_univ, Fintype.card_sum]
  have hsplit : #((univ : Finset (Port O O')).image diskCls) =
      arcCircles O O' + (Fintype.card O.Loop + Fintype.card O'.Loop) := by
    have hu : (univ : Finset (Port O O')).image diskCls =
        ((univ : Finset (Fin k)).image fun i => diskCls (O := O) (O' := O') (Sum.inl i)) ∪
          ((univ : Finset (O.Loop ⊕ O'.Loop)).image fun l => diskCls (Sum.inr l)) := by
      ext r
      simp only [mem_union, mem_image, mem_univ, true_and, Sum.exists]
    rw [hu, card_union_of_disjoint,
      card_image_of_injective (f := fun l : O.Loop ⊕ O'.Loop => diskCls (Sum.inr l)), card_univ,
      Fintype.card_sum]
    · congr 1
      refine card_nbij' (fun r => univ.filter fun j => Sum.inl j ∈ r)
        (fun r => r.image Sum.inl) ?_ ?_ ?_ ?_
      all_goals
        intro r hr
        simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hr
        obtain ⟨i, rfl⟩ := hr
      · exact mem_image.2 ⟨i, mem_univ _, filter_congr fun j _ =>
          ⟨fun h => (mem_filter.2 ⟨mem_univ _, h⟩ :
            Sum.inl j ∈ diskCls (O := O) (O' := O') (Sum.inl i)),
            fun h => (mem_filter.1 h).2⟩⟩
      · refine mem_image.2 ⟨i, mem_univ _, ?_⟩
        ext (j | l)
        · simp [diskCls, Smoothing.OnCircle]
        · simp [diskCls, Smoothing.OnCircle]
      · ext (j | l)
        · simp
        · simp [diskCls, Smoothing.OnCircle]
      · ext j
        simp
    · exact fun l m h => diskCls_eq_iff.1 h
    · simp only [disjoint_left, mem_image, mem_univ, true_and]
      rintro _ ⟨i, rfl⟩ ⟨l, h⟩
      exact diskCls_eq_iff.1 h
  rw [hsplit]
  push_cast
  ring

/-- The disks without dots have the degree of their circles. -/
theorem deg_bareDisks (O O' : Smoothing k) :
    (bareDisks O O').deg =
      arcCircles O O' + Fintype.card O.Loop + Fintype.card O'.Loop -
        #{i : Fin k | Even (i : ℕ)} := by
  rw [deg_disks, sum_eq_zero fun r _ => (show r.sup (fun _ : Port O O' => 0) = 0 from
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)), Nat.cast_zero, mul_zero, sub_zero]

/-- Disks of the degree of the bare disks carry no dot. -/
theorem eq_bareDisks_of_deg_eq {O O' : Smoothing k} {C : DottedCobordism O O'} (hC : C.IsDisks)
    (h : C.deg = (bareDisks O O').deg) : C = bareDisks O O' := by
  obtain ⟨δ, hδ, -, rfl⟩ := (DottedCobordism.isDisks_iff C).1 hC
  rw [deg_disks, deg_bareDisks] at h
  have h0 : ∑ r ∈ univ.image diskCls, r.sup δ = 0 := by omega
  have hd : δ = fun _ => 0 := funext fun x => Nat.eq_zero_of_le_zero
    ((le_sup (f := δ) (mem_filter.2 ⟨mem_univ _, O.onCircle_refl O' x⟩)).trans_eq
      (sum_eq_zero_iff.1 h0 _ (mem_image_of_mem _ (mem_univ x))))
  subst hd
  rfl

variable {R : Type} [CommRing R]

/-- **The disks without dots generate the top degree**: if the shifts differ by their degree,
every morphism is a multiple of their class, in exactly one way. -/
theorem exists_generator_bareDisks (X Y : ShiftedDotted R k)
    (h : X.shift - Y.shift = (bareDisks X.smoothing Y.smoothing).deg) :
    ∃ D : X ⟶ Y, D.hom = Cob3Dotl.homMk R (bareDisks X.smoothing Y.smoothing) ∧
      (∀ f : X ⟶ Y, ∃ c : R, f = c • D) ∧ ∀ c : R, c • D = 0 → c = 0 := by
  set O := X.smoothing
  set O' := Y.smoothing
  let z : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O' := Cob3Dotl.homMk R (bareDisks O O')
  have hz : z ∈ Cob3Dotl.shiftedHom R X.obj Y.obj := by
    have h1 := Cob3Dotl.homMk_mem_homogeneous (R := R) (bareDisks O O')
    rw [← h] at h1
    exact h1
  refine ⟨ShiftedDotted.homMk R z hz, rfl, fun f => ?_, fun c hc => ?_⟩
  · let P : (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') →ₗ[R] _ :=
      Cob3Dotl.degPart R (X.shift - Y.shift)
    have hf : P f.hom = f.hom := by
      refine Cob3Dotl.degPart_of_mem R ?_
      have h1 := f.property
      change f.hom ∈ Cob3Dotl.shiftedHom R X.obj Y.obj at h1
      unfold Cob3Dotl.shiftedHom at h1
      rw [Cob3Dotl.homogeneous_eq_homDeg] at h1
      exact h1
    have key : ∀ g : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O', ∃ c : R, P g = c • z := by
      intro g
      refine Submodule.span_induction (p := fun g _ => ∃ c : R, P g = c • z) ?_ ⟨0, by simp⟩ ?_ ?_
        (Cob3Dotl.mem_span_isDisks R g)
      · rintro _ ⟨C, hC, rfl⟩
        by_cases hdeg : C.degree = X.shift - Y.shift
        · refine ⟨1, ?_⟩
          have hC' : C = bareDisks O O' := eq_bareDisks_of_deg_eq hC
            ((DottedCobordism.deg_eq_degree C).trans (hdeg.trans h))
          rw [one_smul]
          show P _ = Cob3Dotl.homMk R (bareDisks O O')
          rw [← hC']
          exact Cob3Dotl.degPart_of_mem R (hdeg ▸ Cob3Dotl.homMk_mem_homDeg R C)
        · refine ⟨0, ?_⟩
          rw [zero_smul]
          exact Cob3Dotl.degPart_of_mem_of_ne R (Cob3Dotl.homMk_mem_homDeg R C) hdeg
      · rintro g g' _ _ ⟨c, hc⟩ ⟨c', hc'⟩
        exact ⟨c + c', by rw [map_add, hc, hc', add_smul]⟩
      · rintro r g _ ⟨c, hc⟩
        exact ⟨r * c, by rw [map_smul, hc, smul_smul]⟩
    obtain ⟨c, hc⟩ := key f.hom
    exact ⟨c, WideSubcategory.hom_ext _ (hf.symm.trans hc)⟩
  · exact smul_homMk_disks_eq_zero (fun _ => 0) (fun _ _ _ => rfl) R (fun _ => Nat.zero_le 1)
      (congrArg InducedWideCategory.Hom.hom hc)

/-- **One free generator in the top degree**: if the shifts differ by the degree of the disks
without dots, every morphism is a multiple of one morphism, in exactly one way. -/
theorem exists_free_generator (X Y : ShiftedDotted R k)
    (h : X.shift - Y.shift = (bareDisks X.smoothing Y.smoothing).deg) :
    ∃ D : X ⟶ Y, (∀ f : X ⟶ Y, ∃ c : R, f = c • D) ∧ ∀ c : R, c • D = 0 → c = 0 :=
  (exists_generator_bareDisks X Y h).imp fun _ => And.right

/-- Half of the boundary points of a smoothing are even. -/
theorem two_mul_card_even (O : Smoothing k) : 2 * #{i : Fin k | Even (i : ℕ)} = k := by
  have h := O.card_filter_eq_two_mul (fun _ => True) fun _ _ => trivial
  simpa using h.symm

/-- Equal pairings have a circle for each arc. -/
theorem two_mul_arcCircles_of_pair_eq {O O' : Smoothing k} (h : O.pair = O'.pair) :
    2 * arcCircles O O' = k := by
  have hfilter : ∀ i, univ.filter (O.SameCircle O' i) = {i, O.pair i} := fun i => by
    ext j
    rw [mem_filter, Smoothing.sameCircle_congr (O₂ := O) (O₂' := O) (fun _ => rfl)
      (fun q => (congrFun h q).symm), O.sameCircle_self_iff]
    simp
  have h2 := card_eq_sum_card_image (fun i => univ.filter (O.SameCircle O' i))
    (univ : Finset (Fin k))
  rw [card_univ, Fintype.card_fin] at h2
  rw [sum_congr rfl (g := fun _ => 2) fun r hr => ?_, sum_const, smul_eq_mul] at h2
  · change 2 * #((univ : Finset (Fin k)).image fun i => univ.filter (O.SameCircle O' i)) = k
    omega
  obtain ⟨i, -, rfl⟩ := mem_image.1 hr
  refine (congrArg card (show _ = ({i, O.pair i} : Finset (Fin k)) from ?_)).trans
    (card_pair (O.pair_ne i).symm)
  ext j
  rw [mem_filter, hfilter, hfilter]
  constructor
  · exact fun hj => hj.2 ▸ mem_insert_self j _
  · intro hj
    rcases mem_insert.1 hj with rfl | hj
    · exact ⟨mem_univ _, rfl⟩
    · rw [mem_singleton.1 hj, O.pair_pair, pair_comm]
      exact ⟨mem_univ _, rfl⟩

/-- **Equal pairings, with further circles**: a circle born at the top or dying at the bottom
raises the degree by one. -/
theorem exists_free_generator_of_pair_eq (X Y : ShiftedDotted R k)
    (hp : X.smoothing.pair = Y.smoothing.pair)
    (hs : X.shift - Y.shift =
      Fintype.card X.smoothing.Loop + Fintype.card Y.smoothing.Loop) :
    ∃ D : X ⟶ Y, (∀ f : X ⟶ Y, ∃ c : R, f = c • D) ∧ ∀ c : R, c • D = 0 → c = 0 := by
  refine exists_free_generator X Y ?_
  rw [hs, deg_bareDisks]
  have h1 := two_mul_arcCircles_of_pair_eq hp
  have h2 := two_mul_card_even X.smoothing
  omega

/-- Different pairings have fewer circles than arcs. -/
theorem two_mul_arcCircles_lt_of_ne {O O' : Smoothing k} (hne : O.pair ≠ O'.pair) :
    2 * arcCircles O O' < k := by
  have eqv := Smoothing.sameCircle_equivalence O O'
  set φ : Fin k → Finset (Fin k) := fun i => univ.filter (O.SameCircle O' i)
  have hφ : ∀ i j, φ i = φ j ↔ O.SameCircle O' i j := fun i j => by
    refine ⟨fun e => ?_, fun e => filter_congr fun z _ =>
      ⟨eqv.trans (eqv.symm e), eqv.trans e⟩⟩
    have hj : j ∈ φ j := mem_filter.2 ⟨mem_univ _, eqv.refl j⟩
    rw [← e] at hj
    exact (mem_filter.1 hj).2
  -- at most one circle for two arcs, and fewer
  have hge : ∀ r ∈ univ.image φ, 2 ≤ #{j : Fin k | φ j = r} := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := mem_image.1 hr
    refine (card_pair (O.pair_ne i).symm).ge.trans (card_le_card fun j hj => ?_)
    rcases mem_insert.1 hj with rfl | hj
    · exact mem_filter.2 ⟨mem_univ _, rfl⟩
    · obtain rfl := mem_singleton.1 hj
      exact mem_filter.2 ⟨mem_univ _, (hφ _ _).2 (eqv.symm (O.sameCircle_pair O' i))⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
  have hthree : 3 ≤ #{j : Fin k | φ j = φ i₀} := by
    refine le_trans (le_of_eq ?_) (card_le_card
      (s := {i₀, O.pair i₀, O'.pair i₀}) fun j hj => mem_filter.2 ⟨mem_univ _, ?_⟩)
    · rw [card_insert_of_notMem (by simp [(O.pair_ne i₀).symm, (O'.pair_ne i₀).symm]),
        card_pair hi₀]
    · simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · rfl
      · exact (hφ _ _).2 (eqv.symm (O.sameCircle_pair O' i₀))
      · exact (hφ _ _).2 (eqv.symm (O.sameCircle_pair' O' i₀))
  have hsum := card_eq_sum_card_image φ (univ : Finset (Fin k))
  rw [card_univ, Fintype.card_fin] at hsum
  have hlt := sum_lt_sum hge ⟨φ i₀, mem_image_of_mem _ (mem_univ i₀), hthree⟩
  rw [sum_const, smul_eq_mul, ← hsum] at hlt
  change 2 * #((univ : Finset (Fin k)).image φ) < k
  omega

/-- Two pairings have at most one circle for each arc. -/
theorem two_mul_arcCircles_le (O O' : Smoothing k) : 2 * arcCircles O O' ≤ k := by
  by_cases h : O.pair = O'.pair
  · exact (two_mul_arcCircles_of_pair_eq h).le
  · exact (two_mul_arcCircles_lt_of_ne h).le

/-- Pairings that differ in two arcs have one circle less than arcs. -/
theorem two_mul_arcCircles_of_two_arcs {O O' : Smoothing k} {a b : Fin k}
    (hne : O.pair ≠ O'.pair)
    (h : ∀ i, i ≠ a → i ≠ O.pair a → i ≠ b → i ≠ O.pair b → O'.pair i = O.pair i) :
    2 * arcCircles O O' + 2 = k := by
  have eqv := Smoothing.sameCircle_equivalence O O'
  set φ : Fin k → Finset (Fin k) := fun i => univ.filter (O.SameCircle O' i)
  have hφ : ∀ i j, φ i = φ j ↔ O.SameCircle O' i j := fun i j => by
    refine ⟨fun e => ?_, fun e => filter_congr fun z _ =>
      ⟨eqv.trans (eqv.symm e), eqv.trans e⟩⟩
    have hj : j ∈ φ j := mem_filter.2 ⟨mem_univ _, eqv.refl j⟩
    rw [← e] at hj
    exact (mem_filter.1 hj).2
  have hlt := two_mul_arcCircles_lt_of_ne hne
  change 2 * #((univ : Finset (Fin k)).image φ) < k at hlt
  -- the arcs away from the four points are circles by themselves
  set S : Finset (Fin k) := {a, O.pair a, b, O.pair b}
  have hS : ∀ i, i ∉ S → O'.pair i = O.pair i ∧ O.pair i ∉ S := by
    intro i hi
    simp only [S, mem_insert, mem_singleton, not_or] at hi ⊢
    refine ⟨h i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2, fun e => hi.2.1 ?_, fun e => hi.1 ?_,
      fun e => hi.2.2.2 ?_, fun e => hi.2.2.1 ?_⟩ <;>
    · have := congrArg O.pair e
      simpa [O.pair_pair] using this
  have hout : ∀ i, i ∉ S → ∀ j, O.SameCircle O' i j → j = i ∨ j = O.pair i := by
    intro i hi j hj
    have ht : O.turn O' i = i := by
      rw [Smoothing.turn, (hS _ (hS i hi).2).1, O.pair_pair]
    obtain ⟨n, rfl | rfl⟩ := hj
    · exact Or.inl (Function.iterate_fixed ht _)
    · exact Or.inr (congrArg O.pair (Function.iterate_fixed ht _))
  have hb : Sᶜ.card ≤ 2 * #(Sᶜ.image φ) := by
    refine card_le_mul_card_image _ _ fun r hr => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hr
    refine (card_le_card (t := {i, O.pair i}) fun j hj => ?_).trans card_le_two
    rcases hout i (mem_compl.1 hi) j ((hφ _ _).1 (mem_filter.1 hj).2.symm) with rfl | rfl <;> simp
  have ha : insert (φ a) (Sᶜ.image φ) ⊆ univ.image φ :=
    insert_subset (mem_image_of_mem _ (mem_univ a)) (image_subset_image (subset_univ _))
  have hna : φ a ∉ Sᶜ.image φ := fun hr => by
    obtain ⟨i, hi, e⟩ := mem_image.1 hr
    have hiS := mem_compl.1 hi
    rcases hout i hiS a ((hφ _ _).1 e) with rfl | e'
    · exact hiS (mem_insert_self _ _)
    · exact (hS i hiS).2 (e' ▸ mem_insert_self _ _)
  have hc := card_le_card ha
  rw [card_insert_of_notMem hna] at hc
  have hS4 : S.card ≤ 4 := card_le_four
  have hcompl := card_compl S
  rw [Fintype.card_fin] at hcompl
  have hev := two_mul_card_even O
  change 2 * #((univ : Finset (Fin k)).image φ) + 2 = k
  omega

end FoamCat
