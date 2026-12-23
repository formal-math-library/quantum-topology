/-
Splittings of a chord diagram on strands and of its deframing.
-/
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.Shuffle
import Canon.Lemmas.Jacobi.SplitMap
import Canon.Lemmas.Kontsevich.Milnor.DeframedChords

/-!
# Splittings of a chord diagram on strands

A chord diagram with `d` chords on strands is given by the lists of the feet of its chords. A
splitting of the diagram divides its chords in two families, of `a` and of `b` chords, and numbers
the chords of each family in their order: it is a shuffle. This file describes the two parts of a
splitting by lists of feet. Making chords isolated commutes with this, so the splittings of the
deframing of a chord diagram are the pairs of deframings of the two parts.

## Main definitions and results

* `FurtherTheory.StringLinkIntegral.keepFeet`: the feet of a family of chords of a diagram.
* `FurtherTheory.StringLinkIntegral.shuffleWord`: the word shuffled from two words.
* `FurtherTheory.StringLinkIntegral.splitMap_ofFeet`: the splittings of a chord diagram.
* `FurtherTheory.StringLinkIntegral.splitMap_deframed`: the splittings of its deframing.
-/

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace Kontsevich Kontsevich.stringLinkIntegral

variable {m a b d : ℕ}

/-- The foot among `d` chords of a foot among the chords of a family. -/
def familyFoot (f : Fin a ↪ Fin d) : Fin a × Bool ↪ Fin d × Bool :=
  f.prodMap (Function.Embedding.refl Bool)

theorem familyFoot_apply (f : Fin a ↪ Fin d) (g : Fin a × Bool) :
    familyFoot f g = (f g.1, g.2) := rfl

/-- The feet of a family `f` of the chords of a diagram, along the strands. -/
def keepFeet (f : Fin a ↪ Fin d) (W : Fin m → List (Fin d × Bool)) :
    Fin m → List (Fin a × Bool) :=
  fun i => (W i).filterMap fun g => (Function.partialInv f g.1).map fun x => (x, g.2)

open Classical in
/-- The feet of a family are the feet of its chords, in their order. -/
theorem map_familyFoot_keepFeet (f : Fin a ↪ Fin d) (W : Fin m → List (Fin d × Bool)) (i : Fin m) :
    (keepFeet f W i).map (familyFoot f) = (W i).filter fun g => g.1 ∈ Set.range f := by
  unfold keepFeet
  induction W i with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨x, s⟩ := g
    by_cases hx : x ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hx
      simpa [Function.partialInv_left f.injective, List.filter_cons, familyFoot_apply] using ih
    · have h0 : Function.partialInv f x = none := by
        rw [Option.eq_none_iff_forall_ne_some]
        exact fun y hy => hx ⟨y, (f.injective.isPartialInv y x).mp hy⟩
      have h1 : ¬ ∃ y, f y = x := hx
      simpa [h0, List.filter_cons, h1] using ih

/-- A foot of a chord of a family lies on the strand of the foot of the chord. -/
theorem mem_keepFeet_iff {f : Fin a ↪ Fin d} {W : Fin m → List (Fin d × Bool)} {i : Fin m}
    {g : Fin a × Bool} : g ∈ keepFeet f W i ↔ familyFoot f g ∈ W i := by
  classical
  rw [← List.mem_map_of_injective (familyFoot f).injective, map_familyFoot_keepFeet,
    List.mem_filter, and_iff_left_iff_imp]
  exact fun _ => decide_eq_true ⟨g.1, rfl⟩

/-- The feet of a family of chords list every foot once. -/
theorem isFeetCode_keepFeet (f : Fin a ↪ Fin d) {W : Fin m → List (Fin d × Bool)}
    (hW : IsFeetCode W) : IsFeetCode (keepFeet f W) := by
  classical
  exact ⟨fun i => List.Nodup.of_map (familyFoot f)
      ((map_familyFoot_keepFeet f W i).symm ▸ (hW.1 i).filter _),
    fun i i' h _ hg hg' => hW.2.1 i i' h (mem_keepFeet_iff.mp hg) (mem_keepFeet_iff.mp hg'),
    fun g => (hW.2.2 (familyFoot f g)).imp fun _ => mem_keepFeet_iff.mpr⟩

/-- A chord of a family has both feet on one strand in the part exactly if it has in the whole
diagram. -/
theorem mem_selfChords_keepFeet_iff {f : Fin a ↪ Fin d} {W : Fin m → List (Fin d × Bool)}
    {x : Fin a} : x ∈ selfChords (keepFeet f W) ↔ f x ∈ selfChords W := by
  simp [selfChords, mem_keepFeet_iff, familyFoot_apply]

/-- The part of one colour of a chord diagram is the chord diagram of the chords of this colour. -/
theorem of_part_eq_ofFeet_keepFeet {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    (J : Finset (Fin d)) (c : Fin 2) (f : Fin a ↪ Fin d)
    (hf : ∀ j s, chordColouring W hW J (Sum.inr (j, s)) = c ↔ j ∈ Set.range f) :
    TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval)
        ((feetDiagram W hW).part (chordColouring W hW J)
          (isNodeColoring_chordColouring W hW J) c) = ofFeet (keepFeet f W) := by
  classical
  rw [ofFeet, dif_pos (isFeetCode_keepFeet f hW)]
  let E := (feetDiagram W hW).part (chordColouring W hW J) (isNodeColoring_chordColouring W hW J) c
  let e : (feetDiagram (keepFeet f W) (isFeetCode_keepFeet f hW)).L ≃ E.L :=
    Equiv.ofBijective (fun g => ⟨familyFoot f g, (hf _ _).mpr ⟨g.1, rfl⟩⟩)
      ⟨fun g g' h => (familyFoot f).injective (congrArg Subtype.val h), fun g => by
        obtain ⟨y, hy⟩ := (hf g.1.1 g.1.2).mp g.2
        exact ⟨(y, g.1.2), Subtype.ext (Prod.ext hy rfl)⟩⟩
  have : IsEmpty (feetDiagram (keepFeet f W) (isFeetCode_keepFeet f hW)).V := Fin.isEmpty
  have : IsEmpty E.V := ⟨fun v => Fin.elim0 v.1⟩
  refine of_iso (D := feetDiagram (keepFeet f W) (isFeetCode_keepFeet f hW)) (E := E)
    (Iso.of_pair (Equiv.equivOfIsEmpty _ _) e ?_ fun s => SiteKind.SameLegs.of_eq _ ?_)
  · rintro (⟨v, _⟩ | g)
    · exact Fin.elim0 v
    · apply (feetDiagram W hW).partIncl_injective fun a => chordColouring W hW J a = c
      exact (feetDiagram W hW).partIncl_restrictGraph_pair _
        ((isNodeColoring_chordColouring W hW J).isPart c) (Sum.inr (e g))
  · apply List.map_injective_iff.mpr Subtype.val_injective
    refine (map_val_filterMap_dite _ _).trans ?_
    refine Eq.trans ?_ (List.map_map ..).symm
    refine Eq.trans ?_ (map_familyFoot_keepFeet f W s).symm
    exact List.filter_congr fun g _ => decide_eq_decide.mpr (hf g.1 g.2)

/-- The places of the first family of a shuffle. -/
def leftPlaces (e : Fin a ⊕ Fin b ≃ Fin d) : Fin a ↪ Fin d :=
  Function.Embedding.inl.trans e.toEmbedding

/-- The places of the second family of a shuffle. -/
def rightPlaces (e : Fin a ⊕ Fin b ≃ Fin d) : Fin b ↪ Fin d :=
  Function.Embedding.inr.trans e.toEmbedding

theorem leftPlaces_apply (e : Fin a ⊕ Fin b ≃ Fin d) (i : Fin a) :
    leftPlaces e i = e (Sum.inl i) := rfl

theorem rightPlaces_apply (e : Fin a ⊕ Fin b ≃ Fin d) (j : Fin b) :
    rightPlaces e j = e (Sum.inr j) := rfl

/-- The word shuffled from two words. -/
def shuffleWord {X : Type*} (e : Fin a ⊕ Fin b ≃ Fin d) :
    (Fin a → X) × (Fin b → X) ≃ (Fin d → X) :=
  (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) X).symm.trans (Equiv.arrowCongr e (Equiv.refl X))

theorem shuffleWord_leftPlaces {X : Type*} (e : Fin a ⊕ Fin b ≃ Fin d)
    (q : (Fin a → X) × (Fin b → X)) (i : Fin a) : shuffleWord e q (leftPlaces e i) = q.1 i := by
  simp only [shuffleWord, leftPlaces_apply, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Function.comp_apply, e.symm_apply_apply]
  rfl

theorem shuffleWord_rightPlaces {X : Type*} (e : Fin a ⊕ Fin b ≃ Fin d)
    (q : (Fin a → X) × (Fin b → X)) (j : Fin b) : shuffleWord e q (rightPlaces e j) = q.2 j := by
  simp only [shuffleWord, rightPlaces_apply, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Function.comp_apply, e.symm_apply_apply]
  rfl

/-- A product over the places is the product of the products over the two families of a
shuffle. -/
theorem prod_eq_mul_places {R : Type*} [CommMonoid R] (e : Fin a ⊕ Fin b ≃ Fin d) (g : Fin d → R) :
    ∏ j, g j = (∏ i, g (leftPlaces e i)) * ∏ j, g (rightPlaces e j) := by
  rw [← e.prod_comp, Fintype.prod_sum_type]
  rfl

/-- A place belongs to the second family exactly if it does not belong to the first. -/
theorem mem_range_rightPlaces_iff (e : Fin a ⊕ Fin b ≃ Fin d) (j : Fin d) :
    j ∈ Set.range (rightPlaces e) ↔ j ∉ Finset.univ.map (leftPlaces e) := by
  obtain ⟨x | x, rfl⟩ := e.surjective j
  · simp [leftPlaces_apply, rightPlaces_apply]
  · simp [leftPlaces_apply, rightPlaces_apply]

/-- The sets of places are the first families of the shuffles. -/
theorem sum_finset_eq_sum_shuffles {M : Type*} [AddCommMonoid M] (G : Finset (Fin d) → M) :
    ∑ J, G J = ∑ p ∈ Finset.antidiagonal d, ∑ e ∈ shuffles p.1 p.2 d,
      G (Finset.univ.map (leftPlaces e)) := by
  classical
  rw [← Finset.powerset_univ, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p =>
      ∑ J ∈ Finset.powersetCard p.1 (Finset.univ : Finset (Fin d)), G J)]
  refine Finset.sum_congr rfl fun p hp => Eq.symm ?_
  have hd := Finset.mem_antidiagonal.mp hp
  refine Finset.sum_bij (fun e _ => Finset.univ.map (leftPlaces e)) (fun e _ => ?_)
    (fun e he e' he' h => ?_) (fun J hJ => ?_) fun _ _ => rfl
  · rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
  · obtain ⟨h1, h2⟩ := mem_shuffles.mp he
    obtain ⟨h1', h2'⟩ := mem_shuffles.mp he'
    have hl : Set.range (leftPlaces e) = Set.range (leftPlaces e') := by
      have h3 := congrArg (fun J : Finset (Fin d) => (J : Set (Fin d))) h
      simpa using h3
    have hr : Set.range (rightPlaces e) = Set.range (rightPlaces e') := by
      ext j
      rw [mem_range_rightPlaces_iff, mem_range_rightPlaces_iff, h]
    have hl' := (StrictMono.range_inj h1 h1').mp hl
    have hr' := (StrictMono.range_inj h2 h2').mp hr
    exact Equiv.ext fun x => by
      rcases x with x | x
      · exact congrFun hl' x
      · exact congrFun hr' x
  · obtain ⟨-, hJ⟩ := Finset.mem_powersetCard.mp hJ
    have hJ' : Jᶜ.card = p.2 := by
      rw [Finset.card_compl, Fintype.card_fin, hJ]
      omega
    refine ⟨finSumEquivOfFinset hJ hJ', mem_shuffles.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      simpa only [finSumEquivOfFinset_inl] using (J.orderEmbOfFin hJ).strictMono hij
    · intro i j hij
      simpa only [finSumEquivOfFinset_inr] using (Jᶜ.orderEmbOfFin hJ').strictMono hij
    · apply Finset.coe_injective
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
      refine Eq.trans ?_ (Finset.range_orderEmbOfFin J hJ)
      exact congrArg Set.range (funext fun i => finSumEquivOfFinset_inl hJ hJ' i)

/-- **The splittings of a chord diagram on strands** are the pairs of diagrams of the two families
of its chords, for all shuffles. -/
theorem splitMap_ofFeet {M : Type*} [AddCommGroup M] [Module ℂ M]
    (β : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ]
      TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ] M)
    {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W) :
    splitMap (intervals_ne_circledAsterisk m) β (ofFeet W) =
      ∑ p ∈ Finset.antidiagonal d, ∑ e ∈ shuffles p.1 p.2 d,
        β (ofFeet (keepFeet (leftPlaces e) W)) (ofFeet (keepFeet (rightPlaces e) W)) := by
  rw [ofFeet, dif_pos hW, splitMap_of, splitSum, sum_colourings_feetDiagram W hW fun c h =>
    β (TangleSpace.of ℂ _ ((feetDiagram W hW).part c h 0))
      (TangleSpace.of ℂ _ ((feetDiagram W hW).part c h 1)), sum_finset_eq_sum_shuffles]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ => ?_
  rw [of_part_eq_ofFeet_keepFeet hW _ 0 (leftPlaces e) fun j s => ?_,
    of_part_eq_ofFeet_keepFeet hW _ 1 (rightPlaces e) fun j s => ?_]
  · exact (chordColouring_eq_one_iff W hW _ j s).trans (mem_range_rightPlaces_iff e j).symm
  · exact (chordColouring_eq_zero_iff W hW _ j s).trans (by simp)

/-- The feet of a family of chords, when the chords of a set are made isolated. -/
theorem keepFeet_isolated (f : Fin a ↪ Fin d) (W : Fin m → List (Fin d × Bool))
    (S : Finset (Fin d)) :
    keepFeet f (isolated W S) = isolated (keepFeet f W) (S.preimage f f.injective.injOn) := by
  funext i
  unfold keepFeet isolated
  beta_reduce
  rw [List.filterMap_append]
  generalize W i = l
  congr 1
  · induction l with
    | nil => rfl
    | cons g l ih =>
      obtain ⟨x, s⟩ := g
      by_cases hx : ∃ y, f y = x
      · obtain ⟨y, rfl⟩ := hx
        by_cases hS : f y ∈ S <;> cases s <;>
          simpa [hS, List.filter_cons, Function.partialInv_left f.injective] using ih
      · have h0 : Function.partialInv f x = none := by
          rw [Option.eq_none_iff_forall_ne_some]
          exact fun y hy => hx ⟨y, (f.injective.isPartialInv y x).mp hy⟩
        by_cases hS : x ∈ S <;> cases s <;> simpa [hS, List.filter_cons, h0] using ih
  · induction l with
    | nil => rfl
    | cons g l ih =>
      obtain ⟨x, s⟩ := g
      by_cases hx : ∃ y, f y = x
      · obtain ⟨y, rfl⟩ := hx
        by_cases hS : f y ∈ S <;>
          simpa [hS, List.filter_cons, Function.partialInv_left f.injective] using ih
      · have h0 : Function.partialInv f x = none := by
          rw [Option.eq_none_iff_forall_ne_some]
          exact fun y hy => hx ⟨y, (f.injective.isPartialInv y x).mp hy⟩
        by_cases hS : x ∈ S <;> simpa [hS, List.filter_cons, h0] using ih

/-- A set of places is made of its places in the two families of a shuffle. -/
theorem map_preimage_union (e : Fin a ⊕ Fin b ≃ Fin d) (S : Finset (Fin d)) :
    (S.preimage (leftPlaces e) (leftPlaces e).injective.injOn).map (leftPlaces e) ∪
      (S.preimage (rightPlaces e) (rightPlaces e).injective.injOn).map (rightPlaces e) = S := by
  ext j
  obtain ⟨x | x, rfl⟩ := e.surjective j <;> simp [leftPlaces_apply, rightPlaces_apply]

/-- The places of the two families of a shuffle are different. -/
theorem disjoint_map_places (e : Fin a ⊕ Fin b ≃ Fin d) (S : Finset (Fin a)) (T : Finset (Fin b)) :
    Disjoint (S.map (leftPlaces e)) (T.map (rightPlaces e)) := by
  rw [Finset.disjoint_left]
  rintro _ hx hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hy
  exact Sum.inr_ne_inl (e.injective hj)

/-- **The splittings of the deframing of a chord diagram** are the pairs of the deframings of the
diagrams of the two families of its chords. -/
theorem splitMap_deframed {M : Type*} [AddCommGroup M] [Module ℂ M]
    (β : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ]
      TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ] M)
    {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W) :
    splitMap (intervals_ne_circledAsterisk m) β (deframed W) =
      ∑ p ∈ Finset.antidiagonal d, ∑ e ∈ shuffles p.1 p.2 d,
        β (deframed (keepFeet (leftPlaces e) W)) (deframed (keepFeet (rightPlaces e) W)) := by
  have h1 : splitMap (intervals_ne_circledAsterisk m) β (deframed W) =
      ∑ S ∈ (selfChords W).powerset, (-1 : ℂ) ^ S.card •
        ∑ p ∈ Finset.antidiagonal d, ∑ e ∈ shuffles p.1 p.2 d,
          β (ofFeet (isolated (keepFeet (leftPlaces e) W)
              (S.preimage (leftPlaces e) (leftPlaces e).injective.injOn)))
            (ofFeet (isolated (keepFeet (rightPlaces e) W)
              (S.preimage (rightPlaces e) (rightPlaces e).injective.injOn))) := by
    unfold deframed
    rw [map_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [map_smul, splitMap_ofFeet β (isFeetCode_isolated hW (Finset.mem_powerset.mp hS))]
    simp only [keepFeet_isolated]
  rw [h1]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold deframed
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun S => (S.preimage (leftPlaces e) (leftPlaces e).injective.injOn,
      S.preimage (rightPlaces e) (rightPlaces e).injective.injOn))
    (fun q => q.1.map (leftPlaces e) ∪ q.2.map (rightPlaces e)) (fun S hS => ?_) (fun q hq => ?_)
    (fun S _ => map_preimage_union e S) (fun q _ => ?_) fun S _ => ?_
  · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    constructor <;> intro x hx <;> simp only [Finset.mem_preimage] at hx <;>
      exact mem_selfChords_keepFeet_iff.mpr (Finset.mem_powerset.mp hS hx)
  · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
    rw [Finset.mem_powerset]
    refine Finset.union_subset (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact mem_selfChords_keepFeet_iff.mp (hq.1 hy)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact mem_selfChords_keepFeet_iff.mp (hq.2 hy)
  · refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun x => ?_) <;>
      simp only [Finset.mem_preimage, Finset.mem_union, Finset.mem_map']
    · refine or_iff_left fun hx => ?_
      obtain ⟨y, -, hy⟩ := Finset.mem_map.mp hx
      exact Sum.inr_ne_inl (e.injective hy)
    · refine or_iff_right fun hx => ?_
      obtain ⟨y, -, hy⟩ := Finset.mem_map.mp hx
      exact Sum.inl_ne_inr (e.injective hy)
  · have hcard : S.card = (S.preimage (leftPlaces e) (leftPlaces e).injective.injOn).card +
        (S.preimage (rightPlaces e) (rightPlaces e).injective.injOn).card := by
      conv_lhs => rw [← map_preimage_union e S]
      rw [Finset.card_union_of_disjoint (disjoint_map_places e _ _), Finset.card_map,
        Finset.card_map]
    rw [hcard, pow_add, mul_comm]

end FurtherTheory.StringLinkIntegral

end
