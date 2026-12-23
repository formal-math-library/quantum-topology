/-
Dotted cobordisms that commute with all dots, and dots pushed through planar diagrams.
-/
import Canon.Lemmas.BarNatan.DottedHandle
import Canon.Lemmas.BarNatan.DottedPlanarMap

/-!
# Renamings are rigid

An invertible dotted cobordism of a smoothing to itself that commutes with every single dot is
the product cobordism: the dot on a loop follows the component of that loop.  In a planar arc
diagram without closed arcs every component of the product cobordism over a composed smoothing
contains a port of a hole, so every single dot comes from a single dot in a hole.  Together these
make natural isomorphisms between iterated operations of diagrams unique.

## Main results

* `FoamCat.eq_id_of_comm_addDots`: an invertible cobordism commuting with dots is the identity.
* `FoamCat.exists_dotMap_eq_addDots`: every dot comes from a hole.
-/

open BarNatan Finset
open BarNatan.Cobordism (keepPort lowPort upPort)

noncomputable section

namespace FoamCat

variable {k : ℕ}

/-- The product cobordism with one dot on the component of the port `x`. -/
def dotAt (O : Smoothing k) (x : Port O O) : DottedCobordism O O :=
  (DottedCobordism.id O).addDots x 1

/-- The dots of the product cobordism with one dot. -/
theorem dots_dotAt (O : Smoothing k) (x y : Port O O) :
    (dotAt O x).dots y = if (Cobordism.id O).rel.r x y then 1 else 0 := by
  change 0 + _ = _
  rw [Nat.zero_add]
  exact if_congr Iff.rfl rfl rfl

section Invertible

variable {O : Smoothing k} {C C' : DottedCobordism O O}

/-- Two invertible cobordisms on one smoothing whose components are curtains and cylinders carry
neither handles nor dots. -/
theorem weigh_genus_eq_zero {M M' : Cobordism O O}
    (hM : ∀ x y, M.rel.r x y ↔ (Cobordism.id O).rel.r x y)
    (hM' : ∀ x y, M'.rel.r x y ↔ (Cobordism.id O).rel.r x y)
    (hc : M.closed = 0) (hc' : M'.closed = 0) (h : M.comp M' = Cobordism.id O) (x : Port O O) :
    M.genus x = 0 := by
  have deg : ∀ N : Cobordism O O, (∀ x y, N.rel.r x y ↔ (Cobordism.id O).rel.r x y) →
      N.closed = 0 → N.degree = -(∑ r ∈ univ.image N.cls, 2 * ((r.sup N.genus : ℕ) : ℤ)) := by
    intro N hN hn
    unfold Cobordism.degree
    rw [hn, Multiset.map_zero, Multiset.sum_zero, add_zero, ← sum_neg_distrib]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨y, -, rfl⟩ := mem_image.1 hr
    have hcls : N.cls y = (Cobordism.id O).cls y := filter_congr fun z _ => hN y z
    have h0 := Cobordism.partWeight_id_cls O y
    rw [hcls, show ((Cobordism.id O).cls y).sup N.genus =
      0 + ((Cobordism.id O).cls y).sup N.genus from (Nat.zero_add _).symm,
      DottedCobordism.partWeight_add, h0, zero_sub, Nat.zero_add]
  have hsum := congrArg Cobordism.degree h
  rw [Cobordism.degree_comp, Cobordism.degree_id, deg M hM hc, deg M' hM' hc'] at hsum
  have h1 : 0 ≤ ∑ r ∈ univ.image M'.cls, 2 * ((r.sup M'.genus : ℕ) : ℤ) :=
    sum_nonneg fun r _ => by positivity
  have h2 : 2 * (((M.cls x).sup M.genus : ℕ) : ℤ) ≤
      ∑ r ∈ univ.image M.cls, 2 * ((r.sup M.genus : ℕ) : ℤ) :=
    single_le_sum (f := fun r : Finset (Port O O) => 2 * ((r.sup M.genus : ℕ) : ℤ))
      (fun r _ => by positivity)
      (mem_image_of_mem _ (mem_univ x))
  rw [M.sup_genus_cls] at h2
  omega

/-- An invertible dotted cobordism has no closed component. -/
theorem closed_eq_zero_of_comp_eq_id (h : C.comp C' = DottedCobordism.id O) :
    C.closed = 0 ∧ C'.closed = 0 := by
  have h1 : Multiset.card (C.comp C').closed = Multiset.card (DottedCobordism.id O).closed := by
    rw [h]
  unfold DottedCobordism.comp at h1
  change _ = Multiset.card (0 : Multiset (ℕ × ℕ)) at h1
  simp only [Multiset.card_add] at h1
  rw [Multiset.card_zero] at h1
  exact ⟨Multiset.card_eq_zero.1 (by omega), Multiset.card_eq_zero.1 (by omega)⟩

/-- The ports at the bottom of an invertible cobordism that share a component share one in the
product cobordism, and the bottom carries no dot. -/
theorem of_comp_eq_id_left (h : C.comp C' = DottedCobordism.id O) {p q : Port O O}
    (hp : keepPort O p = lowPort O p) (hq : keepPort O q = lowPort O q) :
    (C.rel.r p q → (Cobordism.id O).rel.r p q) ∧ C.dots p = 0 := by
  have asLow_low : ∀ p : Port O O, p ∈ Cobordism.asLow (lowPort O p) := by
    rintro (i | l | l) <;> rfl
  constructor
  · intro hr
    have h1 : (C.comp C').rel.r p q := by
      change (C.toCobordism.glue C'.toCobordism).r (keepPort O p) (keepPort O q)
      rw [hp, hq]
      exact Relation.EqvGen.rel _ _ (Or.inl ⟨p, asLow_low p, q, asLow_low q, hr⟩)
    rw [h] at h1
    exact h1
  · have h1 : (C.comp C').dots p = 0 := by rw [h]; rfl
    change C.glueDots C' _ = 0 at h1
    rw [DottedCobordism.glueDots, Nat.add_eq_zero_iff, sum_eq_zero_iff] at h1
    have hm : p ∈ univ.filter fun p' =>
        lowPort O p' ∈ C.toCobordism.glueCls C'.toCobordism (keepPort O p) :=
      mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hp ▸ (C.toCobordism.glue _).refl _⟩⟩
    have h2 := h1.1 _ (mem_image_of_mem _ hm)
    rwa [DottedCobordism.sup_dots_cls] at h2

/-- The ports at the top of an invertible cobordism carry no dot. -/
theorem dots_eq_zero_of_comp_eq_id_right (h : C'.comp C = DottedCobordism.id O) {p : Port O O}
    (hp : keepPort O p = upPort O p) : C.dots p = 0 := by
  have h1 : (C'.comp C).dots p = 0 := by rw [h]; rfl
  change C'.glueDots C _ = 0 at h1
  rw [DottedCobordism.glueDots, Nat.add_eq_zero_iff, sum_eq_zero_iff, sum_eq_zero_iff] at h1
  have hm : p ∈ univ.filter fun p' =>
      upPort O p' ∈ C'.toCobordism.glueCls C.toCobordism (keepPort O p) :=
    mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hp ▸ (C'.toCobordism.glue _).refl _⟩⟩
  have h2 := h1.2 _ (mem_image_of_mem _ hm)
  rwa [DottedCobordism.sup_dots_cls] at h2

/-- An invertible cobordism carries no dot. -/
theorem dots_eq_zero_of_comp_eq_id (h₁ : C.comp C' = DottedCobordism.id O)
    (h₂ : C'.comp C = DottedCobordism.id O) : ∀ p : Port O O, C.dots p = 0
  | .inl i => (of_comp_eq_id_left h₁ (p := .inl i) (q := .inl i) rfl rfl).2
  | .inr (.inl l) => (of_comp_eq_id_left h₁ (p := .inr (.inl l)) (q := .inr (.inl l)) rfl rfl).2
  | .inr (.inr l) => dots_eq_zero_of_comp_eq_id_right h₂ (p := .inr (.inr l)) rfl

/-- In an invertible cobordism that commutes with the dot on a loop the two copies of this loop
lie on one component. -/
theorem rel_top_bottom (h₁ : C.comp C' = DottedCobordism.id O)
    (h₂ : C'.comp C = DottedCobordism.id O) (l : O.Loop)
    (hc : C.comp (dotAt O (.inr (.inr l))) = (dotAt O (.inr (.inr l))).comp C) :
    C.rel.r (.inr (.inr l)) (.inr (.inl l)) := by
  by_contra hne
  let y : Port O O := .inr (.inr l)
  let H := dotAt O y
  let π : Cobordism.Mid O O O → Port O O
    | .inl i => .inl i
    | .inr (.inl m) => .inr (.inl m)
    | .inr (.inr (.inl m)) => .inr (.inl m)
    | .inr (.inr (.inr m)) => .inr (.inr m)
  have id_rel : ∀ p q : Port O O, (Cobordism.id O).rel.r p q → C.rel.r (π (lowPort O p))
      (π (lowPort O q)) := by
    rintro (i | m | m) (j | m' | m') hpq
    · rcases (Cobordism.idLabel_inl_eq_iff O i j).1 hpq with rfl | rfl
      · exact C.rel.refl _
      · exact C.rel_pair i
    all_goals first
      | (obtain rfl : m = m' := Sum.inl_injective (Sum.inr_injective hpq); exact C.rel.refl _)
      | exact absurd hpq Sum.inl_ne_inr
      | exact absurd hpq Sum.inr_ne_inl
  have hadj : ∀ u v, H.toCobordism.glueAdj C.toCobordism u v → C.rel.r (π u) (π v) := by
    rintro u v (⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩)
    · have hu : u = lowPort O p := by
        rcases u with i | m | m | m <;> cases hp <;> rfl
      have hv : v = lowPort O q := by
        rcases v with i | m | m | m <;> cases hq <;> rfl
      rw [hu, hv]
      exact id_rel p q hpq
    · have hu : π u = p := by
        rcases u with i | m | m | m <;> cases hp <;> rfl
      have hv : π v = q := by
        rcases v with i | m | m | m <;> cases hq <;> rfl
      rw [hu, hv]
      exact hpq
  have hglue : ∀ u v, (H.toCobordism.glue C.toCobordism).r u v → C.rel.r (π u) (π v) := by
    intro u v huv
    induction huv with
    | rel u v h => exact hadj u v h
    | refl u => exact C.rel.refl _
    | symm u v _ ih => exact C.rel.symm ih
    | trans u v w _ _ ih ih' => exact C.rel.trans ih ih'
  have hright : (H.comp C).dots y = 0 := by
    change H.glueDots C _ = 0
    rw [DottedCobordism.glueDots, Nat.add_eq_zero_iff, sum_eq_zero_iff, sum_eq_zero_iff]
    constructor
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
      rw [DottedCobordism.sup_dots_cls]
      refine (dots_dotAt O y p).trans (if_neg fun hyp => hne ?_)
      have h3 := hglue _ _ (mem_filter.1 (mem_filter.1 hp).2).2
      exact C.rel.trans h3 (C.rel.symm (id_rel y p hyp))
    · intro r _
      exact Nat.le_zero.1 (Finset.sup_le fun p _ => (dots_eq_zero_of_comp_eq_id h₁ h₂ p).le)
  have hleft : 0 < (C.comp H).dots y := by
    change 0 < C.glueDots H (C.toCobordism.glueCls H.toCobordism (keepPort O y))
    have hm : y ∈ univ.filter fun p' =>
        upPort O p' ∈ C.toCobordism.glueCls H.toCobordism (keepPort O y) :=
      mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (C.toCobordism.glue _).refl _⟩⟩
    have h3 : (H.toCobordism.cls y).sup H.dots ≤ ∑ r ∈ (univ.filter fun p' =>
        upPort O p' ∈ C.toCobordism.glueCls H.toCobordism (keepPort O y)).image
          H.toCobordism.cls, r.sup H.dots :=
      single_le_sum (f := fun r : Finset (Port O O) => r.sup H.dots) (fun _ _ => Nat.zero_le _)
        (mem_image_of_mem _ hm)
    have h4 : (H.toCobordism.cls y).sup H.dots = 1 :=
      (DottedCobordism.sup_dots_cls H y).trans
        ((dots_dotAt O y y).trans (if_pos ((Cobordism.id O).rel.refl y)))
    unfold DottedCobordism.glueDots
    omega
  rw [show C.comp H = H.comp C from hc, hright] at hleft
  exact absurd hleft (lt_irrefl 0)

/-- **An invertible cobordism that commutes with every single dot is the product cobordism.** -/
theorem eq_id_of_comm_addDots (h₁ : C.comp C' = DottedCobordism.id O)
    (h₂ : C'.comp C = DottedCobordism.id O)
    (hc : ∀ x, C.comp (dotAt O x) = (dotAt O x).comp C) : C = DottedCobordism.id O := by
  have rel_iff : ∀ {C C' : DottedCobordism O O}, C.comp C' = DottedCobordism.id O →
      C'.comp C = DottedCobordism.id O → (∀ x, C.comp (dotAt O x) = (dotAt O x).comp C) →
      ∀ x y, C.rel.r x y ↔ (Cobordism.id O).rel.r x y := by
    intro C C' h₁ h₂ hc
    have rep : ∀ p : Port O O, C.rel.r p (Cobordism.idLabel O p)
      | .inl i => by
        rcases min_choice i (O.pair i) with h | h
        · exact (congrArg (fun j => C.rel.r (.inl i) (.inl j)) h).mpr (C.rel.refl _)
        · exact (congrArg (fun j => C.rel.r (.inl i) (.inl j)) h).mpr (C.rel_pair i)
      | .inr (.inl l) => C.rel.refl _
      | .inr (.inr l) => rel_top_bottom h₁ h₂ l (hc _)
    have low : ∀ p : Port O O,
        keepPort O (Cobordism.idLabel O p) = lowPort O (Cobordism.idLabel O p) := by
      rintro (i | l | l) <;> rfl
    have self : ∀ p : Port O O, (Cobordism.id O).rel.r p (Cobordism.idLabel O p) := by
      rintro (i | l | l)
      · change Cobordism.idLabel O (.inl i) = Cobordism.idLabel O (.inl (min i (O.pair i)))
        rcases min_choice i (O.pair i) with h | h
        · rw [h]
        · rw [h]; exact (Cobordism.id O).rel_pair i
      · rfl
      · rfl
    intro x y
    constructor
    · intro hxy
      have h3 := (of_comp_eq_id_left h₁ (low x) (low y)).1
        (C.rel.trans (C.rel.symm (rep x)) (C.rel.trans hxy (rep y)))
      exact (Cobordism.id O).rel.trans (self x)
        ((Cobordism.id O).rel.trans h3 ((Cobordism.id O).rel.symm (self y)))
    · intro hxy
      have h3 : Cobordism.idLabel O x = Cobordism.idLabel O y := hxy
      exact C.rel.trans (rep x) (h3 ▸ C.rel.symm (rep y))
  have hc' : ∀ x, C'.comp (dotAt O x) = (dotAt O x).comp C' := fun x => by
    calc C'.comp (dotAt O x) = C'.comp (((dotAt O x).comp C).comp C') := by
          rw [DottedCobordism.comp_assoc, h₁, DottedCobordism.comp_id]
      _ = C'.comp ((C.comp (dotAt O x)).comp C') := by rw [hc]
      _ = ((C'.comp C).comp (dotAt O x)).comp C' := by simp only [DottedCobordism.comp_assoc]
      _ = (dotAt O x).comp C' := by rw [h₂, DottedCobordism.id_comp]
  obtain ⟨hz, hz'⟩ := closed_eq_zero_of_comp_eq_id h₁
  have hw : (C.weigh 1).comp (C'.weigh 1) = Cobordism.id O := by
    rw [← DottedCobordism.weigh_comp, h₁, DottedCobordism.weigh_id]
  refine DottedCobordism.ext' (rel_iff h₁ h₂ hc) (fun x => ?_)
    (dots_eq_zero_of_comp_eq_id h₁ h₂) hz
  have h3 : C.genus x + 1 * C.dots x = 0 := weigh_genus_eq_zero (M := C.weigh 1)
    (M' := C'.weigh 1) (rel_iff h₁ h₂ hc) (rel_iff h₂ h₁ hc')
    (congrArg (Multiset.map _) hz) (congrArg (Multiset.map _) hz') hw x
  change C.genus x = 0
  omega

end Invertible

section Cover

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (D : ArcDiagram ι ks k)

/-- The product cobordisms with one dot on a port of one of them. -/
def dotInHole (O : ∀ i, Smoothing (ks i)) (i : ι) (p : Port (O i) (O i)) :
    ∀ j, DottedCobordism (O j) (O j) :=
  Function.update (fun j => DottedCobordism.id (O j)) i (dotAt (O i) p)

omit [Fintype ι] in
/-- The chosen hole carries the dot. -/
theorem dotInHole_self (O : ∀ i, Smoothing (ks i)) (i : ι) (p : Port (O i) (O i)) :
    dotInHole O i p i = dotAt (O i) p :=
  Function.update_self ..

omit [Fintype ι] in
/-- The other holes carry product cobordisms. -/
theorem dotInHole_of_ne (O : ∀ i, Smoothing (ks i)) {i j : ι} (h : j ≠ i)
    (p : Port (O i) (O i)) : dotInHole O i p j = DottedCobordism.id (O j) :=
  Function.update_of_ne h _ _

/-- Every component over a composed smoothing contains a port of a hole. -/
theorem exists_mapGlue_holePort (O : ∀ i, Smoothing (ks i)) (hl : D.loops = 0)
    (hout : ∀ q, ∃ y, D.pair (Sum.inl q) = Sum.inr y)
    (x : Port (D.smoothing O) (D.smoothing O)) :
    ∃ i p, (D.mapGlue fun j => Cobordism.id (O j)).r (D.outPort O O x)
      (D.holePort O O i p) := by
  let r := D.mapGlue fun j => Cobordism.id (O j)
  have bdry : ∀ q, ∃ i p, r.r (D.outPort O O (.inl q)) (D.holePort O O i p) := fun q => by
    obtain ⟨⟨i, p⟩, hy⟩ := hout q
    exact ⟨i, .inl p, Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨.inl q, rfl,
      (congrArg (D.endVertex O O) hy).symm⟩))⟩
  have loop : ∀ l, ∃ i p, r.r (D.botLoop O O l) (D.holePort O O i p) := by
    rintro (l | ⟨i, l⟩ | γ)
    · exact absurd l.isLt (by omega)
    · exact ⟨i, _, Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))⟩
    · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
      have h1 : r.r (D.botLoop O O (.inr (.inr γ))) (D.seamVertex O O z) :=
        Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨γ, z, hz, rfl, rfl⟩))))))
      rcases z with (q | ⟨i, p⟩) | ⟨i, p | y⟩
      · obtain ⟨i, p, h2⟩ := bdry q
        exact ⟨i, p, r.trans h1 h2⟩
      · exact ⟨i, .inl p, h1⟩
      · exact ⟨i, .inl p, h1⟩
      · exact y.1.elim0
  rcases x with q | l | l
  · exact bdry q
  · exact loop l
  · obtain ⟨i, p, h⟩ := loop l
    exact ⟨i, p, r.trans (r.symm (D.mapGlue_id_botLoop_topLoop l)) h⟩

/-- The product cobordisms with one dot in a hole are glued to the product cobordism. -/
theorem toCobordism_dotMap_dotInHole (hD : D.IsDrawable) (O : ∀ i, Smoothing (ks i)) (i : ι)
    (p : Port (O i) (O i)) :
    (D.dotMap (dotInHole O i p)).toCobordism = Cobordism.id (D.smoothing O) ∧
      (fun j => (dotInHole O i p j).toCobordism) = fun j => Cobordism.id (O j) := by
  have hto : (fun j => (dotInHole O i p j).toCobordism) = fun j => Cobordism.id (O j) := by
    funext j
    unfold dotInHole
    by_cases h : j = i
    · subst h
      rw [Function.update_self]
      exact Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) rfl
    · rw [Function.update_of_ne h]
      exact Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) rfl
  refine ⟨?_, hto⟩
  rw [D.toCobordism_dotMap, hto]
  exact D.map_id (hD.smoothing_pair O)

/-- A dot in a hole lies on the component of that port. -/
theorem dots_dotMap_dotInHole (hD : D.IsDrawable) (O : ∀ i, Smoothing (ks i)) (i : ι)
    (p : Port (O i) (O i)) (y : Port (D.smoothing O) (D.smoothing O)) :
    (D.dotMap (dotInHole O i p)).dots y =
      if (D.mapGlue fun j => Cobordism.id (O j)).r (D.outPort O O y) (D.holePort O O i p) then 1
      else 0 := by
  change D.mapDots (dotInHole O i p) (D.mapCls _ (D.outPort O O y)) = _
  rw [(toCobordism_dotMap_dotInHole D hD O i p).2]
  let K := D.mapCls (fun j => Cobordism.id (O j)) (D.outPort O O y)
  have key : ∀ j ≠ i, ((univ.filter fun p' => D.holePort O O j p' ∈ K).image
      (dotInHole O i p j).toCobordism.cls).sum (fun r => r.sup (dotInHole O i p j).dots) = 0 :=
    fun j hj => sum_eq_zero fun r _ => Nat.le_zero.1 <| Finset.sup_le fun p' _ => by
      rw [dotInHole, Function.update_of_ne hj]
      exact le_rfl
  refine (Fintype.sum_eq_single i key).trans ?_
  have hCi : dotInHole O i p i = dotAt (O i) p := Function.update_self ..
  rw [hCi]
  have hK : ∀ u, u ∈ K ↔ (D.mapGlue fun j => Cobordism.id (O j)).r (D.outPort O O y) u :=
    fun u => ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
  split_ifs with h
  · rw [sum_eq_single ((dotAt (O i) p).toCobordism.cls p)]
    · exact (DottedCobordism.sup_dots_cls _ p).trans
        ((dots_dotAt _ p p).trans (if_pos ((Cobordism.id (O i)).rel.refl p)))
    · intro r hr hne
      obtain ⟨p', -, rfl⟩ := mem_image.1 hr
      rw [DottedCobordism.sup_dots_cls, dots_dotAt, if_neg]
      exact fun hpp => hne ((dotAt (O i) p).toCobordism.cls_eq_of_rel hpp).symm
    · exact fun hn => absurd (mem_image_of_mem _
        (mem_filter.2 ⟨mem_univ p, (hK _).2 h⟩)) hn
  · refine sum_eq_zero fun r hr => ?_
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hr
    rw [DottedCobordism.sup_dots_cls, dots_dotAt, if_neg]
    intro hpp
    refine h ((D.mapGlue _).trans ((hK _).1 (mem_filter.1 hp').2) ?_)
    exact Relation.EqvGen.rel _ _
      (Or.inl ⟨i, p', p, rfl, rfl, (Cobordism.id (O i)).rel.symm hpp⟩)

/-- A dot in a hole is the dot at each port of the composed smoothing on its component. -/
theorem dotMap_dotInHole (hD : D.IsDrawable) (O : ∀ i, Smoothing (ks i))
    {x : Port (D.smoothing O) (D.smoothing O)} {i : ι} {p : Port (O i) (O i)}
    (hx : (D.mapGlue fun j => Cobordism.id (O j)).r (D.outPort O O x) (D.holePort O O i p)) :
    D.dotMap (dotInHole O i p) = dotAt (D.smoothing O) x := by
  have hcob := (toCobordism_dotMap_dotInHole D hD O i p).1
  refine DottedCobordism.ext' (fun a b => ?_) (fun a => ?_) (fun y => ?_) ?_
  · change (D.dotMap (dotInHole O i p)).toCobordism.rel.r a b ↔ (Cobordism.id _).rel.r a b
    rw [hcob]
  · change (D.dotMap (dotInHole O i p)).toCobordism.genus a = (Cobordism.id _).genus a
    rw [hcob]
  · rw [dots_dotMap_dotInHole D hD O i p y, dots_dotAt]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · exact D.idLabel_eq_of_mapGlue_id (hD.smoothing_pair O)
        ((D.mapGlue _).trans hx ((D.mapGlue _).symm h))
    · exact (D.mapGlue _).trans ((D.mapGlue _).symm (D.mapGlue_id_of_idLabel_eq h)) hx
  · exact sum_eq_zero fun j _ => by
      unfold dotInHole
      by_cases h : j = i
      · subst h; rw [Function.update_self]; rfl
      · rw [Function.update_of_ne h]; rfl

/-- **Dots in two holes at ports on one component agree.** -/
theorem dotMap_dotInHole_congr (hD : D.IsDrawable) (O : ∀ i, Smoothing (ks i)) {i j : ι}
    {p : Port (O i) (O i)} {p' : Port (O j) (O j)}
    (h : (D.mapGlue fun l => Cobordism.id (O l)).r (D.holePort O O i p) (D.holePort O O j p')) :
    D.dotMap (dotInHole O i p) = D.dotMap (dotInHole O j p') := by
  have hi := (toCobordism_dotMap_dotInHole D hD O i p).1
  have hj := (toCobordism_dotMap_dotInHole D hD O j p').1
  refine DottedCobordism.ext' (fun a b => ?_) (fun a => ?_) (fun y => ?_) ?_
  · change (D.dotMap (dotInHole O i p)).toCobordism.rel.r a b ↔
      (D.dotMap (dotInHole O j p')).toCobordism.rel.r a b
    rw [hi, hj]
  · change (D.dotMap (dotInHole O i p)).toCobordism.genus a =
      (D.dotMap (dotInHole O j p')).toCobordism.genus a
    rw [hi, hj]
  · rw [dots_dotMap_dotInHole D hD O i p y, dots_dotMap_dotInHole D hD O j p' y]
    exact if_congr ⟨fun e => (D.mapGlue _).trans e h,
      fun e => (D.mapGlue _).trans e ((D.mapGlue _).symm h)⟩ rfl rfl
  · have z : ∀ (l : ι) (q : Port (O l) (O l)), (D.dotMap (dotInHole O l q)).closed = 0 :=
      fun l q => sum_eq_zero fun m _ => by
        unfold dotInHole
        by_cases e : m = l
        · subst e; rw [Function.update_self]; rfl
        · rw [Function.update_of_ne e]; rfl
    rw [z, z]

/-- **Every single dot comes from a single dot in a hole**, in a planar diagram without closed
arcs in which every arc from the outside enters a hole. -/
theorem exists_dotMap_eq_addDots (hD : D.IsDrawable) (hl : D.loops = 0)
    (hout : ∀ q, ∃ y, D.pair (Sum.inl q) = Sum.inr y) (O : ∀ i, Smoothing (ks i))
    (x : Port (D.smoothing O) (D.smoothing O)) :
    ∃ i p, D.dotMap (dotInHole O i p) = dotAt (D.smoothing O) x := by
  obtain ⟨i, p, hx⟩ := exists_mapGlue_holePort D O hl hout x
  exact ⟨i, p, dotMap_dotInHole D hD O hx⟩

end Cover

end FoamCat

end
