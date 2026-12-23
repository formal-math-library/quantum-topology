/-
Invertible cobordisms are renamings of loops, and natural ones are trivial.
-/
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.FoamCategories.Kirby.DottedRigidity
import Canon.Lemmas.FoamCategories.Kirby.ExtremalHoms

/-!
# Invertible cobordisms

A cobordism without dots from a smoothing to itself with a two-sided inverse consists of curtains
and of cylinders between the loops, so it is the product cobordism of a renaming of the loops.
If two such cobordisms carry the class of a dot on every loop to itself, the second one is the
product cobordism: composed with disks below, the dot on a loop would move along the renaming,
and families of disks with different dots have different classes.

## Main results

* `FoamCat.exists_eq_ofIso`: an invertible endomorphism is a renaming.
* `FoamCat.homMk_disks_injective`: families of dotted disks have different classes.
* `FoamCat.eq_id_of_comm_class`: invertible cobordisms that commute with dots are trivial.
-/

open CategoryTheory BarNatan Finset
open BarNatan.Cobordism (keepPort lowPort upPort)

noncomputable section

namespace FoamCat

variable {k : ℕ} {O : Smoothing k} {C C' : Cobordism O O}

/-- The bottom ports of a left invertible cobordism that share a component share one in the
product cobordism. -/
theorem rel_id_of_bottom (h : C.comp C' = Cobordism.id O) {p q : Port O O}
    (hp : keepPort O p = lowPort O p) (hq : keepPort O q = lowPort O q) (hr : C.rel.r p q) :
    (Cobordism.id O).rel.r p q := by
  have h1 : (C.comp C').rel.r p q := by
    change (C.glue C').r (keepPort O p) (keepPort O q)
    rw [hp, hq]
    exact C.glue_lowPort C' hr
  rwa [h] at h1

/-- The top ports of a right invertible cobordism that share a component share one in the product
cobordism. -/
theorem rel_id_of_top (h : C'.comp C = Cobordism.id O) {p q : Port O O}
    (hp : keepPort O p = upPort O p) (hq : keepPort O q = upPort O q) (hr : C.rel.r p q) :
    (Cobordism.id O).rel.r p q := by
  have h1 : (C'.comp C).rel.r p q := by
    change (C'.glue C).r (keepPort O p) (keepPort O q)
    rw [hp, hq]
    exact C'.glue_upPort C hr
  rwa [h] at h1

/-- A loop at the bottom of a left invertible cobordism shares its component with one at the
top. -/
theorem exists_top (h : C.comp C' = Cobordism.id O) (l : O.Loop) :
    ∃ m, C.rel.r (.inr (.inl l)) (.inr (.inr m)) := by
  by_contra hne
  have hsingle : ∀ q, C.rel.r (.inr (.inl l)) q → q = .inr (.inl l) := by
    rintro (j | m | m) hq
    · exact absurd (rel_id_of_bottom h rfl rfl hq) fun e => Sum.inr_ne_inl e
    · rw [show l = m from Sum.inl_injective (Sum.inr_injective (rel_id_of_bottom h rfl rfl hq))]
    · exact absurd ⟨m, hq⟩ hne
  have key : ∀ u v, (C.glue C').r u v →
      (u = lowPort O (.inr (.inl l)) ↔ v = lowPort O (.inr (.inl l))) := by
    intro u v huv
    induction huv with
    | rel u v e =>
      rcases e with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [Cobordism.eq_lowPort_of_mem_asLow hp, Cobordism.eq_lowPort_of_mem_asLow hq]
        have inj : ∀ w : Port O O, lowPort O w = lowPort O (.inr (.inl l)) →
            w = .inr (.inl l) := by
          rintro (i | m | m) e
          · exact absurd e (fun e => Sum.inl_ne_inr e)
          · rw [show m = l from Sum.inl_injective (Sum.inr_injective e)]
          · exact absurd (Sum.inr_injective e) (fun e => Sum.inr_ne_inl e)
        exact ⟨fun e => by rw [hsingle q ((inj p e) ▸ hpq)],
          fun e => by rw [hsingle p ((inj q e) ▸ C.rel.symm hpq)]⟩
      · rw [Cobordism.eq_upPort_of_mem_asUp hp, Cobordism.eq_upPort_of_mem_asUp hq]
        refine iff_of_false ?_ ?_
        all_goals
          intro e
          first
            | (rcases p with i | m | m <;> cases e)
            | (rcases q with i | m | m <;> cases e)
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  have h1 : (C.comp C').rel.r (.inr (.inl l)) (.inr (.inr l)) := h ▸ rfl
  exact absurd (Sum.inr_injective ((key _ _ h1).1 rfl)) fun e => Sum.inr_ne_inl e

/-- A loop at the top of a right invertible cobordism shares its component with one at the
bottom. -/
theorem exists_bottom (h : C'.comp C = Cobordism.id O) (m : O.Loop) :
    ∃ l, C.rel.r (.inr (.inl l)) (.inr (.inr m)) := by
  by_contra hne
  have hsingle : ∀ q, C.rel.r (.inr (.inr m)) q → q = .inr (.inr m) := by
    rintro (j | l | l) hq
    · exact absurd (rel_id_of_top h rfl rfl hq) fun e => Sum.inr_ne_inl e
    · exact absurd ⟨l, C.rel.symm hq⟩ hne
    · rw [show m = l from Sum.inl_injective (Sum.inr_injective (rel_id_of_top h rfl rfl hq))]
  have key : ∀ u v, (C'.glue C).r u v →
      (u = upPort O (.inr (.inr m)) ↔ v = upPort O (.inr (.inr m))) := by
    intro u v huv
    induction huv with
    | rel u v e =>
      rcases e with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [Cobordism.eq_lowPort_of_mem_asLow hp, Cobordism.eq_lowPort_of_mem_asLow hq]
        refine iff_of_false ?_ ?_
        all_goals
          intro e
          first
            | (rcases p with i | l | l <;> cases e)
            | (rcases q with i | l | l <;> cases e)
      · rw [Cobordism.eq_upPort_of_mem_asUp hp, Cobordism.eq_upPort_of_mem_asUp hq]
        have inj : ∀ w : Port O O, upPort O w = upPort O (.inr (.inr m)) →
            w = .inr (.inr m) := by
          rintro (i | l | l) e
          · exact absurd e (fun e => Sum.inl_ne_inr e)
          · exact absurd (Sum.inr_injective (Sum.inr_injective e)) (fun e => Sum.inl_ne_inr e)
          · rw [show l = m from
              Sum.inr_injective (Sum.inr_injective (Sum.inr_injective e))]
        exact ⟨fun e => by rw [hsingle q ((inj p e) ▸ hpq)],
          fun e => by rw [hsingle p ((inj q e) ▸ C.rel.symm hpq)]⟩
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  have h1 : (C'.comp C).rel.r (.inr (.inl m)) (.inr (.inr m)) := h ▸ rfl
  exact absurd (Sum.inr_injective ((key _ _ h1).2 rfl)) fun e => Sum.inl_ne_inr e

/-- Invertible cobordisms have no closed component. -/
theorem closed_of_comp_eq_id (h : C.comp C' = Cobordism.id O) : C.closed = 0 := by
  have h1 : Multiset.card (C.comp C').closed = 0 := by rw [h]; rfl
  unfold Cobordism.comp at h1
  simp only [Multiset.card_add] at h1
  exact Multiset.card_eq_zero.1 (by omega)

/-- Up to a renaming of loops an invertible cobordism has the components of the product
cobordism. -/
theorem exists_rel_id (h₁ : C.comp C' = Cobordism.id O) (h₂ : C'.comp C = Cobordism.id O) :
    ∃ a : O.Iso O, ∀ x y, (C.transport (Smoothing.Iso.refl O) a.symm).rel.r x y ↔
      (Cobordism.id O).rel.r x y := by
  choose φ hφ using exists_top h₁
  have inj : Function.Injective φ := fun l l' e =>
    Sum.inl_injective (Sum.inr_injective (rel_id_of_bottom h₁ (p := .inr (.inl l))
      (q := .inr (.inl l')) rfl rfl (C.rel.trans (hφ l) (e ▸ C.rel.symm (hφ l')))))
  have surj : Function.Surjective φ := fun m => by
    obtain ⟨l, hl⟩ := exists_bottom h₂ m
    exact ⟨l, Sum.inl_injective (Sum.inr_injective (rel_id_of_top h₂ (p := .inr (.inr (φ l)))
      (q := .inr (.inr m)) rfl rfl (C.rel.trans (C.rel.symm (hφ l)) hl)))⟩
  refine ⟨⟨fun _ => rfl, Equiv.ofBijective φ ⟨inj, surj⟩⟩, fun x y => ?_⟩
  let σ : Port O O → Port O O := fun p => (portEquiv (Smoothing.Iso.refl O)
    (Smoothing.Iso.symm ⟨fun _ => rfl, Equiv.ofBijective φ ⟨inj, surj⟩⟩)).symm p
  change C.rel.r (σ x) (σ y) ↔ _
  have rep : ∀ p : Port O O, C.rel.r (σ p) (Cobordism.idLabel O p)
    | .inl i => by
      rcases min_choice i (O.pair i) with e | e
      · exact (congrArg (fun j => C.rel.r (.inl i) (.inl j)) e).mpr (C.rel.refl _)
      · exact (congrArg (fun j => C.rel.r (.inl i) (.inl j)) e).mpr (C.rel_pair i)
    | .inr (.inl l) => C.rel.refl _
    | .inr (.inr l) => C.rel.symm (hφ l)
  have low : ∀ p : Port O O,
      keepPort O (Cobordism.idLabel O p) = lowPort O (Cobordism.idLabel O p) := by
    rintro (i | l | l) <;> rfl
  have self : ∀ p : Port O O, Cobordism.idLabel O p =
      Cobordism.idLabel O (Cobordism.idLabel O p) := by
    rintro (i | l | l)
    · change Cobordism.idLabel O (.inl i) = Cobordism.idLabel O (.inl (min i (O.pair i)))
      rcases min_choice i (O.pair i) with e | e
      · rw [e]
      · rw [e]; exact (Cobordism.id O).rel_pair i
    · rfl
    · rfl
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · exact (self x).trans ((rel_id_of_bottom h₁ (low x) (low y) (C.rel.trans (C.rel.symm (rep x))
      (C.rel.trans hxy (rep y)))).trans (self y).symm)
  · exact C.rel.trans (rep x)
      ((show Cobordism.idLabel O x = Cobordism.idLabel O y from hxy) ▸ C.rel.symm (rep y))

/-- A cobordism with the components of the product cobordism and no closed one has degree at most
`0`, and is the product cobordism if it has degree `0`. -/
theorem degree_of_rel_id {E : Cobordism O O}
    (hr : ∀ x y, E.rel.r x y ↔ (Cobordism.id O).rel.r x y) (hc : E.closed = 0) :
    E.degree ≤ 0 ∧ (E.degree = 0 → E = Cobordism.id O) := by
  have hw : ∀ r ∈ univ.image E.cls,
      partWeight O O (r.sup E.genus) r = -2 * ((r.sup E.genus : ℕ) : ℤ) := fun r hr' => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 hr'
    have hcls : E.cls x = (Cobordism.id O).cls x := filter_congr fun z _ => hr x z
    rw [hcls, show ((Cobordism.id O).cls x).sup E.genus =
      0 + ((Cobordism.id O).cls x).sup E.genus from (Nat.zero_add _).symm,
      DottedCobordism.partWeight_add, Cobordism.partWeight_id_cls]
    push_cast
    ring
  have hd : E.degree = ∑ r ∈ univ.image E.cls, -2 * ((r.sup E.genus : ℕ) : ℤ) := by
    unfold Cobordism.degree
    rw [hc, Multiset.map_zero, Multiset.sum_zero, add_zero, sum_congr rfl hw]
  refine ⟨hd ▸ sum_nonpos fun r _ => by omega, fun h0 => Cobordism.ext' hr (fun x => ?_) hc⟩
  have h1 := (sum_eq_zero_iff_of_nonpos fun r _ => by omega).1 (hd.symm.trans h0) (E.cls x)
    (mem_image_of_mem _ (mem_univ x))
  rw [E.sup_genus_cls] at h1
  change E.genus x = 0
  omega

/-- The degree of an invertible cobordism is at most `0`. -/
theorem degree_nonpos (h₁ : C.comp C' = Cobordism.id O) (h₂ : C'.comp C = Cobordism.id O) :
    C.degree ≤ 0 := by
  obtain ⟨a, ha⟩ := exists_rel_id h₁ h₂
  have h := (degree_of_rel_id ha
    ((Cobordism.transport_closed _ _ C).trans (closed_of_comp_eq_id h₁))).1
  rwa [Cobordism.degree_transport] at h

/-- **An invertible endomorphism is the product cobordism of a renaming of loops.** -/
theorem exists_eq_ofIso (h₁ : C.comp C' = Cobordism.id O) (h₂ : C'.comp C = Cobordism.id O) :
    ∃ a : O.Iso O, C = Cobordism.ofIso a := by
  obtain ⟨a, ha⟩ := exists_rel_id h₁ h₂
  have h0 : C.degree = 0 := by
    have h := congrArg Cobordism.degree h₁
    rw [Cobordism.degree_comp, Cobordism.degree_id] at h
    have := degree_nonpos h₁ h₂
    have := degree_nonpos h₂ h₁
    omega
  have he : C.comp (Cobordism.ofIso a.symm) = Cobordism.id O := by
    rw [Cobordism.comp_ofIso]
    exact (degree_of_rel_id ha
      ((Cobordism.transport_closed _ _ C).trans (closed_of_comp_eq_id h₁))).2
      ((Cobordism.degree_transport _ _ _).trans h0)
  refine ⟨a, ?_⟩
  have h := congrArg (fun D : Cobordism O O => D.comp (Cobordism.ofIso a)) he
  simpa only [Cobordism.comp_assoc, Cobordism.ofIso_symm_comp_ofIso, Cobordism.comp_id,
    Cobordism.id_comp] using h

section Classes

variable {O' : Smoothing k} (δ : Port O O' → ℕ)
  (hδ : ∀ x y, O.OnCircle O' x y → δ x = δ y) (δ' : Port O O' → ℕ)
  (hδ' : ∀ x y, O.OnCircle O' x y → δ' x = δ' y)

include hδ in
/-- At the states of one family of disks the entry of another one vanishes. -/
theorem dottedEntry_closedDisks_eq_zero (h1 : ∀ y, δ y ≤ 1) (h1' : ∀ y, δ' y ≤ 1)
    {y : Port O O'} (hl : δ y ≠ δ' y) :
    (closedDisks δ' hδ').dottedEntry (botState δ) (topState δ) = 0 := by
  classical
  refine (DottedCobordism.dottedEntry_eq_prod_label (closedDisks δ' hδ')
    (fun x => diskCls (closedPort O O' ((closer O).closing.outPort _ _ x))) (fun _ => 0)
    (fun c => c.sup δ') (fun x y => mapGlue_iff δ' hδ' _ _) (genus_closedDisks δ' hδ')
    (fun x => (dots_closedDisks δ' hδ' x).trans (le_antisymm
      (le_sup (f := δ') (mem_filter.2 ⟨mem_univ _, O.onCircle_refl O' _⟩))
      (Finset.sup_le fun y hy => le_of_eq (hδ' _ _ (mem_filter.1 hy).2).symm))) _ _).trans ?_
  obtain ⟨z, hz⟩ :
      ∃ z, diskCls (closedPort O O' ((closer O).closing.outPort _ _ z)) = diskCls y :=
    match y with
    | .inl i => ⟨.inr (.inr (.inr (.inr ((closer O).circleAt O' i)))), diskCls_closedPort_top i⟩
    | .inr (.inl m) => ⟨.inr (.inl (.inr (.inl ⟨0, m⟩))), rfl⟩
    | .inr (.inr m) => ⟨.inr (.inr (.inr (.inl ⟨0, m⟩))), rfl⟩
  refine mul_eq_zero_of_left (prod_eq_zero (mem_image.2 ⟨z, mem_univ z, hz⟩) ?_) _
  have hsup : (diskCls y).sup δ' = δ' y := le_antisymm
    (Finset.sup_le fun z hz => le_of_eq (hδ' _ _ (mem_filter.1 hz).2).symm)
    (le_sup (f := δ') (mem_filter.2 ⟨mem_univ _, O.onCircle_refl O' _⟩))
  have hm := markCount_closedDisks δ hδ h1 y
  unfold DottedCobordism.dotFactor
  rw [if_neg]
  intro e
  change 0 + (diskCls y).sup δ' + _ = 1 at e
  rw [hsup] at e
  have := h1 y
  have := h1' y
  have e' : 0 + δ' y + (1 - δ y) = 1 := (congrArg (0 + δ' y + ·) hm.symm).trans e
  exact hl (by omega)

variable (R : Type) [CommRing R] [Nontrivial R]

/-- **Families of dotted disks with different dots have different classes.** -/
theorem homMk_disks_injective (h1 : ∀ y, δ y ≤ 1) (h1' : ∀ y, δ' y ≤ 1)
    (h : Cob3Dotl.homMk R (DottedCobordism.disks O O' δ hδ) =
      Cob3Dotl.homMk R (DottedCobordism.disks O O' δ' hδ')) (y : Port O O') :
    δ y = δ' y := by
  classical
  by_contra hl
  have hc : Cob3Dotl.homMk R (closedDisks δ hδ) = Cob3Dotl.homMk R (closedDisks δ' hδ') :=
    (((closer O).closing.dotlMap_homMk R (closer O).closing_isDrawable _).symm.trans
      (congrArg (fun z => (closer O).closing.dotlMap R (closer O).closing_isDrawable
        (X := fun _ => Cob3Dotl.of R O) (Y := fun _ => Cob3Dotl.of R O') fun _ => z) h)).trans
      ((closer O).closing.dotlMap_homMk R _ _)
  have entry : ∀ D : DottedCobordism ((closer O).closing.smoothing fun _ => O)
      ((closer O).closing.smoothing fun _ => O'), ((dottedFunctor R).map (Cob3Dotl.homMk R D)).hom
        (Pi.single (botState δ) (1 : R)) (topState δ) =
      ((D.dottedEntry (botState δ) (topState δ) : ℤ) : R) := fun D =>
    (dottedFunctor_map_homMk R D (Pi.single (botState δ) (1 : R)) (topState δ)).trans
      ((Finset.sum_eq_single (botState δ)
        (fun S _ hS => by rw [Pi.single_eq_of_ne hS, zero_mul])
        (fun hn => absurd (Finset.mem_univ _) hn)).trans (by rw [Pi.single_eq_same, one_mul]))
  have h2 := (entry _).symm.trans ((congrArg (fun φ => ((dottedFunctor R).map φ).hom
    (Pi.single (botState δ) (1 : R)) (topState δ)) hc).trans (entry _))
  rw [dottedEntry_closedDisks δ hδ h1, dottedEntry_closedDisks_eq_zero δ hδ δ' hδ' h1 h1' hl,
    Int.cast_one, Int.cast_zero] at h2
  exact one_ne_zero h2

end Classes

/-- The dots of a loop at the top. -/
abbrev loopDots (O : Smoothing k) (l : O.Loop) (y : Port O O) : ℕ :=
  if y = .inr (.inr l) then 1 else 0

/-- A loop is alone on its circle. -/
theorem loopDots_congr (O : Smoothing k) (l : O.Loop) :
    ∀ x y, O.OnCircle O x y → loopDots O l x = loopDots O l y
  | .inl _, .inl _, _ => (if_neg Sum.inl_ne_inr).trans (if_neg Sum.inl_ne_inr).symm
  | .inr _, .inr _, h => by cases (show _ = _ from h); rfl
  | .inl _, .inr _, h => h.elim
  | .inr _, .inl _, h => h.elim

/-- The dot on a loop above the disks is a dot on the disk of the loop. -/
theorem bareDisks_comp_dotAt (O : Smoothing k) (l : O.Loop) :
    (bareDisks O O).comp (dotAt O (.inr (.inr l))) =
      DottedCobordism.disks O O (loopDots O l) (loopDots_congr O l) := by
  set B := bareDisks O O
  set H := dotAt O (.inr (.inr l))
  have hH : H.toCobordism = Cobordism.id O := rfl
  have hc : (B.comp H).toCobordism = B.toCobordism := by
    rw [DottedCobordism.toCobordism_comp, hH, Cobordism.comp_id]
  have hclosed : Multiset.card (B.comp H).closed = 0 :=
    ((Multiset.card_map _ _).symm.trans (congrArg (fun M => Multiset.card M.closed) hc)).trans rfl
  refine DottedCobordism.ext' (fun x y => by
      change (B.comp H).toCobordism.rel.r x y ↔ _
      rw [hc]
      exact Iff.rfl)
    (fun x => (congrArg (fun M : Cobordism O O => M.genus x) hc).trans rfl)
    (fun y => ?_) (Multiset.card_eq_zero.1 hclosed)
  change B.glueDots H (B.toCobordism.glueCls H.toCobordism (keepPort O y)) = loopDots O l y
  have hB : ∀ r : Finset (Port O O), r.sup B.dots = 0 := fun r =>
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
  rw [DottedCobordism.glueDots, sum_eq_zero fun r _ => hB r, zero_add]
  let S := univ.filter fun p =>
    upPort O p ∈ B.toCobordism.glueCls H.toCobordism (keepPort O y)
  have hS : ∀ p : Port O O, p ∈ S ↔
      O.OnCircle O y (Cobordism.dropUp (upPort O p)) := fun p => by
    simp only [S, mem_filter, mem_univ, true_and, Cobordism.mem_glueCls, hH]
    rw [Cobordism.glue_id_right_iff, Cobordism.dropUp_keepPort]
    exact Iff.rfl
  change ∑ r ∈ S.image H.toCobordism.cls, r.sup H.dots = _
  have hcl : ∀ p, (H.toCobordism.cls p).sup H.dots =
      if (Cobordism.id O).rel.r (.inr (.inr l)) p then 1 else 0 := fun p =>
    (DottedCobordism.sup_dots_cls H p).trans (dots_dotAt O _ p)
  by_cases hy : y = .inr (.inr l)
  · rw [loopDots, if_pos hy, sum_eq_single (H.toCobordism.cls (.inr (.inr l)))]
    · rw [hcl, if_pos ((Cobordism.id O).rel.refl _)]
    · intro r hr hne
      obtain ⟨p, -, rfl⟩ := mem_image.1 hr
      exact (hcl p).trans (if_neg fun e => hne (H.toCobordism.cls_eq_of_rel
        (H.toCobordism.rel.symm e)))
    · intro hn
      exact absurd (mem_image_of_mem _ ((hS (.inr (.inr l))).2
        (hy.symm ▸ O.onCircle_refl O (.inr (.inr l))))) hn
  · rw [loopDots, if_neg hy]
    refine sum_eq_zero fun r hr => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
    rw [hcl, if_neg]
    intro e
    have e' : Cobordism.dropUp (upPort O p) = (.inr (.inr l) : Port O O) := by
      rcases p with i | m | m
      · exact absurd e fun e => Sum.inr_ne_inl e
      · rw [show m = l from (Sum.inl_injective (Sum.inr_injective e)).symm]
        rfl
      · rw [show m = l from (Sum.inl_injective (Sum.inr_injective e)).symm]
        rfl
    have h3 := (hS p).1 hp
    rw [e'] at h3
    rcases y with i | m
    · exact h3
    · exact hy (congrArg Sum.inr h3)

/-- Disks with a renaming above are disks. -/
theorem disks_comp_ofIso (δ : Port O O → ℕ) (hδ : ∀ x y, O.OnCircle O x y → δ x = δ y)
    (a : O.Iso O) (δ' : Port O O → ℕ) (hδ' : ∀ x y, O.OnCircle O x y → δ' x = δ' y)
    (he : ∀ x, δ' x = δ ((portEquiv (Smoothing.Iso.refl O) a).symm x)) :
    (DottedCobordism.disks O O δ hδ).comp (DottedCobordism.ofCobordism (Cobordism.ofIso a)) =
      DottedCobordism.disks O O δ' hδ' := by
  refine DottedCobordism.eq_of_weigh_eq fun N => ?_
  rw [DottedCobordism.weigh_comp, DottedCobordism.weigh_ofCobordism, Cobordism.comp_ofIso,
    eq_comm, Cobordism.eq_transport_iff]
  refine ⟨fun x y => ?_, fun x => ?_, rfl⟩
  · rcases x with i | l | l <;> rcases y with j | m | m <;>
      first
        | exact Iff.rfl
        | exact iff_of_false (fun e => e) (fun e => e)
        | exact iff_of_false (fun e : Sum.inl _ = Sum.inr _ => Sum.inl_ne_inr e)
            (fun e : Sum.inl _ = Sum.inr _ => Sum.inl_ne_inr e)
        | exact iff_of_false (fun e : Sum.inr _ = Sum.inl _ => Sum.inr_ne_inl e)
            (fun e : Sum.inr _ = Sum.inl _ => Sum.inr_ne_inl e)
        | (change (Sum.inr l : O.Loop ⊕ O.Loop) = Sum.inr m ↔
            (Sum.inr (a.loop.symm l) : O.Loop ⊕ O.Loop) = Sum.inr (a.loop.symm m)
           simp)
  · exact congrArg (fun d => 0 + N * d) (he x)

/-- The dot of a loop is moved along a renaming. -/
theorem loopDots_rename (a : O.Iso O) (l : O.Loop) (x : Port O O) :
    loopDots O (a.loop l) x = loopDots O l ((portEquiv (Smoothing.Iso.refl O) a).symm x) :=
  if_congr ⟨fun e => by subst e; simp, fun e => by
    rw [← (portEquiv (Smoothing.Iso.refl O) a).apply_symm_apply x, e]; rfl⟩ rfl rfl

variable (R : Type) [CommRing R] [Nontrivial R]

/-- **Invertible cobordisms that commute with the dots on the loops are trivial**: if for each
loop the class of some invertible cobordism followed by the dot on the loop is the class of that
dot followed by `D`, then `D` is the product cobordism. -/
theorem eq_id_of_comm_class {D D' : Cobordism O O} (k₁ : D.comp D' = Cobordism.id O)
    (k₂ : D'.comp D = Cobordism.id O)
    (hc : ∀ l, ∃ C C' : Cobordism O O, C.comp C' = Cobordism.id O ∧ C'.comp C = Cobordism.id O ∧
      Cob3Dotl.homMk R ((DottedCobordism.ofCobordism C).comp (dotAt O (.inr (.inr l)))) =
        Cob3Dotl.homMk R ((dotAt O (.inr (.inr l))).comp (DottedCobordism.ofCobordism D))) :
    D = Cobordism.id O := by
  obtain ⟨b, rfl⟩ := exists_eq_ofIso k₁ k₂
  have fix : ∀ l, b.loop l = l := fun l => by
    obtain ⟨C, C', h₁, h₂, hCl⟩ := hc l
    obtain ⟨a, rfl⟩ := exists_eq_ofIso h₁ h₂
    have hbare : (bareDisks O O).comp (DottedCobordism.ofCobordism (Cobordism.ofIso a)) =
        bareDisks O O := disks_comp_ofIso _ _ a _ _ fun _ => rfl
    have e := congrArg (fun z => Cob3Dotl.homMk R (bareDisks O O) ≫ z) hCl
    change Cob3Dotl.homMk R (bareDisks O O) ≫ _ = Cob3Dotl.homMk R (bareDisks O O) ≫ _ at e
    rw [Cob3Dotl.homMk_comp, Cob3Dotl.homMk_comp, ← DottedCobordism.comp_assoc, hbare,
      ← DottedCobordism.comp_assoc, bareDisks_comp_dotAt,
      disks_comp_ofIso _ _ b _ (loopDots_congr O (b.loop l)) (loopDots_rename b l)] at e
    have e' := homMk_disks_injective _ _ _ _ R (fun y => by unfold loopDots; split <;> omega)
      (fun y => by unfold loopDots; split <;> omega) e (.inr (.inr l))
    simp only [loopDots] at e'
    by_contra hne
    rw [if_neg fun h => hne (Sum.inr_injective (Sum.inr_injective h)).symm] at e'
    exact one_ne_zero e'
  have hb : b = Smoothing.Iso.refl O := by
    obtain ⟨hp, φ⟩ := b
    cases Equiv.ext fix (f := φ) (g := Equiv.refl _)
    rfl
  subst hb
  rw [Cobordism.ofIso]
  exact Cobordism.transport_refl _

end FoamCat

end
