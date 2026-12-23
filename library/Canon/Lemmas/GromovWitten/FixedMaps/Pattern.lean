/-
How the parts of a fixed map are glued.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Slots
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing

/-!
# The gluing pattern of a fixed map

A fixed map is glued from the stable curves of its vertices and from spheres.  Every sphere has
three marked points, its two ends and one more, so that it is stable.

## Main definitions

* `GromovWitten.FixedMaps.joins`: the pairs of marked points of the parts that become nodes.

## Main results

* `GromovWitten.FixedMaps.exists_isGluingPattern`
-/

open Function Set GromovWitten.TorusKnotBrane StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)
  (N : Fin a ⊕ Fin b → ℕ)

/-- The parts of a fixed map: the curves of the vertices that are not points, and the covers. -/
abbrev PartIndex : Type :=
  {v // ¬ IsPoint Γ m v} ⊕ Fin e

/-- The genus of a part. -/
abbrev partGenus : PartIndex Γ m → ℕ :=
  Sum.elim (fun v => Γ.genus v) fun _ => 0

/-- The number of marked points of a part. -/
abbrev partPoints : PartIndex Γ m → ℕ :=
  Sum.elim (fun v => N v) fun _ => 3

/-- The marked point of a cover at an end. -/
def tip (s : Fin e × Bool) : Σ p, Fin (partPoints Γ m N p) :=
  ⟨.inr s.1, if s.2 then (1 : Fin 3) else (0 : Fin 3)⟩

variable {Γ m N} in
/-- A marked point of the curve of a vertex. -/
def seat (v : {v // ¬ IsPoint Γ m v}) (x : Fin (N v)) : Σ p, Fin (partPoints Γ m N p) :=
  ⟨.inl v, x⟩

/-- The pairs of marked points of the parts that are glued to nodes: the end of a cover and the
point of a curve with its number, or two ends of covers that meet at a point. -/
def joins : Set (Sym2 (Σ p, Fin (partPoints Γ m N p))) :=
  {z | (∃ (v : {v // ¬ IsPoint Γ m v}) (x : Fin (N v)) (s : Fin e × Bool),
      (slots Γ m v)[(x : ℕ)]? = some (.inl s) ∧ z = s(seat v x, tip Γ m N s)) ∨
    ∃ s t, s ≠ t ∧ slotVertex Γ m (.inl s) = slotVertex Γ m (.inl t) ∧
      IsPoint Γ m (slotVertex Γ m (.inl s)) ∧ z = s(tip Γ m N s, tip Γ m N t)}

variable {Γ m N}

theorem injective_tip : Injective (tip Γ m N) := by
  rintro ⟨k, s⟩ ⟨l, t⟩ hst
  obtain ⟨hkl, hst⟩ := Sigma.mk.inj_iff.1 hst
  obtain rfl := Sum.inr_injective hkl
  cases s <;> cases t <;> simp_all

theorem tip_ne_seat {s : Fin e × Bool} {v : {v // ¬ IsPoint Γ m v}} {x : Fin (N v)} :
    tip Γ m N s ≠ seat v x := fun hs => by
  cases congrArg Sigma.fst hs

/-- At a vertex that is a point there are at most two ends of covers and marked points. -/
theorem eq_or_eq_of_isPoint {v : Fin a ⊕ Fin b} (hv : IsPoint Γ m v)
    {x y z : Fin e × Bool ⊕ Fin (h + n)} (hx : slotVertex Γ m x = v) (hy : slotVertex Γ m y = v)
    (hz : slotVertex Γ m z = v) (hxy : x ≠ y) : z = x ∨ z = y := by
  classical
  by_contra! hne
  have hcard : ({x, y, z} : Finset _).card ≤ (slots Γ m v).toFinset.card :=
    Finset.card_le_card fun w hw => by
      rw [List.mem_toFinset, mem_slots]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
  rw [Finset.card_eq_three.2 ⟨x, y, z, hxy, hne.1.symm, hne.2.symm, rfl⟩] at hcard
  have := hcard.trans (List.toFinset_card_le _)
  have := hv
  unfold IsPoint at this
  omega

instance : DecidablePred (IsPoint Γ m) := fun _ => Nat.decLe _ _

/-- Every end of a cover and every marked point has its counterpart at its vertex: the point of the
curve with its number, or, if the vertex is a point, the end `c v` of a cover. -/
theorem exists_spot (hN : ∀ v, ¬ IsPoint Γ m v → (slots Γ m v).length = N v)
    (c : ∀ v, IsPoint Γ m v → Fin e × Bool) :
    ∃ spot : Fin e × Bool ⊕ Fin (h + n) → Σ p, Fin (partPoints Γ m N p),
      (∀ x (hx : IsPoint Γ m (slotVertex Γ m x)), spot x = tip Γ m N (c _ hx)) ∧
      ∀ (v : {v // ¬ IsPoint Γ m v}) (y : Fin (N v)) x,
        (slots Γ m v)[(y : ℕ)]? = some x ↔ spot x = seat v y := by
  have hseat (x) (hx : ¬ IsPoint Γ m (slotVertex Γ m x)) :
      ∃ y : Fin (N (slotVertex Γ m x)), (slots Γ m (slotVertex Γ m x))[(y : ℕ)]? = some x := by
    obtain ⟨y, hy, h⟩ := exists_getElem?_slots (Γ := Γ) (m := m) x
    exact ⟨⟨y, hN _ hx ▸ hy⟩, h⟩
  choose q hq using hseat
  refine ⟨fun x => if hx : IsPoint Γ m (slotVertex Γ m x) then tip Γ m N (c _ hx) else
    seat ⟨_, hx⟩ (q x hx), fun x hx => dif_pos hx, fun v y x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨v, hv⟩ := v
    obtain rfl := slotVertex_of_getElem? h
    refine (dif_neg hv).trans (congrArg (seat ⟨_, hv⟩) (Fin.ext ?_))
    exact (List.getElem?_inj (by rw [hN _ hv]; exact (q x hv).2) nodup_slots).1
      ((hq x hv).trans h.symm)
  · by_cases hx : IsPoint Γ m (slotVertex Γ m x)
    · exact absurd ((dif_pos hx).symm.trans h) tip_ne_seat
    · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 ((dif_neg hx).symm.trans h)
      obtain rfl := Sum.inl_injective h₁
      rw [← eq_of_heq h₂]
      exact hq x hx

/-- **The parts of a fixed map can be glued**: the ends of covers and the marked points form a
gluing pattern.  The first marked points of the result are those of the map. -/
theorem exists_isGluingPattern (hN : ∀ v, ¬ IsPoint Γ m v → (slots Γ m v).length = N v)
    (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v) :
    ∃ (r : ℕ) (leg : Fin (h + n + r) → Σ p, Fin (partPoints Γ m N p)),
      IsGluingPattern (partGenus Γ m) (partPoints Γ m N) g (h + n + r) (joins Γ m N) leg ∧
      ∀ y, (∀ (v : {v // ¬ IsPoint Γ m v}) (x : Fin (N v)),
          (slots Γ m v)[(x : ℕ)]? = some (.inr y) → leg (y.castAdd r) = seat v x) ∧
        ∀ s, slotVertex Γ m (.inr y) = slotVertex Γ m (.inl s) →
          IsPoint Γ m (slotVertex Γ m (.inl s)) → leg (y.castAdd r) = tip Γ m N s := by
  classical
  choose c hc using hpt
  obtain ⟨spot, hp, hs⟩ := exists_spot hN c
  have hcc {v w} (hv : IsPoint Γ m v) (hw : IsPoint Γ m w) (hvw : v = w) : c v hv = c w hw := by
    subst hvw
    rfl
  have hseat (x) (hx : ¬ IsPoint Γ m (slotVertex Γ m x)) : ∃ y : Fin (N (slotVertex Γ m x)),
      spot x = seat ⟨_, hx⟩ y := by
    obtain ⟨y, hy, h⟩ := exists_getElem?_slots (Γ := Γ) (m := m) x
    exact ⟨⟨y, hN _ hx ▸ hy⟩, (hs ⟨_, hx⟩ ⟨y, hN _ hx ▸ hy⟩ x).1 h⟩
  have hinj {x x'} (hxx : spot x = spot x') : x = x' ∨ ∃ _ : IsPoint Γ m (slotVertex Γ m x),
      slotVertex Γ m x' = slotVertex Γ m x := by
    by_cases hx : IsPoint Γ m (slotVertex Γ m x)
    · by_cases hx' : IsPoint Γ m (slotVertex Γ m x')
      · rw [hp x hx, hp x' hx'] at hxx
        exact .inr ⟨hx, by rw [← hc _ hx', ← injective_tip hxx, hc]⟩
      · obtain ⟨y, hy⟩ := hseat x' hx'
        exact absurd ((hp x hx).symm.trans (hxx.trans hy)) tip_ne_seat
    · obtain ⟨y, hy⟩ := hseat x hx
      exact .inl (Option.some_injective _
        (((hs ⟨_, hx⟩ y x).2 hy).symm.trans ((hs ⟨_, hx⟩ y x').2 (hxx.symm.trans hy))))
  have hJ (z) : z ∈ joins Γ m N ↔
      ∃ s, spot (.inl s) ≠ tip Γ m N s ∧ z = s(spot (.inl s), tip Γ m N s) := by
    refine ⟨?_, ?_⟩
    · rintro (⟨v, x, s, hx, rfl⟩ | ⟨s, t, hst, hv, hpt, rfl⟩)
      · rw [← (hs v x _).1 hx]
        exact ⟨s, fun h => tip_ne_seat (h.symm.trans ((hs v x _).1 hx)), rfl⟩
      · have hpt' : IsPoint Γ m (slotVertex Γ m (.inl t)) := hv ▸ hpt
        rcases eq_or_eq_of_isPoint hpt rfl hv.symm (hc _ hpt)
          (Sum.inl_injective.ne hst) with h | h
        · have h := Sum.inl_injective h
          have ht : spot (.inl t) = tip Γ m N s := by rw [hp _ hpt', hcc hpt' hpt hv.symm, h]
          exact ⟨t, by rw [ht]; exact injective_tip.ne hst, by rw [ht]⟩
        · have h := Sum.inl_injective h
          have hs : spot (.inl s) = tip Γ m N t := by rw [hp _ hpt, h]
          exact ⟨s, by rw [hs]; exact injective_tip.ne hst.symm, by rw [hs, Sym2.eq_swap]⟩
    · rintro ⟨s, hne, rfl⟩
      by_cases hx : IsPoint Γ m (slotVertex Γ m (.inl s))
      · rw [hp _ hx] at hne ⊢
        exact .inr ⟨_, s, fun h => hne (congrArg _ h), hc _ hx, (hc _ hx).symm ▸ hx, rfl⟩
      · obtain ⟨y, hy⟩ := hseat _ hx
        exact .inl ⟨_, y, s, (hs ⟨_, hx⟩ y _).2 hy, by rw [hy]⟩
  have hfix {x t} (h : spot x = tip Γ m N t) : spot (.inl t) = tip Γ m N t := by
    by_cases hx : IsPoint Γ m (slotVertex Γ m x)
    · have ht : c _ hx = t := injective_tip ((hp x hx).symm.trans h)
      have hv : slotVertex Γ m (.inl t) = slotVertex Γ m x := ht ▸ hc _ hx
      rw [hp _ (hv ▸ hx), hcc (hv ▸ hx) hx hv, ht]
    · obtain ⟨y, hy⟩ := hseat x hx
      exact absurd (h.symm.trans hy) tip_ne_seat
  have hdisj {s t} (hsn : spot (.inl s) ≠ tip Γ m N s) (htn : spot (.inl t) ≠ tip Γ m N t) {p}
      (hps : p ∈ s(spot (.inl s), tip Γ m N s)) (hpt : p ∈ s(spot (.inl t), tip Γ m N t)) :
      s = t := by
    rcases Sym2.mem_iff.1 hps with rfl | rfl <;> rcases Sym2.mem_iff.1 hpt with h | h
    · obtain h | ⟨hx, hv⟩ := hinj h
      · exact Sum.inl_injective h
      · by_contra hst
        rcases eq_or_eq_of_isPoint hx rfl hv (hc _ hx) (Sum.inl_injective.ne hst) with h' | h'
        · exact hsn ((hp _ hx).trans (congrArg _ (Sum.inl_injective h')))
        · exact htn ((hp _ (hv ▸ hx)).trans (congrArg _ ((hcc (hv ▸ hx) hx hv).trans
            (Sum.inl_injective h'))))
    · exact absurd (hfix h) htn
    · exact absurd (hfix h.symm) hsn
    · exact injective_tip h
  have hmark : Injective fun y => spot (.inr y) := fun y y' hy => by
    obtain h | ⟨hx, hv⟩ := hinj hy
    · exact Sum.inr_injective h
    · by_contra hyy
      rcases eq_or_eq_of_isPoint hx rfl hv (hc _ hx) (Sum.inr_injective.ne hyy) with h | h <;>
        cases h
  have hfree (y) : ∀ z ∈ joins Γ m N, spot (.inr y) ∉ z := fun z hz hy => by
    obtain ⟨s, hsn, rfl⟩ := (hJ z).1 hz
    rcases Sym2.mem_iff.1 hy with h | h
    · obtain h | ⟨hx, hv⟩ := hinj h
      · cases h
      · rcases eq_or_eq_of_isPoint hx rfl hv (hc _ hx) Sum.inr_ne_inl with h | h
        · cases h
        · exact hsn ((hp _ (hv ▸ hx)).trans (congrArg _ ((hcc (hv ▸ hx) hx hv).trans
            (Sum.inl_injective h))))
    · exact hsn (hfix h)
  -- the marked points that are not glued
  let R := {p // (∀ z ∈ joins Γ m N, p ∉ z) ∧ p ∉ range fun y => spot (.inr y)}
  let E : Fin (Nat.card R) ≃ R := (Finite.equivFin R).symm
  obtain ⟨leg, hl, hr⟩ : ∃ leg : Fin (h + n + Nat.card R) → Σ p, Fin (partPoints Γ m N p),
      (∀ y, leg (Fin.castAdd _ y) = spot (.inr y)) ∧ ∀ k, leg (Fin.natAdd _ k) = (E k).1 :=
    ⟨fun k => Fin.addCases (fun y => spot (.inr y)) (fun k => (E k).1) k, by simp, by simp⟩
  refine ⟨_, leg, ?_, fun y => ⟨fun v x hx => (hl y).trans ((hs v x _).1 hx), fun s hy hv => ?_⟩⟩
  swap
  · rw [hl, hp _ (hy ▸ hv)]
    rcases eq_or_eq_of_isPoint hv rfl hy (hc _ hv) Sum.inl_ne_inr with h | h
    · rw [hcc (hy ▸ hv) hv hy, Sum.inl_injective h]
    · cases h
  -- the part at a vertex
  let κ (v) : PartIndex Γ m := if hv : IsPoint Γ m v then .inr (c v hv).1 else .inl ⟨v, hv⟩
  have hκ (x) : (spot x).1 = κ (slotVertex Γ m x) := by
    by_cases hx : IsPoint Γ m (slotVertex Γ m x)
    · simp only [κ, hp x hx, dif_pos hx]
      rfl
    · obtain ⟨y, hy⟩ := hseat x hx
      simp only [κ, hy, dif_neg hx]
      rfl
  exact
    { nonempty := by
        obtain ⟨v⟩ := Γ.connected.nonempty
        exact ⟨κ v⟩
      injective_leg := fun k l hkl => by
        induction k using Fin.addCases with
        | left y =>
          induction l using Fin.addCases with
          | left y' => rw [hmark ((hl y).symm.trans (hkl.trans (hl y')))]
          | right l => exact absurd ⟨y, (hl y).symm.trans (hkl.trans (hr l))⟩ (E l).2.2
        | right k =>
          induction l using Fin.addCases with
          | left y => exact absurd ⟨y, (hl y).symm.trans (hkl.symm.trans (hr k))⟩ (E k).2.2
          | right l => rw [E.injective (Subtype.ext ((hr k).symm.trans (hkl.trans (hr l))))]
      not_isDiag := fun z hz => by
        obtain ⟨s, hsn, rfl⟩ := (hJ z).1 hz
        exact Sym2.mk_isDiag_iff.not.2 hsn
      disjoint := fun z hz z' hz' p hp hp' => by
        obtain ⟨s, hsn, rfl⟩ := (hJ z).1 hz
        obtain ⟨t, htn, rfl⟩ := (hJ z').1 hz'
        rw [hdisj hsn htn hp hp']
      leg_notMem := fun k => by
        induction k using Fin.addCases with
        | left y => exact (hl y).symm ▸ hfree y
        | right k => exact (hr k).symm ▸ (E k).2.1
      covers := fun p => by
        by_cases hz : ∃ z ∈ joins Γ m N, p ∈ z
        · exact .inr hz
        · by_cases hp : p ∈ range fun y => spot (.inr y)
          · obtain ⟨y, rfl⟩ := hp
            exact .inl ⟨_, hl y⟩
          · exact .inl ⟨Fin.natAdd _ (E.symm ⟨p, fun z hz' hp' => hz ⟨z, hz', hp'⟩, hp⟩), by
              rw [hr, E.apply_symm_apply]⟩
      connected := by
        set r := fun p q : PartIndex Γ m =>
          ∃ z ∈ joins Γ m N, ∃ x ∈ z, ∃ y ∈ z, x.1 = p ∧ y.1 = q with hrdef
        have hrel (s) : Relation.EqvGen r (.inr s.1) (κ (slotVertex Γ m (.inl s))) := by
          by_cases hsn : spot (.inl s) = tip Γ m N s
          · rw [← hκ, hsn]
            exact .refl _
          · exact .rel _ _ ⟨_, (hJ _).2 ⟨s, hsn, rfl⟩, _, Sym2.mem_mk_right _ _, _,
              Sym2.mem_mk_left _ _, rfl, hκ _⟩
        have hV (v w) : Relation.EqvGen r (κ v) (κ w) := by
          obtain ⟨p⟩ := Γ.connected.preconnected v w
          induction p with
          | nil => exact .refl _
          | cons hadj _ ih =>
            refine .trans _ _ _ ?_ ih
            obtain ⟨-, ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
            · exact .trans _ _ _ (.symm _ _ (hrel (l, false))) (hrel (l, true))
            · exact .trans _ _ _ (.symm _ _ (hrel (l, true))) (hrel (l, false))
        have hP (p : PartIndex Γ m) : ∃ v, Relation.EqvGen r p (κ v) := by
          rcases p with v | k
          · refine ⟨v.1, ?_⟩
            rw [show κ v.1 = .inl v from dif_neg v.2]
            exact .refl _
          · exact ⟨_, hrel (k, false)⟩
        intro p q
        obtain ⟨v, hv⟩ := hP p
        obtain ⟨w, hw⟩ := hP q
        exact .trans _ _ _ hv (.trans _ _ _ (hV v w) (.symm _ _ hw))
      genus_eq := by
        have hA : InjOn (fun s => s(spot (.inl s), tip Γ m N s))
            {s | spot (.inl s) = tip Γ m N s}ᶜ := fun s hsn t htn hst =>
          hdisj hsn htn (Sym2.mem_mk_right _ _) ((show s(spot (.inl s), tip Γ m N s) =
            s(spot (.inl t), tip Γ m N t) from hst) ▸ Sym2.mem_mk_right _ _)
        have h₁ : (joins Γ m N).ncard = {s | spot (.inl s) = tip Γ m N s}ᶜ.ncard := by
          rw [← hA.ncard_image]
          congr 1
          ext z
          rw [hJ]
          exact exists_congr fun s => and_congr_right fun _ => eq_comm
        have h₂ : {s | spot (.inl s) = tip Γ m N s}.ncard =
            Fintype.card {v // IsPoint Γ m v} := by
          have hr : {s | spot (.inl s) = tip Γ m N s} =
              range fun v : {v // IsPoint Γ m v} => c v v.2 := by
            ext s
            refine ⟨fun h => ?_, ?_⟩
            · by_cases hx : IsPoint Γ m (slotVertex Γ m (.inl s))
              · exact ⟨⟨_, hx⟩, injective_tip ((hp _ hx).symm.trans h)⟩
              · obtain ⟨y, hy⟩ := hseat _ hx
                exact absurd (h.symm.trans hy) tip_ne_seat
            · rintro ⟨⟨v, hv⟩, rfl⟩
              exact (hp _ ((hc v hv).symm ▸ hv)).trans
                (congrArg _ (hcc ((hc v hv).symm ▸ hv) hv (hc v hv)))
          rw [hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_eq_fintype_card]
          exact fun v w hvw => Subtype.ext (by rw [← hc v v.2, ← hc w w.2, hvw])
        have h₃ := Set.ncard_add_ncard_compl {s | spot (.inl s) = tip Γ m N s}
        have h₄ := Fintype.sum_subtype_add_sum_subtype (IsPoint Γ m) fun _ => 1
        have h₅ := Fintype.sum_subtype_add_sum_subtype (IsPoint Γ m) fun v => (Γ.genus v : ℕ)
        have h₆ : ∑ v : {v // IsPoint Γ m v}, (Γ.genus v : ℕ) = 0 :=
          Finset.sum_eq_zero fun v _ => by
            have := List.length_pos_of_mem (mem_slots.2 (hc v v.2))
            have hv := v.2
            unfold IsPoint at hv
            omega
        have h₇ := Γ.genus_eq
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_sum,
          Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
          at h₃ h₄
        rw [Fintype.sum_sum_type, Fintype.card_sum, Fintype.card_fin]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero]
        omega }

end GromovWitten.FixedMaps
