/-
How the parts of a curve are glued along a graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Assembly
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing

/-!
# The gluing pattern of a graph

A curve that is put together along a graph is glued from the stable curves of the vertices and from
spheres.  Every sphere has three marked points, its two ends and one more, so that it is stable.

## Main definitions

* `GromovWitten.CurveGraph.joins`: the pairs of marked points of the parts that become nodes.

## Main results

* `GromovWitten.CurveGraph.exists_isGluingPattern`
-/

open Function Set StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.CurveGraph

variable {V E : Type} [DecidableEq V] {n : ℕ} (Γ : CurveGraph V E n)

/-- The parts of a curve: the curves of the vertices that are not points, and the spheres. -/
abbrev PartIndex : Type :=
  {v // ¬ Γ.IsPoint v} ⊕ E

/-- The genus of a part. -/
abbrev partGenus : Γ.PartIndex → ℕ :=
  Sum.elim (fun v => Γ.genus v) fun _ => 0

/-- The number of marked points of a part. -/
abbrev partPoints : Γ.PartIndex → ℕ :=
  Sum.elim (fun v => Γ.numPoints v) fun _ => 3

/-- The marked point of a sphere at an end. -/
def tip (s : E × Bool) : Σ p, Fin (Γ.partPoints p) :=
  ⟨.inr s.1, if s.2 then (1 : Fin 3) else (0 : Fin 3)⟩

variable {Γ} in
/-- A marked point of the curve of a vertex. -/
def seat (v : {v // ¬ Γ.IsPoint v}) (x : Fin (Γ.numPoints v)) : Σ p, Fin (Γ.partPoints p) :=
  ⟨.inl v, x⟩

/-- The pairs of marked points of the parts that are glued to nodes: the end of a sphere and the
point of a curve with its number, or two ends of spheres that meet at a point. -/
def joins : Set (Sym2 (Σ p, Fin (Γ.partPoints p))) :=
  {z | (∃ (v : {v // ¬ Γ.IsPoint v}) (x : Fin (Γ.numPoints v)) (s : E × Bool),
      (Γ.slots v)[(x : ℕ)]? = some (.inl s) ∧ z = s(seat v x, Γ.tip s)) ∨
    ∃ s t, s ≠ t ∧ Γ.slotVertex (.inl s) = Γ.slotVertex (.inl t) ∧
      Γ.IsPoint (Γ.slotVertex (.inl s)) ∧ z = s(Γ.tip s, Γ.tip t)}

variable {Γ}

theorem injective_tip : Injective Γ.tip := by
  rintro ⟨k, s⟩ ⟨l, t⟩ hst
  obtain ⟨hkl, hst⟩ := Sigma.mk.inj_iff.1 hst
  obtain rfl := Sum.inr_injective hkl
  cases s <;> cases t <;> simp_all

theorem tip_ne_seat {s : E × Bool} {v : {v // ¬ Γ.IsPoint v}} {x : Fin (Γ.numPoints v)} :
    Γ.tip s ≠ seat v x := fun hs => by
  cases congrArg Sigma.fst hs

/-- Every end of a sphere and every marked point has its counterpart at its vertex: the point of the
curve with its number, or, if the vertex is a point, the end `c v` of a sphere. -/
theorem exists_spot (c : ∀ v, Γ.IsPoint v → E × Bool) :
    ∃ spot : E × Bool ⊕ Fin n → Σ p, Fin (Γ.partPoints p),
      (∀ x (hx : Γ.IsPoint (Γ.slotVertex x)), spot x = Γ.tip (c _ hx)) ∧
      ∀ (v : {v // ¬ Γ.IsPoint v}) (y : Fin (Γ.numPoints v)) x,
        (Γ.slots v)[(y : ℕ)]? = some x ↔ spot x = seat v y := by
  have hseat (x) (hx : ¬ Γ.IsPoint (Γ.slotVertex x)) :
      ∃ y : Fin (Γ.numPoints (Γ.slotVertex x)), (Γ.slots (Γ.slotVertex x))[(y : ℕ)]? = some x := by
    obtain ⟨y, hy, h⟩ := exists_getElem?_slots (Γ := Γ) x
    exact ⟨⟨y, hy.trans_eq (numPoints_of_not_isPoint hx).symm⟩, h⟩
  choose q hq using hseat
  refine ⟨fun x => if hx : Γ.IsPoint (Γ.slotVertex x) then Γ.tip (c _ hx) else
    seat ⟨_, hx⟩ (q x hx), fun x hx => dif_pos hx, fun v y x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨v, hv⟩ := v
    obtain rfl := slotVertex_of_getElem? h
    refine (dif_neg hv).trans (congrArg (seat ⟨_, hv⟩) (Fin.ext ?_))
    exact (List.getElem?_inj ((q x hv).2.trans_eq (numPoints_of_not_isPoint hv)) nodup_slots).1
      ((hq x hv).trans h.symm)
  · by_cases hx : Γ.IsPoint (Γ.slotVertex x)
    · exact absurd ((dif_pos hx).symm.trans h) tip_ne_seat
    · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 ((dif_neg hx).symm.trans h)
      obtain rfl := Sum.inl_injective h₁
      rw [← eq_of_heq h₂]
      exact hq x hx

/-- **The parts of a curve can be glued**: if the graph is connected, and every vertex that is a
point has an edge, then the ends of edges and the marked points form a gluing pattern.  The first
marked points of the result are those of the graph. -/
theorem exists_isGluingPattern [Fintype V] [Fintype E] [Nonempty V] (hΓ : Γ.IsConnected)
    (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) {g : ℕ}
    (hg : (∑ v, Γ.genus v) + Fintype.card E + 1 = g + Fintype.card V) :
    ∃ (r : ℕ) (leg : Fin (n + r) → Σ p, Fin (Γ.partPoints p)),
      IsGluingPattern Γ.partGenus Γ.partPoints g (n + r) Γ.joins leg ∧
      ∀ y, (∀ (v : {v // ¬ Γ.IsPoint v}) (x : Fin (Γ.numPoints v)),
          (Γ.slots v)[(x : ℕ)]? = some (.inr y) → leg (y.castAdd r) = seat v x) ∧
        ∀ s, Γ.slotVertex (.inr y) = Γ.slotVertex (.inl s) →
          Γ.IsPoint (Γ.slotVertex (.inl s)) → leg (y.castAdd r) = Γ.tip s := by
  classical
  choose c hc using hp
  obtain ⟨spot, hp, hs⟩ := exists_spot c
  have hcc {v w} (hv : Γ.IsPoint v) (hw : Γ.IsPoint w) (hvw : v = w) : c v hv = c w hw := by
    subst hvw
    rfl
  have hseat (x) (hx : ¬ Γ.IsPoint (Γ.slotVertex x)) : ∃ y : Fin (Γ.numPoints (Γ.slotVertex x)),
      spot x = seat ⟨_, hx⟩ y := by
    obtain ⟨y, hy, h⟩ := exists_getElem?_slots (Γ := Γ) x
    have hy' := hy.trans_eq (numPoints_of_not_isPoint hx).symm
    exact ⟨⟨y, hy'⟩, (hs ⟨_, hx⟩ ⟨y, hy'⟩ x).1 h⟩
  have hinj {x x'} (hxx : spot x = spot x') : x = x' ∨ ∃ _ : Γ.IsPoint (Γ.slotVertex x),
      Γ.slotVertex x' = Γ.slotVertex x := by
    by_cases hx : Γ.IsPoint (Γ.slotVertex x)
    · by_cases hx' : Γ.IsPoint (Γ.slotVertex x')
      · rw [hp x hx, hp x' hx'] at hxx
        exact .inr ⟨hx, by rw [← hc _ hx', ← injective_tip hxx, hc]⟩
      · obtain ⟨y, hy⟩ := hseat x' hx'
        exact absurd ((hp x hx).symm.trans (hxx.trans hy)) tip_ne_seat
    · obtain ⟨y, hy⟩ := hseat x hx
      exact .inl (Option.some_injective _
        (((hs ⟨_, hx⟩ y x).2 hy).symm.trans ((hs ⟨_, hx⟩ y x').2 (hxx.symm.trans hy))))
  have hJ (z) : z ∈ Γ.joins ↔
      ∃ s, spot (.inl s) ≠ Γ.tip s ∧ z = s(spot (.inl s), Γ.tip s) := by
    refine ⟨?_, ?_⟩
    · rintro (⟨v, x, s, hx, rfl⟩ | ⟨s, t, hst, hv, hpt, rfl⟩)
      · rw [← (hs v x _).1 hx]
        exact ⟨s, fun h => tip_ne_seat (h.symm.trans ((hs v x _).1 hx)), rfl⟩
      · have hpt' : Γ.IsPoint (Γ.slotVertex (.inl t)) := hv ▸ hpt
        rcases eq_or_eq_of_isPoint hpt rfl hv.symm (hc _ hpt)
          (Sum.inl_injective.ne hst) with h | h
        · have h := Sum.inl_injective h
          have ht : spot (.inl t) = Γ.tip s := by rw [hp _ hpt', hcc hpt' hpt hv.symm, h]
          exact ⟨t, by rw [ht]; exact injective_tip.ne hst, by rw [ht]⟩
        · have h := Sum.inl_injective h
          have hs : spot (.inl s) = Γ.tip t := by rw [hp _ hpt, h]
          exact ⟨s, by rw [hs]; exact injective_tip.ne hst.symm, by rw [hs, Sym2.eq_swap]⟩
    · rintro ⟨s, hne, rfl⟩
      by_cases hx : Γ.IsPoint (Γ.slotVertex (.inl s))
      · rw [hp _ hx] at hne ⊢
        exact .inr ⟨_, s, fun h => hne (congrArg _ h), hc _ hx, (hc _ hx).symm ▸ hx, rfl⟩
      · obtain ⟨y, hy⟩ := hseat _ hx
        exact .inl ⟨_, y, s, (hs ⟨_, hx⟩ y _).2 hy, by rw [hy]⟩
  have hfix {x t} (h : spot x = Γ.tip t) : spot (.inl t) = Γ.tip t := by
    by_cases hx : Γ.IsPoint (Γ.slotVertex x)
    · have ht : c _ hx = t := injective_tip ((hp x hx).symm.trans h)
      have hv : Γ.slotVertex (.inl t) = Γ.slotVertex x := ht ▸ hc _ hx
      rw [hp _ (hv ▸ hx), hcc (hv ▸ hx) hx hv, ht]
    · obtain ⟨y, hy⟩ := hseat x hx
      exact absurd (h.symm.trans hy) tip_ne_seat
  have hdisj {s t} (hsn : spot (.inl s) ≠ Γ.tip s) (htn : spot (.inl t) ≠ Γ.tip t) {p}
      (hps : p ∈ s(spot (.inl s), Γ.tip s)) (hpt : p ∈ s(spot (.inl t), Γ.tip t)) :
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
  have hfree (y) : ∀ z ∈ Γ.joins, spot (.inr y) ∉ z := fun z hz hy => by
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
  let R := {p // (∀ z ∈ Γ.joins, p ∉ z) ∧ p ∉ range fun y => spot (.inr y)}
  let ε : Fin (Nat.card R) ≃ R := (Finite.equivFin R).symm
  obtain ⟨leg, hl, hr⟩ : ∃ leg : Fin (n + Nat.card R) → Σ p, Fin (Γ.partPoints p),
      (∀ y, leg (Fin.castAdd _ y) = spot (.inr y)) ∧ ∀ k, leg (Fin.natAdd _ k) = (ε k).1 :=
    ⟨fun k => Fin.addCases (fun y => spot (.inr y)) (fun k => (ε k).1) k, by simp, by simp⟩
  refine ⟨_, leg, ?_, fun y => ⟨fun v x hx => (hl y).trans ((hs v x _).1 hx), fun s hy hv => ?_⟩⟩
  swap
  · rw [hl, hp _ (hy ▸ hv)]
    rcases eq_or_eq_of_isPoint hv rfl hy (hc _ hv) Sum.inl_ne_inr with h | h
    · rw [hcc (hy ▸ hv) hv hy, Sum.inl_injective h]
    · cases h
  -- the part at a vertex
  let κ (v) : Γ.PartIndex := if hv : Γ.IsPoint v then .inr (c v hv).1 else .inl ⟨v, hv⟩
  have hκ (x) : (spot x).1 = κ (Γ.slotVertex x) := by
    by_cases hx : Γ.IsPoint (Γ.slotVertex x)
    · simp only [κ, hp x hx, dif_pos hx]
      rfl
    · obtain ⟨y, hy⟩ := hseat x hx
      simp only [κ, hy, dif_neg hx]
      rfl
  exact
    { nonempty := by
        obtain ⟨v⟩ := ‹Nonempty V›
        exact ⟨κ v⟩
      injective_leg := fun k l hkl => by
        induction k using Fin.addCases with
        | left y =>
          induction l using Fin.addCases with
          | left y' => rw [hmark ((hl y).symm.trans (hkl.trans (hl y')))]
          | right l => exact absurd ⟨y, (hl y).symm.trans (hkl.trans (hr l))⟩ (ε l).2.2
        | right k =>
          induction l using Fin.addCases with
          | left y => exact absurd ⟨y, (hl y).symm.trans (hkl.symm.trans (hr k))⟩ (ε k).2.2
          | right l => rw [ε.injective (Subtype.ext ((hr k).symm.trans (hkl.trans (hr l))))]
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
        | right k => exact (hr k).symm ▸ (ε k).2.1
      covers := fun p => by
        by_cases hz : ∃ z ∈ Γ.joins, p ∈ z
        · exact .inr hz
        · by_cases hp : p ∈ range fun y => spot (.inr y)
          · obtain ⟨y, rfl⟩ := hp
            exact .inl ⟨_, hl y⟩
          · exact .inl ⟨Fin.natAdd _ (ε.symm ⟨p, fun z hz' hp' => hz ⟨z, hz', hp'⟩, hp⟩), by
              rw [hr, ε.apply_symm_apply]⟩
      connected := by
        set r := fun p q : Γ.PartIndex =>
          ∃ z ∈ Γ.joins, ∃ x ∈ z, ∃ y ∈ z, x.1 = p ∧ y.1 = q with hrdef
        have hrel (s) : Relation.EqvGen r (.inr s.1) (κ (Γ.slotVertex (.inl s))) := by
          by_cases hsn : spot (.inl s) = Γ.tip s
          · rw [← hκ, hsn]
            exact .refl _
          · exact .rel _ _ ⟨_, (hJ _).2 ⟨s, hsn, rfl⟩, _, Sym2.mem_mk_right _ _, _,
              Sym2.mem_mk_left _ _, rfl, hκ _⟩
        have hV (v w) : Relation.EqvGen r (κ v) (κ w) := by
          induction hΓ v w with
          | rel a b hab =>
            obtain ⟨l, rfl, rfl⟩ := hab
            exact .trans _ _ _ (.symm _ _ (hrel (l, false))) (hrel (l, true))
          | refl => exact .refl _
          | symm _ _ _ ih => exact .symm _ _ ih
          | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
        have hP (p : Γ.PartIndex) : ∃ v, Relation.EqvGen r p (κ v) := by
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
        have hA : InjOn (fun s => s(spot (.inl s), Γ.tip s))
            {s | spot (.inl s) = Γ.tip s}ᶜ := fun s hsn t htn hst =>
          hdisj hsn htn (Sym2.mem_mk_right _ _) ((show s(spot (.inl s), Γ.tip s) =
            s(spot (.inl t), Γ.tip t) from hst) ▸ Sym2.mem_mk_right _ _)
        have h₁ : (Γ.joins).ncard = {s | spot (.inl s) = Γ.tip s}ᶜ.ncard := by
          rw [← hA.ncard_image]
          congr 1
          ext z
          rw [hJ]
          exact exists_congr fun s => and_congr_right fun _ => eq_comm
        have h₂ : {s | spot (.inl s) = Γ.tip s}.ncard =
            Fintype.card {v // Γ.IsPoint v} := by
          have hr : {s | spot (.inl s) = Γ.tip s} =
              range fun v : {v // Γ.IsPoint v} => c v v.2 := by
            ext s
            refine ⟨fun h => ?_, ?_⟩
            · by_cases hx : Γ.IsPoint (Γ.slotVertex (.inl s))
              · exact ⟨⟨_, hx⟩, injective_tip ((hp _ hx).symm.trans h)⟩
              · obtain ⟨y, hy⟩ := hseat _ hx
                exact absurd (h.symm.trans hy) tip_ne_seat
            · rintro ⟨⟨v, hv⟩, rfl⟩
              exact (hp _ ((hc v hv).symm ▸ hv)).trans
                (congrArg _ (hcc ((hc v hv).symm ▸ hv) hv (hc v hv)))
          rw [hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_eq_fintype_card]
          exact fun v w hvw => Subtype.ext (by rw [← hc v v.2, ← hc w w.2, hvw])
        have h₃ := Set.ncard_add_ncard_compl {s | spot (.inl s) = Γ.tip s}
        have h₄ := Fintype.sum_subtype_add_sum_subtype (Γ.IsPoint) fun _ => 1
        have h₅ := Fintype.sum_subtype_add_sum_subtype (Γ.IsPoint) fun v => (Γ.genus v : ℕ)
        have h₆ : ∑ v : {v // Γ.IsPoint v}, (Γ.genus v : ℕ) = 0 :=
          Finset.sum_eq_zero fun v _ => by
            have := List.length_pos_of_mem (mem_slots.2 (hc v v.2))
            have hv := v.2
            unfold IsPoint at hv
            omega
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
          Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool] at h₃ h₄
        rw [Fintype.sum_sum_type, Fintype.card_sum]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero]
        omega }

end GromovWitten.CurveGraph
