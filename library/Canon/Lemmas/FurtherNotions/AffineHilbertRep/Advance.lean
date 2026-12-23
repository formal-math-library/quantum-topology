import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Crossing
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.Composite

/-!
# The advance of the curves of an oriented diagram

An oriented annular diagram advances by the number of periods, counted with sign, that its oriented
curves pass in the universal cover. As long as no closed curve around the hole is formed, the
advance of a composite is the sum of the advances.

## Main results

* `FurtherNotions.advance_comp`: the advance is additive.
* `FurtherNotions.advance_adjoint`: reflection changes its sign.
* `FurtherNotions.advance_rotation_one`: a turn by one point, with all curves running outwards, advances
  by one period.
-/

namespace FurtherNotions

open AnnularTL AnnularTL.Winding AnnularTL.Oriented

section Pairing

variable {W : Type*} [Fintype W]

/-- The sum of the windings of a pairing at the points where its curves start, `s` telling which
these are. -/
def startWinding (σ : W → W × ℤ) (s : W → Bool) : ℤ :=
  ∑ x, if s x then (σ x).2 else 0

/-- Gluing a point where a curve ends to one where a curve starts keeps the sum of the windings,
unless this closes a curve with a winding. -/
theorem startWinding_glueArc [DecidableEq W] {σ : W → W × ℤ} {S : Set W} (h : IsPartial σ S)
    {s : W → Bool} (hs : ∀ x, x ∉ S → s (σ x).1 = !s x) {y y' : W} (hy : y ∉ S) (hy' : y' ∉ S)
    (hne : y ≠ y') (hyy : s y' = !s y) (hclose : (σ y).1 = y' → (σ y).2 = 0) :
    startWinding (glueArc σ y y') s = startWinding σ s := by
  obtain ⟨z, a, hz⟩ : ∃ z a, σ y = (z, a) := ⟨_, _, rfl⟩
  obtain ⟨z', b, hz'⟩ : ∃ z b, σ y' = (z, b) := ⟨_, _, rfl⟩
  have hzy : z ≠ y := fun e => hy ((h.fixed y).1 (by rw [hz, e]))
  have hzy' : z' ≠ y' := fun e => hy' ((h.fixed y').1 (by rw [hz', e]))
  have sz : σ z = (y, -a) := by simpa [hz] using h.symm y
  have sz' : σ z' = (y', -b) := by simpa [hz'] using h.symm y'
  have oz : s z = !s y := by simpa [hz] using hs y hy
  have oz' : s z' = s y := by simpa [hz', hyy] using hs y' hy'
  rw [← sub_eq_zero, startWinding, startWinding, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ ({y, y', z, z'} : Finset W)) fun x _ hx => ?_]
  · have hy0 : glueArc σ y y' y = (y, 0) := by simp [glueArc]
    have hy0' : glueArc σ y y' y' = (y', 0) := by simp [glueArc]
    by_cases hc : z = y'
    · subst hc
      have := sz.symm.trans hz'
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have ha : a = 0 := by simpa [hz] using hclose (by rw [hz])
      rw [show ({y, z, z, y} : Finset W) = {y, z} by ext; simp; tauto, Finset.sum_pair hne]
      simp [hy0, hy0', hz, sz, ha]
    · have hzy2 : z' ≠ y := fun e => by
        rw [e, hz] at sz'
        exact hc (congrArg Prod.fst sz')
      have hzz : z ≠ z' := fun e => by
        rw [e, sz'] at sz
        exact hne (congrArg Prod.fst sz).symm
      have g1 : glueArc σ y y' z = (z', -a + b) := by
        simp [glueArc, hzy, hc, sz, hz']
      have g2 : glueArc σ y y' z' = (z, -b + a) := by
        simp [glueArc, hzy2, hzy', sz', hz, hne.symm]
      rw [Finset.sum_insert (by simp [hne, hzy.symm, hzy2.symm]),
        Finset.sum_insert (by simp [Ne.symm hc, hzy'.symm]), Finset.sum_pair hzz]
      simp only [hy0, hy0', g1, g2, hz, hz', sz, sz', oz, oz', hyy]
      cases s y <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
    have h3 : (σ x).1 ≠ y := fun e => by
      have := h.symm x
      rw [e, hz] at this
      exact hx3 (congrArg Prod.fst this).symm
    have h4 : (σ x).1 ≠ y' := fun e => by
      have := h.symm x
      rw [e, hz'] at this
      exact hx4 (congrArg Prod.fst this).symm
    simp [glueArc, hx1, hx2, h3, h4]

omit [Fintype W] in
/-- Gluing an end to a start leaves curves that start at one end and end at the other. -/
theorem start_glueArc [DecidableEq W] {σ : W → W × ℤ} {S : Set W} {s : W → Bool}
    (hs : ∀ x, x ∉ S → s (σ x).1 = !s x) {y y' : W} (hy : y ∉ S) (hy' : y' ∉ S)
    (hyy : s y' = !s y) (x : W) (hx : x ∉ insert y (insert y' S)) :
    s (glueArc σ y y' x).1 = !s x := by
  simp only [Set.mem_insert_iff, not_or] at hx
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have h0 := hs x hx3
  have h1 := hs y hy
  have h2 := hs y' hy'
  simp only [glueArc, hx1, hx2, or_self, if_false]
  split_ifs with h3 h4
  · rw [h2, hyy, ← h0, h3, Bool.not_not]
  · rw [h1, ← hyy, ← h0, h4]
  · exact h0

/-- Gluing ends to starts keeps the sum of the windings, if no curve with a winding is closed. -/
theorem startWinding_glueList [DecidableEq W] {s : W → Bool} (l : List (W × W)) :
    ∀ {σ : W → W × ℤ} {S : Set W}, IsPartial σ S → (∀ x, x ∉ S → s (σ x).1 = !s x) →
      (ends l).Nodup → (∀ x ∈ ends l, x ∉ S) → (∀ yy ∈ l, s yy.2 = !s yy.1) → ∀ c e,
        (glueList (σ, c, e) l).2.2 = e → startWinding (glueList (σ, c, e) l).1 s =
          startWinding σ s := by
  induction l with
  | nil => intros; rfl
  | cons a l ih =>
    intro σ S h hs hl hS hyy c e he
    obtain ⟨y, y'⟩ := a
    simp only [ends_cons, List.nodup_cons, List.mem_cons, not_or, forall_eq_or_imp] at hl hS hyy
    rw [glueList_cons] at he ⊢
    have hle := glueList_counts_add l (glueArc σ y y') (glueStep (σ, c, e) (y, y')).2.1
      (glueStep (σ, c, e) (y, y')).2.2
    have hstep : e ≤ (glueStep (σ, c, e) (y, y')).2.2 := by
      simp only [glueStep]
      split_ifs <;> simp
    have he' : (glueStep (σ, c, e) (y, y')).2.2 = e := by
      have := congrArg (fun t => t.2.2) hle
      simp only at this
      have h2 : (glueList (glueStep (σ, c, e) (y, y')) l).2.2 = e := he
      rw [show glueStep (σ, c, e) (y, y') = (glueArc σ y y', (glueStep (σ, c, e) (y, y')).2.1,
        (glueStep (σ, c, e) (y, y')).2.2) from rfl, this] at h2
      omega
    have hclose : (σ y).1 = y' → (σ y).2 = 0 := by
      intro hc
      by_contra h0
      simp [glueStep, hc, h0] at he'
    rw [show glueStep (σ, c, e) (y, y') = (glueArc σ y y', (glueStep (σ, c, e) (y, y')).2.1,
        (glueStep (σ, c, e) (y, y')).2.2) from rfl, he'] at he ⊢
    rw [ih (h.glueArc hS.1 hS.2.1 hl.1.1) (start_glueArc hs hS.1 hS.2.1 hyy.1) hl.2.2
      (fun x hx => by
      simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun e => hl.1.2 (e ▸ hx), fun e => hl.2.1 (e ▸ hx), hS.2.2 x hx⟩) hyy.2 _ _ he]
    exact startWinding_glueArc h hs hS.1 hS.2.1 hl.1.1 hyy.1 hclose

end Pairing

variable {n p q : ℕ}

/-- The number of periods by which the curves of an oriented diagram advance. -/
def advance (D : Diagram n p) (f : Fin n → Bool) (g : Fin p → Bool) : ℤ :=
  startWinding (wind D) fun x => inward f g (lift 0 x)

/-- The oriented curves start at one end and end at the other. -/
theorem inward_wind {D : Diagram n p} {f : Fin n → Bool} {g : Fin p → Bool}
    (h : Consistent D f g) (x : Fin n ⊕ Fin p) :
    inward f g (lift 0 (wind D x).1) = !inward f g (lift 0 x) := by
  have h1 := h x
  rwa [arc_lift, zero_add, eq_translate_lift (lift _ _), inward_translate, split_lift] at h1

open Sum in
/-- The advance is additive when the gluing forms no closed curve around the hole. -/
theorem advance_comp {E : Diagram p q} {D : Diagram n p} {f : Fin n → Bool} {h : Fin p → Bool}
    {g : Fin q → Bool} (hD : Consistent D f h) (hE : Consistent E h g)
    (he : Gluing.essentialCircles E D = 0) :
    advance (E.comp D) f g = advance D f h + advance E h g := by
  let s : (Fin n ⊕ Fin p) ⊕ (Fin p ⊕ Fin q) → Bool :=
    Sum.elim (fun x => inward f h (lift 0 x)) fun x => inward h g (lift 0 x)
  have hs : ∀ x, x ∉ (∅ : Set ((Fin n ⊕ Fin p) ⊕ (Fin p ⊕ Fin q))) →
      s (joinArcs (wind D) (wind E) x).1 = !s x := by
    rintro (x | x) -
    · exact inward_wind hD x
    · exact inward_wind hE x
  have hfix := isPartial_glueList_mid (isPartial_wind D) (isPartial_wind E)
  have key := startWinding_glueList (s := s) (midPairs n p q)
    (isPartial_joinArcs (isPartial_wind D) (isPartial_wind E)) hs nodup_ends_midPairs
    (fun x _ => by simp) (by
      intro yy hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      simp [s, inward, lift]) 0 0 ((congrArg Prod.snd (circles_eq E D)).trans he)
  have hm1 : ∀ j, ((glueList (both E D, 0, 0) (midPairs n p q)).1 (inl (inr j))).2 = 0 :=
    fun j => hfix.winding_eq_zero ⟨j, Or.inl rfl⟩
  have hm2 : ∀ j, ((glueList (both E D, 0, 0) (midPairs n p q)).1 (inr (inl j))).2 = 0 :=
    fun j => hfix.winding_eq_zero ⟨j, Or.inr rfl⟩
  have ho1 : ∀ i, ((glueList (both E D, 0, 0) (midPairs n p q)).1 (inl (inl i))).2 =
      ((glue (wind D) (wind E)).1 (inl i)).2 := fun i => by
    simpa [pushArc] using
      congrArg Prod.snd (glue_spec (isPartial_wind D) (isPartial_wind E) (inl i))
  have ho2 : ∀ i, ((glueList (both E D, 0, 0) (midPairs n p q)).1 (inr (inr i))).2 =
      ((glue (wind D) (wind E)).1 (inr i)).2 := fun i => by
    simpa [pushArc] using
      congrArg Prod.snd (glue_spec (isPartial_wind D) (isPartial_wind E) (inr i))
  simp only [startWinding, Fintype.sum_sum_type, hm1, hm2, ho1, ho2, ite_self,
    Finset.sum_const_zero, zero_add, add_zero] at key
  simp only [advance, startWinding, wind_comp, Fintype.sum_sum_type]
  simp only [s, joinArcs, pushArc, lift, inward, Sum.elim_inl, Sum.elim_inr, Sum.map_inl,
    Sum.map_inr, add_assoc] at key ⊢
  exact key

/-- The windings at the two ends of a curve cancel. -/
theorem sum_wind (D : Diagram n p) : ∑ x, (wind D x).2 = 0 := by
  refine Finset.sum_involution (fun x _ => (wind D x).1) (fun x _ => ?_) (fun x _ _ hx => ?_)
    (fun _ _ => Finset.mem_univ _) fun x _ => congrArg Prod.fst ((isPartial_wind D).symm x)
  · rw [(isPartial_wind D).symm x]
    exact add_neg_cancel _
  · exact Set.notMem_empty _ (((isPartial_wind D).fixed x).1 hx)

/-- Reflection changes the sign of the advance. -/
theorem advance_adjoint (D : Diagram n p) (f : Fin n → Bool) (g : Fin p → Bool) :
    advance D.adjoint g f = -advance D f g := by
  have h : advance D.adjoint g f =
      ∑ x, if inward f g (lift 0 x) then 0 else (wind D x).2 := by
    rw [advance, startWinding, wind_adjoint]
    refine Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun x => ?_
    have hx : inward g f (lift 0 x) = !inward f g (lift 0 x.swap) := by
      rcases x with x | x <;> simp [inward, lift]
    show (if inward g f (lift 0 x) = true then (wind D x.swap).2 else 0) =
      if inward f g (lift 0 x.swap) = true then 0 else (wind D x.swap).2
    rw [hx]
    cases inward f g (lift 0 x.swap) <;> simp
  rw [eq_neg_iff_add_eq_zero, h, advance, startWinding, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (sum_wind D)
  split_ifs <;> simp

/-- The radial diagram does not advance. -/
theorem advance_id (f g : Fin n → Bool) : advance (Diagram.id n) f g = 0 := by
  rw [advance, startWinding]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h : (wind (Diagram.id n) x).2 = 0 := by rcases x with x | x <;> rfl
  rw [h, ite_self]

/-- A turn by one point, all curves running outwards, advances by one period. -/
theorem advance_rotation_one (hn : 0 < n) :
    advance (Diagram.rotation n 1) (fun _ => true) (fun _ => true) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : ∀ i : Fin (m + 1), (wind (Diagram.rotation (m + 1) 1) (Sum.inl i)).2 =
      if i = Fin.last m then 1 else 0 := by
    intro i
    show (Point.shift 1 ((0 : ℤ), i)).1 = _
    show (Point.pos ((0 : ℤ), i) + 1) / ((m + 1 : ℕ) : ℤ) = _
    have hi := i.isLt
    simp only [Point.pos, zero_mul, zero_add]
    split_ifs with h
    · rw [h]
      simp only [Fin.val_last]
      exact Int.ediv_self (by omega)
    · have : i.val ≠ m := fun e => h (Fin.ext e)
      exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [advance, startWinding, Fintype.sum_sum_type]
  simp [inward, lift, h]

end FurtherNotions
