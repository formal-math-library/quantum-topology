import Canon.Lemmas.Jacobi.LegSlide

/-!
# Sliding a chord with neighbouring feet along the skeleton

A chord whose two feet are neighbours on a component of the skeleton can be moved across a
neighbouring leg without changing the class of the diagram: the two diagrams in which the leg is
merged into a foot of the chord differ by the orientation of the new vertex.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} {κ : S → SiteKind}

/-- Merging a leg `x` into one foot `a` of a chord, or into its other foot `b`, gives diagrams
that differ by the orientation of the new vertex. -/
theorem iso_fuse_chord (X : TangleDiagram S) {a b x : X.L} (hax : a ≠ x) (hbx : b ≠ x)
    (hab : X.graph.pair (Sum.inr a) = Sum.inr b) :
    Iso κ (X.fuse a x hax) ((X.fuse b x hbx).swapSlots none 0 2) := by
  have hne : a ≠ b := by
    rintro rfl
    exact X.graph.pair_ne _ hab
  have hba : X.graph.pair (Sum.inr b) = Sum.inr a := ((X.graph.pair_eq_iff).mp hab).symm
  let H := HalfEdge (Option X.V) {l : X.L // l ≠ x}
  let p : H → H := fun z => (X.fuse b x hbx).graph.pair z
  let σ : H → H := fun z => Equiv.swap (Sum.inl (none, 0) : H) (Sum.inl (none, 2)) z
  let φ : HalfEdge X.V X.L → H := fun y => fuseEquiv a x hax (Sum.inl y)
  let ψ : HalfEdge X.V X.L → H := fun y => fuseEquiv b x hbx (Sum.inl y)
  have hid : ∀ z : H,
      halfEdgeEquiv (Equiv.refl (Option X.V)) (Equiv.refl {l : X.L // l ≠ x}) z = z := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have f0 : p (Sum.inl (none, 0)) = Sum.inr ⟨b, hbx⟩ := fuse_pair_none_zero X hbx
  have fl : p (Sum.inr ⟨b, hbx⟩) = Sum.inl (none, 0) := fuse_pair_leg X hbx
  have fe : ∀ y, p (ψ y) = ψ (X.graph.pair y) := fuse_pair_emb X hbx
  have s0 : σ (Sum.inl (none, 0)) = Sum.inl (none, 2) := Equiv.swap_apply_left _ _
  have s2 : σ (Sum.inl (none, 2)) = Sum.inl (none, 0) := Equiv.swap_apply_right _ _
  have sr : ∀ l, σ (Sum.inr l) = Sum.inr l := fun l =>
    Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
  have sn : ∀ z : H, z ≠ Sum.inl (none, 0) → z ≠ Sum.inl (none, 2) → σ z = z :=
    fun z h0 h2 => Equiv.swap_apply_of_ne_of_ne h0 h2
  have φa : φ (Sum.inr a) = Sum.inl (none, 2) := fuseEquiv_inl_inr_left a x hax
  have φb : φ (Sum.inr b) = Sum.inr ⟨b, hbx⟩ := fuseEquiv_inl_inr_of_ne a x hax hbx hne.symm
  have ψb : ψ (Sum.inr b) = Sum.inl (none, 2) := fuseEquiv_inl_inr_left b x hbx
  have ψa : ψ (Sum.inr a) = Sum.inr ⟨a, hax⟩ := fuseEquiv_inl_inr_of_ne b x hbx hax hne
  -- the half-edges away from the chord are placed alike in the two merged diagrams
  have key : ∀ y : HalfEdge X.V X.L, y ≠ Sum.inr a → y ≠ Sum.inr b →
      φ y = ψ y ∧ φ y ≠ Sum.inl (none, 0) ∧ φ y ≠ Sum.inl (none, 2) := by
    rintro (⟨v, i⟩ | l) h1 h2
    · refine ⟨rfl, ?_, ?_⟩
      · change (Sum.inl (some v, i) : H) ≠ Sum.inl (none, 0)
        simp
      · change (Sum.inl (some v, i) : H) ≠ Sum.inl (none, 2)
        simp
    · have la : l ≠ a := fun h => h1 (congrArg Sum.inr h)
      have lb : l ≠ b := fun h => h2 (congrArg Sum.inr h)
      by_cases lx : l = x
      · subst lx
        have e1 : φ (Sum.inr l) = Sum.inl (none, 1) := fuseEquiv_inl_inr_right a l hax
        have e2 : ψ (Sum.inr l) = Sum.inl (none, 1) := fuseEquiv_inl_inr_right b l hbx
        rw [e1, e2]
        have n0 : (1 : Fin 3) ≠ 0 := by decide
        have n2 : (1 : Fin 3) ≠ 2 := by decide
        exact ⟨rfl, fun h => n0 (congrArg Prod.snd (Sum.inl.inj h)),
          fun h => n2 (congrArg Prod.snd (Sum.inl.inj h))⟩
      · have e1 : φ (Sum.inr l) = Sum.inr ⟨l, lx⟩ := fuseEquiv_inl_inr_of_ne a x hax lx la
        have e2 : ψ (Sum.inr l) = Sum.inr ⟨l, lx⟩ := fuseEquiv_inl_inr_of_ne b x hbx lx lb
        rw [e1, e2]
        exact ⟨rfl, Sum.inr_ne_inl, Sum.inr_ne_inl⟩
  have main : ∀ y, σ (p (σ (φ y))) = φ (X.graph.pair y) := by
    intro y
    by_cases ya : y = Sum.inr a
    · rw [ya, φa, s2, f0, sr, hab, φb]
    · by_cases yb : y = Sum.inr b
      · rw [yb, φb, sr, fl, s0, hba, φa]
      · obtain ⟨k1, k2, k3⟩ := key y ya yb
        have pa : X.graph.pair y ≠ Sum.inr a := fun h =>
          yb (((X.graph.pair_eq_iff).mp h).trans hab)
        have pb : X.graph.pair y ≠ Sum.inr b := fun h =>
          ya (((X.graph.pair_eq_iff).mp h).trans hba)
        obtain ⟨q1, q2, q3⟩ := key _ pa pb
        rw [sn _ k2 k3, k1, fe, ← q1, sn _ q2 q3]
  refine Iso.of_fuse X hax (Equiv.refl _) (Equiv.refl _) (fun y => ?_) ?_ (fun t => ?_)
  · refine (congrArg _ (hid _)).trans (Eq.trans ?_ (hid _).symm)
    exact (swapSlots_pair (X.fuse b x hbx) none 0 2 _).trans (main y)
  · refine (swapSlots_pair (X.fuse b x hbx) none 0 2 _).trans ?_
    change σ (p (σ (Sum.inl (none, 0)))) = Sum.inr ⟨a, hax⟩
    rw [s0, ← ψb, fe, hba, ψa, sr]
  · refine SiteKind.SameLegs.of_eq _ ?_
    change (X.fuse b x hbx).legs t = List.map id ((X.fuse a x hax).legs t)
    rw [List.map_id]
    rfl

variable {k : Type*} [CommRing k] [DecidableEq S]

/-- A chord whose feet `a`, `b` are neighbours on the skeleton moves across its left neighbour
`x` without changing the class of the diagram. -/
theorem of_setLegs_chord_step (F : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) {a b x : F.L} {u w : List F.L}
    (hab : F.graph.pair (Sum.inr a) = Sum.inr b)
    (h : (u ++ x :: a :: b :: w).Perm (F.legs s)) :
    TangleSpace.of k κ (F.setLegs s (u ++ x :: a :: b :: w)) =
      TangleSpace.of k κ (F.setLegs s (u ++ a :: b :: x :: w)) := by
  have hnd : (u ++ x :: a :: b :: w).Nodup := h.nodup_iff.mpr (F.legs_nodup s)
  have hnd' := (List.nodup_append.mp hnd).2.1
  rw [List.nodup_cons] at hnd'
  have hxa : x ≠ a := fun e => hnd'.1 (e ▸ List.mem_cons_self)
  have hxb : x ≠ b := fun e => hnd'.1 (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have h' : ((u ++ [a]) ++ x :: b :: w).Perm (F.legs s) := by
    refine List.Perm.trans ?_ h
    rw [List.append_assoc]
    exact List.Perm.append_left u (List.Perm.swap x a _)
  have e1 := of_setLegs_step (k := k) (κ := κ) F hs (u := u) (w := b :: w) (a := x) (q := a) h
  have e2 := of_setLegs_step (k := k) (κ := κ) F hs (u := u ++ [a]) (w := w) (a := x) (q := b) h'
  have l1 : u ++ [a] ++ x :: b :: w = u ++ a :: x :: b :: w := by simp
  have l2 : u ++ [a] ++ b :: x :: w = u ++ a :: b :: x :: w := by simp
  have l3 : u ++ [a] ++ b :: w = u ++ a :: b :: w := by simp
  rw [l1, l2, l3] at e2
  have key : slideTerm k κ F s x ((u ++ a :: b :: w).filterMap (F.keepLeg x)) a =
      - slideTerm k κ F s x ((u ++ a :: b :: w).filterMap (F.keepLeg x)) b := by
    have hm : (u ++ x :: a :: b :: w).filterMap (F.keepLeg x) =
        (u ++ a :: b :: w).filterMap (F.keepLeg x) := by
      rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons, keepLeg_self]
    have i := TangleSpace.of_iso (k := k) (iso_fuse_chord (κ := κ)
      (F.setLegs s (u ++ x :: a :: b :: w)) (a := a) (b := b) (x := x) hxa.symm hxb.symm hab)
    have sw := TangleSpace.of_swapSlots (k := k) (κ := κ)
      ((F.setLegs s (u ++ x :: a :: b :: w)).fuse b x hxb.symm) none (i := 0) (j := 2)
      (by decide)
    have j := i.symm.trans sw
    rw [setLegs_fuse F s h a x hxa.symm, setLegs_fuse F s h b x hxb.symm, hm] at j
    unfold slideTerm
    rw [dif_pos hxa.symm, dif_pos hxb.symm]
    exact j
  rw [key] at e1
  have e3 := congrArg₂ (· + ·) e1 e2
  simp only [sub_add_sub_cancel, neg_neg, add_neg_cancel] at e3
  exact sub_eq_zero.mp e3

/-- A chord whose feet `a`, `b` are neighbours on the skeleton moves across the legs `r` to its
left without changing the class of the diagram. -/
theorem of_setLegs_chord_slide (F : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) {a b : F.L}
    (hab : F.graph.pair (Sum.inr a) = Sum.inr b) (r w : List F.L) :
    ∀ u : List F.L, (u ++ r ++ a :: b :: w).Perm (F.legs s) →
      TangleSpace.of k κ (F.setLegs s (u ++ r ++ a :: b :: w)) =
        TangleSpace.of k κ (F.setLegs s (u ++ a :: b :: (r ++ w))) := by
  induction r with
  | nil =>
    intro u _
    simp
  | cons x r ih =>
    intro u h
    have l1 : u ++ x :: r ++ a :: b :: w = (u ++ [x]) ++ r ++ a :: b :: w := by simp
    have l2 : (u ++ [x]) ++ a :: b :: (r ++ w) = u ++ x :: a :: b :: (r ++ w) := by simp
    have l3 : u ++ a :: b :: (x :: r ++ w) = u ++ a :: b :: x :: (r ++ w) := by simp
    rw [l1] at h ⊢
    have e1 := ih (u ++ [x]) h
    rw [l2] at e1
    have hp : (a :: b :: (r ++ w)).Perm (r ++ a :: b :: w) := by
      have h3 := (List.perm_append_comm (l₁ := [a, b]) (l₂ := r)).append_right w
      simpa using h3
    have h2 : (u ++ x :: a :: b :: (r ++ w)).Perm (F.legs s) := by
      refine List.Perm.trans ?_ h
      have l4 : u ++ [x] ++ r ++ a :: b :: w = u ++ x :: (r ++ a :: b :: w) := by simp
      rw [l4]
      exact (hp.cons x).append_left u
    rw [e1, l3]
    exact of_setLegs_chord_step (k := k) (κ := κ) F hs hab h2

end TangleDiagram

end Jacobi
