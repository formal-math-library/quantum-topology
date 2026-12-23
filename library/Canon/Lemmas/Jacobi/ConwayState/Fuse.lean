import Canon.Lemmas.Jacobi.ConwayState
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Lemmas.Perm.SingleCycle

/-!
# The state sum of the Alexander–Conway weight system and the STU relation

Merging two neighbouring legs `p`, `q` of a closed diagram at a new trivalent vertex gives a
diagram whose states are the states of the old diagram together with a sign at the new vertex.
With the sign `true` the boundary walk of the new ribbon graph is the boundary walk of the old
one with two half-edges of the new vertex inserted; with the sign `false` it is the boundary
walk of the diagram in which `p` and `q` have exchanged their places, again with two half-edges
inserted. So the state sum of the merged diagram is the difference of the two state sums.

## Main results

* `Jacobi.TangleDiagram.forall_sameCycle_fuse_true`, `forall_sameCycle_fuse_false`: the boundary
  walks of the merged diagram and of the two diagrams with separate legs.
* `Jacobi.TangleDiagram.conwayState_fuse`: the state sum satisfies the STU relation.
-/

namespace List

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The cyclic permutation of the image of a list under an injective map moves the images as
the cyclic permutation of the list moves the points. -/
theorem formPerm_map_apply_of_injective {f : α → β} (hf : Function.Injective f) (l : List α)
    (x : α) : formPerm (l.map f) (f x) = f (formPerm l x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [map_cons, map_cons, formPerm_cons_cons, Equiv.Perm.mul_apply, ← map_cons, ih,
        formPerm_cons_cons, Equiv.Perm.mul_apply, hf.swap_apply]

/-- The cyclic permutation of a list with its first two entries exchanged. -/
theorem formPerm_cons_cons_swap (p q : α) (m : List α) (hp : p ∉ m) (hq : q ∉ m) :
    formPerm (p :: q :: m) = formPerm (p :: m) * Equiv.swap p q := by
  have hm : (p :: m).map (Equiv.swap p q) = q :: m := by
    rw [map_cons, Equiv.swap_apply_left]
    congr 1
    refine (map_congr_left fun x hx => ?_).trans (map_id m)
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hp (h ▸ hx)) (fun h => hq (h ▸ hx))
  have hconj : formPerm (q :: m) = Equiv.swap p q * formPerm (p :: m) * Equiv.swap p q := by
    ext x
    rw [← hm]
    have h := formPerm_map_apply_of_injective (Equiv.swap p q).injective (p :: m)
      (Equiv.swap p q x)
    rw [Equiv.swap_apply_self] at h
    rw [h]
    simp [Equiv.Perm.mul_apply]
  rw [formPerm_cons_cons, hconj, ← mul_assoc, ← mul_assoc, Equiv.swap_mul_self, one_mul]

end List

namespace Equiv.Perm

/-- A chain of at most three steps of a permutation `g` from a point `a` to a point of the image
of `Ψ`, with the points in between outside the image, is a first return. -/
theorem exists_pow_of_chain {G X : Type*} (g : Perm X) (Ψ : G → X) (a : X) (b : G)
    (h : g a = Ψ b ∨ (g a ∉ Set.range Ψ ∧
      (g (g a) = Ψ b ∨ (g (g a) ∉ Set.range Ψ ∧ g (g (g a)) = Ψ b)))) :
    ∃ n : ℕ, 0 < n ∧ (g ^ n) a = Ψ b ∧ ∀ i : ℕ, 0 < i → i < n → (g ^ i) a ∉ Set.range Ψ := by
  rcases h with h | ⟨h1, h | ⟨h2, h⟩⟩
  · exact ⟨1, one_pos, by simpa using h, fun i hi hi' => by omega⟩
  · refine ⟨2, two_pos, by simpa [pow_succ] using h, fun i hi hi' => ?_⟩
    obtain rfl : i = 1 := by omega
    simpa using h1
  · refine ⟨3, by norm_num, by simpa [pow_succ] using h, fun i hi hi' => ?_⟩
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · simpa using h1
    · simpa [pow_succ] using h2

end Equiv.Perm

namespace Jacobi.TangleDiagram

open Equiv

variable (D : TangleDiagram Unit)

/-- The rotation of the half-edges at a trivalent vertex. -/
theorem ribbonRot_inl (s : D.V → Bool) (v : D.V) (i : Fin 3) :
    D.ribbonRot s (Sum.inl (v, i)) =
      Sum.inl (v, (if s v then finRotate 3 else (finRotate 3).symm) i) := rfl

/-- The rotation of the legs: a leg goes to the leg before it on the Wilson loop. -/
theorem ribbonRot_inr (s : D.V → Bool) (l : D.L) :
    D.ribbonRot s (Sum.inr l) = Sum.inr (((D.legs ()).formPerm)⁻¹ l) := rfl

/-- The boundary walk goes to the other half of the edge and then to the next half-edge in the
rotation. -/
theorem ribbonFace_apply (s : D.V → Bool) (x : HalfEdge D.V D.L) :
    D.ribbonFace s x = D.ribbonRot s (D.graph.pair x) := rfl

variable {D} {l₁ l₂ : List D.L} {p q : D.L}

/-- The legs of a closed diagram, read from a leg `p` on, are different. -/
theorem nodup_of_legs_eq (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    (p :: q :: (l₂ ++ l₁)).Nodup := by
  have h := D.legs_nodup ()
  rw [hl] at h
  exact (List.isRotated_append (l := l₁) (l' := p :: q :: l₂)).nodup_iff.mp h

/-- The cyclic permutation of the legs of a diagram in which `p` is followed by `q`. -/
theorem legs_formPerm_eq (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    (D.legs ()).formPerm = (p :: (l₂ ++ l₁)).formPerm * swap p q := by
  have hnd := nodup_of_legs_eq hl
  have h := D.legs_nodup ()
  rw [hl] at h ⊢
  rw [List.formPerm_eq_of_isRotated h (List.isRotated_append (l := l₁) (l' := p :: q :: l₂))]
  have hp : p ∉ l₂ ++ l₁ := fun hp => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hp)
  have hq : q ∉ l₂ ++ l₁ := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  exact List.formPerm_cons_cons_swap p q _ hp hq

/-- The cyclic permutation of the legs of the diagram in which `p` and `q` have exchanged their
places. -/
theorem permLegs_formPerm_eq (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    ((D.legs ()).map (swap p q)).formPerm = swap p q * (p :: (l₂ ++ l₁)).formPerm := by
  have hnd := nodup_of_legs_eq hl
  have hp : p ∉ l₂ ++ l₁ := fun hp => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hp)
  have hq : q ∉ l₂ ++ l₁ := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hfix : ∀ l : List D.L, p ∉ l → q ∉ l → l.map (swap p q) = l := by
    intro l hpl hql
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id l)
    exact swap_apply_of_ne_of_ne (fun h => hpl (h ▸ hx)) (fun h => hql (h ▸ hx))
  have hlegs : (D.legs ()).map (swap p q) = l₁ ++ q :: p :: l₂ := by
    rw [hl, List.map_append, List.map_cons, List.map_cons, swap_apply_left, swap_apply_right,
      hfix l₁ (fun h => hp (List.mem_append_right _ h)) (fun h => hq (List.mem_append_right _ h)),
      hfix l₂ (fun h => hp (List.mem_append_left _ h)) (fun h => hq (List.mem_append_left _ h))]
  have h := (D.legs_nodup ()).map (swap p q).injective
  rw [hlegs] at h ⊢
  rw [List.formPerm_eq_of_isRotated h (List.isRotated_append (l := l₁) (l' := q :: p :: l₂))]
  change (q :: p :: (l₂ ++ l₁)).formPerm = _
  rw [List.formPerm_cons_cons, swap_comm]

/-- The cyclic permutation of the legs of the diagram in which `q` is merged into `p`. -/
theorem fuse_formPerm_val (hpq : p ≠ q) (hl : D.legs () = l₁ ++ p :: q :: l₂)
    (x : {l : D.L // l ≠ q}) :
    Subtype.val (p := fun l : D.L => l ≠ q) (((D.fuse p q hpq).legs ()).formPerm x) =
      (p :: (l₂ ++ l₁)).formPerm x.1 := by
  have hnd := nodup_of_legs_eq hl
  have hp : p ∉ l₂ ++ l₁ := fun hp => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hp)
  have hq : q ∉ l₂ ++ l₁ := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hval : ((D.fuse p q hpq).legs ()).map Subtype.val = l₁ ++ p :: l₂ := by
    change ((D.legs ()).filterMap fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q})
      else none).map Subtype.val = _
    rw [map_val_filterMap_ne, hl]
    have h := filter_ne_append_cons (l₁ ++ [p]) l₂ q
      (by
        rw [List.mem_append, List.mem_singleton]
        rintro (h | h)
        · exact hq (List.mem_append_right _ h)
        · exact hpq h.symm)
      (fun h => hq (List.mem_append_left _ h))
    simpa using h
  have h1 := List.formPerm_map_apply_of_injective Subtype.val_injective
    ((D.fuse p q hpq).legs ()) x
  have hnd' : (l₁ ++ p :: l₂).Nodup := by
    rw [← hval]
    exact ((D.fuse p q hpq).legs_nodup ()).map Subtype.val_injective
  refine h1.symm.trans ?_
  rw [hval, List.formPerm_eq_of_isRotated hnd' (List.isRotated_append (l := l₁) (l' := p :: l₂))]
  rfl

/-- The rotation of the legs of the diagram in which `q` is merged into `p`. -/
theorem fuse_ribbonRot_inr (hpq : p ≠ q) (hl : D.legs () = l₁ ++ p :: q :: l₂)
    (s' : Option D.V → Bool) (x : {l : D.L // l ≠ q}) :
    ∃ h : ((p :: (l₂ ++ l₁)).formPerm)⁻¹ x.1 ≠ q,
      (D.fuse p q hpq).ribbonRot s' (Sum.inr x) =
        (Sum.inr ⟨((p :: (l₂ ++ l₁)).formPerm)⁻¹ x.1, h⟩ :
          HalfEdge (Option D.V) {l : D.L // l ≠ q}) := by
  set y : {l : D.L // l ≠ q} := (((D.fuse p q hpq).legs ()).formPerm)⁻¹ x with hy
  have h1 := fuse_formPerm_val hpq hl y
  have h2 : ((D.fuse p q hpq).legs ()).formPerm y = x :=
    Equiv.apply_symm_apply (((D.fuse p q hpq).legs ()).formPerm) x
  rw [h2] at h1
  have h3 : ((p :: (l₂ ++ l₁)).formPerm)⁻¹ x.1 = y.1 := by rw [h1]; simp
  refine ⟨h3 ▸ y.2, ?_⟩
  change Sum.inr y = _
  congr 1
  exact Subtype.ext h3.symm

/-- The boundary walk of the merged diagram with the sign `true` at the new vertex runs through
all half-edges in one cycle exactly when the boundary walk of the diagram does. -/
theorem forall_sameCycle_fuse_true (hpq : p ≠ q) (hl : D.legs () = l₁ ++ p :: q :: l₂)
    (s : D.V → Bool) :
    (∀ x y, ((D.fuse p q hpq).ribbonFace (piOptionEquivProd.symm (true, s))).SameCycle x y) ↔
      ∀ x y, (D.ribbonFace s).SameCycle x y := by
  classical
  set c₀ := (p :: (l₂ ++ l₁)).formPerm with hc₀
  set s' : Option D.V → Bool := piOptionEquivProd.symm (true, s) with hs'
  set g : Perm (HalfEdge (Option D.V) {l : D.L // l ≠ q}) :=
    (D.fuse p q hpq).ribbonFace s' with hg
  set R : Perm (HalfEdge (Option D.V) {l : D.L // l ≠ q}) :=
    (D.fuse p q hpq).ribbonRot s' with hR
  have hnd := nodup_of_legs_eq hl
  have hq : q ∉ l₂ ++ l₁ := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hc₀q : c₀⁻¹ q = q := by
    rw [Perm.inv_eq_iff_eq]
    exact (List.formPerm_apply_of_notMem (by simp [hpq.symm, hq] : q ∉ p :: (l₂ ++ l₁))).symm
  have hne : ∀ l : D.L, l ≠ q → c₀⁻¹ l ≠ q := by
    intro l hlq h
    apply hlq
    rw [← hc₀q] at h
    exact c₀⁻¹.injective h
  have hrotT : ∀ l, D.ribbonRot s (Sum.inr l) = Sum.inr (swap p q (c₀⁻¹ l)) := by
    intro l
    rw [ribbonRot_inr, legs_formPerm_eq hl, mul_inv_rev, swap_inv, Perm.mul_apply]
  have hrotS : ∀ (l : D.L) (h : l ≠ q), R (Sum.inr ⟨l, h⟩) = Sum.inr ⟨c₀⁻¹ l, hne l h⟩ := by
    intro l h
    obtain ⟨_, h2⟩ := fuse_ribbonRot_inr hpq hl s' ⟨l, h⟩
    exact h2
  have hrotN : ∀ i, R (Sum.inl (none, i)) = Sum.inl (none, finRotate 3 i) := fun i => rfl
  let Ψ : HalfEdge D.V D.L → HalfEdge (Option D.V) {l : D.L // l ≠ q} :=
    fun x => Diagram.fuseEquiv p q hpq (Sum.inl x)
  have hΨ : Function.Injective Ψ := fun a b h =>
    Sum.inl_injective ((Diagram.fuseEquiv p q hpq).injective h)
  have hn0 : (Sum.inl (none, 0) : HalfEdge (Option D.V) {l : D.L // l ≠ q}) ∉ Set.range Ψ := by
    rintro ⟨x, hx⟩
    have : Diagram.fuseEquiv p q hpq (Sum.inl x) = Diagram.fuseEquiv p q hpq (Sum.inr 0) := by
      rw [Diagram.fuseEquiv_inr_zero]
      exact hx
    exact Sum.inl_ne_inr ((Diagram.fuseEquiv p q hpq).injective this)
  have hp' : (Sum.inr ⟨p, hpq⟩ : HalfEdge (Option D.V) {l : D.L // l ≠ q}) ∉ Set.range Ψ := by
    rintro ⟨x, hx⟩
    have : Diagram.fuseEquiv p q hpq (Sum.inl x) = Diagram.fuseEquiv p q hpq (Sum.inr 1) := by
      rw [Diagram.fuseEquiv_inr_one]
      exact hx
    exact Sum.inl_ne_inr ((Diagram.fuseEquiv p q hpq).injective this)
  have hΨq : Ψ (Sum.inr q) = Sum.inl (none, 1) := Diagram.fuseEquiv_inl_inr_right p q hpq
  have hΨp : Ψ (Sum.inr p) = Sum.inl (none, 2) := Diagram.fuseEquiv_inl_inr_left p q hpq
  have hΨl : ∀ (l : D.L) (h : l ≠ q), l ≠ p → Ψ (Sum.inr l) = Sum.inr ⟨l, h⟩ := fun l h h' =>
    Diagram.fuseEquiv_inl_inr_of_ne p q hpq h h'
  have hgΨ : ∀ x, g (Ψ x) = R (Ψ (D.graph.pair x)) := by
    intro x
    change R ((D.fuse p q hpq).graph.pair (Ψ x)) = _
    exact congrArg R (fuse_pair_emb D hpq x)
  have hgn0 : g (Sum.inl (none, 0)) = Sum.inr ⟨c₀⁻¹ p, hne p hpq⟩ := by
    change R ((D.fuse p q hpq).graph.pair (Sum.inl (none, 0))) = _
    exact (congrArg R (fuse_pair_none_zero D hpq)).trans (hrotS p hpq)
  have hgp' : g (Sum.inr ⟨p, hpq⟩) = Sum.inl (none, 1) := by
    change R ((D.fuse p q hpq).graph.pair (Sum.inr ⟨p, hpq⟩)) = _
    exact (congrArg R (fuse_pair_leg D hpq)).trans rfl
  have hfr : ∀ x, ∃ n : ℕ, 0 < n ∧ (g ^ n) (Ψ x) = Ψ (D.ribbonFace s x) ∧
      ∀ i : ℕ, 0 < i → i < n → (g ^ i) (Ψ x) ∉ Set.range Ψ := by
    intro x
    apply Perm.exists_pow_of_chain
    rw [hgΨ, ribbonFace_apply]
    rcases D.graph.pair x with ⟨v, i⟩ | l
    · exact Or.inl rfl
    · by_cases hlq : l = q
      · subst hlq
        left
        rw [hΨq, hrotN, hrotT, hc₀q, swap_apply_right, hΨp]
        rfl
      · by_cases hlp : l = p
        · subst hlp
          right
          rw [hΨp, hrotN, hrotT]
          have h20 : finRotate 3 2 = 0 := by decide
          rw [h20]
          refine ⟨hn0, ?_⟩
          rw [hgn0]
          by_cases hcp : c₀⁻¹ l = l
          · right
            have e : (Sum.inr ⟨c₀⁻¹ l, hne l hpq⟩ :
                HalfEdge (Option D.V) {l : D.L // l ≠ q}) = Sum.inr ⟨l, hpq⟩ := by
              congr 1
              exact Subtype.ext hcp
            rw [e, hgp', hcp, swap_apply_left, hΨq]
            exact ⟨hp', rfl⟩
          · left
            rw [swap_apply_of_ne_of_ne hcp (hne l hpq), hΨl _ (hne l hpq) hcp]
        · rw [hΨl l hlq hlp, hrotS, hrotT]
          by_cases hcp : c₀⁻¹ l = p
          · right
            have e : (Sum.inr ⟨c₀⁻¹ l, hne l hlq⟩ :
                HalfEdge (Option D.V) {l : D.L // l ≠ q}) = Sum.inr ⟨p, hpq⟩ := by
              congr 1
              exact Subtype.ext hcp
            rw [e, hgp', hcp, swap_apply_left, hΨq]
            exact ⟨hp', Or.inl rfl⟩
          · left
            rw [swap_apply_of_ne_of_ne hcp (hne l hlq), hΨl _ (hne l hlq) hcp]
  have hcov : ∀ z : HalfEdge (Option D.V) {l : D.L // l ≠ q}, ∃ x, g.SameCycle (Ψ x) z := by
    intro z
    obtain ⟨w, rfl⟩ := (Diagram.fuseEquiv p q hpq).surjective z
    rcases w with x | i
    · exact ⟨x, Perm.SameCycle.refl _ _⟩
    · fin_cases i
      · refine ⟨D.graph.pair (Sum.inr p), 1, ?_⟩
        rw [zpow_one, hgΨ, D.graph.pair_pair, hΨp, hrotN]
        change _ = Diagram.fuseEquiv p q hpq (Sum.inr 0)
        rw [Diagram.fuseEquiv_inr_zero]
        rfl
      · refine ⟨Sum.inr q, Perm.SameCycle.symm ⟨1, ?_⟩⟩
        rw [zpow_one, hΨq]
        change g (Diagram.fuseEquiv p q hpq (Sum.inr 1)) = _
        rw [Diagram.fuseEquiv_inr_one]
        exact hgp'
  exact Perm.forall_sameCycle_iff_of_first_return (D.ribbonFace s) g Ψ hΨ hfr hcov

/-- The boundary walk of the merged diagram with the sign `false` at the new vertex runs through
all half-edges in one cycle exactly when the boundary walk of the diagram in which the two legs
have exchanged their places does. -/
theorem forall_sameCycle_fuse_false (hpq : p ≠ q) (hl : D.legs () = l₁ ++ p :: q :: l₂)
    (s : D.V → Bool) :
    (∀ x y, ((D.fuse p q hpq).ribbonFace (piOptionEquivProd.symm (false, s))).SameCycle x y) ↔
      ∀ x y, ((D.permLegs (swap p q)).ribbonFace s).SameCycle x y := by
  classical
  set c₀ := (p :: (l₂ ++ l₁)).formPerm with hc₀
  set s' : Option D.V → Bool := piOptionEquivProd.symm (false, s) with hs'
  set g : Perm (HalfEdge (Option D.V) {l : D.L // l ≠ q}) :=
    (D.fuse p q hpq).ribbonFace s' with hg
  set R : Perm (HalfEdge (Option D.V) {l : D.L // l ≠ q}) :=
    (D.fuse p q hpq).ribbonRot s' with hR
  set f : Perm (HalfEdge D.V D.L) := (D.permLegs (swap p q)).ribbonFace s with hf
  set RU : Perm (HalfEdge D.V D.L) := (D.permLegs (swap p q)).ribbonRot s with hRU
  have hfRU : ∀ x, f x = RU (D.graph.pair x) := fun x => rfl
  have hnd := nodup_of_legs_eq hl
  have hq : q ∉ l₂ ++ l₁ := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hc₀q : c₀⁻¹ q = q := by
    rw [Perm.inv_eq_iff_eq]
    exact (List.formPerm_apply_of_notMem (by simp [hpq.symm, hq] : q ∉ p :: (l₂ ++ l₁))).symm
  have hne : ∀ l : D.L, l ≠ q → c₀⁻¹ l ≠ q := by
    intro l hlq h
    apply hlq
    rw [← hc₀q] at h
    exact c₀⁻¹.injective h
  have hrotU : ∀ l, RU (Sum.inr l) = Sum.inr (c₀⁻¹ (swap p q l)) := by
    intro l
    change Sum.inr ((((D.legs ()).map (swap p q)).formPerm)⁻¹ l) = _
    rw [permLegs_formPerm_eq hl, mul_inv_rev, swap_inv, Perm.mul_apply]
    rfl
  have hrotS : ∀ (l : D.L) (h : l ≠ q), R (Sum.inr ⟨l, h⟩) = Sum.inr ⟨c₀⁻¹ l, hne l h⟩ := by
    intro l h
    obtain ⟨_, h2⟩ := fuse_ribbonRot_inr hpq hl s' ⟨l, h⟩
    exact h2
  have hrotN : ∀ i, R (Sum.inl (none, i)) = Sum.inl (none, (finRotate 3).symm i) := fun i => rfl
  let Ψ : HalfEdge D.V D.L → HalfEdge (Option D.V) {l : D.L // l ≠ q} :=
    fun x => Diagram.fuseEquiv p q hpq (Sum.inl x)
  have hΨ : Function.Injective Ψ := fun a b h =>
    Sum.inl_injective ((Diagram.fuseEquiv p q hpq).injective h)
  have hn0 : (Sum.inl (none, 0) : HalfEdge (Option D.V) {l : D.L // l ≠ q}) ∉ Set.range Ψ := by
    rintro ⟨x, hx⟩
    have : Diagram.fuseEquiv p q hpq (Sum.inl x) = Diagram.fuseEquiv p q hpq (Sum.inr 0) := by
      rw [Diagram.fuseEquiv_inr_zero]
      exact hx
    exact Sum.inl_ne_inr ((Diagram.fuseEquiv p q hpq).injective this)
  have hp' : (Sum.inr ⟨p, hpq⟩ : HalfEdge (Option D.V) {l : D.L // l ≠ q}) ∉ Set.range Ψ := by
    rintro ⟨x, hx⟩
    have : Diagram.fuseEquiv p q hpq (Sum.inl x) = Diagram.fuseEquiv p q hpq (Sum.inr 1) := by
      rw [Diagram.fuseEquiv_inr_one]
      exact hx
    exact Sum.inl_ne_inr ((Diagram.fuseEquiv p q hpq).injective this)
  have hΨq : Ψ (Sum.inr q) = Sum.inl (none, 1) := Diagram.fuseEquiv_inl_inr_right p q hpq
  have hΨp : Ψ (Sum.inr p) = Sum.inl (none, 2) := Diagram.fuseEquiv_inl_inr_left p q hpq
  have hΨl : ∀ (l : D.L) (h : l ≠ q), l ≠ p → Ψ (Sum.inr l) = Sum.inr ⟨l, h⟩ := fun l h h' =>
    Diagram.fuseEquiv_inl_inr_of_ne p q hpq h h'
  have hgΨ : ∀ x, g (Ψ x) = R (Ψ (D.graph.pair x)) := by
    intro x
    change R ((D.fuse p q hpq).graph.pair (Ψ x)) = _
    exact congrArg R (fuse_pair_emb D hpq x)
  have hgn0 : g (Sum.inl (none, 0)) = Sum.inr ⟨c₀⁻¹ p, hne p hpq⟩ := by
    change R ((D.fuse p q hpq).graph.pair (Sum.inl (none, 0))) = _
    exact (congrArg R (fuse_pair_none_zero D hpq)).trans (hrotS p hpq)
  have hgp' : g (Sum.inr ⟨p, hpq⟩) = Sum.inl (none, 2) := by
    change R ((D.fuse p q hpq).graph.pair (Sum.inr ⟨p, hpq⟩)) = _
    exact (congrArg R (fuse_pair_leg D hpq)).trans rfl
  have hfr : ∀ x, ∃ n : ℕ, 0 < n ∧ (g ^ n) (Ψ x) = Ψ (f x) ∧
      ∀ i : ℕ, 0 < i → i < n → (g ^ i) (Ψ x) ∉ Set.range Ψ := by
    intro x
    apply Perm.exists_pow_of_chain
    rw [hgΨ, hfRU]
    rcases D.graph.pair x with ⟨v, i⟩ | l
    · exact Or.inl rfl
    · by_cases hlq : l = q
      · subst hlq
        right
        rw [hΨq, hrotN, hrotU, swap_apply_right]
        have h10 : (finRotate 3).symm 1 = 0 := by decide
        rw [h10]
        refine ⟨hn0, ?_⟩
        rw [hgn0]
        by_cases hcp : c₀⁻¹ p = p
        · right
          have e : (Sum.inr ⟨c₀⁻¹ p, hne p hpq⟩ :
              HalfEdge (Option D.V) {l' : D.L // l' ≠ l}) = Sum.inr ⟨p, hpq⟩ := by
            congr 1
            exact Subtype.ext hcp
          rw [e, hgp', hcp, hΨp]
          exact ⟨hp', rfl⟩
        · left
          rw [hΨl _ (hne p hpq) hcp]
      · by_cases hlp : l = p
        · subst hlp
          left
          rw [hΨp, hrotN, hrotU, swap_apply_left, hc₀q, hΨq]
          rfl
        · rw [hΨl l hlq hlp, hrotS, hrotU, swap_apply_of_ne_of_ne hlp hlq]
          by_cases hcp : c₀⁻¹ l = p
          · right
            have e : (Sum.inr ⟨c₀⁻¹ l, hne l hlq⟩ :
                HalfEdge (Option D.V) {l : D.L // l ≠ q}) = Sum.inr ⟨p, hpq⟩ := by
              congr 1
              exact Subtype.ext hcp
            rw [e, hgp', hcp, hΨp]
            exact ⟨hp', Or.inl rfl⟩
          · left
            rw [hΨl _ (hne l hlq) hcp]
  have hcov : ∀ z : HalfEdge (Option D.V) {l : D.L // l ≠ q}, ∃ x, g.SameCycle (Ψ x) z := by
    intro z
    obtain ⟨w, rfl⟩ := (Diagram.fuseEquiv p q hpq).surjective z
    rcases w with x | i
    · exact ⟨x, Perm.SameCycle.refl _ _⟩
    · fin_cases i
      · refine ⟨D.graph.pair (Sum.inr q), 1, ?_⟩
        rw [zpow_one, hgΨ, D.graph.pair_pair, hΨq, hrotN]
        change _ = Diagram.fuseEquiv p q hpq (Sum.inr 0)
        rw [Diagram.fuseEquiv_inr_zero]
        rfl
      · refine ⟨Sum.inr p, Perm.SameCycle.symm ⟨1, ?_⟩⟩
        rw [zpow_one, hΨp]
        change g (Diagram.fuseEquiv p q hpq (Sum.inr 1)) = _
        rw [Diagram.fuseEquiv_inr_one]
        exact hgp'
  exact Perm.forall_sameCycle_iff_of_first_return f g Ψ hΨ hfr hcov

/-- The sign of a state of the merged diagram. -/
theorem fuse_stateSign (hpq : p ≠ q) (b : Bool) (s : D.V → Bool) :
    (D.fuse p q hpq).stateSign (piOptionEquivProd.symm (b, s)) =
      (if b then 1 else -1) * D.stateSign s := by
  change ∏ v : Option D.V,
    (if (piOptionEquivProd.symm (b, s) : Option D.V → Bool) v then (1 : ℤ) else -1) = _
  rw [Fintype.prod_option]
  rfl

variable (D) in
/-- **The state sum and the STU relation.** The state sum of the diagram in which two
neighbouring legs `p`, `q` are merged at a new vertex is the state sum of the diagram minus the
state sum of the diagram in which `p` and `q` have exchanged their places. -/
theorem conwayState_fuse (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    (D.fuse p q hpq).conwayState
      = D.conwayState - (D.permLegs (Equiv.swap p q)).conwayState := by
  have key : (D.fuse p q hpq).conwayState =
      ∑ x : Bool × (D.V → Bool),
        if ∀ a b, ((D.fuse p q hpq).ribbonFace (piOptionEquivProd.symm x)).SameCycle a b then
          (D.fuse p q hpq).stateSign (piOptionEquivProd.symm x) else 0 :=
    (Fintype.sum_equiv (piOptionEquivProd (α := D.V) (β := fun _ => Bool)).symm _ _
      fun _ => rfl).symm
  rw [key, Fintype.sum_prod_type, Fintype.sum_bool, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : ∀ a b, (D.ribbonFace s).SameCycle a b
    · rw [if_pos h, if_pos ((forall_sameCycle_fuse_true hpq hl s).mpr h), fuse_stateSign]
      simp
    · rw [if_neg h, if_neg fun h' => h ((forall_sameCycle_fuse_true hpq hl s).mp h')]
  · unfold conwayState
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : ∀ a b, ((D.permLegs (swap p q)).ribbonFace s).SameCycle a b
    · rw [if_pos h, if_pos ((forall_sameCycle_fuse_false hpq hl s).mpr h), fuse_stateSign]
      change (if false = true then (1 : ℤ) else -1) * D.stateSign s = -D.stateSign s
      simp
    · rw [if_neg h, if_neg fun h' => h ((forall_sameCycle_fuse_false hpq hl s).mp h'), neg_zero]

end Jacobi.TangleDiagram
