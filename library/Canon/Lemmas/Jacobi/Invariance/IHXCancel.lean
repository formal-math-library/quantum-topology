/-
The relations AS and IHX among named diagrams on the circle, and the faces they cancel.
-/
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.Invariance.FaceVanish
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Lemmas.Jacobi.Linked

/-!
# The faces cancelled by IHX

Two trivalent vertices joined by one edge that run together give the same form, up to sign, for
the diagrams that differ in the four half-edges outside this edge.  An exchange of two of these
changes the sign, so IHX makes the sum over the diagrams vanish at every point of the face.

## Main results

* `Jacobi.Invariance.closedClass_ihx`: IHX for named diagrams.
* `Jacobi.Invariance.Face.density_conj`: the form of a face after a renaming in the collision.
* `Jacobi.Invariance.Face.sum_ihx_density_eq_zero`: the cancellation.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

variable {t s : ℕ} {k : Type*} [Field k] [CharZero k]

open Diagram

/-- AS for the classes of named diagrams. -/
theorem closedClass_conj_swap (D : Diagram (Fin t) (Fin s)) (v : Fin t) {i j : Fin 3}
    (hij : i ≠ j) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).closedClass k = -D.closedClass k := by
  classical
  set E := D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) with hE
  have hback : E.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) = D := by
    rw [hE, ← conj_mul, Equiv.swap_mul_self, conj_one]
  by_cases h : D.IsLegLinked
  · have h' : E.IsLegLinked := fun u => (h u).imp fun _ hl => Linked.conj_swap_slots v i j hl
    rw [closedClass, closedClass, dif_pos h, dif_pos h', ← TangleSpace.of_swapSlots _ v hij]
    rfl
  · have h' : ¬E.IsLegLinked := fun h' => h fun u => (h' u).imp fun _ hl =>
      hback ▸ Linked.conj_swap_slots v i j hl
    rw [closedClass, closedClass, dif_neg h, dif_neg h', neg_zero]

/-- The cyclic shift of the slots at a vertex. -/
def slotShift (v : Fin t) (i : Fin 3) : Equiv.Perm (HalfEdge (Fin t) (Fin s)) where
  toFun := Sum.map (fun a => if a.1 = v then (a.1, a.2 + i) else a) id
  invFun := Sum.map (fun a => if a.1 = v then (a.1, a.2 - i) else a) id
  left_inv := by
    rintro (⟨w, x⟩ | l)
    · by_cases h : w = v <;> simp [h]
    · rfl
  right_inv := by
    rintro (⟨w, x⟩ | l)
    · by_cases h : w = v <;> simp [h]
    · rfl

theorem slotShift_self (v : Fin t) (i x : Fin 3) :
    (slotShift v i : Equiv.Perm (HalfEdge (Fin t) (Fin s))) (Sum.inl (v, x)) =
      Sum.inl (v, x + i) := by
  simp [slotShift]

theorem slotShift_of_ne {v w : Fin t} (h : w ≠ v) (i x : Fin 3) :
    (slotShift v i : Equiv.Perm (HalfEdge (Fin t) (Fin s))) (Sum.inl (w, x)) =
      Sum.inl (w, x) := by
  simp [slotShift, h]

theorem slotShift_eq (v : Fin t) (i : Fin 3) :
    (slotShift v i : Equiv.Perm (HalfEdge (Fin t) (Fin s))) =
      if i = 0 then 1
      else Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, -i)) *
        Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, i)) := by
  refine Equiv.ext fun h => ?_
  rcases h with ⟨w, x⟩ | l
  · by_cases hw : w = v
    · subst hw
      rw [slotShift_self]
      split_ifs with h
      · subst h
        simp
      · have hf : Function.Injective fun x : Fin 3 => (Sum.inl (w, x) : HalfEdge (Fin t) (Fin s)) :=
          fun a b e => (Prod.ext_iff.1 (Sum.inl_injective e)).2
        have key : ∀ x i : Fin 3, i ≠ 0 → x + i = Equiv.swap 0 (-i) (Equiv.swap 0 i x) := by decide
        rw [Equiv.Perm.mul_apply, hf.swap_apply, hf.swap_apply, ← key x i h]
    · rw [slotShift_of_ne hw]
      split_ifs <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hw]
  · split_ifs <;> simp [slotShift, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]

/-- A cyclic shift of the slots keeps the class. -/
theorem closedClass_conj_slotShift (D : Diagram (Fin t) (Fin s)) (v : Fin t) (i : Fin 3) :
    (D.conj (slotShift v i)).closedClass k = D.closedClass k := by
  rw [slotShift_eq]
  split_ifs with h
  · rw [conj_one]
  · rw [conj_mul, closedClass_conj_swap _ v (Ne.symm (neg_ne_zero.2 h)),
      closedClass_conj_swap _ v (Ne.symm h), neg_neg]

/-- IHX for an edge joining the slots `0`. -/
theorem closedClass_ihx_zero (D : Diagram (Fin t) (Fin s)) {v w : Fin t} (hvw : v ≠ w)
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    D.closedClass k =
      (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).closedClass k +
        (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).closedClass k := by
  classical
  by_cases h : D.IsLegLinked
  · have h' : ∀ j : Fin 3, j ≠ 0 →
        (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).IsLegLinked :=
      fun j hj u => (h u).imp fun _ hl => Linked.conj_swap_ihx hD (by decide) hj hl
    rw [closedClass, closedClass, closedClass, dif_pos h, dif_pos (h' 1 (by decide)),
      dif_pos (h' 2 (by decide)), TangleSpace.of_ihx (D.toTangleDiagram h) hD hvw]
    rfl
  · have h' : ∀ j : Fin 3, j ≠ 0 →
        ¬(D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).IsLegLinked := by
      intro j hj hl'
      refine h fun u => (hl' u).imp fun _ hl => ?_
      have hne : ∀ x : Fin t, Sum.inl (v, 2) ≠ (Sum.inl (x, 0) : HalfEdge (Fin t) (Fin s)) ∧
          Sum.inl (w, j) ≠ (Sum.inl (x, 0) : HalfEdge (Fin t) (Fin s)) := fun x =>
        ⟨fun e => by simp at e, fun e => by simp [hj] at e⟩
      have hE : (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).pair (Sum.inl (v, 0)) =
          Sum.inl (w, 0) := by
        rw [conj, map_pair, Equiv.symm_swap,
          Equiv.swap_apply_of_ne_of_ne (hne v).1.symm (hne v).2.symm, hD,
          Equiv.swap_apply_of_ne_of_ne (hne w).1.symm (hne w).2.symm]
      have := Linked.conj_swap_ihx hE (show (2 : Fin 3) ≠ 0 by decide) hj hl
      rwa [← conj_mul, Equiv.swap_mul_self, conj_one] at this
    rw [closedClass, closedClass, closedClass, dif_neg h, dif_neg (h' 1 (by decide)),
      dif_neg (h' 2 (by decide)), add_zero]

/-- IHX for an edge in any slots. -/
theorem closedClass_ihx (D : Diagram (Fin t) (Fin s)) {v w : Fin t} (hvw : v ≠ w) {i j : Fin 3}
    (hD : D.pair (Sum.inl (v, i)) = Sum.inl (w, j)) :
    D.closedClass k =
      (D.conj (Equiv.swap (Sum.inl (v, i + 2)) (Sum.inl (w, j + 1)))).closedClass k +
        (D.conj (Equiv.swap (Sum.inl (v, i + 2)) (Sum.inl (w, j + 2)))).closedClass k := by
  set g : Equiv.Perm (HalfEdge (Fin t) (Fin s)) := slotShift v (-i) * slotShift w (-j) with hg
  have hgv : ∀ x, g (Sum.inl (v, x)) = Sum.inl (v, x - i) := fun x => by
    rw [hg, Equiv.Perm.mul_apply, slotShift_of_ne hvw, slotShift_self, sub_eq_add_neg]
  have hgw : ∀ x, g (Sum.inl (w, x)) = Sum.inl (w, x - j) := fun x => by
    rw [hg, Equiv.Perm.mul_apply, slotShift_self, slotShift_of_ne hvw.symm, sub_eq_add_neg]
  have hcl : ∀ E : Diagram (Fin t) (Fin s), (E.conj g).closedClass k = E.closedClass k :=
    fun E => by rw [hg, conj_mul, closedClass_conj_slotShift, closedClass_conj_slotShift]
  have h0 : (D.conj g).pair (Sum.inl (v, 0)) = Sum.inl (w, 0) := by
    rw [show (Sum.inl (v, (0 : Fin 3)) : HalfEdge (Fin t) (Fin s)) = g (Sum.inl (v, i)) by
      rw [hgv, sub_self], conj, map_pair_apply, hD, hgw, sub_self]
  have hsw : ∀ x : Fin 3, ((D.conj g).conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, x)))) =
      (D.conj (Equiv.swap (Sum.inl (v, i + 2)) (Sum.inl (w, j + x)))).conj g := fun x => by
    rw [← conj_mul, ← conj_mul, Equiv.mul_swap_eq_swap_mul, hgv, hgw, add_sub_cancel_left,
      add_sub_cancel_left]
  have h := closedClass_ihx_zero (k := k) (D.conj g) hvw h0
  rwa [hsw, hsw, hcl, hcl, hcl] at h

/-- Named diagrams are finitely many. -/
theorem finite_diagram : Finite (Diagram (Fin t) (Fin s)) :=
  Finite.of_injective (fun D => D.pair) fun _ _ h => Diagram.ext fun x => DFunLike.congr_fun h x

open Convergence (Config configBasis pairForm pairForm_tails pairForm_rename)

namespace Face

variable (F : Face t s) {Γ : CurveFamily} {u₀ : ℝ} (V : Variation Γ u₀)

/-- The vertices outside the collision stay, those in it fall together. -/
theorem collapsed_congr {γ : ℝ → Convergence.Space} (c : Config t s) {a b : Fin t ⊕ Fin s}
    (h : a ∈ F.A ↔ b ∈ F.A) (hout : a ∉ F.A → a = b) :
    F.collapsed γ c a = F.collapsed γ c b := by
  unfold collapsed
  by_cases ha : a ∈ F.A
  · rw [if_pos ha, if_pos (h.1 ha)]
  · rw [if_neg ha, if_neg (mt h.2 ha), hout ha]

variable {V}

/-- A renaming of half-edges at the colliding vertices, of which those inside the collision stay,
changes the form of the face by its sign. -/
theorem density_conj (D : Diagram (Fin t) (Fin s)) {T T' : Finset (HalfEdge (Fin t) (Fin s))}
    (g : Equiv.Perm (HalfEdge (Fin t) (Fin s))) (hT : D.IsEdgeDirection T)
    (hT' : (D.conj g).IsEdgeDirection T') (hA : ∀ h, vertexOf (g h) ∈ F.A ↔ vertexOf h ∈ F.A)
    (hg : ∀ h, g h ≠ h → vertexOf h ∈ F.A ∧ vertexOf (D.pair h) ∉ F.A)
    (ρ : Config t s → ℝ) (c : Config t s) :
    F.density V (D.conj g) hT' ρ c = ((Equiv.Perm.sign g : ℤ) : ℝ) * F.density V D hT ρ c := by
  have hout : ∀ h, vertexOf h ∉ F.A → g h = h := fun h hh => by
    by_contra e
    exact hh (hg h e).1
  have hin : ∀ h, vertexOf h ∈ F.A → vertexOf (D.pair h) ∈ F.A → g h = h := fun h _ hh => by
    by_contra e
    exact (hg h e).2 hh
  have hpair : ∀ h, (D.conj g).pair (g h) = g (D.pair h) := fun h => map_pair_apply g D h
  have hdiff : ∀ h, F.edgeDiff V (D.conj g) (g h) = F.edgeDiff V D h := fun h => by
    funext q
    unfold edgeDiff
    simp only [hpair, hA]
    by_cases hh : vertexOf h ∈ F.A ∧ vertexOf (D.pair h) ∈ F.A
    · rw [if_pos hh, if_pos hh, hin h hh.1 hh.2,
        hin (D.pair h) hh.2 (by rw [D.pair_pair]; exact hh.1)]
    · rw [if_neg hh, if_neg hh,
        F.collapsed_congr q.2 (hA (D.pair h)) fun e => by rw [hout _ (mt (hA _).2 e)],
        F.collapsed_congr q.2 (hA h) fun e => by rw [hout _ (mt (hA _).2 e)]]
  have hneg : ∀ h, F.edgeDiff V (D.conj g) ((D.conj g).pair h) =
      -F.edgeDiff V (D.conj g) h := fun h => funext fun q => F.edgeDiff_pair V _ h q
  have hmap := isEdgeDirection_map g hT
  rw [density, density, formValue, formValue, card_edgeDirection hT' hmap, Finset.card_map,
    mul_left_comm]
  congr 1
  rw [pairForm_tails _ _ (Convergence.mem_iff_pair_notMem hmap)
      (fun h => by rw [hneg]; rfl)
      (fun h => by rw [hneg, fderiv_neg]; rfl),
    pairForm_rename (Convergence.pair_involutive D) (Convergence.mem_iff_pair_notMem hT) _ _ g
      hpair rfl,
    AlternatingMap.map_perm]
  simp only [Function.comp_def, hdiff, Units.smul_def, zsmul_eq_mul]

variable (V)

/-- **The faces cancelled by IHX.** Two trivalent vertices joined by one edge run together: the
sum over the diagrams of the form on the face times the class vanishes. -/
theorem sum_ihx_density_eq_zero {v w : Fin t} (hvw : v ≠ w) (hFA : F.A = {Sum.inl v, Sum.inl w})
    (T : Diagram (Fin t) (Fin s) → Finset (HalfEdge (Fin t) (Fin s)))
    (hT : ∀ D, D.IsEdgeDirection (T D)) (φ : ClosedSpace k →ₗ[k] k) [Algebra ℝ k]
    (ρ : Config t s → ℝ) (c : Config t s) :
    ∑ᶠ D ∈ {D : Diagram (Fin t) (Fin s) | D.IsLoopFree ∧
        ∃! i, vertexOf (D.pair (Sum.inl (v, i))) = Sum.inl w},
      φ (D.closedClass k) * algebraMap ℝ k (F.density V D (hT D) ρ c) = 0 := by
  have := finite_diagram (t := t) (s := s)
  have := Fintype.ofFinite (Diagram (Fin t) (Fin s))
  have hmem : ∀ a : Fin t ⊕ Fin s, a ∈ F.A ↔ a = Sum.inl v ∨ a = Sum.inl w := fun a => by
    simp [hFA]
  set K : Diagram (Fin t) (Fin s) → k := fun D => algebraMap ℝ k (F.density V D (hT D) ρ c)
  -- the diagrams whose edge between the two vertices is in given slots
  set 𝒟 : Fin 3 × Fin 3 → Finset (Diagram (Fin t) (Fin s)) := fun p => Finset.univ.filter fun D =>
    D.IsLoopFree ∧ D.pair (Sum.inl (v, p.1)) = Sum.inl (w, p.2) ∧
      ∀ x, vertexOf (D.pair (Sum.inl (v, x))) = Sum.inl w → x = p.1 with h𝒟
  have hslot : ∀ p, ∑ D ∈ 𝒟 p, φ (D.closedClass k) * K D = 0 := by
    intro p
    have hswap : ∀ x y : Fin 3, x ≠ p.1 → y ≠ p.2 → ∀ D ∈ 𝒟 p,
        D.conj (Equiv.swap (Sum.inl (v, x)) (Sum.inl (w, y))) ∈ 𝒟 p ∧
          K (D.conj (Equiv.swap (Sum.inl (v, x)) (Sum.inl (w, y)))) = -K D := by
      intro x y hx hy D hD
      obtain ⟨hfree, hedge, huniq⟩ := (Finset.mem_filter.1 hD).2
      set g := Equiv.swap (Sum.inl (v, x) : HalfEdge (Fin t) (Fin s)) (Sum.inl (w, y)) with hg
      have hgA : ∀ h, vertexOf (g h) ∈ F.A ↔ vertexOf h ∈ F.A := by
        intro h
        rcases eq_or_ne h (Sum.inl (v, x)) with rfl | h1
        · simp [hg, vertexOf, hmem]
        rcases eq_or_ne h (Sum.inl (w, y)) with rfl | h2
        · simp [hg, vertexOf, hmem]
        rw [hg, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hback : ∀ z, vertexOf (D.pair (Sum.inl (w, z))) = Sum.inl v → z = p.2 := by
        intro z hz
        rcases hq : D.pair (Sum.inl (w, z)) with ⟨a, i⟩ | l
        · rw [hq] at hz
          obtain rfl : a = v := Sum.inl_injective hz
          have e : D.pair (Sum.inl (a, i)) = Sum.inl (w, z) := by rw [← hq, D.pair_pair]
          have hi := huniq i (by rw [e]; rfl)
          rw [hi, hedge] at e
          exact (Prod.ext_iff.1 (Sum.inl_injective e)).2.symm
        · rw [hq] at hz
          exact (Sum.inr_ne_inl hz).elim
      have hgout : ∀ h, g h ≠ h → vertexOf h ∈ F.A ∧ vertexOf (D.pair h) ∉ F.A := by
        intro h hh
        rcases eq_or_ne h (Sum.inl (v, x)) with rfl | h1
        · refine ⟨(hmem _).2 (Or.inl rfl), fun e => ?_⟩
          rcases (hmem _).1 e with e | e
          · exact hfree _ e
          · exact hx (huniq x e)
        rcases eq_or_ne h (Sum.inl (w, y)) with rfl | h2
        · refine ⟨(hmem _).2 (Or.inr rfl), fun e => ?_⟩
          rcases (hmem _).1 e with e | e
          · exact hy (hback y e)
          · exact hfree _ e
        exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hh
      have hgfix : ∀ z, z ≠ x → g (Sum.inl (v, z)) = Sum.inl (v, z) := fun z hz =>
        Equiv.swap_apply_of_ne_of_ne (by simp [hz]) (by simp [hvw])
      have hgfix' : ∀ z, z ≠ y → g (Sum.inl (w, z)) = Sum.inl (w, z) := fun z hz =>
        Equiv.swap_apply_of_ne_of_ne (by simp [hvw.symm]) (by simp [hz])
      have hpair : ∀ h, (D.conj g).pair (g h) = g (D.pair h) := fun h => map_pair_apply g D h
      have houtg : ∀ h, vertexOf h ∉ F.A → g h = h := fun h hh => by
        by_contra e
        exact hh (hgout h e).1
      have hnot : ∀ h, g h ≠ h → vertexOf (g (D.pair h)) ∉ F.A := fun h hh => by
        rw [houtg _ (hgout h hh).2]
        exact (hgout h hh).2
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · intro h e
        obtain ⟨h, rfl⟩ := g.surjective h
        rw [hpair] at e
        by_cases hh : g h = h
        · by_cases hh' : g (D.pair h) = D.pair h
          · rw [hh, hh'] at e
            exact hfree h e
          · have := hnot (D.pair h) hh'
            rw [D.pair_pair, ← e, hgA] at this
            exact this (hgout _ hh').1
        · exact hnot h hh (by rw [e, hgA]; exact (hgout h hh).1)
      · rw [← hgfix p.1 (Ne.symm hx), hpair, hedge, hgfix' p.2 (Ne.symm hy)]
      · intro z hz
        by_contra hzp
        obtain ⟨h, hh⟩ := g.surjective (Sum.inl (v, z))
        rw [← hh, hpair] at hz
        by_cases hfix : g h = h
        · rw [hfix] at hh
          rw [hh] at hz
          have hzA : vertexOf (D.pair (Sum.inl (v, z))) ∈ F.A := by
            rw [← hgA, hz]
            exact (hmem _).2 (Or.inr rfl)
          rcases (hmem _).1 hzA with e | e
          · exact hfree _ e
          · exact hzp (huniq z e)
        · exact hnot h hfix (by rw [hz]; exact (hmem _).2 (Or.inr rfl))
      · simp only [K]
        rw [F.density_conj D g (hT D) (hT _) hgA hgout, Equiv.Perm.sign_swap (by simp [hvw])]
        simp
    have hterm : ∀ x y : Fin 3, x ≠ p.1 → y ≠ p.2 →
        ∑ D ∈ 𝒟 p, φ ((D.conj (Equiv.swap (Sum.inl (v, x)) (Sum.inl (w, y)))).closedClass k) *
          K D = -∑ D ∈ 𝒟 p, φ (D.closedClass k) * K D := by
      intro x y hx hy
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun D => D.conj (Equiv.swap (Sum.inl (v, x)) (Sum.inl (w, y))))
        (fun D => D.conj (Equiv.swap (Sum.inl (v, x)) (Sum.inl (w, y))))
        (fun D hD => (hswap x y hx hy D hD).1) (fun D hD => (hswap x y hx hy D hD).1)
        (fun D _ => ?_) (fun D _ => ?_) fun D hD => ?_
      · rw [← conj_mul, Equiv.swap_mul_self, conj_one]
      · rw [← conj_mul, Equiv.swap_mul_self, conj_one]
      · rw [(hswap x y hx hy D hD).2, mul_neg, neg_neg]
    have hne : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 2 ≠ a := by decide
    have h : ∑ D ∈ 𝒟 p, φ (D.closedClass k) * K D =
        -∑ D ∈ 𝒟 p, φ (D.closedClass k) * K D + -∑ D ∈ 𝒟 p, φ (D.closedClass k) * K D := by
      refine Eq.trans ?_ (congrArg₂ (· + ·) (hterm (p.1 + 2) (p.2 + 1) (hne _).2 (hne _).1)
        (hterm (p.1 + 2) (p.2 + 2) (hne _).2 (hne _).2))
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [← add_mul, ← map_add, ← closedClass_ihx D hvw (Finset.mem_filter.1 hD).2.2.1]
    have h3 : (3 : k) * ∑ D ∈ 𝒟 p, φ (D.closedClass k) * K D = 0 := by linear_combination h
    exact (mul_eq_zero.1 h3).resolve_left (by norm_num)
  rw [finsum_mem_eq_sum_of_subset _ (t := Finset.univ.biUnion 𝒟)]
  · rw [Finset.sum_biUnion]
    · exact Finset.sum_eq_zero fun p _ => hslot p
    · intro p _ p' _ hne
      refine Finset.disjoint_left.2 fun D hD hD' => hne ?_
      obtain ⟨-, he, hu⟩ := (Finset.mem_filter.1 hD).2
      obtain ⟨-, he', -⟩ := (Finset.mem_filter.1 hD').2
      have h1 := hu p'.1 (by rw [he']; rfl)
      refine Prod.ext h1.symm ?_
      rw [h1, he] at he'
      exact (Prod.ext_iff.1 (Sum.inl_injective he')).2
  · rintro D ⟨⟨hfree, i, hi, huniq⟩, -⟩
    rcases hq : D.pair (Sum.inl (v, i)) with ⟨a, j⟩ | l
    · have ha : a = w := by simpa [hq, vertexOf] using hi
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hfree, ha ▸ hq, huniq⟩⟩)
    · simp [hq, vertexOf] at hi
  · intro D hD
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hD)
    obtain ⟨hfree, he, hu⟩ := (Finset.mem_filter.1 hp).2
    exact ⟨hfree, p.1, by simp [he, vertexOf], hu⟩

end Face

end Jacobi.Invariance
