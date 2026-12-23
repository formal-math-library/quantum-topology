/-
The number of complex discs by counting white bigons.
-/
import Canon.Lemmas.CombinatorialMap.Orbits
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.DiscCount
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.PrimeDecomposition

/-!
# Chains of white bigons

The white bigons of an ideal polyhedron join its ideal vertices to chains, as each ideal vertex has
two white corners.  When no chain closes up, the number of complex discs is found from the numbers
of ideal edges up to bigons, of ideal vertices and of pairs of shaded faces that meet.

## Main definitions

* `FurtherTheory.bigonSwap`: the exchange of the two edges of every white bigon.

## Main results

* `FurtherTheory.card_cycles_of_chains`: two involutions whose classes are chains.
* `FurtherTheory.numComplexEdges_add_of_chains`: the number of complex discs.
-/

noncomputable section

open Equiv Equiv.Perm CombinatorialMapB

namespace FurtherTheory

section Involutions

variable {D : Type*} [Finite D] {f t : Perm D}

/-- An involution has half as many cycles as there are points and fixed points. -/
theorem two_mul_card_cycles_involution (ht : ∀ d, t (t d) = d) :
    2 * Nat.card (Quotient (SameCycle.setoid t)) = Nat.card D + Nat.card {d // t d = d} := by
  classical
  have := Fintype.ofFinite D
  let t' : Perm {d // t d ≠ d} := t.subtypePerm fun d => t.injective.ne_iff
  have h₁ := card_quotient_eq_add_card_not (SameCycle.setoid t) (fun d => t d ≠ d)
    fun u d hd hud => eq_of_sameCycle_of_apply_eq (not_not.1 hd) hud
  have h₂ := two_mul_numOrbits_involution t' (fun d => Subtype.ext (ht d))
    fun d e => d.2 (congrArg Subtype.val e)
  rw [numOrbits_singleton, ← Nat.card_eq_fintype_card, show SameCycle.setoid t' =
    (SameCycle.setoid t).comap Subtype.val from Setoid.ext fun x y => sameCycle_subtypePerm] at h₂
  have h₃ : Nat.card D = Nat.card {d // t d ≠ d} + Nat.card {d // ¬t d ≠ d} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _).symm
  have h₄ : Nat.card {d // ¬t d ≠ d} = Nat.card {d // t d = d} := by simp only [not_not]
  omega

/-- **Chains.**  Let two involutions act, the one without fixed points and the other with a fixed
point in every class.  Then the classes are chains: there are as many of them as the second has
cycles more than the first. -/
theorem card_cycles_of_chains (hf : ∀ d, f (f d) = d) (hf' : ∀ d, f d ≠ d)
    (ht : ∀ d, t (t d) = d)
    (hfix : ∀ d, ∃ x, (SameCycle.setoid f ⊔ SameCycle.setoid t) d x ∧ t x = x) :
    Nat.card (Quotient (SameCycle.setoid f ⊔ SameCycle.setoid t)) +
      Nat.card (Quotient (SameCycle.setoid f)) = Nat.card (Quotient (SameCycle.setoid t)) := by
  classical
  have := Fintype.ofFinite D
  set r := SameCycle.setoid f ⊔ SameCycle.setoid t
  have hrf : ∀ d, r d (f d) := fun d =>
    (le_sup_left : SameCycle.setoid f ≤ r) (sameCycle_apply_right.2 .rfl)
  have hrt : ∀ d, r d (t d) := fun d =>
    (le_sup_right : SameCycle.setoid t ≤ r) (sameCycle_apply_right.2 .rfl)
  have h₁ : _ ≤ _ + 2 * Nat.card (Quotient r) := card_cycles_add_le f t
  have h₂ : Nat.card (Quotient r) ≤ _ :=
    Setoid.card_quotient_le_of_le (sameCycle_setoid_mul_le f t)
  have h₃ := two_mul_card_cycles_involution hf
  have h₄ := two_mul_card_cycles_involution ht
  have : IsEmpty {d // f d = d} := ⟨fun d => hf' d.1 d.2⟩
  rw [Nat.card_of_isEmpty (α := {d // f d = d})] at h₃
  -- every class has another fixed point
  have hother : ∀ x, t x = x → ∃ y, r x y ∧ t y = y ∧ y ≠ x := by
    intro x hx
    by_contra! hno
    have e₁ : ∑ y with r x y, (1 : ZMod 2) = 0 :=
      Finset.sum_involution (fun y _ => f y) (fun _ _ => by decide) (fun y _ _ => hf' y)
        (fun y hy => by simpa using r.trans' (by simpa using hy) (hrf y)) fun y _ => hf y
    have e₂ : ∑ y ∈ ({y | r x y} : Finset D).erase x, (1 : ZMod 2) = 0 :=
      Finset.sum_involution (fun y _ => t y) (fun _ _ => by decide)
        (fun y hy _ e =>
          (Finset.mem_erase.1 hy).1 (hno y (by simpa using (Finset.mem_erase.1 hy).2) e))
        (fun y hy => Finset.mem_erase.2 ⟨fun e => (Finset.mem_erase.1 hy).1
          (t.injective (e.trans hx.symm)), by
            simpa using r.trans' (by simpa using (Finset.mem_erase.1 hy).2) (hrt y)⟩)
        fun y _ => ht y
    rw [← Finset.add_sum_erase _ _ (show x ∈ ({y | r x y} : Finset D) by simp), e₂]
      at e₁
    exact absurd e₁ (by decide)
  choose x hx hx' using fun q : Quotient r => hfix q.out
  choose y hy hy' hy'' using fun q => hother (x q) (hx' q)
  have hq : ∀ q, Quotient.mk r (x q) = q := fun q =>
    (Quotient.sound (r.symm' (hx q))).trans q.out_eq
  have hq' : ∀ q, Quotient.mk r (y q) = q := fun q =>
    (Quotient.sound (r.symm' (hy q))).trans (hq q)
  have h₅ : Nat.card (Quotient r × Bool) ≤ Nat.card {d // t d = d} := by
    refine Nat.card_le_card_of_injective
      (fun p => if p.2 then ⟨x p.1, hx' p.1⟩ else ⟨y p.1, hy' p.1⟩) ?_
    rintro ⟨p, b⟩ ⟨p', b'⟩ h
    cases b <;> cases b' <;>
      simp only [Bool.false_eq_true, if_true, if_false, Subtype.mk.injEq] at h
    · rw [← hq' p, h, hq']
    · obtain rfl : p = p' := by rw [← hq' p, h, hq]
      exact absurd h (hy'' p)
    · obtain rfl : p = p' := by rw [← hq p, h, hq']
      exact absurd h.symm (hy'' p)
    · rw [← hq p, h, hq]
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h₅
  omega

/-- A permutation without fixed points that has half as many cycles as there are points exchanges
the points in pairs. -/
theorem apply_apply_of_card_le {w : Perm D} (hw : ∀ d, w d ≠ d)
    (h : Nat.card D ≤ 2 * Nat.card (Quotient (SameCycle.setoid w))) (d : D) : w (w d) = d := by
  let φ : Quotient (SameCycle.setoid w) × Bool → D := fun x => bif x.2 then w x.1.out else x.1.out
  have hφ (x) : Quotient.mk _ (φ x) = x.1 := by
    obtain ⟨q, _ | _⟩ := x
    · exact q.out_eq
    · exact (Quotient.sound (sameCycle_apply_left.2 .rfl : w.SameCycle (w q.out) _)).trans q.out_eq
  have hinj : Function.Injective φ := fun x y hxy => by
    have h₁ : x.1 = y.1 := (hφ x).symm.trans ((congrArg _ hxy).trans (hφ y))
    obtain ⟨q, b⟩ := x
    obtain ⟨q', b'⟩ := y
    obtain rfl : q = q' := h₁
    cases b <;> cases b'
    exacts [rfl, (hw _ hxy.symm).elim, (hw _ hxy).elim, rfl]
  have hsurj := (hinj.bijective_of_nat_card_le (by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]; omega)).surjective
  have hout (q : Quotient (SameCycle.setoid w)) : w (w q.out) = q.out := by
    obtain ⟨⟨q', b⟩, hq⟩ := hsurj (w (w q.out))
    obtain rfl : q' = q := (hφ (q', b)).symm.trans ((congrArg _ hq).trans
      ((Quotient.sound (sameCycle_apply_left.2 (sameCycle_apply_left.2 .rfl) :
        w.SameCycle (w (w q.out)) _)).trans q.out_eq))
    cases b
    · exact hq.symm
    · exact (hw _ (w.injective hq.symm)).elim
  obtain ⟨⟨q, _ | _⟩, rfl⟩ := hsurj d
  exacts [hout q, congrArg w (hout q)]

end Involutions

section Discs

open SimpleGraph

variable {D : Type*} [Finite D] {w f : Perm D}

open scoped Classical in
/-- The two ideal edges of every white bigon are exchanged, and all others stay. -/
def bigonSwap (w : Perm D) : Perm D :=
  Function.Involutive.toPerm (fun d => if w (w d) = d then w d else d) fun d => by
    by_cases h : w (w d) = d
    · simp [h]
    · simp [h]

omit [Finite D] in
/-- The edges of a bigon are exchanged. -/
theorem bigonSwap_of_eq {d : D} (h : w (w d) = d) : bigonSwap w d = w d := if_pos h

omit [Finite D] in
/-- An edge of another white face stays. -/
theorem bigonSwap_of_ne {d : D} (h : w (w d) ≠ d) : bigonSwap w d = d := if_neg h

omit [Finite D] in
/-- The exchange is an involution. -/
theorem bigonSwap_bigonSwap (d : D) : bigonSwap w (bigonSwap w d) = d :=
  Function.Involutive.toPerm_involutive _ d

/-- The shaded faces at the two ends of an ideal edge: that of the next edge of the white face is
the one across the ideal vertex. -/
theorem vert_apply_mapOfWalk (hf : ∀ d, f (f d) = d) (hne : ∀ d, f d ≠ d) (d : D) :
    (mapOfWalk w f hf hne).vert (f (w d)) = (mapOfWalk w f hf hne).vert d :=
  Quotient.sound (sameCycle_apply_left.2 .rfl : (f * w).SameCycle ((f * w) d) d)

/-- **The number of complex discs** of a polyhedron in which no chain of white bigons closes up, by
the numbers of classes of ideal edges: ideal edges up to bigons, ideal vertices, and pairs of shaded
faces that meet. -/
theorem numComplexEdges_add_of_chains (hf : ∀ d, f (f d) = d) (hne : ∀ d, f d ≠ d)
    (hvert : ∀ d, ¬(f * w).SameCycle d (f d))
    (hfix : ∀ d, ∃ x, (SameCycle.setoid f ⊔ SameCycle.setoid (bigonSwap w)) d x ∧
      bigonSwap w x = x) :
    numComplexEdges (mapOfWalk w f hf hne) + Nat.card (Quotient (SameCycle.setoid f)) +
        (Set.range fun d => s(Quotient.mk (SameCycle.setoid (f * w)) d,
          Quotient.mk (SameCycle.setoid (f * w)) (f d))).ncard =
      Nat.card (Quotient (SameCycle.setoid (bigonSwap w))) := by
  set Q := mapOfWalk w f hf hne with hQ
  have hQv : ∀ d, Q.vert d ≠ Q.vert (Q.flip d) := fun d e => hvert d (Quotient.exact e)
  have hle : Nat.card (discGraph Q).ConnectedComponent ≤
      Nat.card (simpleDiscGraph Q).ConnectedComponent :=
    ConnectedComponent.card_le_card_of_le fun _ _ h => h.1
  rw [numComplexEdges_eq]
  rw [card_connectedComponent_discGraph Q hQv] at hle ⊢
  rw [← card_cycles_of_chains hf hne bigonSwap_bigonSwap hfix]
  set r := SameCycle.setoid f ⊔ SameCycle.setoid (bigonSwap w)
  have hcomp : Nat.card (simpleDiscGraph Q).ConnectedComponent = Nat.card (Quotient r) := by
    have hstep : ∀ e, (Q.rot⁻¹ * Q.flip) e = w⁻¹ e := fun e => by
      show ((f * w)⁻¹ * f) e = _
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    let g : Quotient (SameCycle.setoid f) → Quotient r :=
      Quotient.map id fun a b h => (le_sup_left : SameCycle.setoid f ≤ r) h
    have hg : ∀ v v', (simpleDiscGraph Q).Reachable v v' → g v = g v' := by
      intro v v' h
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => rfl
      | tail _ h ih =>
        refine ih.trans ?_
        obtain ⟨-, e, rfl, rfl, he⟩ := h
        obtain ⟨u, rfl⟩ := w.surjective e
        have hu : (Q.rot⁻¹ * Q.flip) (w u) = u := (hstep _).trans (w.symm_apply_apply u)
        rw [hu, hstep, Perm.inv_eq_iff_eq] at he
        rw [hu]
        have hrel : r u (w u) := (le_sup_right : SameCycle.setoid (bigonSwap w) ≤ r)
          ⟨1, by rw [zpow_one, bigonSwap_of_eq he.symm]⟩
        exact (Quotient.sound hrel).symm
    have hr : r ≤ Setoid.ker fun d => (simpleDiscGraph Q).connectedComponentMk (Q.edge d) := by
      refine sup_le (fun a b h => congrArg _ (Quotient.sound h)) ?_
      refine sameCycle_setoid_le_of_step _ _ fun d => ?_
      by_cases hd : w (w d) = d
      swap
      · rw [bigonSwap_of_ne hd]
      rw [bigonSwap_of_eq hd]
      by_cases hne' : Q.edge d = Q.edge (w d)
      · exact congrArg _ hne'
      have hvd := vert_apply_mapOfWalk (w := w) hf hne d
      have hvw := vert_apply_mapOfWalk (w := w) hf hne (w d)
      rw [hd] at hvw
      have hww : w⁻¹ d = w d := Perm.inv_eq_iff_eq.2 hd.symm
      refine ConnectedComponent.connectedComponentMk_eq_of_adj
        ⟨⟨hne', f d, w d, ?_, rfl, hvw, ?_, ?_⟩, d, rfl, ?_, ?_⟩
      · exact (Q.edge_eq_iff _ _).2 (Or.inr (hf d).symm)
      · exact (congrArg Q.vert (hf d)).trans hvd.symm
      · exact (hQv _)
      · rw [hstep, hww]
      · rw [hstep, hstep, hww, Perm.inv_eq_iff_eq]
    refine Nat.card_congr ⟨Quot.lift g hg, Quotient.lift _ hr, fun c => ?_, fun q => ?_⟩
    · induction c using ConnectedComponent.ind with | _ v
      obtain ⟨d, rfl⟩ := Quotient.exists_rep v
      rfl
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      rfl
  show _ - (Set.range fun d => s(Q.vert d, Q.vert (Q.flip d))).ncard + _ +
    (Set.range fun d => s(Q.vert d, Q.vert (Q.flip d))).ncard = _
  omega

end Discs

end FurtherTheory

end
