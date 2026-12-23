/-
The faces of a connected labelled graph on the sphere are the discs bounded by its walks.
-/
import Canon.Knot.LabelledPairing
import Canon.Lemmas.CombinatorialMap.Orbits
import Canon.Lemmas.Perm.CycleCount

/-!
# Connected labelled graphs on the sphere

A face of `Knot.LabelledGraph.IsSphereFaceMap` may have several boundary walks, as the graph need
not be connected.  For a connected graph Euler's inequality leaves one walk to each face.

## Main results

* `Knot.LabelledGraph.two_mul_card_add_le`: Euler's inequality for the boundary walks.
* `Knot.LabelledGraph.isSphereFaceMap_iff_of_connected`: the faces of a connected graph on the
  sphere are its boundary walks, and `V - E + F = 2`.
* `Knot.LabelledGraph.IsSphereFaceMap.faceEuler_eq_one`: they are discs.
* `Knot.LabelledGraph.IsSphereFaceMap.exists_colour`: the faces of a bicubic map have three colours.
-/

open Equiv Equiv.Perm

namespace Knot.LabelledGraph

variable {V F : Type*} {m : ℕ} (Γ : LabelledGraph V m)

/-- The two ends of an edge are different. -/
theorem partner_ne_self (d : V × ZMod m) : Γ.partner d ≠ d := by
  intro h
  have h' := Γ.parity_rule d
  rw [h] at h'
  rcases Int.units_eq_one_or (Γ.vertexSign d.1 * Γ.labelSign d.2) with u | u <;> rw [u] at h' <;>
    exact absurd h' (by decide)

/-- The turn about the vertices, clockwise from each endpoint to the next. -/
def turn : Perm (V × ZMod m) := Γ.cornerEndpoint * Γ.precedingCorner

theorem turn_apply (d : V × ZMod m) :
    Γ.turn d = (d.1, d.2 + if Γ.vertexSign d.1 = 1 then -1 else 1) := by
  by_cases h : Γ.vertexSign d.1 = 1 <;>
    simp [turn, cornerEndpoint, precedingCorner, cwCorner, h, sub_eq_add_neg]

theorem turn_zpow_apply (k : ℤ) (d : V × ZMod m) :
    (Γ.turn ^ k) d = (d.1, d.2 + k * if Γ.vertexSign d.1 = 1 then -1 else 1) := by
  induction k using Int.induction_on generalizing d with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Perm.mul_apply, ih, turn_apply]
    ext
    · rfl
    · push_cast; ring
  | pred k ih =>
    have h : Γ.turn⁻¹ d = (d.1, d.2 - if Γ.vertexSign d.1 = 1 then -1 else 1) := by
      rw [Perm.inv_eq_iff_eq, turn_apply]
      simp
    rw [zpow_sub_one, Perm.mul_apply, ih, h]
    ext
    · rfl
    · push_cast; ring

/-- The turn joins the endpoints at one vertex. -/
theorem sameCycle_turn_iff {d e : V × ZMod m} : Γ.turn.SameCycle d e ↔ d.1 = e.1 := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [turn_zpow_apply]
  · intro h
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective
      ((e.2 - d.2) * if Γ.vertexSign d.1 = 1 then -1 else 1)
    refine ⟨k, ?_⟩
    rw [turn_zpow_apply, hk]
    refine Prod.ext h ?_
    by_cases hs : Γ.vertexSign d.1 = 1 <;> simp [hs]

/-- A boundary walk, read on the endpoints from which its steps start. -/
theorem sameCycle_boundaryStep_iff {c c' : V × ZMod m} : Γ.boundaryStep.SameCycle c c' ↔
    (Γ.turn * Γ.partner).SameCycle (Γ.cornerEndpoint c) (Γ.cornerEndpoint c') := by
  have h : Γ.turn * Γ.partner = Γ.cornerEndpoint * Γ.boundaryStep * Γ.cornerEndpoint⁻¹ := by
    ext1 d
    simp [turn, boundaryStep]
  rw [h, sameCycle_conj]
  simp

/-- There are as many vertices as turns. -/
theorem card_quotient_turn [NeZero m] :
    Nat.card (Quotient (SameCycle.setoid Γ.turn)) = Nat.card V := by
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun d : V × ZMod m => d.1) fun _ _ h => Γ.sameCycle_turn_iff.1 h) ⟨?_, ?_⟩)
  · intro p q
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    exact fun h => Quotient.sound (Γ.sameCycle_turn_iff.2 h)
  · exact fun v => ⟨Quotient.mk _ (v, 0), rfl⟩

/-- **Euler's inequality** for the boundary walks of a connected graph. -/
theorem two_mul_card_add_le [NeZero m] [Finite V]
    (hΓ : ∀ v w, Relation.ReflTransGen (fun a b => ∃ i j, Γ.partner (a, i) = (b, j)) v w) :
    2 * Nat.card V + 2 * Nat.card (Quotient (SameCycle.setoid Γ.boundaryStep)) ≤
      Nat.card (V × ZMod m) + 4 := by
  classical
  have := Fintype.ofFinite V
  have h1 := card_cycles_add_le Γ.turn Γ.partner
  rw [card_quotient_turn] at h1
  have h2 : Nat.card (Quotient (SameCycle.setoid Γ.boundaryStep)) =
      Nat.card (Quotient (SameCycle.setoid (Γ.turn * Γ.partner))) :=
    Nat.card_congr (Quotient.congr Γ.cornerEndpoint fun _ _ => Γ.sameCycle_boundaryStep_iff)
  have h3 := CombinatorialMapB.two_mul_numOrbits_involution Γ.partner Γ.partner_partner
    Γ.partner_ne_self
  rw [CombinatorialMapB.numOrbits_singleton, ← Nat.card_eq_fintype_card] at h3
  have h4 : Nat.card (Quotient (SameCycle.setoid Γ.turn ⊔ SameCycle.setoid Γ.partner)) ≤ 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
    set R := SameCycle.setoid Γ.turn ⊔ SameCycle.setoid Γ.partner
    have hv : ∀ v i j, R (v, i) (v, j) := fun v i j =>
      (le_sup_left : SameCycle.setoid Γ.turn ≤ R) (Γ.sameCycle_turn_iff.2 rfl)
    have hR : ∀ v w, R (v, 0) (w, 0) := fun v w => by
      induction hΓ v w with
      | refl => exact R.refl _
      | @tail a b _ h ih =>
        obtain ⟨i, j, h⟩ := h
        exact R.trans ih (R.trans (hv a 0 i)
          (R.trans ((le_sup_right : SameCycle.setoid Γ.partner ≤ R) ⟨1, h⟩) (hv b j 0)))
    refine ⟨fun p q => ?_⟩
    induction p using Quotient.inductionOn with | _ d
    induction q using Quotient.inductionOn with | _ e
    exact Quotient.sound (R.trans (hv d.1 d.2 0) (R.trans (hR _ _) (hv e.1 0 e.2)))
  omega

section Faces

variable {Γ} {face : V × ZMod m → F}

/-- A face map is constant along the boundary walks. -/
theorem IsFaceMap.eq_of_sameCycle (h : Γ.IsFaceMap face) {c c' : V × ZMod m}
    (hc : Γ.boundaryStep.SameCycle c c') : face c = face c' := by
  have hstep : ∀ c, face (Γ.boundaryStep c) = face c := fun c => by
    obtain ⟨d, rfl⟩ : ∃ d, Γ.ccwCorner d = c :=
      ⟨Γ.cornerEndpoint c, Γ.cornerEndpoint.symm_apply_apply c⟩
    have hd : Γ.cornerEndpoint (Γ.ccwCorner d) = d := Γ.cornerEndpoint.apply_symm_apply d
    rw [h d]
    simp [boundaryStep, precedingCorner, hd]
  obtain ⟨k, rfl⟩ := hc
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [ih, add_comm, zpow_one_add, Perm.mul_apply, hstep]
  | pred k ih =>
    rw [ih, ← hstep ((Γ.boundaryStep ^ (-(k : ℤ) - 1)) c), ← Perm.mul_apply, ← zpow_one_add]
    simp

/-- The boundary walks of all faces are the cycles of the boundary step. -/
theorem IsFaceMap.sum_ncard_boundaryWalks [Fintype F] [Finite (V × ZMod m)]
    (h : Γ.IsFaceMap face) :
    ∑ f, (Γ.boundaryWalks face f).ncard =
      Nat.card (Quotient (SameCycle.setoid Γ.boundaryStep)) := by
  let q : Quotient (SameCycle.setoid Γ.boundaryStep) → F :=
    Quotient.lift face fun _ _ hc => h.eq_of_sameCycle hc
  let w : Quotient (SameCycle.setoid Γ.boundaryStep) → Set (V × ZMod m) :=
    Quotient.lift (fun c => {c' | Γ.boundaryStep.SameCycle c c'}) fun a b hab =>
      Set.ext fun x => ⟨(SameCycle.symm hab).trans, SameCycle.trans hab⟩
  have hw : Function.Injective w := fun a b => by
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    intro hab
    exact Quotient.sound ((Set.ext_iff.1 hab b).2 (SameCycle.refl _ _))
  have hf : ∀ f, Γ.boundaryWalks face f = w '' (q ⁻¹' {f}) := fun f => by
    ext S
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨Quotient.mk _ c, hc, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      induction a using Quotient.inductionOn with | _ c
      exact ⟨c, ha, rfl⟩
  have : Fintype (Quotient (SameCycle.setoid Γ.boundaryStep)) := Fintype.ofFinite _
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := q) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hf, Set.ncard_image_of_injective _ hw, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp

/-- The faces of a connected graph are joined across the edges. -/
theorem IsFaceMap.sameRegion_of_connected (h : Γ.IsFaceMap face)
    (hΓ : ∀ v w, Relation.ReflTransGen (fun a b => ∃ i j, Γ.partner (a, i) = (b, j)) v w)
    (c c' : V × ZMod m) : Γ.SameRegion face ∅ (face c) (face c') := by
  have hS : Equivalence (Γ.SameRegion face ∅) := Relation.EqvGen.is_equivalence _
  have hstep : ∀ v i, Γ.SameRegion face ∅ (face (v, i)) (face (v, i - 1)) := fun v i => by
    have hx : Γ.SameRegion face ∅ (face (Γ.ccwCorner (v, i))) (face (Γ.cwCorner (v, i))) :=
      .rel _ _ ⟨(v, i), by simp, rfl, rfl⟩
    by_cases hs : Γ.vertexSign v = 1 <;>
      simp only [ccwCorner, cwCorner, hs, if_true, if_false] at hx
    exacts [hx, hS.symm hx]
  have hv : ∀ v i j, Γ.SameRegion face ∅ (face (v, i)) (face (v, j)) := fun v i j => by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (i - j)
    obtain rfl : i = j + k := by rw [hk]; ring
    clear hk
    induction k using Int.induction_on with
    | zero => rw [Int.cast_zero, add_zero]; exact hS.refl _
    | succ k ih =>
      have h1 := hstep v (j + ((k + 1 : ℤ) : ZMod m))
      rw [show j + ((k + 1 : ℤ) : ZMod m) - 1 = j + ((k : ℤ) : ZMod m) by push_cast; ring] at h1
      exact hS.trans h1 ih
    | pred k ih =>
      have h1 := hstep v (j + ((-(k : ℤ) : ℤ) : ZMod m))
      rw [show j + ((-(k : ℤ) : ℤ) : ZMod m) - 1 = j + ((-(k : ℤ) - 1 : ℤ) : ZMod m) by
        push_cast; ring] at h1
      exact hS.trans (hS.symm h1) ih
  have hw : ∀ v w, Γ.SameRegion face ∅ (face (v, 0)) (face (w, 0)) := fun v w => by
    induction hΓ v w with
    | refl => exact hS.refl _
    | @tail a b _ hab ih =>
      obtain ⟨i, j, hab⟩ := hab
      have h1 : Γ.SameRegion face ∅ (face (a, 0)) (face (Γ.ccwCorner (a, i))) := hv _ _ _
      rw [h (a, i), hab] at h1
      exact hS.trans ih (hS.trans h1 (hv _ _ _))
  exact hS.trans (hv c.1 c.2 0) (hS.trans (hw _ _) (hv c'.1 0 c'.2))

/-- A face with a single boundary walk is a disc. -/
theorem faceEuler_eq_one_of_sameCycle
    (h : ∀ c c', face c = face c' → Γ.boundaryStep.SameCycle c c') (c : V × ZMod m) :
    Γ.faceEuler face (face c) = 1 := by
  have h2 : Γ.boundaryWalks face (face c) = {{x | Γ.boundaryStep.SameCycle c x}} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨c, rfl, rfl⟩, ?_⟩
    rintro _ ⟨c', hc', rfl⟩
    have h3 := h _ _ hc'
    exact Set.ext fun x => ⟨(SameCycle.symm h3).trans, SameCycle.trans h3⟩
  simp [faceEuler, h2]

/-- **The faces of a connected labelled graph on the sphere** are the discs bounded by its walks:
each face has one walk, and the numbers of vertices, edges and faces satisfy Euler's formula. -/
theorem isSphereFaceMap_iff_of_connected [Fintype F] [NeZero m] [Finite V]
    (hΓ : ∀ v w, Relation.ReflTransGen (fun a b => ∃ i j, Γ.partner (a, i) = (b, j)) v w) :
    Γ.IsSphereFaceMap face ↔ Function.Surjective face ∧
      (∀ c c', face c = face c' ↔ Γ.boundaryStep.SameCycle c c') ∧
        2 * Nat.card V + 2 * Fintype.card F = Nat.card (V × ZMod m) + 4 := by
  constructor
  · intro h
    have h1 := Γ.two_mul_card_add_le hΓ
    rw [← h.isFaceMap.sum_ncard_boundaryWalks] at h1
    have h2 := h.euler_formula
    simp only [faceEuler, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h2
    have h3 : ∀ f ∈ Finset.univ, 1 ≤ (Γ.boundaryWalks face f).ncard := fun f _ => by
      obtain ⟨c, rfl⟩ := h.surjective f
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨_, c, rfl, rfl⟩
    have h4 := Finset.sum_le_sum h3
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h4
    have h5 : ∑ f, (Γ.boundaryWalks face f).ncard = ∑ _f : F, 1 := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      have : (∑ f, ((Γ.boundaryWalks face f).ncard : ℤ)) =
        ((∑ f, (Γ.boundaryWalks face f).ncard : ℕ) : ℤ) := by push_cast; rfl
      omega
    have h6 := (Finset.sum_eq_sum_iff_of_le h3).1 h5.symm
    refine ⟨h.surjective, fun c c' => ⟨fun hc => ?_, h.isFaceMap.eq_of_sameCycle⟩, ?_⟩
    · obtain ⟨S, hS⟩ := Set.ncard_eq_one.1 (h6 (face c) (Finset.mem_univ _)).symm
      have e1 : {x | Γ.boundaryStep.SameCycle c x} ∈ Γ.boundaryWalks face (face c) := ⟨c, rfl, rfl⟩
      have e2 : {x | Γ.boundaryStep.SameCycle c' x} ∈ Γ.boundaryWalks face (face c) :=
        ⟨c', hc.symm, rfl⟩
      rw [hS, Set.mem_singleton_iff] at e1 e2
      exact (Set.ext_iff.1 (e1.trans e2.symm) c').2 (SameCycle.refl _ _)
    · simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h5
      have : (∑ f, ((Γ.boundaryWalks face f).ncard : ℤ)) =
        ((∑ f, (Γ.boundaryWalks face f).ncard : ℕ) : ℤ) := by push_cast; rfl
      omega
  · rintro ⟨hsurj, hface, he⟩
    have hf : Γ.IsFaceMap face := fun d => by
      refine (hface _ _).2 ⟨1, ?_⟩
      have hd : Γ.cornerEndpoint (Γ.ccwCorner d) = d := Γ.cornerEndpoint.apply_symm_apply d
      simp [boundaryStep, precedingCorner, hd]
    refine ⟨inferInstance, hf, hsurj, hf.sameRegion_of_connected hΓ, ?_⟩
    have h1 : ∀ f, Γ.faceEuler face f = 1 := fun f => by
      obtain ⟨c, rfl⟩ := hsurj f
      exact faceEuler_eq_one_of_sameCycle (fun _ _ => (hface _ _).1) c
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    omega

/-- On the sphere a connected graph has only discs as faces. -/
theorem IsSphereFaceMap.faceEuler_eq_one [Fintype F] [NeZero m] (h : Γ.IsSphereFaceMap face)
    (hΓ : ∀ v w, Relation.ReflTransGen (fun a b => ∃ i j, Γ.partner (a, i) = (b, j)) v w) (f : F) :
    Γ.faceEuler face f = 1 := by
  have := h.finite
  have : Finite V := Finite.prod_left (α := V) (ZMod m)
  obtain ⟨hsurj, hface, -⟩ := (isSphereFaceMap_iff_of_connected hΓ).1 h
  obtain ⟨c, rfl⟩ := hsurj f
  exact faceEuler_eq_one_of_sameCycle (fun _ _ => (hface _ _).1) c

/-- **The faces of a bicubic map have three colours**: if the two ends of every edge of a connected
graph on the sphere have one label, the corners of a face all lie between the same two labels, and
the first of these colours the face. -/
theorem IsSphereFaceMap.exists_colour [Fintype F] [NeZero m] (h : Γ.IsSphereFaceMap face)
    (hΓ : ∀ v w, Relation.ReflTransGen (fun a b => ∃ i j, Γ.partner (a, i) = (b, j)) v w)
    (hl : ∀ d, (Γ.partner d).2 = d.2) :
    ∃ colour : F → ZMod m, ∀ c, colour (face c) = c.2 := by
  have := h.finite
  have : Finite V := Finite.prod_left (α := V) (ZMod m)
  have hstep : ∀ c, (Γ.boundaryStep c).2 = c.2 := fun c => by
    have hs := Γ.parity_rule (Γ.cornerEndpoint c)
    rw [hl, ← neg_mul] at hs
    have hs' := mul_right_cancel hs
    have hc : (Γ.cornerEndpoint c).1 = c.1 := rfl
    rw [hc] at hs'
    have hb : Γ.boundaryStep c = Γ.cwCorner (Γ.partner (Γ.cornerEndpoint c)) := rfl
    rw [hb, cwCorner, hs', hl]
    rcases Int.units_eq_one_or (Γ.vertexSign c.1) with u | u <;> simp [u, cornerEndpoint]
  have hcyc : ∀ c c', Γ.boundaryStep.SameCycle c c' → c.2 = c'.2 := by
    rintro c _ ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [ih, add_comm, zpow_one_add, Perm.mul_apply, hstep]
    | pred k ih =>
      rw [ih, ← hstep ((Γ.boundaryStep ^ (-(k : ℤ) - 1)) c), ← Perm.mul_apply, ← zpow_one_add]
      simp
  obtain ⟨hsurj, hface, -⟩ := (isSphereFaceMap_iff_of_connected hΓ).1 h
  choose g hg using hsurj
  exact ⟨fun f => (g f).2, fun c => hcyc _ _ ((hface _ _).1 (hg _))⟩

end Faces

end Knot.LabelledGraph
