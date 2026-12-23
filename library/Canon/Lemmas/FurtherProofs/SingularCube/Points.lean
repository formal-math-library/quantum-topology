/-
The edges of a cube of resolutions, found from the action of the points up to sign.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Edges

/-!
# The points of a cube of resolutions, up to sign

Let the groups at the vertices of the cube of resolutions be free on the labellings of the circles,
and let each point of the diagram act at each vertex as the variable of its circle, up to a sign
that may depend on the point and on the vertex.  If the maps of the edges commute with the points,
then the signs at all vertices agree up to signs of the circles.  So the maps of the edges are
Khovanov's up to sign, as soon as they have his degree on the generator and are not divisible.

## Main results

* `FurtherProofs.SingularCube.exists_sign_mul_eq`: the signs of points.
* `FurtherProofs.SingularCube.exists_forall_eq_smul_edgeMap`: the maps of the edges.
* `FurtherProofs.SingularCube.exists_eq_restrict`: the restriction to the labellings with the
  label `1` on one circle.
-/

open Diagram KhovanovB SingularInstanton Function

noncomputable section

namespace FurtherProofs.SingularCube

section Signs

open CubeCommutes

variable {D : PD}

/-- A merge leaves one circle less. -/
private theorem card_eq_of_refines {X A B : Type*} [Fintype A] [Fintype B] {f : X → A} {g : X → B}
    {p q : X} (h : Refines f g p q) (hf : Surjective f) (hg : Surjective g) :
    Fintype.card A = Fintype.card B + 1 := by
  classical
  have h1 := CubeDegree.Refines.sum_label h hf hg (fun _ => (1 : ℤ)) (fun _ => 1) fun _ _ _ => rfl
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  omega

/-- At a state with the least number of circles the four ends at a crossing lie on one circle. -/
theorem exists_state_dartCircle_eq (D : PD) :
    ∃ s₀ : D.State, ∀ s d, D.dartCircle s₀ (D.smooth s d) = D.dartCircle s₀ d := by
  obtain ⟨s₀, h⟩ := Finite.exists_min fun s : D.State => Fintype.card (D.Circle s)
  have h1 {s : D.State} {c : D.Crossing} (hs : s c = false) :
      MergeOrSplit (D.circleOf s) (D.circleOf (update s c true)) (D.edgeOf (c, 0))
        (D.edgeOf (c, 2)) :=
    mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D.isPlanar.circleOf_merge_or_split s _ c hs rfl
  have h2 (c : D.Crossing) : D.dartCircle s₀ (c, 0) = D.dartCircle s₀ (c, 2) := by
    by_contra h3
    obtain ⟨t, h4⟩ : ∃ t, MergeOrSplit (D.circleOf s₀) (D.circleOf t) (D.edgeOf (c, 0))
        (D.edgeOf (c, 2)) := by
      rcases hc : s₀ c with _ | _
      · exact ⟨_, h1 hc⟩
      · have h5 := h1 (update_self c false s₀)
        rw [update_idem, ← hc, update_eq_self] at h5
        exact ⟨_, h5.symm⟩
    have h5 := card_eq_of_refines (h4.merge h3) (D.circleOf_surjective _) (D.circleOf_surjective _)
    exact (Nat.lt_succ_self _).not_ge (h5.symm.trans_le (h t))
  have h3 (c : D.Crossing) (i : ZMod 4) : D.dartCircle s₀ (c, i) = D.dartCircle s₀ (c, 0) := by
    have h4 := D.dartCircle_smooth s₀ (c, 0)
    have h5 := D.dartCircle_smooth s₀ (c, 2)
    have h6 : D.isOver (c, 2) = D.isOver (c, 0) := by
      rw [show (2 : ZMod 4) = 0 + 1 + 1 from rfl, D.isOver_rot, D.isOver_rot, Bool.not_not]
    rw [PD.smooth] at h4 h5
    rw [h6, ← h2] at h5
    split_ifs at h4 h5
    · fin_cases i
      exacts [rfl, h4, (h2 c).symm, h5]
    · fin_cases i
      exacts [rfl, h5, (h2 c).symm, h4]
  refine ⟨s₀, fun s d => ?_⟩
  have h4 : (D.smooth s d).1 = d.1 := by
    rw [PD.smooth]
    split_ifs <;> rfl
  exact (h3 (D.smooth s d).1 _).trans (h4 ▸ (h3 d.1 _).symm)

/-- **Signs of points.**  Let each point have a sign at each state.  If the product of the signs of
two points does not change along an edge on which they stay on one circle, then up to signs that do
not depend on the state the sign of a point is that of its circle. -/
theorem exists_sign_mul_eq (σ : D.State → D.Edge → ℤˣ)
    (hσ : ∀ s c e e', s c = false → D.circleOf s e = D.circleOf s e' →
      D.circleOf (update s c true) e = D.circleOf (update s c true) e' →
        σ s e * σ s e' = σ (update s c true) e * σ (update s c true) e') :
    ∃ η : D.Edge → ℤˣ, ∀ s e e', D.circleOf s e = D.circleOf s e' →
      σ s e * η e = σ s e' * η e' := by
  have h (s : D.State) (c b) {e e' : D.Edge} (h1 : D.circleOf s e = D.circleOf s e')
      (h2 : D.circleOf (update s c b) e = D.circleOf (update s c b) e') :
      σ s e * σ s e' = σ (update s c b) e * σ (update s c b) e' := by
    rcases eq_or_ne b (s c) with rfl | hb
    · rw [update_eq_self]
    · cases b
      · have h3 := hσ _ c e e' (update_self c false s) h2
        have h4 : update s c true = s := by
          rw [← Bool.eq_true_of_not_eq_false hb.symm, update_eq_self]
        rw [update_idem, h4] at h3
        exact (h3 h1).symm
      · exact hσ s c e e' (Bool.eq_false_of_not_eq_true hb.symm) h1 h2
  obtain ⟨s₀, hs⟩ := exists_state_dartCircle_eq D
  refine ⟨σ s₀, fun s e e' he => ?_⟩
  -- it is enough to compare the two ends of an arc in a smoothing
  have key (d : D.Dart) : σ s (D.edgeOf d) * σ s₀ (D.edgeOf d) =
      σ s (D.edgeOf (D.smooth s d)) * σ s₀ (D.edgeOf (D.smooth s d)) := by
    -- the product of the signs does not change while the crossing stays smoothed in this way
    have h1 (w : D.State) (hw : w d.1 = s d.1) :
        D.circleOf w (D.edgeOf d) = D.circleOf w (D.edgeOf (D.smooth s d)) := by
      have h2 : D.smooth s d = D.smooth w d := by rw [PD.smooth, PD.smooth, hw]
      rw [h2]
      exact (D.dartCircle_smooth w d).symm
    have h2 (S : Finset D.Crossing) (w : D.State) (hw : w d.1 = s d.1) :
        σ (S.piecewise s w) (D.edgeOf d) * σ (S.piecewise s w) (D.edgeOf (D.smooth s d)) =
          σ w (D.edgeOf d) * σ w (D.edgeOf (D.smooth s d)) := by
      induction S using Finset.induction_on with
      | empty => rw [Finset.piecewise_empty]
      | insert c S hc ih =>
        have h2 (S : Finset D.Crossing) : S.piecewise s w d.1 = s d.1 := by
          by_cases hd : d.1 ∈ S <;> simp [hd, hw]
        rw [← ih, eq_comm]
        have h3 := h1 _ (h2 (insert c S))
        rw [Finset.piecewise_insert] at h3 ⊢
        exact h _ _ _ (h1 _ (h2 S)) h3
    have h3 := h2 Finset.univ _ (update_self d.1 (s d.1) s₀)
    rw [Finset.piecewise_univ, ← h s₀ _ _ (e := D.edgeOf d) (e' := D.edgeOf (D.smooth s d))
      (hs s d).symm (h1 _ (update_self ..))] at h3
    have h4 : ∀ a b c d : ℤˣ, a * b = c * d → a * c = b * d := by decide
    exact h4 _ _ _ _ h3
  rcases e with e | l <;> rcases e' with e' | l'
  · induction e using Quotient.ind with | _ d => ?_
    induction e' using Quotient.ind with | _ d' => ?_
    refine Setoid.eqvGen_le (s := Setoid.ker fun d => σ s (D.edgeOf d) * σ s₀ (D.edgeOf d))
      (fun x y hxy => ?_) ((D.dartCircle_eq_iff_circleSetoid s d d').1 he)
    rcases hxy with rfl | rfl
    · have h1 : D.edgeOf (D.edge x) = D.edgeOf x :=
        congrArg Sum.inl (Quotient.sound ((D.edgeSetoid_iff _ _).2 (Or.inr (D.edge_edge x).symm)))
      rw [Setoid.ker_def, h1]
    · exact key x
  · induction e using Quotient.ind with
    | _ d => exact (D.dartCircle_ne_loopCircle s d l' he).elim
  · induction e' using Quotient.ind with
    | _ d => exact (D.dartCircle_ne_loopCircle s d l he.symm).elim
  · rw [D.loopCircle_injective s he]

end Signs

variable {P : PD}

section Twist

variable {v : Fin P.numCrossings → Fin 2} {t : P.mirror.Circle (mirrorState v) → ℤˣ}

/-- Each labelling is multiplied by the signs of the circles with the label `x`. -/
private def signEquiv (t : P.mirror.Circle (mirrorState v) → ℤˣ) :
    ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+
      ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) :=
  .piCongrRight fun l => DistribMulAction.toAddEquiv ℤ (∏ C, if l C then t C else 1)

private theorem signEquiv_apply (a : (P.mirror.Circle (mirrorState v) → Bool) → ℤ)
    (l : P.mirror.Circle (mirrorState v) → Bool) :
    signEquiv t a l = (∏ C, if l C then t C else 1 : ℤˣ) * a l := rfl

private theorem circleMap_signEquiv (C : P.mirror.Circle (mirrorState v))
    (a : (P.mirror.Circle (mirrorState v) → Bool) → ℤ) :
    circleMap v C (signEquiv t a) = (t C : ℤ) • signEquiv t (circleMap v C a) := by
  funext l
  rw [circleMap, Pi.smul_apply, signEquiv_apply, signEquiv_apply, circleMap, smul_eq_mul]
  split_ifs with h
  · have h1 : (∏ C, if l C then t C else 1) =
        t C * ∏ C', if update l C false C' then t C' else 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ C), if_pos h,
        ← Finset.mul_prod_erase (a := C) _ (fun C' => if update l C false C' then t C' else 1)
          (Finset.mem_univ C), update_self, if_neg Bool.false_ne_true, one_mul]
      exact congrArg _ (Finset.prod_congr rfl fun x hx => by
        rw [update_of_ne (Finset.ne_of_mem_erase hx)])
    rw [h1, Units.val_mul, ← mul_assoc, ← mul_assoc, Int.units_coe_mul_self, one_mul]
  · simp

private theorem signEquiv_topLabel : signEquiv t (topLabel v) = topLabel v := by
  funext l
  rw [signEquiv_apply, topLabel, Pi.single_apply]
  split_ifs with h
  · simp [h]
  · simp

end Twist

variable {M : (Fin P.numCrossings → Fin 2) → Type} [∀ v, AddCommGroup (M v)]

/-- A map that commutes with the points, up to sign, is not zero on the generator. -/
private theorem apply_topLabel_ne_zero {u v : Fin P.numCrossings → Fin 2} {F : M v →+ M u}
    {x : P.mirror.Edge → M v →+ M v} {y : P.mirror.Edge → M u →+ M u}
    {φ : ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v} {s : P.mirror.Edge → ℤˣ}
    (hx : ∀ e a, x e (φ a) = (s e : ℤ) • φ (circleMap v (P.mirror.circleOf _ e) a))
    (hF : ∀ e z, F (x e z) = y e (F z)) {z : M v} (hz : F z ≠ 0) : F (φ (topLabel v)) ≠ 0 := by
  intro h0
  have h1 (S : Finset (P.mirror.Circle (mirrorState v))) :
      F (φ (Pi.single (fun C => decide (C ∈ S)) 1)) = 0 := by
    induction S using Finset.induction_on with
    | empty => simpa [topLabel] using h0
    | insert C S hC ih =>
      obtain ⟨e, rfl⟩ := P.mirror.circleOf_surjective _ C
      have h2 := hF e (φ (Pi.single (fun C => decide (C ∈ S)) 1))
      rw [ih, map_zero, hx, map_zsmul, (s e).isUnit.smul_eq_zero, circleMap_single,
        if_pos (by simpa using hC)] at h2
      refine (congrArg (fun l => F (φ (Pi.single l 1))) (funext fun C => ?_)).trans h2
      rcases eq_or_ne C (P.mirror.circleOf _ e) with rfl | hC'
      · simp
      · simp [hC']
  obtain ⟨a, rfl⟩ := φ.surjective z
  refine hz ?_
  rw [← Finset.univ_sum_single a, map_sum, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h2 := h1 (Finset.univ.filter fun C => l C = true)
  have h3 : (fun C => decide (C ∈ Finset.univ.filter fun C => l C = true)) = l := by
    funext C
    simp
  rw [h3] at h2
  rw [← mul_one (a l), ← smul_eq_mul, Pi.single_smul, map_zsmul, map_zsmul, h2, smul_zero]

/-- Along an edge of the cube on which two points stay on one circle, the product of their signs
does not change. -/
private theorem mul_eq_mul_of_edge {u v : Fin P.numCrossings → Fin 2} {i : Fin P.numCrossings}
    (hi : u i = 0) (hv : v = update u i 1) {F : M v →+ M u} {x : P.mirror.Edge → M v →+ M v}
    {y : P.mirror.Edge → M u →+ M u}
    {φ : ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v}
    {φ' : ((P.mirror.Circle (mirrorState u) → Bool) → ℤ) ≃+ M u} {s s' : P.mirror.Edge → ℤˣ}
    (hx : ∀ e a, x e (φ a) = (s e : ℤ) • φ (circleMap v (P.mirror.circleOf _ e) a))
    (hy : ∀ e a, y e (φ' a) = (s' e : ℤ) • φ' (circleMap u (P.mirror.circleOf _ e) a))
    (hF : ∀ e z, F (x e z) = y e (F z))
    (hd : ∀ l, φ'.symm (F (φ (topLabel v))) l ≠ 0 →
      2 * (Finset.univ.filter fun C => l C = true).card +
        Fintype.card (P.mirror.Circle (mirrorState v)) =
          Fintype.card (P.mirror.Circle (mirrorState u)) + 1)
    {z : M v} (hz : F z ≠ 0) {e e' : P.mirror.Edge}
    (he : P.mirror.circleOf (mirrorState v) e = P.mirror.circleOf (mirrorState v) e')
    (he' : P.mirror.circleOf (mirrorState u) e = P.mirror.circleOf (mirrorState u) e') :
    s e * s e' = s' e * s' e' := by
  have hw := apply_topLabel_ne_zero hx hF hz
  obtain ⟨w, hw'⟩ := φ'.surjective (F (φ (topLabel v)))
  rw [← hw', map_ne_zero_iff _ φ'.injective] at hw
  simp only [← hw', AddEquiv.symm_apply_apply] at hd
  -- two points on one circle act in the same way, up to sign
  have key {e e' : P.mirror.Edge}
      (he : P.mirror.circleOf (mirrorState v) e = P.mirror.circleOf (mirrorState v) e') :
      circleMap u (P.mirror.circleOf _ e) w = ((s e * s e' * (s' e * s' e') : ℤˣ) : ℤ) •
        circleMap u (P.mirror.circleOf _ e') w := by
    have h1 : x e (φ (topLabel v)) = ((s e * s e' : ℤˣ) : ℤ) • x e' (φ (topLabel v)) := by
      rw [hx, hx, he, smul_smul, Units.val_mul, mul_assoc, Int.units_coe_mul_self, mul_one]
    have h2 := hF e (φ (topLabel v))
    rw [h1, map_zsmul, hF, ← hw', hy, hy, smul_smul, ← Units.val_mul] at h2
    refine φ'.injective ((s' e).isUnit.smul_left_cancel.1 ?_)
    have h3 : ∀ a b c d : ℤˣ, c * (a * b * (c * d)) = a * b * d := by decide
    rw [← h2, map_zsmul, smul_smul, ← Units.val_mul, h3]
  by_contra hne
  -- the value on the generator has the label `x` on the circle
  have h1 {l : P.mirror.Circle (mirrorState u) → Bool} (hl : w l ≠ 0) :
      l (P.mirror.circleOf _ e') = true := by
    by_contra hle
    rw [Bool.not_eq_true] at hle
    have h2 := congrFun (key he) (update l (P.mirror.circleOf _ e') true)
    have h3 : s e * s e' * (s' e * s' e') = -1 :=
      (Int.units_eq_one_or _).resolve_left fun h => hne (by
        rw [← mul_left_inj (s' e * s' e'), h, Int.units_mul_self])
    rw [he', Pi.smul_apply, circleMap, if_pos (update_self ..), update_idem, ← hle, update_eq_self,
      h3] at h2
    exact hl (by simpa [self_eq_neg] using h2)
  have hms := mergeOrSplit_mirrorState hi hv
  obtain ⟨l, hl : w l ≠ 0⟩ := Function.ne_iff.1 hw
  by_cases hpq : P.mirror.circleOf (mirrorState v) (P.mirror.edgeOf (i, 0)) =
    P.mirror.circleOf _ (P.mirror.edgeOf (i, 2))
  · -- after a split only this circle has the label `x`, so the two new circles act differently
    have hcard := card_eq_of_refines (hms.split hpq) (P.mirror.circleOf_surjective _)
      (P.mirror.circleOf_surjective _)
    have h2 {l : P.mirror.Circle (mirrorState u) → Bool} (hl : w l ≠ 0) {C} (hC : l C = true) :
        C = P.mirror.circleOf _ e' := by
      have h3 := hd l hl
      refine Finset.card_le_one.1 (by omega : (Finset.univ.filter fun C => l C = true).card ≤ 1)
        C (by simpa using hC) _ (by simpa using h1 hl)
    obtain ⟨a, b, hab, hab', ha⟩ : ∃ a b, P.mirror.circleOf (mirrorState v) a =
        P.mirror.circleOf _ b ∧ P.mirror.circleOf (mirrorState u) a ≠ P.mirror.circleOf _ b ∧
          P.mirror.circleOf (mirrorState u) a ≠ P.mirror.circleOf _ e' := by
      have hne' := (hms.split hpq).1
      by_cases h : P.mirror.circleOf (mirrorState u) (P.mirror.edgeOf (i, 0)) =
        P.mirror.circleOf _ e'
      · exact ⟨_, _, hpq.symm, hne'.symm, fun h' => hne' (h.trans h'.symm)⟩
      · exact ⟨_, _, hpq, hne', h⟩
    have hla : l (P.mirror.circleOf _ a) = false := by
      by_contra h3
      exact ha (h2 hl (by simpa using h3))
    have h3 := congrFun (key hab) (update l (P.mirror.circleOf _ a) true)
    rw [circleMap, if_pos (update_self ..), update_idem, ← hla, update_eq_self, Pi.smul_apply,
      circleMap] at h3
    refine hl (h3.trans ?_)
    split_ifs
    · rw [by_contra fun h5 => ha (h2 h5 (by rw [update_of_ne hab', update_self])), smul_zero]
    · rw [smul_zero]
  · have hcard := card_eq_of_refines (hms.merge hpq) (P.mirror.circleOf_surjective _)
      (P.mirror.circleOf_surjective _)
    have h2 := hd l hl
    have h3 : (Finset.univ.filter fun C => l C = true).card = 0 := by omega
    have h4 := Finset.card_eq_zero.1 h3
    exact Finset.eq_empty_iff_forall_notMem.1 h4 _ (by simpa using h1 hl)

/-- The map along an edge is Khovanov's up to sign, if it commutes with the variables of the
circles, has his degree on the generator and a value that is not a multiple. -/
private theorem exists_eq_smul_edgeMap_of_isUnit {u v : Fin P.numCrossings → Fin 2}
    {i : Fin P.numCrossings} (hi : u i = 0) (hv : v = update u i 1) (F : M v →+ M u)
    (ψ : ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v)
    (ψ' : ((P.mirror.Circle (mirrorState u) → Bool) → ℤ) ≃+ M u)
    (hF : ∀ e a, (ψ'.symm (F (ψ (circleMap v (P.mirror.circleOf _ e) a)))) =
      circleMap u (P.mirror.circleOf _ e) (ψ'.symm (F (ψ a))))
    (hd : ∀ l, ψ'.symm (F (ψ (topLabel v))) l ≠ 0 →
      2 * (Finset.univ.filter fun C => l C = true).card +
        Fintype.card (P.mirror.Circle (mirrorState v)) =
          Fintype.card (P.mirror.Circle (mirrorState u)) + 1)
    (hB : ∃ z, ∀ (m : ℤ) (y : M u), F z = m • y → IsUnit m) :
    ∃ ε : ℤˣ, ∀ a, F (ψ a) = (ε : ℤ) • ψ' (edgeMap v u i a) := by
  have hms := mergeOrSplit_mirrorState hi hv
  let G := (ψ'.symm.toAddMonoidHom.comp F).comp ψ.toAddMonoidHom
  have hG (a) : F (ψ a) = ψ' (G a) := (ψ'.apply_symm_apply _).symm
  obtain ⟨r, hr⟩ := CubeCommutes.exists_eq_mul_edgeCoeff hms (P.mirror.circleOf_surjective _)
    (P.mirror.circleOf_surjective _) (markCommutes_of_circleMap G (fun d => hF (P.mirror.edgeOf d))
      fun l => hF (.inr l)) fun l hl => by
    have h1 := hd l hl
    split_ifs with hpq
    · have h2 := card_eq_of_refines (hms.split hpq) (P.mirror.circleOf_surjective _)
        (P.mirror.circleOf_surjective _)
      omega
    · have h2 := card_eq_of_refines (hms.merge hpq) (P.mirror.circleOf_surjective _)
        (P.mirror.circleOf_surjective _)
      omega
  have hr' (a) : F (ψ a) = r • ψ' (edgeMap v u i a) := by
    rw [hG, ← map_zsmul]
    refine congrArg _ (funext fun y => ?_)
    rw [apply_eq_sum, Pi.smul_apply, edgeMap, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hr, edgeIncidence_enhance hi hv, Int.cast_id]
    ring
  obtain ⟨z, hz⟩ := hB
  obtain ⟨ε, rfl⟩ := hz r (ψ' (edgeMap v u i (ψ.symm z))) (by rw [← hr', ψ.apply_symm_apply])
  exact ⟨ε, hr'⟩

/-- A map multiplies by the variable of a circle, up to sign, if it does so on the labellings. -/
theorem eq_smul_circleMap_of_single {A : Type*} [AddCommGroup A] {v : Fin P.numCrossings → Fin 2}
    {φ : ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ A} {y : A →+ A}
    {C : P.mirror.Circle (mirrorState v)} {s : ℤ}
    (h : ∀ l, y (φ (Pi.single l 1)) = s • φ (circleMap v C (Pi.single l 1)))
    (a : (P.mirror.Circle (mirrorState v) → Bool) → ℤ) : y (φ a) = s • φ (circleMap v C a) := by
  let m : ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) →+ (P.mirror.Circle _ → Bool) → ℤ :=
    { toFun := circleMap v C
      map_zero' := funext fun l => ite_self _
      map_add' := fun a b => funext fun l => by
        simp only [circleMap, Pi.add_apply]
        split_ifs <;> simp }
  have h' : y.comp φ.toAddMonoidHom = s • φ.toAddMonoidHom.comp m :=
    AddMonoidHom.functions_ext _ _ _ fun l n => by
      rw [← mul_one n, ← smul_eq_mul, Pi.single_smul, map_zsmul, map_zsmul]
      exact congrArg (n • ·) (h l)
  exact DFunLike.congr_fun h' a

/-- **A cube is Khovanov's, up to signs of its edges**, if the points of the diagram act on its
groups.  At each vertex a point acts as the variable of its circle, up to sign.  The maps of the
edges commute with the points, have Khovanov's degree on the generator and a value that is not a
multiple. -/
theorem exists_forall_eq_smul_edgeMap (F : ∀ v u : Fin P.numCrossings → Fin 2, M v →+ M u)
    (x : ∀ v, P.mirror.Edge → M v →+ M v)
    (φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v)
    (hx : ∀ v e, ∃ s : ℤˣ, ∀ a,
      x v e (φ v a) = (s : ℤ) • φ v (circleMap v (P.mirror.circleOf _ e) a))
    (hF : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 → ∀ e z,
      F (update u i 1) u (x _ e z) = x u e (F _ u z))
    (hd : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 → ∀ l,
      (φ u).symm (F (update u i 1) u (φ _ (topLabel _))) l ≠ 0 →
        2 * (Finset.univ.filter fun C => l C = true).card +
          Fintype.card (P.mirror.Circle (mirrorState (update u i 1))) =
            Fintype.card (P.mirror.Circle (mirrorState u)) + 1)
    (hB : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 →
      ∃ z, ∀ (m : ℤ) (y : M u), F (update u i 1) u z = m • y → IsUnit m) :
    ∃ ψ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v,
      (∀ v, ψ v (topLabel v) = φ v (topLabel v)) ∧
      (∀ v e, ∃ s : ℤˣ, ∀ a,
        x v e (ψ v a) = (s : ℤ) • ψ v (circleMap v (P.mirror.circleOf _ e) a)) ∧
      ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 → ∃ ε : ℤˣ, ∀ a,
        F (update u i 1) u (ψ _ a) = (ε : ℤ) • ψ u (edgeMap _ u i a) := by
  choose s hx using hx
  -- up to signs of the points, the sign of a point is that of its circle
  obtain ⟨η, hη⟩ : ∃ η : P.mirror.Edge → ℤˣ, ∀ v e e',
      P.mirror.circleOf (mirrorState v) e = P.mirror.circleOf (mirrorState v) e' →
        s v e * η e = s v e' * η e' := by
    let m := Equiv.ofBijective _ (mirrorState_bijective (P := P))
    obtain ⟨η, hη⟩ := exists_sign_mul_eq (fun t => s (m.symm t)) fun t (c : Fin P.numCrossings)
        e e' hc h h' => by
      obtain ⟨u, hu, rfl⟩ : ∃ u : Fin P.numCrossings → Fin 2, u c = 0 ∧ m (update u c 1) = t := by
        obtain ⟨v, rfl⟩ := m.surjective t
        refine ⟨update v c 0, update_self .., congrArg m ?_⟩
        rw [update_idem, update_eq_self_iff, Fin.eq_one_of_ne_zero _ (of_decide_eq_false hc)]
      have h3 : update (m (update u c 1)) c true = m u := (mirrorState_eq_update hu rfl).2.symm
      rw [h3] at h' ⊢
      rw [m.symm_apply_apply, m.symm_apply_apply]
      obtain ⟨z, hz⟩ := hB u c hu
      exact mul_eq_mul_of_edge hu rfl (hx _) (hx u) (hF u c hu) (hd u c hu)
        (fun h0 => not_isUnit_zero (hz 0 0 (by rw [h0, smul_zero]))) h h'
    exact ⟨η, fun v e e' h => by simpa using hη (m v) e e' h⟩
  obtain ⟨t, ht⟩ : ∃ t : ∀ v, P.mirror.Circle (mirrorState v) → ℤˣ,
      ∀ v e, t v (P.mirror.circleOf _ e) = s v e * η e :=
    ⟨fun v C => s v (surjInv (P.mirror.circleOf_surjective _) C) * η (surjInv _ C),
      fun v e => hη v _ e (surjInv_eq ..)⟩
  let ψ v := (signEquiv (t v)).trans (φ v)
  have hψ (v e a) : x v e (ψ v a) = (η e : ℤ) • ψ v (circleMap v (P.mirror.circleOf _ e) a) := by
    have h1 : x v e (ψ v a) = (s v e : ℤ) • φ v (circleMap v (P.mirror.circleOf _ e)
      (signEquiv (t v) a)) := hx ..
    rw [h1, circleMap_signEquiv, ht, map_zsmul, smul_smul, Units.val_mul, ← mul_assoc,
      Int.units_coe_mul_self, one_mul]
    rfl
  have hψ' (v) : ψ v (topLabel v) = φ v (topLabel v) := congrArg (φ v) signEquiv_topLabel
  refine ⟨ψ, hψ', fun v e => ⟨η e, hψ v e⟩, fun u i hi => ?_⟩
  refine exists_eq_smul_edgeMap_of_isUnit hi rfl (F _ u) (ψ _) (ψ u) (fun e a => ?_)
    (fun l hl => ?_) (hB u i hi)
  · refine (ψ u).injective ((η e).isUnit.smul_left_cancel.1 ?_)
    rw [AddEquiv.apply_symm_apply, ← hψ, AddEquiv.apply_symm_apply, ← map_zsmul, ← hψ, hF u i hi]
  · rw [hψ'] at hl
    refine hd u i hi l fun h2 => hl ?_
    have h3 (y) : (ψ u).symm y l = (∏ C, if l C then t u C else 1)⁻¹ • (φ u).symm y l := rfl
    rw [h3, h2, smul_zero]

/-- A map onto a free group that vanishes on the multiples of the variable of one circle is the
restriction to the labellings with the label `1` on this circle, if the ranks fit. -/
theorem exists_eq_restrict {C A A' : Type*} [Fintype C] [DecidableEq C] [AddCommGroup A]
    [AddCommGroup A'] (ψ : ((C → Bool) → ℤ) ≃+ A) (k : C) (μ : A →+ A') (hμ : Surjective μ)
    (h0 : ∀ l : C → Bool, l k = true → μ (ψ (Pi.single l 1)) = 0)
    (φ : ({l : C → Bool // l k = false} → ℤ) ≃+ A') :
    ∃ φ' : ({l : C → Bool // l k = false} → ℤ) ≃+ A', ∀ a, μ (ψ a) = φ' fun l => a l.1 := by
  let g := (μ.comp ψ.toAddMonoidHom).comp
    (ExtendByZero.hom ℤ (Subtype.val : {l : C → Bool // l k = false} → C → Bool))
  have hg (a : (C → Bool) → ℤ) : μ (ψ a) = g fun l => a l.1 := by
    have h1 (b : (C → Bool) → ℤ) : μ (ψ b) = ∑ l, b l • μ (ψ (Pi.single l 1)) := by
      conv_lhs => rw [← Finset.univ_sum_single b, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← map_zsmul, ← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
    show _ = μ (ψ (extend Subtype.val (fun l => a l.1) 0))
    rw [h1, h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases hl : l k with _ | _
    · exact congrArg (· • μ (ψ (Pi.single l 1))) (Subtype.val_injective.extend_apply
        (fun l : {l : C → Bool // l k = false} => a l.1) 0 ⟨l, hl⟩).symm
    · rw [h0 l hl, smul_zero, smul_zero]
  have hgs : Surjective g := fun y => by
    obtain ⟨x, rfl⟩ := hμ y
    exact ⟨_, (hg (ψ.symm x)).symm.trans (by rw [ψ.apply_symm_apply])⟩
  have hgi : Injective (φ.symm.toAddMonoidHom.comp g).toIntLinearMap :=
    IsNoetherian.injective_of_surjective_endomorphism _ (φ.symm.surjective.comp hgs)
  exact ⟨.ofBijective g ⟨Injective.of_comp hgi, hgs⟩, hg⟩

end FurtherProofs.SingularCube
