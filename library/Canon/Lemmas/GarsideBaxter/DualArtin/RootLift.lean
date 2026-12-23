import Canon.Lemmas.GarsideBaxter.DualArtin.Panel
import Canon.Lemmas.GarsideBaxter.DualArtin.SkewForm

/-!
# The lift of a root for an ordering

For a word `l` without repetition and a positive root `β` supported in it a half cone is
admissible when it is generic for `β` and contains the vectors supported in `l` with positive
skew product with `β`, and none with negative one. The lift `g` of `β` for `l` is the common
value of the lifts at all admissible half cones, when there is one.

* `GarsideBaxter.HalfCone.IsAdmissible`, `GarsideBaxter.exists_isAdmissible`.
* `GarsideBaxter.IsRootLift`, `GarsideBaxter.IsRootLift.unique`.
* `GarsideBaxter.IsRootLift.cons`: longer words.
* `GarsideBaxter.isRootLift_rotate`: moving the first letter to the end.
-/

namespace GarsideBaxter

open CoxeterMatrix

variable {B : Type*}

/-- The half cone of the vectors whose values under a list of functionals are lexicographically
not negative. -/
noncomputable def lexCone : List ((B → ℝ) →ₗ[ℝ] ℝ) → HalfCone B
  | [] => ⟨Set.univ, fun _ _ => trivial, fun h => absurd trivial h, fun _ _ => trivial⟩
  | φ :: L =>
    { carrier := {x | 0 < φ x ∨ φ x = 0 ∧ x ∈ lexCone L}
      add_mem' := fun {x y} hx hy => by
        rcases hx with hx | ⟨hx, hx'⟩ <;> rcases hy with hy | ⟨hy, hy'⟩
        · exact Or.inl (by rw [map_add]; linarith)
        · exact Or.inl (by rw [map_add, hy]; linarith)
        · exact Or.inl (by rw [map_add, hx]; linarith)
        · exact Or.inr ⟨by rw [map_add, hx, hy, add_zero], (lexCone L).add_mem hx' hy'⟩
      add_not_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, not_or, not_lt, not_and, map_add] at hx hy ⊢
        refine ⟨by linarith [hx.1, hy.1], fun h => (lexCone L).add_not_mem (hx.2 ?_) (hy.2 ?_)⟩ <;>
          linarith [hx.1, hy.1]
      smul_mem' := fun {a x} ha hx => by
        rcases hx with hx | ⟨hx, hx'⟩
        · exact Or.inl (by rw [map_smul]; positivity)
        · exact Or.inr ⟨by rw [map_smul, hx, smul_zero], (lexCone L).smul_mem ha hx'⟩ }

/-- Membership in a lexicographic half cone. -/
theorem mem_lexCone_cons {φ : (B → ℝ) →ₗ[ℝ] ℝ} {L : List ((B → ℝ) →ₗ[ℝ] ℝ)} {x : B → ℝ} :
    x ∈ lexCone (φ :: L) ↔ 0 < φ x ∨ φ x = 0 ∧ x ∈ lexCone L := Iff.rfl

/-- A vector or its negative is in a lexicographic half cone; both are exactly when all the
functionals vanish. -/
theorem lexCone_trichotomy (L : List ((B → ℝ) →ₗ[ℝ] ℝ)) (x : B → ℝ) :
    (x ∈ lexCone L ∨ -x ∈ lexCone L) ∧
      ((x ∈ lexCone L ∧ -x ∈ lexCone L) ↔ ∀ φ ∈ L, φ x = 0) := by
  induction L with
  | nil => exact ⟨Or.inl trivial, iff_of_true ⟨trivial, trivial⟩ (by simp)⟩
  | cons φ L ih =>
    simp only [mem_lexCone_cons, map_neg, neg_pos, neg_eq_zero, List.forall_mem_cons, ← ih.2]
    rcases lt_trichotomy (φ x) 0 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simpa [h] using ih.1
    · simp [h, h.ne', h.not_gt]

variable {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] {l : List B} {β : B → ℝ}

/-- A half cone is admissible for a root and a word when it is generic for the root and follows
the sign of the skew form against it, on the vectors supported in the word. -/
structure HalfCone.IsAdmissible (M : CoxeterMatrix B) (l : List B) (P : HalfCone B)
    (β : B → ℝ) : Prop extends P.IsGeneric M β where
  /-- Vectors with positive skew product belong. -/
  mem_of_pos : ∀ γ, IsSupported l γ → 0 < skewForm M l γ β → γ ∈ P
  /-- Vectors with negative skew product do not belong. -/
  not_mem_of_neg : ∀ γ, IsSupported l γ → skewForm M l γ β < 0 → γ ∉ P

/-- Every root has an admissible half cone. -/
theorem exists_isAdmissible (l : List B) (hβ : IsRoot M β) :
    ∃ P : HalfCone B, P.IsAdmissible M l β := by
  obtain ⟨r, hr⟩ : ∃ r, β r ≠ 0 := by
    by_contra h
    push Not at h
    exact hβ.ne_zero (funext h)
  set L : List ((B → ℝ) →ₗ[ℝ] ℝ) := (skewForm M l).flip β ::
    (Finset.univ : Finset B).toList.map fun b =>
      β r • LinearMap.proj b - β b • LinearMap.proj r with hL
  have hzero : ∀ φ ∈ L, φ β = 0 := by
    simp only [hL, List.forall_mem_cons, List.forall_mem_map, LinearMap.BilinForm.flip_apply]
    refine ⟨?_, fun b _ => by simp [mul_comm]⟩
    linarith [skewForm_flip M l β β]
  refine ⟨lexCone L, ⟨((lexCone_trichotomy L β).2.2 hzero).1,
    ((lexCone_trichotomy L β).2.2 hzero).2, fun γ hγ h1 h2 => ?_⟩, fun γ _ h => Or.inl h,
    fun γ _ h hm => ?_⟩
  · refine ⟨fun hn hp => ?_, fun hp => (lexCone_trichotomy L γ).1.resolve_left hp⟩
    have hall := (lexCone_trichotomy L γ).2.1 ⟨hp, hn⟩
    have hg : γ = (γ r / β r) • β := funext fun b => by
      have := hall (β r • LinearMap.proj b - β b • LinearMap.proj r)
        (by simp only [hL, List.mem_cons, List.mem_map]
            exact Or.inr ⟨b, by simp, rfl⟩)
      simp at this
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linarith
    rcases hβ.eq_or_eq_neg_of_smul hγ hg with e | e
    · exact h1 e
    · exact h2 e
  · rcases hm with hm | ⟨hm, -⟩
    · exact absurd h (not_lt.2 (le_of_lt hm))
    · exact absurd hm h.ne

variable (M)

/-- `g` is the lift of the root `β` for the word `l`: the lift at every admissible half cone. -/
def IsRootLift (l : List B) (β : B → ℝ) (g : M.BraidGroup) : Prop :=
  ∀ P : HalfCone B, P.IsAdmissible M l β → rootLift M P β = g

/-- The lift of a basis vector is the generator. -/
theorem isRootLift_single (l : List B) (s : B) :
    IsRootLift M l (Pi.single s 1) (M.braidGenerator s) :=
  fun _ hP => rootLift_single hP.toIsGeneric

variable {M}

/-- A root has at most one lift. -/
theorem IsRootLift.unique (hβ : IsRoot M β) {g g' : M.BraidGroup}
    (h : IsRootLift M l β g) (h' : IsRootLift M l β g') : g = g' := by
  obtain ⟨P, hP⟩ := exists_isAdmissible l hβ
  exact (h P hP).symm.trans (h' P hP)

/-- A root keeps its lift when a letter is put in front. -/
theorem IsRootLift.cons {s : B} (hs : s ∉ l) (hβ : IsSupported l β) {g : M.BraidGroup}
    (h : IsRootLift M l β g) : IsRootLift M (s :: l) β g := by
  refine fun P hP => h P ⟨hP.toIsGeneric, fun γ hγ hpos => ?_, fun γ hγ hneg => ?_⟩
  · refine hP.mem_of_pos γ (hγ.mono (List.subset_cons_self _ _)) ?_
    simpa [skewForm_cons, hγ s hs, hβ s hs] using hpos
  · refine hP.not_mem_of_neg γ (hγ.mono (List.subset_cons_self _ _)) ?_
    simpa [skewForm_cons, hγ s hs, hβ s hs] using hneg

/-- The signed lift of `t q` commutes with what commutes with the generator of `t` and with the
signed lifts of `q`. -/
theorem commute_signedLift_simple_mul {x : M.BraidGroup} {t : B} {q : M.Group}
    (ht : Commute x (M.braidGenerator t)) (hq : ∀ P, Commute x (signedLift M P q))
    (P : HalfCone B) : Commute x (signedLift M P (M.simple t * q)) := by
  have hgen : ∀ Q, Commute x (signedGenerator M Q t) := fun Q => by
    unfold signedGenerator
    split_ifs
    · exact ht
    · exact ht.inv_right
  by_cases hd : M.toCoxeterSystem.IsLeftDescent q t
  · have hn : ¬M.toCoxeterSystem.IsLeftDescent (M.simple t * q) t := by
      simpa using M.toCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.1 hd
    have hinv : M.simple t * M.simple t = 1 := by
      simpa using M.toCoxeterSystem.simple_mul_simple_self t
    have := signedLift_simple_mul_of_not_isLeftDescent (moveCone M (M.simple t) P) hn
    rw [← mul_assoc, hinv, one_mul, ← moveCone_mul, hinv, moveCone_one] at this
    rw [eq_inv_mul_of_mul_eq this.symm]
    exact (hgen _).inv_right.mul_right (hq _)
  · rw [signedLift_simple_mul_of_not_isLeftDescent P hd]
    exact (hgen _).mul_right (hq _)

/-- A positive root supported on letters whose generators commute with an element has a panel in
these letters at which the lifts commute with it. -/
theorem exists_panel_commute {T : Set B} {x : M.BraidGroup}
    (hx : ∀ t ∈ T, Commute x (M.braidGenerator t)) {w : M.Group} {a : B} {β : B → ℝ}
    (hw : M.titsRepresentation w (Pi.single a 1) = β) (hβ0 : 0 ≤ β)
    (hsupp : ∀ b ∉ T, β b = 0) :
    ∃ (q : M.Group) (b : B), b ∈ T ∧ M.titsRepresentation q (Pi.single b 1) = β ∧
      ∀ P, Commute x (signedLift M P q) := by
  induction hn : M.toCoxeterSystem.length w using Nat.strong_induction_on generalizing w β with
  | _ n ih =>
    by_cases hsimple : ∃ t ∈ T, β = Pi.single t 1
    · obtain ⟨t, ht, rfl⟩ := hsimple
      exact ⟨1, t, ht, by simp, fun P => by simp⟩
    push Not at hsimple
    have hβ : IsRoot M β := ⟨w, a, hw⟩
    by_cases hd : ∃ t ∈ T, M.toCoxeterSystem.IsLeftDescent w t
    · obtain ⟨t, ht, hdt⟩ := hd
      have hlt : M.toCoxeterSystem.length (M.simple t * w) < n := by
        rw [← hn, ← M.toCoxeterSystem_simple]; exact hdt
      obtain ⟨q, b, hb, hq, hcomm⟩ := ih _ hlt (w := M.simple t * w)
        (β := M.titsRepresentation (M.simple t) β)
        (by rw [map_mul, Module.End.mul_apply, hw]) (hβ.nonneg_simple_apply hβ0 (hsimple t ht))
        (fun b hb => by
          rw [titsRepresentation_simple_apply_of_ne M (r := b) (fun e => hb (by rwa [e])),
            hsupp b hb]) rfl
      refine ⟨M.simple t * q, b, hb, ?_, commute_signedLift_simple_mul (hx t ht) hcomm⟩
      rw [map_mul, Module.End.mul_apply, hq, ← Module.End.mul_apply, ← map_mul,
        ← M.toCoxeterSystem_simple, M.toCoxeterSystem.simple_mul_simple_self, map_one,
        Module.End.one_apply]
    · push Not at hd
      exfalso
      have hsum : ∑ t, β t • M.titsRepresentation w⁻¹ (Pi.single t 1) = Pi.single a 1 := by
        rw [← M.titsRepresentation.inv_self_apply w (Pi.single a 1 : B → ℝ), hw]
        conv_rhs => rw [pi_eq_sum_univ' β, map_sum]
        simp [map_smul]
      have hterm : ∀ t, 0 ≤ β t • M.titsRepresentation w⁻¹ (Pi.single t 1) := fun t => by
        by_cases ht : t ∈ T
        · exact smul_nonneg (hβ0 t) (M.root_nonneg w t (hd t ht))
        · simp [hsupp t ht]
      obtain ⟨t, ht⟩ : ∃ t, β t ≠ 0 := by
        by_contra h
        push Not at h
        exact hβ.ne_zero (funext h)
      have htT : t ∈ T := by_contra fun h => ht (hsupp t h)
      have hv : M.titsRepresentation w⁻¹ (Pi.single t 1) =
          M.titsRepresentation w⁻¹ (Pi.single t 1) a • Pi.single a 1 := funext fun r => by
        by_cases hr : r = a
        · subst hr; simp
        have hle : β t • M.titsRepresentation w⁻¹ (Pi.single t 1) ≤ Pi.single a 1 :=
          hsum ▸ Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ t)
        have h1 := hle r
        have h2 := M.root_nonneg w t (hd t htT) r
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hr, Pi.zero_apply] at h1 h2 ⊢
        rw [mul_zero]
        exact le_antisymm
          (nonpos_of_mul_nonpos_right h1 ((hβ0 t).lt_of_ne (Ne.symm ht))) h2
      have hta : M.titsRepresentation w⁻¹ (Pi.single t 1) = Pi.single a 1 :=
        ((isRoot_single M a).eq_or_eq_neg_of_smul ((isRoot_single M t).apply _)
          hv).resolve_right fun e => by
            have := M.root_nonneg w t (hd t htT) a
            simp [CoxeterMatrix.root, e] at this
            linarith
      exact hsimple t htT (by rw [← hw, ← hta, Representation.self_inv_apply])

/-- **Rotation**: moving the first letter `s` to the end of the word transports the lifts by the
generator of `s`. -/
theorem isRootLift_rotate {s : B} {r : List B} (hl : (s :: r).Nodup) (hβ : IsRoot M β)
    (hβ0 : 0 ≤ β) (hsupp : IsSupported (s :: r) β) (hne : β ≠ Pi.single s 1)
    {g : M.BraidGroup} :
    IsRootLift M (r ++ [s]) (M.titsRepresentation (M.simple s) β) g ↔
      IsRootLift M (s :: r) β (M.braidGenerator s * g * (M.braidGenerator s)⁻¹) := by
  have hsr : s ∉ r := (List.nodup_cons.1 hl).1
  have hinv : (M.simple s)⁻¹ = M.simple s := by simpa using M.toCoxeterSystem.inv_simple s
  have hsq : M.simple s * M.simple s = 1 := by
    simpa using M.toCoxeterSystem.simple_mul_simple_self s
  have hiff : ∀ x : B → ℝ, IsSupported (r ++ [s]) x ↔ IsSupported (s :: r) x :=
    isSupported_congr fun b => by simp [or_comm]
  set β' := M.titsRepresentation (M.simple s) β
  have hβ'β : M.titsRepresentation (M.simple s) β' = β := by
    simp only [β', ← Module.End.mul_apply, ← map_mul, hsq, map_one, Module.End.one_apply]
  have hmove : ∀ P : HalfCone B, P.IsAdmissible M (s :: r) β →
      (moveCone M (M.simple s) P).IsAdmissible M (r ++ [s]) β' := fun P hP =>
    ⟨by simpa only [hinv] using hP.toIsGeneric.moveCone (M.simple s),
      fun γ hγ hpos => by
        rw [moveCone, HalfCone.mem_pullback]
        have hγ' := ((hiff γ).1 hγ).simple_apply M List.mem_cons_self
        refine hP.mem_of_pos _ hγ' ?_
        rw [← skewForm_rotate M hl hγ' hsupp]
        simpa only [← Module.End.mul_apply, ← map_mul, hsq, map_one, Module.End.one_apply] using
          hpos,
      fun γ hγ hneg => by
        rw [moveCone, HalfCone.mem_pullback]
        have hγ' := ((hiff γ).1 hγ).simple_apply M List.mem_cons_self
        refine hP.not_mem_of_neg _ hγ' ?_
        rw [← skewForm_rotate M hl hγ' hsupp]
        simpa only [← Module.End.mul_apply, ← map_mul, hsq, map_one, Module.End.one_apply] using
          hneg⟩
  have hmove' : ∀ P : HalfCone B, P.IsAdmissible M (r ++ [s]) β' →
      (moveCone M (M.simple s) P).IsAdmissible M (s :: r) β := fun P hP =>
    ⟨by simpa only [hinv, hβ'β] using hP.toIsGeneric.moveCone (M.simple s),
      fun γ hγ hpos => by
        rw [moveCone, HalfCone.mem_pullback]
        refine hP.mem_of_pos _ ((hiff _).2 (hγ.simple_apply M List.mem_cons_self)) ?_
        rwa [skewForm_rotate M hl hγ hsupp],
      fun γ hγ hneg => by
        rw [moveCone, HalfCone.mem_pullback]
        refine hP.not_mem_of_neg _ ((hiff _).2 (hγ.simple_apply M List.mem_cons_self)) ?_
        rwa [skewForm_rotate M hl hγ hsupp]⟩
  have hssupp : IsSupported (s :: r) (Pi.single s 1 : B → ℝ) := fun b hb =>
    Pi.single_eq_of_ne (ne_of_mem_of_not_mem List.mem_cons_self hb).symm _
  have hz : ∀ b ∈ r, (Pi.single s 1 : B → ℝ) b = 0 := fun b hb =>
    Pi.single_eq_of_ne (ne_of_mem_of_not_mem hb hsr) _
  have hskew : skewForm M (s :: r) (Pi.single s 1) β = -rowForm M r s β := by
    rw [skewForm_cons, skewForm_congr M (x' := 0) hz (fun _ _ => rfl),
      rowForm_congr M s (x' := 0) hz]
    simp
  have hrow : ∀ L : List B, s ∉ L → rowForm M L s β ≤ 0 ∧
      (rowForm M L s β = 0 → ∀ j ∈ L, M.geometricCartanMatrix s j * β j = 0) := fun L hL => by
    induction L with
    | nil => simp
    | cons j L ih =>
      obtain ⟨hsj, hsL⟩ := not_or.1 fun h => hL (List.mem_cons.2 h)
      obtain ⟨h1, h2⟩ := ih hsL
      have hj : M.geometricCartanMatrix s j * β j ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (geometricCartanMatrix_nonpos M hsj) (hβ0 j)
      refine ⟨by rw [rowForm_cons]; linarith, fun h0 => ?_⟩
      rw [rowForm_cons] at h0
      exact List.forall_mem_cons.2 ⟨by linarith, h2 (by linarith)⟩
  have hcase : ∀ P : HalfCone B, P.IsAdmissible M (s :: r) β →
      (rootLift M P β = M.braidGenerator s * rootLift M (moveCone M (M.simple s) P) β' *
          (M.braidGenerator s)⁻¹) ∨
      (rootLift M (moveCone M (M.simple s) P) β' = rootLift M P β ∧
        Commute (M.braidGenerator s) (rootLift M P β)) := fun P hP => by
    have hstep := rootLift_simple_apply hP.toIsGeneric hβ hβ0 hne
    by_cases hs : Pi.single s 1 ∈ P
    · exact Or.inl (by rw [hstep, signedGenerator, if_pos hs])
    refine Or.inr ?_
    have h0 : rowForm M r s β = 0 := by
      refine le_antisymm (hrow r hsr).1 (not_lt.1 fun hlt => hs ?_)
      exact hP.mem_of_pos _ hssupp (by rw [hskew]; linarith)
    have hterm := (hrow r hsr).2 h0
    have hβs : β s = 0 := by
      have h := hβ.nonneg_simple_apply hβ0 hne s
      rw [titsRepresentation_simple_apply_self M hl hsupp, h0, Pi.zero_apply] at h
      exact le_antisymm (by linarith) (hβ0 s)
    obtain ⟨w, a, hw⟩ := hβ
    obtain ⟨q, b, hb, hq, hcomm⟩ := exists_panel_commute (M := M)
      (T := {j | M.geometricCartanMatrix s j = 0}) (x := M.braidGenerator s)
      (fun t ht => by
        have h2 := eq_two_of_geometricCartanMatrix_eq_zero M ht
        have := M.braidGenerator_braidWord s t
        simpa [CoxeterSystem.braidWord, h2, M.symmetric t s, CoxeterSystem.alternatingWord,
          Commute, SemiconjBy, eq_comm] using this)
      hw hβ0 (fun j hj => by
        by_cases hjs : j = s
        · exact hjs ▸ hβs
        by_cases hjr : j ∈ r
        · exact (mul_eq_zero.1 (hterm j hjr)).resolve_left hj
        · exact hsupp j (by simp [hjs, hjr]))
    have hc : Commute (M.braidGenerator s) (rootLift M P β) := by
      rw [rootLift_eq hP.toIsGeneric hβ0 hq, panelLift]
      refine ((hcomm P).mul_right ?_).mul_right (hcomm P).inv_right
      have h2 := eq_two_of_geometricCartanMatrix_eq_zero M hb
      have := M.braidGenerator_braidWord s b
      simpa [CoxeterSystem.braidWord, h2, M.symmetric b s, CoxeterSystem.alternatingWord,
        Commute, SemiconjBy, eq_comm] using this
    refine ⟨?_, hc⟩
    rw [signedGenerator, if_neg hs, inv_inv] at hstep
    calc rootLift M (moveCone M (M.simple s) P) β' =
          M.braidGenerator s * rootLift M P β * (M.braidGenerator s)⁻¹ := by
            rw [hstep]; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]; rfl
      _ = rootLift M P β := by rw [hc.eq, mul_inv_cancel_right]
  constructor
  · intro h P hP
    have hg := h _ (hmove P hP)
    rcases hcase P hP with e | ⟨e, hc⟩
    · rw [e, hg]
    · rw [← hg, e, hc.eq, mul_inv_cancel_right]
  · intro h P hP
    have hP' := hmove' P hP
    have hg := h _ hP'
    have hback : moveCone M (M.simple s) (moveCone M (M.simple s) P) = P := by
      rw [← moveCone_mul, hsq, moveCone_one]
    rcases hcase _ hP' with e | ⟨e, hc⟩ <;> rw [hback] at e
    · simpa using e.symm.trans hg
    · rw [e, ← mul_right_inj (M.braidGenerator s), ← mul_left_inj (M.braidGenerator s)⁻¹,
        ← hg, hc.eq, mul_inv_cancel_right]

end GarsideBaxter
