/-
The stabiliser of the surface word acts on the lattice by all isometries.
-/
import Canon.Lemmas.StableMappingClass.Torelli.LevelHomology

/-!
# The symplectic group from the stabiliser of the surface word

The automorphisms of the free group that fix the surface word of genus `g` act on `ℤ ^ 2g` by
isometries of the standard symplectic form, and every isometry is such an action.

The proof is by induction on the genus.  An isometry that fixes the first class `topA` of the last
handle is a translation followed by an isometry of the lower handles; the translations come from
twists of the last handle and from its pushes along primitive classes below.  The half turn of the
last handle then makes the action transitive on primitive classes, as any two of them are joined
by classes with products `1` or `-1`.

## Main results

* `FurtherProofs.UpsilonSplit.exists_wordAction_eq`: every isometry is induced.
-/

open Surface.Johnson (wordStabilizer Homology form)
open StableMappingClass.Torelli StableMappingClass.Unimodular

namespace FurtherProofs.UpsilonSplit

variable {n : ℕ}

/-- The normal form of a composite. -/
theorem hasNormalForm_mul {A A' : Homology (n + 1) ≃ₗ[ℤ] Homology (n + 1)} {r r' : Homology n}
    {m m' : ℤ} {C C' : Homology n ≃ₗ[ℤ] Homology n} (hC : C ∈ isometries (form (g := n)))
    (h : HasNormalForm A r m C) (h' : HasNormalForm A' r' m' C') :
    HasNormalForm (A * A') (r + C r') (m + m' + form (C r') r) (C * C') where
  apply_topA := by rw [LinearEquiv.mul_apply, h'.apply_topA, h.apply_topA]
  apply_topB := by
    rw [LinearEquiv.mul_apply, h'.apply_topB, map_add, map_add, map_zsmul, h.apply_topA,
      h.apply_topB, h.apply_lower, map_add]
    module
  apply_lower v := by
    rw [LinearEquiv.mul_apply, h'.apply_lower, map_add, map_zsmul, h.apply_topA, h.apply_lower,
      LinearEquiv.mul_apply, map_add, hC]
    module

/-- What the induction knows about the lower handles: every isometry is induced and the action is
transitive on primitive classes. -/
structure IsFull (n : ℕ) : Prop where
  /-- Every isometry is induced. -/
  surjective : ∀ A ∈ isometries (form (g := n)), ∃ φ, wordAction n φ = A
  /-- The action is transitive on primitive classes. -/
  transitive : ∀ m, n = m + 1 → ∀ x : Homology (m + 1), IsPrimitive form x →
    ∃ φ : wordStabilizer (m + 1), wordAction (m + 1) φ (topA m) = x

/-- The action is by isometries. -/
theorem wordAction_mem_isometries (φ : wordStabilizer n) :
    wordAction n φ ∈ isometries (form (g := n)) :=
  homAction_mem_isometries φ.2

/-- The two top classes, in the other order, have product `1`. -/
theorem form_topB_topA (n : ℕ) : form (topB n) (topA n) = 1 := by
  rw [(isLattice_form (n + 1)).swap, form_topA_topB, neg_neg]

/-- An action that fixes the first top class may be corrected below to a translation. -/
theorem exists_translation_of_apply (H : IsFull n) {φ : wordStabilizer (n + 1)} {r : Homology n}
    {m : ℤ} (ha : wordAction (n + 1) φ (topA n) = topA n)
    (hb : wordAction (n + 1) φ (topB n) = topB n + m • topA n + inclVec (lower n) r) :
    ∃ ψ, HasNormalForm (wordAction (n + 1) ψ) r m 1 := by
  obtain ⟨r', m', C, hC, h⟩ := exists_normalForm (wordAction_mem_isometries φ) ha
  have e := h.apply_topB.symm.trans hb
  rw [add_assoc, add_assoc, add_right_inj] at e
  obtain rfl : m' = m := by
    have := congrArg (form (topB n)) e
    simpa only [map_add, map_zsmul, smul_eq_mul, form_topB_topA, mul_one, add_zero,
      (form_top_inclVec _).2] using this
  obtain rfl : r' = r := inclVec_injective (lower n) (add_right_injective _ e)
  obtain ⟨γ, hγ⟩ := H.surjective C⁻¹ (inv_mem hC)
  refine ⟨φ * wordExt n γ, ?_⟩
  have h' := hasNormalForm_mul hC h (homAction_wordExt γ)
  rw [← wordAction_apply, ← wordAction_apply, hγ, ← map_mul] at h'
  simpa using h'

/-- **The translations are induced.** -/
theorem exists_translation (H : IsFull n) (r : Homology n) (m : ℤ) :
    ∃ ψ, HasNormalForm (wordAction (n + 1) ψ) r m 1 := by
  -- the multiples of the first top class, from twists of the last handle
  have zero : ∀ m : ℤ, ∃ ψ, HasNormalForm (wordAction (n + 1) ψ) 0 m 1 := by
    intro m
    obtain ⟨ha, hb⟩ := homAction_levelA_top (n := n)
    rw [← wordAction_apply] at ha hb
    set A := wordAction (n + 1) (levelA (n + 1) n) with hA
    have ha' : A⁻¹ (topA n) = topA n := (LinearEquiv.symm_apply_eq _).2 ha.symm
    have hb' : A⁻¹ (topB n) = topB n + topA n :=
      (LinearEquiv.symm_apply_eq _).2 (by rw [map_add, ha, hb, sub_add_cancel])
    have key : ∀ z : ℤ, (A ^ z) (topA n) = topA n ∧ (A ^ z) (topB n) = topB n - z • topA n := by
      intro z
      induction z using Int.induction_on with
      | zero => simp
      | succ z ih =>
        rw [zpow_add_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha, hb, map_sub, ih.1, ih.2]
        exact ⟨rfl, by module⟩
      | pred z ih =>
        rw [zpow_sub_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha', hb', map_add, ih.1,
          ih.2]
        exact ⟨rfl, by module⟩
    refine exists_translation_of_apply H (φ := levelA (n + 1) n ^ (-m)) ?_ ?_
    · rw [map_zpow]
      exact (key _).1
    · rw [map_zpow, map_zero, add_zero]
      exact (key _).2.trans (by module)
  have add : ∀ {r r' : Homology n}, (∀ m : ℤ, ∃ ψ, HasNormalForm (wordAction (n + 1) ψ) r m 1) →
      (∀ m : ℤ, ∃ ψ, HasNormalForm (wordAction (n + 1) ψ) r' m 1) →
      ∀ m : ℤ, ∃ ψ, HasNormalForm (wordAction (n + 1) ψ) (r + r') m 1 := by
    intro r r' h h' m
    obtain ⟨φ, hφ⟩ := h (m - form r' r)
    obtain ⟨ψ, hψ⟩ := h' 0
    exact ⟨φ * ψ, by simpa using hasNormalForm_mul (one_mem _) hφ hψ⟩
  -- the primitive classes below, from the push
  have prim : ∀ u : Homology n, IsPrimitive form u →
      ∀ m : ℤ, ∃ ψ, HasNormalForm (wordAction (n + 1) ψ) u m 1 := by
    intro u hu m
    obtain _ | k := n
    · obtain ⟨w, hw⟩ := hu
      rw [Subsingleton.elim u 0] at hw
      simp at hw
    obtain ⟨γ, hγ⟩ := H.transitive k rfl u hu
    obtain ⟨ψ, hψ⟩ := zero m
    obtain ⟨hpA, hpB⟩ := homAction_push_top (m := k)
    obtain ⟨hgA, hgB⟩ := homAction_wordExt_top γ
    rw [← wordAction_apply] at hpA hpB hgA hgB
    have hgA' : (wordAction (k + 2) (wordExt (k + 1) γ))⁻¹ (topA (k + 1)) = topA (k + 1) :=
      (LinearEquiv.symm_apply_eq _).2 hgA.symm
    have hgB' : (wordAction (k + 2) (wordExt (k + 1) γ))⁻¹ (topB (k + 1)) = topB (k + 1) :=
      (LinearEquiv.symm_apply_eq _).2 hgB.symm
    obtain ⟨φ, hφ⟩ := exists_translation_of_apply H (r := u) (m := 0)
      (φ := wordExt (k + 1) γ * push (k + 2) k * (wordExt (k + 1) γ)⁻¹)
      (by rw [map_mul, map_mul, map_inv, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hgA', hpA,
        hgA])
      (by rw [map_mul, map_mul, map_inv, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hgB', hpB,
        map_add, hgB, wordAction_apply, homAction_wordExt_lower, ← wordAction_apply, hγ, zero_smul,
        add_zero])
    exact ⟨φ * ψ, by simpa using hasNormalForm_mul (one_mem _) hφ hψ⟩
  suffices h : ∀ m : ℤ, ∃ ψ, HasNormalForm (wordAction (n + 1) ψ) r m 1 from h m
  clear m
  induction r using Finsupp.induction_linear with
  | zero => exact zero
  | add r r' h h' => exact add h h'
  | single p k =>
    have hp : IsPrimitive form (Finsupp.single p (1 : ℤ)) := by
      rcases p with i | i
      · exact ⟨-Finsupp.single (Sum.inr i) 1, by rw [map_neg, form_single_inr]; simp⟩
      · exact ⟨Finsupp.single (Sum.inl i) 1, by rw [form_single_inl]; simp⟩
    have hs : Finsupp.single p k = k • Finsupp.single p (1 : ℤ) := by simp
    rw [hs]
    induction k using Int.induction_on with
    | zero => simpa using zero
    | succ k ih =>
      rw [add_smul, one_smul]
      exact add (ih (by simp)) (prim _ hp)
    | pred k ih =>
      rw [sub_smul, one_smul, sub_eq_add_neg]
      exact add (ih (by simp)) (prim _ hp.neg)

/-- An isometry that fixes the first top class is induced. -/
theorem exists_wordAction_eq_of_apply_topA (H : IsFull n)
    {A : Homology (n + 1) ≃ₗ[ℤ] Homology (n + 1)} (hA : A ∈ isometries (form (g := n + 1)))
    (ha : A (topA n) = topA n) : ∃ φ, wordAction (n + 1) φ = A := by
  obtain ⟨r, m, C, hC, h⟩ := exists_normalForm hA ha
  obtain ⟨ψ, hψ⟩ := exists_translation H r m
  obtain ⟨γ, hγ⟩ := H.surjective C hC
  refine ⟨ψ * wordExt n γ, normalForm_eq (r := r) (m := m) (C := C) ?_ h⟩
  have h' := hasNormalForm_mul (one_mem _) hψ (homAction_wordExt γ)
  rw [← wordAction_apply, ← wordAction_apply, hγ, ← map_mul] at h'
  simpa using h'

/-- The action is transitive on primitive classes. -/
theorem exists_wordAction_topA_eq (H : IsFull n) {x : Homology (n + 1)}
    (hx : IsPrimitive form x) :
    ∃ φ : wordStabilizer (n + 1), wordAction (n + 1) φ (topA n) = x := by
  have h := isLattice_form (n + 1)
  induction reachable_form (Nat.succ_pos n) (x := topA n)
    ⟨-topB n, by rw [map_neg, form_topA_topB, neg_neg]⟩ hx with
  | refl => exact ⟨1, by simp⟩
  | @tail y z _ hyz ih =>
    obtain ⟨φ, rfl⟩ := ih hyz.isPrimitive
    set w := (wordAction (n + 1) φ).symm z with hw
    have hz : wordAction (n + 1) φ w = z := LinearEquiv.apply_symm_apply _ z
    have hadj : Adj form (topA n) w := by
      rw [Adj, ← wordAction_mem_isometries φ, hz]
      exact hyz
    -- `w` is the image of the second top class up to sign
    set e := form (topA n) w with he
    have he1 : e * e = 1 := hadj.mul_self
    obtain ⟨r, hr⟩ := exists_inclVec_eq
      (v := -(e • w) - topB n - form (topB n) (-(e • w)) • topA n)
      (by simp only [map_sub, map_neg, map_zsmul, smul_eq_mul, h.alt, form_topA_topB, ← he]
          linarith)
      (by simp only [map_sub, map_zsmul, smul_eq_mul, h.alt, form_topB_topA]; ring)
    obtain ⟨B, hB, hBn⟩ := exists_isometry_normalForm r (form (topB n) (-(e • w)))
      (one_mem (isometries (form (g := n))))
    obtain ⟨ψ, rfl⟩ := exists_wordAction_eq_of_apply_topA H hB hBn.apply_topA
    have hψ : wordAction (n + 1) ψ (topB n) = -(e • w) := by
      rw [hBn.apply_topB, hr]
      abel
    obtain ⟨hsA, hsB⟩ := homAction_halfTurn_inv_top (n := n)
    rw [← wordAction_apply] at hsA hsB
    rcases hadj with h1 | h1
    · refine ⟨φ * ψ * (halfTurn (n + 1) n)⁻¹, ?_⟩
      rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hsA, map_neg, hψ, he, h1,
        one_smul, neg_neg, hz]
    · refine ⟨φ * ψ * halfTurn (n + 1) n, ?_⟩
      have hs : wordAction (n + 1) (halfTurn (n + 1) n) (topA n) = topB n := by
        rw [map_inv] at hsB
        exact ((LinearEquiv.symm_apply_eq _).1 hsB).symm
      rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hs, hψ, he, h1,
        neg_one_smul, neg_neg, hz]

/-- Both statements, by induction on the genus. -/
theorem isFull (g : ℕ) : IsFull g := by
  induction g with
  | zero =>
    exact ⟨fun A _ => ⟨1, LinearEquiv.ext fun x => Subsingleton.elim _ _⟩, fun m h => by omega⟩
  | succ n H =>
    refine ⟨fun A hA => ?_, fun m h x hx => ?_⟩
    · obtain ⟨φ, hφ⟩ := exists_wordAction_topA_eq H (x := A (topA n))
        ⟨A (-topB n), by rw [hA, map_neg, form_topA_topB, neg_neg]⟩
      obtain ⟨ψ, hψ⟩ := exists_wordAction_eq_of_apply_topA H
        (A := (wordAction (n + 1) φ)⁻¹ * A) (mul_mem (inv_mem (wordAction_mem_isometries φ)) hA)
        (by rw [LinearEquiv.mul_apply]; exact (LinearEquiv.symm_apply_eq _).2 hφ.symm)
      exact ⟨φ * ψ, by rw [map_mul, hψ, mul_inv_cancel_left]⟩
    · obtain rfl : n = m := by omega
      exact exists_wordAction_topA_eq H hx

/-- **Every isometry of the lattice is induced** by an automorphism that fixes the surface word. -/
theorem exists_wordAction_eq {g : ℕ} {A : Homology g ≃ₗ[ℤ] Homology g}
    (hA : A ∈ isometries (form (g := g))) : ∃ φ, wordAction g φ = A :=
  (isFull g).surjective A hA

end FurtherProofs.UpsilonSplit
