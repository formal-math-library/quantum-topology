/-
The sections of the forgetful maps of the Deligne–Mumford spaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DiagonalSection
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingLaws

/-!
# Gluing a three-pointed sphere to a marked point

Gluing a sphere with three marked points to the `i`-th marked point of a stable curve, where one
of the two free points takes the label `i` and the other one the new last label, gives one
continuous map.  It relabels the curve, glues the sphere to its last point and relabels again.

## Main results

* `FurtherTheory.DeligneMumford.existsUnique_pointSection`.
* `FurtherTheory.DeligneMumford.mk_eq_of_isGluing_section`.
-/

open Function Set StableMappingClass.Moduli

noncomputable section

namespace FurtherTheory.DeligneMumford

open StableNodalCurve (Moduli)

variable {g n : ℕ}

/-- The labels after gluing a three-pointed sphere to the point with label `i`. -/
abbrev sectionLeg (i : Fin n) : Fin (n + 1) → Σ b : Bool, Fin (cond b 3 n) :=
  Fin.snoc (fun j => if j = i then ⟨true, (0 : Fin 3)⟩ else ⟨false, j⟩) ⟨true, (1 : Fin 3)⟩

/-- The points of a curve and a three-pointed sphere form a gluing pattern. -/
theorem isGluingPattern_section (g : ℕ) (i : Fin n) :
    IsGluingPattern (fun b => cond b 0 g) (fun b => cond b 3 n) g (n + 1)
      {s(⟨false, i⟩, ⟨true, (2 : Fin 3)⟩)} (sectionLeg i) where
  nonempty := ⟨false⟩
  injective_leg j k h := by
    induction j using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => rfl
      | cast k =>
        simp only [sectionLeg, Fin.snoc_last, Fin.snoc_castSucc] at h
        split_ifs at h with hk
        · exact absurd (eq_of_heq (Sigma.mk.inj_iff.1 h).2) (by decide : (1 : Fin 3) ≠ 0)
        · exact absurd (congrArg Sigma.fst h) (by simp)
    | cast j =>
      induction k using Fin.lastCases with
      | last =>
        simp only [sectionLeg, Fin.snoc_last, Fin.snoc_castSucc] at h
        split_ifs at h with hk
        · exact absurd (eq_of_heq (Sigma.mk.inj_iff.1 h).2) (by decide : (0 : Fin 3) ≠ 1)
        · exact absurd (congrArg Sigma.fst h) (by simp)
      | cast k =>
        simp only [sectionLeg, Fin.snoc_castSucc] at h
        split_ifs at h with hj hk hk
        · rw [hj, hk]
        · exact absurd (congrArg Sigma.fst h) (by simp)
        · exact absurd (congrArg Sigma.fst h) (by simp)
        · rw [eq_of_heq (Sigma.mk.inj_iff.1 h).2]
  not_isDiag := by
    rintro z rfl
    rw [Sym2.mk_isDiag_iff]
    exact fun h => Bool.false_ne_true (congrArg Sigma.fst h)
  disjoint := by
    rintro z rfl z' rfl _ _ _
    rfl
  leg_notMem j z hz := by
    rw [mem_singleton_iff] at hz
    subst hz
    rw [Sym2.mem_iff]
    induction j using Fin.lastCases with
    | last =>
      simp only [sectionLeg, Fin.snoc_last]
      rintro (h | h)
      · exact absurd (congrArg Sigma.fst h) (by simp)
      · exact (by decide : (1 : Fin 3) ≠ 2) (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    | cast j =>
      simp only [sectionLeg, Fin.snoc_castSucc]
      split_ifs with hj
      · rintro (h | h)
        · exact absurd (congrArg Sigma.fst h) (by simp)
        · exact (by decide : (0 : Fin 3) ≠ 2) (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      · rintro (h | h)
        · exact hj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        · exact absurd (congrArg Sigma.fst h) (by simp)
  covers := by
    rintro ⟨_ | _, a⟩
    · by_cases ha : a = i
      · subst ha
        exact Or.inr ⟨_, rfl, Sym2.mem_mk_left _ _⟩
      · exact Or.inl ⟨Fin.castSucc a, by simp only [sectionLeg, Fin.snoc_castSucc, if_neg ha]⟩
    · change Fin 3 at a
      fin_cases a
      · exact Or.inl ⟨Fin.castSucc i, by simp [sectionLeg]⟩
      · exact Or.inl ⟨Fin.last n, by simp [sectionLeg]⟩
      · exact Or.inr ⟨_, rfl, Sym2.mem_mk_right _ _⟩
  connected := by
    have h01 : Relation.EqvGen (fun a b => ∃ z ∈ ({s((⟨false, i⟩ : Σ b : Bool, Fin (cond b 3 n)),
        ⟨true, (2 : Fin 3)⟩)} : Set (Sym2 (Σ b : Bool, Fin (cond b 3 n)))),
        ∃ p ∈ z, ∃ q ∈ z, p.1 = a ∧ q.1 = b) false true :=
      .rel _ _ ⟨_, rfl, _, Sym2.mem_mk_left _ _, _, Sym2.mem_mk_right _ _, rfl, rfl⟩
    rintro (_ | _) (_ | _)
    exacts [.refl _, h01, h01.symm, .refl _]
  genus_eq := by simp

/-- **Gluing a three-pointed sphere to a point** is gluing it to the last one, up to labels. -/
theorem mk_eq_of_isGluing_section {m : ℕ} {i : Fin (m + 1)}
    {Cs : ∀ b : Bool, StableNodalCurve (cond b 0 g) (cond b 3 (m + 1))}
    {C : StableNodalCurve g (m + 2)}
    (hC : C.IsGluing Cs {s(⟨false, i⟩, ⟨true, (2 : Fin 3)⟩)} (sectionLeg i)) :
    relabelMap g (Equiv.swap i.castSucc (Fin.last m).castSucc)
      (glueSepMap (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl
        (relabelMap g (Equiv.swap i (Fin.last m)) (.mk (Cs false)), .mk (Cs true))) = .mk C := by
  have hpC := IsPresented.glueTwo (isPresented_self (Cs false)) (isPresented_self (Cs true)) hC
  obtain ⟨A, hA, pA⟩ := exists_presented_relabelMap (g := g) (n := m + 1)
    (isPresented_self (g := g) (n := m + 1) (Cs false)) (Equiv.swap i (Fin.last m))
  obtain ⟨S, hS, pS⟩ := exists_presented_glueSepMap (g₂ := 0) (n₂ := 2) pA
    (isPresented_self (Cs true)) (Nat.add_zero g) rfl
  obtain ⟨R, hR, pR⟩ := exists_presented_relabelMap pS
    (Equiv.swap i.castSucc (Fin.last m).castSucc)
  rw [hA, hS, hR]
  refine pR.mk_eq hpC ?_ fun j => ?_
  · simp
  · have key : ∀ k : Fin (m + 1), k ≠ Fin.last m → ∃ a : Fin m, a.castSucc = k ∧
        finSumFinEquiv.symm (Fin.cast (rfl : m + 2 = m + 2) k.castSucc) = Sum.inl a := by
      intro k hk
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 hk
      exact ⟨a, rfl, finSumFinEquiv_symm_apply_castAdd a⟩
    simp only [Equiv.symm_swap]
    generalize hl : sectionLeg i j = l
    induction j using Fin.lastCases with
    | last =>
      rw [sectionLeg, Fin.snoc_last] at hl
      subst hl
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne',
        show Fin.cast (rfl : m + 2 = m + 2) (Fin.last (m + 1)) = Fin.natAdd m (1 : Fin 2) from rfl,
        finSumFinEquiv_symm_apply_natAdd]
      rfl
    | cast k =>
      rw [sectionLeg, Fin.snoc_castSucc] at hl
      by_cases hki : k = i
      · subst hki
        rw [if_pos rfl] at hl
        subst hl
        rw [Equiv.swap_apply_left, show Fin.cast (rfl : m + 2 = m + 2) (Fin.last m).castSucc =
          Fin.natAdd m (0 : Fin 2) from rfl, finSumFinEquiv_symm_apply_natAdd]
        rfl
      rw [if_neg hki] at hl
      subst hl
      by_cases hkl : k = Fin.last m
      · subst hkl
        obtain ⟨a, ha, hf⟩ := key i (Ne.symm hki)
        rw [Equiv.swap_apply_right, hf, Sum.elim_inl, ha, Equiv.swap_apply_left]
      · obtain ⟨a, ha, hf⟩ := key k hkl
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => hki (Fin.castSucc_injective _ h))
          (fun h => hkl (Fin.castSucc_injective _ h)), hf, Sum.elim_inl, ha,
          Equiv.swap_apply_of_ne_of_ne hki hkl]

/-- **The section of the forgetful map at a marked point exists and is unique**: the continuous map
that glues a three-pointed sphere to the point. -/
theorem existsUnique_pointSection (i : Fin n) :
    ∃! f : C(Moduli g n, Moduli g (n + 1)),
      ∀ (Cs : ∀ b : Bool, StableNodalCurve (cond b 0 g) (cond b 3 n))
        (C : StableNodalCurve g (n + 1)),
        C.IsGluing Cs {s(⟨false, i⟩, ⟨true, (2 : Fin 3)⟩)} (sectionLeg i) →
          f (.mk (Cs false)) = .mk C := by
  obtain ⟨P, -⟩ := exists_threePointedSphere
  have hsub := subsingleton_moduli_zero_three
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  refine ⟨(relabelMap g (Equiv.swap i.castSucc (Fin.last m).castSucc)).comp
      ((glueSepMap (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl).comp
        ((relabelMap g (Equiv.swap i (Fin.last m))).prodMk (ContinuousMap.const _ (.mk P)))),
    fun Cs C hC => ?_, fun f hf => ContinuousMap.ext fun x => ?_⟩
  · exact (congrArg (fun q : Moduli 0 3 => relabelMap g
        (Equiv.swap i.castSucc (Fin.last m).castSucc) (glueSepMap (g₁ := g) (n₁ := m) (g₂ := 0)
          (n₂ := 2) (Nat.add_zero g) rfl (relabelMap g (Equiv.swap i (Fin.last m))
            (.mk (Cs false)), q))) (hsub.elim (.mk P) (.mk (Cs true)))).trans
      (mk_eq_of_isGluing_section hC)
  · obtain ⟨C₀, rfl⟩ := exists_mk_eq x
    let Cs : ∀ b : Bool, StableNodalCurve (cond b 0 g) (cond b 3 (m + 1))
      | false => C₀
      | true => P
    obtain ⟨C, hC⟩ := exists_isGluing (isGluingPattern_section g i) Cs
    exact (hf Cs C hC).trans (mk_eq_of_isGluing_section hC).symm

end FurtherTheory.DeligneMumford
