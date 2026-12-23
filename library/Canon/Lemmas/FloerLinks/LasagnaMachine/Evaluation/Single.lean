/-
The lasagna machine without quantum degrees: values of capped systems
(Evaluation, Single).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Steps
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Value
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Single

/-!
# Without quantum degrees: values of capped systems

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.Single`,
whose other lemmas are used as they are.

## Main definitions and results

* `CappedSystem.fold_nil`
* `CappedSystem.ins_one`
* `CappedSystem.value_single`
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

namespace CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type}
  [DecidableEq ι] (X : CappedSystem P ι) {k : Type} [Field k] {A : SpaceTheory k}
  (B : BallProduct A) {p : P}

/-- Inserting into the empty link is the comparison with the link of the section. -/
theorem ins_one {J : Finset ι} {q : P × ℝ} {i : ι} (hiJ : i ∈ J) (h : X.IsLevel J q)
    (hi : q ∈ (X.sect i).dom) (h0 : (X.link h).1 = 0)
    (hK : (X.family (J.erase i)).IsLevelLink q (X.sectLink hi)) {w c : ℤ} (e : 0 + w = c)
    (y : A.space (X.sectLink hi) w) :
    CappedSystem.ins X B hiJ h hi e y (B.one _ h0) =
      A.relabel (h.erase hiJ hi).isRegular hK (X.isLevelLink_link (h.erase hiJ hi)) c
        (A.castDeg (by simpa using e) y) := by
  obtain rfl : w = c := by simpa using e
  exact B.levelMul_one h0 (X.isBallSplit hiJ h hi) (h.erase hiJ hi).isRegular
    (X.isLevelLink_insert hiJ h hi) hK (X.isLevelLink_link (h.erase hiJ hi)) e y

/-- The last slab of a schedule, started at another link of its first level. -/
theorem fold_nil {a : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {d : ι → ℤ}
    (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) {J : Finset ι} (hJ : J = ∅) {t τ : ℝ}
    (hs : X.IsSchedule p a J t [] τ) (htτ : t ≤ τ) (ht : X.IsLevel ∅ (p, t))
    (hτ : X.IsLevel ∅ (p, τ)) {K : SpaceLink} (hK : (X.family ∅).IsLevelLink (p, t) K)
    (hKJ : (X.family J).IsLevelLink (p, t) K) {n m : ℤ} (e : n + (([] : List ι).map d).sum = m)
    (y : A.space K n) :
    CappedSystem.fold X B ha v J t [] τ hs e (A.relabel hs.start.isRegular hKJ (X.isLevelLink_link
        hs.start) n y) =
      A.pathMap (X.isTransversal_slabPath htτ ht hτ) (by rw [slabPath_zero]; exact hK)
        (by rw [slabPath_one]; exact X.isLevelLink_link hτ) m
        (A.castDeg (by simpa using e) y) := by
  subst hJ
  obtain rfl : n = m := by simpa using e
  have hq : (X.family ∅).IsRegular (slabPath p t τ 0) := by
    rw [slabPath_zero]; exact ht.isRegular
  have key := LinearMap.congr_fun (A.pathMap_comp_relabel (X.isTransversal_slabPath htτ ht hτ) hq
    (L := K) (M := X.link ht) (N := X.link hτ) (by rw [slabPath_zero]; exact hK)
    (by rw [slabPath_zero]; exact X.isLevelLink_link ht)
    (by rw [slabPath_one]; exact X.isLevelLink_link hτ) n) y
  refine Eq.trans ?_ key
  simp only [fold, SpaceTheory.castDeg_rfl, LinearMap.comp_apply]
  congr 1
  simp only [slabPath_zero, SpaceTheory.relabel]

variable [Unique ι] [Fintype ι] {a : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom)

/-- **The value of a system with one point.** -/
theorem value_single (hempty : ∀ s ≤ a default, ∀ x, ((p, s), x) ∉ (X.family Finset.univ).carrier)
    {τ : ℝ} (hτ : X.IsLevel ∅ (p, τ)) (hat : a default ≤ τ) {r : ι → ℕ} (hr : Function.Injective r)
    {d : ι → ℤ} {m : ℤ} (e : ∑ i, d i = m) (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) :
    CappedSystem.value X B ha hτ r e v =
      A.pathMap (X.isTransversal_slabPath hat (X.isLevel_single ha (hempty _ le_rfl)) hτ)
        (by rw [slabPath_zero]; exact X.isLevelLink_single ha (hempty _ le_rfl))
        (by rw [slabPath_one]; exact X.isLevelLink_link hτ) m
        (A.castDeg (by rw [← e, Fintype.sum_unique]) (v default)) := by
  have hu := X.isLevel_univ_of_empty ha (hempty _ le_rfl)
  have hE := X.isLevel_single ha (hempty _ le_rfl)
  have hK := X.isLevelLink_single ha (hempty _ le_rfl)
  have hrun : X.IsRun p τ a (a default) [default] :=
    ⟨⟨Finset.mem_univ _, le_rfl, hu, hu, ha default, ⟨erase_default, hat,
      hu.erase (Finset.mem_univ _) (ha default), hτ⟩⟩, hempty⟩
  rw [CappedSystem.value_eq X B ha hτ hr e ha hrun]
  have hd : d default = m := by rw [← e, Fintype.sum_unique]
  have hk : koszulExp d r [default] = 0 := by simp [koszulExp]
  simp only [runValue, MultilinearMap.coe_mk, hk, zpow_zero, one_smul, fold, LinearMap.comp_apply,
    X.sectMove_self, LinearMap.id_apply]
  rw [CappedSystem.slab_one X B le_rfl hempty hu hu, CappedSystem.ins_one X B (Finset.mem_univ _)
      hu (ha default) _
    (erase_default (ι := ι) ▸ hK) rfl]
  subst hd
  refine (CappedSystem.fold_nil X B ha v erase_default hrun.1.2.2.2.2.2 hat hE hτ hK
    (erase_default (ι := ι) ▸ hK) (by simp) _).trans ?_
  congr 1
  have hcast : ∀ {n m l : ℤ} (e₁ : n = m) (e₂ : m = l) (x : A.space (X.sectLink (ha default)) n),
      A.castDeg e₂ (A.castDeg e₁ x) = A.castDeg (e₁.trans e₂) x := by
    rintro n m l rfl rfl x
    rfl
  exact hcast _ _ _

end CappedSystem

end FloerLinks.LasagnaMachine

end
