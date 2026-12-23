/-
Values of capped systems with one point.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Steps
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Value

/-!
# One point

When a capped system has one point and nothing else below a height of its cap, inserting into the
empty link does nothing: the value is the map of the slab from that height to the last one, from
the link of the section.

## Main results

* `CappedSystem.isLevel_single`, `CappedSystem.isLevelLink_single`: the section is the level.
* `CappedSystem.value_single`: the value.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- A parametrisation of a level with an empty part is one without it. -/
theorem LevelFamily.isLevelLink_of_insert {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {W : LevelFamily Q} {q : Q} {L K : SpaceLink} {o : R3} {ρ : ℝ} {hs : IsBallSplit L K o ρ}
    (h : W.IsLevelLink q (L.insert K hs)) (hL : L.1 = 0) : W.IsLevelLink q K := by
  have hc : (L.insert K hs).2.carrier = K.2.carrier := by
    show (L.2.append K.2 hs.disjoint).carrier = _
    rw [Knot.Link.carrier_append, union_eq_right]
    intro x hx
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact (hL ▸ i : Fin 0).elim0
  refine ⟨hc ▸ h.1, fun U g hg i s hU a b ha hb => ?_⟩
  have e : (L.2.append K.2 hs.disjoint).toFun (Fin.natAdd L.1 i) = K.2.toFun i :=
    funext fun t => Knot.Link.append_natAdd L.2 K.2 hs.disjoint i t
  have h' : ∀ j : Fin (L.1 + K.1), (q, (L.2.append K.2 hs.disjoint).toFun j s) ∈ U → ∀ a b : R3,
      fderiv ℝ g (q, (L.2.append K.2 hs.disjoint).toFun j s) (0, a) = (1, 0) →
      fderiv ℝ g (q, (L.2.append K.2 hs.disjoint).toFun j s) (0, b) = (0, 1) →
        0 < planeDet (deriv ((L.2.append K.2 hs.disjoint).toFun j) s) a b :=
    fun j => h.2 U g hg j s
  have := h' (Fin.natAdd L.1 i)
  rw [e] at this
  exact this hU a b ha hb

namespace CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type}
  [DecidableEq ι] (X : CappedSystem P ι) {k : Type} [Field k] {A : SpaceTheory k}
  (B : BallProduct A) {p : P}

/-- Inserting into the empty link is the comparison with the link of the section. -/
theorem ins_one {J : Finset ι} {q : P × ℝ} {i : ι} (hiJ : i ∈ J) (h : X.IsLevel J q)
    (hi : q ∈ (X.sect i).dom) (h0 : (X.link h).1 = 0)
    (hK : (X.family (J.erase i)).IsLevelLink q (X.sectLink hi)) {w c : ℤ} (e : 0 + w = c)
    (y : A.space (X.sectLink hi) w) :
    X.ins B hiJ h hi e y (B.one _ h0) =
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
    X.fold B ha v J t [] τ hs e (A.relabel hs.start.isRegular hKJ (X.isLevelLink_link hs.start) n y) =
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

omit [FiniteDimensional ℝ P] in
theorem erase_default : (Finset.univ : Finset ι).erase default = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i hi =>
    (Finset.mem_erase.1 hi).1 (Unique.eq_default i)

omit [FiniteDimensional ℝ P] in
include ha in
/-- The family of all the points lives below the height of a cap. -/
theorem isLevel_univ_of_empty (hempty : ∀ x, ((p, a default), x) ∉ (X.family Finset.univ).carrier) :
    X.IsLevel Finset.univ (p, a default) := by
  have hd : (p, a default) ∈ (X.family Finset.univ).dom := (X.dom_family' _ _).2
    ⟨fun i _ => by
      have h := ha default
      rw [X.dom_sect'] at h
      rw [Unique.eq_default i]
      exact h.2, fun i hi => absurd (Finset.mem_univ i) hi⟩
  exact ⟨hd, hd, fun U g _ x hx => absurd hx.2 (hempty x)⟩

include ha in
/-- Over a cap with nothing else below it the surface has the levels of the section. -/
theorem isLevel_single (hempty : ∀ x, ((p, a default), x) ∉ (X.family Finset.univ).carrier) :
    X.IsLevel ∅ (p, a default) :=
  erase_default (ι := ι) ▸ (X.isLevel_univ_of_empty ha hempty).erase (Finset.mem_univ _) (ha default)

include ha in
/-- The link of the section parametrises that level. -/
theorem isLevelLink_single (hempty : ∀ x, ((p, a default), x) ∉ (X.family Finset.univ).carrier) :
    (X.family ∅).IsLevelLink (p, a default) (X.sectLink (ha default)) :=
  erase_default (ι := ι) ▸ LevelFamily.isLevelLink_of_insert
    (X.isLevelLink_insert (Finset.mem_univ _) (X.isLevel_univ_of_empty ha hempty) (ha default))
    (X.link_fst_eq_zero _ hempty)

/-- **The value of a system with one point.** -/
theorem value_single (hempty : ∀ s ≤ a default, ∀ x, ((p, s), x) ∉ (X.family Finset.univ).carrier)
    {τ : ℝ} (hτ : X.IsLevel ∅ (p, τ)) (hat : a default ≤ τ) {r : ι → ℕ} (hr : Function.Injective r)
    {d : ι → ℤ} {m : ℤ} (e : ∑ i, d i = m) (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) :
    X.value B ha hτ r e v =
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
  rw [X.value_eq B ha hτ hr e ha hrun]
  have hd : d default = m := by rw [← e, Fintype.sum_unique]
  have hk : koszulExp d r [default] = 0 := by simp [koszulExp]
  simp only [runValue, MultilinearMap.coe_mk, hk, zpow_zero, one_smul, fold, LinearMap.comp_apply,
    X.sectMove_self, LinearMap.id_apply]
  rw [X.slab_one B le_rfl hempty hu hu, X.ins_one B (Finset.mem_univ _) hu (ha default) _
    (erase_default (ι := ι) ▸ hK) rfl]
  subst hd
  refine (X.fold_nil B ha v erase_default hrun.1.2.2.2.2.2 hat hE hτ hK
    (erase_default (ι := ι) ▸ hK) (by simp) _).trans ?_
  congr 1
  have hcast : ∀ {n m l : ℤ} (e₁ : n = m) (e₂ : m = l) (x : A.space (X.sectLink (ha default)) n),
      A.castDeg e₂ (A.castDeg e₁ x) = A.castDeg (e₁.trans e₂) x := by
    rintro n m l rfl rfl x
    rfl
  exact hcast _ _ _

end CappedSystem

end Lasagna.GlTwo

end
