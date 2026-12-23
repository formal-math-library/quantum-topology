/-
A turnback passes a range of stages by one map of that range.
-/
import Canon.Lemmas.FoamCategories.Kirby.TowerSteps
import Canon.Lemmas.FoamCategories.Kirby.Windows.MoveFamily
import Canon.Lemmas.FoamCategories.Kirby.Windows.Movie

/-!
# Windows of passes

Local moves through a range of stages compose to the lift of one map of that range, which is an
isomorphism when those of the steps are.  The movie of an annulus born or dying is a composite of
local moves, and between its two ends each of them is the lift of an isomorphism of three stages,
as their classes are free on one.

## Main results

* `FoamCat.exists_passWindow`: moves through a range as one map of it.
* `FoamCat.IsMoveSequence.exists_seqComp`: a movie as the composite of its steps.
* `FoamCat.TangleMarking.exists_birth_window`, `FoamCat.TangleMarking.exists_death_window`: the
  windows of the steps of annuli.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n b : ℕ}

/-- A window between the ends of a longer one. -/
theorem exists_cut_inside {α : Type*} {pre W post A B R : List α}
    (e : pre ++ (W ++ post) = A ++ (B ++ R)) (h₁ : pre.length ≤ A.length)
    (h₂ : A.length + B.length ≤ pre.length + W.length) :
    ∃ P U, A = pre ++ P ∧ R = U ++ post ∧ W = P ++ (B ++ U) := by
  obtain ⟨P, rfl, e'⟩ : ∃ P, A = pre ++ P ∧ W ++ post = P ++ (B ++ R) := by
    rcases List.append_eq_append_iff.1 e with ⟨P, rfl, e'⟩ | ⟨bs, hb, e'⟩
    · exact ⟨P, rfl, e'⟩
    · have := congrArg List.length hb
      simp only [List.length_append] at this
      obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
      exact ⟨[], by simpa using hb.symm, by simpa using e'.symm⟩
  rw [← List.append_assoc P] at e'
  rcases List.append_eq_append_iff.1 e' with ⟨U, hU, rfl⟩ | ⟨U, rfl, rfl⟩
  · have := congrArg List.length hU
    simp only [List.length_append] at this h₁ h₂
    obtain rfl : U = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨P, [], rfl, by simp, by simpa using hU.symm⟩
  · exact ⟨P, U, rfl, rfl, by simp⟩

/-- **Moves through a range of stages are one map of it.**  Steps that are lifts of maps of
windows inside the range compose to the lift of a map of the range, an isomorphism if all of
those are. -/
theorem exists_passWindow {pos : ℕ → ℕ} {S : ℕ → List TowerStage}
    {hS : ∀ p, towerAfter n (S p) = b}
    {f : ∀ p, towerArrow k n (S p) (hS p) ⟶ towerArrow k n (S (p + 1)) (hS (p + 1))}
    {Q : ℕ → Prop} {pre W post : List TowerStage} {m c : ℕ} (e₀ : S 0 = pre ++ (W ++ post))
    (hm : towerAfter n pre = m) (hc : towerAfter m W = c) : ∀ t : ℕ,
    (∀ p < t, pre.length ≤ pos p ∧ pos p + 3 ≤ pre.length + W.length ∧
      ∃ (x y z x' y' z' : TowerStage) (m' c' : ℕ) (hB : towerAfter m' [x, y, z] = c')
        (hB' : towerAfter m' [x', y', z'] = c')
        (g : towerArrow k m' [x, y, z] hB ⟶ towerArrow k m' [x', y', z'] hB'),
        IsLift (pos p) g (f p) ∧ (Q p → IsIso g)) →
    ∃ (W' : List TowerStage) (hW' : towerAfter m W' = c)
      (g : towerArrow k m W hc ⟶ towerArrow k m W' hW'),
      W'.length = W.length ∧ S t = pre ++ (W' ++ post) ∧
      IsLift pre.length g (seqComp (X := fun p => towerArrow k n (S p) (hS p)) f t) ∧
      ((∀ p < t, Q p) → IsIso g)
  | 0, _ => by
    refine ⟨W, hc, 𝟙 _, rfl, e₀, IsLift.id_lift e₀ hm ?_, fun _ => inferInstance⟩
    have h := hS 0
    rwa [e₀, towerAfter_append, hm, towerAfter_append, hc] at h
  | t + 1, hf => by
    obtain ⟨W₁, hW₁, g₁, hl₁, eS, hg₁, hiso₁⟩ :=
      exists_passWindow e₀ hm hc t fun p hp => hf p (hp.trans t.lt_succ_self)
    obtain ⟨h₁, h₂, x, y, z, x', y', z', m', c', hB, hB', g, hg, hiso⟩ := hf t t.lt_succ_self
    obtain ⟨A, R, hA, -, eA, eA', hlA, -⟩ := id hg
    obtain ⟨P, U, rfl, rfl, rfl⟩ := exists_cut_inside (eS.symm.trans eA) (by omega)
      (by simp only [List.length_cons, List.length_nil]; omega)
    have hP : towerAfter m P = m' := by rwa [towerAfter_append, hm] at hA
    have hU : towerAfter c' U = c := by
      rwa [towerAfter_append, hP, towerAfter_append, hB] at hW₁
    have hpos : pos t = pre.length + P.length := by simpa using hlA.symm
    have h' := hg.to_extendAbove (U := U) (pre := pre ++ P) (post := post) hU
      (by rw [eS]; simp) hlA
    rw [hpos] at h'
    have h'' := h'.to_extendBelow (P := P) (pre := pre) (post := post) hP
      (by rw [eS]) rfl rfl hm
    refine ⟨P ++ ([x', y', z'] ++ U), towerAfter_window hP (towerAfter_window hB' hU), _, ?_, ?_,
      hg₁.comp h'', fun hQ => ?_⟩
    · simpa using hl₁
    · rw [eA']
      simp
    · have := hiso₁ fun p hp => hQ p (hp.trans t.lt_succ_self)
      have := hiso (hQ t t.lt_succ_self)
      simp only [extendBelow, extendAbove]
      infer_instance

/-- The lift of a map that vanishes vanishes, so a map of a range is not zero when its lift is
not. -/
theorem IsLift.eq_zero {m c pos : ℕ} {B B' S S' : List TowerStage} {hB : towerAfter m B = c}
    {hB' : towerAfter m B' = c} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {g : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsLift pos g f) (hg : g = 0) :
    f = 0 := by
  subst hg
  have h' := h.smul (0 : k)
  simp only [smul_zero, zero_smul] at h'
  exact h.eq h'

/-- A composite of the first steps only sees these. -/
theorem seqComp_congr {C : Type*} [Category C] {X : ℕ → C} {f f' : ∀ p, X p ⟶ X (p + 1)} :
    ∀ {t : ℕ}, (∀ p < t, f p = f' p) → seqComp f t = seqComp f' t
  | 0, _ => rfl
  | t + 1, h => by
    rw [seqComp, seqComp, h t t.lt_succ_self,
      seqComp_congr fun p hp => h p (hp.trans t.lt_succ_self)]

/-- A composite cut after `q` steps. -/
theorem seqComp_add {C : Type*} [Category C] {X : ℕ → C} (f : ∀ p, X p ⟶ X (p + 1)) (q : ℕ) :
    ∀ t : ℕ, seqComp f (q + t) =
      seqComp f q ≫ seqComp (X := fun p => X (q + p)) (fun p => f (q + p)) t
  | 0 => (Category.comp_id _).symm
  | t + 1 => by
    show seqComp f (q + t) ≫ f (q + t) = _
    rw [seqComp_add f q t, seqComp, Category.assoc]

/-- **A movie is the composite of its steps.** -/
theorem IsMoveSequence.exists_seqComp {pos : ℕ → ℕ} {S : ℕ → List TowerStage}
    (hS : ∀ p, towerAfter n (S p) = b) : ∀ {L : ℕ} {h₀ : towerAfter n (S 0) = b}
    {hL : towerAfter n (S L) = b} {F : towerObj k n (S 0) h₀ ⟶ towerObj k n (S L) hL},
    IsMoveSequence pos S L h₀ hL F →
    ∃ f : ∀ p, towerObj k n (S p) (hS p) ⟶ towerObj k n (S (p + 1)) (hS (p + 1)),
      (∀ p < L, IsStageMove (pos p) (S p) (S (p + 1)) (hS p) (hS (p + 1)) (f p)) ∧
      F = seqComp (X := fun p => towerObj k n (S p) (hS p)) f L
  | 0, _, _, _, h => ⟨fun _ => 0, fun _ hp => absurd hp (Nat.not_lt_zero _), h⟩
  | L + 1, _, _, _, ⟨h, f₁, g, hf₁, hg, e⟩ => by
    obtain ⟨f, hf, rfl⟩ := IsMoveSequence.exists_seqComp hS hf₁
    refine ⟨Function.update f L g, fun p hp => ?_, e.trans ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · rw [Function.update_of_ne hp.ne]
        exact hf p hp
      · rw [Function.update_self]
        exact hg
    · rw [seqComp, Function.update_self,
        seqComp_congr (X := fun p => towerObj k n (S p) (hS p)) fun p hp =>
          (Function.update_of_ne (f := f) hp.ne g).symm]

section Free

variable {k : Type} [Field k]

/-- **A local move between isomorphic free windows is the lift of an isomorphism.** -/
theorem IsStageMove.exists_isLift_isIso {pos : ℕ} {S S' pre post : List TowerStage}
    {x y z x' y' z' : TowerStage} (e : S = pre ++ x :: y :: z :: post)
    (e' : S' = pre ++ x' :: y' :: z' :: post) (hl : pre.length = pos)
    {hB : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z]}
    (hfree : HasFreeHom (towerComplex k (towerAfter n pre) [x, y, z])
      (castTop hB (towerComplex k (towerAfter n pre) [x', y', z']))) {Q : Prop}
    (hQ : Q → Nonempty (toHtpy.obj (towerComplex k (towerAfter n pre) [x, y, z]).1 ≅
      toHtpy.obj (castTop hB (towerComplex k (towerAfter n pre) [x', y', z'])).1))
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsStageMove pos S S' hS hS' f) :
    ∃ (x y z x' y' z' : TowerStage) (m' c' : ℕ) (hB : towerAfter m' [x, y, z] = c')
      (hB' : towerAfter m' [x', y', z'] = c')
      (g : towerArrow k m' [x, y, z] hB ⟶ towerArrow k m' [x', y', z'] hB'),
      IsLift pos g f ∧ g ≠ 0 ∧ (Q → IsIso g) := by
  obtain ⟨a, a₂, a₃, a', a₂', a₃', m, c, hA, hA', g, hg, hlift⟩ := h.exists_isLift
  obtain ⟨pre₁, post₁, hpre, -, eS, eS', hl₁, -⟩ := id hlift
  obtain ⟨rfl, u₁⟩ := List.append_inj (e.symm.trans eS) (hl.trans hl₁.symm)
  have u₂ := List.append_cancel_left (e'.symm.trans eS')
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at u₁ u₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ := u₁
  obtain ⟨rfl, rfl, rfl, -⟩ := u₂
  subst hpre hA
  refine ⟨x, y, z, x', y', z', _, _, rfl, hA', g, hlift, hg, fun q => ?_⟩
  obtain ⟨i⟩ := hQ q
  let j : towerArrow k (towerAfter n pre) [x, y, z] rfl ≅
      towerArrow k (towerAfter n pre) [x', y', z'] hA' :=
    ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
  have hj : j.hom ≠ 0 := fun h0 => hg (by
    rw [← Category.comp_id g, ← j.inv_hom_id, h0, Limits.comp_zero, Limits.comp_zero])
  obtain ⟨u, rfl⟩ := HasFreeHom.eqUpToUnit (k := k) hfree hg hj
  refine ⟨⟨((u⁻¹ : kˣ) : k) • j.inv, ?_, ?_⟩⟩
  · erw [Linear.smul_comp, Linear.comp_smul, smul_smul, j.hom_inv_id, Units.mul_inv, one_smul]
  · erw [Linear.smul_comp, Linear.comp_smul, smul_smul, j.inv_hom_id, Units.inv_mul, one_smul]

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  {tX tY : Fin r → ℤ} {mX mY : Fin r → ℕ} (i : Fin r) {a p : ℕ}

/-- **The window of a step of a birth**, an isomorphism between the ends. -/
theorem exists_birth_window (ha : a ≤ mX i) (hi : mY i = mX i + 2) (hti : tY i = tX i)
    (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c) (hp : p < (M.path i).length)
    {h : towerAfter u.length (M.birthTower tX tY mX mY i a p) = v.length}
    {h' : towerAfter u.length (M.birthTower tX tY mX mY i a (p + 1)) = v.length}
    {f : towerArrow k u.length _ h ⟶ towerArrow k u.length _ h'}
    (hf : IsStageMove (junctionPosition (((M.path i)[p]?).getD (0, 0)).1) _ _ h h' f) :
    ∃ (x y z x' y' z' : TowerStage) (m' c' : ℕ) (hB : towerAfter m' [x, y, z] = c')
      (hB' : towerAfter m' [x', y', z'] = c')
      (g : towerArrow k m' [x, y, z] hB ⟶ towerArrow k m' [x', y', z'] hB'),
      IsLift (junctionPosition (((M.path i)[p]?).getD (0, 0)).1) g f ∧ g ≠ 0 ∧
        (0 < p ∧ p + 1 < (M.path i).length → IsIso g) := by
  obtain ⟨pre, post, _, _, _, _, _, _, e, e', hB, hpre, hfree, hiso⟩ :=
    M.exists_birth_step tX mX i k ha hi hti hne hp
  exact hf.exists_isLift_isIso e e' hpre hfree fun q => hiso q.1 q.2

/-- **The window of a step of a death**, an isomorphism between the ends. -/
theorem exists_death_window (ha : a ≤ mX i) (hi : mY i = mX i + 2) (hti : tY i = tX i)
    (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c) (hp : p < (M.path i).length)
    {h : towerAfter u.length (M.deathTower tY tX mY mX i a p) = v.length}
    {h' : towerAfter u.length (M.deathTower tY tX mY mX i a (p + 1)) = v.length}
    {f : towerArrow k u.length _ h ⟶ towerArrow k u.length _ h'}
    (hf : IsStageMove (junctionPosition (((M.path i)[(M.path i).length - 1 - p]?).getD (0, 0)).1)
      _ _ h h' f) :
    ∃ (x y z x' y' z' : TowerStage) (m' c' : ℕ) (hB : towerAfter m' [x, y, z] = c')
      (hB' : towerAfter m' [x', y', z'] = c')
      (g : towerArrow k m' [x, y, z] hB ⟶ towerArrow k m' [x', y', z'] hB'),
      IsLift (junctionPosition (((M.path i)[(M.path i).length - 1 - p]?).getD (0, 0)).1) g f ∧
        g ≠ 0 ∧ (0 < p ∧ p + 1 < (M.path i).length → IsIso g) := by
  obtain ⟨pre, post, _, _, _, _, _, _, e, e', hB, hpre, hfree, hiso⟩ :=
    M.exists_death_step tX mX i k ha hi hti hne hp
  exact hf.exists_isLift_isIso e e' hpre hfree fun q => hiso q.1 q.2

end TangleMarking

end Free

end FoamCat

end
