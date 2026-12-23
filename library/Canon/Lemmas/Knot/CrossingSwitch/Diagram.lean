import Canon.Lemmas.Knot.CrossingSwitch.Code

/-!
# Crossing changes of plane diagrams and the Conway skein value

Let `D` and `D'` be plane diagrams with the same picture in the plane, component by component
and parameter by parameter, and let `X` be a set of points of the plane such that at every double
point the order of the two heights of `D'` is that of `D` outside `X` and the reverse order in
`X`: the diagram `D'` is `D` with the crossings in `X` switched. Then the oriented codes of `D`
and `D'` are related by a correspondence of legs that switches exactly the crossings in `X`
(`switchLegIso`, `switchLegIso_isEven`).

For the skein value of the code of a diagram with Conway's parameters, a polynomial in `X` with
integer coefficients, this gives:

* `exists_sum_powerset_value_eq_X_pow_mul`: the alternating sum of the values of the diagrams got
  from `D` by switching the subsets of a set of `n` crossings is a multiple of `Xⁿ`;
* `coeff_two_value_sub_sub_add`: for two crossings the coefficient of `X²` of that alternating
  sum is the product of the signs of the two crossings if the code of `D` smoothed at both has
  one component, and `0` if it has more.
-/

open Set

namespace Khovanov.PlaneDiagram

open Code LinkCode

section Switch

variable {D D' : PlaneDiagram} {X : Set (ℝ × ℝ)} (h : D.n = D'.n)
  (hproj : ∀ i t, (D'.toFun (Fin.cast h i) t).1 = (D.toFun i t).1)
  (hsw : ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
    ((D'.toFun (Fin.cast h j) q).2 < (D'.toFun (Fin.cast h i) p).2 ↔
      ((D.toFun j q).2 < (D.toFun i p).2 ↔ (D.toFun i p).1 ∉ X)))

include hsw in
/-- Two points of `D` over one point of the plane stay different in `D'`. -/
theorem switch_toFun_ne {i j : Fin D.n} {p q : ℝ} (hx : (D.toFun i p).1 = (D.toFun j q).1)
    (hne : D.toFun i p ≠ D.toFun j q) :
    D'.toFun (Fin.cast h i) p ≠ D'.toFun (Fin.cast h j) q := by
  intro he
  have h2 : (D.toFun i p).2 ≠ (D.toFun j q).2 := fun e => hne (Prod.ext hx e)
  have e' := congrArg Prod.snd he
  have h₁ := hsw i p j q hx hne
  have h₂ := hsw j q i p hx.symm hne.symm
  rw [e', lt_self_iff_false, false_iff] at h₁
  rw [e', lt_self_iff_false, false_iff, ← hx] at h₂
  rcases lt_or_gt_of_ne h2 with hlt | hlt
  · have := not_lt.2 hlt.le
    tauto
  · have := not_lt.2 hlt.le
    tauto

include hproj hsw in
/-- The two diagrams have the same crossings. -/
theorem switch_crossings : D'.crossings = D.crossings := by
  ext x
  constructor
  · rintro ⟨i, j, s, t, hi, hj, hne⟩
    refine ⟨Fin.cast h.symm i, Fin.cast h.symm j, s, t, (hproj _ s).symm.trans hi,
      (hproj _ t).symm.trans hj, fun he => hne ?_⟩
    obtain ⟨hij, k, rfl⟩ := D.eq _ _ _ _ he
    obtain rfl : i = j := Fin.cast_injective h.symm hij
    have := (D'.periodic i).int_mul k s
    rw [mul_one] at this
    exact this.symm
  · rintro ⟨i, j, s, t, hi, hj, hne⟩
    exact ⟨Fin.cast h i, Fin.cast h j, s, t, (hproj i s).trans hi, (hproj j t).trans hj,
      switch_toFun_ne h hsw (hi.trans hj.symm) hne⟩

/-- The passes of `D` and of `D'` correspond: same component, same parameter. -/
noncomputable def switchPass : Pass D ≃ Pass D' where
  toFun p := ⟨(Fin.cast h p.1.1, p.1.2), p.2.1, by
    rw [switch_crossings h hproj hsw, hproj]; exact p.2.2⟩
  invFun p := ⟨(Fin.cast h.symm p.1.1, p.1.2), p.2.1, by
    rw [← switch_crossings h hproj hsw, ← hproj]; exact p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem switchPass_pt_fst (p : Pass D) : (switchPass h hproj hsw p).pt.1 = p.pt.1 :=
  hproj _ _

/-- The crossings of `D` and of `D'` correspond: same point of the plane. -/
def switchCross : D.crossings ≃ D'.crossings :=
  Equiv.setCongr (switch_crossings h hproj hsw).symm

theorem switchPass_cross (p : Pass D) :
    (switchPass h hproj hsw p).cross = switchCross h hproj hsw p.cross :=
  Subtype.ext (hproj _ _)

theorem switchPass_partner (p : Pass D) :
    switchPass h hproj hsw (partner D p) = partner D' (switchPass h hproj hsw p) := by
  apply eq_partner_of_cross_eq
  · rw [switchPass_cross, switchPass_cross, cross_partner]
  · exact fun he => partner_ne p ((switchPass h hproj hsw).injective he)

theorem switchPass_succ (p : Pass D) :
    switchPass h hproj hsw (succ D p) = succ D' (switchPass h hproj hsw p) := by
  rw [eq_succ_iff_min]
  refine ⟨congrArg (Fin.cast h) (succ_comp p), fun r hr => ?_⟩
  obtain ⟨r, rfl⟩ := (switchPass h hproj hsw).surjective r
  exact (eq_succ_iff_min.1 rfl).2 r (Fin.cast_injective h hr)

/-- A pass of `D'` is over when the pass of `D` is over and its crossing is not in `X`, or the
pass of `D` is under and its crossing is in `X`. -/
theorem switchPass_over (p : Pass D) : (switchPass h hproj hsw p).over = true ↔
    (p.over = true ↔ (p.cross : ℝ × ℝ) ∉ X) := by
  have key := hsw p.comp p.t (partner D p).comp (partner D p).t
    (Pass.cross_eq_iff.1 (cross_partner p)).symm (Pass.pt_ne_of_ne (partner_ne p)).symm
  unfold Pass.over
  rw [← switchPass_partner, decide_eq_true_eq, decide_eq_true_eq]
  exact key

open Classical in
theorem switch_overPass (x : D.crossings) : overPass (switchCross h hproj hsw x) =
    if (x : ℝ × ℝ) ∉ X then switchPass h hproj hsw (overPass x)
    else switchPass h hproj hsw (underPass x) := by
  by_cases hx : (x : ℝ × ℝ) ∉ X
  · rw [if_pos hx]
    have ho : (switchPass h hproj hsw (overPass x)).over = true :=
      (switchPass_over h hproj hsw _).2 (by rw [cross_overPass]; simp [overPass_over, hx])
    rw [eq_overPass ho, switchPass_cross, cross_overPass]
  · rw [if_neg hx]
    have ho : (switchPass h hproj hsw (underPass x)).over = true :=
      (switchPass_over h hproj hsw _).2 (by rw [cross_underPass]; simp [underPass_over, hx])
    rw [eq_overPass ho, switchPass_cross, cross_underPass]

open Classical in
theorem switch_underPass (x : D.crossings) : underPass (switchCross h hproj hsw x) =
    if (x : ℝ × ℝ) ∉ X then switchPass h hproj hsw (underPass x)
    else switchPass h hproj hsw (overPass x) := by
  unfold underPass
  rw [switch_overPass]
  by_cases hx : (x : ℝ × ℝ) ∉ X
  · rw [if_pos hx, if_pos hx, switchPass_partner]
  · rw [if_neg hx, if_neg hx, ← switchPass_partner]
    exact congrArg _ (partner_partner (overPass x))

include hproj in
theorem switch_crossingSign (i : Fin D.n) (s : ℝ) (j : Fin D.n) (t : ℝ) :
    D'.crossingSign (Fin.cast h i) s (Fin.cast h j) t = D.crossingSign i s j t := by
  have hv : ∀ i t, D'.velocity (Fin.cast h i) t = D.velocity i t := fun i t => by
    unfold velocity
    congr 1
    funext u
    exact hproj i u
  unfold crossingSign
  rw [hv, hv]

open Classical in
/-- The sign of a crossing is kept outside `X` and reversed in `X`. -/
theorem switch_ε (x : D.crossings) :
    ε (switchCross h hproj hsw x) = if (x : ℝ × ℝ) ∉ X then ε x else -ε x := by
  have hs := sgn_ne_zero x
  unfold sgn at hs
  unfold ε
  rw [switch_overPass, switch_underPass]
  by_cases hx : (x : ℝ × ℝ) ∉ X
  · simp only [if_pos hx]
    rw [show D'.crossingSign (switchPass h hproj hsw (overPass x)).comp
        (switchPass h hproj hsw (overPass x)).t (switchPass h hproj hsw (underPass x)).comp
        (switchPass h hproj hsw (underPass x)).t = D.crossingSign (overPass x).comp (overPass x).t
        (underPass x).comp (underPass x).t from switch_crossingSign h hproj _ _ _ _]
  · simp only [if_neg hx]
    rw [show D'.crossingSign (switchPass h hproj hsw (underPass x)).comp
        (switchPass h hproj hsw (underPass x)).t (switchPass h hproj hsw (overPass x)).comp
        (switchPass h hproj hsw (overPass x)).t = D.crossingSign (underPass x).comp
        (underPass x).t (overPass x).comp (overPass x).t from switch_crossingSign h hproj _ _ _ _,
      crossingSign_swap]
    cases hc : D.crossingSign (overPass x).comp (overPass x).t (underPass x).comp
      (underPass x).t <;> simp_all

/-- The number of quarter turns of the legs at a crossing: none outside `X`, one in `X`, in the
direction given by the sign of the crossing. -/
noncomputable def switchTurn (X : Set (ℝ × ℝ)) (x : D.crossings) : ZMod 4 :=
  open Classical in if (x : ℝ × ℝ) ∉ X then 0 else if ε x = 1 then 1 else 3

theorem switch_leg (x : D.crossings) (k : ZMod 4) :
    leg (switchCross h hproj hsw x) (k + switchTurn X x) =
      Prod.map (switchPass h hproj hsw) id (leg x k) := by
  have e1 : (0 : ZMod 4) + 1 = 1 := by decide
  have e2 : (1 : ZMod 4) + 1 = 2 := by decide
  have e3 : (2 : ZMod 4) + 1 = 3 := by decide
  have e4 : (3 : ZMod 4) + 1 = 0 := by decide
  have e5 : (0 : ZMod 4) + 3 = 3 := by decide
  have e6 : (1 : ZMod 4) + 3 = 0 := by decide
  have e7 : (2 : ZMod 4) + 3 = 1 := by decide
  have e8 : (3 : ZMod 4) + 3 = 2 := by decide
  unfold switchTurn
  by_cases hx : (x : ℝ × ℝ) ∉ X
  · rw [if_pos hx, add_zero]
    rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
      simp [switch_overPass, switch_underPass, switch_ε, hx]
  · rw [if_neg hx]
    rcases Int.units_eq_one_or (ε x) with hε | hε
    · rw [if_pos hε]
      rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
        simp [e1, e2, e3, e4, switch_overPass, switch_underPass, switch_ε, hx, hε]
    · rw [if_neg (by rw [hε]; decide)]
      rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
        simp [e5, e6, e7, e8, switch_overPass, switch_underPass, switch_ε, hx, hε]

/-- The correspondence of the legs of the codes of `D` and of `D'`. -/
noncomputable def switchLegIso : LegIso (ocode D) (ocode D') where
  L := (legEquiv D).trans
    ((Equiv.prodCongr (switchPass h hproj hsw) (Equiv.refl Bool)).trans (legEquiv D').symm)
  α_eq d := by
    show (legEquiv D').symm (germα (legEquiv D' ((legEquiv D').symm
        (Prod.map (switchPass h hproj hsw) id (legEquiv D d))))) =
      (legEquiv D').symm (Prod.map (switchPass h hproj hsw) id
        (legEquiv D ((legEquiv D).symm (germα (legEquiv D d)))))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      germα_map _ (switchPass_succ h hproj hsw)]
  rot c i := by
    have key : ∀ k, (legEquiv D').symm (Prod.map (switchPass h hproj hsw) id
        (legEquiv D (c, k))) = (switchCross h hproj hsw c, k + switchTurn X c) := fun k => by
      rw [Equiv.symm_apply_eq]
      exact (switch_leg h hproj hsw c k).symm
    show (legEquiv D').symm (Prod.map (switchPass h hproj hsw) id (legEquiv D (c, i + 1))) =
      (((legEquiv D').symm (Prod.map (switchPass h hproj hsw) id (legEquiv D (c, i)))).1,
        ((legEquiv D').symm (Prod.map (switchPass h hproj hsw) id (legEquiv D (c, i)))).2 + 1)
    rw [key, key, add_right_comm]
  free_eq := freeCount_eq_of_equiv (finCongr h) (switchPass h hproj hsw) fun _ => rfl
  out_eq d := by
    show (legEquiv D' ((legEquiv D').symm
      (Prod.map (switchPass h hproj hsw) id (legEquiv D d)))).2 = (legEquiv D d).2
    rw [Equiv.apply_symm_apply]
    rfl

theorem switchLegIso_L (x : D.crossings) (k : ZMod 4) :
    (switchLegIso h hproj hsw).L (x, k) = (switchCross h hproj hsw x, k + switchTurn X x) := by
  show (legEquiv D').symm (Prod.map (switchPass h hproj hsw) id (legEquiv D (x, k))) = _
  rw [Equiv.symm_apply_eq]
  exact (switch_leg h hproj hsw x k).symm

/-- The correspondence of legs switches exactly the crossings in `X`. -/
theorem switchLegIso_isEven (x : D.crossings) :
    (switchLegIso h hproj hsw).IsEven x ↔ (x : ℝ × ℝ) ∉ X := by
  have hr : (switchLegIso h hproj hsw).r x = 0 + switchTurn X x :=
    congrArg Prod.snd (switchLegIso_L h hproj hsw x 0)
  unfold LegIso.IsEven
  rw [hr]
  unfold switchTurn
  by_cases hx : (x : ℝ × ℝ) ∉ X
  · simp [hx]
  · rw [if_neg hx]
    simp only [hx, iff_false]
    split_ifs <;> decide

end Switch

open Polynomial

/-- **Finite differences of the Conway skein value.** Let `S` be a set of `n` crossings of the
diagram `D`, and for each subset `σ` of `S` let `E σ` be a diagram with the picture of `D` and
with the order of the heights reversed exactly at the crossings in `σ`. Then the alternating sum
over `σ ⊆ S` of `(-1)^{|σ|}` times the value of the code of `E σ` is a multiple of `Xⁿ`. -/
theorem exists_sum_powerset_value_eq_X_pow_mul (D : PlaneDiagram) (S : Finset (ℝ × ℝ))
    (hS : (S : Set (ℝ × ℝ)) ⊆ D.crossings) (E : Finset (ℝ × ℝ) → PlaneDiagram)
    (hE : ∀ σ ∈ S.powerset, ∃ h : D.n = (E σ).n,
      (∀ i t, ((E σ).toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
      ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
        (((E σ).toFun (Fin.cast h j) q).2 < ((E σ).toFun (Fin.cast h i) p).2 ↔
          ((D.toFun j q).2 < (D.toFun i p).2 ↔ (D.toFun i p).1 ∉ (σ : Set (ℝ × ℝ))))) :
    ∃ r : Polynomial ℤ, ∑ σ ∈ S.powerset,
      (-1 : ℤ) ^ σ.card • (conwayParams (Polynomial ℤ) X).value (ocode (E σ)) =
        X ^ S.card * r := by
  classical
  have hS' : ∀ x ∈ S, x ∈ D.crossings := fun x hx => hS hx
  have hmap : ∀ σ ∈ S.powerset, ∀ x ∈ σ, x ∈ D.crossings := fun σ hσ x hx =>
    hS' x (Finset.mem_powerset.1 hσ hx)
  obtain ⟨r, hr⟩ := (conwayParams (Polynomial ℤ) X).exists_sum_powerset_eq_pow_mul S.card
    (ocode D) (planar_ocode D) (S.subtype (· ∈ D.crossings))
    (by
      show (Finset.subtype (· ∈ D.crossings) S).card = S.card
      rw [Finset.card_subtype, Finset.filter_true_of_mem hS'])
    (fun τ => (conwayParams (Polynomial ℤ) X).value
      (ocode (E (τ.map (Function.Embedding.subtype _))))) (fun τ hτ => by
      have hτS : τ.map (Function.Embedding.subtype _) ∈ S.powerset := by
        rw [Finset.mem_powerset]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        exact Finset.mem_subtype.1 (hτ hy)
      obtain ⟨h, hproj, hsw⟩ := hE _ hτS
      refine ⟨ocode (E _), switchLegIso h hproj hsw, fun x => ?_, rfl⟩
      refine (switchLegIso_isEven h hproj hsw x).trans ?_
      rw [Finset.mem_coe]
      exact not_congr (Finset.mem_map' (Function.Embedding.subtype _)))
  refine ⟨r, ?_⟩
  have hr' : ∑ τ ∈ (S.subtype (· ∈ D.crossings)).powerset, (-1 : ℤ) ^ τ.card •
      (conwayParams (Polynomial ℤ) X).value
        (ocode (E (τ.map (Function.Embedding.subtype _)))) = X ^ S.card * r := hr
  rw [← hr']
  refine Finset.sum_nbij' (fun σ => σ.subtype (· ∈ D.crossings))
    (fun τ => τ.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_powerset.2 (Finset.subtype_mono (Finset.mem_powerset.1 hσ))
  · intro τ hτ
    rw [Finset.mem_powerset] at hτ ⊢
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_subtype.1 (hτ hy)
  · intro σ hσ
    show (σ.subtype _).map (Function.Embedding.subtype _) = σ
    rw [Finset.subtype_map, Finset.filter_true_of_mem (hmap σ hσ)]
  · intro τ _
    ext x
    rw [Finset.mem_subtype]
    exact Finset.mem_map' (Function.Embedding.subtype _)
  · intro σ hσ
    rw [Finset.card_subtype, Finset.filter_true_of_mem (hmap σ hσ),
      Finset.subtype_map, Finset.filter_true_of_mem (hmap σ hσ)]

/-- Let `a` and `b` be two crossings of the diagram `D`, and let `Da`, `Db` and `Dab` be diagrams
with the picture of `D` and with the order of the heights reversed exactly at `a`, at `b`, and
at both. The coefficient of `X²` of the alternating sum of the values of the codes of `D`, `Da`,
`Db` and `Dab` is the product of the signs of `a` and `b` if the code of `D` smoothed at `a` and
`b` has one component, and `0` if it has more. -/
theorem coeff_two_value_sub_sub_add {D Da Db Dab : PlaneDiagram} {a : D.crossings}
    (b : ((ocode D).smooth a).M.C)
    (ha : ∃ h : D.n = Da.n, (∀ i t, (Da.toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
      ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
        ((Da.toFun (Fin.cast h j) q).2 < (Da.toFun (Fin.cast h i) p).2 ↔
          ((D.toFun j q).2 < (D.toFun i p).2 ↔ (D.toFun i p).1 ∉ ({(a : ℝ × ℝ)} : Set (ℝ × ℝ)))))
    (hb : ∃ h : D.n = Db.n, (∀ i t, (Db.toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
      ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
        ((Db.toFun (Fin.cast h j) q).2 < (Db.toFun (Fin.cast h i) p).2 ↔
          ((D.toFun j q).2 < (D.toFun i p).2 ↔
            (D.toFun i p).1 ∉ ({(b.1.1 : ℝ × ℝ)} : Set (ℝ × ℝ)))))
    (hab : ∃ h : D.n = Dab.n, (∀ i t, (Dab.toFun (Fin.cast h i) t).1 = (D.toFun i t).1) ∧
      ∀ i p j q, (D.toFun i p).1 = (D.toFun j q).1 → D.toFun i p ≠ D.toFun j q →
        ((Dab.toFun (Fin.cast h j) q).2 < (Dab.toFun (Fin.cast h i) p).2 ↔
          ((D.toFun j q).2 < (D.toFun i p).2 ↔
            (D.toFun i p).1 ∉
              ({(a : ℝ × ℝ), (b.1.1 : ℝ × ℝ)} : Set (ℝ × ℝ))))) :
    ((conwayParams (Polynomial ℤ) X).value (ocode D) -
        (conwayParams (Polynomial ℤ) X).value (ocode Da) -
        (conwayParams (Polynomial ℤ) X).value (ocode Db) +
        (conwayParams (Polynomial ℤ) X).value (ocode Dab)).coeff 2 =
      (ε a : ℤ) * (ε b.1 : ℤ) * 0 ^ ((((ocode D).smooth a).smooth b).ncomp - 1) := by
  obtain ⟨h₁, hp₁, hs₁⟩ := ha
  obtain ⟨h₂, hp₂, hs₂⟩ := hb
  obtain ⟨h₃, hp₃, hs₃⟩ := hab
  have key := (conwayParams (Polynomial ℤ) X).value_sub_sub_add (planar_ocode D) (a := a)
    b (switchLegIso h₁ hp₁ hs₁) (switchLegIso h₂ hp₂ hs₂) (switchLegIso h₃ hp₃ hs₃)
    (fun x => (switchLegIso_isEven h₁ hp₁ hs₁ x).trans
      (by rw [Set.mem_singleton_iff]; exact not_congr Subtype.ext_iff.symm))
    (fun x => (switchLegIso_isEven h₂ hp₂ hs₂ x).trans
      (by rw [Set.mem_singleton_iff]; exact not_congr Subtype.ext_iff.symm))
    (fun x => (switchLegIso_isEven h₃ hp₃ hs₃ x).trans
      (by
        rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact and_congr (not_congr Subtype.ext_iff.symm) (not_congr Subtype.ext_iff.symm)))
  have hsa : (ocode D).sign a = ε a := sign_code a
  have hsb : (ocode D).sign b.1 = ε b.1 := sign_code b.1
  have hz : (conwayParams (Polynomial ℤ) X).z = X := rfl
  rw [key, hsa, hsb, hz,
    show ((ε a : ℤ) : Polynomial ℤ) * ((ε b.1 : ℤ) : Polynomial ℤ) * X ^ 2 *
        (conwayParams (Polynomial ℤ) X).value (((ocode D).smooth a).smooth b) =
      X ^ 2 * (C ((ε a : ℤ) * (ε b.1 : ℤ)) *
        (conwayParams (Polynomial ℤ) X).value (((ocode D).smooth a).smooth b)) by
      rw [C_mul, ← Polynomial.C_eq_intCast, ← Polynomial.C_eq_intCast, Int.cast_id, Int.cast_id]
      ring,
    coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_C_mul, coeff_zero_value_conwayParams]

end Khovanov.PlaneDiagram
