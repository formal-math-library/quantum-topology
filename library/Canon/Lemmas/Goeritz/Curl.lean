/-
The corner form of a diagram and the erasure of a curl.
-/
import Canon.Lemmas.Goeritz.Erase

/-!
# The corner form and a curl

A curl of a diagram code `D` is a crossing at which an arc joins a dart `d` to the next dart
`D.rot d`.  The face inside the curl has this one corner, and a function that is constant around
the faces takes equal values at the two corners `d` and `D.opp d` beside the curl.  Pulling the
strand straight through the crossing removes the inner face, merges the two faces at the
corners `D.rot d` and `D.rot (D.opp d)`, and removes the four corners from the corner form.

`Goeritz.sig_curl` compares the two signatures: they differ by the weight of the corner `d`.  The
comparison is made on the darts of `D` alone, the smaller diagram being replaced by the map
`v ↦ D.rot (D.edge (if v.1 ∈ [d.1] then D.rot v else v))`, whose invariant functions are the
functions on the faces of the diagram without the curl.  With the description of the corner
signature of a diagram with erased crossings this gives `Goeritz.cornerSig_of_addsCurl`: a
positive curl lowers the signature of the corner form by one, a negative curl raises it by one.

The proof is given first for four points `t0`, `t1`, `t2`, `t3` of a finite set carrying maps
with the incidences of a curl (`Goeritz.sig_restrict_curl_of_pos`,
`Goeritz.sig_restrict_curl_of_neg`).
-/

open QuadraticMap Module

namespace Goeritz

section Abstract

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The curl lemma for a positive weight.  Let `t0`, `t1`, `t2`, `t3` be four different points
of a finite set, permuted cyclically by an injective map `r`, let `e` be an involution with
`e t0 = t1`, and let `o` exchange `t0` with `t2` and `t1` with `t3` and keep the other points
apart from these four.  If the weights at `t1` and `t3` are equal and positive, the form
`sqForm o w` on the functions invariant under `r ∘ e` has signature one more than the form with
the weights of the four points set to zero on the functions invariant under the map that first
applies `r` at the four points and then `r ∘ e`. -/
theorem sig_restrict_curl_of_pos (e r o : H → H) (w : H → ℝ) (p : H → Prop)
    [DecidablePred p] (t0 t1 t2 t3 : H)
    (hp : ∀ v, p v ↔ v = t0 ∨ v = t1 ∨ v = t2 ∨ v = t3)
    (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h03 : t0 ≠ t3) (h12 : t1 ≠ t2) (h13 : t1 ≠ t3)
    (h23 : t2 ≠ t3) (hr : Function.Injective r)
    (hr0 : r t0 = t1) (hr1 : r t1 = t2) (hr2 : r t2 = t3) (hr3 : r t3 = t0)
    (he : Function.Involutive e) (he0 : e t0 = t1)
    (ho0 : o t0 = t2) (ho1 : o t1 = t3) (ho2 : o t2 = t0) (ho3 : o t3 = t1)
    (hop : ∀ v, ¬ p v → ¬ p (o v)) (hw : w t3 = w t1) (hpos : 0 < w t1) :
    sig ((sqForm o w).restrict (invSpace fun v => r (e v))) =
      sig ((sqForm o fun v => if p v then 0 else w v).restrict
        (invSpace fun v => r (e (if p v then r v else v)))) + 1 := by
  classical
  set F : H → H := fun v => r (e v) with hF
  set F'' : H → H := fun v => r (e (if p v then r v else v)) with hF''
  set W'' : H → ℝ := fun v => if p v then 0 else w v with hW''
  set lam : H → H := fun v => if v = t2 then t3 else if v = t1 then t0 else v with hlam
  set mu : H → H := fun v => if v = t2 then t0 else if v = t1 then t0 else v with hmu
  have hp0 : p t0 := (hp t0).2 (Or.inl rfl)
  have hp1 : p t1 := (hp t1).2 (Or.inr (Or.inl rfl))
  have hp2 : p t2 := (hp t2).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hp3 : p t3 := (hp t3).2 (Or.inr (Or.inr (Or.inr rfl)))
  have he1 : e t1 = t0 := by rw [← he0, he t0]
  have hF0 : F t0 = t2 := by simp only [hF, he0, hr1]
  have hF1 : F t1 = t1 := by simp only [hF, he1, hr0]
  have hF''0 : F'' t0 = t1 := by simp only [hF'', if_pos hp0, hr0, he1]
  have hF''3 : F'' t3 = t2 := by simp only [hF'', if_pos hp3, hr3, he0, hr1]
  have hF''1 : F'' t1 = F t2 := by simp only [hF'', hF, if_pos hp1, hr1]
  have hF''2 : F'' t2 = F t3 := by simp only [hF'', hF, if_pos hp2, hr2]
  have hF''off : ∀ v, ¬ p v → F'' v = F v := fun v hv => by simp only [hF'', hF, if_neg hv]
  have hFeq1 : ∀ v, F v = t1 ↔ v = t1 := by
    intro v
    constructor
    · intro h
      have h' : e v = t0 := hr (by rw [hr0]; exact h)
      rw [← he v, h', he0]
    · rintro rfl
      exact hF1
  have hFeq2 : ∀ v, F v = t2 ↔ v = t0 := by
    intro v
    constructor
    · intro h
      have h' : e v = t1 := hr (by rw [hr1]; exact h)
      rw [← he v, h', he1]
    · rintro rfl
      exact hF0
  have hlam_of : ∀ v, v ≠ t2 → v ≠ t1 → lam v = v := fun v h2 h1 => by
    simp only [hlam, if_neg h2, if_neg h1]
  have hmu_of : ∀ v, v ≠ t2 → v ≠ t1 → mu v = v := fun v h2 h1 => by
    simp only [hmu, if_neg h2, if_neg h1]
  have hlam2 : lam t2 = t3 := by simp only [hlam, if_true]
  have hlam1 : lam t1 = t0 := by simp only [hlam, if_neg h12, if_true]
  have hmu2 : mu t2 = t0 := by simp only [hmu, if_true]
  have hmu1 : mu t1 = t0 := by simp only [hmu, if_neg h12, if_true]
  have hlam0 : lam t0 = t0 := hlam_of t0 h02 h01
  have hlam3 : lam t3 = t3 := hlam_of t3 (Ne.symm h23) (Ne.symm h13)
  have hmu0 : mu t0 = t0 := hmu_of t0 h02 h01
  have hmu3 : mu t3 = t3 := hmu_of t3 (Ne.symm h23) (Ne.symm h13)
  have hoff : ∀ v, ¬ p v → v ≠ t0 ∧ v ≠ t1 ∧ v ≠ t2 ∧ v ≠ t3 := by
    intro v hv
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
      first | exact hv hp0 | exact hv hp1 | exact hv hp2 | exact hv hp3
  -- values of `F` at the points off the crossing and at `t2`, `t3` are fixed by `lam`, `mu`
  have hFfix : ∀ v, v ≠ t0 → v ≠ t1 → F v ≠ t2 ∧ F v ≠ t1 := by
    intro v h0 h1
    exact ⟨fun h => h0 ((hFeq2 v).1 h), fun h => h1 ((hFeq1 v).1 h)⟩
  -- (i)
  have h_i : ∀ x ∈ invSpace F, x ∘ lam ∈ invSpace F'' := by
    intro x hx v
    have hx' : ∀ u, x (F u) = x u := hx
    change x (lam (F'' v)) = x (lam v)
    by_cases hv : p v
    · rcases (hp v).1 hv with h | h | h | h <;> rw [h]
      · rw [hF''0, hlam1, hlam0]
      · rw [hF''1, hlam1, hlam_of _ (hFfix t2 (Ne.symm h02) (Ne.symm h12)).1
          (hFfix t2 (Ne.symm h02) (Ne.symm h12)).2, hx', ← hF0, hx']
      · rw [hF''2, hlam2, hlam_of _ (hFfix t3 (Ne.symm h03) (Ne.symm h13)).1
          (hFfix t3 (Ne.symm h03) (Ne.symm h13)).2, hx']
      · rw [hF''3, hlam2, hlam3]
    · obtain ⟨n0, n1, n2, n3⟩ := hoff v hv
      rw [hF''off v hv, hlam_of v n2 n1, hlam_of _ (hFfix v n0 n1).1 (hFfix v n0 n1).2, hx']
  -- (ii)
  have h_ii : ∀ y ∈ invSpace F'', y ∘ mu ∈ invSpace F ∧ (y ∘ mu) ∘ lam = y := by
    intro y hy
    have hy' : ∀ u, y (F'' u) = y u := hy
    have hy10 : y t1 = y t0 := by rw [← hF''0, hy']
    have hy23 : y t2 = y t3 := by rw [← hF''3, hy']
    constructor
    · intro v
      change y (mu (F v)) = y (mu v)
      by_cases hv : p v
      · rcases (hp v).1 hv with h | h | h | h <;> rw [h]
        · rw [hF0, hmu2, hmu0]
        · rw [hF1, hmu1]
        · rw [hmu_of _ (hFfix t2 (Ne.symm h02) (Ne.symm h12)).1
            (hFfix t2 (Ne.symm h02) (Ne.symm h12)).2, ← hF''1, hy', hmu2, hy10]
        · rw [hmu_of _ (hFfix t3 (Ne.symm h03) (Ne.symm h13)).1
            (hFfix t3 (Ne.symm h03) (Ne.symm h13)).2, ← hF''2, hy', hmu3, hy23]
      · obtain ⟨n0, n1, n2, n3⟩ := hoff v hv
        rw [hmu_of v n2 n1, hmu_of _ (hFfix v n0 n1).1 (hFfix v n0 n1).2, ← hF''off v hv, hy']
    · funext v
      change y (mu (lam v)) = y v
      by_cases h2 : v = t2
      · rw [h2, hlam2, hmu3, hy23]
      · by_cases h1 : v = t1
        · rw [h1, hlam1, hmu0, hy10]
        · rw [hlam_of v h2 h1, hmu_of v h2 h1]
  -- (iii)
  have h_iii : ∀ x ∈ invSpace F,
      sqForm o w x = sqForm o W'' (x ∘ lam) + 2 * w t1 * (x t1 - x t3) ^ 2 := by
    intro x hx
    have hx20 : x t2 = x t0 := by rw [← hF0]; exact hx t0
    rw [sqForm_apply, sqForm_apply]
    have hfilter : Finset.univ.filter p = {t0, t1, t2, t3} := by
      ext v
      simp [hp]
    have h1 : ∑ v, W'' v * ((x ∘ lam) v - (x ∘ lam) (o v)) ^ 2 =
        ∑ v ∈ Finset.univ.filter (fun v => ¬ p v), w v * (x v - x (o v)) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : p v
      · rw [if_neg (not_not.mpr hv)]
        simp only [hW'', if_pos hv, zero_mul]
      · obtain ⟨n0, n1, n2, n3⟩ := hoff v hv
        obtain ⟨m0, m1, m2, m3⟩ := hoff (o v) (hop v hv)
        rw [if_pos hv]
        simp only [hW'', if_neg hv, Function.comp_apply, hlam_of v n2 n1, hlam_of (o v) m2 m1]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ p, hfilter]
    have h2 : ∑ v ∈ ({t0, t1, t2, t3} : Finset H), w v * (x v - x (o v)) ^ 2 =
        2 * w t1 * (x t1 - x t3) ^ 2 := by
      rw [Finset.sum_insert (by simp [h01, h02, h03]), Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton, ho0, ho1, ho2, ho3, hx20, hw]
      ring
    rw [h2]
    ring
  -- the vector that the second form does not see
  let b : H → ℝ := fun v => if v = t1 then 1 else 0
  have hb : b ∈ invSpace F := by
    intro v
    change (if F v = t1 then (1 : ℝ) else 0) = if v = t1 then 1 else 0
    simp only [hFeq1]
  have hblam : b ∘ lam = 0 := by
    funext v
    change (if lam v = t1 then (1 : ℝ) else 0) = 0
    have : lam v ≠ t1 := by
      by_cases h2 : v = t2
      · rw [h2, hlam2]; exact Ne.symm h13
      · by_cases h1 : v = t1
        · rw [h1, hlam1]; exact h01
        · rw [hlam_of v h2 h1]; exact h1
    rw [if_neg this]
  let f : (H → ℝ) →ₗ[ℝ] (H → ℝ) := LinearMap.funLeft ℝ ℝ lam
  have hf : ∀ x, f x = x ∘ lam := fun x => rfl
  let l : (invSpace F) →ₗ[ℝ] ℝ :=
    ((LinearMap.proj t1 : (H → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj t3) ∘ₗ
      (invSpace F).subtype
  have hl : ∀ x : invSpace F, l x = (x : H → ℝ) t1 - (x : H → ℝ) t3 := fun x => rfl
  have key := sig_add_sq_of_pos ((sqForm o w).restrict (invSpace F))
    (((sqForm o W'').comp f).restrict (invSpace F)) l ⟨b, hb⟩
    (by
      rw [hl]
      change (if t1 = t1 then (1 : ℝ) else 0) - (if t3 = t1 then (1 : ℝ) else 0) ≠ 0
      rw [if_pos rfl, if_neg (Ne.symm h13)]
      norm_num)
    (by
      intro v t
      simp only [restrict_apply, comp_apply]
      congr 1
      rw [hf, hf]
      funext u
      have := congrFun hblam u
      simp only [Function.comp_apply, Pi.zero_apply] at this
      simp [this])
    (s := 2 * w t1) (by positivity)
    (by
      intro v
      simp only [restrict_apply, comp_apply, hl, hf]
      exact h_iii v v.2)
  rw [key, sig_restrict_comp_of_surjOn (sqForm o W'') f (invSpace F) (invSpace F'') h_i
    (fun y hy => ⟨y ∘ mu, (h_ii y hy).1, (h_ii y hy).2⟩)]

/-- The curl lemma for a negative weight: under the assumptions of
`Goeritz.sig_restrict_curl_of_pos`, but with a negative weight at `t1` and `t3`, the first
signature is one less than the second. -/
theorem sig_restrict_curl_of_neg (e r o : H → H) (w : H → ℝ) (p : H → Prop)
    [DecidablePred p] (t0 t1 t2 t3 : H)
    (hp : ∀ v, p v ↔ v = t0 ∨ v = t1 ∨ v = t2 ∨ v = t3)
    (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h03 : t0 ≠ t3) (h12 : t1 ≠ t2) (h13 : t1 ≠ t3)
    (h23 : t2 ≠ t3) (hr : Function.Injective r)
    (hr0 : r t0 = t1) (hr1 : r t1 = t2) (hr2 : r t2 = t3) (hr3 : r t3 = t0)
    (he : Function.Involutive e) (he0 : e t0 = t1)
    (ho0 : o t0 = t2) (ho1 : o t1 = t3) (ho2 : o t2 = t0) (ho3 : o t3 = t1)
    (hop : ∀ v, ¬ p v → ¬ p (o v)) (hw : w t3 = w t1) (hneg : w t1 < 0) :
    sig ((sqForm o w).restrict (invSpace fun v => r (e v))) =
      sig ((sqForm o fun v => if p v then 0 else w v).restrict
        (invSpace fun v => r (e (if p v then r v else v)))) - 1 := by
  have h := sig_restrict_curl_of_pos e r o (fun v => -w v) p t0 t1 t2 t3 hp h01 h02 h03 h12 h13
    h23 hr hr0 hr1 hr2 hr3 he he0 ho0 ho1 ho2 ho3 hop (by rw [hw]) (by linarith)
  have e1 : sqForm o (fun v => -w v) = -sqForm o w := by
    ext x
    simp only [sqForm_apply, neg_apply, neg_mul, Finset.sum_neg_distrib]
  have e2 : (sqForm o fun v => if p v then 0 else -w v) =
      -(sqForm o fun v => if p v then 0 else w v) := by
    ext x
    simp only [sqForm_apply, neg_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split <;> ring
  have e3 : ∀ (Q : QuadraticForm ℝ (H → ℝ)) (U : Submodule ℝ (H → ℝ)),
      (-Q).restrict U = -(Q.restrict U) := fun Q U => by
    ext x
    rfl
  rw [e1, e2, e3, e3, sig_neg, sig_neg] at h
  omega

end Abstract

open Diagram

/-- A dart at the crossing of a dart `d` is `d` or one of its three rotations. -/
theorem eq_or_eq_rot_of_fst_eq {D : PD} {d v : D.Dart} (hv : v.1 = d.1) :
    v = d ∨ v = D.rot d ∨ v = D.rot (D.rot d) ∨ v = D.rot (D.rot (D.rot d)) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := v
  change c' = c at hv
  subst hv
  have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by
    decide
  rcases key i j with h | h | h | h
  · exact Or.inl (Prod.ext rfl h)
  · exact Or.inr (Or.inl (Prod.ext rfl h))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl h)))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl h)))

/-- Erasing a curl changes the signature of the corner form by the weight of the corner inside
the curl.  On the left is the signature of the corner form of `D` with the corners at the
crossing of the curl left out, on the functions that are constant around the faces of `D` with
the strand pulled straight through this crossing. -/
theorem sig_curl (D : PD) (d : D.Dart) (h : D.edge d = D.rot d) :
    sig ((sqForm D.opp (fun v => if v.1 ∈ [d.1] then 0 else wt D v)).restrict
      (invSpace fun v => D.rot (D.edge (if v.1 ∈ [d.1] then D.rot v else v)))) =
      cornerSig D + (if D.isOver d then -1 else 1) := by
  have k1 : ∀ i : ZMod 4,
      i ≠ i + 1 ∧ i ≠ i + 1 + 1 ∧ i ≠ i + 1 + 1 + 1 ∧ i + 1 + 1 + 1 + 1 = i := by
    decide
  have hne1 : ∀ v : D.Dart, v ≠ D.rot v := fun v hv => (k1 v.2).1 (congrArg Prod.snd hv)
  have hne2 : ∀ v : D.Dart, v ≠ D.rot (D.rot v) := fun v hv =>
    (k1 v.2).2.1 (congrArg Prod.snd hv)
  have hne3 : ∀ v : D.Dart, v ≠ D.rot (D.rot (D.rot v)) := fun v hv =>
    (k1 v.2).2.2.1 (congrArg Prod.snd hv)
  have hrot4 : ∀ v : D.Dart, D.rot (D.rot (D.rot (D.rot v))) = v := fun v =>
    Prod.ext rfl (k1 v.2).2.2.2
  have hp : ∀ v : D.Dart, v.1 ∈ [d.1] ↔
      v = d ∨ v = D.rot d ∨ v = D.rot (D.rot d) ∨ v = D.rot (D.rot (D.rot d)) := by
    intro v
    rw [List.mem_singleton]
    constructor
    · exact eq_or_eq_rot_of_fst_eq
    · rintro (rfl | rfl | rfl | rfl) <;> rfl
  have hop : ∀ v : D.Dart, ¬ v.1 ∈ [d.1] → ¬ (D.opp v).1 ∈ [d.1] := fun v hv => hv
  have hw : wt D (D.rot (D.rot (D.rot d))) = wt D (D.rot d) := by
    rw [wt_rot, wt_rot, neg_neg]
  have hwd : wt D (D.rot d) = if D.isOver d then 1 else -1 := by
    rw [wt_rot]
    unfold wt
    split <;> norm_num
  have hcs : cornerSig D = sig ((sqForm D.opp (wt D)).restrict
      (invSpace fun v => D.rot (D.edge v))) := rfl
  by_cases hov : D.isOver d = true
  · rw [if_pos hov] at hwd ⊢
    have key := sig_restrict_curl_of_pos D.edge D.rot D.opp (wt D) (fun v => v.1 ∈ [d.1])
      d (D.rot d) (D.rot (D.rot d)) (D.rot (D.rot (D.rot d))) hp (hne1 d) (hne2 d) (hne3 d)
      (hne1 _) (hne2 _) (hne1 _) D.rotPerm.injective rfl rfl rfl (hrot4 d) D.edge_edge h
      (D.rot_rot d).symm (D.rot_rot _).symm (by rw [D.rot_rot, D.opp_opp])
      (by rw [D.rot_rot, D.opp_opp]) hop hw (by rw [hwd]; norm_num)
    rw [hcs, key]
    ring
  · rw [if_neg hov] at hwd ⊢
    have key := sig_restrict_curl_of_neg D.edge D.rot D.opp (wt D) (fun v => v.1 ∈ [d.1])
      d (D.rot d) (D.rot (D.rot d)) (D.rot (D.rot (D.rot d))) hp (hne1 d) (hne2 d) (hne3 d)
      (hne1 _) (hne2 _) (hne1 _) D.rotPerm.injective rfl rfl rfl (hrot4 d) D.edge_edge h
      (D.rot_rot d).symm (D.rot_rot _).symm (by rw [D.rot_rot, D.opp_opp])
      (by rw [D.rot_rot, D.opp_opp]) hop hw (by rw [hwd]; norm_num)
    rw [hcs, key]
    ring

/-- Adding a curl to a diagram changes the signature of the corner form by one: it drops by one
for a positive curl and rises by one for a negative curl. -/
theorem cornerSig_of_addsCurl {positive : Bool} {D D' : PD} (h : PD.AddsCurl positive D D') :
    cornerSig D' = cornerSig D - (if positive then 1 else -1) := by
  obtain ⟨d, hd, hov, hE⟩ := h
  have h1 := cornerSig_eq_of_erases hE (List.nodup_singleton _)
  have h2 := sig_curl D' d hd
  rw [← h1, hov] at h2
  cases positive
  · simp only [Bool.not_false, if_true] at h2
    simp only [Bool.false_eq_true, if_false]
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, if_false] at h2
    simp only [if_true]
    omega

end Goeritz
