/-
The cyclic orders along twin bindings agree.
-/
import Canon.Lemmas.FloerLinks.Locality.Colourings
import Canon.Lemmas.LinkPoly.FoamEvaluation.LadderOrientation
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWalk

/-!
# Cyclic orders at twins

Along a binding with a side of the piece the facets are in the order of the left-hand rule.  The
sides of the piece have one direction in both foams, and a wall points out of the disc in both,
so that it lies on the same side of the two others.

## Main results

* `FloerLinks.Locality.not_turnsLeft_both`: directions out of a convex set are on one side.
* `FloerLinks.Locality.IsContext.corresponds_prev`: **one cyclic order**.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.OneLine Set

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'}
  {V : FoamBetween Δ Δ'}

/-- Three vectors are not met in both cyclic orders. -/
theorem rightHandOrder_not_swap {d u v w : (ℝ × ℝ) × ℝ} (h : RightHandOrder d u v w) :
    ¬ RightHandOrder d u w v := by
  have anti : ∀ x y, det3 d y x = -det3 d x y := fun x y => by simp only [det3]; ring
  intro h'
  simp only [RightHandOrder, anti u v, anti v w, anti w u] at h h'
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> linarith

/-- Directions that are no combination of two into a strictly convex set from a point off its
interior are on one side of them. -/
theorem not_turnsLeft_both (hU : StrictConvex ℝ U) {p A B : ℝ × ℝ} (hp : p ∉ interior U)
    (hA : A ∈ U) (hB : B ∈ U) {w w' : ℝ × ℝ}
    (hw : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → w ≠ α • (A - p) + β • (B - p))
    (hw' : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → w' ≠ α • (A - p) + β • (B - p)) :
    ¬ (TurnsLeft w (A - p) (B - p) ∧ TurnsLeft w' (B - p) (A - p)) := by
  rintro ⟨h, h'⟩
  set a := A - p with hadef
  set b := B - p with hbdef
  have anti : ∀ x y : ℝ × ℝ, det2 y x = -det2 x y := fun x y => by simp only [det2]; ring
  have cramer : ∀ v : ℝ × ℝ, det2 a b • v = det2 v b • a + det2 a v • b := fun v => by
    refine Prod.ext ?_ ?_ <;>
      simp only [det2, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      ring
  rcases lt_trichotomy (det2 a b) 0 with hd | hd | hd
  · obtain ⟨h₁, h₂⟩ : 0 < det2 b w ∧ 0 < det2 w a := by
      rcases h with ⟨-, q⟩ | ⟨q, -⟩ | q
      exacts [absurd q hd.not_gt, absurd q hd.not_gt, ⟨q.1, by
        rcases q with ⟨-, q⟩; exact q⟩]
    rw [anti w b] at h₁
    rw [anti a w] at h₂
    refine hw (det2 w b / det2 a b) (det2 a w / det2 a b) (div_nonneg_of_nonpos (by linarith) hd.le)
      (div_nonneg_of_nonpos (by linarith) hd.le) ?_
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← cramer,
      inv_smul_smul₀ hd.ne]
  · obtain ⟨h₁, h₂⟩ : 0 < det2 b w ∧ 0 < det2 w a := by
      rcases h with ⟨-, q⟩ | ⟨q, -⟩ | q
      exacts [absurd q hd.not_gt, absurd q hd.not_gt, q]
    -- the two directions are opposite, so the point is inner
    have ha : a ≠ 0 := fun e => by simp [e, det2] at h₂
    have hc := cramer w
    rw [hd, zero_smul] at hc
    rw [anti w b] at h₁
    rw [anti a w] at h₂
    have hAB : A ≠ B := fun e => by
      rw [hadef, e, ← hbdef, anti w b] at h₂
      linarith
    have hs : det2 w b + det2 a w < 0 := by linarith
    refine hp ?_
    have key : (det2 w b / (det2 w b + det2 a w)) • A +
        (det2 a w / (det2 w b + det2 a w)) • B = p := by
      have e : det2 w b • A + det2 a w • B = (det2 w b + det2 a w) • p := by
        rw [hadef, hbdef] at hc
        linear_combination (norm := module) -hc
      rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, e,
        inv_smul_smul₀ hs.ne]
    rw [← key]
    exact hU hA hB hAB (div_pos_of_neg_of_neg (by linarith) hs)
      (div_pos_of_neg_of_neg (by linarith) hs) (by rw [← add_div, div_self hs.ne])
  · obtain ⟨h₁, h₂⟩ : 0 < det2 a w' ∧ 0 < det2 w' b := by
      have hd' : det2 b a < 0 := by rw [anti a b]; linarith
      rcases h' with ⟨-, q⟩ | ⟨q, -⟩ | q
      exacts [absurd q hd'.not_gt, absurd q hd'.not_gt, q]
    refine hw' (det2 w' b / det2 a b) (det2 a w' / det2 a b) (div_nonneg h₂.le hd.le)
      (div_nonneg h₁.le hd.le) ?_
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← cramer,
      inv_smul_smul₀ hd.ne']

/-- About an upright direction the order is seen in the plane. -/
theorem rightHandOrder_of_upright {d u v w : (ℝ × ℝ) × ℝ} (hd : d.1 = 0) (hd₂ : d.2 ≠ 0) :
    RightHandOrder d u v w ↔
      if 0 < d.2 then TurnsLeft u.1 v.1 w.1 else TurnsLeft u.1 w.1 v.1 := by
  have h := rightHandOrder_upright hd₂ u.1 v.1 w.1 u.2 v.2 w.2
  rwa [show (((0, 0), d.2) : (ℝ × ℝ) × ℝ) = d from Prod.ext hd.symm rfl] at h

/-- The third corner of a side, seen from its head. -/
def spoke {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') (c : (ℝ × ℝ) × ℝ) (x : W.toFoam.Side) :
    (ℝ × ℝ) × ℝ :=
  W.vertex x.1 (x.2 + 2) - c

/-- The thick side and its facets in the order of the foam. -/
theorem rightHandOrder_thick (W : FoamBetween Γ Γ') {d : W.toFoam.Side}
    (hd : IsThick W.vertex W.prev d) :
    RightHandOrder (tail W.vertex d - head W.vertex d) (spoke W (head W.vertex d) d)
      (spoke W (head W.vertex d) (W.prev d))
      (spoke W (head W.vertex d) (W.prev (W.prev d))) :=
  W.embedded.2.2.2 d hd

variable {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {δ : Fin Δ.numEdges → Finset (Fin N)} {δ' : Fin Δ'.numEdges → Finset (Fin N)}

/-- The thick sides of twin bindings correspond, and the sides before them do. -/
theorem exists_thick_partner (C : IsContext U γ γ' δ δ') {T : LocalTerm N}
    (hW : T.IsRealizedBy U W) (hV : T.IsRealizedBy U V) (y : Colouring N W.toFoam)
    {s : W.toFoam.Side} {s' : V.toFoam.Side} (hs : IsLocal U W s.1) (hs' : IsTwin W V s s')
    {d : W.toFoam.Side} (hd : IsThick W.vertex W.prev d)
    (hds : edge W.vertex d = edge W.vertex s) :
    ∃ d', IsThick V.vertex V.prev d' ∧ edge V.vertex d' = edge V.vertex s' ∧
      Corresponds U W V d d' ∧ Corresponds U W V (W.prev d) (V.prev d') ∧
      Corresponds U W V (W.prev (W.prev d)) (V.prev (V.prev d')) := by
  classical
  have L := C.looksAlike hW hV
  have ea : edge W.vertex (W.prev d) = edge W.vertex s := (Foam.edge_prev hd.1).trans hds
  have eb : edge W.vertex (W.prev (W.prev d)) = edge W.vertex s :=
    (Foam.edge_prev (Foam.isBinding_prev hd.1)).trans ea
  obtain ⟨hfwd, -, hone⟩ := L.exists_corresponds y hs hs'
  obtain ⟨x₀, hx₀, c₀⟩ := hfwd d hds
  obtain ⟨x₁, hx₁, c₁⟩ := hfwd _ ea
  obtain ⟨x₂, hx₂, c₂⟩ := hfwd _ eb
  obtain ⟨hl₀, hl₁, hl₂, -⟩ := Foam.sidesAlong_of_binding (F := W.toFoam) hd.1
  have n₀₁ : x₀ ≠ x₁ := fun e => hl₀ ((hone _ _ _ _ hds ea hx₀ hx₁ c₀ c₁).1.2 e).symm
  have n₀₂ : x₀ ≠ x₂ := fun e => hl₁ ((hone _ _ _ _ hds eb hx₀ hx₂ c₀ c₂).1.2 e).symm
  have n₁₂ : x₁ ≠ x₂ := fun e => hl₂ ((hone _ _ _ _ ea eb hx₁ hx₂ c₁ c₂).1.2 e).symm
  have hsum : V.thickness (V.toFoam.facet x₀.1) =
      V.thickness (V.toFoam.facet x₁.1) + V.thickness (V.toFoam.facet x₂.1) := by
    rw [(hone _ _ _ _ hds hds hx₀ hx₀ c₀ c₀).2, (hone _ _ _ _ ea ea hx₁ hx₁ c₁ c₁).2,
      (hone _ _ _ _ eb eb hx₂ hx₂ c₂ c₂).2]
    exact W.toFoam.flow d hd
  have hb : IsBinding V.vertex x₀ := by
    change (sidesAlong V.vertex x₀).card = 3
    rw [Foam.sidesAlong_congr (F := V.toFoam) hx₀, ← card_sidesAlong_eq L y hs hs',
      ← Foam.sidesAlong_congr (F := W.toFoam) hds]
    exact hd.1
  obtain ⟨dV, ⟨hdV, hde⟩, -⟩ := Foam.existsUnique_thick (F := V.toFoam) hb
  obtain ⟨rfl, hor⟩ := eq_thick_of_sum (F := V.toFoam) hdV hde.symm
    (hx₁.trans (hx₀.symm.trans hde.symm)) (hx₂.trans (hx₀.symm.trans hde.symm)) n₀₁ n₀₂ n₁₂ hsum
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨x₀, hdV, hx₀, c₀, c₁, c₂⟩
  exfalso
  -- the other order contradicts the left-hand rule
  obtain ⟨a₁, a₂, a₃, a₄⟩ := Foam.ends_of_thick hd
  obtain ⟨b₁, b₂, b₃, b₄⟩ := Foam.ends_of_thick hdV
  have two : ∀ {u u₁ : W.toFoam.Side} {v v₁ : V.toFoam.Side}, edge W.vertex u = edge W.vertex s →
      edge W.vertex u₁ = edge W.vertex s → edge V.vertex v = edge V.vertex s' →
      Corresponds U W V u v → Corresponds U W V u₁ v₁ → ¬ IsLocal U W u.1 →
      u ≠ u₁ → IsLocal U W u₁.1 ∧ IsTwin W V u₁ v₁ := fun {u u₁ v v₁} hu hu₁ hv cu cu₁ hul hne => by
    rcases cu₁ with h | ⟨h, -⟩
    · exact h
    · exact absurd ((hone u u₁ v v hu hu₁ hv hv cu (Or.inr ⟨h,
        (cu.resolve_left fun q => hul q.1).2⟩)).1.2 rfl) hne
  have hends : tail V.vertex x₀ = tail W.vertex d ∧ head V.vertex x₀ = head W.vertex d := by
    by_cases hdl : IsLocal U W d.1
    · have ht := (c₀.resolve_right fun q => q.1 hdl).2
      exact ⟨ht.1, ht.2.1⟩
    · obtain ⟨-, ht⟩ := two hds ea hx₀ c₀ c₁ hdl hl₀.symm
      exact ⟨by rw [← b₄, ht.2.1, a₂], by rw [← b₃, ht.1, a₁]⟩
  set c := head W.vertex d
  have hWo := rightHandOrder_thick W hd
  have hVo := rightHandOrder_thick V hdV
  rw [hends.1, hends.2] at hVo
  have same : ∀ {u : W.toFoam.Side} {v : V.toFoam.Side}, IsTwin W V u v →
      spoke V c v = spoke W c u := fun h => by rw [spoke, spoke, h.2.2]
  by_cases hall : IsLocal U W d.1 ∧ IsLocal U W (W.prev d).1 ∧ IsLocal U W (W.prev (W.prev d)).1
  · rw [same (c₀.resolve_right fun q => q.1 hall.1).2,
      same (c₁.resolve_right fun q => q.1 hall.2.1).2,
      same (c₂.resolve_right fun q => q.1 hall.2.2).2] at hVo
    exact rightHandOrder_not_swap hWo hVo
  -- a wall: the edge is upright over a point of the rim
  obtain ⟨z, hz, hzl⟩ : ∃ z, edge W.vertex z = edge W.vertex s ∧ ¬ IsLocal U W z.1 := by
    simp only [not_and_or] at hall
    rcases hall with h | h | h
    exacts [⟨d, hds, h⟩, ⟨_, ea, h⟩, ⟨_, eb, h⟩]
  obtain ⟨p, hpU, hp₁, hp₂, -⟩ := isEnd_of_mixed L.walls L.strict L.arcs y hs hzl hz
  obtain ⟨-, -, hpint⟩ := wall_upright L.walls L.strict hzl (hp₁ ▸ hpU) (hp₂ ▸ hpU)
  rw [hp₁] at hpint
  have hedge : ∀ {Θ Θ' : PlaneWeb} {X : FoamBetween Θ Θ'} (u : X.toFoam.Side),
      edge X.vertex u = edge W.vertex z → (tail X.vertex u).1 = p ∧ (head X.vertex u).1 = p := by
    intro Θ Θ' X u hu
    rcases Sym2.eq_iff.1 hu with ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩ <;> simp [q₁, q₂, hp₁, hp₂]
  have e₀ : ∀ {u : V.toFoam.Side}, edge V.vertex u = edge V.vertex s' →
      edge V.vertex u = edge W.vertex z := fun h => h.trans (hs'.edge_eq.trans hz.symm)
  obtain ⟨hdp, hcp⟩ := hedge d (hds.trans hz.symm)
  have hD1 : (tail W.vertex d - c).1 = 0 := by rw [Prod.fst_sub, hdp, hcp, sub_self]
  have hD2 : (tail W.vertex d - c).2 ≠ 0 := fun e =>
    Foam.tail_ne_head d (Prod.ext (hdp.trans hcp.symm) (sub_eq_zero.1 e))
  rw [rightHandOrder_of_upright hD1 hD2] at hWo hVo
  have fstW : ∀ u, (spoke W c u).1 = (W.vertex u.1 (u.2 + 2)).1 - p := fun u => by
    rw [spoke, Prod.fst_sub, hcp]
  have fstV : ∀ u, (spoke V c u).1 = (V.vertex u.1 (u.2 + 2)).1 - p := fun u => by
    rw [spoke, Prod.fst_sub, hcp]
  -- a wall and the two sides of the piece
  have turn : ∀ {w : W.toFoam.Side} {w' : V.toFoam.Side} {u₁ u₂ : W.toFoam.Side}
      {v₁ v₂ : V.toFoam.Side}, edge W.vertex w = edge W.vertex s →
      edge W.vertex u₁ = edge W.vertex s → edge W.vertex u₂ = edge W.vertex s →
      edge V.vertex w' = edge V.vertex s' → Corresponds U W V w w' → Corresponds U W V u₁ v₁ →
      Corresponds U W V u₂ v₂ → ¬ IsLocal U W w.1 → w ≠ u₁ → w ≠ u₂ →
      ¬ (TurnsLeft (spoke W c w).1 (spoke W c u₁).1 (spoke W c u₂).1 ∧
        TurnsLeft (spoke V c w').1 (spoke V c v₂).1 (spoke V c v₁).1) := by
    intro w w' u₁ u₂ v₁ v₂ hw h₁ h₂ hw' cw cu₁ cu₂ hwl n₁ n₂
    obtain ⟨l₁, t₁⟩ := two hw h₁ hw' cw cu₁ hwl n₁
    obtain ⟨l₂, t₂⟩ := two hw h₂ hw' cw cu₂ hwl n₂
    rw [same t₁, same t₂, fstW, fstW, fstW, fstV]
    obtain ⟨q₁, q₂⟩ := hedge w (hw.trans hz.symm)
    obtain ⟨r₁, r₂⟩ := hedge w' (e₀ hw')
    refine not_turnsLeft_both L.strict hpint (l₁ _) (l₂ _) (fun α β hα hβ => ?_)
      fun α β hα hβ => ?_
    · exact ne_combination_into L.walls L.strict L.arcs hpU (exists_of_not_isLocal hwl)
        (i := w.2) (j := w.2 + 1) (l := w.2 + 2) (by omega) (by omega) (by omega) q₁ q₂ (l₁ _)
        (l₂ _) hα hβ
    · exact ne_combination_into L.walls' L.strict L.arcs' hpU
        (exists_of_not_isLocal (cw.resolve_left fun q => hwl q.1).2)
        (i := w'.2) (j := w'.2 + 1) (l := w'.2 + 2) (by omega) (by omega) (by omega) r₁ r₂ (l₁ _)
        (l₂ _) hα hβ
  by_cases hdl : IsLocal U W d.1
  · by_cases hal : IsLocal U W (W.prev d).1
    · have hbl : ¬ IsLocal U W (W.prev (W.prev d)).1 := fun h => hall ⟨hdl, hal, h⟩
      split_ifs at hWo hVo
      · exact turn eb hds ea hx₂ c₂ c₀ c₁ hbl hl₁ hl₂ ⟨hWo.rotate.rotate, hVo.rotate⟩
      · exact turn eb ea hds hx₂ c₂ c₁ c₀ hbl hl₂ hl₁ ⟨hWo.rotate, hVo.rotate.rotate⟩
    · split_ifs at hWo hVo
      · exact turn ea eb hds hx₁ c₁ c₂ c₀ hal hl₂.symm hl₀ ⟨hWo.rotate, hVo.rotate.rotate⟩
      · exact turn ea hds eb hx₁ c₁ c₀ c₂ hal hl₀ hl₂.symm ⟨hWo.rotate.rotate, hVo.rotate⟩
  · split_ifs at hWo hVo
    · exact turn hds ea eb hx₀ c₀ c₁ c₂ hdl hl₀.symm hl₁.symm ⟨hWo, hVo⟩
    · exact turn hds eb ea hx₀ c₀ c₂ c₁ hdl hl₁.symm hl₀.symm ⟨hWo, hVo⟩

/-- **One cyclic order at twins.** -/
theorem IsContext.corresponds_prev (C : IsContext U γ γ' δ δ') {T : LocalTerm N}
    (hW : T.IsRealizedBy U W) (hV : T.IsRealizedBy U V) (y : Colouring N W.toFoam)
    {s : W.toFoam.Side} {s' : V.toFoam.Side} (hs : IsLocal U W s.1) (ht : IsTwin W V s s')
    (hbind : IsBinding W.vertex s) :
    IsBinding V.vertex s' ∧ Corresponds U W V (W.prev s) (V.prev s') ∧
      Corresponds U W V (W.prev (W.prev s)) (V.prev (V.prev s')) := by
  classical
  obtain ⟨d, ⟨hd, hds⟩, -⟩ := Foam.existsUnique_thick (F := W.toFoam) hbind
  obtain ⟨d', hd', hde', c₀, c₁, c₂⟩ := exists_thick_partner C hW hV y hs ht hd hds
  have L := C.looksAlike hW hV
  obtain ⟨-, -, hone⟩ := L.exists_corresponds y hs ht
  have cs : Corresponds U W V s s' := Or.inl ⟨hs, ht⟩
  have ea : edge W.vertex (W.prev d) = edge W.vertex s := (Foam.edge_prev hd.1).trans hds
  have eb : edge W.vertex (W.prev (W.prev d)) = edge W.vertex s :=
    (Foam.edge_prev (Foam.isBinding_prev hd.1)).trans ea
  have ea' : edge V.vertex (V.prev d') = edge V.vertex s' := (Foam.edge_prev hd'.1).trans hde'
  have eb' : edge V.vertex (V.prev (V.prev d')) = edge V.vertex s' :=
    (Foam.edge_prev (Foam.isBinding_prev hd'.1)).trans ea'
  have cW : W.prev (W.prev (W.prev d)) = d := (W.toFoam.prev_of_binding d hd.1).2.2
  have cV : V.prev (V.prev (V.prev d')) = d' := (V.toFoam.prev_of_binding d' hd'.1).2.2
  refine ⟨?_, ?_⟩
  · change (sidesAlong V.vertex s').card = 3
    rw [← Foam.sidesAlong_congr (F := V.toFoam) hde']
    exact hd'.1
  have hm : s ∈ sidesAlong W.vertex d := Foam.mem_sidesAlong.2 hds.symm
  rw [(Foam.sidesAlong_of_binding (F := W.toFoam) hd.1).2.2.2] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h <;> subst h
  · obtain rfl : s' = d' := (hone _ _ _ _ rfl rfl rfl hde' cs c₀).1.1 rfl
    exact ⟨c₁, c₂⟩
  · obtain rfl : s' = V.prev d' := (hone _ _ _ _ rfl rfl rfl ea' cs c₁).1.1 rfl
    rw [cW, cV]
    exact ⟨c₂, c₀⟩
  · obtain rfl : s' = V.prev (V.prev d') := (hone _ _ _ _ rfl rfl rfl eb' cs c₂).1.1 rfl
    rw [cW, cV]
    exact ⟨c₀, c₁⟩

end FloerLinks.Locality

end
