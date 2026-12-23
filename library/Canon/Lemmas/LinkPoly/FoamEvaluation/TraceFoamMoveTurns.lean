/-
The bindings of a foam of slanted walls.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamMovePoints
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelTurns
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoam

/-!
# Bindings of slanted walls

A binding of the straight foam of a web stands over a point of the web in one layer.  When a move
that respects levels is applied, the walls at it lean, but seen along it each pair on one side of
the level keeps its order, so the right-hand rule still holds.

* `GlFoam.stripOver_side`: the ends of the sides of the rim of a wall.
* `GlFoam.straightFoam_upright`: a binding stands over a point in one layer.
* `GlFoam.IsLevelMove.rightHandOrder_movePerm`: the rule at a moved binding.
-/

namespace GlFoam

open Triangulation

/-- The ends of a side of a rim: two at one height, or those over one end of the segment. -/
theorem stripOver_side (Γ : PlaneWeb) (e : Fin Γ.numEdges) (q : Fin 4) (z z' : ℝ) :
    Γ.stripOver id id z z' e q 2 = (Γ.segmentMiddle e, (z + z') / 2) ∧
    ((∃ A B w, Γ.stripOver id id z z' e q 0 = (A, w) ∧ Γ.stripOver id id z z' e q 1 = (B, w) ∧
        (1 / 2 : ℝ) • (A + B) = Γ.segmentMiddle e) ∨
      ∃ p r, ((p = Γ.head e ∧ r = Γ.tail e) ∨ (p = Γ.tail e ∧ r = Γ.head e)) ∧
        s(Γ.stripOver id id z z' e q 0, Γ.stripOver id id z z' e q 1) = s((p, z), (p, z'))) := by
  refine ⟨Prod.ext (show (1 / 4 : ℝ) • _ = _ by
    simp only [PlaneWeb.segmentMiddle, id_eq]; module) rfl, ?_⟩
  fin_cases q
  · exact Or.inl ⟨Γ.head e, Γ.tail e, z, rfl, rfl, by
      simp only [PlaneWeb.segmentMiddle]; module⟩
  · exact Or.inr ⟨Γ.tail e, Γ.head e, Or.inr ⟨rfl, rfl⟩, rfl⟩
  · exact Or.inl ⟨Γ.tail e, Γ.head e, z', rfl, rfl, rfl⟩
  · exact Or.inr ⟨Γ.head e, Γ.tail e, Or.inl ⟨rfl, rfl⟩, Sym2.eq_swap⟩

/-- Vectors in one upright plane have no right-hand order about a level direction in it. -/
theorem not_rightHandOrder_level (A B : ℝ × ℝ) (w u v t : ℝ) :
    ¬ RightHandOrder (((A, w) : (ℝ × ℝ) × ℝ) - (B, w)) (((1 / 2 : ℝ) • (A + B), u) - (B, w))
      (((1 / 2 : ℝ) • (A + B), v) - (B, w)) (((1 / 2 : ℝ) • (A + B), t) - (B, w)) := by
  have key : ∀ u v : ℝ, det3 (((A, w) : (ℝ × ℝ) × ℝ) - (B, w))
      (((1 / 2 : ℝ) • (A + B), u) - (B, w)) (((1 / 2 : ℝ) • (A + B), v) - (B, w)) = 0 := by
    intro u v
    simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  simp only [RightHandOrder, key]
  simp

/-- A thick side of the straight foam stands over a point in one layer, with the centres of the
walls of the three segments at it. -/
theorem straightFoam_upright (Γ : PlaneWeb) (s : Fin (subdivisionSize Γ Γ) × Fin 3)
    (hs : IsThick (subdivisionVertex Γ Γ id false)
      (rightHandNext (subdivisionVertex Γ Γ id false)) s) :
    ∃ (l : Fin 3) (p : ℝ × ℝ) (e : Fin 3 → Fin Γ.numEdges) (r : Fin 3 → ℝ × ℝ),
      (∀ a, (p = Γ.head (e a) ∧ r a = Γ.tail (e a)) ∨ (p = Γ.tail (e a) ∧ r a = Γ.head (e a))) ∧
      s(Triangulation.tail (subdivisionVertex Γ Γ id false) s,
          Triangulation.head (subdivisionVertex Γ Γ id false) s) =
        s((p, moveLevel l.castSucc), (p, moveLevel l.succ)) ∧
      ∀ a, (fun x : Fin (subdivisionSize Γ Γ) × Fin 3 =>
          subdivisionVertex Γ Γ id false x.1 (x.2 + 2))
        (![s, rightHandNext (subdivisionVertex Γ Γ id false) s,
          rightHandNext (subdivisionVertex Γ Γ id false)
            (rightHandNext (subdivisionVertex Γ Γ id false) s)] a) =
        (Γ.segmentMiddle (e a), (moveLevel l.castSucc + moveLevel l.succ) / 2) := by
  classical
  set V := subdivisionVertex Γ Γ id false with hV
  set F := (IsSubdivision.refl Γ).straightFoam false
  set nx := rightHandNext V
  have horder : RightHandOrder (Triangulation.tail V s - Triangulation.head V s)
      (V s.1 (s.2 + 2) - Triangulation.head V s)
      (V (nx s).1 ((nx s).2 + 2) - Triangulation.head V s)
      (V (nx (nx s)).1 ((nx (nx s)).2 + 2) - Triangulation.head V s) :=
    ((IsSubdivision.refl Γ).straightFoam_isEmbedded false).2.2.2 s hs
  have hb₁ : edge V (nx s) = edge V s := (F.prev_of_binding s hs.1).1
  have hbind : IsBinding V (nx s) := by
    have := hs.1
    unfold IsBinding sidesAlong at *
    rwa [hb₁]
  have hb₂ : edge V (nx (nx s)) = edge V s := (F.prev_of_binding _ hbind).1.trans hb₁
  set x : Fin 3 → Fin (subdivisionSize Γ Γ) × Fin 3 := ![s, nx s, nx (nx s)]
  have hx : ∀ a, edge V (x a) = edge V s := fun a => by
    fin_cases a
    exacts [rfl, hb₁, hb₂]
  -- the sides at the binding are sides of rims
  have rim : ∀ a, ∃ i, x a = (subdivisionCell Γ Γ i, 0) := by
    intro a
    obtain ⟨i, hi⟩ := (subdivisionCell Γ Γ).surjective (x a).1
    refine ⟨i, Prod.ext hi.symm ?_⟩
    by_contra hk
    obtain ⟨s', hsp, hne, -⟩ := (IsSubdivision.refl Γ).spoke_pair (rev := false) i hk
    have hcard := hs.1
    unfold IsBinding at hcard
    rw [show sidesAlong V s = sidesAlong V (subdivisionCell Γ Γ i, (x a).2) by
      rw [hi]; unfold sidesAlong; rw [hx a], hsp, Finset.card_pair hne] at hcard
    omega
  choose i hi using rim
  have hvert : ∀ a k, V (x a).1 k = Γ.stripOver id id (moveLevel (moveCell Γ (i a)).1.castSucc)
      (moveLevel (moveCell Γ (i a)).1.succ) (moveCell Γ (i a)).2.1 (moveCell Γ (i a)).2.2 k :=
    fun a k => by
      rw [hi a]
      exact congrFun (straightVertex_eq (i a)) k
  have hends : ∀ a, s(V (x a).1 0, V (x a).1 1) =
      s(Triangulation.tail V s, Triangulation.head V s) := fun a => by
    have := hx a
    rw [hi a] at this ⊢
    exact this
  have hapex : ∀ a, V (x a).1 ((x a).2 + 2) = V (x a).1 2 := fun a => by rw [hi a]; rfl
  have hlt : ∀ a : Fin 3, moveLevel (moveCell Γ (i a)).1.castSucc <
      moveLevel (moveCell Γ (i a)).1.succ := fun a => moveLevel_lt _
  have hup : ∀ a, ∃ p r, ((p = Γ.head (moveCell Γ (i a)).2.1 ∧ r = Γ.tail (moveCell Γ (i a)).2.1) ∨
      (p = Γ.tail (moveCell Γ (i a)).2.1 ∧ r = Γ.head (moveCell Γ (i a)).2.1)) ∧
      s(Triangulation.tail V s, Triangulation.head V s) =
        s((p, moveLevel (moveCell Γ (i a)).1.castSucc),
          (p, moveLevel (moveCell Γ (i a)).1.succ)) := by
    intro a
    rcases (stripOver_side Γ _ _ _ _).2 with ⟨A, B, w, hA, hB, -⟩ | ⟨p, r, hpr, he⟩
    swap
    · exact ⟨p, r, hpr, by rw [← hends a, hvert, hvert, he]⟩
    -- a binding at one height has all centres in one upright plane
    exfalso
    have hAB : s(Triangulation.tail V s, Triangulation.head V s) = s((A, w), (B, w)) := by
      rw [← hends a, hvert, hvert, hA, hB]
    have hflat : ∀ b, ∃ t, V (x b).1 ((x b).2 + 2) = ((1 / 2 : ℝ) • (A + B), t) := by
      intro b
      obtain ⟨hc, ⟨A', B', w', hA', hB', hmid⟩ | ⟨p, r, -, he⟩⟩ :=
        stripOver_side Γ (moveCell Γ (i b)).2.1 (moveCell Γ (i b)).2.2
          (moveLevel (moveCell Γ (i b)).1.castSucc) (moveLevel (moveCell Γ (i b)).1.succ)
      · have hsum : A + B = A' + B' := by
          have hb := hends b
          rw [hvert, hvert, hA', hB', hAB, Sym2.eq_iff] at hb
          rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [Prod.mk.injEq] at h₁ h₂
          · rw [h₁.1, h₂.1]
          · rw [h₁.1, h₂.1, add_comm]
        exact ⟨_, by rw [hapex, hvert, hc, ← hmid, hsum]⟩
      · have hb := hends b
        rw [hvert, hvert, he, hAB, Sym2.eq_iff] at hb
        have := hlt b
        rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [Prod.mk.injEq] at h₁ h₂ <;>
          linarith [h₁.2, h₂.2]
    obtain ⟨⟨t₀, f₀⟩, ⟨t₁, f₁⟩, ⟨t₂, f₂⟩⟩ := And.intro (hflat 0) (And.intro (hflat 1) (hflat 2))
    rw [show V s.1 (s.2 + 2) = _ from f₀, show V (nx s).1 ((nx s).2 + 2) = _ from f₁,
      show V (nx (nx s)).1 ((nx (nx s)).2 + 2) = _ from f₂] at horder
    rcases Sym2.eq_iff.1 hAB with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at horder
    · exact not_rightHandOrder_level A B w _ _ _ horder
    · rw [add_comm A B] at horder
      exact not_rightHandOrder_level B A w _ _ _ horder
  choose p r hpr hup using hup
  have same : ∀ a, p a = p 0 ∧ (moveCell Γ (i a)).1 = (moveCell Γ (i 0)).1 := by
    intro a
    have hb := (hup a).symm.trans (hup 0)
    have h₀ := hlt a
    have h₁ := hlt 0
    rcases Sym2.eq_iff.1 hb with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> simp only [Prod.mk.injEq] at e₁ e₂
    · refine ⟨e₁.1, Fin.castSucc_injective _ (Fin.ext ?_)⟩
      have := e₁.2
      simp only [moveLevel] at this
      exact_mod_cast (div_left_inj' (by norm_num : (3 : ℝ) ≠ 0)).1 this
    · linarith [e₁.2, e₂.2]
  refine ⟨(moveCell Γ (i 0)).1, p 0, fun a => (moveCell Γ (i a)).2.1, r,
    fun a => (same a).1 ▸ hpr a, hup 0, fun a => ?_⟩
  show V (x a).1 ((x a).2 + 2) = _
  rw [hapex, hvert, (stripOver_side Γ _ _ _ _).1, (same a).2]

namespace IsLevelMove

open PlaneWeb (level lowEnd highEnd low_high_cases ext_level)

variable {Γ Γ' : PlaneWeb} {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges} {f : ℝ × ℝ → ℝ × ℝ} {ε : ℝ}
  (h : IsLevelMove Γ Γ' σ f ε)
include h

/-- A segment from `p` lies on one side of it, and another on the same side ends at one level
with it. -/
theorem level_other {e e' : Fin Γ.numEdges} {p r r' : ℝ × ℝ}
    (he : (p = Γ.head e ∧ r = Γ.tail e) ∨ (p = Γ.tail e ∧ r = Γ.head e))
    (he' : (p = Γ.head e' ∧ r' = Γ.tail e') ∨ (p = Γ.tail e' ∧ r' = Γ.head e')) :
    p ∈ Γ.points ∧ r ∈ Γ.points ∧ level ε r ≠ level ε p ∧
      (0 < (level ε r - level ε p) * (level ε r' - level ε p) → level ε r = level ε r') := by
  have hne : ∀ {a : Fin Γ.numEdges} {p r : ℝ × ℝ},
      (p = Γ.head a ∧ r = Γ.tail a) ∨ (p = Γ.tail a ∧ r = Γ.head a) →
      p ∈ Γ.points ∧ r ∈ Γ.points ∧ level ε r ≠ level ε p ∧
        ∀ x ∈ Γ.points, ¬(level ε p < level ε x ∧ level ε x < level ε r) ∧
          ¬(level ε r < level ε x ∧ level ε x < level ε p) := by
    rintro a p r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨PlaneWeb.head_mem_points a, PlaneWeb.tail_mem_points a, h.level_ne a, fun x hx =>
        ⟨fun k => h.consecutive a x hx (Or.inr k), fun k => h.consecutive a x hx (Or.inl k)⟩⟩
    · exact ⟨PlaneWeb.tail_mem_points a, PlaneWeb.head_mem_points a, (h.level_ne a).symm,
        fun x hx =>
        ⟨fun k => h.consecutive a x hx (Or.inl k), fun k => h.consecutive a x hx (Or.inr k)⟩⟩
  obtain ⟨mp, mr, hr, hout⟩ := hne he
  obtain ⟨-, mr', -, hout'⟩ := hne he'
  refine ⟨mp, mr, hr, fun hpos => ?_⟩
  rcases lt_trichotomy (level ε r) (level ε r') with hlt | heq | hgt
  · rcases lt_or_gt_of_ne hr with hl | hl
    · exact absurd ⟨hlt, by nlinarith⟩ (hout r' mr').2
    · exact absurd ⟨hl, hlt⟩ (hout' r mr).1
  · exact heq
  · rcases lt_or_gt_of_ne hr with hl | hl
    · exact absurd ⟨hgt, hl⟩ (hout' r mr).2
    · exact absurd ⟨by nlinarith, hgt⟩ (hout r' mr').1

/-- The segments at a point keep their cyclic order when each of the two ends of a wall is moved
by a move that respects levels. -/
theorem twoPos_move {Γ₁ Γ₂ : PlaneWeb} {σ₁ : Fin Γ.numEdges ≃ Fin Γ₁.numEdges}
    {σ₂ : Fin Γ.numEdges ≃ Fin Γ₂.numEdges} {g g' : ℝ × ℝ → ℝ × ℝ}
    (h₁ : IsLevelMove Γ Γ₁ σ₁ g ε) (h₂ : IsLevelMove Γ Γ₂ σ₂ g' ε) (c : ℝ) {p : ℝ × ℝ}
    (e : Fin 3 → Fin Γ.numEdges) (r : Fin 3 → ℝ × ℝ)
    (he : ∀ a, (p = Γ.head (e a) ∧ r a = Γ.tail (e a)) ∨
      (p = Γ.tail (e a) ∧ r a = Γ.head (e a)))
    (W : Fin 3 → ℝ × ℝ) (hW : ∀ a, W a = (g (r a) - g p) + (g' (r a) - g' p))
    (ho : TwoPos (c * det2 (r 0 - p) (r 1 - p)) (c * det2 (r 1 - p) (r 2 - p))
      (c * det2 (r 2 - p) (r 0 - p))) :
    TwoPos (c * det2 (W 0) (W 1)) (c * det2 (W 1) (W 2)) (c * det2 (W 2) (W 0)) := by
  have hdet : ∀ u v : ℝ × ℝ, det2 u v = u.1 * level ε v - level ε u * v.1 := fun u v => by
    simp only [det2, level]
    ring
  have hsub : ∀ u v : ℝ × ℝ, level ε (u - v) = level ε u - level ε v := fun u v => by
    simp only [level, Prod.fst_sub, Prod.snd_sub]
    ring
  have hadd : ∀ u v : ℝ × ℝ, level ε (u + v) = level ε u + level ε v := fun u v => by
    simp only [level, Prod.fst_add, Prod.snd_add]
    ring
  -- one vector
  have one : ∀ a, level ε (r a - p) ≠ 0 ∧ level ε (W a) ≠ 0 ∧
      (0 < level ε (r a - p) ↔ 0 < level ε (W a)) := by
    intro a
    obtain ⟨mp, mr, hne, -⟩ := h.level_other (he a) (he a)
    rw [hW, hadd, hsub, hsub, hsub]
    rcases lt_or_gt_of_ne hne with hl | hl
    · have k₁ := (h₁.order _ mr _ mp).1.1 hl
      have k₂ := (h₂.order _ mr _ mp).1.1 hl
      exact ⟨by linarith, by linarith, iff_of_false (by linarith) (by linarith)⟩
    · have k₁ := (h₁.order _ mp _ mr).1.1 hl
      have k₂ := (h₂.order _ mp _ mr).1.1 hl
      exact ⟨by linarith, by linarith, iff_of_true (by linarith) (by linarith)⟩
  -- a pair on one side
  have pair : ∀ a b, 0 < level ε (r a - p) * level ε (r b - p) →
      (0 < c * det2 (r a - p) (r b - p) ↔ 0 < c * det2 (W a) (W b)) := by
    intro a b hpos
    rw [hsub, hsub] at hpos
    obtain ⟨-, ma, -, hlev⟩ := h.level_other (he a) (he b)
    obtain ⟨-, mb, -, -⟩ := h.level_other (he b) (he b)
    have hl := hlev hpos
    have i₁ := (h₁.level_eq_iff ma mb).1 hl
    have i₂ := (h₂.level_eq_iff ma mb).1 hl
    have e₀ : det2 (r a - p) (r b - p) = level ε (r a - p) * ((r a).1 - (r b).1) := by
      rw [hdet, show level ε (r b - p) = level ε (r a - p) by rw [hsub, hsub, hl]]
      simp only [Prod.fst_sub]
      ring
    have e₁ : det2 (W a) (W b) = level ε (W a) *
        (((g (r a)).1 - (g (r b)).1) + ((g' (r a)).1 - (g' (r b)).1)) := by
      rw [hdet, show level ε (W b) = level ε (W a) by
        simp only [hW, hadd, hsub, i₁, i₂]]
      simp only [hW, Prod.fst_sub, Prod.fst_add]
      ring
    rw [e₀, e₁, ← mul_assoc, ← mul_assoc]
    rcases lt_trichotomy (r a).1 (r b).1 with hx | hx | hx
    · have u₁ := ((h₁.order _ ma _ mb).2 hl).1 hx
      have u₂ := ((h₂.order _ ma _ mb).2 hl).1 hx
      obtain ⟨n₁, n₂, hs⟩ := one a
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · exact mul_pos_congr (by linarith) (by linarith)
          (mul_pos_congr n₁ n₂ Iff.rfl hs hc hc) (iff_of_false (by linarith) (by linarith))
          (mul_ne_zero hc n₁) (mul_ne_zero hc n₂)
    · rw [PlaneWeb.ext_level hl hx]
      simp
    · have u₁ := ((h₁.order _ mb _ ma).2 hl.symm).1 hx
      have u₂ := ((h₂.order _ mb _ ma).2 hl.symm).1 hx
      obtain ⟨n₁, n₂, hs⟩ := one a
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · exact mul_pos_congr (by linarith) (by linarith)
          (mul_pos_congr n₁ n₂ Iff.rfl hs hc hc) (iff_of_true (by linarith) (by linarith))
          (mul_ne_zero hc n₁) (mul_ne_zero hc n₂)
  exact twoPos_of_levels ⟨(one 0).1, (one 1).1, (one 2).1⟩ ⟨(one 0).2.1, (one 1).2.1, (one 2).2.1⟩
    ⟨(one 0).2.2, (one 1).2.2, (one 2).2.2⟩ (by simp only [hdet]; ring) (by simp only [hdet]; ring)
    (pair 0 1) (pair 1 2) (pair 2 0) ho

/-- At a thick side the moved foam follows the right-hand rule. -/
theorem rightHandOrder_movePerm (s : Fin (subdivisionSize Γ Γ) × Fin 3)
    (hs : IsThick (subdivisionVertex Γ Γ id false)
      (rightHandNext (subdivisionVertex Γ Γ id false)) s) :
    RightHandOrder
      (h.movePerm (Triangulation.tail (subdivisionVertex Γ Γ id false) s) -
        h.movePerm (Triangulation.head (subdivisionVertex Γ Γ id false) s))
      (h.movePerm (subdivisionVertex Γ Γ id false s.1 (s.2 + 2)) -
        h.movePerm (Triangulation.head (subdivisionVertex Γ Γ id false) s))
      (h.movePerm (subdivisionVertex Γ Γ id false
          (rightHandNext (subdivisionVertex Γ Γ id false) s).1
          ((rightHandNext (subdivisionVertex Γ Γ id false) s).2 + 2)) -
        h.movePerm (Triangulation.head (subdivisionVertex Γ Γ id false) s))
      (h.movePerm (subdivisionVertex Γ Γ id false
          (rightHandNext (subdivisionVertex Γ Γ id false)
            (rightHandNext (subdivisionVertex Γ Γ id false) s)).1
          ((rightHandNext (subdivisionVertex Γ Γ id false)
            (rightHandNext (subdivisionVertex Γ Γ id false) s)).2 + 2)) -
        h.movePerm (Triangulation.head (subdivisionVertex Γ Γ id false) s)) := by
  obtain ⟨l, p, e, r, he, hends, hapex⟩ := straightFoam_upright Γ s hs
  have horder := ((IsSubdivision.refl Γ).straightFoam_isEmbedded false).2.2.2 s hs
  set V := subdivisionVertex Γ Γ id false
  set nx := rightHandNext V
  change RightHandOrder (Triangulation.tail V s - Triangulation.head V s)
      (V s.1 (s.2 + 2) - Triangulation.head V s)
      (V (nx s).1 ((nx s).2 + 2) - Triangulation.head V s)
      (V (nx (nx s)).1 ((nx (nx s)).2 + 2) - Triangulation.head V s) at horder
  obtain ⟨Γ₁, σ₁, h₁⟩ := h.exists_layerMove l.castSucc
  obtain ⟨Γ₂, σ₂, h₂⟩ := h.exists_layerMove l.succ
  set g := layerMove f l.castSucc with hg
  set g' := layerMove f l.succ with hg'
  have hmem : ∀ t k, V t k ∈ Triangulation.points V := fun t k =>
    Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩
  -- the centres
  have hcentre : ∀ a, moveCentre Γ f l (e a) =
      (1 / 4 : ℝ) • (g p + g (r a) + g' p + g' (r a)) := by
    intro a
    rcases he a with ⟨h₀, h₀'⟩ | ⟨h₀, h₀'⟩ <;> rw [h₀, h₀'] <;>
      simp only [moveCentre, stripCentre, g, g'] <;> module
  have hmiddle : ∀ a, Γ.segmentMiddle (e a) = (1 / 2 : ℝ) • (p + r a) := by
    intro a
    rcases he a with ⟨h₀, h₀'⟩ | ⟨h₀, h₀'⟩ <;> rw [h₀, h₀', PlaneWeb.segmentMiddle]
    module
  have c₀ : V s.1 (s.2 + 2) = _ := hapex 0
  have c₁ : V (nx s).1 ((nx s).2 + 2) = _ := hapex 1
  have c₂ : V (nx (nx s)).1 ((nx (nx s)).2 + 2) = _ := hapex 2
  rw [h.movePerm_apply (hmem _ _), h.movePerm_apply (hmem _ _), h.movePerm_apply (hmem _ _)]
  simp only [c₀, c₁, c₂] at horder ⊢
  simp only [movePoint_centre, hcentre]
  simp only [hmiddle] at horder
  set W : Fin 3 → ℝ × ℝ := fun a => (g (r a) - g p) + (g' (r a) - g' p) with hW
  have v₀ : ∀ a, (1 / 2 : ℝ) • (p + r a) - (1 / 2 : ℝ) • (p + p) = (1 / 2 : ℝ) • (r a - p) :=
    fun a => by module
  have v₁ : ∀ a, (1 / 4 : ℝ) • (g p + g (r a) + g' p + g' (r a)) - (1 / 2 : ℝ) • (g p + g' p) =
      (1 / 4 : ℝ) • W a := fun a => by simp only [hW]; module
  have v₂ : ∀ a, (1 / 4 : ℝ) • (g p + g (r a) + g' p + g' (r a)) - (1 / 2 : ℝ) • (g' p + g p) =
      (1 / 4 : ℝ) • W a := fun a => by rw [add_comm (g' p), v₁]
  have hscale : ∀ (t : ℝ) (u v : ℝ × ℝ), det2 (t • u) (t • v) = t * t * det2 u v := fun t u v => by
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hpos : ∀ (c t u : ℝ), 0 < t → (0 < c * (t * u) ↔ 0 < c * u) := fun c t u ht => by
    rw [show c * (t * u) = t * (c * u) by ring, mul_pos_iff_of_pos_left ht]
  have halves := fun c u => hpos c _ u (show (0 : ℝ) < 1 / 2 * (1 / 2) by norm_num)
  have quarters := fun c u => hpos c _ u (show (0 : ℝ) < 1 / 4 * (1 / 4) by norm_num)
  rcases Sym2.eq_iff.1 hends with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · rw [ht, hh] at horder ⊢
    rw [h.movePerm_apply (ht ▸ hmem _ _), h.movePerm_apply (hh ▸ hmem _ _), movePoint_level,
      movePoint_level, ← hg, ← hg', add_comm (moveLevel l.castSucc)]
    rw [add_comm (moveLevel l.castSucc)] at horder
    simp only [RightHandOrder, det3_middle, v₀, v₂, hscale, halves, quarters] at horder ⊢
    exact h.twoPos_move h₁ h₂ _ e r he W (fun _ => rfl) horder
  · rw [ht, hh] at horder ⊢
    rw [h.movePerm_apply (ht ▸ hmem _ _), h.movePerm_apply (hh ▸ hmem _ _), movePoint_level,
      movePoint_level, ← hg, ← hg']
    simp only [RightHandOrder, det3_middle, v₀, v₁, hscale, halves, quarters] at horder ⊢
    exact h.twoPos_move h₁ h₂ _ e r he W (fun _ => rfl) horder

end IsLevelMove

end GlFoam
