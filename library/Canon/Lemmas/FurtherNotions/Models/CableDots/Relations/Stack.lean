/-
Plane pictures put one above the other.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Relations.Planar

/-!
# Stacks of plane pictures

A picture is the stack of two if its curves are cut into those of the lower and of the upper one,
which is moved up, and the two meet only at the parallels between them.  A smooth family of curves
that is so cut is a picture, and its map is the composite of the two maps.

## Main definitions and results

* `FoamCat.KirbyColour.IsStacked`: the cutting.
* `FoamCat.KirbyColour.IsStacked.isPlanar`: the stack is a picture.
* `FoamCat.KirbyColour.IsStacked.map_eq`: its map is the composite.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m mid m' : Fin n → ℕ}
  {κ κ₁ κ₂ : Type} {comp : κ → Fin n} {comp₁ : κ₁ → Fin n} {comp₂ : κ₂ → Fin n}
  {d₁ d₂ d : ℝ} {c : κ → ℝ → ℝ × ℝ} {P : κ₁ → ℝ → ℝ × ℝ} {Q : κ₂ → ℝ → ℝ × ℝ}

/-- The curves `c` **are the stack** of the curves `P` of depth `d₁` and `Q` of depth `d₂`: the
curve `β` of the first is the part `φ₁ β` of the curve `f₁ β`, the curve `γ` of the second, moved
up by `d₁`, the part `φ₂ γ` of the curve `f₂ γ`. -/
structure IsStacked (d₁ d₂ : ℝ) (comp : κ → Fin n) (comp₁ : κ₁ → Fin n) (comp₂ : κ₂ → Fin n)
    (c : κ → ℝ → ℝ × ℝ) (P : κ₁ → ℝ → ℝ × ℝ) (Q : κ₂ → ℝ → ℝ × ℝ) (f₁ : κ₁ → κ)
    (φ₁ : κ₁ → ℝ → ℝ) (f₂ : κ₂ → κ) (φ₂ : κ₂ → ℝ → ℝ) : Prop where
  contDiff : ∀ α, ContDiff ℝ ∞ (c α)
  comp₁_eq : ∀ β, comp (f₁ β) = comp₁ β
  comp₂_eq : ∀ γ, comp (f₂ γ) = comp₂ γ
  differentiable₁ : ∀ β, Differentiable ℝ (φ₁ β)
  differentiable₂ : ∀ γ, Differentiable ℝ (φ₂ γ)
  deriv₁_pos : ∀ β v, 0 < deriv (φ₁ β) v
  deriv₂_pos : ∀ γ v, 0 < deriv (φ₂ γ) v
  mem₁ : ∀ β, ∀ v ∈ Icc (0 : ℝ) 1, φ₁ β v ∈ Icc (0 : ℝ) 1
  mem₂ : ∀ γ, ∀ v ∈ Icc (0 : ℝ) 1, φ₂ γ v ∈ Icc (0 : ℝ) 1
  eq₁ : ∀ β, ∀ v ∈ Icc (0 : ℝ) 1, c (f₁ β) (φ₁ β v) = P β v
  eq₂ : ∀ γ, ∀ v ∈ Icc (0 : ℝ) 1, c (f₂ γ) (φ₂ γ v) = (d₁ + (Q γ v).1, (Q γ v).2)
  cover : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (∃ β, ∃ v ∈ Icc (0 : ℝ) 1, f₁ β = α ∧ φ₁ β v = u) ∨
    ∃ γ, ∃ v ∈ Icc (0 : ℝ) 1, f₂ γ = α ∧ φ₂ γ v = u
  bottom : ∀ β, ∀ v : ℝ, v = 0 ∨ v = 1 → (P β v).1 = 0 → φ₁ β v = v
  top : ∀ γ, ∀ v : ℝ, v = 0 ∨ v = 1 → (Q γ v).1 = d₂ → φ₂ γ v = v
  middle₁ : ∀ β, ∀ v : ℝ, v = 0 ∨ v = 1 → (P β v).1 = d₁ → φ₁ β v ∈ Ioo (0 : ℝ) 1
  middle₂ : ∀ γ, ∀ v : ℝ, v = 0 ∨ v = 1 → (Q γ v).1 = 0 → φ₂ γ v ∈ Ioo (0 : ℝ) 1
  meet : ∀ β γ, ∀ v w : ℝ, (v = 0 ∨ v = 1) → (w = 0 ∨ w = 1) → comp₁ β = comp₂ γ →
    (P β v).1 = d₁ → (Q γ w).1 = 0 → (P β v).2 = (Q γ w).2 →
      f₁ β = f₂ γ ∧ φ₁ β v = φ₂ γ w

/-- A picture reaches the levels `0` and `d` only at its ends. -/
theorem IsPlanarPath.eq_end {P : κ₁ → ℝ → ℝ × ℝ} (hP : IsPlanarPath d m m' comp₁ P) (β : κ₁)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (h : (P β v).1 = 0 ∨ (P β v).1 = d) : v = 0 ∨ v = 1 := by
  by_contra hne
  obtain ⟨h1, h2⟩ := hP.mem_Ioo β v ⟨hv.1.lt_of_ne fun e => hne (.inl e.symm),
    hv.2.lt_of_ne fun e => hne (.inr e)⟩
  rcases h with e | e <;> linarith

/-- Equal functions on the unit interval have equal derivatives there. -/
theorem deriv_eq_of_eqOn_unit {f g : ℝ → ℝ × ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (h : EqOn f g (Icc 0 1)) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    deriv f v = deriv g v := by
  rw [← (hf v).derivWithin (uniqueDiffOn_Icc zero_lt_one v hv), derivWithin_congr h (h hv),
    (hg v).derivWithin (uniqueDiffOn_Icc zero_lt_one v hv)]

namespace IsStacked

variable {f₁ : κ₁ → κ} {φ₁ : κ₁ → ℝ → ℝ} {f₂ : κ₂ → κ} {φ₂ : κ₂ → ℝ → ℝ}
  (h : IsStacked d₁ d₂ comp comp₁ comp₂ c P Q f₁ φ₁ f₂ φ₂)
  (hP : IsPlanar d₁ m mid comp₁ P) (hQ : IsPlanar d₂ mid m' comp₂ Q)

include h

theorem end_of_eq₁ {β : κ₁} {v u : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hu : u = 0 ∨ u = 1)
    (e : φ₁ β v = u) : v = 0 ∨ v = 1 := by
  by_contra hne
  have hm : StrictMono (φ₁ β) := strictMono_of_deriv_pos (h.deriv₁_pos β)
  have h0 := (h.mem₁ β 0 (by simp)).1.trans_lt
    (hm (hv.1.lt_of_ne fun e => hne (.inl e.symm)))
  have h1 := (hm (hv.2.lt_of_ne fun e => hne (.inr e))).trans_le (h.mem₁ β 1 (by simp)).2
  rcases hu with rfl | rfl <;> linarith

theorem end_of_eq₂ {γ : κ₂} {v u : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hu : u = 0 ∨ u = 1)
    (e : φ₂ γ v = u) : v = 0 ∨ v = 1 := by
  by_contra hne
  have hm : StrictMono (φ₂ γ) := strictMono_of_deriv_pos (h.deriv₂_pos γ)
  have h0 := (h.mem₂ γ 0 (by simp)).1.trans_lt
    (hm (hv.1.lt_of_ne fun e => hne (.inl e.symm)))
  have h1 := (hm (hv.2.lt_of_ne fun e => hne (.inr e))).trans_le (h.mem₂ γ 1 (by simp)).2
  rcases hu with rfl | rfl <;> linarith

include hP in
/-- The velocity of the lower picture. -/
theorem deriv_lower (β : κ₁) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    deriv (P β) v = deriv (φ₁ β) v • deriv (c (f₁ β)) (φ₁ β v) := by
  have hc : Differentiable ℝ (c (f₁ β)) := (h.contDiff _).differentiable (by simp)
  rw [← deriv_eq_of_eqOn_unit (hc.comp (h.differentiable₁ β))
    ((hP.contDiff β).differentiable (by simp)) (h.eq₁ β) hv]
  exact ((hc _).hasDerivAt.scomp v (h.differentiable₁ β v).hasDerivAt).deriv

include hQ in
/-- The velocity of the upper picture. -/
theorem deriv_upper (γ : κ₂) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    deriv (Q γ) v = deriv (φ₂ γ) v • deriv (c (f₂ γ)) (φ₂ γ v) := by
  have hc : Differentiable ℝ (c (f₂ γ)) := (h.contDiff _).differentiable (by simp)
  have hq : Differentiable ℝ (Q γ) := (hQ.contDiff γ).differentiable (by simp)
  have e : deriv (fun w => ((d₁, 0) : ℝ × ℝ) + Q γ w) v = deriv (Q γ) v := deriv_const_add _
  rw [← e, ← deriv_eq_of_eqOn_unit (hc.comp (h.differentiable₂ γ)) (hq.const_add _)
    (fun w hw => (h.eq₂ γ w hw).trans (by ext <;> simp)) hv]
  exact ((hc _).hasDerivAt.scomp v (h.differentiable₂ γ v).hasDerivAt).deriv

include hP hQ in
/-- **A stack of pictures is a picture.** -/
theorem isPlanar (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) : IsPlanar (d₁ + d₂) m m' comp c := by
  refine ⟨⟨h.contDiff, fun α u hu => ?_, fun α u hu => ?_, fun α u hu h0 => ?_,
    fun α u hu => ?_, fun a => ?_, fun a => ?_⟩, fun α α' u hu u' hu' hc e => ?_⟩
  · rcases h.cover α u hu with ⟨β, v, hv, rfl, rfl⟩ | ⟨γ, v, hv, rfl, rfl⟩
    · rw [h.eq₁ β v hv]
      exact ⟨(hP.mem_Icc β v hv).1, by linarith [(hP.mem_Icc β v hv).2]⟩
    · rw [h.eq₂ γ v hv]
      exact ⟨by linarith [(hQ.mem_Icc γ v hv).1], by linarith [(hQ.mem_Icc γ v hv).2]⟩
  · rcases h.cover α u (Ioo_subset_Icc_self hu) with ⟨β, v, hv, rfl, rfl⟩ | ⟨γ, v, hv, rfl, rfl⟩
    · rw [h.eq₁ β v hv]
      refine ⟨(hP.mem_Icc β v hv).1.lt_of_ne fun e => ?_,
        by linarith [(hP.mem_Icc β v hv).2]⟩
      have hb := hP.toIsPlanarPath.eq_end β hv (.inl e.symm)
      rw [h.bottom β v hb e.symm] at hu
      rcases hb with rfl | rfl <;> simp at hu
    · rw [h.eq₂ γ v hv]
      have hle := hQ.mem_Icc γ v hv
      refine ⟨by linarith [hle.1], lt_of_le_of_ne (by linarith [hle.2]) fun e => ?_⟩
      have e' : (Q γ v).1 = d₂ := by linarith [show d₁ + (Q γ v).1 = d₁ + d₂ from e]
      have hb := hQ.toIsPlanarPath.eq_end γ hv (.inr e')
      rw [h.top γ v hb e'] at hu
      rcases hb with rfl | rfl <;> simp at hu
  · rcases h.cover α u hu with ⟨β, v, hv, rfl, rfl⟩ | ⟨γ, v, hv, rfl, rfl⟩
    · exact hP.deriv_ne_zero β v hv (by rw [h.deriv_lower hP β hv, h0, smul_zero])
    · exact hQ.deriv_ne_zero γ v hv (by rw [h.deriv_upper hQ γ hv, h0, smul_zero])
  · rcases h.cover α u (by rcases hu with rfl | rfl <;> simp) with
      ⟨β, v, hv, rfl, e⟩ | ⟨γ, v, hv, rfl, e⟩
    · have hb := h.end_of_eq₁ hv hu e
      rcases hP.exists_end β v hb with ⟨a, ha, ea, hs⟩ | ⟨a, ha, ea, hs⟩
      · refine .inl ⟨a, (h.comp₁_eq β).trans ha, by rw [← e, h.eq₁ β v hv, ea], ?_⟩
        rw [h.deriv_lower hP β hv, e, Prod.smul_fst, smul_eq_mul, mul_left_comm] at hs
        exact pos_of_mul_pos_right hs (h.deriv₁_pos β v).le
      · have := e ▸ h.middle₁ β v hb (by rw [ea])
        rcases hu with rfl | rfl <;> simp at this
    · have hb := h.end_of_eq₂ hv hu e
      rcases hQ.exists_end γ v hb with ⟨a, ha, ea, hs⟩ | ⟨a, ha, ea, hs⟩
      · have := e ▸ h.middle₂ γ v hb (by rw [ea])
        rcases hu with rfl | rfl <;> simp at this
      · refine .inr ⟨a, (h.comp₂_eq γ).trans ha, by rw [← e, h.eq₂ γ v hv, ea], ?_⟩
        rw [h.deriv_upper hQ γ hv, e, Prod.smul_fst, smul_eq_mul, mul_left_comm] at hs
        exact pos_of_mul_pos_right hs (h.deriv₂_pos γ v).le
  · obtain ⟨β, v, hb, ha, ea⟩ := hP.exists_inner a
    have e := h.bottom β v hb (by rw [ea])
    refine ⟨f₁ β, v, hb, (h.comp₁_eq β).trans ha, ?_⟩
    rw [← ea, ← h.eq₁ β v (by rcases hb with rfl | rfl <;> simp), e]
  · obtain ⟨γ, v, hb, ha, ea⟩ := hQ.exists_outer a
    have e := h.top γ v hb (by rw [ea])
    refine ⟨f₂ γ, v, hb, (h.comp₂_eq γ).trans ha, ?_⟩
    have e' := h.eq₂ γ v (by rcases hb with rfl | rfl <;> simp)
    rw [e, ea] at e'
    exact e'
  · rcases h.cover α u hu with ⟨β, v, hv, rfl, rfl⟩ | ⟨γ, v, hv, rfl, rfl⟩ <;>
      rcases h.cover α' u' hu' with ⟨β', v', hv', rfl, rfl⟩ | ⟨γ', v', hv', rfl, rfl⟩
    · rw [h.eq₁ β v hv, h.eq₁ β' v' hv'] at e
      rw [h.comp₁_eq, h.comp₁_eq] at hc
      obtain ⟨rfl, rfl⟩ := hP.injective β β' v hv v' hv' hc e
      exact ⟨rfl, rfl⟩
    · rw [h.eq₁ β v hv, h.eq₂ γ' v' hv'] at e
      rw [h.comp₁_eq, h.comp₂_eq] at hc
      have e1 : (P β v).1 = d₁ + (Q γ' v').1 := congrArg Prod.fst e
      have hl : (P β v).1 = d₁ ∧ (Q γ' v').1 = 0 := by
        constructor <;> linarith [(hP.mem_Icc β v hv).2, (hQ.mem_Icc γ' v' hv').1]
      exact h.meet β γ' v v' (hP.toIsPlanarPath.eq_end β hv (.inr hl.1))
        (hQ.toIsPlanarPath.eq_end γ' hv' (.inl hl.2)) hc hl.1 hl.2
        (show (P β v).2 = (Q γ' v').2 from (congrArg Prod.snd e :))
    · rw [h.eq₂ γ v hv, h.eq₁ β' v' hv'] at e
      rw [h.comp₂_eq, h.comp₁_eq] at hc
      have e1 : d₁ + (Q γ v).1 = (P β' v').1 := congrArg Prod.fst e
      have hl : (P β' v').1 = d₁ ∧ (Q γ v).1 = 0 := by
        constructor <;> linarith [(hP.mem_Icc β' v' hv').2, (hQ.mem_Icc γ v hv).1]
      obtain ⟨a, b⟩ := h.meet β' γ v' v (hP.toIsPlanarPath.eq_end β' hv' (.inr hl.1))
        (hQ.toIsPlanarPath.eq_end γ hv (.inl hl.2)) hc.symm hl.1 hl.2
        (show (P β' v').2 = (Q γ v).2 from (congrArg Prod.snd e.symm :))
      exact ⟨a.symm, b.symm⟩
    · rw [h.eq₂ γ v hv, h.eq₂ γ' v' hv'] at e
      rw [h.comp₂_eq, h.comp₂_eq] at hc
      have e' : Q γ v = Q γ' v' :=
        Prod.ext (add_left_cancel (congrArg Prod.fst e : _)) (congrArg Prod.snd e :)
      obtain ⟨rfl, rfl⟩ := hQ.injective γ γ' v hv v' hv' hc e'
      exact ⟨rfl, rfl⟩

omit h in
theorem deriv_strip {e : ℝ → ℝ × ℝ} (he : Differentiable ℝ e) (d u : ℝ) :
    deriv (stripCurve (radialCurve d e) 0) u =
      (levelRadius d (e u).1 * Real.log 2 * (deriv e u).1, ((deriv e u).2 : ℂ)) := by
  have hr : Differentiable ℝ (radialCurve d e) :=
    Differentiable.prodMk (fun v => ((hasDerivAt_levelRadius d _).differentiableAt.comp v
      (he v).fst)) he.snd
  rw [deriv_stripCurve hr (show Differentiable ℝ (0 : ℝ → ℝ) from differentiable_const 0),
    deriv_radialCurve he]
  simp

omit h in
theorem levelRadius_add (d₁ d₂ x : ℝ) :
    levelRadius (d₁ + d₂) x = levelRadius d₂ 0 * levelRadius d₁ x ∧
      levelRadius (d₁ + d₂) (d₁ + x) = levelRadius d₂ x := by
  constructor
  · rw [levelRadius, levelRadius, levelRadius, ← Real.exp_add]
    ring_nf
  · rw [levelRadius, levelRadius]
    ring_nf

include hP hQ in
/-- The shape of a stack. -/
theorem planarShape_eq : planarShape (d₁ + d₂) comp c =
    planarShape d₂ comp₂ Q ∪ Lasagna.Shape.scale (levelRadius d₂ 0) (planarShape d₁ comp₁ P) := by
  have hc : ∀ α, Differentiable ℝ (c α) := fun α => (h.contDiff α).differentiable (by simp)
  have hp : ∀ β, Differentiable ℝ (P β) := fun β => (hP.contDiff β).differentiable (by simp)
  have hq : ∀ γ, Differentiable ℝ (Q γ) := fun γ => (hQ.contDiff γ).differentiable (by simp)
  have one : ∀ β, ∀ v ∈ Icc (0 : ℝ) 1, ∀ a : ℝ,
      ((levelRadius d₂ 0 * (stripCurve (radialCurve d₁ (P β)) 0 v).1,
          (stripCurve (radialCurve d₁ (P β)) 0 v).2) =
        stripCurve (radialCurve (d₁ + d₂) (c (f₁ β))) 0 (φ₁ β v)) ∧
      (levelRadius d₂ 0 * (a • deriv (stripCurve (radialCurve d₁ (P β)) 0) v).1,
          (a • deriv (stripCurve (radialCurve d₁ (P β)) 0) v).2) =
        (a * deriv (φ₁ β) v) •
          deriv (stripCurve (radialCurve (d₁ + d₂) (c (f₁ β))) 0) (φ₁ β v) := by
    intro β v hv a
    refine ⟨?_, ?_⟩
    · simp [stripCurve, radialCurve, h.eq₁ β v hv, (levelRadius_add d₁ d₂ _).1]
    · rw [deriv_strip (hp β), deriv_strip (hc _), h.eq₁ β v hv, (levelRadius_add d₁ d₂ _).1,
        h.deriv_lower hP β hv]
      ext <;> simp <;> ring
  have two : ∀ γ, ∀ v ∈ Icc (0 : ℝ) 1, ∀ a : ℝ,
      stripCurve (radialCurve d₂ (Q γ)) 0 v =
        stripCurve (radialCurve (d₁ + d₂) (c (f₂ γ))) 0 (φ₂ γ v) ∧
      a • deriv (stripCurve (radialCurve d₂ (Q γ)) 0) v =
        (a * deriv (φ₂ γ) v) •
          deriv (stripCurve (radialCurve (d₁ + d₂) (c (f₂ γ))) 0) (φ₂ γ v) := by
    intro γ v hv a
    refine ⟨?_, ?_⟩
    · simp [stripCurve, radialCurve, h.eq₂ γ v hv, (levelRadius_add d₁ d₂ _).2]
    · rw [deriv_strip (hq γ), deriv_strip (hc _), h.eq₂ γ v hv, (levelRadius_add d₁ d₂ _).2,
        h.deriv_upper hQ γ hv]
      ext <;> simp <;> ring
  ext q
  simp only [planarShape, stripShape, Lasagna.Shape.ofCurves, Lasagna.Shape.scale, mem_union,
    mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨α, u, hu, a, ha, rfl⟩
    rcases h.cover α u hu with ⟨β, v, hv, rfl, rfl⟩ | ⟨γ, v, hv, rfl, rfl⟩
    · obtain ⟨e1, e2⟩ := one β v hv (a / deriv (φ₁ β) v)
      rw [div_mul_cancel₀ a (h.deriv₁_pos β v).ne'] at e2
      exact .inr ⟨_, ⟨β, v, hv, _, div_pos ha (h.deriv₁_pos β v), rfl⟩, by
        simp only [h.comp₁_eq, e1, e2]⟩
    · obtain ⟨e1, e2⟩ := two γ v hv (a / deriv (φ₂ γ) v)
      rw [div_mul_cancel₀ a (h.deriv₂_pos γ v).ne'] at e2
      exact .inl ⟨γ, v, hv, _, div_pos ha (h.deriv₂_pos γ v), by
        simp only [h.comp₂_eq, e1, e2]⟩
  · rintro (⟨γ, v, hv, a, ha, rfl⟩ | ⟨_, ⟨β, v, hv, a, ha, rfl⟩, rfl⟩)
    · obtain ⟨e1, e2⟩ := two γ v hv a
      exact ⟨f₂ γ, _, h.mem₂ γ v hv, _, mul_pos ha (h.deriv₂_pos γ v), by
        simp only [h.comp₂_eq, e1, e2]⟩
    · obtain ⟨e1, e2⟩ := one β v hv a
      exact ⟨f₁ β, _, h.mem₁ β v hv, _, mul_pos ha (h.deriv₁_pos β v), by
        simp only [h.comp₁_eq, e1, e2]⟩

/-- **The map of a stack** is the composite of the maps. -/
theorem map_eq [Finite κ] [Finite κ₁] [Finite κ₂] {R : Type} [CommRing R] {N : ℕ}
    (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (h.isPlanar hP hQ hd₁ hd₂).map A T (add_pos hd₁ hd₂) =
      hQ.map A T hd₂ ∘ₗ hP.map A T hd₁ := by
  obtain ⟨hb, hD⟩ := ((h.isPlanar hP hQ hd₁ hd₂).exists_diagram T (add_pos hd₁ hd₂)).choose_spec
  obtain ⟨hb₁, hD₁⟩ := (hP.exists_diagram T hd₁).choose_spec
  obtain ⟨hb₂, hD₂⟩ := (hQ.exists_diagram T hd₂).choose_spec
  refine A.totalMap_comp _ _ _ hb₁ hb₂ (fun x => ?_) hD₁ hD₂ hD (h.planarShape_eq hP hQ)
  rw [hb, (levelRadius_add d₁ d₂ 0).1, mul_comm]

end IsStacked

end FoamCat.KirbyColour

end
