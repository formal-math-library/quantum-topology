/-
Two curves of the torus crossing once are the axes in suitable coordinates.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalStraightenArc
import Canon.Lemmas.Surface.TorusCrossOnce
import Canon.Lemmas.Topology.TorusUntwist

/-!
# Coordinates of the torus along two curves crossing once

Two simple closed curves of a torus which cross in a single point are, with their parametrisations,
the two axes of suitable coordinates.  With the first curve a meridian already, the torus cut along
it is an annulus in which the second curve is a spanning arc; such an arc is a fibre after a
homeomorphism, and the boundary circles are turned back by interpolating lifts of circle
homeomorphisms that fix the point `1`.

Route: change of coordinates along one curve and straightening of spanning arcs.

## Main results

* `FloerTheory.BorderedUniqueness.exists_homeomorph_axes`: the coordinates.
-/

open Set Function Topology SkeinStructure.Guts
open scoped unitInterval Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A lift of a degree one homeomorphism of the circle which fixes `1` can fix `0`. -/
private theorem exists_lift_zero (g : Circle ≃ₜ Circle) (hg : g 1 = 1)
    (hd : Circle.degree (g : C(Circle, Circle)) = 1) :
    ∃ F : ℝ → ℝ, Continuous F ∧ StrictMono F ∧ F 0 = 0 ∧
      (∀ t, Circle.exp (F t) = g (Circle.exp t)) ∧
      ∀ (t : ℝ) (k : ℤ), F (t + k * (2 * π)) = F t + k * (2 * π) := by
  obtain ⟨F, hc, hm, hF, hs⟩ := Circle.exists_strictMono_lift g hd
  have h0 : Circle.exp (F 0) = 1 := by rw [hF, Circle.exp_zero, hg]
  refine ⟨fun t => F t - F 0, hc.sub continuous_const,
    fun a b hab => sub_lt_sub_right (hm hab) _, sub_self _, fun t => ?_, fun t k => ?_⟩
  · rw [Circle.exp_sub, h0, div_one, hF]
  · simp only [hs]; ring

/-- Two degree one homeomorphisms of the circle fixing `1` are joined by such homeomorphisms. -/
private theorem exists_family (g₀ g₁ : Circle ≃ₜ Circle) (h₀ : g₀ 1 = 1) (h₁ : g₁ 1 = 1)
    (d₀ : Circle.degree (g₀ : C(Circle, Circle)) = 1)
    (d₁ : Circle.degree (g₁ : C(Circle, Circle)) = 1) :
    ∃ χ : C(Circle × I, Circle), (∀ s, Bijective fun z => χ (z, s)) ∧ (∀ s, χ (1, s) = 1) ∧
      (∀ z, χ (z, 0) = g₀ z) ∧ ∀ z, χ (z, 1) = g₁ z := by
  obtain ⟨F, hFc, hFm, hF0, hF, hFs⟩ := exists_lift_zero g₀ h₀ d₀
  obtain ⟨G, hGc, hGm, hG0, hG, hGs⟩ := exists_lift_zero g₁ h₁ d₁
  let L : ℝ → I → ℝ := fun x s => (1 - (s : ℝ)) * F x + (s : ℝ) * G x
  have hLs : ∀ (x : ℝ) (s : I) (k : ℤ), L (x + k * (2 * π)) s = L x s + k * (2 * π) :=
    fun x s k => by simp only [L, hFs, hGs]; ring
  have hLm : ∀ s, StrictMono fun x => L x s := fun s x y hxy => by
    have hFxy := sub_pos.2 (hFm hxy)
    have hGxy := sub_pos.2 (hGm hxy)
    rcases le_or_gt (s : ℝ) (1 / 2) with h | h
    · nlinarith [mul_nonneg s.2.1 hGxy.le, s.2.2]
    · nlinarith [mul_nonneg (sub_nonneg.2 s.2.2) hFxy.le, s.2.1]
  let χ₀ : Circle × I → Circle := fun p => Circle.exp (L (Complex.arg (p.1 : ℂ)) p.2)
  have hχ : ∀ x s, χ₀ (Circle.exp x, s) = Circle.exp (L x s) := fun x s => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
    simp only [χ₀]
    rw [hm, hLs, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hq : IsQuotientMap (Prod.map Circle.exp id : ℝ × I → Circle × I) :=
    (IsOpenQuotientMap.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
      IsOpenQuotientMap.id).isQuotientMap
  have hc : Continuous χ₀ := by
    rw [hq.continuous_iff, show χ₀ ∘ Prod.map Circle.exp id =
      fun p : ℝ × I => Circle.exp (L p.1 p.2) from funext fun p => hχ p.1 p.2]
    fun_prop
  refine ⟨⟨χ₀, hc⟩, fun s => ⟨fun z w h => ?_, fun w => ?_⟩, fun s => ?_, fun z => ?_, fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    obtain ⟨y, rfl⟩ := Circle.exp_surjective w
    simp only [ContinuousMap.coe_mk, hχ] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    rw [← hLs] at hm
    rw [(hLm s).injective hm, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  · obtain ⟨y, rfl⟩ := Circle.exp_surjective w
    obtain ⟨x, hx⟩ := Circle.surjective_of_add_int_mul_two_pi (G := fun x => L x s)
      (by fun_prop) (fun t k => hLs t s k) y
    exact ⟨Circle.exp x, (hχ x s).trans (congrArg Circle.exp hx)⟩
  · show χ₀ (1, s) = 1
    rw [← Circle.exp_zero, hχ]
    simp [L, hF0, hG0]
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    simp only [ContinuousMap.coe_mk, hχ]
    simp [L, hF]
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    simp only [ContinuousMap.coe_mk, hχ]
    simp [L, hG]

/-- The gluing of the annulus to the torus. -/
private def glue : C(Circle × I, Circle × Circle) :=
  ⟨fun p => (p.1, Circle.exp (2 * π * (p.2 : ℝ))), by fun_prop⟩

private theorem glue_eq_iff {p q : Circle × I} :
    glue p = glue q ↔ p = q ∨ p.1 = q.1 ∧ (p.2 = 0 ∧ q.2 = 1 ∨ p.2 = 1 ∧ q.2 = 0) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have hm' : (p.2 : ℝ) = q.2 + m :=
      mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) (by linarith)
    have ha := p.2.2
    have hb := q.2.2
    have hle : (m : ℝ) ≤ (1 : ℤ) := by push_cast; linarith [ha.2, hb.1]
    have hge : ((-1 : ℤ) : ℝ) ≤ m := by push_cast; linarith [ha.1, hb.2]
    have : m = -1 ∨ m = 0 ∨ m = 1 := by
      have := Int.cast_le.1 hle
      have := Int.cast_le.1 hge
      omega
    rcases this with rfl | rfl | rfl <;> push_cast at hm'
    · exact Or.inr ⟨h1, Or.inl ⟨Subtype.ext (show (p.2 : ℝ) = 0 by linarith [ha.1, hb.2]),
        Subtype.ext (show (q.2 : ℝ) = 1 by linarith [ha.1, hb.2])⟩⟩
    · exact Or.inl (Prod.ext h1 (Subtype.ext (by linarith)))
    · exact Or.inr ⟨h1, Or.inr ⟨Subtype.ext (show (p.2 : ℝ) = 1 by linarith [ha.2, hb.1]),
        Subtype.ext (show (q.2 : ℝ) = 0 by linarith [ha.2, hb.1])⟩⟩
  · rintro (rfl | ⟨h, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩)
    · rfl
    all_goals exact Prod.ext h (by simp [glue, h0, h1, Circle.exp_two_pi])

private theorem surjective_glue : Surjective glue := fun x => by
  obtain ⟨t, ht⟩ := Circle.exp_surjective x.2
  refine ⟨(x.1, ⟨Int.fract (t / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩),
    Prod.ext rfl ?_⟩
  have h : 2 * π * Int.fract (t / (2 * π)) = t - ⌊t / (2 * π)⌋ * (2 * π) := by
    rw [← Int.self_sub_floor]
    field_simp
  show Circle.exp (2 * π * Int.fract (t / (2 * π))) = x.2
  rw [h, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, ht]

/-- A bijection of the annulus fixing both circles descends to the torus. -/
private theorem exists_descend (Φ : C(Circle × I, Circle × I)) (hb : Bijective Φ)
    (h0 : ∀ z, Φ (z, 0) = (z, 0)) (h1 : ∀ z, Φ (z, 1) = (z, 1)) :
    ∃ H : Circle × Circle ≃ₜ Circle × Circle, ∀ p, H (glue p) = glue (Φ p) := by
  suffices hfib : ∀ p q, glue p = glue q ↔ glue (Φ p) = glue (Φ q) by
    obtain ⟨H, hH⟩ := Jordan.exists_homeomorph_of_fibers (A := univ) isCompact_univ
      (p := glue) (F := glue.comp Φ) glue.continuous.continuousOn
      (glue.comp Φ).continuous.continuousOn (by rw [image_univ, surjective_glue.range_eq])
      (by rw [image_univ]; exact (surjective_glue.comp hb.2).range_eq) fun p _ q _ => hfib p q
    exact ⟨H, fun p => hH p (mem_univ _)⟩
  have hΦ0 : ∀ r : Circle × I, (Φ r).2 = 0 ↔ r.2 = 0 := fun r =>
    ⟨fun h => (congrArg Prod.snd (hb.1 (a₁ := ((Φ r).1, 0)) (a₂ := r)
      ((h0 _).trans (Prod.ext rfl h.symm)))).symm,
      fun h => by rw [show r = (r.1, 0) from Prod.ext rfl h, h0]⟩
  have hΦ1 : ∀ r : Circle × I, (Φ r).2 = 1 ↔ r.2 = 1 := fun r =>
    ⟨fun h => (congrArg Prod.snd (hb.1 (a₁ := ((Φ r).1, 1)) (a₂ := r)
      ((h1 _).trans (Prod.ext rfl h.symm)))).symm,
      fun h => by rw [show r = (r.1, 1) from Prod.ext rfl h, h1]⟩
  have hΦe : ∀ r : Circle × I, r.2 = 0 ∨ r.2 = 1 → (Φ r).1 = r.1 := fun r hr => by
    rcases hr with h | h
    · rw [show r = (r.1, 0) from Prod.ext rfl h, h0]
    · rw [show r = (r.1, 1) from Prod.ext rfl h, h1]
  intro p q
  rw [glue_eq_iff, glue_eq_iff, hb.1.eq_iff, hΦ0, hΦ0, hΦ1, hΦ1]
  refine or_congr Iff.rfl (and_congr_left fun h => ?_)
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [hΦe p (Or.inl hp), hΦe q (Or.inr hq)]
  · rw [hΦe p (Or.inr hp), hΦe q (Or.inl hq)]

/-- A homeomorphism of the annulus keeping each circle, read on one of them. -/
private theorem exists_end_map {ε : Circle × I ≃ₜ Circle × I} {j : I}
    (hj : ∀ p, (ε p).2 = j ↔ p.2 = j) :
    ∃ g : Circle ≃ₜ Circle, ∀ z, ε (z, j) = (g z, j) := by
  have h : ∀ z, ε (z, j) = ((ε (z, j)).1, j) := fun z => Prod.ext rfl ((hj _).2 rfl)
  have hb : Bijective fun z => (ε (z, j)).1 := by
    refine ⟨fun z w hzw => ?_, fun w => ?_⟩
    · exact (Prod.ext_iff.1 (ε.injective
      (Prod.ext hzw (((hj _).2 rfl).trans ((hj (w, j)).2 rfl).symm)))).1
    · obtain ⟨⟨z, s⟩, hs⟩ := ε.surjective (w, j)
      obtain rfl : s = j := (hj (z, s)).1 (by rw [hs])
      exact ⟨z, congrArg Prod.fst hs⟩
  have hc : Continuous fun z => (ε (z, j)).1 := by fun_prop
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb) hc, h⟩

/-- The case of a curve which winds once forwards. -/
private theorem exists_axes_of_degree_one {δ : C(Circle, Circle × Circle)} (hδ : Injective δ)
    (hδ1 : δ 1 = (1, 1)) (hmeet : ∀ z, (δ z).2 = 1 → z = 1)
    (hd : Circle.degree (ContinuousMap.snd.comp δ) = 1) :
    ∃ H : Circle × Circle ≃ₜ Circle × Circle,
      (∀ w, H (w, 1) = (w, 1)) ∧ ∀ w, H (1, w) = δ w := by
  obtain ⟨θ₀, hθ₀⟩ := Circle.exists_lift (ContinuousMap.snd.comp δ)
  have hθ₀0 : Circle.exp (θ₀ 0) = 1 := by rw [hθ₀, Circle.exp_zero]; simp [hδ1]
  let θ : ℝ → ℝ := fun t => θ₀ t - θ₀ 0
  have hθc : Continuous θ := by fun_prop
  have hθ : ∀ t, Circle.exp (θ t) = (δ (Circle.exp t)).2 := fun t => by
    simp only [θ, Circle.exp_sub, hθ₀0, div_one, hθ₀]; rfl
  have hθ0 : θ 0 = 0 := sub_self _
  have hθ2 : θ (2 * π) = 2 * π := by
    have := Circle.lift_add_two_pi (f := ContinuousMap.snd.comp δ) θ₀.continuous hθ₀ 0
    simp only [zero_add, hd, Int.cast_one, one_mul] at this
    simp [θ, this]
  have h2π := Real.two_pi_pos
  have hne : ∀ t ∈ Ioo 0 (2 * π), ∀ n : ℤ, θ t ≠ n * (2 * π) := fun t ht n hn => by
    have h1 : Circle.exp t = Circle.exp 0 := by
      rw [Circle.exp_zero]
      exact hmeet _ (by rw [← hθ, hn, Circle.exp_int_mul_two_pi])
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have h2 : (0 : ℝ) < m := by nlinarith [ht.1]
    have h3 : (m : ℝ) < 1 := by nlinarith [ht.2]
    have h2' : (0 : ℤ) < m := by exact_mod_cast h2
    have h3' : m < (1 : ℤ) := by exact_mod_cast h3
    omega
  have hpos : ∀ t ∈ Ioo 0 (2 * π), 0 < θ t := fun t ht => by
    by_contra! hle
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc ht.2.le hθc.continuousOn
      (show (0 : ℝ) ∈ Icc (θ t) (θ (2 * π)) from ⟨hle, by rw [hθ2]; exact h2π.le⟩)
    rcases hu.2.eq_or_lt with rfl | hu2
    · linarith
    · exact hne u ⟨ht.1.trans_le hu.1, hu2⟩ 0 (by simpa using hu')
  have hlt : ∀ t ∈ Ioo 0 (2 * π), θ t < 2 * π := fun t ht => by
    by_contra! hle
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc ht.1.le hθc.continuousOn
      (show 2 * π ∈ Icc (θ 0) (θ t) from ⟨by rw [hθ0]; exact h2π.le, hle⟩)
    rcases hu.1.eq_or_lt with rfl | hu1
    · linarith
    · exact hne u ⟨hu1, hu.2.trans_lt ht.2⟩ 1 (by simpa using hu')
  have hs : ∀ s : I, θ (2 * π * s) / (2 * π) ∈ Icc (0 : ℝ) 1 ∧
      ((θ (2 * π * s) / (2 * π) = 0 ↔ s = 0) ∧ (θ (2 * π * s) / (2 * π) = 1 ↔ s = 1)) := by
    intro s
    rcases s.2.1.eq_or_lt with h0 | h0
    · obtain rfl : s = 0 := Subtype.ext h0.symm
      simp [hθ0]
    rcases s.2.2.eq_or_lt with h1 | h1
    · obtain rfl : s = 1 := Subtype.ext h1
      simp [hθ2, Real.pi_ne_zero]
    · have ht : 2 * π * (s : ℝ) ∈ Ioo 0 (2 * π) := ⟨by positivity, by nlinarith⟩
      have ha : 0 < θ (2 * π * s) / (2 * π) := div_pos (hpos _ ht) h2π
      have hb : θ (2 * π * s) / (2 * π) < 1 := (div_lt_one h2π).2 (hlt _ ht)
      exact ⟨⟨ha.le, hb.le⟩, ⟨fun h => absurd h ha.ne', fun h => absurd h0 (by simp [h])⟩,
        ⟨fun h => absurd h hb.ne, fun h => absurd h1 (by simp [h])⟩⟩
  let u : C(I, Circle × I) :=
    ⟨fun s => ((δ (Circle.exp (2 * π * s))).1, ⟨_, (hs s).1⟩), by fun_prop⟩
  have hu0 : ∀ s, (u s).2 = 0 ↔ s = 0 := fun s => Subtype.ext_iff.trans (hs s).2.1
  have hu1 : ∀ s, (u s).2 = 1 ↔ s = 1 := fun s => Subtype.ext_iff.trans (hs s).2.2
  have hglue : ∀ s, glue (u s) = δ (Circle.exp (2 * π * s)) := fun s => by
    refine Prod.ext rfl ?_
    show Circle.exp (2 * π * (θ (2 * π * s) / (2 * π))) = _
    rw [mul_div_cancel₀ _ h2π.ne', hθ]
  have huinj : Injective u := fun s t h => by
    have h1 : glue ((1 : Circle), s) = glue ((1 : Circle), t) :=
      Prod.ext rfl (hδ ((hglue s).symm.trans ((congrArg glue h).trans (hglue t))))
    rcases glue_eq_iff.1 h1 with h1 | ⟨-, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact (Prod.ext_iff.1 h1).2
    · exact ((hu0 t).1 (h ▸ (hu0 s).2 ha)).symm ▸ ha
    · exact ((hu1 t).1 (h ▸ (hu1 s).2 ha)).symm ▸ ha
  have hu : IsSpanningArc u :=
    ⟨(u.continuous.isClosedEmbedding huinj).isEmbedding, hu0, hu1⟩
  obtain ⟨e', he0, he1, heu⟩ := exists_straighten_spanning hu
  have hu00 : u 0 = (1, 0) := Prod.ext (by simp [u, hδ1]) ((hu0 0).2 rfl)
  have hu11 : u 1 = (1, 1) := Prod.ext (by simp [u, hδ1, Circle.exp_two_pi]) ((hu1 1).2 rfl)
  -- a choice with ends of degree one
  obtain ⟨ε, g₀, g₁, hε0, hε1, hεu, hg₀, hg₁, hd₀⟩ :
      ∃ (ε : Circle × I ≃ₜ Circle × I) (g₀ g₁ : Circle ≃ₜ Circle), (∀ z, ε (z, 0) = (g₀ z, 0)) ∧
        (∀ z, ε (z, 1) = (g₁ z, 1)) ∧ ε '' {p | p.1 = 1} = range u ∧ g₀ 1 = 1 ∧ g₁ 1 = 1 ∧
        Circle.degree (g₀ : C(Circle, Circle)) = 1 := by
    obtain ⟨g₀, hg₀⟩ := exists_end_map he0
    obtain ⟨g₁, hg₁⟩ := exists_end_map he1
    have h0 : g₀ 1 = 1 := by
      obtain ⟨s, hs'⟩ := heu.subset ⟨(1, 0), rfl, rfl⟩
      rw [hg₀] at hs'
      obtain rfl : s = 0 := (hu0 s).1 (by rw [hs'])
      simpa [hu00] using (congrArg Prod.fst hs').symm
    have h1 : g₁ 1 = 1 := by
      obtain ⟨s, hs'⟩ := heu.subset ⟨(1, 1), rfl, rfl⟩
      rw [hg₁] at hs'
      obtain rfl : s = 1 := (hu1 s).1 (by rw [hs'])
      simpa [hu11] using (congrArg Prod.fst hs').symm
    rcases Circle.degree_homeomorph g₀ with hd | hd
    · exact ⟨e', g₀, g₁, hg₀, hg₁, heu, h0, h1, hd⟩
    · refine ⟨((Homeomorph.inv Circle).prodCongr (Homeomorph.refl I)).trans e',
        (Homeomorph.inv Circle).trans g₀, (Homeomorph.inv Circle).trans g₁, fun z => hg₀ _,
        fun z => hg₁ _, ?_, ?_, ?_, ?_⟩
      · rw [← heu]
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(p.1⁻¹, p.2), by simpa using hp, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(p.1⁻¹, p.2), by simpa using hp, by simp⟩
      · simpa using h0
      · simpa using h1
      · show Circle.degree ((g₀ : C(Circle, Circle)).comp ⟨fun z => z⁻¹, by fun_prop⟩) = 1
        rw [Circle.degree_comp, hd, show (⟨fun z => z⁻¹, by fun_prop⟩ : C(Circle, Circle)) =
          ⟨fun z => z ^ (-1 : ℤ), continuous_zpow _⟩ by ext z; simp, Circle.degree_zpow]
        norm_num
  have hd₁ : Circle.degree (g₁ : C(Circle, Circle)) = 1 := by
    rw [← hd₀]
    refine (Circle.degree_eq_of_homotopic ⟨{
      toFun := fun p => (ε (p.2, p.1)).1
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp [hε0]
      map_one_left := fun z => by simp [hε1] }⟩).symm
  have hsymm : ∀ g : Circle ≃ₜ Circle, Circle.degree (g : C(Circle, Circle)) = 1 →
      Circle.degree (g.symm : C(Circle, Circle)) = 1 := fun g hg => by
    have := Circle.degree_comp (g : C(Circle, Circle)) (g.symm : C(Circle, Circle))
    rw [hg, one_mul, show (g : C(Circle, Circle)).comp (g.symm : C(Circle, Circle)) =
      ContinuousMap.id Circle by ext z; simp, Circle.degree_id] at this
    exact this.symm
  obtain ⟨χ, hχb, hχ1, hχ0', hχ1'⟩ := exists_family g₀.symm g₁.symm
    ((Homeomorph.symm_apply_eq g₀).2 hg₀.symm) ((Homeomorph.symm_apply_eq g₁).2 hg₁.symm)
    (hsymm g₀ hd₀) (hsymm g₁ hd₁)
  -- the height along the arc
  let v : I → I := fun s => (ε.symm (u s)).2
  have hεs : ∀ s, ε (1, v s) = u s := fun s => by
    obtain ⟨p, hp, hps⟩ := hεu.ge (mem_range_self s)
    simp only [v, ← hps, Homeomorph.symm_apply_apply]
    rw [show p = (1, p.2) from Prod.ext hp rfl]
  have hvb : Bijective v := by
    refine ⟨fun a b h => huinj (by rw [← hεs a, ← hεs b, h]), fun t => ?_⟩
    obtain ⟨s, hs'⟩ := hεu.subset ⟨(1, t), rfl, rfl⟩
    exact ⟨s, by simp [v, hs']⟩
  have hv0 : v 0 = 0 := by
    show (ε.symm (u 0)).2 = 0
    rw [hu00, (Homeomorph.symm_apply_eq ε).2 (show ((1 : Circle), (0 : I)) = ε (1, 0) by
      rw [hε0, hg₀])]
  have hv1 : v 1 = 1 := by
    show (ε.symm (u 1)).2 = 1
    rw [hu11, (Homeomorph.symm_apply_eq ε).2 (show ((1 : Circle), (1 : I)) = ε (1, 1) by
      rw [hε1, hg₁])]
  let Φ : C(Circle × I, Circle × I) :=
    ⟨fun p => ε (χ p, v p.2), by fun_prop⟩
  have hΦ : Bijective Φ := ε.bijective.comp (by
    refine ⟨fun p q h => ?_, fun w => ?_⟩
    · obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
      have hb' : p.2 = q.2 := hvb.1 hb
      refine Prod.ext ((hχb p.2).1 ?_) hb'
      simpa [← hb'] using ha.trans (by rw [hb'])
    · obtain ⟨s, hs'⟩ := hvb.2 w.2
      obtain ⟨z, hz⟩ := (hχb s).2 w.1
      exact ⟨(z, s), Prod.ext hz hs'⟩)
  obtain ⟨H, hH⟩ := exists_descend Φ hΦ
    (fun z => by simp [Φ, hv0, hχ0', hε0]) (fun z => by simp [Φ, hv1, hχ1', hε1])
  refine ⟨H, fun w => ?_, fun w => ?_⟩
  · rw [show (w, (1 : Circle)) = glue (w, 0) from Prod.ext rfl (by simp [glue]), hH]
    exact congrArg glue (by simp [Φ, hv0, hχ0', hε0])
  · obtain ⟨⟨z, s⟩, hzs⟩ := surjective_glue ((1 : Circle), w)
    obtain rfl : z = 1 := congrArg Prod.fst hzs
    rw [← hzs, hH, show Φ ((1 : Circle), s) = u s by simp [Φ, hχ1, hεs], hglue]
    exact congrArg δ (congrArg Prod.snd hzs)

/-- **Coordinates along two curves crossing once.** -/
theorem exists_homeomorph_axes {T : Type*} [TopologicalSpace T] (e : T ≃ₜ Circle × Circle)
    {γ δ : C(Circle, T)} (hγ : Injective γ) (hδ : Injective δ)
    (h : Surface.CrossOnce (range δ) (range γ)) (h1 : γ 1 = δ 1) :
    ∃ H : Circle × Circle ≃ₜ T, (∀ w, H (1, w) = γ w) ∧ ∀ w, H (w, 1) = δ w := by
  let δe : C(Circle, Circle × Circle) := (e : C(T, Circle × Circle)).comp δ
  have he : Surface.CrossOnce (range δe) (range ((e : C(T, Circle × Circle)).comp γ)) := by
    have := (Surface.crossOnce_image_homeomorph e).2 h
    rwa [← range_comp, ← range_comp] at this
  obtain ⟨h₀, hh₀⟩ := Jordan.exists_homeomorph_torus_meridian δe.continuous
    (e.injective.comp hδ) (Torus.not_nullhomotopic_of_crossOnce (e.injective.comp hδ)
      (e.injective.comp hγ) he)
  let f : T ≃ₜ Circle × Circle := e.trans h₀.symm
  have hf : ∀ z, f (δ z) = (z, 1) := fun z => (Homeomorph.symm_apply_eq h₀).2 (hh₀ z).symm
  let γ' : C(Circle, Circle × Circle) := (f : C(T, Circle × Circle)).comp γ
  have hγ' : Injective γ' := f.injective.comp hγ
  have hcross : Surface.CrossOnce (range Torus.loopFst) (range γ') := by
    have := (Surface.crossOnce_image_homeomorph f).2 h
    rwa [← range_comp, ← range_comp, show f ∘ δ = Torus.loopFst from funext hf] at this
  have hγ'1 : γ' 1 = (1, 1) := show f (γ 1) = _ by rw [h1, hf]
  have hmeet : ∀ z, (γ' z).2 = 1 → z = 1 := fun z hz => by
    obtain ⟨φ, -, hab, -, -⟩ := hcross
    have h2 : γ' z ∈ range Torus.loopFst ∩ range γ' :=
      ⟨⟨(γ' z).1, Prod.ext rfl hz.symm⟩, mem_range_self _⟩
    have h3 : γ' 1 ∈ range Torus.loopFst ∩ range γ' := ⟨⟨1, hγ'1.symm⟩, mem_range_self _⟩
    rw [hab] at h2 h3
    exact hγ' (h2.trans h3.symm)
  suffices ∃ H : Circle × Circle ≃ₜ Circle × Circle,
      (∀ w, H (w, 1) = (w, 1)) ∧ ∀ w, H (1, w) = γ' w by
    obtain ⟨H, ha, hb⟩ := this
    refine ⟨H.trans f.symm, fun w => ?_, fun w => ?_⟩
    · show f.symm (H (1, w)) = γ w
      rw [hb]
      exact f.symm_apply_apply (γ w)
    · show f.symm (H (w, 1)) = δ w
      rw [ha, ← hf, f.symm_apply_apply]
  rcases Torus.loopClass_one_eq_one_or_neg_one_of_crossOnce hγ' hcross with hd | hd
  · exact exists_axes_of_degree_one hγ' hγ'1 hmeet hd
  · let inv : C(Circle, Circle) := ⟨fun z => z ^ (-1 : ℤ), continuous_zpow _⟩
    obtain ⟨H, ha, hb⟩ := exists_axes_of_degree_one (δ := γ'.comp inv)
      (hγ'.comp fun a b hab => inv_injective (by simpa [inv] using hab))
      (by simpa [inv] using hγ'1) (fun z hz => by simpa [inv] using hmeet _ hz) (by
        rw [← ContinuousMap.comp_assoc, Circle.degree_comp, Circle.degree_zpow,
          show Circle.degree (ContinuousMap.snd.comp γ') = -1 from hd]
        norm_num)
    refine ⟨((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)).trans H,
      fun w => ?_, fun w => ?_⟩
    · show H (w, (1 : Circle)⁻¹) = _
      rw [inv_one, ha]
    · show H (1, w⁻¹) = _
      simp [hb, inv]

end FloerTheory.BorderedUniqueness

end
