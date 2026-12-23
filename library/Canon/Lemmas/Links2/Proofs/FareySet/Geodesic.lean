import Canon.Lemmas.FareySet.Unicorn.Basic
import Canon.Lemmas.Links2.Proofs.FareySet.Taut
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates

/-!
# Geodesics between cusps

The universal cover of a punctured surface is the hyperbolic plane, the deck transformations being
isometries and the cusps points at infinity.  The geodesics between cusps show that any two arcs of
the surface can be put into a position in which they meet as rarely as possible.

* `Published2.Links.FareySet.exists_geodesics`: lines between the cusps that meet once if their
  cusps cross, and not at all otherwise.
-/

namespace Published2.Links.FareySet

open Filter Topology Set _root_.FareySet _root_.FareySet.IdealTriangulation
open UpperHalfPlane Teichmuller
open scoped MatrixGroups

/-- The geodesic between two points at infinity, given by vectors. -/
theorem exists_geodesic {v w : ℝ × ℝ} (h : vecDet w v ≠ 0) : ∃ γ : ℝ → ℍ, Continuous γ ∧
    ∀ r, horoPair (γ r) v w = 0 ∧ horoHeight (γ r) v = Real.exp r ∧
      horoHeight (γ r) w = vecDet w v ^ 2 / Real.exp r := by
  set d := vecDet w v with hd
  obtain ⟨g, h1, h2⟩ := exists_mobVec_eq (a := (1, 0)) (b := (0, d)) (a' := w) (b' := v)
    (by simpa [vecDet] using h) (by simp [vecDet, hd])
  have hpos : ∀ r, 0 < Real.exp r / d ^ 2 := fun r => div_pos (Real.exp_pos r) (by positivity)
  let z : ℝ → ℍ := fun r =>
    ⟨((Real.exp r / d ^ 2 : ℝ) : ℂ) * Complex.I, by rw [Complex.im_ofReal_mul]; simp [hpos r]⟩
  have hre : ∀ r, (z r).re = 0 := fun r => (Complex.re_ofReal_mul _ _).trans (by simp)
  have him : ∀ r, (z r).im = Real.exp r / d ^ 2 := fun r =>
    (Complex.im_ofReal_mul _ _).trans (by simp)
  have hz : Continuous z := UpperHalfPlane.isEmbedding_coe.continuous_iff.2
    (show Continuous fun r => ((Real.exp r / d ^ 2 : ℝ) : ℂ) * Complex.I by fun_prop)
  refine ⟨fun r => g • z r, hz.const_smul g, fun r => ⟨?_, ?_, ?_⟩⟩
  · rw [← h1, ← h2, horoPair_smul]
    simp [horoPair, hre]
  · rw [← h2, horoHeight_smul]
    simp [horoHeight, hre, him]
    field_simp
  · rw [← h1, horoHeight_smul]
    simp [horoHeight, him]

/-- Two pairs of vectors that are orthogonal for the form of one point. -/
theorem vecDet_mul_horoHeight (z : ℍ) {a b c d : ℝ × ℝ} (hab : horoPair z a b = 0)
    (hcd : horoPair z c d = 0) :
    vecDet c b * vecDet d b * horoHeight z a + vecDet a c * vecDet a d * horoHeight z b = 0 := by
  have key : vecDet c b * vecDet d b * horoHeight z a + vecDet a c * vecDet a d * horoHeight z b +
      (vecDet c b * vecDet a d + vecDet a c * vecDet d b) * horoPair z a b =
        vecDet a b ^ 2 * horoPair z c d := by
    have := z.im_pos.ne'
    simp only [vecDet, horoHeight, horoPair]
    field_simp
    ring
  rw [hab, hcd, mul_zero, mul_zero, add_zero] at key
  exact key

variable {S Sbar E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [TopologicalSpace E]
  {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {j : S → Sbar} {g₀ k : ℕ}

/-- **Geodesics between cusps.** Between any two cusps there is a line of the universal cover, so
that a line and the translate of another one between different cusps meet at most once, and only if
their cusps cross. -/
theorem exists_geodesics (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : _root_.FareySet.IdealTriangulation G p cusp ι) :
    ∃ γ : C × C → ℝ → E,
      (∀ s, s.1 ≠ s.2 → IsLine cusp (γ s) s ∧ Function.Injective (γ s)) ∧
      ∀ s t, s.1 ≠ s.2 → t.1 ≠ t.2 → ∀ (g : G) (x y : ℝ), γ s x = g • γ t y →
        ¬ SamePair s (g • t) → Cr s (g • t) ∧ ∀ x' y', γ s x' = g • γ t y' → x = x' := by
  have := T.isFareyAction
  have : Finite ι := T.finite_index
  obtain ⟨n, T₀, π, h1, h2, h3, h4, hL⟩ := T.exists_surface
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  have hlam : ∀ _ : ι, (0 : ℝ) < 1 := fun _ => one_pos
  obtain ⟨Φ, x₀, hx, -⟩ := exists_isVectorModel_pennerVec hS T ⟨h1, h2, h3, h4⟩ hL B hlam
  set u := pennerVec T (fun _ => 1) B
  have hpos : ∀ {a b c : C}, sbtw a c b → 0 < vecDet3 (u a) (u c) (u b) :=
    vecDet3_pos_of_sbtw fun a b c h hc => vecDet3_pennerVec_pos T hlam B h hc
  have hne : ∀ {a b : C}, a ≠ b → vecDet (u a) (u b) ≠ 0 := fun h =>
    vecDet_pennerVec_ne_zero T hlam B h
  have hcusp : ∀ c, cusp c = comap (fun e => horoHeight (Φ e) (u c)) (𝓝 0) := fun c => by
    have := congrArg (comap Φ) (hx.map_cusp c)
    rwa [comap_map Φ.injective, comap_comap] at this
  have hex : ∀ s : C × C, ∃ γ : ℝ → E, s.1 ≠ s.2 → Continuous γ ∧ ∀ r,
      horoPair (Φ (γ r)) (u s.1) (u s.2) = 0 ∧ horoHeight (Φ (γ r)) (u s.1) = Real.exp r ∧
        horoHeight (Φ (γ r)) (u s.2) = vecDet (u s.2) (u s.1) ^ 2 / Real.exp r := fun s => by
    by_cases h : s.1 = s.2
    · exact ⟨fun _ => Φ.symm I, fun h' => absurd h h'⟩
    · obtain ⟨γ, hγ, h⟩ := exists_geodesic (hne (Ne.symm h))
      exact ⟨fun r => Φ.symm (γ r), fun _ => ⟨Φ.symm.continuous.comp hγ, fun r => by
        rw [Homeomorph.apply_symm_apply]
        exact h r⟩⟩
  choose γ hγ using hex
  refine ⟨γ, fun s hs => ⟨⟨(hγ s hs).1, ?_, ?_⟩, fun r r' e => ?_⟩,
    fun s t hs ht g x y h hst => ?_⟩
  · rw [hcusp]
    exact tendsto_comap_iff.2 (Real.tendsto_exp_atBot.congr fun r => ((hγ s hs).2 r).2.1.symm)
  · rw [hcusp]
    exact tendsto_comap_iff.2 ((Real.tendsto_exp_atTop.const_div_atTop _).congr fun r =>
      ((hγ s hs).2 r).2.2.symm)
  · have h := ((hγ s hs).2 r).2.1
    rw [e, ((hγ s hs).2 r').2.1] at h
    exact (Real.exp_injective h).symm
  -- the translated geodesic is the geodesic between the translated cusps
  obtain ⟨N, hN⟩ := hx.exists_matrix g
  have hon : ∀ {x y : ℝ}, γ s x = g • γ t y →
      horoPair (Φ (γ s x)) (u (g • t.1)) (u (g • t.2)) = 0 := fun {x y} h => by
    have e := horoPair_smul N (Φ (γ t y)) (u t.1) (u t.2)
    rw [((hγ t ht).2 y).1, ← hx.map_smul g N hN, ← h] at e
    rcases hN t.1 with e1 | e1 <;> rcases hN t.2 with e2 | e2 <;> rw [e1, e2] at e
    · exact e
    all_goals
      simp only [horoPair, Prod.fst_neg, Prod.snd_neg] at e ⊢
      first
      | linear_combination e
      | linear_combination -e
  have hrel : ∀ {x y : ℝ}, γ s x = g • γ t y →
      vecDet (u (g • t.1)) (u s.2) * vecDet (u (g • t.2)) (u s.2) * Real.exp x +
        vecDet (u s.1) (u (g • t.1)) * vecDet (u s.1) (u (g • t.2)) *
          (vecDet (u s.2) (u s.1) ^ 2 / Real.exp x) = 0 := fun {x y} h => by
    have := vecDet_mul_horoHeight (Φ (γ s x)) ((hγ s hs).2 x).1 (hon h)
    rwa [((hγ s hs).2 x).2.1, ((hγ s hs).2 x).2.2] at this
  -- the four cusps are different
  have h0 : ∀ {v w : C}, vecDet (u v) (u w) = 0 → v = w := fun h => by_contra fun h' => hne h' h
  have hself : ∀ v : C, vecDet (u v) (u v) = 0 := fun v => by rw [vecDet]; ring
  have hd2 : ∀ x : ℝ, vecDet (u s.2) (u s.1) ^ 2 / Real.exp x ≠ 0 := fun x =>
    div_ne_zero (pow_ne_zero 2 (hne hs.symm)) (Real.exp_pos x).ne'
  have hr := hrel h
  have hca : s.1 ≠ g • t.1 := fun e => hst (by
    rw [← e, hself, zero_mul, zero_mul, add_zero] at hr
    have hr := (mul_eq_zero.1 hr).resolve_right (Real.exp_pos x).ne'
    have := h0 ((mul_eq_zero.1 hr).resolve_left (hne hs))
    exact congrArg₂ (fun v w => s(v, w)) e this.symm)
  have hda : s.1 ≠ g • t.2 := fun e => hst (by
    rw [← e, hself, mul_zero, zero_mul, add_zero] at hr
    have hr := (mul_eq_zero.1 hr).resolve_right (Real.exp_pos x).ne'
    have := h0 ((mul_eq_zero.1 hr).resolve_right (hne hs))
    exact (congrArg₂ (fun v w => s(v, w)) e this.symm).trans Sym2.eq_swap)
  have hcb : g • t.1 ≠ s.2 := fun e => hda (by
    rw [e, hself, zero_mul, zero_mul, zero_add] at hr
    exact h0 ((mul_eq_zero.1 ((mul_eq_zero.1 hr).resolve_right (hd2 x))).resolve_left (hne hs)))
  have hdb : g • t.2 ≠ s.2 := fun e => hca (by
    rw [e, hself, mul_zero, zero_mul, zero_add] at hr
    exact h0 ((mul_eq_zero.1 ((mul_eq_zero.1 hr).resolve_right (hd2 x))).resolve_right (hne hs)))
  set X := vecDet (u (g • t.1)) (u s.2) * vecDet (u (g • t.2)) (u s.2) with hX
  set Y := vecDet (u s.1) (u (g • t.1)) * vecDet (u s.1) (u (g • t.2)) with hY
  have hX0 : X ≠ 0 := mul_ne_zero (hne hcb) (hne hdb)
  refine ⟨?_, fun x' y' h' => ?_⟩
  · have hneg : ¬ 0 < X * Y := fun hXY => by
      have hD := div_pos (pow_pos (lt_of_le_of_ne (abs_nonneg _)
        (abs_pos.2 (hne hs.symm)).ne) 2) (Real.exp_pos x)
      rw [sq_abs] at hD
      rcases mul_pos_iff.1 hXY with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have := mul_pos hx (Real.exp_pos x)
        have := mul_pos hy hD
        linarith
      · have := mul_neg_of_neg_of_pos hx (Real.exp_pos x)
        have := mul_neg_of_neg_of_pos hy hD
        linarith
    have hab : 0 < vecDet (u s.1) (u s.2) ^ 2 := sq_pos_of_ne_zero (hne hs)
    rcases sbtw_or_sbtw hs hca hcb.symm with k1 | k1 <;>
      rcases sbtw_or_sbtw hs hda hdb.symm with k2 | k2
    · refine absurd ((mul_pos_iff_of_pos_left hab).1 ?_) hneg
      have e := mul_pos (hpos k1) (hpos k2)
      simp only [vecDet3, vecDet, hX, hY] at e ⊢
      linarith
    · exact crosses_iff.2 (Or.inr ⟨k2, sbtw_cyclic_left k1⟩)
    · exact crosses_iff.2 (Or.inl ⟨k1, sbtw_cyclic_left k2⟩)
    · refine absurd ((mul_pos_iff_of_pos_left hab).1 ?_) hneg
      have e := mul_pos (hpos k1) (hpos k2)
      simp only [vecDet3, vecDet, hX, hY] at e ⊢
      linarith
  · have e := hrel h
    have e' := hrel h'
    have hx := (Real.exp_pos x).ne'
    have hx' := (Real.exp_pos x').ne'
    have : X * Real.exp x ^ 2 = X * Real.exp x' ^ 2 := by
      field_simp at e e'
      linear_combination e - e'
    have := mul_left_cancel₀ hX0 this
    exact Real.exp_injective ((sq_eq_sq₀ (Real.exp_pos x).le (Real.exp_pos x').le).1 this)

end Published2.Links.FareySet
