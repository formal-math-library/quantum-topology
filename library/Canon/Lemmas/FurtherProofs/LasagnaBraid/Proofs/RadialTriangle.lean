/-
The triangle at a triple point, with arcs that cross the rim of its disc transversally.
-/
import Canon.Lemmas.Diagram.EventTriangleCurves
import Canon.Lemmas.FloerLinks.MoveStep.ArcPair
import Canon.Lemmas.FloerLinks.MoveStep.RoundRegion

/-!
# Radial triangles

At a triple point of the projection of a family of links the diagram before and the diagram of the
hybrid differ by a triangle turned over in a round disc.  Its arcs lie in given parameter boxes,
its radius lies between the diameter of the support of the bump and a given number, and both
diagrams cross its rim transversally, since near the event the distance to the triple point is
monotone along each branch.

## Main results

* `FurtherProofs.LasagnaBraid.exists_radialTriangle`: **the triangle.**
-/

noncomputable section

open Set Filter Metric
open Diagram (PlaneDiagram vertProj SameParam IsBumpAt IsTripleTime IsLocalTriple planeDet
  hybridCurves IsTriangleArcs)
open Diagram.PlaneDiagram (InArc OnArc)
open FloerLinks.MoveStep (EntersTransversally LeavesTransversally)
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace FurtherProofs.LasagnaBraid

variable {n : ℕ}

/-- A double point on two open arcs is not on the other arcs of its circle. -/
theorem not_inArc_of_forall_not_sameParam {i j : Fin n} {s₀ t₀ w a b u : ℝ}
    (h : ∀ a b, |a - s₀| ≤ w → |b - t₀| ≤ w → ¬ SameParam i j a b) (hu : |u - s₀| ≤ w)
    (hsub : Icc a b ⊆ Icc (t₀ - w) (t₀ + w)) : ¬ InArc j a b i u := by
  rintro ⟨rfl, q, hq⟩
  obtain ⟨h1, h2⟩ := hsub (Ioo_subset_Icc_self hq)
  exact h u (u + q * (2 * Real.pi)) hu (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨rfl, -q, by push_cast; ring⟩

/-- An end point of a short arc is not inside the arc. -/
theorem not_inArc_self {i : Fin n} {a b u : ℝ} (hu : u ∈ Icc a b) (hab : b - a < 2 * Real.pi)
    (hio : u ∉ Ioo a b) : ¬ InArc i a b i u := by
  rintro ⟨-, q, hq⟩
  rcases le_or_gt q 0 with h | h
  · rcases h.lt_or_eq with h | h
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
      nlinarith [hq.1, hu.2, Real.two_pi_pos]
    · exact hio (by simpa [h] using hq)
  · have : (1 : ℝ) ≤ q := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
    nlinarith [hq.2, hu.1, Real.two_pi_pos]

/-- The centre of a box lies inside the arc of the box if it lies inside some arc. -/
theorem mem_Ioo_of_inArc {i : Fin n} {s₀ w a b : ℝ} (hw : w < Real.pi)
    (hsub : Icc a b ⊆ Icc (s₀ - w) (s₀ + w)) (h : InArc i a b i s₀) : s₀ ∈ Ioo a b := by
  obtain ⟨-, q, hq⟩ := h
  obtain ⟨h1, h2⟩ := hsub (Ioo_subset_Icc_self hq)
  have hq0 : q = 0 := by
    by_contra hne
    rcases Int.ne_iff_lt_or_gt.1 hne with h | h
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ q := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
      nlinarith [Real.pi_pos]
  simpa [hq0] using hq

/-- Two branches at different heights keep their order near the event. -/
theorem exists_pos_forall_height_lt
    {F : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {i j : Fin n} {s₀ t₀ : ℝ}
    (h : F e j t₀ 2 < F e i s₀ 2) :
    ∃ d > 0, ∀ u u' a b, |u - e| < d → |u' - e| < d → |a - s₀| < d → |b - t₀| < d →
      F u' j b 2 < F u i a 2 := by
  have hh : ∀ l, Continuous fun p : ℝ × ℝ => F p.1 l p.2 2 := fun l =>
    (contDiff_piLp_apply (𝕜 := ℝ) (n := 1) (p := 2) (i := (2 : Fin 3))).continuous.comp
      (hF l).continuous
  obtain ⟨m, h₁, h₂⟩ := exists_between h
  obtain ⟨d, hd, T⟩ := Diagram.exists_pos_forall_lt_of_continuous (hh i) (e := e) (a₀ := s₀) h₂
  obtain ⟨d', hd', T'⟩ := Diagram.exists_pos_forall_lt_of_continuous (hh j).neg (e := e)
    (a₀ := t₀) (m := -m) (neg_lt_neg h₁)
  refine ⟨min d d', lt_min hd hd', fun u u' a b hu hu' ha hb => ?_⟩
  have k₁ := T u a (hu.trans_le (min_le_left _ _)) (ha.trans_le (min_le_left _ _))
  have k₂ : -m < -(F u' j b 2) :=
    T' u' b (hu'.trans_le (min_le_right _ _)) (hb.trans_le (min_le_right _ _))
  linarith

/-- Two arcs that meet once, the first the higher, meet once in the diagram, the first over. -/
theorem arcMeet_eq_of_forall {P : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hP : P.IsProjectionOf L) {i j : Fin n}
    {a b a' b' : ℝ} {x : ℝ × ℝ} (hx : x.1 ∈ Ioo a b ∧ x.2 ∈ Ioo a' b')
    (heq : ∀ u ∈ Icc a b, ∀ v ∈ Icc a' b', P i u = P j v ↔ (u, v) = x)
    (hne : ¬ SameParam i j x.1 x.2) (hh : L j x.2 2 < L i x.1 2) :
    P.arcMeet i a b j a' b' = {x} ∧ P.IsOver i x.1 := by
  have hm : P i x.1 = P j x.2 :=
    (heq _ (Ioo_subset_Icc_self hx.1) _ (Ioo_subset_Icc_self hx.2)).2 rfl
  refine ⟨?_, (hP.2 i j _ _ hm hne).2 hh⟩
  ext ⟨u, v⟩
  refine ⟨fun h => (heq u h.1 v h.2.1).1 h.2.2, fun h => ?_⟩
  obtain rfl : (u, v) = x := h
  exact ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2, hm⟩

/-- A system close to a branch enters and leaves the disc transversally away from the event. -/
theorem exists_pos_forall_transversally {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ 1 γ) {τ w ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ t, |t - τ| ≤ w → t ≠ τ → 0 < (t - τ) * ⟪γ t - γ τ, deriv γ t⟫) :
    ∃ η > 0, ∀ P : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t, dist (P t) (γ t) ≤ η ∧ dist (deriv P t) (deriv γ t) ≤ η) →
      ∀ t, |t - τ| ≤ w → ρ ≤ dist (γ t) (γ τ) →
        (t < τ → EntersTransversally P (γ τ) t) ∧ (τ < t → LeavesTransversally P (γ τ) t) := by
  have hd : Continuous fun t => dist (γ t) (γ τ) := hγ.continuous.dist continuous_const
  let K : Set ℝ → Set ℝ := fun I => I ∩ {t | ρ ≤ dist (γ t) (γ τ)}
  have hK : ∀ I, IsCompact I → IsCompact (K I) := fun I hI =>
    hI.inter_right (isClosed_le continuous_const hd)
  have hne : ∀ {t}, ρ ≤ dist (γ t) (γ τ) → t ≠ τ := by
    rintro t ht rfl
    rw [dist_self] at ht
    linarith
  have hγ' : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  obtain ⟨η₁, hη₁, E⟩ := Diagram.exists_pos_forall_mul_inner_pos_of_close
    (hK (Icc (τ - w) τ) isCompact_Icc) hγ.continuous.continuousOn hγ'.continuousOn
    (x := γ τ) (σ := -1) (fun t ht => by
      have h1 := h t (abs_le.2 ⟨by linarith [ht.1.1], by linarith [ht.1.1, ht.1.2]⟩) (hne ht.2)
      have h2 : t - τ < 0 := sub_neg.2 (lt_of_le_of_ne ht.1.2 (hne ht.2))
      nlinarith)
  obtain ⟨η₂, hη₂, L⟩ := Diagram.exists_pos_forall_mul_inner_pos_of_close
    (hK (Icc τ (τ + w)) isCompact_Icc) hγ.continuous.continuousOn hγ'.continuousOn
    (x := γ τ) (σ := 1) (fun t ht => by
      have h1 := h t (abs_le.2 ⟨by linarith [ht.1.1, ht.1.2], by linarith [ht.1.2]⟩) (hne ht.2)
      have h2 : 0 < t - τ := sub_pos.2 (lt_of_le_of_ne ht.1.1 (hne ht.2).symm)
      nlinarith)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun P hP t ht hρt => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · have := E P (fun u _ => ⟨(hP u).1.trans (min_le_left _ _), (hP u).2.trans (min_le_left _ _)⟩)
      t ⟨⟨by linarith [(abs_le.1 ht).1], hlt.le⟩, hρt⟩
    show ⟪P t - γ τ, deriv P t⟫ < 0
    linarith
  · have := L P (fun u _ => ⟨(hP u).1.trans (min_le_right _ _), (hP u).2.trans (min_le_right _ _)⟩)
      t ⟨⟨hlt.le, by linarith [(abs_le.1 ht).2]⟩, hρt⟩
    show 0 < ⟪P t - γ τ, deriv P t⟫
    linarith

/-- **The triangle of a triple point, radially.**  The diagram of the hybrid is obtained from the
diagram before by sliding a triangle in a disc whose radius is at least twice that of the bump and
at most `R₁`; the arcs lie in the given boxes, both diagrams cross the rim transversally, and the
crossings of the first have the signs of the velocities at the event. -/
theorem exists_radialTriangle {F : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {i j k : Fin n}
    {s₀ t₀ r₀ : ℝ} (he : IsTripleTime (fun u i t => vertProj (F u i t)) e i j k s₀ t₀ r₀)
    (h₁₂ : F e j t₀ 2 < F e i s₀ 2) (h₂₃ : F e k r₀ 2 < F e j t₀ 2) {R₁ w₁ : ℝ} (hR₁ : 0 < R₁)
    (hw₁ : 0 < w₁) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (vertProj (F e i s₀)) ρ → ∃ δ > 0,
      ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D H : PlaneDiagram n),
        (∀ l τ, G l τ = F (s + (t - s) * χ (vertProj (F e l τ))) l τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ l τ, vertProj (F e l τ) ∉ ball (vertProj (F e i s₀)) ρ →
          (H.IsOver l τ ↔ D.IsOver l τ)) →
        ∃ R a b a' b' a'' b'' x y z x' y' z', 2 * ρ ≤ R ∧ R ≤ R₁ ∧
          (Icc a b ⊆ Icc (s₀ - w₁) (s₀ + w₁) ∧ Icc a' b' ⊆ Icc (t₀ - w₁) (t₀ + w₁) ∧
            Icc a'' b'' ⊆ Icc (r₀ - w₁) (r₀ + w₁)) ∧
          D.SlidesTriangle H (vertProj (F e i s₀)) R i j k a b a' b' a'' b'' x y z x' y' z' ∧
          (∀ E, E = D ∨ E = H → ∀ v : Fin 3,
            EntersTransversally (E (![i, j, k] v)) (vertProj (F e i s₀)) (![a, a', a''] v) ∧
            LeavesTransversally (E (![i, j, k] v)) (vertProj (F e i s₀)) (![b, b', b''] v)) ∧
          (0 < planeDet (deriv (fun t => vertProj (F e i t)) s₀)
              (deriv (fun t => vertProj (F e j t)) t₀) ↔
            0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2)) ∧
          (0 < planeDet (deriv (fun t => vertProj (F e i t)) s₀)
              (deriv (fun t => vertProj (F e k t)) r₀) ↔
            0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2)) ∧
          (0 < planeDet (deriv (fun t => vertProj (F e j t)) t₀)
              (deriv (fun t => vertProj (F e k t)) r₀) ↔
            0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2)) := by
  obtain ⟨c, hceq⟩ : ∃ c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2),
      c = fun u l τ => vertProj (F u l τ) := ⟨_, rfl⟩
  have hcv : ∀ u l τ, vertProj (F u l τ) = c u l τ := fun u l τ => by rw [hceq]
  rw [← hceq] at he
  simp only [hcv]
  have hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 l p.2 := fun l => by
    simp only [← hcv]
    exact Diagram.contDiff_vertProj.comp (hF l)
  have hper : ∀ u l, Function.Periodic (c u l) (2 * Real.pi) := fun u l t => by
    simpa only [← hcv] using congrArg vertProj ((F u).periodic l t)
  have hloc : IsLocalTriple c e i j k s₀ t₀ r₀ :=
    ⟨he.not_sameParam₁₂, he.not_sameParam₁₃, he.not_sameParam₂₃, he.eq₁₂, he.eq₂₃,
      he.injective_fderiv, he.transversal i j s₀ t₀ he.eq₁₂ he.not_sameParam₁₂,
      he.transversal i k s₀ r₀ (he.eq₁₂.trans he.eq₂₃) he.not_sameParam₁₃,
      he.transversal j k t₀ r₀ he.eq₂₃ he.not_sameParam₂₃, he.sameParam_of_eq⟩
  let κ : Fin 3 → Fin n := ![i, j, k]
  let τ₀ : Fin 3 → ℝ := ![s₀, t₀, r₀]
  have hx : ∀ v, c e (κ v) (τ₀ v) = c e i s₀ := fun v => by
    fin_cases v
    exacts [rfl, he.eq₁₂.symm, (he.eq₁₂.trans he.eq₂₃).symm]
  have hγ1 : ∀ l, ContDiff ℝ 1 (c e l) := fun l =>
    (((hc l).comp (contDiff_prodMk_right e)).of_le (by simp))
  -- monotone distance, distinct parameters and separated heights near the branches
  have hmono : ∀ v, ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ t, |t - τ₀ v| ≤ w → t ≠ τ₀ v →
      0 < (t - τ₀ v) * ⟪c e (κ v) t - c e (κ v) (τ₀ v), deriv (c e (κ v)) t⟫ := fun v => by
    obtain ⟨w₀, hw₀, A⟩ := Diagram.exists_pos_forall_mul_inner_pos (hγ1 (κ v))
      (he.deriv_ne_zero (κ v) (τ₀ v))
    filter_upwards [Ioo_mem_nhdsGT hw₀] with w hw t ht using A t (ht.trans hw.2.le)
  have hsame : ∀ v v', ∀ᶠ w in 𝓝[>] (0 : ℝ), v ≠ v' → ∀ a b, |a - τ₀ v| ≤ w →
      |b - τ₀ v'| ≤ w → ¬ SameParam (κ v) (κ v') a b := fun v v' => by
    by_cases hv : v = v'
    · exact Eventually.of_forall fun w h => absurd hv h
    obtain ⟨d, hd, P⟩ := Diagram.exists_pos_forall_not_sameParam
      (i := κ v) (j := κ v') (s₀ := τ₀ v) (t₀ := τ₀ v') (by
        have h₁ := he.not_sameParam₁₂
        have h₂ := he.not_sameParam₁₃
        have h₃ := he.not_sameParam₂₃
        fin_cases v <;> fin_cases v' <;>
          first
          | exact absurd rfl hv
          | assumption
          | exact fun h => h₁ h.symm
          | exact fun h => h₂ h.symm
          | exact fun h => h₃ h.symm)
    filter_upwards [Ioo_mem_nhdsGT hd] with w hw _ a b ha hb using
      P a b (ha.trans hw.2.le) (hb.trans hw.2.le)
  obtain ⟨dh₁, hdh₁, T₁⟩ := exists_pos_forall_height_lt hF h₁₂
  obtain ⟨dh₂, hdh₂, T₂⟩ := exists_pos_forall_height_lt hF h₂₃
  obtain ⟨dh₃, hdh₃, T₃⟩ := exists_pos_forall_height_lt hF (h₂₃.trans h₁₂)
  obtain ⟨ds₁, hds₁, S₁⟩ := Diagram.exists_pos_forall_planeDet_pos_iff (c₁ := fun u => c u i)
    (c₂ := fun u => c u j) (hc i) (hc j) hloc.planeDet_ne_zero₁₂
  obtain ⟨ds₂, hds₂, S₂⟩ := Diagram.exists_pos_forall_planeDet_pos_iff (c₁ := fun u => c u i)
    (c₂ := fun u => c u k) (hc i) (hc k) hloc.planeDet_ne_zero₁₃
  obtain ⟨ds₃, hds₃, S₃⟩ := Diagram.exists_pos_forall_planeDet_pos_iff (c₁ := fun u => c u j)
    (c₂ := fun u => c u k) (hc j) (hc k) hloc.planeDet_ne_zero₂₃
  obtain ⟨d, hd, hd'⟩ : ∃ d > 0, d ≤ dh₁ ∧ d ≤ dh₂ ∧ d ≤ dh₃ ∧ d ≤ ds₁ ∧ d ≤ ds₂ ∧ d ≤ ds₃ :=
    ⟨min dh₁ (min dh₂ (min dh₃ (min ds₁ (min ds₂ ds₃)))), by positivity, by simp⟩
  obtain ⟨w, ⟨hmono, hsame⟩, ⟨hw, hww₁, hwd, hwpi⟩⟩ := (((eventually_all.2 hmono).and
    (eventually_all.2 fun v => eventually_all.2 (hsame v))).and
    ((eventually_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds
      ((eventually_le_nhds hw₁).and ((eventually_lt_nhds hd).and
        (eventually_lt_nhds Real.pi_pos))))))).exists
  obtain ⟨ρ₀, hρ₀, K⟩ := hloc.exists_disc_triangle hc hper hR₁ hw
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρle χ hχ => ?_⟩
  obtain ⟨δ₀, hδ₀, K⟩ := K ρ hρ hρle χ hχ
  choose η hη Tr using fun v =>
    exists_pos_forall_transversally (hγ1 (κ v)) hρ (hmono v)
  obtain ⟨ε, hε, hεη⟩ : ∃ ε > 0, ∀ v, ε ≤ η v :=
    ⟨min (η 0) (min (η 1) (η 2)), lt_min (hη 0) (lt_min (hη 1) (hη 2)),
      fun v => by fin_cases v <;> simp⟩
  obtain ⟨δ₁, hδ₁, HC⟩ :=
    Diagram.exists_pos_forall_hybridCurves_close hc hper hχ.contDiff e hε
  refine ⟨min δ₀ (min δ₁ d), lt_min hδ₀ (lt_min hδ₁ hd),
    fun s t hs hse het ht G D H hG hD hH hover => ?_⟩
  have hm₀ := min_le_left δ₀ (min δ₁ d)
  have hm₁ : min δ₀ (min δ₁ d) ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hm₂ : min δ₀ (min δ₁ d) ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R, a, b, a', b', a'', b'', x, y, z, x', y', z', hR, hRR₁, hsub, hsub', hsub'', hch,
    hoff, hD', hH', o₁, o₂, o₃, -, -, -⟩ :=
    K s t (by linarith) hse het (by linarith)
  have hDc : ∀ l, D l = c s l := fun l => funext fun u => by rw [hD.1, hcv]
  have hHc : ∀ l, H l = hybridCurves c e χ s t l := fun l => funext fun u => by
    rw [hH.1, hG, hcv]
    simp only [hybridCurves]
  have hse' : |s - e| < d := abs_lt.2 ⟨by linarith, by linarith⟩
  have hθ : ∀ l u, |s + (t - s) * χ (c e l u) - e| < d := fun l u => by
    have h1 := hχ.mem_Icc (c e l u)
    exact abs_lt.2 ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
  have hbox : ∀ v, Icc (![a, a', a''] v) (![b, b', b''] v) ⊆ Icc (τ₀ v - w) (τ₀ v + w) :=
    fun v => by fin_cases v <;> assumption
  have hIO : ∀ {u τ}, u ∈ Icc (τ - w) (τ + w) → |u - τ| ≤ w :=
    fun h => abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have hmem : ∀ {α β : ℝ} {v : Fin 3} {u : ℝ}, Icc α β ⊆ Icc (τ₀ v - w) (τ₀ v + w) →
      u ∈ Icc α β → |u - τ₀ v| < d :=
    fun h hu => (hIO (h hu)).trans_lt hwd
  -- the arcs of each branch
  let α : Fin 3 → ℝ := ![a, a', a'']
  let β : Fin 3 → ℝ := ![b, b', b'']
  have hO : ∀ l u, (InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u) ↔
      ∃ v, InArc (κ v) (α v) (β v) l u := fun l u => by simp [κ, α, β, Fin.exists_fin_succ]
  have honly : ∀ v u, |u - τ₀ v| ≤ w →
      (InArc i a b (κ v) u ∨ InArc j a' b' (κ v) u ∨ InArc k a'' b'' (κ v) u) →
      InArc (κ v) (α v) (β v) (κ v) u := fun v u hu h => by
    obtain ⟨v', hv'⟩ := (hO _ _).1 h
    by_cases hvv : v = v'
    · subst hvv
      exact hv'
    · exact absurd hv' (not_inArc_of_forall_not_sameParam (hsame v v' hvv) hu (hbox v'))
  have hmid : ∀ v, τ₀ v ∈ Ioo (α v) (β v) := fun v => by
    refine mem_Ioo_of_inArc hwpi (hbox v) (honly v _ (by simpa using hw.le) ?_)
    by_contra hno
    exact hoff (κ v) (τ₀ v) hno (by rw [hx]; exact mem_ball_self hρ)
  -- off the arcs and at their ends
  have hend : ∀ v u, u = α v ∨ u = β v → ρ ≤ dist (c e (κ v) u) (c e i s₀) := fun v u hu => by
    have hlt : α v ≤ β v := ((hmid v).1.trans (hmid v).2).le
    have hu' : u ∈ Icc (α v) (β v) := by
      rcases hu with rfl | rfl
      exacts [left_mem_Icc.2 hlt, right_mem_Icc.2 hlt]
    refine not_lt.1 fun hlt' => hoff (κ v) u (fun hO' => ?_) hlt'
    refine not_inArc_self hu' ?_ ?_ (honly v u (hIO (hbox v hu')) hO')
    · linarith [(hbox v (left_mem_Icc.2 hlt)).1, (hbox v (right_mem_Icc.2 hlt)).2]
    · rcases hu with rfl | rfl <;> simp
  refine ⟨R, a, b, a', b', a'', b'', x, y, z, x', y', z', hR, hRR₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hsub.trans (Icc_subset_Icc (by linarith) (by linarith)),
      hsub'.trans (Icc_subset_Icc (by linarith) (by linarith)),
      hsub''.trans (Icc_subset_Icc (by linarith) (by linarith))⟩
  · -- the slide
    have hself : ∀ {P : PlaneDiagram n} {l : Fin n} {α β : ℝ}, InjOn (P l) (Icc α β) →
        P.arcSelfMeet l α β = ∅ := fun h => eq_empty_of_forall_notMem fun p hp =>
      hp.2.2.1.ne (h hp.1 hp.2.1 hp.2.2.2)
    have h₀ : (0 : Fin 3) ≠ 1 := by decide
    have h₁ : (0 : Fin 3) ≠ 2 := by decide
    have h₂ : (1 : Fin 3) ≠ 2 := by decide
    rw [show c s = fun l => D l from funext fun l => (hDc l).symm] at hD'
    rw [show hybridCurves c e χ s t = fun l => H l from funext fun l => (hHc l).symm] at hH'
    refine ⟨fun l u g₁ g₂ g₃ => ?_, ⟨⟨fun l u => ?_, fun l u => ?_⟩, hself hD'.injOn₁,
      hself hD'.injOn₂, hself hD'.injOn₃, ?_⟩, ⟨⟨fun l u => ?_, fun l u => ?_⟩,
      hself hH'.injOn₁, hself hH'.injOn₂, hself hH'.injOn₃, ?_⟩, o₁, o₂, o₃⟩
    · have hno : ¬ (InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u) := by
        tauto
      exact ⟨by rw [hHc, hDc]; exact hch.eq_off l u hno, hover l u (hoff l u hno)⟩
    · rw [hDc]
      exact hch.mem_closedBall_left l u
    · rw [hDc]
      exact hch.mem_ball_left l u
    · have p₁ := arcMeet_eq_of_forall hD hD'.mem₁₂ hD'.eq_iff₁₂
        (hsame 0 1 h₀ _ _ (hIO (hsub (Ioo_subset_Icc_self hD'.mem₁₂.1)))
          (hIO (hsub' (Ioo_subset_Icc_self hD'.mem₁₂.2))))
        (T₁ s s _ _ (hse'.trans_le hd'.1) (hse'.trans_le hd'.1)
          ((hmem (v := 0) hsub (Ioo_subset_Icc_self hD'.mem₁₂.1)).trans_le hd'.1)
          ((hmem (v := 1) hsub' (Ioo_subset_Icc_self hD'.mem₁₂.2)).trans_le hd'.1))
      have p₂ := arcMeet_eq_of_forall hD hD'.mem₁₃ hD'.eq_iff₁₃
        (hsame 0 2 h₁ _ _ (hIO (hsub (Ioo_subset_Icc_self hD'.mem₁₃.1)))
          (hIO (hsub'' (Ioo_subset_Icc_self hD'.mem₁₃.2))))
        (T₃ s s _ _ (hse'.trans_le hd'.2.2.1) (hse'.trans_le hd'.2.2.1)
          ((hmem (v := 0) hsub (Ioo_subset_Icc_self hD'.mem₁₃.1)).trans_le hd'.2.2.1)
          ((hmem (v := 2) hsub'' (Ioo_subset_Icc_self hD'.mem₁₃.2)).trans_le hd'.2.2.1))
      have p₃ := arcMeet_eq_of_forall hD hD'.mem₂₃ hD'.eq_iff₂₃
        (hsame 1 2 h₂ _ _ (hIO (hsub' (Ioo_subset_Icc_self hD'.mem₂₃.1)))
          (hIO (hsub'' (Ioo_subset_Icc_self hD'.mem₂₃.2))))
        (T₂ s s _ _ (hse'.trans_le hd'.2.1) (hse'.trans_le hd'.2.1)
          ((hmem (v := 1) hsub' (Ioo_subset_Icc_self hD'.mem₂₃.1)).trans_le hd'.2.1)
          ((hmem (v := 2) hsub'' (Ioo_subset_Icc_self hD'.mem₂₃.2)).trans_le hd'.2.1))
      exact ⟨p₁.1, p₂.1, p₃.1, p₁.2, p₂.2, p₃.2⟩
    · rw [hHc]
      exact hch.mem_closedBall_right l u
    · rw [hHc]
      exact hch.mem_ball_right l u
    · have p₁ := arcMeet_eq_of_forall hH hH'.mem₁₂ hH'.eq_iff₁₂
        (hsame 0 1 h₀ _ _ (hIO (hsub (Ioo_subset_Icc_self hH'.mem₁₂.1)))
          (hIO (hsub' (Ioo_subset_Icc_self hH'.mem₁₂.2)))) (by
        simp only [hG]
        exact T₁ _ _ _ _ ((hθ i x'.1).trans_le hd'.1) ((hθ j x'.2).trans_le hd'.1)
          ((hmem (v := 0) hsub (Ioo_subset_Icc_self hH'.mem₁₂.1)).trans_le hd'.1)
          ((hmem (v := 1) hsub' (Ioo_subset_Icc_self hH'.mem₁₂.2)).trans_le hd'.1))
      have p₂ := arcMeet_eq_of_forall hH hH'.mem₁₃ hH'.eq_iff₁₃
        (hsame 0 2 h₁ _ _ (hIO (hsub (Ioo_subset_Icc_self hH'.mem₁₃.1)))
          (hIO (hsub'' (Ioo_subset_Icc_self hH'.mem₁₃.2)))) (by
        simp only [hG]
        exact T₃ _ _ _ _ ((hθ i y'.1).trans_le hd'.2.2.1) ((hθ k y'.2).trans_le hd'.2.2.1)
          ((hmem (v := 0) hsub (Ioo_subset_Icc_self hH'.mem₁₃.1)).trans_le hd'.2.2.1)
          ((hmem (v := 2) hsub'' (Ioo_subset_Icc_self hH'.mem₁₃.2)).trans_le hd'.2.2.1))
      have p₃ := arcMeet_eq_of_forall hH hH'.mem₂₃ hH'.eq_iff₂₃
        (hsame 1 2 h₂ _ _ (hIO (hsub' (Ioo_subset_Icc_self hH'.mem₂₃.1)))
          (hIO (hsub'' (Ioo_subset_Icc_self hH'.mem₂₃.2)))) (by
        simp only [hG]
        exact T₂ _ _ _ _ ((hθ j z'.1).trans_le hd'.2.1) ((hθ k z'.2).trans_le hd'.2.1)
          ((hmem (v := 1) hsub' (Ioo_subset_Icc_self hH'.mem₂₃.1)).trans_le hd'.2.1)
          ((hmem (v := 2) hsub'' (Ioo_subset_Icc_self hH'.mem₂₃.2)).trans_le hd'.2.1))
      exact ⟨p₁.1, p₂.1, p₃.1, p₁.2, p₂.2, p₃.2⟩
  · -- the rim
    intro E hE v
    have hEc : ∀ u, dist (E (κ v) u) (c e (κ v) u) ≤ η v ∧
        dist (deriv (E (κ v)) u) (deriv (c e (κ v)) u) ≤ η v := fun u => by
      rcases hE with rfl | rfl
      · have h3 := HC s s (abs_lt.2 ⟨by linarith, by linarith⟩)
          (abs_lt.2 ⟨by linarith, by linarith⟩) (κ v) u
        rw [Diagram.hybridCurves_self, ← hDc] at h3
        exact ⟨h3.1.le.trans (hεη v), h3.2.le.trans (hεη v)⟩
      · have h3 := HC s t (abs_lt.2 ⟨by linarith, by linarith⟩)
          (abs_lt.2 ⟨by linarith, by linarith⟩) (κ v) u
        rw [← hHc] at h3
        exact ⟨h3.1.le.trans (hεη v), h3.2.le.trans (hεη v)⟩
    have key : ∀ u, u = α v ∨ u = β v → _ := fun u hu =>
      Tr v (E (κ v)) hEc u (hIO (hbox v (by
        have hlt : α v ≤ β v := ((hmid v).1.trans (hmid v).2).le
        rcases hu with rfl | rfl
        exacts [left_mem_Icc.2 hlt, right_mem_Icc.2 hlt])))
        (by rw [hx]; exact hend v u hu)
    rw [hx] at key
    exact ⟨(key (α v) (.inl rfl)).1 (hmid v).1, (key (β v) (.inr rfl)).2 (hmid v).2⟩
  · rw [hDc i, hDc j]
    exact (S₁ s x.1 x.2 (hse'.trans_le hd'.2.2.2.1)
      ((hmem (v := 0) hsub (Ioo_subset_Icc_self hD'.mem₁₂.1)).trans_le hd'.2.2.2.1)
      ((hmem (v := 1) hsub' (Ioo_subset_Icc_self hD'.mem₁₂.2)).trans_le hd'.2.2.2.1)).symm
  · rw [hDc i, hDc k]
    exact (S₂ s y.1 y.2 (hse'.trans_le hd'.2.2.2.2.1)
      ((hmem (v := 0) hsub (Ioo_subset_Icc_self hD'.mem₁₃.1)).trans_le hd'.2.2.2.2.1)
      ((hmem (v := 2) hsub'' (Ioo_subset_Icc_self hD'.mem₁₃.2)).trans_le hd'.2.2.2.2.1)).symm
  · rw [hDc j, hDc k]
    exact (S₃ s z.1 z.2 (hse'.trans_le hd'.2.2.2.2.2)
      ((hmem (v := 1) hsub' (Ioo_subset_Icc_self hD'.mem₂₃.1)).trans_le hd'.2.2.2.2.2)
      ((hmem (v := 2) hsub'' (Ioo_subset_Icc_self hD'.mem₂₃.2)).trans_le hd'.2.2.2.2.2)).symm

end FurtherProofs.LasagnaBraid

end
