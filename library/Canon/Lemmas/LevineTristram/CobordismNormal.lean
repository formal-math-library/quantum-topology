/-
The nearest point and the turn of the normal planes of a link cobordism.
-/
import Canon.Lemmas.Analysis.NearestPointProjection
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.LevineTristram.NormalRotation
import Canon.Lemmas.LevineTristram.SpaceTime

/-!
# Normal data of a link cobordism

Near the surface of a link cobordism there is one nearest point of the surface, depending
smoothly on the point; outside the slab it moves with the height, and a whole neighbourhood of
constant radius has this property.  The orientation turns each normal plane by a quarter turn.

## Main results

* `Knot.LinkCobordism.exists_radius`: the neighbourhood of constant radius.
* `Knot.LinkCobordism.contDiffOn_turn`: the turn at the nearest point is smooth.
* `Knot.LinkCobordism.turn_turn`: it squares to `-1` on normal vectors.
-/

open Filter Set
open scoped ContDiff Topology Manifold

noncomputable section

namespace Knot

/-- The square of the sup norm is at most the square of the length. -/
theorem sq_norm_le_sqForm (v : SpaceTime) : ‖v‖ ^ 2 ≤ sqForm v v := by
  rw [sqForm_apply, real_inner_self_eq_norm_sq]
  rcases le_total ‖v.1‖ ‖v.2‖ with h | h
  · rw [Prod.norm_def, max_eq_right h, Real.norm_eq_abs, sq_abs, sq]
    nlinarith [sq_nonneg ‖v.1‖]
  · rw [Prod.norm_def, max_eq_left h]
    nlinarith [mul_self_nonneg v.2]

/-- The square of the length is at most twice the square of the sup norm. -/
theorem sqForm_le_two_mul (v : SpaceTime) : sqForm v v ≤ 2 * ‖v‖ ^ 2 := by
  have h1 : ‖v.1‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) 2
  have h2 : ‖v.2‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le v) 2
  rw [sqForm_apply, real_inner_self_eq_norm_sq]
  rw [Real.norm_eq_abs, sq_abs, sq] at h2
  linarith

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  (S : LinkCobordism L₀ L₁)

/-- The carrier of a cobordism is closed. -/
theorem isClosed_carrier : IsClosed S.carrier := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', ht⟩ := S.top'
  set C := S.carrier ∩ {p : SpaceTime | 0 ≤ p.2 ∧ p.2 ≤ 1}
  have hC : IsClosed C := S.isCompact'.isClosed
  have h : S.carrier = C ∪
      ({p : SpaceTime | p.2 ≤ 0} ∩ (fun p : SpaceTime => (p.1, (0 : ℝ))) ⁻¹' C) ∪
      ({p : SpaceTime | 1 ≤ p.2} ∩ (fun p : SpaceTime => (p.1, (1 : ℝ))) ⁻¹' C) := by
    ext ⟨x, t⟩
    simp only [C, mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage, le_refl, zero_le_one,
      and_true]
    constructor
    · intro hx
      rcases lt_trichotomy t 0 with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨h1.le, ((hb 0 hε).1 x).2 (((hb t (h1.trans hε)).1 x).1 hx)⟩)
      · exact Or.inl (Or.inl ⟨hx, h1.ge, h1.le.trans zero_le_one⟩)
      · rcases le_or_gt t 1 with h2 | h2
        · exact Or.inl (Or.inl ⟨hx, h1.le, h2⟩)
        · exact Or.inr ⟨h2.le, ((ht 1 (by linarith)).1 x).2
            (((ht t (by linarith)).1 x).1 hx)⟩
    · rintro ((⟨h, -⟩ | ⟨h1, h⟩) | ⟨h1, h⟩)
      · exact h
      · exact ((hb t (h1.trans_lt hε)).1 x).2 (((hb 0 hε).1 x).1 h)
      · exact ((ht t (by linarith)).1 x).2 (((ht 1 (by linarith)).1 x).1 h)
  rw [h]
  exact (hC.union ((isClosed_le continuous_snd continuous_const).inter
    (hC.preimage (by fun_prop)))).union
    ((isClosed_le continuous_const continuous_snd).inter (hC.preimage (by fun_prop)))

/-- Positive parametrizations of a cobordism are patches of its carrier. -/
theorem isImmersedPatch {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    (h : IsPositiveChart S.carrier S.coframe V φ) : IsImmersedPatch S.carrier V φ :=
  ⟨h.isOpen, h.contDiffOn, fun _ hq => h.injective_fderiv hq,
    fun _ hV' ho => h.exists_isOpen_image hV' ho⟩

/-- The nearest point of the carrier. -/
def proj : SpaceTime → SpaceTime := nearestPoint sqForm S.carrier

/-- The points near which the nearest point is unique and smooth. -/
def domain : Set SpaceTime := nearestDomain sqForm S.carrier

/-- The carrier lies in the domain of the nearest point. -/
theorem carrier_subset_domain : S.carrier ⊆ S.domain :=
  subset_nearestDomain sqForm_comm (fun _ => sqForm_pos) S.isClosed_carrier fun p hp => by
    obtain ⟨V, φ, h, hp⟩ := S.exists_chart' p hp
    exact ⟨V, φ, S.isImmersedPatch h, hp⟩

open Classical in
/-- The quarter turn of the normal plane at a point of the surface, from the orientation. -/
def pointTurn (p : SpaceTime) : SpaceTime →L[ℝ] SpaceTime :=
  if h : ∃ z : Set (ℝ × ℝ) × (ℝ × ℝ → SpaceTime) × (ℝ × ℝ),
      IsPositiveChart S.carrier S.coframe z.1 z.2.1 ∧ z.2.2 ∈ z.1 ∧ z.2.1 z.2.2 = p then
    planeTurn (fderiv ℝ h.choose.2.1 h.choose.2.2 (1, 0))
      (fderiv ℝ h.choose.2.1 h.choose.2.2 (0, 1))
  else 0

/-- The turn in any positive parametrization. -/
theorem pointTurn_eq {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    (hφ : IsPositiveChart S.carrier S.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V) :
    S.pointTurn (φ q) = planeTurn (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
  classical
  have h : ∃ z : Set (ℝ × ℝ) × (ℝ × ℝ → SpaceTime) × (ℝ × ℝ),
      IsPositiveChart S.carrier S.coframe z.1 z.2.1 ∧ z.2.2 ∈ z.1 ∧ z.2.1 z.2.2 = φ q :=
    ⟨(V, φ, q), hφ, hq, rfl⟩
  rw [pointTurn, dif_pos h]
  obtain ⟨hψ, hr, he⟩ := h.choose_spec
  obtain ⟨a, b, c, d, hdet, h1, h2⟩ := hψ.exists_fderiv_eq hφ hr hq he
  rw [h1, h2]
  exact planeTurn_comb _ _ hdet

/-- The partial derivatives of a positive parametrization span a positive area. -/
theorem areaSq_fderiv_pos {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    (hφ : IsPositiveChart S.carrier S.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V) :
    0 < areaSq (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) :=
  areaSq_pos fun x y h => by
    rw [← continuousLinearMap_apply_prodMk] at h
    have := hφ.injective_fderiv hq (h.trans (map_zero _).symm)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The turn at the nearest point. -/
def turn (y : SpaceTime) : SpaceTime →L[ℝ] SpaceTime := S.pointTurn (S.proj y)

/-- The turn at the nearest point is smooth. -/
theorem contDiffOn_turn : ContDiffOn ℝ ∞ S.turn S.domain := by
  intro y₀ hy₀
  obtain ⟨V, φ, hφ, q₀, hq₀, hp⟩ := S.exists_chart' _ (nearestPoint_mem hy₀)
  obtain ⟨W, r, hW, hpW, -, hr, -, hWr, -⟩ :=
    exists_nearestPoint_eq sqForm_comm (fun _ => sqForm_pos) S.isClosed_carrier
      (S.isImmersedPatch hφ) hq₀
  have hW' : IsOpen (S.domain ∩ S.proj ⁻¹' W) :=
    contDiffOn_nearestPoint.continuousOn.isOpen_inter_preimage isOpen_nearestDomain hW
  have hy₀' : y₀ ∈ S.domain ∩ S.proj ⁻¹' W := ⟨hy₀, show S.proj y₀ ∈ W by
    rw [proj, ← hp]; exact hpW⟩
  have heq : ∀ y ∈ S.domain ∩ S.proj ⁻¹' W, S.turn y =
      planeTurn (fderiv ℝ φ (r (S.proj y)) (1, 0)) (fderiv ℝ φ (r (S.proj y)) (0, 1)) := by
    intro y hy
    obtain ⟨hV, hn, -⟩ := hWr _ hy.2
    have hfix : nearestPoint sqForm S.carrier (S.proj y) = S.proj y :=
      nearestPoint_self (fun _ => sqForm_pos) (nearestPoint_mem hy.1)
    rw [turn, ← S.pointTurn_eq hφ hV, ← hn, hfix]
  have hD : ContDiffOn ℝ ∞ (fun q => fderiv ℝ φ q) V :=
    hφ.contDiffOn.fderiv_of_isOpen hφ.isOpen (by simp)
  have hs : ContDiffAt ℝ ∞ (fun y => r (S.proj y)) y₀ :=
    ((hr.contDiffAt (hW.mem_nhds hy₀'.2)).comp y₀
      (contDiffOn_nearestPoint.contDiffAt (isOpen_nearestDomain.mem_nhds hy₀)))
  have hD' : ∀ e : ℝ × ℝ,
      ContDiffAt ℝ ∞ (fun y => fderiv ℝ φ (r (S.proj y)) e) y₀ := fun e =>
    ((hD.contDiffAt (hφ.isOpen.mem_nhds (hWr _ hy₀'.2).1)).comp y₀ hs).clm_apply
      contDiffAt_const
  have hpl := (contDiffAt_planeTurn (S.areaSq_fderiv_pos hφ (hWr _ hy₀'.2).1)).comp
    y₀ ((hD' (1, 0)).prodMk (hD' (0, 1)))
  exact (hpl.congr_of_eventuallyEq (eventually_of_mem (hW'.mem_nhds hy₀') heq)).contDiffWithinAt

/-- Skewness of the turn. -/
theorem sqForm_turn (y v w : SpaceTime) : sqForm (S.turn y v) w = -sqForm v (S.turn y w) := by
  classical
  by_cases h : ∃ z : Set (ℝ × ℝ) × (ℝ × ℝ → SpaceTime) × (ℝ × ℝ),
      IsPositiveChart S.carrier S.coframe z.1 z.2.1 ∧ z.2.2 ∈ z.1 ∧ z.2.1 z.2.2 = S.proj y
  · simp only [turn, pointTurn, dif_pos h, sqForm_planeTurn]
  · rw [turn, pointTurn, dif_neg h]
    simp

/-- The turn takes its values normal to the surface. -/
theorem sqForm_fderiv_turn {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    (hφ : IsPositiveChart S.carrier S.coframe V φ) {y : SpaceTime} {q : ℝ × ℝ} (hq : q ∈ V)
    (hy : S.proj y = φ q) (w : SpaceTime) (h : ℝ × ℝ) :
    sqForm (fderiv ℝ φ q h) (S.turn y w) = 0 := by
  have hk : S.turn y (fderiv ℝ φ q h) = 0 := by
    rw [turn, hy, S.pointTurn_eq hφ hq,
      show fderiv ℝ φ q h = _ from continuousLinearMap_apply_prodMk (fderiv ℝ φ q) h.1 h.2,
      map_add, map_smul, map_smul, planeTurn_apply_left, planeTurn_apply_right, smul_zero,
      smul_zero, add_zero]
  have := S.sqForm_turn y (fderiv ℝ φ q h) w
  rw [hk, map_zero, zero_apply] at this
  linarith

/-- The turn squares to `-1` on the vectors normal to the surface. -/
theorem turn_turn {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    (hφ : IsPositiveChart S.carrier S.coframe V φ) {y : SpaceTime} {q : ℝ × ℝ} (hq : q ∈ V)
    (hy : S.proj y = φ q) {v : SpaceTime} (hv : ∀ h, sqForm (fderiv ℝ φ q h) v = 0) :
    S.turn y (S.turn y v) = -v := by
  rw [turn, hy, S.pointTurn_eq hφ hq]
  exact planeTurn_planeTurn (S.areaSq_fderiv_pos hφ hq) (hv _) (hv _)

/-- Where the carrier is a product over the heights of `I`, the nearest point of a point close to
it moves with the height over the heights of a smaller open set `J`. -/
theorem proj_of_product {K : Set (EuclideanSpace ℝ (Fin 3))} {I J : Set ℝ} (hJ : IsOpen J)
    (hJI : J ⊆ I) {c t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hI : ∀ x t, t ∈ I → ((x, t) ∈ S.carrier ↔ x ∈ K))
    (hfar : ∀ t ∈ J, ∀ s ∉ I, c ≤ (t - s) ^ 2) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : (x, t₀) ∈ S.domain)
    (hc : sqForm ((x, t₀) - S.proj (x, t₀)) ((x, t₀) - S.proj (x, t₀)) < c) {t : ℝ}
    (ht : t ∈ J) :
    (x, t) ∈ S.domain ∧ S.proj (x, t) = ((S.proj (x, t₀)).1, t) := by
  have hval : ∀ (a b : EuclideanSpace ℝ (Fin 3)) (s u : ℝ),
      sqForm ((a, s) - (b, u)) ((a, s) - (b, u)) = ‖a - b‖ ^ 2 + (s - u) ^ 2 := fun a b s u => by
    rw [sqForm_apply, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_sq, sq (s - u)]
  set X := {a | (a, t₀) ∈ S.domain ∧
    sqForm ((a, t₀) - S.proj (a, t₀)) ((a, t₀) - S.proj (a, t₀)) < c}
  have hline : Continuous fun a : EuclideanSpace ℝ (Fin 3) => (a, t₀) := by fun_prop
  have hXo : IsOpen X := by
    have hcont : ContinuousOn
        (fun y => sqForm (y - S.proj y) (y - S.proj y)) S.domain := by
      have hd : ContinuousOn (fun y => y - S.proj y) S.domain :=
        continuousOn_id.sub contDiffOn_nearestPoint.continuousOn
      exact (sqForm.continuous.comp_continuousOn hd).clm_apply hd
    exact (hcont.isOpen_inter_preimage isOpen_nearestDomain (isOpen_Iio (a := c))).preimage hline
  -- the nearest point over `t₀` is at the height `t₀`
  have hbase : ∀ a ∈ X, (S.proj (a, t₀)).2 = t₀ ∧ (S.proj (a, t₀)).1 ∈ K := by
    intro a ha
    obtain ⟨b, s, hbs⟩ : ∃ b s, S.proj (a, t₀) = (b, s) := ⟨_, _, rfl⟩
    have hmem : (b, s) ∈ S.carrier := hbs ▸ nearestPoint_mem ha.1
    have hlt := ha.2
    rw [hbs, hval] at hlt
    have hsI : s ∈ I := by
      by_contra hs
      nlinarith [hfar t₀ ht₀ s hs, sq_nonneg ‖a - b‖]
    have hbK : b ∈ K := (hI b s hsI).1 hmem
    have hs : s = t₀ := by
      by_contra hs
      have h := nearestPoint_lt ha.1 ((hI b t₀ (hJI ht₀)).2 hbK) fun h =>
        hs (congrArg Prod.snd (h.trans hbs)).symm
      rw [show nearestPoint sqForm S.carrier (a, t₀) = (b, s) from hbs, hval, hval, sub_self] at h
      nlinarith [sq_nonneg (t₀ - s)]
    rw [hbs]
    exact ⟨hs, hbK⟩
  have key : ∀ a ∈ X, ∀ u ∈ J, ((S.proj (a, t₀)).1, u) ∈ S.carrier ∧
      ∀ z ∈ S.carrier, z ≠ ((S.proj (a, t₀)).1, u) →
        sqForm ((a, u) - ((S.proj (a, t₀)).1, u)) ((a, u) - ((S.proj (a, t₀)).1, u)) <
          sqForm ((a, u) - z) ((a, u) - z) := by
    intro a ha u hu
    obtain ⟨hp2, hpK⟩ := hbase a ha
    set b := (S.proj (a, t₀)).1
    have hb : S.proj (a, t₀) = (b, t₀) := Prod.ext rfl hp2
    refine ⟨(hI b u (hJI hu)).2 hpK, ?_⟩
    rintro ⟨z, s⟩ hz hne
    rw [hval, hval, sub_self]
    have hlt := ha.2
    rw [hb, hval, sub_self] at hlt
    by_cases hs : s ∈ I
    · have hzK : z ∈ K := (hI z s hs).1 hz
      by_cases hzb : z = b
      · subst hzb
        have : s ≠ u := fun h => hne (by rw [h])
        have h2 : 0 < (u - s) ^ 2 := by
          have : u - s ≠ 0 := sub_ne_zero.2 this.symm
          positivity
        nlinarith
      · have h := nearestPoint_lt ha.1 ((hI z t₀ (hJI ht₀)).2 hzK) fun h =>
          hzb (congrArg Prod.fst (h.trans hb))
        rw [show nearestPoint sqForm S.carrier (a, t₀) = (b, t₀) from hb, hval, hval,
          sub_self] at h
        nlinarith [sq_nonneg (u - s)]
    · nlinarith [hfar u hu s hs, sq_nonneg ‖a - z‖]
  have hW : IsOpen (X ×ˢ J) := hXo.prod hJ
  have hproj : ∀ y ∈ X ×ˢ J, S.proj y = ((S.proj (y.1, t₀)).1, y.2) := fun y hy =>
    nearestPoint_eq_of_forall_lt (key y.1 hy.1 y.2 hy.2).1 (key y.1 hy.1 y.2 hy.2).2
  refine ⟨⟨X ×ˢ J, hW, ⟨⟨hx, hc⟩, ht⟩, ?_, fun y hy => ?_⟩, hproj (x, t) ⟨⟨hx, hc⟩, ht⟩⟩
  · have h1 : ContDiffOn ℝ ∞ (fun y : SpaceTime => S.proj (y.1, t₀)) (X ×ˢ J) :=
      contDiffOn_nearestPoint.comp (contDiffOn_fst.prodMk contDiffOn_const) fun y hy => hy.1.1
    exact (h1.fst.prodMk contDiffOn_snd).congr hproj
  · rw [show nearestPoint sqForm S.carrier y = _ from hproj y hy]
    exact key y.1 hy.1 y.2 hy.2

/-- Over the heights at which the surface is a product its turn does not depend on the height. -/
theorem pointTurn_product {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {I : Set ℝ}
    (hI : IsOpen I) (hS : ∀ x t, t ∈ I → ((x, t) ∈ S.carrier ↔ x ∈ L.carrier))
    (hc : ∀ i s, ∀ t ∈ I, S.coframe (L i s, t) = collarCoframe (deriv (L i) s)) (i : Fin n)
    (s : ℝ) {t : ℝ} (ht : t ∈ I) :
    S.pointTurn (L i s, t) = planeTurn (deriv (L i) s, 0) (0, 1) := by
  have hv : ∀ s, deriv (L i) s ≠ 0 := fun s h => by
    refine L.mfderiv_ne_zero i s ?_
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (L i) s = 0
    exact ContinuousLinearMap.ext_ring (by simpa using h)
  have h := (isPositiveChart_cylinderMap L S.coframe i hI s le_rfl
    fun τ hτ r => by rw [hc i r τ hτ]; exact wedge_collarCoframe_pos (hv r)).of_inter_eq
    (S' := S.carrier) (hI.preimage continuous_snd)
    (by
      ext ⟨x, u⟩
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hS x u h2).2 h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hS x u h2).1 h1, h2⟩)
    (fun q hq => hq.2) fun q hq => rfl
  have h' := S.pointTurn_eq h (q := (s, t))
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ht⟩
  rwa [L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd] at h'

/-- **A neighbourhood of constant radius.**  For some `δ` the points within `δ` of the surface
are in the domain of the nearest point, and below the slab, as above it, the nearest point and
the turn move with the height for the points near the surface. -/
theorem exists_radius : ∃ δ > 0, δ < 1 ∧
    (∀ y, ∀ z ∈ S.carrier, ‖y - z‖ ≤ δ → y ∈ S.domain) ∧
    (∀ x, (x, (0 : ℝ)) ∈ S.domain →
      sqForm ((x, 0) - S.proj (x, 0)) ((x, 0) - S.proj (x, 0)) ≤ 2 * δ ^ 2 → ∀ t ≤ δ,
      (x, t) ∈ S.domain ∧ S.proj (x, t) = ((S.proj (x, 0)).1, t) ∧
        S.turn (x, t) = S.turn (x, 0)) ∧
    ∀ x, (x, (1 : ℝ)) ∈ S.domain →
      sqForm ((x, 1) - S.proj (x, 1)) ((x, 1) - S.proj (x, 1)) ≤ 2 * δ ^ 2 → ∀ t, 1 - δ ≤ t →
      (x, t) ∈ S.domain ∧ S.proj (x, t) = ((S.proj (x, 1)).1, t) ∧
        S.turn (x, t) = S.turn (x, 1) := by
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  set ε := min (min ε₀ ε₁) 1
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) one_pos
  have he0 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have he1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨δ₁, hδ₁, hsub⟩ := S.isCompact'.exists_cthickening_subset_open isOpen_nearestDomain
    (inter_subset_left.trans S.carrier_subset_domain)
  set δ := min δ₁ (ε / 4)
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  have hδc : 2 * δ ^ 2 < (ε / 2) ^ 2 := by nlinarith
  have hbI : ∀ x t, t ∈ Iio ε → ((x, t) ∈ S.carrier ↔ x ∈ L₀.carrier) :=
    fun x t h => (hb t (lt_of_lt_of_le h he0)).1 x
  have htI : ∀ x t, t ∈ Ioi (1 - ε) → ((x, t) ∈ S.carrier ↔ x ∈ L₁.carrier) :=
    fun x t h => (ht t (by linarith [mem_Ioi.1 h])).1 x
  -- the products
  have hbot : ∀ x, (x, (0 : ℝ)) ∈ S.domain →
      sqForm ((x, 0) - S.proj (x, 0)) ((x, 0) - S.proj (x, 0)) ≤ 2 * δ ^ 2 → ∀ t < ε / 2,
      (x, t) ∈ S.domain ∧ S.proj (x, t) = ((S.proj (x, 0)).1, t) := fun x hx hc t h =>
    S.proj_of_product (J := Iio (ε / 2)) isOpen_Iio (Iio_subset_Iio (by linarith))
      (t₀ := 0) (mem_Iio.2 (by linarith)) hbI (fun u hu s hs => by
        have h1 : ε / 2 ≤ s - u := by linarith [mem_Iio.1 hu, not_lt.1 (mt mem_Iio.2 hs)]
        nlinarith) hx (hc.trans_lt hδc) h
  have htop : ∀ x, (x, (1 : ℝ)) ∈ S.domain →
      sqForm ((x, 1) - S.proj (x, 1)) ((x, 1) - S.proj (x, 1)) ≤ 2 * δ ^ 2 → ∀ t, 1 - ε / 2 < t →
      (x, t) ∈ S.domain ∧ S.proj (x, t) = ((S.proj (x, 1)).1, t) := fun x hx hc t h =>
    S.proj_of_product (J := Ioi (1 - ε / 2)) isOpen_Ioi (Ioi_subset_Ioi (by linarith))
      (t₀ := 1) (mem_Ioi.2 (by linarith)) htI (fun u hu s hs => by
        have h1 : ε / 2 ≤ u - s := by linarith [mem_Ioi.1 hu, not_lt.1 (mt mem_Ioi.2 hs)]
        nlinarith) hx (hc.trans_lt hδc) h
  refine ⟨δ, hδ, by linarith [min_le_right (min ε₀ ε₁) 1], fun y z hz hyz => ?_, fun x hx hc t h =>
    ?_, fun x hx hc t h => ?_⟩
  · -- a nearby point is over the slab, or over one of the products
    have hin : ∀ w ∈ S.carrier, w.2 ∈ Icc (0 : ℝ) 1 → ∀ v : SpaceTime, ‖v - w‖ ≤ δ → v ∈ S.domain :=
      fun w hw hwI v hv => hsub (Metric.mem_cthickening_of_dist_le v w δ₁ _ ⟨hw, hwI⟩
        ((dist_eq_norm v w).le.trans (hv.trans (min_le_left _ _))))
    have hhor : ‖y.1 - z.1‖ ≤ δ := (norm_fst_le (y - z)).trans hyz
    have hver : |y.2 - z.2| ≤ δ := (norm_snd_le (y - z)).trans hyz
    have hflat : ∀ u : ℝ, ‖((y.1, u) : SpaceTime) - (z.1, u)‖ ≤ δ := fun u => by
      simp [Prod.norm_def, hhor]
    have hqf : ∀ (u : ℝ), (z.1, u) ∈ S.carrier → (y.1, u) ∈ S.domain →
        sqForm ((y.1, u) - S.proj (y.1, u)) ((y.1, u) - S.proj (y.1, u)) ≤ 2 * δ ^ 2 :=
      fun u hzu hyu => by
        have h1 : sqForm (((y.1, u) : SpaceTime) - (z.1, u)) ((y.1, u) - (z.1, u)) ≤ 2 * δ ^ 2 :=
          (sqForm_le_two_mul _).trans (by
            gcongr
            exact hflat u)
        rcases eq_or_ne ((z.1, u) : SpaceTime) (S.proj (y.1, u)) with h | h
        · rwa [← h]
        · exact (nearestPoint_lt hyu hzu h).le.trans h1
    rcases lt_or_ge z.2 0 with h0 | h0
    · have hz0 : (z.1, (0 : ℝ)) ∈ S.carrier :=
        (hbI z.1 0 hε).2 ((hbI z.1 z.2 (h0.trans hε)).1 hz)
      have hy0 := hin _ hz0 ⟨le_rfl, zero_le_one⟩ _ (hflat 0)
      exact (hbot y.1 hy0 (hqf 0 hz0 hy0) y.2 (by linarith [(abs_le.1 hver).2])).1
    rcases le_or_gt z.2 1 with h1 | h1
    · exact hin z hz ⟨h0, h1⟩ y hyz
    · have hz1 : (z.1, (1 : ℝ)) ∈ S.carrier :=
        (htI z.1 1 (mem_Ioi.2 (by linarith))).2 ((htI z.1 z.2 (mem_Ioi.2 (by linarith))).1 hz)
      have hy1 := hin _ hz1 ⟨zero_le_one, le_rfl⟩ _ (hflat 1)
      exact (htop y.1 hy1 (hqf 1 hz1 hy1) y.2 (by linarith [(abs_le.1 hver).1])).1
  · obtain ⟨h1, h2⟩ := hbot x hx hc t (by linarith)
    obtain ⟨-, h3⟩ := hbot x hx hc 0 (by linarith)
    refine ⟨h1, h2, ?_⟩
    have hK : (S.proj (x, 0)).1 ∈ L₀.carrier :=
      (hbI _ 0 hε).1 (h3 ▸ nearestPoint_mem hx)
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hK
    have hcf : ∀ i s, ∀ u ∈ Iio ε, S.coframe (L₀ i s, u) = collarCoframe (deriv (L₀ i) s) :=
      fun i s u hu => (hb u (lt_of_lt_of_le hu he0)).2 i s
    show S.pointTurn (S.proj (x, t)) = S.pointTurn (S.proj (x, 0))
    rw [h2, show S.proj (x, 0) = ((S.proj (x, 0)).1, 0) from h3, ← hs,
      S.pointTurn_product isOpen_Iio hbI hcf i s (mem_Iio.2 (by linarith : t < ε)),
      S.pointTurn_product isOpen_Iio hbI hcf i s (mem_Iio.2 hε)]
  · obtain ⟨h1, h2⟩ := htop x hx hc t (by linarith)
    obtain ⟨-, h3⟩ := htop x hx hc 1 (by linarith)
    refine ⟨h1, h2, ?_⟩
    have hK : (S.proj (x, 1)).1 ∈ L₁.carrier :=
      (htI _ 1 (mem_Ioi.2 (by linarith))).1 (h3 ▸ nearestPoint_mem hx)
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hK
    have hcf : ∀ i s, ∀ u ∈ Ioi (1 - ε), S.coframe (L₁ i s, u) = collarCoframe (deriv (L₁ i) s) :=
      fun i s u hu => (ht u (by linarith [mem_Ioi.1 hu])).2 i s
    show S.pointTurn (S.proj (x, t)) = S.pointTurn (S.proj (x, 1))
    rw [h2, show S.proj (x, 1) = ((S.proj (x, 1)).1, 1) from h3, ← hs,
      S.pointTurn_product isOpen_Ioi htI hcf i s (mem_Ioi.2 (by linarith : 1 - ε < t)),
      S.pointTurn_product isOpen_Ioi htI hcf i s (mem_Ioi.2 (by linarith))]

end LinkCobordism

end Knot
