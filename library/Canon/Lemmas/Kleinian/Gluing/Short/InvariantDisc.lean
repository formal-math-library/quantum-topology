/-
Invariant discs of discrete groups and their small displacements.
-/
import Canon.Lemmas.Kleinian.Gluing.DisplacementTrace
import Canon.Lemmas.Kleinian.Univalent.HalfPlane
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Instances.Matrix

/-!
# Invariant discs

A holomorphic injection `k` of the unit disc carries an action of a group of matrices on the
half-plane, read in the disc about `i`, to Möbius maps.  Recentred at any point, the entries of an
element that moves that point a bounded hyperbolic distance are bounded.  In a discrete torsion
free group this leaves finitely many such elements, and two elements that move one point little
commute: in the coordinate about the point both are nearly lower unipotent, against Jørgensen.

## Main definitions

* `Kleinian.Gluing.InvariantDisc`: the data.
* `Kleinian.Gluing.pointChart`: the disc recentred at a point of the half-plane.

## Main results

* `Kleinian.Gluing.InvariantDisc.exists_entries_le`: the bounds on entries.
* `Kleinian.Gluing.InvariantDisc.finite_setOf_dist_le`: finitely many bounded displacements.
* `Kleinian.Gluing.InvariantDisc.exists_commute_of_dist_lt`: small displacements commute.
-/

open Complex Metric Set Filter Topology Matrix UpperHalfPlane Kleinian.Deformation
  Kleinian.Univalent
open scoped UpperHalfPlane ComplexConjugate MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- A holomorphic injection of the unit disc onto a domain invariant under `G`, together with the
action of `G` on the half-plane that it carries to the Möbius maps. -/
structure InvariantDisc (G : Subgroup SL(2, ℂ)) [MulAction G ℍ] (k : ℂ → ℂ) : Prop where
  /-- The chart is holomorphic. -/
  differentiableOn : DifferentiableOn ℂ k (ball 0 1)
  /-- The chart is injective. -/
  injOn : InjOn k (ball 0 1)
  /-- No element has its pole in the image. -/
  den_ne_zero : ∀ (g : G), ∀ u ∈ ball (0 : ℂ) 1,
    (g : SL(2, ℂ)) 1 0 * k u + (g : SL(2, ℂ)) 1 1 ≠ 0
  /-- The chart intertwines the action with the Möbius maps. -/
  apply_smul : ∀ (g : G) (τ : ℍ),
    k (discCoord UpperHalfPlane.I (g • τ)) =
      moebiusMap g (k (discCoord UpperHalfPlane.I τ))
  /-- Each element acts as a real Möbius map. -/
  exists_smul_eq : ∀ g : G, ∃ M : SL(2, ℝ), ∀ σ : ℍ, g • σ = M • σ
  /-- The action is free. -/
  smul_ne : ∀ g : G, g ≠ 1 → ∀ τ : ℍ, g • τ ≠ τ

/-- The chart with the disc recentred at the point `τ` of the half-plane. -/
def pointChart (k : ℂ → ℂ) (τ : ℍ) (u : ℂ) : ℂ :=
  k ((discChart τ u - (UpperHalfPlane.I : ℂ)) /
    (discChart τ u - conj (UpperHalfPlane.I : ℂ)))

/-- The recentred chart at the disc coordinate about `τ` is the chart at that about `i`. -/
theorem pointChart_discCoord (k : ℂ → ℂ) (τ σ : ℍ) :
    pointChart k τ (discCoord τ σ) = k (discCoord UpperHalfPlane.I σ) := by
  rw [pointChart, discChart_discCoord]
  rfl

/-- The recentred chart at its centre. -/
theorem pointChart_zero (k : ℂ → ℂ) (τ : ℍ) :
    pointChart k τ 0 = k (discCoord UpperHalfPlane.I τ) := by
  rw [← pointChart_discCoord k τ τ]
  simp [discCoord]

/-- A point of the disc is the coordinate about `τ` of a point of the half-plane. -/
theorem exists_discCoord_eq (τ : ℍ) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    ∃ σ : ℍ, discCoord τ σ = u :=
  ⟨_, discCoord_discChart τ hu⟩

/-- The recentred chart is holomorphic and injective with the same image. -/
theorem pointChart_spec {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1))
    (hinj : InjOn k (ball 0 1)) (τ : ℍ) :
    DifferentiableOn ℂ (pointChart k τ) (ball 0 1) ∧ InjOn (pointChart k τ) (ball 0 1) ∧
      pointChart k τ '' ball 0 1 = k '' ball 0 1 := by
  refine ⟨hk.comp ?_ ?_, ?_, ?_⟩
  · intro u hu
    have hd := (hasDerivAt_discChart τ (mem_ball_zero_iff.1 hu)).differentiableAt
    refine ((hd.sub_const _).div (hd.sub_const _) fun h => ?_).differentiableWithinAt
    have h1 := congrArg Complex.im (sub_eq_zero.1 h)
    have h2 : 0 < (discChart τ u).im := mapsTo_discChart τ hu
    simp at h1
    linarith
  · intro u hu
    exact discCoord_mem_ball UpperHalfPlane.I ⟨_, mapsTo_discChart τ hu⟩
  · intro u hu v hv huv
    obtain ⟨a, rfl⟩ := exists_discCoord_eq τ hu
    obtain ⟨b, rfl⟩ := exists_discCoord_eq τ hv
    rw [pointChart_discCoord, pointChart_discCoord] at huv
    have h := congrArg (discChart UpperHalfPlane.I)
      (hinj (discCoord_mem_ball _ _) (discCoord_mem_ball _ _) huv)
    rw [discChart_discCoord, discChart_discCoord] at h
    rw [UpperHalfPlane.ext h]
  · ext v
    constructor <;> rintro ⟨u, hu, rfl⟩
    · obtain ⟨σ, rfl⟩ := exists_discCoord_eq τ hu
      exact ⟨_, discCoord_mem_ball _ σ, (pointChart_discCoord k τ σ).symm⟩
    · obtain ⟨σ, rfl⟩ := exists_discCoord_eq UpperHalfPlane.I hu
      exact ⟨_, discCoord_mem_ball τ σ, pointChart_discCoord k τ σ⟩

/-- The scale of the chart at a point, as a unit. -/
def pointScale {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1)) (hinj : InjOn k (ball 0 1))
    (τ : ℍ) : ℂˣ :=
  Units.mk0 (deriv (pointChart k τ) 0) (StableMappingClass.Moduli.deriv_ne_zero_of_injOn
    isOpen_ball (pointChart_spec hk hinj τ).1 (pointChart_spec hk hinj τ).2.1
    (mem_ball_self one_pos))

/-- The disc coordinate of a point at bounded distance is bounded away from the circle. -/
theorem norm_discCoord_le {τ w : ℍ} {R : ℝ} (h : dist τ w ≤ R) :
    ‖discCoord τ w‖ ≤ Real.tanh (R / 2) := by
  rw [norm_discCoord, ← Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh, Real.artanh_tanh, dist_comm]
  linarith

/-- Two matrices that are nearly lower unipotent up to sign violate Jørgensen's inequality. -/
theorem jorgensen_lt_of_nearly_lower {g h : SL(2, ℂ)} {K n : ℝ} (hn : n ≤ 1) (hK : 1 ≤ K)
    (hg : ‖g 1 0‖ ≤ K ∧ ‖g 0 1‖ ≤ n ∧ ‖g 0 0 - g 1 1‖ ≤ n)
    (hh : ‖h 1 0‖ ≤ K ∧ ‖h 0 1‖ ≤ n ∧ ‖h 0 0 - h 1 1‖ ≤ n)
    (htr : ‖g.val.trace ^ 2 - 4‖ ≤ n) (hsmall : 21 * K ^ 2 * n < 1) :
    ‖g.val.trace ^ 2 - 4‖ + ‖(g * h * g⁻¹ * h⁻¹ : SL(2, ℂ)).val.trace - 2‖ < 1 := by
  obtain ⟨g10, g01, gd⟩ := hg
  obtain ⟨h10, h01, hd⟩ := hh
  have hn0 : 0 ≤ n := (norm_nonneg _).trans g01
  have hb : ∀ {a b c d : ℂ} {A B : ℝ}, ‖a‖ ≤ A → ‖b‖ ≤ B → ‖c‖ ≤ A → ‖d‖ ≤ B →
      ‖a * b - c * d‖ ≤ 2 * (A * B) := fun {a b c d A B} ha hb hc hd => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, two_mul]
    gcongr <;> exact (norm_nonneg _).trans ha
  set X := g.val * h.val - h.val * g.val
  have e00 : X 0 0 = g 0 1 * h 1 0 - h 0 1 * g 1 0 := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have e11 : X 1 1 = g 1 0 * h 0 1 - h 1 0 * g 0 1 := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have e01 : X 0 1 = g 0 1 * (h 1 1 - h 0 0) - h 0 1 * (g 1 1 - g 0 0) := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have e10 : X 1 0 = g 1 0 * (h 0 0 - h 1 1) - h 1 0 * (g 0 0 - g 1 1) := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have b00 : ‖X 0 0‖ ≤ 2 * (n * K) := e00 ▸ hb g01 h10 h01 g10
  have b11 : ‖X 1 1‖ ≤ 2 * (K * n) := e11 ▸ hb g10 h01 h10 g01
  have b01 : ‖X 0 1‖ ≤ 2 * (n * n) :=
    e01 ▸ hb g01 (norm_sub_rev (h 1 1) _ ▸ hd) h01 (norm_sub_rev (g 1 1) _ ▸ gd)
  have b10 : ‖X 1 0‖ ≤ 2 * (K * n) := e10 ▸ hb g10 hd h10 gd
  have hγ : ‖(g * h * g⁻¹ * h⁻¹ : SL(2, ℂ)).val.trace - 2‖ ≤ 8 * K ^ 2 * n := by
    rw [trace_commutator_sub_two, norm_neg, Matrix.det_fin_two]
    refine (hb (A := 2 * (K * n)) (B := 2 * (K * n)) (by rwa [mul_comm K]) b11
      (b01.trans (by nlinarith)) b10).trans ?_
    have := mul_le_mul_of_nonneg_left hn hn0
    nlinarith [mul_nonneg (sq_nonneg K) hn0]
  nlinarith [mul_nonneg (sq_nonneg K) hn0, one_le_pow₀ hK (n := 2)]

/-- The matrices of determinant one with entries below a given bound form a compact set. -/
theorem isCompact_setOf_entries_le (C : ℝ) : IsCompact {g : SL(2, ℂ) | ∀ i j, ‖g i j‖ ≤ C} := by
  have hemb : IsClosedEmbedding (Subtype.val : SL(2, ℂ) → Matrix (Fin 2) (Fin 2) ℂ) :=
    (isClosed_eq (continuous_id.matrix_det) continuous_const).isClosedEmbedding_subtypeVal
  have hpi : IsCompact (univ.pi fun _ : Fin 2 => univ.pi fun _ : Fin 2 => closedBall (0 : ℂ) C) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 C
  have h' : IsCompact {M : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, ‖M i j‖ ≤ C} := by
    refine (congrArg IsCompact (Set.ext fun M => ?_)).mp hpi
    exact ⟨fun h i j => mem_closedBall_zero_iff.1 (h i (mem_univ i) j (mem_univ j)),
      fun h i _ j _ => mem_closedBall_zero_iff.2 (h i j)⟩
  exact hemb.isCompact_preimage h'

/-- A discrete subgroup has finitely many elements with entries below a given bound. -/
theorem finite_setOf_entries_le (Γ : Subgroup SL(2, ℂ)) [DiscreteTopology Γ] (C : ℝ) :
    {g : SL(2, ℂ) | g ∈ Γ ∧ ∀ i j, ‖g i j‖ ≤ C}.Finite := by
  have hΓ : IsClosedEmbedding (Subtype.val : Γ → SL(2, ℂ)) :=
    (Subgroup.isClosed_of_discrete (H := Γ)).isClosedEmbedding_subtypeVal
  refine ((hΓ.isCompact_preimage (isCompact_setOf_entries_le C)).finite_of_discrete.image
    Subtype.val).subset ?_
  exact fun g hg => ⟨⟨g, hg.1⟩, hg.2, rfl⟩

variable {Γ G : Subgroup SL(2, ℂ)}

/-- In a torsion free group of matrices commuting is transitive. -/
theorem commute_trans_of_torsionFree
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) (hG : G ≤ Γ) {a b c : G} (hb : b ≠ 1)
    (hab : Commute a b) (hbc : Commute b c) : Commute a c := by
  have hb1 : (b : SL(2, ℂ)) ≠ 1 := fun h => hb (Subtype.ext h)
  exact (commute_map_iff (f := G.subtype) G.subtype_injective).1
    (Hyperbolic.commute_of_commute_of_ne hb1
      (fun h => hb1 (htf _ (hG b.2) 2 two_pos (by simp [h])))
      (hab.symm.map G.subtype) (hbc.map G.subtype))

namespace InvariantDisc

variable [MulAction G ℍ] {k : ℂ → ℂ}

/-- The action is by isometries. -/
theorem isIsometricSMul (hd : InvariantDisc G k) : IsIsometricSMul G ℍ :=
  ⟨fun g => by
    obtain ⟨M, hM⟩ := hd.exists_smul_eq g
    rw [show (fun σ : ℍ => g • σ) = fun σ => M • σ from funext hM]
    exact isometry_smul ℍ M⟩

/-- The recentred chart intertwines the action with the Möbius maps. -/
theorem pointChart_smul (hd : InvariantDisc G k) (g : G) (τ σ : ℍ) :
    pointChart k τ (discCoord τ (g • σ)) = moebiusMap g (pointChart k τ (discCoord τ σ)) := by
  rw [pointChart_discCoord, pointChart_discCoord, hd.apply_smul]

/-- Every element maps the image onto itself. -/
theorem image_eq (hd : InvariantDisc G k) (g : G) :
    moebiusMap g '' (k '' ball 0 1) = k '' ball 0 1 := by
  ext v
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨σ, rfl⟩ := exists_discCoord_eq UpperHalfPlane.I hu
    exact ⟨_, discCoord_mem_ball _ (g • σ), hd.apply_smul g σ⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨σ, rfl⟩ := exists_discCoord_eq UpperHalfPlane.I hu
    refine ⟨_, ⟨_, discCoord_mem_ball UpperHalfPlane.I (g⁻¹ • σ), rfl⟩, ?_⟩
    rw [← hd.apply_smul, smul_inv_smul]

/-- No element but one has a fixed point in the image. -/
theorem moebiusMap_ne (hd : InvariantDisc G k) {g : G} (hg : g ≠ 1) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) : moebiusMap g (k u) ≠ k u := by
  obtain ⟨σ, rfl⟩ := exists_discCoord_eq UpperHalfPlane.I hu
  rw [← hd.apply_smul]
  intro h
  have h' := congrArg (discChart UpperHalfPlane.I)
    (hd.injOn (discCoord_mem_ball _ _) (discCoord_mem_ball _ _) h)
  rw [discChart_discCoord, discChart_discCoord] at h'
  exact hd.smul_ne g hg σ (UpperHalfPlane.ext h')

/-- An element that moves a point at most `R` has entries bounded in terms of `R` in the
coordinate about that point, the lower right one away from zero as well. -/
theorem exists_entries_le (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Subgroup SL(2, ℂ)) [MulAction G ℍ] (k : ℂ → ℂ)
      (hd : InvariantDisc G k) (g : G) (τ : ℍ), dist τ (g • τ) ≤ R →
      1 / C ≤ ‖inCoordinate (pointChart k τ 0) (pointScale hd.differentiableOn hd.injOn τ)
        (g : SL(2, ℂ)) 1 1‖ ∧
      ∀ i j, ‖inCoordinate (pointChart k τ 0) (pointScale hd.differentiableOn hd.injOn τ)
        (g : SL(2, ℂ)) i j‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_entries_bound (Real.tanh_lt_one (R / 2))
  refine ⟨max C 1, le_max_right _ _, fun G _ k hd g τ hτ => ?_⟩
  obtain ⟨hdiff, hinj, himage⟩ := pointChart_spec hd.differentiableOn hd.injOn τ
  have hsub : ∀ u ∈ ball (0 : ℂ) 1, ∃ v ∈ ball (0 : ℂ) 1, pointChart k τ u = k v :=
    fun u hu => by
      obtain ⟨v, hv, e⟩ := himage ▸ mem_image_of_mem (pointChart k τ) hu
      exact ⟨v, hv, e.symm⟩
  obtain ⟨h1, h2⟩ := h _ g hdiff hinj
    (fun u hu => by obtain ⟨v, hv, e⟩ := hsub u hu; rw [e]; exact hd.den_ne_zero g v hv)
    (by rw [himage]; exact hd.image_eq g) (discCoord τ (g • τ)) (norm_discCoord_le hτ)
    (by rw [hd.pointChart_smul]; simp [discCoord])
    (pointScale hd.differentiableOn hd.injOn τ) rfl
  exact ⟨(one_div_le_one_div_of_le hC (le_max_left _ _)).trans h1,
    fun i j => (h2 i j).trans (le_max_left _ _)⟩

/-- Only finitely many elements move a point at most a given distance. -/
theorem finite_setOf_dist_le (hd : InvariantDisc G k) [DiscreteTopology Γ] (hG : G ≤ Γ)
    (τ : ℍ) (R : ℝ) : {g : G | dist τ (g • τ) ≤ R}.Finite := by
  obtain ⟨C, hC1, hC⟩ := exists_entries_le R
  set w := pointChart k τ 0
  set s := pointScale hd.differentiableOn hd.injOn τ
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  set c₀ := C / ‖(s : ℂ)‖
  set a₀ := C + c₀ * ‖w‖
  set B := max (max c₀ a₀) (C * ‖(s : ℂ)‖ + (c₀ * ‖w‖ ^ 2 + (a₀ + a₀) * ‖w‖))
  refine ((finite_setOf_entries_le Γ B).preimage Subtype.val_injective.injOn).subset
    fun g hg => ⟨hG g.2, ?_⟩
  obtain ⟨-, hb⟩ := hC G k hd g τ hg
  obtain ⟨e₀, e₁, e₂, e₃⟩ := inCoordinate_apply w s (g : SL(2, ℂ))
  generalize (g : SL(2, ℂ)) = m at hb e₀ e₁ e₂ e₃
  have hc : ‖m 1 0‖ ≤ c₀ := by
    rw [le_div_iff₀ (norm_pos_iff.2 hs), ← norm_mul, ← e₂]
    exact hb 1 0
  have hcw : ‖m 1 0 * w‖ ≤ c₀ * ‖w‖ := by rw [norm_mul]; gcongr
  have h11 : ‖m 1 1‖ ≤ a₀ := by
    have h := norm_sub_le (m 1 0 * w + m 1 1) (m 1 0 * w)
    rw [add_sub_cancel_left, ← e₃] at h
    linarith [hb 1 1]
  have h00 : ‖m 0 0‖ ≤ a₀ := by
    have h := norm_add_le (m 0 0 - m 1 0 * w) (m 1 0 * w)
    rw [sub_add_cancel, ← e₀] at h
    linarith [hb 0 0]
  have h01 : ‖m 0 1‖ ≤ C * ‖(s : ℂ)‖ + (c₀ * ‖w‖ ^ 2 + (a₀ + a₀) * ‖w‖) := by
    have hQ : ‖fixedPolynomial m w‖ ≤ C * ‖(s : ℂ)‖ := by
      have h := hb 0 1
      rwa [e₁, norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.2 hs)] at h
    rw [show m 0 1 = (m 1 0 * w ^ 2 + (m 1 1 - m 0 0) * w) - fixedPolynomial m w by
      rw [fixedPolynomial]; ring]
    refine (norm_sub_le _ _).trans ((add_comm _ _).trans_le (add_le_add hQ ?_))
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add h11 h00)
  intro i j
  fin_cases i <;> fin_cases j
  · exact h00.trans (le_max_of_le_left (le_max_right _ _))
  · exact h01.trans (le_max_right _ _)
  · exact hc.trans (le_max_of_le_left (le_max_left _ _))
  · exact h11.trans (le_max_of_le_left (le_max_right _ _))

/-- **Small displacements commute.** -/
theorem exists_commute_of_dist_lt :
    ∃ δ > (0 : ℝ), ∀ (Γ G : Subgroup SL(2, ℂ)) [DiscreteTopology Γ],
      (∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) → G ≤ Γ →
      ∀ [MulAction G ℍ] (k : ℂ → ℂ), InvariantDisc G k → ∀ (τ : ℍ) (g h : G),
        dist τ (g • τ) < δ → dist τ (h • τ) < δ → Commute g h := by
  obtain ⟨C, hC0, hC⟩ := exists_displacement_bound
  obtain ⟨K, hK1, hK⟩ := exists_entries_le 1
  set n := 1 / (22 * K ^ 2) with hn
  have hn0 : 0 < n := by positivity
  have hn1 : n ≤ 1 := by
    rw [hn, div_le_one (by positivity)]; nlinarith [one_le_pow₀ hK1 (n := 2)]
  -- the bound on the disc coordinate of the image
  set t := min (1 / 2) (min (n / C) (n ^ 2 / (C * (4 * K + 1)))) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > (0 : ℝ), Real.sinh (δ / 2) ≤ t :=
    ⟨2 * Real.arsinh t, by have := Real.arsinh_pos_iff.2 ht0; positivity,
      by rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]⟩
  refine ⟨min δ 1, by positivity, fun Γ G _ htf hG _ k hd τ g h hgτ hhτ => ?_⟩
  by_cases hg1 : g = 1
  · rw [hg1]; exact Commute.one_left h
  by_cases hh1 : h = 1
  · rw [hh1]; exact Commute.one_right g
  set w := pointChart k τ 0
  set s := pointScale hd.differentiableOn hd.injOn τ
  have key : ∀ a : G, a ≠ 1 → dist τ (a • τ) < min δ 1 →
      (‖inCoordinate w s (a : SL(2, ℂ)) 1 0‖ ≤ K ∧
        ‖inCoordinate w s (a : SL(2, ℂ)) 0 1‖ ≤ n ∧
        ‖inCoordinate w s (a : SL(2, ℂ)) 0 0 - inCoordinate w s (a : SL(2, ℂ)) 1 1‖ ≤ n) ∧
      ‖(inCoordinate w s (a : SL(2, ℂ))).val.trace ^ 2 - 4‖ ≤ n := by
    intro a ha hτa
    obtain ⟨-, hb⟩ := hK G k hd a τ (hτa.le.trans (min_le_right _ _))
    obtain ⟨hdiff, hinj, himage⟩ := pointChart_spec hd.differentiableOn hd.injOn τ
    have hsub : ∀ u ∈ ball (0 : ℂ) 1, ∃ v ∈ ball (0 : ℂ) 1, pointChart k τ u = k v :=
      fun u hu => by
        obtain ⟨v, hv, e⟩ := himage ▸ mem_image_of_mem (pointChart k τ) hu
        exact ⟨v, hv, e.symm⟩
    have hu : ‖discCoord τ (a • τ)‖ ≤ t := by
      rw [norm_discCoord, Real.tanh_eq_sinh_div_cosh]
      refine (div_le_self (Real.sinh_nonneg_iff.2 (by positivity)) (Real.one_le_cosh _)).trans
        ((Real.sinh_le_sinh.2 ?_).trans hδ)
      rw [dist_comm]
      linarith [hτa.le.trans (min_le_left _ _)]
    obtain ⟨hQ, hT⟩ := hC _ a hdiff hinj
      (fun u hu => by obtain ⟨v, hv, e⟩ := hsub u hu; rw [e]; exact hd.den_ne_zero a v hv)
      (fun u hu => by obtain ⟨v, hv, e⟩ := hsub u hu; rw [e]; exact hd.moebiusMap_ne ha hv)
      (by rw [himage]; exact hd.image_eq a) (discCoord τ (a • τ)) t hu (min_le_left _ _)
      (by rw [hd.pointChart_smul]; simp [discCoord])
    obtain ⟨e₀, e₁, e₂, e₃⟩ := inCoordinate_apply w s (a : SL(2, ℂ))
    have hb1 : ‖inCoordinate w s (a : SL(2, ℂ)) 0 1‖ ≤ C * t := by
      rw [e₁, norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.2 s.ne_zero)]
      exact hQ
    have hτr : ‖(inCoordinate w s (a : SL(2, ℂ))).val.trace ^ 2 - 4‖ ≤ C * t := by
      rw [trace_inCoordinate, Matrix.trace_fin_two]
      refine hT.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
      rw [sq]
      exact mul_le_of_le_one_left ht0.le ((min_le_left _ _).trans (by norm_num))
    have hCt : C * t ≤ n := by
      rw [← le_div_iff₀' hC0]
      exact (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨⟨hb 1 0, hb1.trans hCt, ?_⟩, hτr.trans hCt⟩
    generalize inCoordinate w s (a : SL(2, ℂ)) = m at hb hb1 hτr
    refine le_of_pow_le_pow_left₀ two_ne_zero hn0.le ?_
    rw [← norm_pow, show (m 0 0 - m 1 1) ^ 2 = (m.val.trace ^ 2 - 4) - 4 * (m 0 1 * m 1 0) by
      rw [Matrix.trace_fin_two]; linear_combination -4 * det_entries m]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have h1 : C * t * (4 * K + 1) ≤ n ^ 2 := by
      rw [mul_comm C, mul_assoc, ← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [mul_le_mul hb1 (hb 1 0) (norm_nonneg _) ((norm_nonneg _).trans hb1)]
  obtain ⟨hg, hgt⟩ := key g hg1 hgτ
  obtain ⟨hh, -⟩ := key h hh1 hhτ
  have hlt := jorgensen_lt_of_nearly_lower hn1 hK1 hg hh hgt (by rw [hn]; field_simp; norm_num)
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, trace_inCoordinate,
    trace_inCoordinate] at hlt
  exact (commute_map_iff (f := G.subtype) G.subtype_injective).1
    (Hyperbolic.commute_of_jorgensen_lt (fun g hg n hn h => .inl (htf g hg n hn h)) (hG g.2) (hG h.2)
      hlt)

end InvariantDisc

end Kleinian.Gluing
