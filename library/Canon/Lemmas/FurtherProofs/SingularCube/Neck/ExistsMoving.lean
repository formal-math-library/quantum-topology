/-
Necks which move exist in the place of two changes.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubePlace
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Moving
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.OverBall
import Canon.Lemmas.Topology.CollarTime

/-!
# Moving necks exist

A host of the changes of a crossing contains a neck which goes round a component of the link and
round two changes.

## Main result

* `FurtherProofs.SingularCube.CubeEquations.exists_isMovingNeck`
-/

open scoped Manifold ContDiff Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample Orbifold SplitCircles

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

section

variable {K ε l : ℝ} {j : Circle × S2 → ℝ × (Circle × ℂ)} {f : ℝ × (Circle × ℂ) → ℝ}
  {c : ℝ × (Circle × S2) → ℝ × (Circle × ℂ)}

/-- The collar is shrunk. -/
private def shrink (l : ℝ) (p : ℝ × (Circle × S2)) : ℝ × (Circle × S2) := (l * p.1, p.2)

private theorem isLocalDiffeomorph_shrink (hl : 0 < l) : IsLocalDiffeomorph
    (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2))) ∞ (shrink l) :=
  IsLocalDiffeomorph.prodMap (ContinuousLinearEquiv.smulLeft
    (Units.mk0 l hl.ne') : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph
      (Diffeomorph.refl ((𝓡 1).prod (𝓡 2)) (Circle × S2) ∞).isLocalDiffeomorph

private theorem shrink_mem (hl : 0 < l) (hl' : l ≤ 1) {p : ℝ × (Circle × S2)}
    (hp : p.1 ∈ Ioo (-1 : ℝ) 1) : (shrink l p).1 ∈ Ioo (-1 : ℝ) 1 := by
  constructor <;> simp only [shrink] <;> nlinarith [hp.1, hp.2]

private theorem IsNeckCollar.shrink (hc : IsNeckCollar ε j f c) (hl : 0 < l) (hl' : l ≤ 1) :
    IsNeckCollar ε j f (c ∘ shrink l) where
  injOn := hc.injOn.comp (fun p _ p' _ h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (mul_left_cancel₀ hl.ne' h1) h2) fun p hp => ⟨shrink_mem hl hl' hp.1, trivial⟩
  apply_zero u hu := by
    rw [← hc.apply_zero u hu, comp_apply, SingularCube.shrink, mul_zero]
  range_eq := by
    simp only [comp_apply, SingularCube.shrink, mul_zero]
    exact hc.range_eq
  isLocalDiffeomorphAt hp := IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_shrink hl _)
    (hc.isLocalDiffeomorphAt (shrink_mem hl hl' hp))
  neg_iff hp := (hc.neg_iff (shrink_mem hl hl' hp)).trans (by simp [SingularCube.shrink,
    mul_neg_iff, hl, hl.le])

/-- The sides of the neck. -/
private theorem IsNeckCollar.nonpos_iff (hc : IsNeckCollar ε j f c) {p : ℝ × (Circle × S2)}
    (hp : p.1 ∈ Ioo (-1 : ℝ) 1) : f (c p) ≤ 0 ↔ p.1 ≤ 0 := by
  have h1 : f (c p) = 0 ↔ p.1 = 0 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨u, hu⟩ := hc.range_eq.ge h
      exact (congrArg Prod.fst (hc.injOn ⟨by norm_num, trivial⟩ ⟨hp, trivial⟩ hu)).symm
    · obtain ⟨t, u⟩ := p
      obtain rfl : t = 0 := h
      exact hc.range_eq.le (mem_range_self u)
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hc.neg_iff hp, h1]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]

/-- **The time on the collar** is a continuous function. -/
private theorem IsNeckCollar.exists_time (hc : IsNeckCollar ε j f c) (hj : IsNeckMap K ε j f)
    (hε : 0 < ε) (hK : 0 < K) {W : ℝ × (Circle × ℂ) → ℝ × Y}
    (hW : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W)
    (hWi : Injective W) (hl : 0 < l) (hl' : l ≤ 1 / 2) :
    ∃ τ : ℝ × Y → ℝ, Continuous τ ∧
      (∀ p : ℝ × (Circle × S2), p.1 ∈ Ioo (-1 : ℝ) 1 → τ (W (c (SingularCube.shrink l p))) = p.1) ∧
      (∀ p, |τ p| < 1 → ∃ u, p = W (c (SingularCube.shrink l (τ p, u)))) ∧
      ∀ p, τ p ≤ 0 ↔ p ∈ W '' {x | f x ≤ 0} := by
  have hl2 {p : ℝ × (Circle × S2)} (hp : p.1 ∈ Ioo (-2 : ℝ) 2) :
      (SingularCube.shrink l p).1 ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> simp only [SingularCube.shrink] <;> nlinarith [hp.1, hp.2]
  have hA := ((hj.isCompact hK hε).image hW.contMDiff.continuous).isClosed
  refine exists_continuous_collarTime (c := W ∘ c ∘ SingularCube.shrink l) hA ?_ (fun p hp => ?_)
    ?_ fun p hp => ?_
  · refine hWi.injOn.comp (hc.injOn.comp (fun p _ p' _ h => ?_) fun p hp => ⟨hl2 hp.1, trivial⟩)
      (mapsTo_univ _ _)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (mul_left_cancel₀ hl.ne' h1) h2
  · exact (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorph_shrink hl p) (hc.isLocalDiffeomorphAt (hl2 hp))) (hW _)).map_nhds_eq'
  · rintro p hp
    obtain ⟨x, hx, rfl⟩ := hA.frontier_subset hp
    have h1 : f x = 0 := by
      refine (mem_ofPred.1 hx).eq_of_not_lt fun h1 => hp.2 (interior_maximal (image_mono ?_)
        (hW.isOpenMap _ (isOpen_lt hj.contMDiff_equation.continuous continuous_const))
          (mem_image_of_mem W h1))
      exact fun x hx => (mem_ofPred.1 hx).le
    obtain ⟨u, hu⟩ := hc.range_eq.ge h1
    exact ⟨u, by simp only [comp_apply, SingularCube.shrink, mul_zero, hu]⟩
  · exact (hWi.mem_set_image (s := {x | f x ≤ 0})).trans ((hc.nonpos_iff (hl2 hp)).trans (by
      simp [SingularCube.shrink, mul_nonpos_iff, hl, hl.le]))

end

section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]

/-- A function on a ball in a manifold extends. -/
private theorem exists_extend {E : EuclideanSpace ℝ (Fin 3) → Y} {R r : ℝ} (hr : r < R)
    (hE : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ E) (hEi : InjOn E (ball 0 R))
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiffOn ℝ ∞ g (ball 0 R)) {C : Set ℝ}
    (hC : Convex ℝ C) (hC' : C.Nonempty) (hgC : MapsTo g (ball 0 R) C) :
    ∃ h : C^∞⟮𝓡 3, Y; 𝓘(ℝ), ℝ⟯, (∀ y, h y ∈ C) ∧ ∀ p, ‖p‖ ≤ r → h (E p) = g p := by
  let t (y : Y) : Set ℝ := {v | v ∈ C ∧ ∀ p, ‖p‖ ≤ r → E p = y → v = g p}
  have hrR {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ r) : p ∈ ball 0 R :=
    mem_ball_zero_iff.2 (hp.trans_lt hr)
  suffices h : ∀ y, ∃ U ∈ 𝓝 y, ∃ g : Y → ℝ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y by
    obtain ⟨h, hh⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 3) (n := ⊤) (t := t)
      (fun y v hv w hw a b ha hb hab => ⟨hC hv.1 hw.1 ha hb hab, fun p hp he => by
        rw [hv.2 p hp he, hw.2 p hp he, ← add_smul, hab, one_smul]⟩) h
    exact ⟨h, fun y => (hh y).1, fun p hp => (hh (E p)).2 p hp rfl⟩
  intro y
  by_cases hy : y ∈ E '' ball 0 R
  · refine ⟨_, (hE.isOpenMap _ isOpen_ball).mem_nhds hy, g ∘ invFunOn E (ball 0 R), ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (E p) ?_ (isLocalDiffeomorphAt_invFunOn isOpen_ball hEi hp (hE p)).contMDiffAt)
      rw [hEi.leftInvOn_invFunOn hp]
      exact (hg.contDiffAt (isOpen_ball.mem_nhds hp)).contMDiffAt
    · rintro _ ⟨p, hp, rfl⟩
      rw [comp_apply, hEi.leftInvOn_invFunOn hp]
      exact ⟨hgC hp, fun p' hp' h => congrArg g (hEi hp (hrR hp') h.symm)⟩
  · obtain ⟨c, hc⟩ := hC'
    have h1 := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) r).image
      hE.contMDiff.continuous).isClosed
    refine ⟨_, h1.isOpen_compl.mem_nhds fun ⟨p, hp, h⟩ => hy ⟨p, hrR (mem_closedBall_zero_iff.1 hp),
      h⟩, fun _ => c, contMDiffOn_const, fun y hy => ⟨hc, fun p hp h => ?_⟩⟩
    exact absurd ⟨p, mem_closedBall_zero_iff.2 hp, h⟩ hy

/-- One small circle in each turn. -/
private theorem exists_rowBump {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100) :
    ∃ (A : Set ℝ) (g : ℝ × ℝ → ℝ), IsRow A (3 * ε) (4 * ε) ∧ IsRowBump A (3 * ε) (4 * ε) g ∧
      ∀ y ∈ Icc (-Real.pi) Real.pi, ∀ z, g (y, z) = 1 ↔ y ^ 2 + z ^ 2 = (3 * ε) ^ 2 := by
  have hpi := Real.two_le_pi
  have h1 {n : ℤ} (hn : n ≠ 0) : 2 * Real.pi ≤ |(n * (2 * Real.pi) : ℝ)| := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith
  have hA : IsRow (range fun n : ℤ => (n * (2 * Real.pi) : ℝ)) (3 * ε) (4 * ε) := by
    refine ⟨by positivity, by linarith, ?_, fun {c} => ⟨?_, ?_⟩⟩
    · rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩ h
      have h2 : n - m ≠ 0 := fun h2 => h (by rw [sub_eq_zero.1 h2])
      have h3 := h1 h2
      push_cast at h3
      rw [← sub_mul]
      linarith
    · rintro ⟨n, hn⟩
      exact ⟨n - 1, by push_cast; linarith [hn]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by push_cast; ring⟩
  obtain ⟨g, hg⟩ := hA.exists_isRowBump
  refine ⟨_, g, hA, hg, fun y hy z => (hg.eq_one_iff _).trans ⟨?_, fun h => ⟨0, ⟨0, by simp⟩, ?_⟩⟩⟩
  · rintro ⟨_, ⟨n, rfl⟩, h⟩
    obtain rfl | hn := eq_or_ne n 0
    · simpa using h
    · have h2 := abs_le_of_sq_le_sq (by linarith [sq_nonneg z] : (y - n * (2 * Real.pi)) ^ 2 ≤
        (3 * ε) ^ 2) (by positivity)
      have h3 := abs_sub_abs_le_abs_sub (n * (2 * Real.pi) : ℝ) y
      rw [abs_sub_comm] at h3
      linarith [h1 hn, abs_le.2 hy]
  · simpa using h

variable {N n : ℕ} {Q : SaddleEquations} {L : (Fin N → Fin 3) → Set Y}
  {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y} {k : Fin N} {a b : Fin n} {θ : ℝ × Y → ℝ}

omit [IsManifold (𝓡 3) ∞ Y] [SigmaCompactSpace Y] in
/-- Before and after the changes the surface is the product of the line with a link. -/
private theorem exists_isConformalAt (Z : CubeEquations Q L φ) (h : IsSaddleCube L φ)
    (hθ : IsNeckTime φ k a b θ) {t : ℝ} {y : Y} (hy : ∀ l ≠ k, y ∉ φ l '' closedBall 0 (3 / 2))
    (ht : 1 ≤ |t|) {i : (Z.surface h n).Index} (hi : (θ (t, y), y) ∈ (Z.surface h n).source i) :
    ∃ v, IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((Z.surface h n).equation i) (Z.equation v ∘ Prod.snd)
      (θ (t, y), y) := by
  obtain ⟨c, hc⟩ : ∃ c, y ∈ φ k '' closedBall 0 1 → θ (t, y) ∈ restTimes k c := by
    obtain ht | ht := le_abs.1 ht
    · exact ⟨_, fun h => hθ.mem_restTimes_castSucc h (by linarith)⟩
    · exact ⟨_, fun h => hθ.mem_restTimes_succ h (by linarith)⟩
  obtain ⟨_, i', -, hi', h1⟩ := Z.mem_stillSet h (v := fun _ => c) (p := (θ (t, y), y))
    fun l hl => by
      have hb : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ closedBall 0 (3 / 2) :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
      obtain rfl := not_ne_iff.1 fun hlk => hy l hlk (image_mono hb hl)
      exact subset_closure (hc (image_mono ball_subset_closedBall hl))
  exact ⟨_, ((Z.surface h n).isEquationSystem.isConformalAt hi hi').trans h1⟩

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {F : QuaternionBundle T} {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {q : X ≃ₜ Y}

/-- **Moving necks exist** in the place of two changes. -/
theorem CubeEquations.exists_isMovingNeck (Z : CubeEquations Q L φ) (h : IsSaddleCube L φ)
    (hab : (a : ℕ) = b + 1) : ∃ K > 0, ∃ m₀ ≥ 5, K ≤ 1 / 2 ∧ 27 / K ^ 2 + 6 ≤ m₀ ^ 2 ∧
      ∀ m ≥ m₀, ∃ ε₀ > 0, ε₀ ≤ 1 / 100 ∧ 32 * ε₀ ≤ K ∧ 2 * (√3 * ε₀) * m < 1 ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {v : Fin N → Fin 3} {Ψ : Circle × ℂ → Y} {ρ : EuclideanSpace ℝ (Fin 3) → ℝ},
      IsHost F S (Z.cone v) q (√3 * ε) m Ψ →
      IsTongueEnd (φ k ∘ Knot.saddleTurn (b : ℕ)) (√3 * ε) m Ψ ρ →
      (∀ l ≠ k, Disjoint (range Ψ) (φ l '' closedBall 0 (3 / 2))) →
      ∃ O, IsOpen O ∧ φ k '' closedBall 0 1 ⊆ O ∧ ∀ s : C^∞⟮𝓡 3, Y; 𝓘(ℝ), ℝ⟯,
        (∀ y, s y ∈ Icc (0 : ℝ) 1) → (∀ y ∈ φ k '' closedBall 0 1, s y = 1) →
        (∀ y ∉ O, s y = 0) → ∃ (j : Circle × S2 → ℝ × (Circle × ℂ)) (f : ℝ × (Circle × ℂ) → ℝ)
          (A : Set ℝ) (r R : ℝ) (g : ℝ × ℝ → ℝ) (c : ℝ × (Circle × S2) → ℝ × (Circle × ℂ))
          (θ : ℝ × Y → ℝ) (κ : ℝ) (τ : ℝ × Y → ℝ), IsNeckMap K ε j f ∧ IsRow A r R ∧
          IsRowBump A r R g ∧ R < 1 ∧
          (∀ y ∈ Icc (-Real.pi) Real.pi, ∀ z, g (y, z) = 1 → y ^ 2 + z ^ 2 < (4 * ε) ^ 2) ∧
          IsNeckCollar ε j f c ∧ IsMovingNeck φ k a b Ψ s f c θ κ τ ∧
          ∀ (p : ℝ × (Circle × S2)) (i : (Z.surface h n).Index), p.1 ∈ Ioo (-1 : ℝ) 1 →
            (θ ((c p).1, Ψ (c p).2), Ψ (c p).2) ∈ (Z.surface h n).source i →
              IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2)))
                (fun p => (Z.surface h n).equation i (θ ((c p).1, Ψ (c p).2), Ψ (c p).2))
                  (fun p => (poleMap g p.2).1) p := by
  obtain ⟨K₀, hK₀, HK⟩ := exists_diffeomorph_neckCircle
  obtain ⟨K, hK, hKmin⟩ : ∃ K > 0, K ≤ min K₀ (1 / 2) := ⟨_, lt_min hK₀ (by norm_num), le_rfl⟩
  obtain ⟨ψ, hψ, hψP⟩ := HK K hK (hKmin.trans (min_le_left _ _))
  have hK' := hKmin.trans (min_le_right _ _)
  obtain ⟨ε₁, hε₁, Hj⟩ := exists_isNeckMap hK (hK'.trans (by norm_num))
  have hm₀ : 27 / K ^ 2 + 6 ≤ max 5 √(27 / K ^ 2 + 6) ^ 2 :=
    (Real.sqrt_le_left (by positivity)).1 (le_max_right _ _)
  refine ⟨K, hK, _, le_max_left _ _, hK', hm₀, fun m hm => ?_⟩
  have hm5 : 5 ≤ m := (le_max_left _ _).trans hm
  have hmK := hm₀.trans (pow_le_pow_left₀ (by positivity) hm 2)
  obtain ⟨ε₀, hε₀, hεmin⟩ : ∃ ε₀ > 0, ε₀ ≤ min ε₁ (min (1 / 100) (min (K / 32) (1 / (4 * m)))) :=
    ⟨_, by positivity, le_rfl⟩
  obtain ⟨hε1, hε2, hε3, hε4⟩ : ε₀ ≤ ε₁ ∧ ε₀ ≤ 1 / 100 ∧ ε₀ ≤ K / 32 ∧ ε₀ ≤ 1 / (4 * m) := by
    simpa only [le_min_iff] using hεmin
  have hεm : 2 * (√3 * ε₀) * m < 1 := by
    rw [le_div_iff₀ (by linarith)] at hε4
    have h2 : √3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    nlinarith [mul_pos hε₀ (by linarith : 0 < m)]
  refine ⟨ε₀, hε₀, hε2, by linarith, hεm, fun ε hε hεε v Ψ ρ hΨ hρ hd => ?_⟩
  replace hε1 := hεε.trans hε1
  replace hε2 := hεε.trans hε2
  replace hεm : 2 * (√3 * ε) * m < 1 := lt_of_le_of_lt (by gcongr) hεm
  obtain ⟨j, f, hj⟩ := Hj ε hε hε1
  obtain ⟨A, g, hA, hg, hg1⟩ := exists_rowBump hε hε2
  have hg2 {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 4) :
      ‖x‖ = 3 ∧ x 2 = 0 ↔ x 2 = 0 ∧ g (ε * x 1, ε * x 0) = 1 := by
    have h1 := abs_le.1 ((PiLp.norm_apply_le x 1).trans hx.le)
    rw [and_comm, hg1 _ ⟨by nlinarith [Real.two_le_pi], by nlinarith [Real.two_le_pi]⟩]
    refine and_congr_right fun h2 => ?_
    rw [← sq_eq_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, h2, ← mul_right_inj' (pow_ne_zero 2 hε.ne')]
    ring_nf
  have hg3 (y) (hy : y ∈ Icc (-Real.pi) Real.pi) (z) (h : g (y, z) = 1) :
      y ^ 2 + z ^ 2 < (4 * ε) ^ 2 := by
    rw [(hg1 y hy z).1 h]
    nlinarith
  let E (p : EuclideanSpace ℝ (Fin 3)) : Y := Ψ (tonguePoint ε p)
  have hE : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ E := fun p =>
    (isLocalDiffeomorph_tonguePoint_of_ne_zero hε.ne' p).comp _ _ (hΨ.isLocalDiffeomorph _)
  have hEi : InjOn E (ball 0 2) := fun p hp p' hp' h => by
    have h1 {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 2) : ε • p ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hp ⊢
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith
    refine smul_right_injective _ hε.ne' (injOn_tonguePoint (h1 hp) (h1 hp') ?_)
    simpa only [tonguePoint_smul] using hΨ.injective h
  have hφE {y : Y} (hy : y ∈ φ k '' closedBall 0 1) : ∃ x ∈ ball 0 (19 / 10), E x = y := by
    obtain ⟨z, hz, rfl⟩ := hy
    rw [mem_closedBall_zero_iff] at hz
    set w := (Knot.saddleTurn (b : ℕ)).symm z with hw
    have hw1 : ‖w‖ ≤ 1 := by rwa [hw, LinearIsometryEquiv.norm_map]
    refine ⟨√3 • w, ?_, ?_⟩
    · have h1 : √3 < 19 / 10 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) hw1).trans_lt h1
    · have h1 := hρ.eventually_eq.self_of_nhdsSet w (mem_closedBall_zero_iff.2 (by linarith))
      rw [hρ.eq_one hw1, one_smul, comp_apply, hw, LinearIsometryEquiv.apply_symm_apply] at h1
      rw [← h1, ← tonguePoint_smul, mul_comm, ← smul_smul, tonguePoint_smul]
  refine ⟨E '' ball 0 (19 / 10) ∩ φ k '' ball 0 (3 / 2), (hE.isOpenMap _ isOpen_ball).inter
    ((h.isLocalDiffeomorph k).isOpenMap _ isOpen_ball), subset_inter (fun y hy => hφE hy)
      (image_mono (closedBall_subset_ball (by norm_num))), fun s hs hs1 hs0 => ?_⟩
  -- the times of the two sheets
  have hsq {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ < 2) :
      9 - K * p 1 - p 0 ^ 2 - p 2 ^ 2 ∈ Icc (2 ^ 2 : ℝ) (4 ^ 2) := by
    have h1 := pow_lt_pow_left₀ hp (norm_nonneg p) two_ne_zero
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
    have h2 := abs_le.1 ((PiLp.norm_apply_le p 1).trans hp.le)
    constructor <;> nlinarith
  obtain ⟨r, hr, hrE⟩ := exists_extend (r := 19 / 10) (by norm_num) hE hEi
    (g := fun p => √(9 - K * p 1 - p 0 ^ 2 - p 2 ^ 2)) (C := Icc 2 4)
    (ContDiffOn.sqrt (by fun_prop) fun p hp =>
      ((by norm_num : (0 : ℝ) < 2 ^ 2).trans_le (hsq (mem_ball_zero_iff.1 hp)).1).ne')
    (convex_Icc 2 4) ⟨2, by norm_num⟩ fun p hp => by
      have h1 := hsq (mem_ball_zero_iff.1 hp)
      exact ⟨Real.le_sqrt_of_sq_le h1.1, (Real.sqrt_le_left (by norm_num)).2 h1.2⟩
  obtain ⟨θ, hθ, hθ1, hθ2, hθ3⟩ := exists_isNeckTime hr hs hs1
    (Fin.le_def.2 (by omega) : b ≤ a)
  let W (p : ℝ × (Circle × ℂ)) : ℝ × Y := (θ (p.1, Ψ p.2), Ψ p.2)
  have hW : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W :=
    fun p => IsLocalDiffeomorphAt.comp _ _
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap hΨ.isLocalDiffeomorph p)
        (isLocalDiffeomorph_prodMk_snd hθ.contMDiff (fun t y => (hθ.deriv_pos t y).ne') _)
  have hWi : Injective W := fun p p' h => by
    have h1 := hΨ.injective (Prod.ext_iff.1 h).2
    have h2 := (Prod.ext_iff.1 h).1
    simp only [W, h1] at h2
    exact Prod.ext ((hθ.strictMono _).injective h2) h1
  have hS := Z.isPlaceSurface h hab hθ (by positivity) hm5 hεm hΨ hρ hd
  have hC : IsClosed (tonguePoint ε '' closedBall 0 (19 / 10)) := ((isCompact_closedBall _ _).image
    (isLocalDiffeomorph_tonguePoint_of_ne_zero hε.ne').contMDiff.continuous).isClosed
  obtain ⟨c, δ, hc, hδ, hcf, hcC⟩ := hS.exists_isNeckCollar hm5 hε hK hK'
    (isStillNearNeck_turnEquation 2) hmK hj hε2 hg (by linarith) hg3 ψ hψ
    (fun x hx => (hψP x).trans (hg2 hx)) isOpen_univ (subset_univ _) hC
    (image_mono (closedBall_subset_closedBall (by norm_num)))
    (fun i t x hx ht hi => by
      obtain ⟨v', hv'⟩ := exists_isConformalAt Z h hθ (y := Ψ x) (fun l hl => disjoint_left.1
        (hd l hl) (mem_range_self x)) ht hi
      exact ⟨Z.equation v' ∘ Ψ, hv'.comp (φ := W) (x := (t, x)) hW.contMDiff⟩)
  obtain ⟨l, hl, hlmin⟩ : ∃ l > 0, l ≤ min (1 / 2) (1 / δ) := ⟨_, by positivity, le_rfl⟩
  have hl2 := hlmin.trans (min_le_left _ _)
  have hl1 : l ≤ 1 := hl2.trans (by norm_num)
  have hlδ : δ * l ≤ 1 := (le_div_iff₀' hδ).1 (hlmin.trans (min_le_right _ _))
  obtain ⟨τ, hτ, hτc, hτe, hτf⟩ := hc.exists_time hj hε hK hW hWi hl hl2
  have hτ0 : {p | τ p ≤ 0} = W '' {x | f x ≤ 0} := Set.ext hτf
  -- the two sheets
  have hcs {p : ℝ × (Circle × S2)} (hp : p.1 ∈ Ioo (-1 : ℝ) 1)
      (hs : s (Ψ (c (shrink l p)).2) ≠ 0) : (c (shrink l p)).2 = (c (0, p.2)).2 ∧
        ((W (c (shrink l p))).1 = eventTime k a - 3 - δ * l / 16 * p.1 ∨
          (W (c (shrink l p))).1 = eventTime k a + 9 / 2 +
            s (Ψ (c (shrink l p)).2) * (eventTime k b - eventTime k a) + δ * l / 16 * p.1) := by
    obtain ⟨⟨x, hx, hE'⟩, -⟩ := not_imp_comm.1 (hs0 (Ψ (c (shrink l p)).2)) hs
    have h1 : tonguePoint ε x = (c (shrink l p)).2 := hΨ.injective hE'
    obtain ⟨h2, h3⟩ := hcC _ (shrink_mem hl hl1 hp)
      (h1 ▸ mem_image_of_mem _ (ball_subset_closedBall hx))
    have h4 : f (c (0, p.2)) = 0 := hc.range_eq.le (mem_range_self p.2)
    have h5 : c (0, p.2) = ((c (0, p.2)).1, tonguePoint ε x) := Prod.ext rfl (h2.symm.trans h1.symm)
    rw [mem_ball_zero_iff] at hx
    rw [h5] at h4
    have h6 := hj.sq_eq hε hε2 hK (by linarith) (by linarith) h4
    have hr := hr (Ψ (c (shrink l p)).2)
    have h7 : (c (0, p.2)).1 ^ 2 = r (Ψ (c (shrink l p)).2) ^ 2 := by
      rw [← hE', hrE x hx.le, Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 2 ^ 2).trans
        (hsq (by linarith)).1), h6]
    have h8 : |δ * (l * p.1)| ≤ 1 := by
      rw [← mul_assoc, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_one₀ hlδ (abs_nonneg _) (abs_lt.2 hp).le
    have h8 := abs_le.1 h8
    simp only [W, shrink] at h2 h3 hr h7 ⊢
    refine ⟨h2, h3.imp (fun ⟨h9, h10⟩ => ?_) fun ⟨h9, h10⟩ => ?_⟩
    · have h11 : (c (0, p.2)).1 = -r (Ψ (c (l * p.1, p.2)).2) :=
        (sq_eq_sq_iff_eq_or_eq_neg.1 h7).resolve_left (by linarith [hr.1])
      rw [h10, hθ1 _ ⟨by linarith [hr.2], by linarith [hr.1]⟩, h11]
      ring
    · have h11 : (c (0, p.2)).1 = r (Ψ (c (l * p.1, p.2)).2) :=
        (sq_eq_sq_iff_eq_or_eq_neg.1 h7).resolve_right (by linarith [hr.1])
      rw [h10, hθ2 _ ⟨by linarith [hr.1], by linarith [hr.2]⟩, h11]
      ring
  refine ⟨j, f, A, 3 * ε, 4 * ε, g, c ∘ shrink l, θ, δ * l / 16, τ, hj, hA, hg, by linarith,
    hg3, hc.shrink hl hl1, { hθ with
      pos := by positivity
      continuous := hτ
      isCompact := hτ0 ▸ (hj.isCompact hK hε).image hW.contMDiff.continuous
      apply := hτc _
      exists_eq := hτe _
      exists_nonpos := fun {p} hp => ?_
      eq_or := fun {p} hp hs => by simpa [shrink] using hcs hp hs
      lt := fun {p} hp => ?_
      le_neg_one := fun {p} hp hpt => ?_ }, fun p i hp hi => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hτf p).1 hp
    exact ⟨x, hx, rfl⟩
  · obtain ⟨x, rfl⟩ : ∃ x, p = W x := by
      rcases le_or_gt (τ p) 0 with h1 | h1
      · obtain ⟨x, -, rfl⟩ := (hτf p).1 h1
        exact ⟨x, rfl⟩
      · obtain ⟨u, hu⟩ := hτe p (abs_lt.2 ⟨by linarith, hp⟩)
        exact ⟨_, hu⟩
    exact hθ3 _ _
  · obtain ⟨x, hx, hxp⟩ := hφE hp
    obtain ⟨t, ht, htp⟩ := intermediate_value_Icc (by norm_num : -(3 / 4) ≤ (3 / 4 : ℝ))
      (f := fun t => θ (t, p.2)) (hθ.contMDiff.continuous.comp (.prodMk_left _)).continuousOn
      ⟨(hθ.lt_eventTime hp).le.trans hpt.1, hpt.2.trans (hθ.eventTime_lt hp).le⟩
    have hWp : W (t, tonguePoint ε x) = p :=
      Prod.ext ((congrArg (fun y => θ (t, y)) hxp).trans htp) hxp
    rw [mem_ball_zero_iff] at hx
    have h1 : f (t, tonguePoint ε x) < 0 := by
      have h1 : !₂[x 0, x 1, x 2] = x := by
        ext i
        fin_cases i <;> rfl
      have h2 : ‖(!₂[t, x 0, x 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = t ^ 2 + x 0 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        rfl
      have h3 := pow_le_pow_left₀ (norm_nonneg x) hx.le 2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h3
      have h4 := sq_le_sq' (by linarith [ht.1]) ht.2
      refine h1 ▸ hj.neg_of_lt !₂[t, x 0, x 2] (x 1) (abs_le_of_sq_le_sq' ?_ (by norm_num)).2 ?_
      · linarith [sq_nonneg (x 1)]
      · linarith [(hsq (p := x) (by linarith)).1]
    by_contra! h2
    have h3 : τ p < 1 := ((hτf p).2 ⟨_, h1.le, hWp⟩).trans_lt one_pos
    obtain ⟨u, hu⟩ := hτe p (abs_lt.2 ⟨h2, h3⟩)
    have h4 : s (Ψ (c (shrink l (τ p, u))).2) = 1 :=
      (congrArg (fun p => s p.2) hu).symm.trans (hs1 _ hp)
    have h5 := (hcs (p := (τ p, u)) ⟨h2, h3⟩ (h4 ▸ one_ne_zero)).2
    have h6 : -1 ≤ δ * l * τ p := by nlinarith [mul_pos hδ hl]
    rw [← hu, h4] at h5
    rcases h5 with h5 | h5 <;> linarith [hpt.1, hpt.2]
  · exact ((hcf _ (shrink_mem hl hl1 hp)).2 i hi).comp (isLocalDiffeomorph_shrink hl).contMDiff

end

end FurtherProofs.SingularCube
