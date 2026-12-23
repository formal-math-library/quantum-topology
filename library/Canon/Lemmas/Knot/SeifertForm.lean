/-
The Seifert form of a surface in Euclidean 3-space is a bilinear form on its first homology.
-/
import Canon.Lemmas.Knot.SeifertMatrixPushOff
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.FundamentalGroup.FreeLoop
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Analysis.Convex.PathConnected

/-!
# The Seifert form is well defined on homology

Let `F` be a compact connected smooth surface in `ℝ³`, with or without boundary, and `ν` a smooth
field of unit vectors normal to `F`.  For closed curves `a`, `b` of `F` and small `ε > 0` let
`b⁺` be the curve `b` pushed off by `ε` along `ν`.  This file proves, in terms that do not mention
Seifert matrices, that the linking number `lk (a, b⁺)` is a bilinear function of the classes of
`a` and `b` in the first homology of `F`, the abelianised fundamental group.

* `Knot.exists_addMonoidHom_linkingIntegral_add_smul`: for a fixed closed curve `K` off which `F`
  is pushed, `c ↦ lk (K, c⁺)` is given by a homomorphism on the abelianised fundamental group
  of `F`: the push-off is a continuous map from `F` to the complement of `K`, and the linking
  number with `K` is a homomorphism on the fundamental group of that complement
  (`Knot.linkingHom`).
* `Knot.exists_pos_forall_sub_smul_ne_add_smul`: the push-offs of `F` to its two sides do not
  meet, so `lk (a, b⁺) = lk (a⁻, b)` (`Knot.linkingIntegral_add_smul_eq_sub_smul`), which gives
  additivity in the first curve from additivity in the second.
* `Knot.eventually_curveLinkingNumber_eq_sum`: if the classes of curves `a' i` are the
  combinations of the classes of curves `a j` with integer coefficients `P j i`, then the matrix
  of the numbers `lk (a' i, a' k⁺)` is `Pᵀ S P`, where `S` is the matrix of the `lk (a j, a l⁺)`.
* `Knot.exists_matrix_eventually_curveLinkingNumber_eq_sum`: hence two families of curves whose
  classes are bases of the first homology, at any two base points, give congruent matrices.
  Base points are compared along a path, a connected surface being path connected
  (`Knot.pathConnectedSpace_of_surface`).
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- Near each of its points a smooth surface in `ℝ³`, with or without boundary, is path
connected: the point has an open neighbourhood all of whose points in the surface are joined to
it inside the surface. -/
theorem exists_isOpen_forall_joinedIn_of_surface {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) :
    ∃ N : Set (EuclideanSpace ℝ (Fin 3)), IsOpen N ∧ p ∈ N ∧ ∀ q ∈ N ∩ F, JoinedIn F p q := by
  have key : ∀ (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (H : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ H → p ∈ φ.source →
      φ '' (φ.source ∩ F) = φ.target ∩ H →
      ∃ N : Set (EuclideanSpace ℝ (Fin 3)), IsOpen N ∧ p ∈ N ∧ ∀ q ∈ N ∩ F, JoinedIn F p q := by
    intro φ H hH hps himg
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hps)
    have hNo : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ p) δ) :=
      φ.isOpen_inter_preimage Metric.isOpen_ball
    have hpN : p ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ p) δ := by
      refine ⟨hps, ?_⟩
      show φ p ∈ Metric.ball (φ p) δ
      exact Metric.mem_ball_self hδ
    refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ p) δ, hNo, hpN, ?_⟩
    rintro q ⟨⟨hqs, hqb'⟩, hqF⟩
    have hqb : φ q ∈ Metric.ball (φ p) δ := hqb'
    have hW : IsPathConnected (Metric.ball (φ p) δ ∩ H) :=
      ((convex_ball (φ p) δ).inter hH).isPathConnected
        ⟨φ p, Metric.mem_ball_self hδ, chart_mem_of_mem himg hps hp⟩
    have hcont : ContinuousOn φ.symm (Metric.ball (φ p) δ ∩ H) :=
      φ.continuousOn_symm.mono fun y hy => hball hy.1
    have hsub : φ.symm '' (Metric.ball (φ p) δ ∩ H) ⊆ F := by
      rintro _ ⟨y, hy, rfl⟩
      have : y ∈ φ '' (φ.source ∩ F) := by
        rw [himg]
        exact ⟨hball hy.1, hy.2⟩
      obtain ⟨x, hx, rfl⟩ := this
      rw [φ.left_inv hx.1]
      exact hx.2
    have hpW : p ∈ φ.symm '' (Metric.ball (φ p) δ ∩ H) :=
      ⟨φ p, ⟨Metric.mem_ball_self hδ, chart_mem_of_mem himg hps hp⟩, φ.left_inv hps⟩
    have hqW : q ∈ φ.symm '' (Metric.ball (φ p) δ ∩ H) :=
      ⟨φ q, ⟨hqb, chart_mem_of_mem himg hqs hqF⟩, φ.left_inv hqs⟩
    exact ((hW.image' hcont).joinedIn p hpW q hqW).mono hsub
  by_cases hC : p ∈ C
  · obtain ⟨φ, -, hps, himg, -⟩ := hedge p hC
    refine key φ _ ?_ hps himg
    intro x hx y hy s t hs ht _
    refine ⟨?_, ?_⟩
    · show (s • x + t • y) 0 = 0
      have hx0 : x 0 = 0 := hx.1
      have hy0 : y 0 = 0 := hy.1
      simp [hx0, hy0]
    · show 0 ≤ (s • x + t • y) 1
      have hx1 : 0 ≤ x 1 := hx.2
      have hy1 : 0 ≤ y 1 := hy.2
      simpa using add_nonneg (mul_nonneg hs hx1) (mul_nonneg ht hy1)
  · obtain ⟨φ, -, hps, himg⟩ := hint p ⟨hp, hC⟩
    refine key φ _ ?_ hps himg
    intro x hx y hy s t _ _ _
    show (s • x + t • y) 0 = 0
    have hx0 : x 0 = 0 := hx
    have hy0 : y 0 = 0 := hy
    simp [hx0, hy0]

/-- A connected smooth surface in `ℝ³`, with or without boundary, is path connected. -/
theorem pathConnectedSpace_of_surface {F C : Set (EuclideanSpace ℝ (Fin 3))} [ConnectedSpace F]
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) :
    PathConnectedSpace F := by
  obtain ⟨x₀⟩ : Nonempty F := inferInstance
  have hloc : ∀ x : F, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, Joined x y := by
    intro x
    obtain ⟨N, hN, hxN, hj⟩ := exists_isOpen_forall_joinedIn_of_surface hint hedge x.2
    refine ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtype_val, hxN, fun y hy => ?_⟩
    exact (joinedIn_iff_joined x.2 y.2).1 (hj y ⟨hy, y.2⟩)
  have hopen : IsOpen {y : F | Joined x₀ y} := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨U, hU, hyU, hj⟩ := hloc y
    exact ⟨U, fun z hz => Joined.trans hy (hj z hz), hU, hyU⟩
  have hclosed : IsClosed {y : F | Joined x₀ y} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨U, hU, hyU, hj⟩ := hloc y
    exact ⟨U, fun z hz hz' => hy (Joined.trans hz' (hj z hz).symm), hU, hyU⟩
  have huniv : {y : F | Joined x₀ y} = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x₀, Joined.refl x₀⟩
  refine ⟨⟨x₀⟩, fun x y => ?_⟩
  have hx : Joined x₀ x := by
    have : x ∈ {y : F | Joined x₀ y} := huniv ▸ Set.mem_univ x
    exact this
  have hy : Joined x₀ y := by
    have : y ∈ {y : F | Joined x₀ y} := huniv ▸ Set.mem_univ y
    exact this
  exact hx.symm.trans hy

/-- **The linking number with a push-off is a homomorphism.**  Let `K` be a closed curve of `ℝ³`
and let the push-off `p ↦ p + ε ν(p)` carry the set `F` off `K`.  Then the Gauss linking integral
of `K` with the push-off of a closed curve `c` of `F` only depends on the class of `c` in the
abelianised fundamental group of `F`, and it is additive in this class: it is `4π` times the
value of a homomorphism to the integers on the class of any element of the fundamental group
that represents `c`. -/
theorem exists_addMonoidHom_linkingIntegral_add_smul {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContinuousOn ν F) {ε : ℝ}
    {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) (hoff : ∀ p ∈ F, p + ε • ν p ∉ Set.range K)
    (x₀ : F) :
    ∃ Λ : Additive (Abelianization (FundamentalGroup F x₀)) →+ ℤ,
      ∀ (g : FundamentalGroup F x₀) (c : C(Circle, F)), FundamentalGroup.RepresentsLoop g c →
        ContDiff ℝ 1 (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
          ε • ν (c (Circle.exp t))) →
        linkingIntegral K (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
          ε • ν (c (Circle.exp t))) = 4 * Real.pi * Λ (Additive.ofMul (Abelianization.of g)) := by
  have hcont : Continuous fun p : F => (p : EuclideanSpace ℝ (Fin 3)) + ε • ν p :=
    continuous_subtype_val.add
      ((hν.comp_continuous continuous_subtype_val fun p => p.2).const_smul ε)
  let pushC : C(F, ↥(Set.range K)ᶜ) :=
    ⟨fun p => ⟨(p : EuclideanSpace ℝ (Fin 3)) + ε • ν p, hoff p p.2⟩, hcont.subtype_mk _⟩
  let φ : FundamentalGroup F x₀ →* Multiplicative ℤ :=
    (linkingHom hK hp (pushC x₀)).comp (FundamentalGroup.map pushC x₀)
  refine ⟨{ toFun := fun x => Multiplicative.toAdd (Abelianization.lift φ (Additive.toMul x))
            map_zero' := by simp
            map_add' := fun x y => by simp }, ?_⟩
  rintro g c ⟨q, hq⟩ hsm
  have h1 := FundamentalGroup.map_fundamentalGroupMulEquivOfPath pushC q g
  rw [hq] at h1
  have h2 := linkingHom_mulEquivOfPath hK hp (q.map pushC.continuous)
    (FundamentalGroup.map pushC x₀ g)
  rw [← h1] at h2
  have h3 := toAdd_linkingHom_mul hK hp hsm (fun u t h => hoff _ (c (Circle.exp t)).2 ⟨u, h⟩)
    ((FundamentalGroup.circleLoop c).map pushC.continuous) (fun s => rfl)
  show _ = 4 * Real.pi *
    ((Multiplicative.toAdd (Abelianization.lift φ (Abelianization.of g)) : ℤ) : ℝ)
  rw [Abelianization.lift_apply_of]
  show _ = 4 * Real.pi * ((Multiplicative.toAdd (linkingHom hK hp (pushC x₀)
    (FundamentalGroup.map pushC x₀ g)) : ℤ) : ℝ)
  have hmap : FundamentalGroup.map pushC (c 1) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((FundamentalGroup.circleLoop c).map pushC.continuous)) := rfl
  rw [← h2, hmap, ← h3]
  ring

/-- **The two sides of a surface.**  Let `F` be a compact smooth surface in `ℝ³` with boundary
curve `C`, and `ν` a field of unit vectors, continuous on `F`, orthogonal to the curves of `F`.
For every small enough `ε > 0`, the push-off of `F` by `u ε` against `ν` does not meet its
push-off by `(1 - u) ε` along `ν`, whatever `u ∈ [0, 1]`. -/
theorem exists_pos_forall_sub_smul_ne_add_smul {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsCompact F) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContinuousOn ν F)
    (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ F, ∀ q ∈ F,
      p - (u * ε) • ν p ≠ q + ((1 - u) * ε) • ν q := by
  obtain ⟨δ', hδ', hcone⟩ := exists_pos_forall_add_notMem_of_cone hF hint hedge
    (ν := fun p => -ν p) hν.neg (fun γ w hγ hw => by rw [inner_neg_left, ho γ w hγ hw, neg_zero])
    (κ := 1 / 2) (by norm_num)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hF.uniformContinuousOn_of_continuous hν) (1 / 2) (by norm_num)
  refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
  intro ε hε hε₀ u hu p hp q hq h
  have hw : q - p = -((u * ε) • ν p) - ((1 - u) * ε) • ν q := by
    have e : q - p = (q + ((1 - u) * ε) • ν q) - (p - (u * ε) • ν p) +
        (-((u * ε) • ν p) - ((1 - u) * ε) • ν q) := by abel
    rw [e, ← h]
    abel
  have h1u : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hnorm : ‖q - p‖ ≤ ε := by
    rw [hw]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul, norm_smul, hunit p hp, hunit q hq, mul_one, mul_one,
      Real.norm_of_nonneg (mul_nonneg hu.1 hε.le), Real.norm_of_nonneg (mul_nonneg h1u hε.le)]
    nlinarith
  have hd : dist (ν p) (ν q) < 1 / 2 := by
    refine huc p hp q hq ?_
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt hnorm (lt_of_lt_of_le hε₀ (min_le_left _ _))
  have hpq : 1 / 2 ≤ inner ℝ (ν p) (ν q) := by
    have e : inner ℝ (ν p) (ν q) = inner ℝ (ν p) (ν p) - inner ℝ (ν p) (ν p - ν q) := by
      rw [inner_sub_right]
      ring
    have hb : inner ℝ (ν p) (ν p - ν q) ≤ 1 / 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [hunit p hp, one_mul, ← dist_eq_norm]
      exact hd.le
    rw [e, real_inner_self_eq_norm_sq, hunit p hp]
    linarith
  have hin : ε / 2 ≤ inner ℝ (-ν p) (q - p) := by
    rw [hw, inner_neg_left, inner_sub_right, inner_neg_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, hunit p hp]
    nlinarith [mul_nonneg h1u hε.le, mul_nonneg hu.1 hε.le]
  have hne : q - p ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hin
    linarith
  refine hcone p hp (q - p) hne (lt_of_le_of_lt hnorm (lt_of_lt_of_le hε₀ (min_le_right _ _)))
    ?_ (by rwa [add_sub_cancel])
  linarith

/-- When the push-offs of `F` to its two sides do not meet, the linking integral of a closed
curve `a` of `F` with the push-off of a closed curve `b` of `F` along `ν` is the linking integral
of the push-off of `a` against `ν` with `b`: both curves are moved at once. -/
theorem linkingIntegral_add_smul_eq_sub_smul {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν) {ε : ℝ}
    (hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ F, ∀ q ∈ F,
      p - (u * ε) • ν p ≠ q + ((1 - u) * ε) • ν q)
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpb : Function.Periodic b (2 * Real.pi))
    (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) :
    linkingIntegral a (fun t => b t + ε • ν (b t)) =
      linkingIntegral (fun t => a t - ε • ν (a t)) b := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hg₁ : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      a p.2 - (Real.smoothTransition p.1 * ε) • ν (a p.2) :=
    ((ha.comp contDiff_snd).sub
      ((hσc.mul contDiff_const).smul (hν.comp (ha.comp contDiff_snd)))).of_le ENat.LEInfty.out
  have hg₂ : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      b p.2 + ((1 - Real.smoothTransition p.1) * ε) • ν (b p.2) :=
    ((hb.comp contDiff_snd).add
      (((contDiff_const.sub hσc).mul contDiff_const).smul
        (hν.comp (hb.comp contDiff_snd)))).of_le ENat.LEInfty.out
  have key := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => a s - (Real.smoothTransition u * ε) • ν (a s))
    (g₂ := fun u t => b t + ((1 - Real.smoothTransition u) * ε) • ν (b t)) hg₁ hg₂
    (fun u s => by simp only [hpa s]) (fun u t => by simp only [hpb t])
    (fun u s t => hne _ (hσ u) _ (haF s) _ (hbF t)) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, zero_smul,
    sub_zero, one_mul, sub_self] at key
  simpa using key

/-- The linking integral of a closed curve `K` with the push-off of a closed curve of `F` is
additive in the class of the curve: if the class of `c'` in the abelianised fundamental group of
`F` is the combination of the classes of curves `c j` with integer coefficients `n j`, then the
linking integral of `K` with the push-off of `c'` is the same combination of the linking
integrals of `K` with the push-offs of the `c j`. -/
theorem linkingIntegral_add_smul_eq_sum {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContinuousOn ν F) {ε : ℝ}
    {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) (hoff : ∀ p ∈ F, p + ε • ν p ∉ Set.range K)
    {x₀ : F} {r : ℕ} (c : Fin r → C(Circle, F)) (g : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ j, FundamentalGroup.RepresentsLoop (g j) (c j))
    (hsm : ∀ j, ContDiff ℝ 1 (fun t : ℝ => (c j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
      ε • ν (c j (Circle.exp t))))
    {c' : C(Circle, F)} {g' : FundamentalGroup F x₀}
    (hrep' : FundamentalGroup.RepresentsLoop g' c')
    (hsm' : ContDiff ℝ 1 (fun t : ℝ => (c' (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
      ε • ν (c' (Circle.exp t))))
    (n : Fin r → ℤ)
    (h : Additive.ofMul (Abelianization.of g') =
      ∑ j, n j • Additive.ofMul (Abelianization.of (g j))) :
    linkingIntegral K (fun t : ℝ => (c' (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
        ε • ν (c' (Circle.exp t))) =
      ∑ j, n j * linkingIntegral K (fun t : ℝ =>
        (c j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) + ε • ν (c j (Circle.exp t))) := by
  obtain ⟨Λ, hΛ⟩ := exists_addMonoidHom_linkingIntegral_add_smul hν hK hp hoff x₀
  rw [hΛ g' c' hrep' hsm', h, map_sum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hΛ (g j) (c j) (hrep j) (hsm j), map_zsmul, smul_eq_mul, Int.cast_mul]
  ring

/-- **Change of generators for the Seifert form.**  Let `F` be a compact smooth surface in `ℝ³`
with boundary curve `C` and a smooth field `ν` of unit normal vectors.  Let `a j` and `a' i` be
two families of smooth closed curves of `F`, represented by elements `g j` and `g' i` of the
fundamental group, such that in the abelianised fundamental group the class of `g' i` is the
combination of the classes of the `g j` with the integer coefficients `P j i`.  Then, for every
small enough `ε > 0`, the matrix of the linking numbers of the `a' i` with their push-offs by `ε`
along `ν` is `Pᵀ S P`, where `S` is the matrix of the linking numbers of the `a j` with their
push-offs.  So the linking number of a closed curve of `F` with the push-off of another one is a
bilinear function of their classes. -/
theorem eventually_curveLinkingNumber_eq_sum {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsCompact F) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {x₀ : F} {r r' : ℕ} (a : Fin r → C(Circle, F)) (g : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ j, FundamentalGroup.RepresentsLoop (g j) (a j))
    (hsm : ∀ j, ContDiff ℝ ∞ fun t : ℝ => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (a' : Fin r' → C(Circle, F)) (g' : Fin r' → FundamentalGroup F x₀)
    (hrep' : ∀ i, FundamentalGroup.RepresentsLoop (g' i) (a' i))
    (hsm' : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (P : Matrix (Fin r) (Fin r') ℤ)
    (hP : ∀ i, Additive.ofMul (Abelianization.of (g' i)) =
      ∑ j, P j i • Additive.ofMul (Abelianization.of (g j))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i k,
      curveLinkingNumber (fun t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (fun t => (a' k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
            ε • ν (a' k (Circle.exp t))) =
        ∑ j, ∑ l, P j i *
          curveLinkingNumber (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
            (fun t => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
              ε • ν (a l (Circle.exp t))) * P l k := by
  obtain ⟨ε₀, hε₀, hcol⟩ := exists_pos_forall_sub_smul_ne_add_smul hF hint hedge
    hν.continuous.continuousOn hunit ho
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hne := hcol ε hε.1 hε.2
  have hνc : ContinuousOn ν F := hν.continuous.continuousOn
  have hνn : ContinuousOn (fun p => -ν p) F := hνc.neg
  -- the push-offs to the two sides leave the surface
  have hoff : ∀ p ∈ F, p + ε • ν p ∉ F := fun p hp hmem => by
    have := hne 0 ⟨le_rfl, zero_le_one⟩ (p + ε • ν p) hmem p hp
    simp at this
  have hoff' : ∀ p ∈ F, p + ε • -ν p ∉ F := fun p hp hmem => by
    have := hne 1 ⟨zero_le_one, le_rfl⟩ p hp (p + ε • -ν p) hmem
    simp [sub_eq_add_neg] at this
  have hper : ∀ c : C(Circle, F), Function.Periodic
      (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) :=
    fun c t => by simp only [Circle.periodic_exp t]
  have hmem : ∀ (c : C(Circle, F)) (t : ℝ),
      (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) ∈ F := fun c t => (c (Circle.exp t)).2
  have hpush : ∀ {c : C(Circle, F)},
      ContDiff ℝ ∞ (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
      ContDiff ℝ 1 (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
        ε • ν (c (Circle.exp t))) := fun hc =>
    (hc.add ((hν.comp hc).const_smul ε)).of_le (by simp)
  have hpush' : ∀ {c : C(Circle, F)},
      ContDiff ℝ ∞ (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
      ContDiff ℝ 1 (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
        ε • -ν (c (Circle.exp t))) := fun hc =>
    (hc.add ((hν.comp hc).neg.const_smul ε)).of_le (by simp)
  -- moving the push-off from one curve to the other
  have hswap : ∀ {c d : C(Circle, F)},
      ContDiff ℝ ∞ (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
      ContDiff ℝ ∞ (fun t : ℝ => (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
      linkingIntegral (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (fun t : ℝ => (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
            ε • ν (d (Circle.exp t))) =
        linkingIntegral (fun t : ℝ => (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
            ε • -ν (c (Circle.exp t))) := by
    intro c d hc hd
    rw [linkingIntegral_add_smul_eq_sub_smul hν hne hc hd (hper c) (hper d) (hmem c) (hmem d)]
    have e : (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
        ε • -ν (c (Circle.exp t))) =
        fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) -
          ε • ν (c (Circle.exp t)) := by
      funext t
      rw [smul_neg, sub_eq_add_neg]
    rw [e]
    refine linkingIntegral_symm ((hc.sub ((hν.comp hc).const_smul ε)).of_le (by simp))
      (hd.of_le (by simp)) fun s t h => ?_
    have := hne 1 ⟨zero_le_one, le_rfl⟩ _ (hmem c s) _ (hmem d t)
    simp only [one_mul, sub_self, zero_mul, zero_smul, add_zero] at this
    exact this h
  -- the real identity
  have key : ∀ i k,
      linkingIntegral (fun t : ℝ => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (fun t : ℝ => (a' k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
            ε • ν (a' k (Circle.exp t))) =
        ∑ l, ∑ j, (P l k : ℝ) * ((P j i : ℝ) *
          linkingIntegral (fun t : ℝ => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
            (fun t : ℝ => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
              ε • ν (a l (Circle.exp t)))) := by
    intro i k
    rw [linkingIntegral_add_smul_eq_sum hνc ((hsm' i).of_le (by simp)) (hper (a' i))
      (fun p hp ⟨t, ht⟩ => hoff p hp (ht ▸ hmem (a' i) t)) a g hrep (fun l => hpush (hsm l))
      (hrep' k) (hpush (hsm' k)) (fun l => P l k) (hP k)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hswap (hsm' i) (hsm l),
      linkingIntegral_add_smul_eq_sum hνn ((hsm l).of_le (by simp)) (hper (a l))
        (fun p hp ⟨t, ht⟩ => hoff' p hp (ht ▸ hmem (a l) t)) a g hrep (fun j => hpush' (hsm j))
        (hrep' i) (hpush' (hsm' i)) (fun j => P j i) (hP i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hswap (hsm j) (hsm l)]
  -- integrality
  have hZ : ∀ {c d : C(Circle, F)} (gd : FundamentalGroup F x₀),
      FundamentalGroup.RepresentsLoop gd d →
      ContDiff ℝ ∞ (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
      ContDiff ℝ ∞ (fun t : ℝ => (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
      ∃ m : ℤ, linkingIntegral (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (fun t : ℝ => (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
            ε • ν (d (Circle.exp t))) = 4 * Real.pi * m := by
    intro c d gd hgd hc hd
    obtain ⟨Λ, hΛ⟩ := exists_addMonoidHom_linkingIntegral_add_smul hνc (hc.of_le (by simp))
      (hper c) (fun p hp ⟨t, ht⟩ => hoff p hp (ht ▸ hmem c t)) x₀
    exact ⟨_, hΛ gd d hgd (hpush hd)⟩
  intro i k
  choose m hm using fun j l => hZ (g l) (hrep l) (hsm j) (hsm l)
  obtain ⟨m', hm'⟩ := hZ (g' k) (hrep' k) (hsm' i) (hsm' k)
  have h4 : (4 * Real.pi) ≠ 0 := by positivity
  have hlk : ∀ j l, curveLinkingNumber
      (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (fun t => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
        ε • ν (a l (Circle.exp t))) = m j l := fun j l => by
    unfold curveLinkingNumber
    rw [hm j l, mul_div_cancel_left₀ _ h4, round_intCast]
  have hlk' : curveLinkingNumber
      (fun t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (fun t => (a' k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
        ε • ν (a' k (Circle.exp t))) = m' := by
    unfold curveLinkingNumber
    rw [hm', mul_div_cancel_left₀ _ h4, round_intCast]
  simp only [hlk, hlk']
  have hk := key i k
  simp only [hm, hm'] at hk
  have h5 : (4 * Real.pi) * (m' : ℝ) =
      (4 * Real.pi) * ((∑ j, ∑ l, P j i * m j l * P l k : ℤ) : ℝ) := by
    rw [hk]
    push_cast
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  exact_mod_cast mul_left_cancel₀ h4 h5

/-- **The matrices of the Seifert form of one surface are congruent.**  Let `F` be a compact
connected smooth surface in `ℝ³` with boundary curve `C` and a smooth field `ν` of unit normal
vectors.  Let `a j` and `a' i` be two families of smooth closed curves of `F` whose classes form
bases `b` and `b'` of the abelianised fundamental group of `F`, taken at base points `x₀` and
`x₀'`.  Then there is an invertible integer matrix `P` such that, for every small enough
`ε > 0`, the matrix of the linking numbers of the `a' i` with their push-offs by `ε` along `ν`
is `Pᵀ S P`, where `S` is the matrix of the linking numbers of the `a j` with their push-offs. -/
theorem exists_matrix_eventually_curveLinkingNumber_eq_sum
    {F C : Set (EuclideanSpace ℝ (Fin 3))} [ConnectedSpace F]
    (hF : IsCompact F) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {x₀ x₀' : F} {r r' : ℕ} (a : Fin r → C(Circle, F))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hsm : ∀ j, ContDiff ℝ ∞ fun t : ℝ => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hrep : ∀ j, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a j) ∧
      b j = Additive.ofMul (Abelianization.of g))
    (a' : Fin r' → C(Circle, F))
    (b' : Module.Basis (Fin r') ℤ (Additive (Abelianization (FundamentalGroup F x₀'))))
    (hsm' : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hrep' : ∀ i, ∃ g : FundamentalGroup F x₀', FundamentalGroup.RepresentsLoop g (a' i) ∧
      b' i = Additive.ofMul (Abelianization.of g)) :
    ∃ (P : Matrix (Fin r) (Fin r') ℤ) (Q : Matrix (Fin r') (Fin r) ℤ), P * Q = 1 ∧ Q * P = 1 ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i k,
        curveLinkingNumber (fun t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
            (fun t => (a' k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
              ε • ν (a' k (Circle.exp t))) =
          ∑ j, ∑ l, P j i *
            curveLinkingNumber (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
              (fun t => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
                ε • ν (a l (Circle.exp t))) * P l k := by
  have : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  choose g hg hb using hrep
  choose g' hg' hb' using hrep'
  let q : Path x₀' x₀ := PathConnectedSpace.somePath x₀' x₀
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath q
  have hg'' : ∀ i, FundamentalGroup.RepresentsLoop (e (g' i)) (a' i) := by
    intro i
    obtain ⟨q', hq'⟩ := hg' i
    refine ⟨q.symm.trans q', ?_⟩
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    exact hq'
  let eAb : Additive (Abelianization (FundamentalGroup F x₀')) ≃ₗ[ℤ]
      Additive (Abelianization (FundamentalGroup F x₀)) :=
    (MulEquiv.toAdditive e.abelianizationCongr).toIntLinearEquiv
  let b'' := b'.map eAb
  have hb'' : ∀ i, b'' i = Additive.ofMul (Abelianization.of (e (g' i))) := by
    intro i
    show eAb (b' i) = _
    rw [hb' i]
    rfl
  refine ⟨b.toMatrix b'', b''.toMatrix b, b.toMatrix_mul_toMatrix_flip b'',
    b''.toMatrix_mul_toMatrix_flip b, ?_⟩
  refine eventually_curveLinkingNumber_eq_sum hF hint hedge hν hunit ho a g hg hsm a'
    (fun i => e (g' i)) hg'' hsm' _ (fun i => ?_)
  rw [← hb'' i, ← b.sum_toMatrix_smul_self b'' i]
  exact Finset.sum_congr rfl fun j _ => by rw [hb j]

end Knot
