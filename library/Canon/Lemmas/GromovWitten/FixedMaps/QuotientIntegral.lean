/-
The integral over the quotient of an orbifold by a finite group.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.QuotientOrbifold
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Quotient.Cohomology

/-!
# The integral over the quotient by a finite group

Let a finite group `S` act on a compact orbifold `X` by maps that lift to the charts, with quotient
`q : X → Y`.  The integral of a class over `Y` is that of its pullback over `X`, divided by the
order of `S`: a class supported at a point of `Y` pulls back to a class supported at an orbit, and
its integral is the sum of the contributions of the points of the orbit.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.integral_eq_sum`: the integral counts finitely many
  points.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.integral_eq_smul_pullback`,
  `IsOrbifoldAtlas.exists_quotient_integral`: the integral over the quotient.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.injective_pullback_and_range`: its cohomology.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Filter Topology Metric MulAction
open ModuliIntersectionData (CountsPoint IsAffineSimplex IsPositiveSimplexAtZero)

universe u

noncomputable section

namespace StableMappingClass.Moduli

/-- **The value on a cycle of a cocycle supported at finitely many points** is the sum of its values
on the classes of the cycle at the points. -/
theorem linearCombination_eq_sum_of_homologousRel {X : Type u} [TopologicalSpace X] [T1Space X]
    {n : ℕ} {z : singularChain X n} (hz : singularChainBoundary X n z = 0) {F : Finset X}
    {V : X → Set X} (hV : ∀ x ∈ F, IsOpen (V x)) (hVF : ∀ x ∈ F, ∀ y ∈ F, y ∈ V x ↔ y = x)
    {g : X → singularChain X n} (hg : ∀ x ∈ F, g x ∈ singularChainsIn X (V x) n) {N M : X → ℤ}
    (hN : ∀ x ∈ F, N x ≠ 0) (hrel : ∀ x ∈ F, HomologousRel {x}ᶜ (N x • z) (M x • g x))
    {w : singularCochain X ℂ n} (hw : singularCoboundary ℂ X ℂ n w = 0)
    (hwF : IsVanishingOn w (F : Set X)ᶜ) :
    Finsupp.linearCombination ℤ w z =
      ∑ x ∈ F, (N x : ℂ)⁻¹ * (M x * Finsupp.linearCombination ℤ w (g x)) := by
  classical
  have hb (e : singularChain X (n + 1)) :
      Finsupp.linearCombination ℤ w (singularChainBoundary X (n + 1) e) = 0 :=
    linearCombination_succBoundary ⟨w, mem_singularCocycles_iff.2 hw⟩ e
  obtain ⟨e, u, hu, c, hc, he⟩ := exists_boundary_eq_sub_sub_sum F
    F.finite_toSet.isClosed.isOpen_compl hV (fun x hx => by
      rw [compl_compl] at hx
      exact mem_biUnion hx ((hVF x hx x hx).2 rfl)) (c := z) (hz ▸ Submodule.zero_mem _)
  have h1 := hb e
  rw [he, map_sub, map_sub, hwF.linearCombination_eq_zero hu, sub_zero, sub_eq_zero, map_sum] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [eq_inv_mul_iff_mul_eq₀ (Int.cast_ne_zero.2 (hN x hx)), ← zsmul_eq_mul, ← zsmul_eq_mul,
    ← map_zsmul, ← map_zsmul]
  have h2 : HomologousRel {x}ᶜ (c x) z := ⟨e, u + ∑ y ∈ F.erase x, c y,
    Submodule.add_mem _ (singularChainsIn_mono
      (compl_subset_compl.2 (singleton_subset_iff.2 (Finset.mem_coe.2 hx))) _ hu)
      (Submodule.sum_mem _ fun y hy => singularChainsIn_mono (fun v hv hvx => ?_) _ (hc y)),
    by rw [he, ← Finset.add_sum_erase F c hx]; abel⟩
  · obtain ⟨v, hv, r, hr, hvr⟩ := exists_boundary_eq_of_homologousRel isClosed_singleton (hV x hx)
      (singleton_subset_iff.2 ((hVF x hx x hx).2 rfl)) (Submodule.smul_mem _ (N x) (hc x))
      (Submodule.smul_mem _ (M x) (hg x hx)) ((h2.zsmul (N x)).trans (hrel x hx))
    have h3 := hb v
    rw [hvr, map_sub, map_sub, (hwF.mono fun y hy hyF => hy.2 ((hVF x hx y hyF).1 hy.1)
      ).linearCombination_eq_zero hr, sub_zero, sub_eq_zero] at h3
    exact h3.symm
  · rw [mem_singleton_iff.1 hvx] at hv
    exact Finset.ne_of_mem_erase hy ((hVF y (Finset.mem_of_mem_erase hy) x hx).1 hv).symm

variable {d : ℕ} {X : Type u} [TopologicalSpace X]

/-- A map of the ball to the domain of a chart that is injective after the chart is an open
embedding after the chart. -/
theorem OrbifoldChart.isOpenEmbedding_ball (c : OrbifoldChart d X) {f : (Fin d → ℂ) → Fin d → ℂ}
    (hf : ContinuousOn f (ball 0 1)) (hfs : MapsTo f (ball 0 1) c.source)
    (hinj : InjOn (c.toFun ∘ f) (ball 0 1)) :
    IsOpenEmbedding fun b : ball (0 : Fin d → ℂ) 1 => c.toFun (f b) := by
  refine .of_continuous_injective_isOpenMap
    ((c.continuousOn.comp hf hfs).comp_continuous continuous_subtype_val fun b => b.2)
    (fun a b hab => Subtype.ext (hinj a.2 b.2 hab)) fun U hU => ?_
  have hsub : Subtype.val '' U ⊆ ball (0 : Fin d → ℂ) 1 := Subtype.coe_image_subset _ _
  rw [show (fun b : ball (0 : Fin d → ℂ) 1 => c.toFun (f b)) '' U =
    c.toFun '' (f '' (Subtype.val '' U)) by rw [image_image, image_image]]
  exact c.isOpen_image _ (image_subset_iff.2 (hsub.trans hfs))
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (isOpen_ball.isOpenMap_subtype_val U hU)
      (hf.mono hsub) ((hinj.mono hsub).of_comp))

namespace IsOrbifoldAtlas

variable {weight : X → ℕ} {chart : X → OrbifoldChart d X}

/-- The weights are not zero. -/
theorem weight_ne_zero (h : IsOrbifoldAtlas weight chart) (x : X) : weight x ≠ 0 := by
  rw [← h.natCard_group]
  exact Nat.card_pos.ne'

/-- Every open set has a point whose chart is injective near the centre. -/
theorem exists_eventually_injOn (h : IsOrbifoldAtlas weight chart) {O : Set X} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ x ∈ O, ∃ V ∈ 𝓝 (0 : Fin d → ℂ), InjOn (chart x).toFun V := by
  obtain ⟨φ, hφ, hx, f, hf, hfs, heq⟩ := h.exists_liftedBall hO hne
  set x := φ ⟨0, mem_ball_self one_pos⟩
  have hinj : InjOn ((chart x).toFun ∘ f) (ball 0 1) := fun a ha b hb hab =>
    congrArg Subtype.val (hφ.injective ((heq a ha).symm.trans (hab.trans (heq b hb))))
  obtain ⟨γ, hγ⟩ := ((chart x).eq_iff _ (hfs (mem_ball_self one_pos)) 0 (chart x).zero_mem).1
    ((heq 0 (mem_ball_self one_pos)).trans (h.apply_zero x).symm)
  refine ⟨x, hx, f '' ball 0 1, (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_ball
    hf.continuousOn hinj.of_comp).mem_nhds ⟨0, mem_ball_self one_pos,
      (map_eq_zero_iff _ ((chart x).act γ).injective).1 hγ⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact congrArg f (hinj ha hb hab)

variable [T2Space X] [CompactSpace X]

/-- **The integral counts finitely many points**: the integral of a cocycle supported at finitely
many points is the sum of its values on positive simplices at the points, each divided by the
weight. -/
theorem integral_eq_sum (h : IsOrbifoldAtlas weight chart) {F : Finset X}
    {φ : X → ball (0 : Fin d → ℂ) 1 → X} (hφ : ∀ x ∈ F, IsOpenEmbedding (φ x))
    (hφF : ∀ x ∈ F, ∀ y ∈ F, y ∈ range (φ x) ↔ y = x)
    (hφ0 : ∀ x ∈ F, φ x ⟨0, mem_ball_self one_pos⟩ = x)
    (hcount : ∀ x ∈ F, CountsPoint (φ x) (weight x) h.integral) {p : Fin (2 * d + 1) → Fin d → ℂ}
    (hp : IsPositiveSimplexAtZero p) {s : X → (TopCat.toSSet.obj (TopCat.of X)) _⦋2 * d⦌}
    (hs : ∀ x ∈ F, IsAffineSimplex (φ x) p (s x)) (w : singularCocyclesB ℂ X ℂ (2 * d))
    (hw : IsVanishingOn w.1 (F : Set X)ᶜ) :
    h.integral (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk w)) =
      ∑ x ∈ F, (weight x : ℂ)⁻¹ * w.1 (s x) := by
  obtain ⟨z, L, hL, hz, hI⟩ : ∃ (z : singularChain X (2 * d)) (L : ℤ) (_ : L ≠ 0)
      (hz : singularChainBoundary X (2 * d) z = 0), h.integral = (L : ℂ)⁻¹ • evalCycle z hz :=
    ⟨_, _, h.isIntegrationCycle.ne_zero, _, rfl⟩
  have hL' : (L : ℂ) ≠ 0 := Int.cast_ne_zero.2 hL
  have hrel x (hx : x ∈ F) : ∃ a : ℤ, a ≠ 0 ∧ HomologousRel {x}ᶜ ((a * weight x) • z)
      ((a * L) • Finsupp.single (s x) 1) := by
    by_contra! hne
    obtain ⟨u, hu, hu0, hu1⟩ := exists_cocycle_eq_one (S := {x}ᶜ)
      (z := (weight x : ℤ) • z - L • Finsupp.single (s x) 1) fun a ha => by
        by_contra h0
        refine hne a h0 (.of_sub ?_)
        convert ha.neg using 1
        · module
        · rw [neg_zero]
    have h1 := hcount x hx p hp (s x) (hs x hx) ⟨u, mem_singularCocycles_iff.2 hu⟩
      (mem_relativeCochains_iff_isVanishingOn.2 (by rwa [hφ0 x hx]))
    rw [hI, LinearMap.smul_apply, evalCycle_of_mk, smul_eq_mul] at h1
    change (L : ℂ)⁻¹ * Finsupp.linearCombination ℤ u z * weight x = u (s x) at h1
    rw [map_sub, map_zsmul, map_zsmul, Finsupp.linearCombination_single, one_smul, zsmul_eq_mul,
      zsmul_eq_mul, ← h1] at hu1
    field_simp at hu1
    simp at hu1
  choose! a ha hrel using hrel
  rw [hI, LinearMap.smul_apply, evalCycle_of_mk, smul_eq_mul,
    linearCombination_eq_sum_of_homologousRel hz (V := fun x => range (φ x))
      (fun x hx => (hφ x hx).isOpen_range) hφF
      (g := fun x => Finsupp.single (s x) 1) (fun x hx =>
        single_mem_singularChainsIn_of_forall_mem (S := range (φ x)) _ (fun t =>
          ⟨_, (hs x hx t (sum_complex_mem_ball hp.1 t)).symm⟩) 1)
      (fun x hx => mul_ne_zero (ha x hx) (Nat.cast_ne_zero.2 (h.weight_ne_zero x))) hrel
      (mem_singularCocycles_iff.1 w.2) hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Int.cast_ne_zero (α := ℂ) |>.2 (ha x hx)
  have := h.weight_ne_zero x
  rw [Finsupp.linearCombination_single, one_smul]
  push_cast
  field_simp

/-- **Uniqueness of the integral**, in all dimensions.  A functional which vanishes off the top
degree and in every non-empty open set counts some point with the same weight as the integral is the
integral. -/
theorem eq_integral_of_exists_countsPoint (h : IsOrbifoldAtlas weight chart)
    {J : ComplexCohomology X →ₗ[ℂ] ℂ}
    (hJ : ∀ k (a : singularCohomologyB ℂ X ℂ k), k ≠ 2 * d → J (ComplexCohomology.of k a) = 0)
    (hpts : ∀ O : Set X, IsOpen O → O.Nonempty → ∃ (φ : ball (0 : Fin d → ℂ) 1 → X) (a : ℕ),
      IsOpenEmbedding φ ∧ φ ⟨0, mem_ball_self one_pos⟩ ∈ O ∧ a ≠ 0 ∧ CountsPoint φ a J ∧
        CountsPoint φ a h.integral) :
    J = h.integral := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  swap
  · exact h.eq_integral hd hJ hpts
  have hX : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.2 fun x => by
    have h1 := (chart x).isOpen_target
    rwa [OrbifoldChart.target, subsingleton_of_subsingleton.eq_singleton_of_mem (chart x).zero_mem,
      image_singleton, h.apply_zero] at h1
  have : Finite X := finite_of_compact_of_discrete
  refine DirectSum.linearMap_ext ℂ fun k => ?_
  rcases eq_or_ne k 0 with rfl | hk
  swap
  · exact LinearMap.ext fun c => (hJ k c hk).trans (h.integral_of_ne hk c).symm
  let e := singularCohomologyZeroEquivFun ℂ X ℂ eq_of_joined_of_totallyDisconnectedSpace
  suffices he : (J ∘ₗ ComplexCohomology.of 0) ∘ₗ e.symm.toLinearMap =
      (h.integral ∘ₗ ComplexCohomology.of 0) ∘ₗ e.symm.toLinearMap from
    LinearMap.ext fun c => by simpa using LinearMap.congr_fun he (e c)
  refine LinearMap.pi_ext fun y t => ?_
  obtain ⟨φ, a, hφ, hy, ha, hcJ, hcI⟩ := hpts {y} (isOpen_discrete _) (singleton_nonempty y)
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero 0
  obtain ⟨s, hs⟩ := exists_isAffineSimplex hφ.continuous hp
  obtain ⟨u, hu⟩ := singularCohomologyB.exists_mk_eq (e.symm (Pi.single y t))
  have hu' : u.1 ∈ relativeCochains ℂ X ℂ {φ ⟨0, mem_ball_self one_pos⟩}ᶜ 0 := by
    refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have hx := hσ default
    rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap, mem_singleton_iff.1 hy,
      ContinuousMap.const_apply] at hx
    exact (congrFun ((congrArg e hu).trans (e.apply_symm_apply _)) x).trans
      (Pi.single_eq_of_ne (M := fun _ : X => ℂ) hx t)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hu]
  exact mul_right_cancel₀ (Nat.cast_ne_zero.2 ha) ((hcJ p hp s hs u hu').trans
    (hcI p hp s hs u hu').symm)

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {q : C(X, Y)}

/-- **The integral over the quotient of an orbifold by a finite group** is the integral of the
pullback, divided by the order of the group, if the charts of the quotient lift to the charts of the
orbifold. -/
theorem integral_eq_smul_pullback (h : IsOrbifoldAtlas weight chart) {S : Type*} [Group S]
    [Finite S] [MulAction S X] {weight' : Y → ℕ} {chart' : Y → OrbifoldChart d Y}
    (h' : IsOrbifoldAtlas weight' chart') (hq : ∀ a b, q a = q b ↔ ∃ s : S, s • a = b)
    (hq' : Function.Surjective q)
    (hw : ∀ x, weight' (q x) = Nat.card (stabilizer S x) * weight x)
    (hlift : ∀ x, ∃ ψ : (Fin d → ℂ) → Fin d → ℂ, ψ 0 = 0 ∧ (∀ᶠ v in 𝓝 0, DifferentiableAt ℂ ψ v) ∧
      ∀ᶠ v in 𝓝 0, (chart' (q x)).toFun v = q ((chart x).toFun (ψ v))) :
    h'.integral =
      (Nat.card S : ℂ)⁻¹ • h.integral ∘ₗ (ComplexCohomology.pullback q).toLinearMap := by
  classical
  have := Fintype.ofFinite S
  choose ψ hψ0 hψ heq using hlift
  refine (h'.eq_integral_of_exists_countsPoint (fun k a hk => ?_) fun O hO hne => ?_).symm
  · refine Eq.trans (congrArg (fun z => (Nat.card S : ℂ)⁻¹ • h.integral z)
      (singularCohomologyRingMap_of ℂ q k a)) ?_
    exact (congrArg _ (h.integral_of_ne hk _)).trans (smul_zero _)
  obtain ⟨y, hy, V, hV, hinj⟩ := h'.exists_eventually_injOn hO hne
  obtain ⟨x₀, rfl⟩ := hq' y
  have : Fintype (orbit S x₀) := (finite_range fun s : S => s • x₀).fintype
  let F : Finset X := (orbit S x₀).toFinset
  have hF x : x ∈ F ↔ q x = q x₀ := mem_toFinset.trans ((hq x₀ x).symm.trans eq_comm)
  have hqF x (hx : x ∈ F) : q x = q x₀ := (hF x).1 hx
  have hψs x : ∀ᶠ v in 𝓝 0, ψ x v ∈ (chart x).source :=
    (hψ x).self_of_nhds.continuousAt.eventually_mem
      ((chart x).isOpen_source.mem_nhds (by rw [hψ0]; exact (chart x).zero_mem))
  obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff_ball.1
    ((((chart' (q x₀)).isOpen_source.eventually_mem (chart' (q x₀)).zero_mem).and hV).and
      ((F.eventually_all).2 fun x _ => (hψ x).and ((hψs x).and (heq x))))
  have hr' b (hb : b ∈ ball (0 : Fin d → ℂ) 1) : r • b ∈ ball (0 : Fin d → ℂ) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hb)
  have hs' b (hb : b ∈ ball (0 : Fin d → ℂ) 1) : r • b ∈ (chart' (q x₀)).source :=
    (hrV _ (hr' b hb)).1.1
  have hr'' x (hx : x ∈ F) b (hb : b ∈ ball (0 : Fin d → ℂ) 1) := (hrV _ (hr' b hb)).2 x hx
  -- the ball at the point of the quotient and those over it
  let φ' : ball (0 : Fin d → ℂ) 1 → Y := fun b => (chart' (q x₀)).toFun (r • (b : Fin d → ℂ))
  let φ : X → ball (0 : Fin d → ℂ) 1 → X := fun x b => (chart x).toFun (ψ x (r • (b : Fin d → ℂ)))
  have hφ' : IsOpenEmbedding φ' := (chart' (q x₀)).isOpenEmbedding_ball (f := fun b => r • b)
    (by fun_prop) hs' fun a ha b hb hab => smul_right_injective _ hr.ne'
      (hinj (hrV _ (hr' a ha)).1.2 (hrV _ (hr' b hb)).1.2 hab)
  have hqφ x (hx : x ∈ F) b : q (φ x b) = φ' b := by
    rw [← (hr'' x hx b b.2).2.2, hqF x hx]
  have hψr x (hx : x ∈ F) : DifferentiableOn ℂ (fun b => ψ x (r • b)) (ball 0 1) := fun b hb =>
    ((hr'' x hx b hb).1.comp b (by fun_prop)).differentiableWithinAt
  have hφ x (hx : x ∈ F) : IsOpenEmbedding (φ x) := (chart x).isOpenEmbedding_ball
    (hψr x hx).continuousOn (fun b hb => (hr'' x hx b hb).2.1) fun a ha b hb hab =>
      congrArg Subtype.val (hφ'.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (by
        rw [← hqφ x hx, ← hqφ x hx]
        exact congrArg q hab))
  have hφ0 x : φ x ⟨0, mem_ball_self one_pos⟩ = x := by
    simp only [φ, smul_zero, hψ0, h.apply_zero]
  have hφ0' : φ' ⟨0, mem_ball_self one_pos⟩ = q x₀ := by
    simp only [φ', smul_zero, h'.apply_zero]
  have hcount x (hx : x ∈ F) : CountsPoint (φ x) (weight x) h.integral := by
    have h1 := h.countsPoint_integral (hφ x hx) isOpen_ball (mem_ball_self one_pos) Subset.rfl
      (hψr x hx)
    simp only [hφ0] at h1
    exact h1 (fun b hb => (hr'' x hx b hb).2.1) fun _ _ => rfl
  have hcount' : CountsPoint φ' (weight' (q x₀)) h'.integral := by
    have h1 := h'.countsPoint_integral hφ' isOpen_ball (mem_ball_self one_pos) Subset.rfl
      (f := fun b => r • b) (by fun_prop)
    simp only [hφ0'] at h1
    exact h1 hs' fun _ _ => rfl
  refine ⟨φ', weight' (q x₀), hφ', hφ0' ▸ hy, h'.weight_ne_zero _, fun p hp s hs u hu => ?_,
    hcount'⟩
  have : Nonempty ((TopCat.toSSet.obj (TopCat.of X)) _⦋2 * d⦌) := ⟨SingularSimplex.const x₀ _⟩
  choose! t ht using fun x (hx : x ∈ F) => exists_isAffineSimplex (hφ x hx).continuous hp
  have hut x (hx : x ∈ F) : (singularCocycleMap ℂ ℂ (2 * d) q u).1 (t x) = u.1 s := by
    refine congrArg u.1 (SingularSimplex.ext_toMap fun w => ?_)
    refine (congrArg q (ht x hx w (sum_complex_mem_ball hp.1 w))).trans ?_
    exact (hqφ x hx _).trans (hs w (sum_complex_mem_ball hp.1 w)).symm
  have hJ : h.integral (ComplexCohomology.pullback q
      (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk u))) =
        ∑ x ∈ F, (weight x : ℂ)⁻¹ * u.1 s := by
    refine (congrArg h.integral (singularCohomologyRingMap_of ℂ q (2 * d) _)).trans ?_
    rw [singularCohomologyB.map_mk]
    refine (h.integral_eq_sum hφ (fun x hx y hy => ⟨?_, fun hyx => ?_⟩)
      (fun x _ => hφ0 x) hcount hp ht _ fun σ hσ => ?_).trans
        (Finset.sum_congr rfl fun x hx => by rw [hut x hx])
    · rintro ⟨b, rfl⟩
      have hb : b = ⟨0, mem_ball_self one_pos⟩ := hφ'.injective (by
        rw [hφ0', ← hqφ x hx, hqF _ hy])
      rw [hb, hφ0]
    · exact ⟨⟨0, mem_ball_self one_pos⟩, by rw [hφ0, hyx]⟩
    · exact mem_relativeCochains_iff_isVanishingOn.1 hu _ fun w hw =>
        hσ w ((hF _).2 (hw.trans hφ0'))
  have hcard x (hx : x ∈ F) :
      (weight x : ℂ)⁻¹ = Nat.card (stabilizer S x₀) * (weight' (q x₀) : ℂ)⁻¹ := by
    rw [← hqF x hx, hw x, ← Nat.card_congr
      (stabilizerEquivStabilizerOfOrbitRel (mem_toFinset.1 hx)).toEquiv, Nat.cast_mul,
      mul_inv, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  have hFcard : (F.card * Nat.card (stabilizer S x₀) : ℂ) = Nat.card S := by
    have := Fintype.ofFinite (stabilizer S x₀)
    rw [toFinset_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Nat.cast_mul,
      card_orbit_mul_card_stabilizer_eq_card_group]
  rw [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hJ, ← Finset.sum_mul,
    Finset.sum_congr rfl hcard, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hFcard, smul_eq_mul]
  have := h'.weight_ne_zero (q x₀)
  have := Nat.card_pos (α := S)
  field_simp

section Lifts

variable {S : Type} [Group S] [Finite S] [MulAction S X] [ContinuousConstSMul S X]
  (h : IsOrbifoldAtlas weight chart) (hw : ∀ (s : S) x, weight (s • x) = weight x)
  (hlift : ∀ (s : S) x, ∃ φ, (chart x).IsLift (chart (s • x)) (s • ·) φ) (hqo : IsOpenMap q)
  (hq' : Function.Surjective q) (hq : ∀ a b, q a = q b ↔ ∃ s : S, s • a = b)

include h hw hlift hqo hq' hq

/-- **The quotient of a compact orbifold by a finite group** that acts by lifts to the charts is an
orbifold.  The weight of an orbit is that of its points times the order of their stabilisers.  The
integral over the quotient is that of the pullback, divided by the order of the group. -/
theorem exists_quotient_integral :
    ∃ (weight' : Y → ℕ) (chart' : Y → OrbifoldChart d Y) (h' : IsOrbifoldAtlas weight' chart'),
      (∀ x, weight' (q x) = Nat.card (stabilizer S x) * weight x) ∧ h'.integral =
        (Nat.card S : ℂ)⁻¹ • h.integral ∘ₗ (ComplexCohomology.pullback q).toLinearMap := by
  obtain ⟨weight', chart', h', hw', hc⟩ := h.exists_quotient hw hlift q.continuous hqo hq' hq
  refine ⟨weight', chart', h', hw', h.integral_eq_smul_pullback h' hq hq' hw' fun x => ?_⟩
  obtain ⟨c, -, ⟨ψ, hψ⟩, -, -, hcq⟩ := hc x
  exact ⟨ψ, hψ.map_zero, hψ.differentiableAt, hψ.apply_eq.mono fun v hv => by
    rw [hcq, hv]
    rfl⟩

omit [CompactSpace X] [CompactSpace Y]

/-- The pullback of classes along the quotient by a finite group that acts by lifts to the charts is
injective, and its image consists of the invariant classes. -/
theorem injective_pullback_and_range : Function.Injective (ComplexCohomology.pullback q) ∧
    ∀ a, (∃ b, ComplexCohomology.pullback q b = a) ↔
      ∀ s : S, ComplexCohomology.pullback (translateMap S s) a = a := by
  have := Fintype.ofFinite S
  obtain ⟨_, chart', -, -, hc⟩ := h.exists_quotient hw hlift q.continuous hqo hq' hq
  have hc' x : ∃ (d : ℕ) (c : OrbifoldChart d X) (c' : OrbifoldChart d Y), c.toFun 0 = x ∧
      c'.source = c.source ∧ ∀ v ∈ c.source, c'.toFun v = q (c.toFun v) := by
    obtain ⟨c, -, -, h0, hcs, hcq⟩ := hc x
    exact ⟨d, c, chart' (q x), h0, hcs.symm, fun v _ => congrFun hcq v⟩
  exact ⟨injective_pullback_of_charts hq hq' hc', exists_pullback_eq_iff_of_charts hq hq' hc'⟩

end Lifts

end IsOrbifoldAtlas

end StableMappingClass.Moduli
