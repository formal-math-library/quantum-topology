/-
Paths of surfaces in a chart have the same map on the groups of links.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.EquationIsotopy
import Canon.Lemmas.Manifold.ImplantDiffeomorph
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Surfaces

/-!
# Paths of moving links

The zeros of a path of functions with values in the plane move by an isotopy, if the functions are
submersions there and the zeros stand still outside a compact set.  So two surfaces in a chart which
are joined by a path of such functions have the same map on the groups of links.

## Main results

* `FurtherProofs.SingularCube.exists_diffeomorph_of_path`: the isotopy.
* `FurtherProofs.SingularCube.LinkGroups.exists_eq_of_path`: the map.
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

section Space

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ → V → ℂ}

/-- The parameter of a path of functions may depend on the point, if it is stationary where the zero
moves. -/
private theorem hasFDerivAt_path (hF : ContDiff ℝ ∞ (uncurry F)) {c : V → ℝ} {x : V}
    (hc : DifferentiableAt ℝ c x) (hr : c x ∈ Icc (0 : ℝ) 1)
    (h : fderiv ℝ c x = 0 ∨ ∀ s ∈ Icc (0 : ℝ) 1, F s x = 0) :
    HasFDerivAt (fun y => F (c y) y) (fderiv ℝ (F (c x)) x) x := by
  have h1 := (hF.differentiable (by simp) (c x, x)).hasFDerivAt
  refine (HasFDerivAt.comp (f := fun y => (c y, y)) x h1 (hc.hasFDerivAt.prodMk
    (hasFDerivAt_id x))).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h3 := (h1.comp x (hasFDerivAt_prodMk_right (c x) x)).fderiv
  have h4 : fderiv ℝ (uncurry F) (c x, x) (fderiv ℝ c x v, 0) = 0 := by
    rcases h with h | h
    · rw [h]
      exact map_zero _
    · have h5 := (h1.comp (c x) (hasFDerivAt_prodMk_left (c x) x)).hasDerivAt
      have h6 := (uniqueDiffOn_Icc zero_lt_one _ hr).eq_deriv _ h5.hasDerivWithinAt
        ((hasDerivWithinAt_const (c x) (Icc (0 : ℝ) 1) (0 : ℂ)).congr h (h _ hr))
      have h7 : ((fderiv ℝ c x v, 0) : ℝ × V) = fderiv ℝ c x v • (1, 0) := by simp
      rw [h7, map_smul]
      exact (congrArg _ h6).trans (smul_zero _)
  have h8 : ((fderiv ℝ c x v, v) : ℝ × V) = (fderiv ℝ c x v, 0) + (0, v) := by simp
  show fderiv ℝ (uncurry F) (c x, x) (fderiv ℝ c x v, v) = fderiv ℝ (F (c x)) x v
  rw [h8, map_add, h4, zero_add]
  exact (congrArg (fun L : V →L[ℝ] ℂ => L v) h3).symm

variable [FiniteDimensional ℝ V]

/-- The zeros of a path of functions on a vector space move by an isotopy, if the functions are
submersions there and the zeros stand still outside a compact set. -/
private theorem exists_diffeomorph_space (hF : ContDiff ℝ ∞ (uncurry F))
    (hF0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, F s p = 0 → Surjective (fderiv ℝ (F s) p)) {K : Set V}
    (hK : IsCompact K) (hFK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, F s p = 0 ↔ F 0 p = 0) :
    ∃ (φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V) (C : Set V), IsCompact C ∧ (∀ x ∉ C, φ x = x) ∧
      ∀ x, F 1 (φ x) = 0 ↔ F 0 x = 0 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : V)
  obtain ⟨χ, h0, h1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, V) (isOpen_ball (x := (0 : V)) (ε := R)).isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hR)
  let c (q : ℝ × V) : ℝ := Real.smoothTransition q.1 * χ q.2
  have hc : ContDiff ℝ ∞ c := (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (χ.contMDiff.contDiff.comp contDiff_snd)
  have hc1 (q) : c q ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hχ _).1,
    mul_le_one₀ (Real.smoothTransition.le_one _) (hχ _).1 (hχ _).2⟩
  let f (q : ℝ × V) : ℂ := F (c q) q.2
  have hf : ContDiff ℝ ∞ f := hF.comp (hc.prodMk contDiff_snd)
  have hs (t : ℝ) (x : V) (hx : f (t, x) = 0) : Surjective (fderiv ℝ (fun y => f (t, y)) x) := by
    have hct : DifferentiableAt ℝ (fun y => c (t, y)) x :=
      (hc.comp (contDiff_prodMk_right t)).differentiable (by simp) x
    have h2 : fderiv ℝ (fun y => c (t, y)) x = 0 ∨ ∀ s ∈ Icc (0 : ℝ) 1, F s x = 0 := by
      by_cases hxK : x ∈ K
      · refine .inl (IsLocalMax.fderiv_eq_zero (.of_forall fun y => ?_))
        refine mul_le_mul_of_nonneg_left ?_ (Real.smoothTransition.nonneg t)
        rw [h1 hxK]
        exact (hχ y).2
      · exact .inr fun s hs => (hFK s hs _ hxK).2 ((hFK _ (hc1 _) _ hxK).1 hx)
    rw [(hasFDerivAt_path hF hct (hc1 _) h2).fderiv]
    exact hF0 _ (hc1 (t, x)) _ hx
  have hfm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℂ) ∞ f :=
    hf.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have hsm (p : ℝ × V) (hp : f p = 0) :
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℂ) f p) := by
    have h2 := mfderiv_comp p.2 (g := f) (f := fun y => (p.1, y)) (I := 𝓘(ℝ, V))
      (hfm.mdifferentiableAt (by simp))
      ((contMDiff_const.prodMk contMDiff_id : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
        fun y => (p.1, y)).mdifferentiableAt (by simp))
    have h3 := hs p.1 p.2 hp
    rw [← mfderiv_eq_fderiv] at h3
    refine Surjective.of_comp (g := mfderiv 𝓘(ℝ, V) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))
      (fun y => (p.1, y)) p.2) ?_
    rw [← ContinuousLinearMap.coe_comp]
    exact h2 ▸ h3
  obtain ⟨ψ, hψ, -, hψf, -⟩ := IsEquationSystem.exists_isotopy (I := 𝓘(ℝ, V))
    (U := fun _ : Unit => univ) (f := fun _ => f) (Z := f ⁻¹' {0}) (K := closedBall 0 R) (S := ∅)
    { isOpen := fun _ => isOpen_univ
      contMDiffOn := fun _ => hfm.contMDiffOn
      eq_zero_iff := fun _ => Iff.rfl
      surjective := fun _ hp => hsm _ hp
      isConformalAt := fun _ _ => .refl _ _ }
    (isClosed_singleton.preimage hf.continuous)
    (fun _ p _ hp => by
      rw [mfderiv_eq_fderiv]
      exact hs p.1 p.2 hp)
    (isCompact_closedBall _ _) fun _ _ => ⟨(), trivial, .of_forall fun q hq => by
    have h2 : χ q.2 = 0 := h0 fun h => (hq.resolve_right id) (ball_subset_closedBall h)
    have h3 : (fun t => f (t, q.2)) = fun _ => f (0, q.2) := funext fun t => by simp [f, c, h2]
    exact h3 ▸ hasDerivAt_const q.1 _⟩
  obtain ⟨C, hC, hψC⟩ := hψ.2.2
  refine ⟨ψ 1, C, hC, hψC 1, fun x => ?_⟩
  have h2 : F (c (1, ψ 1 x)) (ψ 1 x) = 0 ↔ F 0 x = 0 := by simpa [f, c] using hψf 1 x
  rw [← h2]
  by_cases hxK : ψ 1 x ∈ K
  · have h4 : c (1, ψ 1 x) = 1 := by simp [c, h1 hxK]
    rw [h4]
  · rw [hFK 1 (right_mem_Icc.2 zero_le_one) _ hxK, hFK _ (hc1 _) _ hxK]

end Space

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {U L₀ : Set Y} {κ : ℂ × ℝ → Y}

/-- **Paths of moving links** in a chart are isotopic: the zeros of a path of functions with values
in the plane move by an isotopy, if the functions are submersions there and the zeros stand still
outside a compact set. -/
theorem exists_diffeomorph_of_path (hκ : IsChartOff U κ) {a b : ℝ} (hab : a < b)
    {F : ℝ → ℝ × (ℂ × ℝ) → ℂ} (hF : ContDiff ℝ ∞ (uncurry F))
    (hF0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, p.1 ∈ Icc a b → F s p = 0 → Surjective (fderiv ℝ (F s) p))
    {K : Set (ℝ × (ℂ × ℝ))} (hK : IsCompact K) (hKab : K ⊆ Ioo a b ×ˢ univ)
    (hFK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, F s p = 0 ↔ F 0 p = 0) {D D' : Set (ℝ × Y)}
    (hD : ∀ t ∈ Icc a b, ∀ q, (t, κ q) ∈ D ↔ F 0 (t, q) = 0)
    (hD' : ∀ t ∈ Icc a b, ∀ q, (t, κ q) ∈ D' ↔ F 1 (t, q) = 0)
    (hDD' : ∀ t ∈ Icc a b, ∀ y ∉ range κ, (t, y) ∈ D ↔ (t, y) ∈ D') :
    ∃ j : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y),
      (∀ p, p.1 ∉ Ioo a b ∨ p.2 ∈ U → j p = p) ∧ ∀ p, p.1 ∈ Icc a b → (p ∈ D ↔ j p ∈ D') := by
  -- the line as the interval
  let τ := OpenPartialHomeomorph.univBall ((a + b) / 2) ((b - a) / 2)
  have hτ0 : τ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hτt : τ.target = Ioo a b := by
    rw [OpenPartialHomeomorph.univBall_target _ (by linarith), Real.ball_eq_Ioo]
    congr 1 <;> ring
  have hτs : ContDiff ℝ ∞ τ := OpenPartialHomeomorph.contDiff_univBall
  have hτ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ τ := fun t =>
    ⟨⟨τ.toPartialEquiv, τ.open_source, τ.open_target, hτs.contMDiff.contMDiffOn, by
      have h1 := OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤) (c := (a + b) / 2)
        (r := (b - a) / 2)
      rw [← OpenPartialHomeomorph.univBall_target _ (by linarith)] at h1
      exact h1.contMDiffOn⟩, hτ0 ▸ mem_univ t, fun _ _ => rfl⟩
  have hτm (t) : τ t ∈ Ioo a b := hτt ▸ τ.map_source (hτ0 ▸ mem_univ t)
  have hτi : Injective τ := injOn_univ.1 (hτ0 ▸ τ.injOn)
  have hτd (t) : Surjective (fderiv ℝ τ t) := by
    rw [← mfderiv_eq_fderiv]
    exact ((hτ t).mfderivToContinuousLinearEquiv (by simp)).surjective
  -- the chart
  let e : (ℝ × (ℂ × ℝ)) ≃ₘ^∞⟮𝓘(ℝ, ℝ × (ℂ × ℝ)), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ × ℝ)⟯ (ℝ × (ℂ × ℝ)) :=
  { toEquiv := .refl _
    contMDiff_toFun := contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
    contMDiff_invFun := contMDiff_fst.prodMk_space contMDiff_snd }
  let q (x : ℝ × (ℂ × ℝ)) : ℝ × Y := (τ x.1, κ x.2)
  have hq (x) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × (ℂ × ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ q x :=
    .comp _ _ (e.isLocalDiffeomorph x) ((hτ.prodMap hκ.isLocalDiffeomorph) (e x))
  have hqi : Injective q := fun x y hxy =>
    Prod.ext (hτi (congrArg Prod.fst hxy)) (hκ.injective (congrArg Prod.snd hxy))
  have hF' : ContDiff ℝ ∞ (uncurry fun s (p : ℝ × (ℂ × ℝ)) => F s (τ p.1, p.2)) :=
    hF.comp (contDiff_fst.prodMk ((hτs.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)))
  obtain ⟨φ, C, hC, hφC, hφ⟩ := exists_diffeomorph_space hF'
    (K := (fun p => (τ.symm p.1, p.2)) '' K) (fun s hs p hp v => by
      have h2 : HasFDerivAt (fun p : ℝ × (ℂ × ℝ) => (τ p.1, p.2)) _ p :=
        ((hτs.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
          hasFDerivAt_snd
      have h3 : DifferentiableAt ℝ (F s) (τ p.1, p.2) :=
        (hF.comp (contDiff_prodMk_right s)).differentiable (by simp) _
      obtain ⟨u, hu⟩ := hF0 s hs _ (Ioo_subset_Icc_self (hτm p.1)) hp v
      obtain ⟨r, hr⟩ := hτd p.1 u.1
      refine ⟨(r, u.2), (congrArg (fun L : ℝ × (ℂ × ℝ) →L[ℝ] ℂ => L (r, u.2))
        (h3.hasFDerivAt.comp p h2).fderiv).trans (Eq.trans ?_ hu)⟩
      exact congrArg (fderiv ℝ (F s) (τ p.1, p.2)) (Prod.ext hr rfl))
    (hK.image_of_continuousOn ((τ.continuousOn_symm.comp continuousOn_fst
      fun p hp => hτt ▸ (hKab hp).1).prodMk continuousOn_snd)) fun s hs p hp =>
    hFK s hs _ fun h => hp ⟨_, h, Prod.ext (τ.left_inv (hτ0 ▸ mem_univ _)) rfl⟩
  obtain ⟨j, hjC, hj⟩ := exists_diffeomorph_extend_of_injOn isOpen_univ (fun x _ => hq x) hqi.injOn
    hC (subset_univ _) φ hφC
  have hjr (p) (hp : p ∉ range q) : j p = p := hjC p fun h => hp (image_subset_range _ _ h)
  refine ⟨j, fun p hp => hjr p ?_, fun p hp => ?_⟩
  · rintro ⟨x, rfl⟩
    exact hp.elim (fun h => h (hτm _)) (disjoint_left.1 hκ.disjoint (mem_range_self _))
  by_cases hpq : p ∈ range q
  · obtain ⟨x, rfl⟩ := hpq
    rw [hj x trivial]
    exact (hD _ (Ioo_subset_Icc_self (hτm _)) _).trans
      ((hφ x).symm.trans (hD' _ (Ioo_subset_Icc_self (hτm _)) (φ x).2).symm)
  rw [hjr p hpq]
  by_cases hpκ : p.2 ∈ range κ
  · obtain ⟨z, hz⟩ := hpκ
    have h1 : p.1 ∉ Ioo a b := fun h1 =>
      hpq ⟨(τ.symm p.1, z), Prod.ext (τ.right_inv (hτt ▸ h1)) hz⟩
    have h3 : p = (p.1, κ z) := Prod.ext rfl hz.symm
    rw [h3, hD _ hp, hD' _ hp, hFK 1 (right_mem_Icc.2 zero_le_one) _ fun h2 => h1 (hKab h2).1]
  · exact hDD' _ hp _ hpκ

/-- **Paths of moving links** in a chart have the same map. -/
theorem LinkGroups.exists_eq_of_path (T : LinkGroups U L₀) (hκ : IsChartOff U κ) {a b : ℝ}
    {F : ℝ → ℝ × (ℂ × ℝ) → ℂ} (hF : ContDiff ℝ ∞ (uncurry F))
    (hF0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, p.1 ∈ Icc a b → F s p = 0 → Surjective (fderiv ℝ (F s) p))
    {K : Set (ℝ × (ℂ × ℝ))} (hK : IsCompact K) (hKab : K ⊆ Ioo a b ×ˢ univ)
    (hFK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, F s p = 0 ↔ F 0 p = 0) {D D' : Set (ℝ × Y)}
    (hD : ∀ t ∈ Icc a b, ∀ q, (t, κ q) ∈ D ↔ F 0 (t, q) = 0)
    (hD' : ∀ t ∈ Icc a b, ∀ q, (t, κ q) ∈ D' ↔ F 1 (t, q) = 0)
    (hDD' : ∀ t ∈ Icc a b, ∀ y ∉ range κ, (t, y) ∈ D ↔ (t, y) ∈ D') {L L' : Set Y}
    {m m' : T.Group L →+ T.Group L'} (h : T.IsMap D a b L L' m) (h' : T.IsMap D' a b L L' m') :
    ∃ s : ℤˣ, ∀ x, m' x = s • m x := by
  obtain ⟨j, hj, hjD⟩ :=
    exists_diffeomorph_of_path hκ (T.isSurface h).lt hF hF0 hK hKab hFK hD hD' hDD'
  exact T.exists_eq_of_diffeomorph j h h' hj hjD

end FurtherProofs.SingularCube
