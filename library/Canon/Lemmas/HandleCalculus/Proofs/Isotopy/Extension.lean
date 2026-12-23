import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Track
import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Isotopy extension

A smooth family of embeddings of a compact subset of a manifold into a manifold without boundary
is carried by an ambient isotopy with compact support inside any open set which holds the track,
parameter by parameter.

## Main results

* `HandleCalculus.Isotopy.exists_isotopy_of_global_family`: a family for all times is followed
  in any given reparametrisation of the time with values in the unit interval;
* `HandleCalculus.Isotopy.exists_isotopy_of_family_of_stationary`: the ambient isotopy follows the
  family and need only hold the track of the points that move;
* `HandleCalculus.Isotopy.exists_isotopy_of_family`: the case of no standing part;
* `HandleCalculus.Isotopy.exists_isIsotopicToIdIn_of_family`: its end.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]

omit [SigmaCompactSpace M] in
/-- Two points at which all smooth functions agree are equal. -/
theorem eq_of_forall_contMDiff {y z : M}
    (h : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → f z = f y) : z = y := by
  by_contra hne
  obtain ⟨f, hf⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E))
    (isOpen_compl_singleton.mem_nhds (show y ∈ ({z}ᶜ : Set M) from Ne.symm hne))).ex_mem
  refine one_ne_zero (α := ℝ) ?_
  rw [← f.eq_one, ← h f f.contMDiff]
  exact image_eq_zero_of_notMem_tsupport fun hz => hf hz rfl

/-- **Isotopy extension of a family for all times.** A smooth family of maps which embed a compact
set `K` for the times in `[-1, 2]` and keep its points outside a compact subset `K₁` where they are
is followed, after a smooth reparametrisation `θ` with values in the unit interval, by
diffeomorphisms with compact support in any open set which holds the track of `K₁`. -/
theorem exists_isotopy_of_global_family {F : ℝ × X → M} {N : Set X} (hN : IsOpen N)
    (hF : ContMDiffOn (𝓘(ℝ).prod I') 𝓘(ℝ, E) ∞ F (univ ×ˢ N))
    {K : Set X} (hK : IsCompact K) (hKN : K ⊆ N)
    (hinj : ∀ t ∈ Icc (-1 : ℝ) 2, InjOn (fun x => F (t, x)) K)
    (himm : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ K,
      Injective (mfderiv I' 𝓘(ℝ, E) (fun x => F (t, x)) x))
    {K₁ : Set X} (hK₁ : IsCompact K₁) (hK₁K : K₁ ⊆ K)
    (hstat : ∀ x ∈ K, x ∉ K₁ → ∀ t s, F (t, x) = F (s, x))
    {W : Set M} (hW : IsOpen W) (hFW : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ K₁, F (t, x) ∈ W)
    {θ : ℝ → ℝ} (hθs : ContDiff ℝ ∞ θ) (hθ : ∀ t, θ t ∈ Icc (0 : ℝ) 1) (hθ0 : θ 0 = 0) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (∃ C, IsCompact C ∧ C ⊆ W ∧ ∀ t, ∀ y ∉ C, Φ t y = y) ∧
      ∀ t, ∀ x ∈ K, Φ t (F (0, x)) = F (θ t, x) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  set L : Set M := F '' (Icc (-1 : ℝ) 2 ×ˢ K₁)
  have hL : IsCompact L := (isCompact_Icc.prod hK₁).image_of_continuousOn
    (hF.continuousOn.mono (prod_mono (subset_univ _) (hK₁K.trans hKN)))
  obtain ⟨Kx, hKx, hLK, hKW⟩ := exists_compact_between hL hW (by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩; exact hFW t ht x hx)
  obtain ⟨S, hSs, hS1, hS2, hSF⟩ := exists_velocity_section_of_stationary hN hF hK hKN
    (J := Icc (-1 : ℝ) 2) isCompact_Icc hinj himm hK₁ hK₁K hstat isOpen_interior
    (fun t ht x hx => hLK ⟨(t, x), ⟨ht, hx⟩, rfl⟩)
  obtain ⟨KK, hKK, hKKs⟩ := exists_compact_superset
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod hKx)
  obtain ⟨c, hc1, hc0, hc01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ).prod 𝓘(ℝ, E)) (n := ⊤)
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod hKx).isClosed hKKs
  have hcI : ∀ q : ℝ × M, q.1 ∈ Icc (-1 : ℝ) 2 → q.2 ∈ Kx → c q = 1 := fun q h₁ h₂ =>
    hc1.self_of_nhdsSet q ⟨h₁, h₂⟩
  let V : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) q := fun q => c q • S q
  have hV : CMDiff ∞ (fun q ↦ (⟨q, V q⟩ : TangentBundle (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℝ × M))) :=
    c.contMDiff.smul_section hSs
  have hV0 : ∀ q ∉ KK, V q = 0 := fun q hq => by simp [V, hc0 q hq]
  have hV1 : ∀ q, (V q).1 = (c q : ℝ) := fun q => by
    show c q • (S q).1 = _
    rw [hS1]
    exact mul_one (c q)
  have hV2 : ∀ q : ℝ × M, q.2 ∉ interior Kx → (V q).2 = (0 : E) := fun q hq => by
    show c q • (S q).2 = _
    rw [hS2 q hq]
    exact smul_zero (A := E) (c q)
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ := Canon.exists_flow_of_eq_zero hV hKK hV0
  have hΦ := Canon.contMDiff_flow_of_eq_zero hV hΦ0 hint hKK hV0
  have hderiv : ∀ {G : ℝ × M → ℝ} (p : ℝ × M) (r : ℝ) (d : ℝ),
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) G (Φ r p) →
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) G (Φ r p) (V (Φ r p)) = d →
      HasDerivAt (fun u => G (Φ u p)) d r := fun {G} p r d hG hd => by
    let A : ℝ →L[ℝ] ℝ := (show ℝ × E →L[ℝ] ℝ from
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) G (Φ r p)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (show ℝ × E from V (Φ r p)))
    have h : HasFDerivAt (G ∘ fun u => Φ u p) A r :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hG.hasMFDerivAt.comp r (hint p r))
    have h' := h.hasDerivAt
    refine h'.congr_deriv ?_
    refine Eq.trans ?_ hd
    exact congrArg (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) G (Φ r p)) (one_smul ℝ (V (Φ r p)))
  have hγ : ∀ p : ℝ × M, Continuous fun r => (Φ r p).2 := fun p => continuous_snd.comp
    (hΦ.continuous.comp (continuous_id.prodMk continuous_const))
  -- off `Kx` only the time moves
  have hoff : ∀ p : ℝ × M, p.2 ∉ Kx → ∀ r, (Φ r p).2 = p.2 := by
    intro p hp r
    set T := {r | (Φ r p).2 = p.2}
    have hop : IsOpen T := by
      refine isOpen_iff_mem_nhds.2 fun r hr => ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
        ((hγ p).continuousAt.preimage_mem_nhds (hKx.isClosed.isOpen_compl.mem_nhds
          (show (Φ r p).2 ∈ Kxᶜ by rw [show (Φ r p).2 = p.2 from hr]; exact hp)))
      refine mem_of_superset (Metric.ball_mem_nhds r hδ) fun r' hr' => ?_
      refine Eq.trans ?_ hr
      refine eq_of_forall_contMDiff (E := E) fun f hf => ?_
      have hd : ∀ u ∈ Metric.ball r δ,
          HasDerivWithinAt (fun u => f (Φ u p).2) 0 (Metric.ball r δ) u := fun u hu => by
        refine (hderiv (G := fun q : ℝ × M => f q.2) p u 0
          ((hf.comp contMDiff_snd).mdifferentiableAt (by simp)) ?_).hasDerivWithinAt
        refine (DFunLike.congr_fun (mfderiv_comp (Φ u p) (hf.mdifferentiableAt (by simp))
          mdifferentiableAt_snd) (V (Φ u p))).trans ?_
        rw [mfderiv_snd]
        show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (Φ u p).2 (V (Φ u p)).2 = 0
        rw [hV2 _ fun h => hball hu (interior_subset h)]
        exact map_zero _
      have h := (convex_ball r δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
        (fun u _ => by simp) (Metric.mem_ball_self hδ) hr'
      simpa [norm_le_zero_iff, sub_eq_zero] using h
    exact ((IsClopen.eq_univ ⟨isClosed_eq (hγ p) continuous_const, hop⟩
      ⟨0, show (Φ 0 p).2 = p.2 by rw [hΦ0]⟩).ge (mem_univ r) :)
  have hin : ∀ p : ℝ × M, p.2 ∈ Kx → ∀ r, (Φ r p).2 ∈ Kx := fun p hp r => by
    by_contra h
    have := hoff _ h (-r)
    rw [← hadd, neg_add_cancel, hΦ0] at this
    exact h (this ▸ hp)
  -- on `Kx` time runs at unit speed
  have htime : ∀ p : ℝ × M, p.2 ∈ Kx → p.1 ∈ Icc (0 : ℝ) 1 → ∀ r ∈ Icc (-1 : ℝ) 1,
      (Φ r p).1 = p.1 + r := by
    intro p hp hp1 r hr
    have hd : ∀ u, HasDerivAt (fun u => (Φ u p).1) (c (Φ u p)) u := fun u =>
      hderiv (G := Prod.fst) p u _ mdifferentiableAt_fst (by rw [mfderiv_fst]; exact hV1 _)
    have hlip : ∀ u ∈ Icc (-1 : ℝ) 1, |(Φ u p).1 - p.1| ≤ 1 := fun u hu => by
      have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
        (f := fun u => (Φ u p).1) (fun v _ => (hd v).hasDerivWithinAt) (fun v _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hc01 _).1]; exact (hc01 _).2)
        (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num) hu
      simp only [hΦ0, Real.norm_eq_abs, sub_zero, one_mul] at h
      exact h.trans (abs_le.2 ⟨hu.1, hu.2⟩)
    have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun u => (Φ u p).1 - u) (fun v _ => ((hd v).sub (hasDerivAt_id v)).hasDerivWithinAt)
      (fun v hv => by
        have := abs_le.1 (hlip v hv)
        rw [hcI _ ⟨by linarith [hp1.1], by linarith [hp1.2]⟩ (hin p hp v)]; simp)
      (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num) hr
    simp only [hΦ0, sub_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    linarith
  have hΦt : ∀ u, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞ (Φ u) := fun u =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  let e : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) := fun t =>
    { toFun := fun x => (Φ (θ t) (0, x)).2
      invFun := fun y => (Φ (-θ t) (θ t, y)).2
      left_inv := fun x => by
        by_cases hx : x ∈ Kx
        · have h1 : (Φ (θ t) (0, x)) = (θ t, (Φ (θ t) (0, x)).2) := Prod.ext
            ((htime (0, x) hx ⟨le_rfl, zero_le_one⟩ _
              ⟨by linarith [(hθ t).1], (hθ t).2⟩).trans (zero_add _)) rfl
          simp only
          rw [← h1, ← hadd, neg_add_cancel, hΦ0]
        · simp only
          rw [hoff (0, x) hx, hoff (θ t, x) hx]
      right_inv := fun y => by
        by_cases hy : y ∈ Kx
        · have h1 : (Φ (-θ t) (θ t, y)) = (0, (Φ (-θ t) (θ t, y)).2) := Prod.ext
            ((htime (θ t, y) hy (hθ t) _ ⟨by linarith [(hθ t).2],
              by linarith [(hθ t).1]⟩).trans (add_neg_cancel _)) rfl
          simp only
          rw [← h1, ← hadd, add_neg_cancel, hΦ0]
        · simp only
          rw [hoff (θ t, y) hy, hoff (0, y) hy]
      contMDiff_toFun := contMDiff_snd.comp ((hΦt _).comp (contMDiff_const.prodMk contMDiff_id))
      contMDiff_invFun := contMDiff_snd.comp
        ((hΦt _).comp (contMDiff_const.prodMk contMDiff_id)) }
  have hθm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun p : ℝ × M => θ p.1) :=
    hθs.contMDiff.comp contMDiff_fst
  refine ⟨e, contMDiff_snd.comp (hΦ.comp (hθm.prodMk
      (contMDiff_const.prodMk contMDiff_snd))),
    contMDiff_snd.comp (hΦ.comp ((contDiff_neg.contMDiff.comp hθm).prodMk
      (hθm.prodMk contMDiff_snd))), fun y => ?_, ⟨Kx, hKx, hKW, fun t y hy => hoff (0, y) hy _⟩,
    fun t x hx => ?_⟩
  · show (Φ (θ 0) (0, y)).2 = y
    simp [hθ0, hΦ0]
  by_cases hy : F (0, x) ∈ Kx
  swap
  · -- a standing point outside `Kx` is fixed
    have hx' : x ∉ K₁ := fun h => hy (interior_subset (hLK ⟨(0, x),
      ⟨⟨by norm_num, by norm_num⟩, h⟩, rfl⟩))
    show (Φ (θ t) (0, F (0, x))).2 = F (θ t, x)
    rw [hoff (0, F (0, x)) hy, hstat x hx hx' (θ t) 0]
  have hKx' : ∀ u ∈ Icc (-1 : ℝ) 2, F (u, x) ∈ Kx := fun u hu => by
    by_cases h : x ∈ K₁
    · exact interior_subset (hLK ⟨(u, x), ⟨hu, h⟩, rfl⟩)
    · rw [hstat x hx h u 0]
      exact hy
  -- the curve of the family is a curve of the field
  set β : ℝ → ℝ × M := fun u => (u, F (u, x))
  have hβ : IsMIntegralCurveOn β V (Ioo (-1 : ℝ) 2) := fun u hu => by
    have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun u => F (u, x)) u :=
      ((hF.contMDiffAt ((isOpen_univ.prod hN).mem_nhds ⟨trivial, hKN hx⟩)).comp u
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    have h := (hasMFDerivAt_id (I := 𝓘(ℝ)) u).prodMk hmd.hasMFDerivAt
    refine (h.congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring ?_
    have hu' : u ∈ Icc (-1 : ℝ) 2 := ⟨hu.1.le, hu.2.le⟩
    show ((1 : ℝ), mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun u => F (u, x)) u (1 : ℝ)) = (1 : ℝ) • V (u, F (u, x))
    refine Eq.trans ?_ (one_smul ℝ _).symm
    refine Prod.ext ?_ ?_
    · show (1 : ℝ) = (V (u, F (u, x))).1
      rw [hV1, hcI _ hu' (hKx' u hu')]
    · show _ = c (u, F (u, x)) • (S (u, F (u, x))).2
      rw [hcI _ hu' (hKx' u hu'), hSF u hu' x hx]
      exact (one_smul ℝ _).symm
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 by constructor <;> norm_num) (hV.of_le (by simp))
    ((hint (0, F (0, x))).isMIntegralCurveOn _) hβ (by simp [β, hΦ0])
  have hmem : θ t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [(hθ t).1], by linarith [(hθ t).2]⟩
  show (Φ (θ t) (0, F (0, x))).2 = F (θ t, x)
  exact congrArg Prod.snd (heq hmem)

/-- **Isotopy extension with a standing part.** A smooth family of maps which embed a compact set
`K` and keep its points outside a compact subset `K₁` where they are is followed, in some smooth
reparametrisation of the time, by diffeomorphisms with compact support in any open set which
holds the track of `K₁`. -/
theorem exists_isotopy_of_family_of_stationary {F : ℝ × X → M} {N : Set X} (hN : IsOpen N)
    (hF : ContMDiffOn (𝓘(ℝ).prod I') 𝓘(ℝ, E) ∞ F (Icc (0 : ℝ) 1 ×ˢ N))
    {K : Set X} (hK : IsCompact K) (hKN : K ⊆ N)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (t, x)) K)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      Injective (mfderiv I' 𝓘(ℝ, E) (fun x => F (t, x)) x))
    {K₁ : Set X} (hK₁ : IsCompact K₁) (hK₁K : K₁ ⊆ K)
    (hstat : ∀ x ∈ K, x ∉ K₁ → ∀ t ∈ Icc (0 : ℝ) 1, F (t, x) = F (0, x))
    {W : Set M} (hW : IsOpen W) (hFW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K₁, F (t, x) ∈ W) :
    ∃ (Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (σ : ℝ → ℝ),
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (∃ C, IsCompact C ∧ C ⊆ W ∧ ∀ t, ∀ y ∉ C, Φ t y = y) ∧
      ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ t, σ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t, ∀ x ∈ K, Φ t (F (0, x)) = F (σ t, x) := by
  have hτ : ∀ t : ℝ, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hτs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  set τ := Real.smoothTransition
  have hF' : ContMDiffOn (𝓘(ℝ).prod I') 𝓘(ℝ, E) ∞ (fun p => F (τ p.1, p.2)) (univ ×ˢ N) :=
    hF.comp ((hτs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun p hp => ⟨hτ p.1, hp.2⟩
  have h0 : τ 0 = 0 := Real.smoothTransition.zero
  obtain ⟨Φ, h₁, h₂, h₃, h₄, hΦ⟩ := exists_isotopy_of_global_family hN hF' hK hKN
    (fun t _ => hinj _ (hτ t)) (fun t _ => himm _ (hτ t)) hK₁ hK₁K
    (fun x hx hx' t s => (hstat x hx hx' _ (hτ t)).trans (hstat x hx hx' _ (hτ s)).symm)
    hW (fun t _ => hFW _ (hτ t)) hτs hτ h0
  refine ⟨Φ, τ ∘ τ, h₁, h₂, h₃, h₄, hτs.comp hτs, by simp [τ], by simp [τ],
    fun t => hτ _, fun t x hx => ?_⟩
  have h := hΦ t x hx
  rw [h0] at h
  exact h

/-- **Isotopy extension.** A smooth family of maps which embed a compact set is followed, in some
smooth reparametrisation of the time, by diffeomorphisms with compact support in any open set
which holds the track. -/
theorem exists_isotopy_of_family {F : ℝ × X → M} {N : Set X} (hN : IsOpen N)
    (hF : ContMDiffOn (𝓘(ℝ).prod I') 𝓘(ℝ, E) ∞ F (Icc (0 : ℝ) 1 ×ˢ N))
    {K : Set X} (hK : IsCompact K) (hKN : K ⊆ N)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (t, x)) K)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      Injective (mfderiv I' 𝓘(ℝ, E) (fun x => F (t, x)) x))
    {W : Set M} (hW : IsOpen W) (hFW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (t, x) ∈ W) :
    ∃ (Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (σ : ℝ → ℝ),
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (∃ C, IsCompact C ∧ C ⊆ W ∧ ∀ t, ∀ y ∉ C, Φ t y = y) ∧
      ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ t, σ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t, ∀ x ∈ K, Φ t (F (0, x)) = F (σ t, x) :=
  exists_isotopy_of_family_of_stationary hN hF hK hKN hinj himm hK Subset.rfl
    (fun _ hx hx' => absurd hx hx') hW hFW

/-- A smooth family of maps which embed a compact set is carried from start to end by a map
isotopic to the identity inside any open set which holds the track. -/
theorem exists_isIsotopicToIdIn_of_family {F : ℝ × X → M} {N : Set X} (hN : IsOpen N)
    (hF : ContMDiffOn (𝓘(ℝ).prod I') 𝓘(ℝ, E) ∞ F (Icc (0 : ℝ) 1 ×ˢ N))
    {K : Set X} (hK : IsCompact K) (hKN : K ⊆ N)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (t, x)) K)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      Injective (mfderiv I' 𝓘(ℝ, E) (fun x => F (t, x)) x))
    {W : Set M} (hW : IsOpen W) (hFW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (t, x) ∈ W) :
    ∃ h : M → M, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) W h ∧ ∀ x ∈ K, h (F (0, x)) = F (1, x) := by
  obtain ⟨Φ, σ, h₁, h₂, h₃, ⟨C, hC, hCW, hfix⟩, -, -, hσ1, -, hΦ⟩ :=
    exists_isotopy_of_family hN hF hK hKN hinj himm hW hFW
  exact ⟨Φ 1, ⟨Φ, h₁, h₂, h₃, rfl, C, hC, hCW, hfix⟩, fun x hx => by rw [hΦ 1 x hx, hσ1]⟩

end HandleCalculus.Isotopy
