/-
Families of functions and of differential operators that depend smoothly on a parameter.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.AdjointExists
import Canon.Lemmas.Manifold.DifferentialOperator.Generators
import Canon.Lemmas.Manifold.DifferentialOperator.LocalForm

/-!
# Smooth families of functions and of differential operators

A family of functions on a manifold is smooth over a set of parameters when it is a smooth
function of the parameter and of the point together; a family of differential operators is smooth
when its values on every fixed function are.

## Main definitions

* `FurtherTheory.Faithful.IsSmoothFamily n O u`: a smooth family of functions.
* `FurtherTheory.Faithful.IsSmoothOperatorFamily m O T`: a smooth family of operators.

## Main results

* `FurtherTheory.Faithful.IsSmoothOperatorFamily.exists_coefficients`: the coefficients.
* `FurtherTheory.Faithful.IsSmoothOperatorFamily.apply`, `comp`, `of_isFormalAdjoint`: images of
  smooth families, composites and formal adjoints.
-/

open Bundle Set Filter EllipticTorus EllipticPatch Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {𝕜 : Type*} [RCLike 𝕜]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set Y}

/-- The functions `u y` on the manifold depend smoothly on the parameter `y` in `O` and on the
point together. -/
def IsSmoothFamily (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (O : Set Y) (u : Y → M → W) : Prop :=
  ContMDiffOn (𝓘(ℝ, Y).prod (𝓡 n)) 𝓘(ℝ, W) ∞ (fun q : Y × M => u q.1 q.2) (O ×ˢ univ)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth family read in a patch is smooth. -/
theorem IsSmoothFamily.contDiffOn_patch {u : Y → M → W} (hu : IsSmoothFamily n O u)
    (P : Patch n M) :
    ContDiffOn ℝ ∞ (fun q : Y × (Fin n → ℝ) => u q.1 (P.chart.symm q.2))
      (O ×ˢ P.chart.target) := by
  refine contMDiffOn_iff_contDiffOn.1 (hu.comp (f := fun q : Y × (Fin n → ℝ) =>
    (q.1, P.chart.symm q.2)) ?_ fun q hq => ⟨hq.1, mem_univ _⟩)
  exact (contDiff_fst.contMDiff.contMDiffOn).prodMk
    (P.contMDiffOn_symm.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)

/-- A family that is smooth in patches is smooth. -/
theorem isSmoothFamily_of_patch {u : Y → M → W} (hO : IsOpen O)
    (h : ∀ x : M, (∀ᶠ x' in 𝓝 x, ∀ y ∈ O, u y x' = 0) ∨ ∃ (P : Patch n M)
      (G : Y × (Fin n → ℝ) → W), x ∈ P.chart.source ∧ ContDiffOn ℝ ∞ G (O ×ˢ P.chart.target) ∧
        ∀ᶠ x' in 𝓝 x, ∀ y ∈ O, u y x' = G (y, P.chart x')) : IsSmoothFamily n O u := by
  rintro ⟨y, x⟩ ⟨hy, -⟩
  have hnhds : ∀ p : M → Prop, (∀ᶠ x' in 𝓝 x, p x') →
      ∀ᶠ q : Y × M in 𝓝 (y, x), q.1 ∈ O ∧ p q.2 := fun p hp => by
    rw [nhds_prod_eq]
    exact (show ∀ᶠ y' in 𝓝 y, y' ∈ O from hO.mem_nhds hy).prod_mk hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases h x with h0 | ⟨P, G, hx, hG, he⟩
  · refine (contMDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [hnhds _ h0] with q hq using hq.2 _ hq.1
  · have hG' : ContMDiffAt 𝓘(ℝ, Y × (Fin n → ℝ)) 𝓘(ℝ, W) ∞ G (y, P.chart x) :=
      (hG.contDiffAt ((hO.prod P.chart.open_target).mem_nhds
        ⟨hy, P.chart.map_source hx⟩)).contMDiffAt
    have hc : ContMDiffAt (𝓘(ℝ, Y).prod (𝓡 n)) 𝓘(ℝ, Y × (Fin n → ℝ)) ∞
        (fun q : Y × M => (q.1, P.chart q.2)) (y, x) :=
      contMDiffAt_fst.prodMk_space
        ((P.contMDiffOn_chart.contMDiffAt (P.chart.open_source.mem_nhds hx)).comp (y, x)
          contMDiffAt_snd)
    refine (hG'.comp (y, x) hc).congr_of_eventuallyEq ?_
    filter_upwards [hnhds _ he] with q hq using hq.2 _ hq.1

/-- The product of smooth families of scalar functions. -/
theorem IsSmoothFamily.mul {u v : Y → M → 𝕜} (hu : IsSmoothFamily n O u)
    (hv : IsSmoothFamily n O v) : IsSmoothFamily n O fun y x => u y x * v y x :=
  have h : ContDiff ℝ ∞ fun p : 𝕜 × 𝕜 => p.1 * p.2 := contDiff_fst.mul contDiff_snd
  h.contMDiff.comp_contMDiffOn (hu.prodMk_space hv)

/-- The members of a smooth family are smooth functions. -/
theorem IsSmoothFamily.contMDiff {u : Y → M → W} (hu : IsSmoothFamily n O u) {y : Y}
    (hy : y ∈ O) : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ (u y) :=
  contMDiffOn_univ.1 (hu.comp (f := fun x : M => (y, x))
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ _ => ⟨hy, mem_univ _⟩)

/-- The derivatives of a smooth family along a cut-off coordinate vector of a patch. -/
theorem IsSmoothFamily.patchDerivFun {u : Y → M → W} (hO : IsOpen O) (hu : IsSmoothFamily n O u)
    (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (P : Patch n M) (hθ : tsupport θ ⊆ P.chart.source)
    (v : Fin n → ℝ) : IsSmoothFamily n O fun y => Manifold.patchDerivFun θ P v (u y) := by
  refine isSmoothFamily_of_patch hO fun x => ?_
  by_cases hx : x ∈ P.chart.source
  · have hop := hO.prod P.chart.open_target
    have hG := hu.contDiffOn_patch P
    refine Or.inr ⟨P, fun q => θ (P.chart.symm q.2) • fderiv ℝ
      (fun q : Y × (Fin n → ℝ) => u q.1 (P.chart.symm q.2)) q (0, v), hx, ?_, ?_⟩
    · exact ((contDiffOn_comp_symm P θ.contMDiff).comp contDiff_snd.contDiffOn
        fun q hq => hq.2).smul ((hG.fderiv_of_isOpen hop (by simp)).clm_apply contDiffOn_const)
    · filter_upwards [P.chart.open_source.mem_nhds hx] with x' hx' y hy
      have hd : HasFDerivAt (fun q : Y × (Fin n → ℝ) => u q.1 (P.chart.symm q.2)) _
          (y, P.chart x') := ((hG.contDiffAt (hop.mem_nhds
            ⟨hy, P.chart.map_source hx'⟩)).differentiableAt (by simp)).hasFDerivAt
      have hc := hd.comp (f := fun z : Fin n → ℝ => (y, z)) (P.chart x')
        (hasFDerivAt_prodMk_right y (P.chart x'))
      rw [Manifold.patchDerivFun, P.chart.left_inv hx']
      refine congrArg (θ x' • ·) ((DFunLike.congr_fun hc.fderiv v).trans ?_)
      simp
  · refine Or.inl ?_
    filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hx (hθ h)] with x' hx' y _
    simp [Manifold.patchDerivFun, image_eq_zero_of_notMem_tsupport hx']

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- A family of linear maps between the smooth functions on the manifold is a smooth family of
differential operators of order at most `m` over `O`: every member is such an operator, and the
images of a function depend smoothly on the parameter and the point together. -/
structure IsSmoothOperatorFamily (m : ℕ) (O : Set Y)
    (T : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) : Prop where
  /-- Every member is a differential operator. -/
  isDifferentialOperator : ∀ y ∈ O, IsDifferentialOperator m (T y)
  /-- The images of a function form a smooth family. -/
  isSmoothFamily : ∀ s, IsSmoothFamily (M := M) (W := 𝕜) n O fun y => (T y s).1

variable {m : ℕ} {T : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
  contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}

/-- In a patch a smooth family of differential operators has coefficients that depend smoothly on
the parameter and the point together. -/
theorem IsSmoothOperatorFamily.exists_coefficients (hO : IsOpen O)
    (hT : IsSmoothOperatorFamily m O T) (P : Patch n M) :
    ∃ a : (Fin n → ℕ) → Y × (Fin n → ℝ) → 𝕜,
      (∀ α ∈ DifferentialOperator.multiIndices (Fin n) m,
        ContDiffOn ℝ ∞ (a α) (O ×ˢ P.chart.target)) ∧
      ∀ y ∈ O, ∀ s, ∀ z ∈ P.chart.target, (T y s).1 (P.chart.symm z) =
        ∑ α ∈ DifferentialOperator.multiIndices (Fin n) m,
          a α (y, z) * multiPartial α (fun w => (s.1 (P.chart.symm w) : 𝕜)) z := by
  classical
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization M 𝕜) := ⟨Set.mem_singleton _⟩
  have hread : ∀ (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)), ∀ z ∈ P.chart.target,
      P.read (Bundle.Trivial.trivialization M 𝕜) s.1 z = s.1 (P.chart.symm z) := fun s z hz =>
    P.read_of_mem _ hz
  choose! A hA hform hsym using fun y (hy : y ∈ O) =>
    (hT.isDifferentialOperator y hy).exists_localForm P (Bundle.Trivial.trivialization M 𝕜)
      (Bundle.Trivial.trivialization M 𝕜) (subset_univ _) (subset_univ _)
  have hval : ∀ y ∈ O, ∀ s, ∀ z ∈ P.chart.target, (T y s).1 (P.chart.symm z) =
      ∑ α ∈ DifferentialOperator.multiIndices (Fin n) m,
        A y α z 1 * multiPartial α (fun w => (s.1 (P.chart.symm w) : 𝕜)) z := by
    intro y hy s z hz
    rw [← hread _ z hz, hform y hy s z hz]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [DifferentialOperator.multiPartial_eq_of_eventuallyEq α
      (g := fun w => (s.1 (P.chart.symm w) : 𝕜)) (by
        filter_upwards [P.chart.open_target.mem_nhds hz] with w hw using hread s w hw)]
    conv_lhs => rw [← mul_one (multiPartial α (fun w => (s.1 (P.chart.symm w) : 𝕜)) z),
      ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun α q => A q.1 α q.2 1, ?_, hval⟩
  have hop := hO.prod P.chart.open_target
  suffices key : ∀ (d : ℕ) (γ : Fin n → ℕ), ∑ i, γ i = d →
      γ ∈ DifferentialOperator.multiIndices (Fin n) m → ContDiffOn ℝ ∞
        (fun q : Y × (Fin n → ℝ) => A q.1 γ q.2 1) (O ×ˢ P.chart.target) from
    fun α hα => key _ α rfl hα
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro γ hd hγ ⟨y₀, z₀⟩ ⟨hy₀, hz₀⟩
    obtain ⟨ψ, hψd, hψc, hψs, hψ1⟩ := exists_patchCutoff P hz₀
    have hmono : ContDiff ℝ ∞ fun z : Fin n → ℝ => DifferentialOperator.coordMonomial γ z := by
      simpa using DifferentialOperator.contDiff_coordMonomial_sub γ (0 : Fin n → ℝ)
    obtain ⟨f, hf⟩ := exists_patchFunction P
      (φ := fun z => ψ z * DifferentialOperator.coordMonomial γ z) (hψd.mul hmono)
      hψc.mul_right (tsupport_mul_subset_left.trans hψs)
    have hone : (fun _ => 1 : M → 𝕜) ∈ contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) :=
      mem_contMDiffSections_trivial_iff.2 contMDiff_const
    set s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) :=
      contMDiffSections.smulFun f ⟨_, hone⟩
    have hs : ∀ᶠ z in 𝓝 z₀, (fun w => (s.1 (P.chart.symm w) : 𝕜)) =ᶠ[𝓝 z]
        fun w => DifferentialOperator.coordMonomial γ w • (1 : 𝕜) := by
      filter_upwards [eventually_eventually_nhds.2 hψ1,
        P.chart.open_target.mem_nhds hz₀] with z hz hzt
      filter_upwards [hz, P.chart.open_target.mem_nhds hzt] with w hw hwt
      show (f (P.chart.symm w) : 𝕜) • (1 : 𝕜) = _
      rw [hf _ (P.chart.map_target hwt), P.chart.right_inv hwt, hw, one_mul,
        RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    have hγv : ContDiff ℝ ∞ fun w : Fin n → ℝ => DifferentialOperator.coordMonomial γ w • (1 : 𝕜) :=
      hmono.smul contDiff_const
    have hlow : ContDiffAt ℝ ∞ (fun q : Y × (Fin n → ℝ) =>
        (DifferentialOperator.indexFactorial γ : 𝕜)⁻¹ *
        ((T q.1 s).1 (P.chart.symm q.2) -
          ∑ α ∈ (DifferentialOperator.multiIndices (Fin n) m).filter (fun α => ∑ i, α i < d),
            A q.1 α q.2 1 * multiPartial α (fun w => DifferentialOperator.coordMonomial γ w •
              (1 : 𝕜)) q.2)) (y₀, z₀) := by
      refine contDiffAt_const.mul ((((hT.isSmoothFamily s).contDiffOn_patch P).contDiffAt
        (hop.mem_nhds ⟨hy₀, hz₀⟩)).sub (ContDiffAt.sum fun α hα => ?_))
      rw [Finset.mem_filter] at hα
      exact ((ih _ hα.2 α rfl hα.1).contDiffAt (hop.mem_nhds ⟨hy₀, hz₀⟩)).mul
        ((DifferentialOperator.contDiff_multiPartial α hγv).contDiffAt.comp (y₀, z₀)
          contDiffAt_snd)
    refine (hlow.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hev : ∀ᶠ q : Y × (Fin n → ℝ) in 𝓝 (y₀, z₀), q.1 ∈ O ∧ q.2 ∈ P.chart.target ∧
        (fun w => (s.1 (P.chart.symm w) : 𝕜)) =ᶠ[𝓝 q.2]
          fun w => DifferentialOperator.coordMonomial γ w • (1 : 𝕜) := by
      rw [nhds_prod_eq]
      exact (show ∀ᶠ y' in 𝓝 y₀, y' ∈ O from hO.mem_nhds hy₀).prod_mk
        ((show ∀ᶠ z' in 𝓝 z₀, z' ∈ P.chart.target from P.chart.open_target.mem_nhds hz₀).and hs)
    filter_upwards [hev] with q hq
    obtain ⟨hqO, hqt, hqs⟩ := hq
    have hsum := hval q.1 hqO s q.2 hqt
    simp only [DifferentialOperator.multiPartial_eq_of_eventuallyEq _ hqs] at hsum
    rw [hsum, ← Finset.sum_filter_add_sum_filter_not
      (DifferentialOperator.multiIndices (Fin n) m) (fun α => ∑ i, α i < d), add_sub_cancel_left,
      Finset.sum_eq_single γ]
    · have := DifferentialOperator.multiPartial_coordMonomial_smul γ γ 0 (1 : 𝕜) le_rfl q.2
      simp only [sub_zero, if_true] at this
      rw [this, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_natCast, smul_eq_mul, mul_one,
        mul_comm (A q.1 γ q.2 1), inv_mul_cancel_left₀
          (Nat.cast_ne_zero.2 (DifferentialOperator.indexFactorial_ne_zero γ))]
    · intro α hα hne
      simp only [Finset.mem_filter, not_lt] at hα
      have := DifferentialOperator.multiPartial_coordMonomial_smul α γ 0 (1 : 𝕜) (by omega) q.2
      simp only [sub_zero, if_neg hne] at this
      rw [this, mul_zero]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hγ, by omega⟩) h

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Where the cut-off is one the composites of the derivations are the partial derivatives. -/
theorem patchDerivList_apply (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (P : Patch n M)
    (hθ : tsupport θ ⊆ P.chart.source) (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜))
    (L : List (Fin n)) {x : M} (hx : x ∈ P.chart.source) (h1 : ∀ᶠ x' in 𝓝 x, θ x' = 1) :
    (patchDerivList θ P hθ L s).1 x =
      partialList L (fun w => (s.1 (P.chart.symm w) : 𝕜)) (P.chart x) := by
  induction L generalizing x with
  | nil => exact congrArg s.1 (P.chart.left_inv hx).symm
  | cons i L ih =>
    show Manifold.patchDerivFun θ P (Pi.single i 1) (patchDerivList θ P hθ L s).1 x =
      partialAlong i (partialList L _) (P.chart x)
    rw [Manifold.patchDerivFun, h1.self_of_nhds, one_smul, partialAlong]
    refine congrArg (fun A : (Fin n → ℝ) →L[ℝ] 𝕜 => A (Pi.single i 1))
      (Filter.EventuallyEq.fderiv_eq ?_)
    have ht : Tendsto P.chart.symm (𝓝 (P.chart x)) (𝓝 x) := by
      simpa [P.chart.left_inv hx] using
        (P.chart.continuousAt_symm (P.chart.map_source hx)).tendsto
    filter_upwards [P.chart.open_target.mem_nhds (P.chart.map_source hx),
      ht.eventually (eventually_eventually_nhds.2 h1)] with w hw h
    exact (ih (P.chart.map_target hw) h).trans (by rw [P.chart.right_inv hw])

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The composites of the derivations of a patch keep families smooth. -/
theorem IsSmoothFamily.patchDerivList (hO : IsOpen O)
    {u : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hu : IsSmoothFamily (M := M) (W := 𝕜) n O fun y => (u y).1)
    (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (P : Patch n M) (hθ : tsupport θ ⊆ P.chart.source) :
    ∀ L : List (Fin n), IsSmoothFamily (M := M) (W := 𝕜) n O
      fun y => (Manifold.patchDerivList θ P hθ L (u y)).1
  | [] => hu
  | i :: L => (hu.patchDerivList hO θ P hθ L).patchDerivFun hO θ P hθ (Pi.single i 1)

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- A smooth family of differential operators is a combination of fixed operators, which keep
families smooth, with coefficients that depend smoothly on the parameter and the point. -/
theorem IsSmoothOperatorFamily.exists_decomposition (hO : IsOpen O)
    (hT : IsSmoothOperatorFamily m O T) :
    ∃ (N : ℕ) (c : Fin N → Y → M → 𝕜) (B : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜
        (Bundle.Trivial M 𝕜) →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)),
      (∀ i, IsSmoothFamily n O (c i)) ∧ (∀ i, IsDifferentialOperator m (B i)) ∧
      (∀ i (O' : Set Y) (u : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)), IsOpen O' →
        IsSmoothFamily (M := M) (W := 𝕜) n O' (fun y => (u y).1) →
          IsSmoothFamily (M := M) (W := 𝕜) n O' fun y => (B i (u y)).1) ∧
      ∀ y ∈ O, ∀ s x, (T y s).1 x = ∑ i, c i y x * (B i s).1 x := by
  classical
  choose P hP _ using fun p : M => exists_patch (n := n) p univ_mem
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p : M => (P p).chart.source)
    (fun p => (P p).chart.open_source) fun x _ => mem_iUnion.2 ⟨x, hP x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 n) isClosed_univ
    (fun p : t => (P p.1).chart.source) (fun p => (P p.1).chart.open_source) fun x hx => by
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  choose θ hθ1 hθ using fun p : t => exists_cutoff_one_near (n := n) (isClosed_tsupport (f p))
    (P p.1).chart.open_source (hf p)
  choose a ha hval using fun p : t => hT.exists_coefficients hO (P p.1)
  let J := t × DifferentialOperator.multiIndices (Fin n) m
  let ε := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun i y x => f (ε i).1 x • ((P (ε i).1.1).chart.source.indicator
    (fun x => a (ε i).1 (ε i).2.1 (y, (P (ε i).1.1).chart x)) x), fun i =>
      patchDerivList (θ (ε i).1) (P (ε i).1.1) (hθ _) (indexList (ε i).2.1), fun i => ?_,
      fun i => ?_, fun i O' u hO' hu => hu.patchDerivList hO' _ _ _ _, fun y hy s x => ?_⟩
  · set p := (ε i).1
    refine isSmoothFamily_of_patch hO fun x => ?_
    by_cases hx : x ∈ (P p.1).chart.source
    · refine Or.inr ⟨P p.1, fun q => f p ((P p.1).chart.symm q.2) • a p (ε i).2.1 q, hx,
        ((contDiffOn_comp_symm (P p.1) (f p).contMDiff).comp contDiff_snd.contDiffOn
          fun q hq => hq.2).smul (ha p _ (ε i).2.2), ?_⟩
      filter_upwards [(P p.1).chart.open_source.mem_nhds hx] with x' hx' y _
      rw [indicator_of_mem hx', (P p.1).chart.left_inv hx']
    · refine Or.inl ?_
      filter_upwards [(isClosed_tsupport (f p)).isOpen_compl.mem_nhds fun h => hx (hf p h)]
        with x' hx' y _
      rw [image_eq_zero_of_notMem_tsupport hx', zero_smul]
  · refine (isDifferentialOperator_patchDerivList _ _ _ _).mono ?_
    rw [length_indexList]
    exact DifferentialOperator.mem_multiIndices.1 (ε i).2.2
  · have h1 : ∑ p : t, f p x = 1 :=
      (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one (mem_univ x))
    rw [Equiv.sum_comp ε fun j : J => (f j.1 x • ((P j.1.1).chart.source.indicator
      (fun x => a j.1 j.2.1 (y, (P j.1.1).chart x)) x) *
        (patchDerivList (θ j.1) (P j.1.1) (hθ _) (indexList j.2.1) s).1 x : 𝕜),
      Fintype.sum_prod_type]
    conv_lhs => rw [← one_smul ℝ ((T y s).1 x : 𝕜), ← h1, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hx : x ∈ tsupport (f p)
    · have hxs := hf p hx
      have hv := hval p y hy s _ ((P p.1).chart.map_source hxs)
      rw [(P p.1).chart.left_inv hxs] at hv
      rw [hv, Finset.smul_sum, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [indicator_of_mem hxs, smul_mul_assoc,
        patchDerivList_apply (θ p) (P p.1) (hθ p) s _ hxs (hθ1 p x hx), multiPartial]
    · simp [image_eq_zero_of_notMem_tsupport hx]

omit [MeasurableSpace M] [BorelSpace M] in
/-- A smooth family of differential operators keeps families smooth. -/
theorem IsSmoothOperatorFamily.apply (hO : IsOpen O) (hT : IsSmoothOperatorFamily m O T)
    {u : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hu : IsSmoothFamily (M := M) (W := 𝕜) n O fun y => (u y).1) :
    IsSmoothFamily (M := M) (W := 𝕜) n O fun y => (T y (u y)).1 := by
  obtain ⟨N, c, B, hc, -, hB, h⟩ := hT.exists_decomposition hO
  exact (contMDiffOn_finsetSum (t := Finset.univ) fun i _ => (hc i).mul (hB i O u hO hu)).congr
    fun q hq => (h q.1 hq.1 (u q.1) q.2).trans (by simp)

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A fixed differential operator is a smooth family. -/
theorem isSmoothOperatorFamily_const {D : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)} (hD : IsDifferentialOperator m D) :
    IsSmoothOperatorFamily m O fun _ : Y => D :=
  ⟨fun _ _ => hD, fun s => ((mem_contMDiffSections_trivial_iff.1 (D s).2).comp
    contMDiff_snd).contMDiffOn⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- The composites of two smooth families of differential operators form one. -/
theorem IsSmoothOperatorFamily.comp (hO : IsOpen O) {m' : ℕ}
    {T' : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hT : IsSmoothOperatorFamily m O T) (hT' : IsSmoothOperatorFamily m' O T') :
    IsSmoothOperatorFamily (m + m') O fun y => T y ∘ₗ T' y :=
  ⟨fun y hy => (hT.isDifferentialOperator y hy).comp (hT'.isDifferentialOperator y hy),
    fun s => hT.apply hO (hT'.isSmoothFamily s)⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The sums of two smooth families of differential operators form one. -/
theorem IsSmoothOperatorFamily.add
    {T' : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hT : IsSmoothOperatorFamily m O T) (hT' : IsSmoothOperatorFamily m O T') :
    IsSmoothOperatorFamily m O fun y => T y + T' y :=
  ⟨fun y hy => (hT.isDifferentialOperator y hy).add (hT'.isDifferentialOperator y hy),
    fun s => (hT.isSmoothFamily s).add (hT'.isSmoothFamily s)⟩

variable {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x)}

/-- The formal adjoints of a smooth family of differential operators form one. -/
theorem IsSmoothOperatorFamily.of_isFormalAdjoint (hO : IsOpen O)
    (hT : IsSmoothOperatorFamily m O T)
    {T' : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (h : ∀ y ∈ O, IsFormalAdjoint g (T y) (T' y)) : IsSmoothOperatorFamily m O T' := by
  classical
  refine ⟨fun y hy => (h y hy).isDifferentialOperator (hT.isDifferentialOperator y hy),
    fun t => ?_⟩
  obtain ⟨N, c, B, hc, hB, hBs, hval⟩ := hT.exists_decomposition hO
  choose B' hB' hadj using fun i => (hB i).exists_isFormalAdjoint (g := g)
  have hcs : ∀ i, IsSmoothFamily n O fun y x => (starRingEnd 𝕜 (c i y x) * t.1 x : 𝕜) := fun i =>
    IsSmoothFamily.mul ((RCLike.conjCLE (K := 𝕜)).contDiff.contMDiff.comp_contMDiffOn (hc i))
      (((mem_contMDiffSections_trivial_iff.1 t.2).comp contMDiff_snd).contMDiffOn)
  let v : Fin N → Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) := fun i y =>
    if hy : y ∈ O then ⟨fun x => starRingEnd 𝕜 (c i y x) * t.1 x,
      mem_contMDiffSections_trivial_iff.2 ((hcs i).contMDiff hy)⟩ else 0
  have hv : ∀ i, IsSmoothFamily (M := M) (W := 𝕜) n O fun y => (v i y).1 := fun i =>
    (hcs i).congr fun q hq => by simp [v, hq.1]
  have he : ∀ y ∈ O, T' y t = ∑ i, B' i (v i y) := by
    intro y hy
    have key : ∀ s, sectionInner g (T y s) t = sectionInner g s (∑ i, B' i (v i y)) := by
      intro s
      let w : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) := fun i =>
        ⟨fun x => c i y x * (B i s).1 x, mem_contMDiffSections_trivial_iff.2
          ((IsSmoothFamily.mul (hc i) (isSmoothOperatorFamily_const (O := O) (hB i)
            |>.isSmoothFamily s)).contMDiff hy)⟩
      have hw : T y s = ∑ i, w i := Subtype.ext (funext fun x => by
        rw [hval y hy s x]
        simp [w])
      rw [sectionInner_sum_right]
      simp only [← hadj _ _ _]
      rw [hw, ← sectionInner_conj_symm, sectionInner_sum_right, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sectionInner_conj_symm]
      refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
      simp only [w, v, dif_pos hy, RCLike.inner_apply, map_mul]
      ring
    refine sub_eq_zero.1 (eq_zero_of_sectionInner_self g _ ?_)
    rw [sectionInner_sub_right, ← h y hy, key, sub_self]
  refine (contMDiffOn_finsetSum (t := Finset.univ) fun i _ =>
    (isSmoothOperatorFamily_const (hB' i)).apply hO (hv i)).congr fun q hq => ?_
  show (T' q.1 t).1 q.2 = ∑ i, (B' i (v i q.1)).1 q.2
  rw [he q.1 hq.1]
  simp

end FurtherTheory.Faithful

end
