/-
Branched double covers as manifolds on which a function has a square root.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Square roots of functions on manifolds over a manifold

Let `0` be a regular value of the smooth complex function `f` on `M`.  A smooth map of a manifold to
`M` is the double cover which is branched along the zeros of `f` if `f` has a smooth square root
upstairs which, together with the map, is an immersion.  This determines the manifold over `M`, up
to diffeomorphisms over the identity.

## Main definitions

* `FurtherProofs.Orbifold.IsRootAt`: such square roots.

## Main result

* `FurtherProofs.Orbifold.IsRootAt.exists_openPartialHomeomorph`: local diffeomorphisms over the
  identity.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

/-- Near `y` the function `w` is a smooth square root of `f ∘ p`, and with the map `p` it is an
immersion. -/
structure IsRootAt (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (p : N → M)
    (f : M → ℂ) (w : N → ℂ) (y : N) : Prop where
  eventually_contMDiffAt_proj : ∀ᶠ z in 𝓝 y, ContMDiffAt I J ∞ p z
  eventually_contMDiffAt : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w z
  eventually_sq : ∀ᶠ z in 𝓝 y, w z ^ 2 = f (p z)
  eq_zero (v : TangentSpace I y) : mfderiv I J p y v = 0 → mfderiv I 𝓘(ℝ, ℂ) w y v = 0 → v = 0

theorem IsRootAt.congr {p p' : N → M} {f : M → ℂ} {w : N → ℂ} {y : N} (h : IsRootAt I J p f w y)
    (hp : p' =ᶠ[𝓝 y] p) : IsRootAt I J p' f w y where
  eventually_contMDiffAt_proj := (hp.eventuallyEq_nhds.and h.eventually_contMDiffAt_proj).mono
    fun _ h1 => h1.2.congr_of_eventuallyEq h1.1
  eventually_contMDiffAt := h.eventually_contMDiffAt
  eventually_sq := (hp.and h.eventually_sq).mono fun _ h1 => h1.1.symm ▸ h1.2
  eq_zero v hv := h.eq_zero v (by
    rw [hp.mfderiv_eq] at hv
    exact hv)

theorem eventually_contMDiffAt_of_isLocalDiffeomorphAt {φ : N → M} {y : N}
    (hφ : IsLocalDiffeomorphAt I J ∞ φ y) : ∀ᶠ u in 𝓝 y, ContMDiffAt I J ∞ φ u := by
  obtain ⟨Φ, hy, hΦ⟩ := hφ
  filter_upwards [Φ.open_source.mem_nhds hy] with u hu
  exact IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hu, hΦ⟩

/-- A square root for a map to a manifold is one for its composite with a local diffeomorphism. -/
theorem IsRootAt.postcomp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {K' : Type*}
    [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace K' M'] {ψ : M → M'} {p : N → M} {f : M' → ℂ} {w : N → ℂ} {y : N}
    (h : IsRootAt I J p (f ∘ ψ) w y) (hψ : IsLocalDiffeomorphAt J J' ∞ ψ (p y)) :
    IsRootAt I J' (ψ ∘ p) f w y where
  eventually_contMDiffAt_proj := by
    have h1 := h.eventually_contMDiffAt_proj.self_of_nhds.continuousAt.eventually
      (eventually_contMDiffAt_of_isLocalDiffeomorphAt hψ)
    filter_upwards [h1, h.eventually_contMDiffAt_proj] with z h2 h3 using h2.comp z h3
  eventually_contMDiffAt := h.eventually_contMDiffAt
  eventually_sq := h.eventually_sq
  eq_zero v hv := h.eq_zero v (by
    rw [mfderiv_comp y (hψ.mdifferentiableAt (by simp))
      (h.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp))] at hv
    exact (hψ.mfderivToContinuousLinearEquiv (by simp)).injective (hv.trans (map_zero _).symm))

/-- Square roots are carried along local diffeomorphisms. -/
theorem IsRootAt.comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N']
    [ChartedSpace H' N'] {p : N → M} {f : M → ℂ} {w : N → ℂ} {φ : N' → N} {z : N'}
    (h : IsRootAt I J p f w (φ z)) (hφ : IsLocalDiffeomorphAt I' I ∞ φ z) :
    IsRootAt I' J (p ∘ φ) f (w ∘ φ) z := by
  have h1 := eventually_contMDiffAt_of_isLocalDiffeomorphAt hφ
  have hc := hφ.contMDiffAt.continuousAt
  have hd := hφ.contMDiffAt.mdifferentiableAt (by simp)
  have hp := h.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp)
  have hw := h.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)
  refine ⟨?_, ?_, hc.eventually h.eventually_sq, fun v hv hv' => ?_⟩
  · filter_upwards [h1, hc.eventually h.eventually_contMDiffAt_proj] with u h2 h3 using h3.comp u h2
  · filter_upwards [h1, hc.eventually h.eventually_contMDiffAt] with u h2 h3 using h3.comp u h2
  · rw [mfderiv_comp z hp hd] at hv
    rw [mfderiv_comp z hw hd] at hv'
    have h2 := h.eq_zero (mfderiv I' I φ z v) hv hv'
    exact (hφ.mfderivToContinuousLinearEquiv (by simp)).injective (h2.trans (map_zero _).symm)

section

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A function and a map to a vector space are coordinates if no vector is in the kernels of both
derivatives. -/
theorem isLocalDiffeomorphAt_prodMk [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N]
    [FiniteDimensional ℝ T] (hn : finrank ℝ E = finrank ℝ T + 2) {w : N → ℂ} {s : N → T} {y : N}
    (hw : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w z) (hs : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, T) ∞ s z)
    (h : ∀ v : TangentSpace I y, mfderiv I 𝓘(ℝ, ℂ) w y v = 0 → mfderiv I 𝓘(ℝ, T) s y v = 0 →
      v = 0) : IsLocalDiffeomorphAt I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, T)) ∞ (fun z => (w z, s z)) y := by
  have h1 := mfderiv_prodMk (hw.self_of_nhds.mdifferentiableAt (by simp))
    (hs.self_of_nhds.mdifferentiableAt (by simp))
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (by filter_upwards [hw, hs] with z h2 h3 using h2.prodMk h3) ?_
  rw [h1]
  let L : E →ₗ[ℝ] ℂ × T := (mfderiv I 𝓘(ℝ, ℂ) w y).toLinearMap.prod
    (mfderiv I 𝓘(ℝ, T) s y).toLinearMap
  have h2 : Injective L := (injective_iff_map_eq_zero L).2 fun v hv =>
    h v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have h3 : finrank ℝ E = finrank ℝ (ℂ × T) := by
    rw [finrank_prod, Complex.finrank_real_complex, hn, add_comm]
  exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h3).1 h2⟩

/-- A manifold with a function whose derivative is surjective has at least the dimension two. -/
theorem exists_finrank_eq_add_two [FiniteDimensional ℝ F] {f : M → ℂ} {x : M}
    (hf : Surjective (mfderiv J 𝓘(ℝ, ℂ) f x)) :
    ∃ m, finrank ℝ F = finrank ℝ (EuclideanSpace ℝ (Fin m)) + 2 := by
  let L : F →ₗ[ℝ] ℂ := (mfderiv J 𝓘(ℝ, ℂ) f x).toLinearMap
  have h1 := L.finrank_le_finrank_of_surjective hf
  rw [Complex.finrank_real_complex] at h1
  exact ⟨finrank ℝ F - 2, by rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel h1]⟩

/-- **A function with surjective derivative is a coordinate.** -/
theorem exists_coordinates [FiniteDimensional ℝ F] [IsManifold J ∞ M] [FiniteDimensional ℝ T]
    (hn : finrank ℝ F = finrank ℝ T + 2) {f : M → ℂ} {x : M}
    (hf : Surjective (mfderiv J 𝓘(ℝ, ℂ) f x)) :
    ∃ t : M → T, (∀ᶠ z in 𝓝 x, ContMDiffAt J 𝓘(ℝ, T) ∞ t z) ∧ ∀ v : TangentSpace J x,
      mfderiv J 𝓘(ℝ, ℂ) f x v = 0 → mfderiv J 𝓘(ℝ, T) t x v = 0 → v = 0 := by
  let L : F →ₗ[ℝ] ℂ := (mfderiv J 𝓘(ℝ, ℂ) f x).toLinearMap
  have h1 : finrank ℝ (LinearMap.ker L) = finrank ℝ T := by
    have h2 := L.finrank_range_add_finrank_ker
    have h3 : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 hf
    rw [h3, finrank_top, Complex.finrank_real_complex, hn] at h2
    omega
  obtain ⟨q, hq⟩ := (LinearMap.ker L).subtype.exists_leftInverse_of_injective (by simp)
  let Q : F →L[ℝ] T := ((LinearEquiv.ofFinrankEq _ _ h1).toLinearMap.comp q).toContinuousLinearMap
  refine ⟨Q ∘ extChartAt J x, ?_, fun v hv hv' => ?_⟩
  · filter_upwards [chart_source_mem_nhds K x] with z hz
    exact Q.contMDiff.contMDiffAt.comp z (contMDiffAt_extChartAt' hz)
  · have h2 : mfderiv J 𝓘(ℝ, T) (Q ∘ extChartAt J x) x = Q := by
      rw [mfderiv_comp x Q.mdifferentiableAt ((contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt
        (by simp)), Q.mfderiv_eq, mfderiv_extChartAt_self]
      exact Q.comp_id
    have h3 : Q v = 0 := by rw [← h2]; exact hv'
    have h4 : q v = 0 := (LinearEquiv.ofFinrankEq _ _ h1).injective (h3.trans (map_zero _).symm)
    have h5 := LinearMap.congr_fun hq ⟨v, hv⟩
    exact congrArg Subtype.val (h5.symm.trans h4)

end

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
  {y : N} {z : N'}

/-- Two local diffeomorphisms to one manifold give one between their domains. -/
private theorem exists_of_isLocalDiffeomorphAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : Type*} [TopologicalSpace L] {I₁ : ModelWithCorners ℝ G L} {C : Type*} [TopologicalSpace C]
    [ChartedSpace L C] {X : Type*} {p : N → X} {p' : N' → X} {a : N → C} {a' : N' → C}
    (ha : IsLocalDiffeomorphAt I I₁ ∞ a y)
    (ha' : IsLocalDiffeomorphAt I' I₁ ∞ a' z) (e : a' z = a y)
    (hp : ∀ᶠ q in 𝓝 (y, z), a' q.2 = a q.1 → p' q.2 = p q.1) :
    ∃ φ : OpenPartialHomeomorph N N', y ∈ φ.source ∧ φ y = z ∧ ContMDiffOn I I' ∞ φ φ.source ∧
      ContMDiffOn I' I ∞ φ.symm φ.target ∧ ∀ u ∈ φ.source, p' (φ u) = p u := by
  obtain ⟨Φ, hy, hΦ⟩ := ha
  obtain ⟨Φ', hz, hΦ'⟩ := ha'
  have h1 : Φ y = Φ' z := (hΦ hy).symm.trans (e.symm.trans (hΦ' hz))
  let j := Φ.toOpenPartialHomeomorph.trans Φ'.toOpenPartialHomeomorph.symm
  have hjy : y ∈ j.source := ⟨hy, (congrArg (· ∈ Φ'.target) h1).mpr (Φ'.map_source hz)⟩
  have hj : j y = z := (congrArg Φ'.symm h1).trans (Φ'.left_inv hz)
  have h2 : ∀ᶠ u in 𝓝 y, u ∈ j.source ∧ p' (j u) = p u := by
    have h3 : Tendsto (fun u => (u, j u)) (𝓝 y) (𝓝 (y, z)) :=
      hj ▸ (continuousAt_id.prodMk (j.continuousAt hjy))
    filter_upwards [j.open_source.mem_nhds hjy, h3.eventually hp] with u hu h4
    exact ⟨hu, h4 ((hΦ' (Φ'.map_target hu.2)).trans ((Φ'.right_inv hu.2).trans (hΦ hu.1).symm))⟩
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 h2
  have hs : ContMDiffOn I I' ∞ j j.source :=
    Φ'.contMDiffOn_invFun.comp (Φ.contMDiffOn_toFun.mono inter_subset_left) fun u hu => hu.2
  have hs' : ContMDiffOn I' I ∞ j.symm j.target :=
    Φ.contMDiffOn_invFun.comp (Φ'.contMDiffOn_toFun.mono fun v hv => hv.1) fun v hv => hv.2
  exact ⟨j.restrOpen O hOo, ⟨hjy, hyO⟩, hj, hs.mono inter_subset_left, hs'.mono inter_subset_left,
    fun u hu => (hO u hu.2).2⟩

variable {p : N → M} {p' : N' → M} {f : M → ℂ} {w : N → ℂ} {w' : N' → ℂ}

/-- The derivative of a square root. -/
theorem IsRootAt.two_mul_eq (h : IsRootAt I J p f w y)
    (hf : MDifferentiableAt J 𝓘(ℝ, ℂ) f (p y)) {v : TangentSpace I y} {c d : ℂ}
    (hc : mfderiv I 𝓘(ℝ, ℂ) w y v = c)
    (hd : mfderiv J 𝓘(ℝ, ℂ) f (p y) (mfderiv I J p y v) = d) : 2 * w y * c = d := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℂ) ((· ^ 2) ∘ w) y _ :=
    ((hasDerivAt_pow 2 (w y)).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp y
      (h.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt I 𝓘(ℝ, ℂ) (f ∘ p) y _ := hf.hasMFDerivAt.comp y
    (h.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := hasMFDerivAt_unique
    (h1.congr_of_eventuallyEq (h.eventually_sq.mono fun _ h => h.symm)) h2
  refine Eq.trans ?_ ((congrArg (fun D : TangentSpace I y →L[ℝ] ℂ => D v) h3).trans hd)
  refine Eq.trans ?_ (congrArg (ContinuousLinearMap.toSpanSingleton ℂ _) hc.symm)
  simp [mul_comm]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N]

/-- The root and coordinates along the zeros are coordinates. -/
theorem IsRootAt.isLocalDiffeomorphAt (h : IsRootAt I J p f w y) {T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (hE : finrank ℝ E = finrank ℝ T + 2) (hf : MDifferentiableAt J 𝓘(ℝ, ℂ) f (p y))
    {t : M → T} (ht : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, T) ∞ t x)
    (ht0 : ∀ v : TangentSpace J (p y), mfderiv J 𝓘(ℝ, ℂ) f (p y) v = 0 →
      mfderiv J 𝓘(ℝ, T) t (p y) v = 0 → v = 0) :
    IsLocalDiffeomorphAt I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, T)) ∞ (fun u => (w u, (t ∘ p) u)) y := by
  have hp := h.eventually_contMDiffAt_proj.self_of_nhds
  refine isLocalDiffeomorphAt_prodMk hE h.eventually_contMDiffAt ?_ fun v hv hv' =>
    h.eq_zero v (ht0 _ ?_ ?_) hv
  · filter_upwards [h.eventually_contMDiffAt_proj, hp.continuousAt.eventually ht] with u hu hu'
    exact hu'.comp u hu
  · exact (h.two_mul_eq hf (c := 0) hv rfl).symm.trans (mul_zero _)
  · rw [mfderiv_comp y (ht.self_of_nhds.mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp))] at hv'
    exact hv'

/-- Where the function does not vanish a branched double cover is a local diffeomorphism. -/
theorem IsRootAt.isLocalDiffeomorphAt_proj [FiniteDimensional ℝ F] [J.Boundaryless]
    [IsManifold J ∞ M] (h : IsRootAt I J p f w y) (hE : finrank ℝ E = finrank ℝ F)
    (hf : MDifferentiableAt J 𝓘(ℝ, ℂ) f (p y)) (h0 : f (p y) ≠ 0) :
    IsLocalDiffeomorphAt I J ∞ p y := by
  have hw : w y ≠ 0 := fun h1 => h0 (by rw [← h.eventually_sq.self_of_nhds, h1]; simp)
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    h.eventually_contMDiffAt_proj ?_
  let L : E →ₗ[ℝ] F := (mfderiv I J p y).toLinearMap
  have h2 : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => h.eq_zero v hv
    ((mul_eq_zero.1 (h.two_mul_eq hf (d := 0) rfl
      ((congrArg (mfderiv J 𝓘(ℝ, ℂ) f (p y)) hv).trans (map_zero _)))).resolve_left (by simpa))
  exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hE).1 h2⟩

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ N'] [FiniteDimensional ℝ F]
  [J.Boundaryless] [IsManifold J ∞ M]

/-- **A branched double cover is determined** up to diffeomorphisms over the identity. -/
theorem IsRootAt.exists_openPartialHomeomorph (h : IsRootAt I J p f w y)
    (h' : IsRootAt I' J p' f w' z) (e : p' z = p y) (hE : finrank ℝ E = finrank ℝ F)
    (hE' : finrank ℝ E' = finrank ℝ F) (hf : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f x)
    (hs : f (p y) = 0 → Surjective (mfderiv J 𝓘(ℝ, ℂ) f (p y))) :
    ∃ φ : OpenPartialHomeomorph N N', y ∈ φ.source ∧ φ y = z ∧ ContMDiffOn I I' ∞ φ φ.source ∧
      ContMDiffOn I' I ∞ φ.symm φ.target ∧ ∀ u ∈ φ.source, p' (φ u) = p u := by
  have hd := hf.self_of_nhds.mdifferentiableAt (by simp)
  by_cases h0 : f (p y) = 0
  · obtain ⟨m, hm⟩ := exists_finrank_eq_add_two (hs h0)
    obtain ⟨t, ht, ht0⟩ := exists_coordinates hm (hs h0)
    obtain ⟨Φ, hΦ, hΦe⟩ := isLocalDiffeomorphAt_prodMk hm hf ht ht0
    refine exists_of_isLocalDiffeomorphAt (h.isLocalDiffeomorphAt (hE.trans hm) hd ht ht0)
      (h'.isLocalDiffeomorphAt (t := t) (hE'.trans hm) (e ▸ hd) (e ▸ ht) (e ▸ ht0)) ?_ ?_
    · have h2 : w' z ^ 2 = 0 := by rw [h'.eventually_sq.self_of_nhds, e, h0]
      have h3 : w y ^ 2 = 0 := by rw [h.eventually_sq.self_of_nhds, h0]
      rw [pow_eq_zero_iff two_ne_zero] at h2 h3
      exact Prod.ext (h2.trans h3.symm) (congrArg t e)
    · have hpy := h.eventually_contMDiffAt_proj.self_of_nhds.continuousAt
      have hpz := h'.eventually_contMDiffAt_proj.self_of_nhds.continuousAt
      rw [nhds_prod_eq]
      filter_upwards [(h.eventually_sq.and (hpy.eventually (Φ.open_source.mem_nhds hΦ))).prod_mk
        (h'.eventually_sq.and (hpz.eventually (Φ.open_source.mem_nhds (e ▸ hΦ))))]
        with ⟨u, v⟩ ⟨⟨h2, h3⟩, h4, h5⟩ h6
      refine Φ.injOn h5 h3 ?_
      rw [← hΦe h5, ← hΦe h3]
      have h7 : w' v = w u := congrArg Prod.fst h6
      have h8 : t (p' v) = t (p u) := congrArg Prod.snd h6
      exact Prod.ext (h4.symm.trans ((congrArg (· ^ 2) h7).trans h2)) h8
  · exact exists_of_isLocalDiffeomorphAt (h.isLocalDiffeomorphAt_proj hE hd h0)
      (h'.isLocalDiffeomorphAt_proj hE' (e ▸ hd) (e ▸ h0)) e (.of_forall fun _ h => h)

/-- **A branched double cover is injective** near the points over which the function does not
vanish. -/
theorem IsRootAt.exists_injOn_iff (h : IsRootAt I J p f w y)
    (hE : finrank ℝ E = finrank ℝ F) (hf : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f x)
    (hs : f (p y) = 0 → Surjective (mfderiv J 𝓘(ℝ, ℂ) f (p y))) :
    (∃ V ∈ 𝓝 y, InjOn p V) ↔ f (p y) ≠ 0 := by
  have hd := hf.self_of_nhds.mdifferentiableAt (by simp)
  refine ⟨?_, fun h0 => ?_⟩
  · rintro ⟨V, hV, hi⟩ h0
    obtain ⟨m, hm⟩ := exists_finrank_eq_add_two (hs h0)
    obtain ⟨t, ht, ht0⟩ := exists_coordinates hm (hs h0)
    obtain ⟨Φ, hΦ, hΦe⟩ := isLocalDiffeomorphAt_prodMk hm hf ht ht0
    obtain ⟨Ψ, hΨ, hΨe⟩ := h.isLocalDiffeomorphAt (hE.trans hm) hd ht ht0
    have hpy := h.eventually_contMDiffAt_proj.self_of_nhds.continuousAt
    -- over the zeros two opposite values of the root lie over one point
    have h1 : Ψ '' {u | u ∈ V ∧ u ∈ Ψ.source ∧ p u ∈ Φ.source ∧ w u ^ 2 = f (p u)} ∈
        𝓝 (0, t (p y)) := by
      have h2 : w y ^ 2 = 0 := by rw [h.eventually_sq.self_of_nhds, h0]
      have h3 : Ψ y = (0, t (p y)) :=
        (hΨe hΨ).symm.trans (Prod.ext ((pow_eq_zero_iff two_ne_zero).1 h2) rfl)
      rw [← h3]
      refine Ψ.toOpenPartialHomeomorph.image_mem_nhds hΨ ?_
      filter_upwards [hV, Ψ.open_source.mem_nhds hΨ, hpy (Φ.open_source.mem_nhds hΦ),
        h.eventually_sq] with u h4 h5 h6 h7 using ⟨h4, h5, h6, h7⟩
    have h2 : ∀ᶠ c : ℂ in 𝓝 0, (c, t (p y)) ∈
        Ψ '' {u | u ∈ V ∧ u ∈ Ψ.source ∧ p u ∈ Φ.source ∧ w u ^ 2 = f (p u)} :=
      (Continuous.prodMk_left (t (p y))).continuousAt h1
    have h3 := (continuous_neg.tendsto' (0 : ℂ) 0 neg_zero).eventually h2
    obtain ⟨c, ⟨⟨u, ⟨h4, h5, h6, h7⟩, h8⟩, v, ⟨h9, h10, h11, h12⟩, h13⟩, hc⟩ :=
      (((h2.and h3).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    rw [← hΨe h5, Prod.mk.injEq] at h8
    rw [← hΨe h10, Prod.mk.injEq] at h13
    have h14 : u = v := hi h4 h9 (Φ.injOn h6 h11 (by
      rw [← hΦe h6, ← hΦe h11, Prod.mk.injEq]
      exact ⟨by rw [← h7, ← h12, h8.1, h13.1, neg_sq], h8.2.trans h13.2.symm⟩))
    rw [h14, h13.1] at h8
    exact hc (self_eq_neg.1 h8.1.symm)
  · obtain ⟨Φ, hy, hΦ⟩ := h.isLocalDiffeomorphAt_proj hE hd h0
    exact ⟨Φ.source, Φ.open_source.mem_nhds hy, Φ.injOn.congr hΦ.symm⟩

end

end FurtherProofs.Orbifold
