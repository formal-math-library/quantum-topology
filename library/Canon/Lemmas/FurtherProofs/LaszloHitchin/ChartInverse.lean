/-
The inverse function theorem with parameters for charts of words.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordMap

/-!
# The coordinates of a chart of words

The coefficients of the words of a chart are smooth functions of the class that they glue and of the
parameters.

## Main results

* `LaszloHitchin.contMDiffOn_invFunOn`: the inverse function theorem with parameters.
* `LaszloHitchin.IsWordChart.contMDiffOn_invFunOn`: the coefficients as functions of the class.
-/

noncomputable section

open FlatConnection Function QuantumRep.SUn LaszloRoute Set Filter Topology
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

section General

variable {T E F H M : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- Where a member of a smooth family of maps has a bijective differential, the family and its
parameter are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_prodMk {m : T → E → M} {y : T} {x : E}
    (hm : ∀ᶠ q in 𝓝 (y, x), ContMDiffAt 𝓘(ℝ, T × E) J ∞ (fun q : T × E => m q.1 q.2) q)
    (hbij : Bijective (mfderiv 𝓘(ℝ, E) J (m y) x)) : IsLocalDiffeomorphAt 𝓘(ℝ, T × E)
      (𝓘(ℝ, T).prod J) ∞ (fun q : T × E => (q.1, m q.1 q.2)) (y, x) := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (?_) ?_
  · filter_upwards [hm] with p hp
    exact contDiff_fst.contMDiff.contMDiffAt.prodMk hp
  · have h1 := (hm.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (y, x))).hasMFDerivAt.prodMk h1
    have h3 : HasFDerivAt (fun x' : E => (y, x')) (ContinuousLinearMap.inr ℝ T E) x :=
      hasFDerivAt_prodMk_right y x
    rw [show mfderiv 𝓘(ℝ, E) J (m y) x = _ from (h1.comp x h3.hasMFDerivAt).mfderiv] at hbij
    rw [show mfderiv 𝓘(ℝ, T × E) (𝓘(ℝ, T).prod J) (fun q : T × E => (q.1, m q.1 q.2)) (y, x) = _
      from h2.mfderiv]
    set D : T × E →L[ℝ] F := mfderiv 𝓘(ℝ, T × E) J (fun q : T × E => m q.1 q.2) (y, x)
    have h5 : ∀ v : T × E, D v = D (v.1, 0) + D (0, v.2) := fun v => by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    refine ⟨fun v v' e => ?_, fun w => ?_⟩
    · obtain ⟨e1, e2⟩ : v.1 = v'.1 ∧ D v = D v' := Prod.ext_iff.1 (e : (v.1, D v) = (v'.1, D v'))
      rw [h5 v, h5 v', e1, add_right_inj] at e2
      exact Prod.ext e1 (hbij.1 e2)
    · obtain ⟨b, hb⟩ := hbij.2 (w.2 - D (w.1, 0))
      refine ⟨(w.1, b), Prod.ext rfl ?_⟩
      change D (w.1, b) = w.2
      rw [h5]
      exact (congrArg (D (w.1, 0) + ·) hb).trans (add_sub_cancel _ _)

/-- Near a point where a member of a smooth family of maps has a bijective differential, all members
are injective, with injective differentials. -/
theorem exists_injOn_of_bijective {m : T → E → M} {W : Set T} {B : Set E} (hW : IsOpen W)
    (hB : IsOpen B) (hm : ContMDiffOn 𝓘(ℝ, T × E) J ∞ (fun q : T × E => m q.1 q.2) (W ×ˢ B))
    {y₀ : T} {x₀ : E} (hy₀ : y₀ ∈ W) (hx₀ : x₀ ∈ B)
    (hbij : Bijective (mfderiv 𝓘(ℝ, E) J (m y₀) x₀)) :
    ∃ W' ⊆ W, ∃ B' ⊆ B, IsOpen W' ∧ IsOpen B' ∧ y₀ ∈ W' ∧ x₀ ∈ B' ∧ ∀ y ∈ W', InjOn (m y) B' ∧
      ∀ x ∈ B', Injective (mfderiv 𝓘(ℝ, E) J (m y) x) := by
  have hWB := hW.prod hB
  obtain ⟨Φ, hΦ, hΦf⟩ := isLocalDiffeomorphAt_prodMk (m := m)
    (eventually_of_mem (hWB.mem_nhds ⟨hy₀, hx₀⟩) fun q hq => hm.contMDiffAt (hWB.mem_nhds hq)) hbij
  obtain ⟨W', B', hW', hy₀', hB', hx₀', hs⟩ := mem_nhds_prod_iff'.1
    (Filter.inter_mem (Φ.open_source.mem_nhds hΦ) (hWB.mem_nhds ⟨hy₀, hx₀⟩))
  have hs' : ∀ y ∈ W', ∀ x ∈ B', (y, x) ∈ Φ.source ∧ y ∈ W ∧ x ∈ B := fun y hy x hx => hs ⟨hy, hx⟩
  refine ⟨W', fun y hy => (hs' y hy x₀ hx₀').2.1, B', fun x hx => (hs' y₀ hy₀' x hx).2.2, hW', hB',
    hy₀', hx₀', fun y hy => ⟨fun x hx x' hx' e => ?_, fun x hx => ?_⟩⟩
  · have h1 := Φ.injOn (hs' y hy x hx).1 (hs' y hy x' hx').1 (by
      rw [← hΦf (hs' y hy x hx).1, ← hΦf (hs' y hy x' hx').1]
      exact Prod.ext rfl e)
    exact congrArg Prod.snd h1
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, T × E) (𝓘(ℝ, T).prod J) ∞
        (fun q : T × E => (q.1, m q.1 q.2)) (y, x) := ⟨Φ, (hs' y hy x hx).1, hΦf⟩
    have h2 := (h1.mfderivToContinuousLinearEquiv (by simp)).injective
    have h3 := ((hm.contMDiffAt (hWB.mem_nhds (mk_mem_prod (hs' y hy x hx).2.1
      (hs' y hy x hx).2.2))).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (y, x))).hasMFDerivAt.prodMk h3
    have h5 : HasFDerivAt (fun x' : E => (y, x')) (ContinuousLinearMap.inr ℝ T E) x :=
      hasFDerivAt_prodMk_right y x
    rw [show mfderiv 𝓘(ℝ, E) J (m y) x = _ from (h3.comp x h5.hasMFDerivAt).mfderiv]
    have h6 : ∀ v : T × E, h1.mfderivToContinuousLinearEquiv (by simp) v =
      (v.1, mfderiv 𝓘(ℝ, T × E) J (fun q : T × E => m q.1 q.2) (y, x) v) := fun v =>
        DFunLike.congr_fun h4.mfderiv v
    intro v v' e
    have h7 := h2 (a₁ := ((0, v) : T × E)) (a₂ := ((0, v') : T × E)) (by
      rw [h6, h6]
      exact Prod.ext rfl e)
    exact congrArg Prod.snd h7

/-- **The inverse function theorem with parameters.**  If the maps `m y` are injective with
bijective differentials and smooth in both variables, then so are their inverses. -/
theorem contMDiffOn_invFunOn {m : T → E → M} {W : Set T} {B : Set E} (hW : IsOpen W)
    (hB : IsOpen B) (hm : ContMDiffOn 𝓘(ℝ, T × E) J ∞ (fun q : T × E => m q.1 q.2) (W ×ˢ B))
    (hinj : ∀ y ∈ W, InjOn (m y) B)
    (hbij : ∀ y ∈ W, ∀ x ∈ B, Bijective (mfderiv 𝓘(ℝ, E) J (m y) x)) :
    IsOpen {q : T × M | q.1 ∈ W ∧ q.2 ∈ m q.1 '' B} ∧
      ContMDiffOn (𝓘(ℝ, T).prod J) 𝓘(ℝ, E) ∞ (fun q : T × M => invFunOn (m q.1) B q.2)
        {q | q.1 ∈ W ∧ q.2 ∈ m q.1 '' B} := by
  have hWB := hW.prod hB
  let f : T × E → T × M := fun q => (q.1, m q.1 q.2)
  have hf : ∀ q ∈ W ×ˢ B, IsLocalDiffeomorphAt 𝓘(ℝ, T × E) (𝓘(ℝ, T).prod J) ∞ f q := fun q hq =>
    isLocalDiffeomorphAt_prodMk (eventually_of_mem (hWB.mem_nhds hq) fun p hp =>
      hm.contMDiffAt (hWB.mem_nhds hp)) (hbij q.1 hq.1 q.2 hq.2)
  have key : ∀ q₀ ∈ {q : T × M | q.1 ∈ W ∧ q.2 ∈ m q.1 '' B}, ∃ Φ : T × M → T × E,
      ContMDiffAt (𝓘(ℝ, T).prod J) 𝓘(ℝ, T × E) ∞ Φ q₀ ∧
        ∀ᶠ q in 𝓝 q₀, Φ q ∈ W ×ˢ B ∧ f (Φ q) = q := by
    rintro ⟨y, z⟩ ⟨hy, x, hx, hz⟩
    obtain rfl : m y x = z := hz
    have h1 := hf (y, x) ⟨hy, hx⟩
    have h2 := h1.localInverse_contMDiffAt
    have h3 : h1.localInverse (f (y, x)) = (y, x) :=
      h1.localInverse_left_inv h1.localInverse_mem_target
    refine ⟨h1.localInverse, h2, (h2.continuousAt.eventually_mem ?_).and
      h1.localInverse_eventuallyEq_right⟩
    rw [h3]
    exact hWB.mem_nhds ⟨hy, hx⟩
  refine ⟨isOpen_iff_mem_nhds.2 fun q₀ hq₀ => ?_, fun q₀ hq₀ => ?_⟩
  · obtain ⟨Φ, -, hΦ⟩ := key q₀ hq₀
    filter_upwards [hΦ] with q hq
    rw [← hq.2]
    exact ⟨hq.1.1, _, hq.1.2, rfl⟩
  · obtain ⟨Φ, h1, hΦ⟩ := key q₀ hq₀
    refine ((contDiff_snd.contMDiff.contMDiffAt.comp q₀ h1).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [hΦ] with q hq
    have h2 : (Φ q).1 = q.1 := congrArg Prod.fst hq.2
    have h3 : m (Φ q).1 (Φ q).2 = q.2 := congrArg Prod.snd hq.2
    rw [h2] at h3
    rw [← h3]
    exact (hinj q.1 (h2 ▸ hq.1.1)).leftInvOn_invFunOn hq.1.2

end General

variable {g N : ℕ} {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- **The coefficients of the words of a chart** are smooth functions of the class and of the
parameters. -/
theorem IsWordChart.contMDiffOn_invFunOn [FiniteDimensional ℝ T] [FiniteDimensional ℂ E]
    {Q : QuantumModuli g N 0} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : ∀ y, IsTeichmullerPoint (h y)} {W : Set T} {B : Set E}
    {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}
    {m : T → E → irreducibleModuli g N 0} (hC : IsWordChart Q h hh W B L m) :
    IsOpen {q : T × irreducibleModuli g N 0 | q.1 ∈ W ∧ q.2 ∈ m q.1 '' B} ∧ letI := Q.charted
      ContMDiffOn (𝓘(ℝ, T).prod (𝓡 (moduliDim g N))) 𝓘(ℝ, E) ∞
        (fun q : T × irreducibleModuli g N 0 => Function.invFunOn (m q.1) B q.2)
        {q | q.1 ∈ W ∧ q.2 ∈ m q.1 '' B} := by
  let := Q.charted
  let := Q.isManifold
  have := FiniteDimensional.complete ℝ T
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.complexToReal E
  refine LaszloHitchin.contMDiffOn_invFunOn hC.isOpen_left hC.isOpen_right hC.contMDiffOn hC.injOn
    fun y hy x hx => ?_
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N)) :=
    mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) x
  have h1 : Injective A := hC.injective_mfderiv y hy x hx
  exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    (by rw [finrank_real_of_complex, hC.finrank_eq, finrank_euclideanSpace_fin])).1 h1⟩

end LaszloHitchin

end
