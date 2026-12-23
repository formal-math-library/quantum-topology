/-
Perturbations by the holonomies of closed paths which are given by families of paths near each
point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathPerturbation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LocalSum
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Perturbation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Holonomies of closed paths

Let a closed path begin at each point of an open part of a framed four-manifold, such that near each
point these are the paths of a family.  The imaginary parts of the holonomies round these paths,
multiplied by weights with compact support, are a perturbation: a sum of perturbations given by
families of paths, over a partition of unity.

## Main definitions

* `FurtherProofs.PropertyP.IsHolonomyField`: the holonomies round the paths.

## Main results

* `FurtherProofs.PropertyP.IsHolonomyField.exists_perturbation`: the perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The functions `h A` are the holonomies of the connections `A` round closed paths which begin at
the points of `U` and on which the function `π` is constant; near each point they are given by a
family of paths, up to a sign.  Their variations are `h' A a`. -/
structure IsHolonomyField (e : Fin 4 → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ]) (U : Set M)
    (π : M → ℝ) (h : (Fin 4 → M → ℍ[ℝ]) → M → ℍ[ℝ])
    (h' : (Fin 4 → M → ℍ[ℝ]) → (Fin 4 → M → ℍ[ℝ]) → M → ℍ[ℝ]) : Prop where
  smul {A : Fin 4 → M → ℍ[ℝ]} (g : G) {x : M} : IsConnection I q A → x ∈ U →
    h A (g • x) = q g * h A x * (q g)⁻¹
  smul_deriv {A a : Fin 4 → M → ℍ[ℝ]} (g : G) {x : M} : IsConnection I q A → IsConnection I q a →
    x ∈ U → h' A a (g • x) = q g * h' A a x * (q g)⁻¹
  smul_mem (g : G) {x : M} : x ∈ U → g • x ∈ U
  height_smul (g : G) {x : M} : x ∈ U → π (g • x) = π x
  exists_pathFamily {x : M} : x ∈ U → ∃ (γ : PathFamily e G) (ε : ℝ), ε * ε = 1 ∧
    x ∈ γ.coord '' γ.box ∧ γ.coord '' γ.box ⊆ U ∧
    (∀ p ∈ γ.box, ∀ s, π (γ.point (s, p)) = π (γ.coord p)) ∧
    (∀ A, IsConnection I q A → ∀ p ∈ γ.box, γ.holonomy q A p = ε • h A (γ.coord p)) ∧
    ∀ A a, IsConnection I q A → IsConnection I q a → ∀ p ∈ γ.box,
      γ.holonomyDeriv q A a p = ε • h' A a (γ.coord p)

/-- A smooth function with compact support in the image of the box, in coordinates. -/
theorem PathFamily.isBoxFunction_indicator [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (γ : PathFamily e G) (he : IsLocalFrameOn I E ∞ e univ)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hc : HasCompactSupport v)
    (hvb : tsupport v ⊆ γ.coord '' γ.box) :
    γ.IsBoxFunction (γ.box.indicator fun p => v (γ.coord p)) := by
  obtain ⟨Φ, hs, ht, hΦ⟩ := γ.exists_partialDiffeomorph he
  set K := Φ.invFun '' tsupport v with hK
  have hKc : IsCompact K := hc.isCompact.image_of_continuousOn
    (Φ.contMDiffOn_invFun.continuousOn.mono (by rw [ht]; exact hvb))
  have hKb : K ⊆ γ.box := by
    rintro _ ⟨x, hx, rfl⟩
    exact hs ▸ Φ.map_target (ht ▸ hvb hx)
  have h0 : Function.support (γ.box.indicator fun p => v (γ.coord p)) ⊆ K := fun p hp => by
    have hpb : p ∈ γ.box := by_contra fun h => hp (indicator_of_notMem h _)
    rw [Function.mem_support, indicator_of_mem hpb] at hp
    exact ⟨γ.coord p, subset_tsupport v hp, hΦ ▸ Φ.left_inv (hs ▸ hpb)⟩
  have h1 : tsupport (γ.box.indicator fun p => v (γ.coord p)) ⊆ K :=
    closure_minimal h0 hKc.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, hKc.of_isClosed_subset (isClosed_tsupport _) h1,
    h1.trans hKb⟩
  by_cases hp : p ∈ γ.box
  · refine ((hv.comp γ.contMDiff_coord).contDiff.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [γ.isOpen_box.mem_nhds hp] with y hy using indicator_of_mem hy _
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 fun h => hp (hKb (h1 h)))

variable [Fintype G] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]

namespace IsHolonomyField

variable {U : Set M} {π : M → ℝ} {h : (Fin 4 → M → ℍ[ℝ]) → M → ℍ[ℝ]}
  {h' : (Fin 4 → M → ℍ[ℝ]) → (Fin 4 → M → ℍ[ℝ]) → M → ℍ[ℝ]} {W : Fin 3 → M → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- The average over the group of a function on the box with the values of a twisted function. -/
private theorem spread_eq (ht : IsTwist e q) (γ : PathFamily e G) {f : (Fin 4 → ℝ) → ℍ[ℝ]}
    {θ : M → ℝ} {w : ℝ} {v : ℍ[ℝ]} {x : M} (hθ : ∀ y ∉ γ.coord '' γ.box, θ y = 0)
    (hf : ∀ p ∈ γ.box, ∀ g : G, g • x = γ.coord p →
      f p = (θ (γ.coord p) * w) • (q g * v * (q g)⁻¹)) :
    γ.spread q f x = ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, θ (g • x)) • w • v.im := by
  have h1 (g : G) : twistValue q g⁻¹ (imaginaryPart (γ.push f (g • x))) =
      θ (g • x) • w • v.im := by
    have h2 : γ.push f (g • x) = (θ (g • x) * w) • (q g * v * (q g)⁻¹) := by
      by_cases hx : g • x ∈ γ.coord '' γ.box
      · obtain ⟨p, hp, hpx⟩ := hx
        rw [← hpx, γ.push_coord _ hp, hf p hp g hpx.symm]
      · rw [γ.push_eq_zero _ hx, hθ _ hx, zero_mul, zero_smul]
    have h3 : twistValue q g⁻¹ (twistValue q g v.im) = v.im := by
      rw [← ht.isTwistedProjection.mul, inv_mul_cancel, ht.isTwistedProjection.one]
    have h4 : imaginaryPart (q g * v * (q g)⁻¹) = twistValue q g v.im := by
      rw [imaginaryPart_apply, im_conj (ht.ne_zero g), twistValue_apply]
    rw [h2, map_smul, map_smul, h4, h3, mul_smul]
  rw [PathFamily.spread, average, Finset.sum_congr rfl fun g _ => h1 g, ← Finset.sum_smul,
    smul_smul]

/-- The perturbation given by one family of paths. -/
private theorem exists_piece (H : IsHolonomyField e q U π h h') (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (hW : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (W i))
    (hWc : ∀ i, HasCompactSupport (W i)) (hWU : ∀ i, tsupport (W i) ⊆ U)
    (hWg : ∀ i (g : G) x, W i (g • x) = W i x) (γ : PathFamily e G) {ε : ℝ} (hε : ε * ε = 1)
    (hγU : γ.coord '' γ.box ⊆ U)
    (hπ : ∀ p ∈ γ.box, ∀ s, π (γ.point (s, p)) = π (γ.coord p))
    (hh : ∀ A, IsConnection I q A → ∀ p ∈ γ.box, γ.holonomy q A p = ε • h A (γ.coord p))
    (hh' : ∀ A a, IsConnection I q A → IsConnection I q a → ∀ p ∈ γ.box,
      γ.holonomyDeriv q A a p = ε • h' A a (γ.coord p))
    {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθγ : tsupport θ ⊆ γ.coord '' γ.box) :
    ∃ P : Perturbation (I := I) e q, (∀ A i x, W i x = 0 → P.toFun A i x = 0) ∧
      (∀ A i x, IsConnection I q A → P.toFun A i x =
        ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, θ (g • x)) • W i x • (h A x).im) ∧
      (∀ A a i x, IsConnection I q A → IsConnection I q a → P.deriv A a i x =
        ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, θ (g • x)) • W i x • (h' A a x).im) ∧
      P.HasCompactDomain ∧ P.IsLocalOver π ∧ ∀ f, ∀ x ∉ U, P.majorant.toFun f x = 0 := by
  set w : Fin 3 → (Fin 4 → ℝ) → ℝ := fun i =>
    γ.box.indicator fun p => ε * (θ (γ.coord p) * W i (γ.coord p)) with hw
  have hwb : ∀ i, γ.IsBoxFunction (w i) := fun i =>
    γ.isBoxFunction_indicator he (v := fun x => ε * (θ x * W i x))
      (contMDiff_const.mul (hθ.mul (hW i))) ((hWc i).mul_left.mul_left)
      ((closure_mono fun x (hx : ε * (θ x * W i x) ≠ 0) (hθx : θ x = 0) =>
        hx (by simp [hθx])).trans hθγ)
  have hθ0 : ∀ y ∉ γ.coord '' γ.box, θ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hθγ h)
  have hwv : ∀ {F : M → ℍ[ℝ]} {f : (Fin 4 → ℝ) → ℍ[ℝ]} (i : Fin 3) (x : M),
      (∀ g : G, x ∈ U → F (g • x) = q g * F x * (q g)⁻¹) →
      (∀ p ∈ γ.box, f p = ε • F (γ.coord p)) → γ.spread q (fun p => w i p • f p) x =
        ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, θ (g • x)) • W i x • (F x).im := by
    intro F f i x hF hf
    refine spread_eq ht γ hθ0 fun p hp g hg => ?_
    rw [hw]
    beta_reduce
    rw [indicator_of_mem hp, hf p hp, smul_smul, ← hg, hWg]
    rcases eq_or_ne (W i x) 0 with h0 | h0
    · rw [h0, mul_zero, mul_zero, zero_mul, zero_smul, zero_smul]
    · rw [hF g (hWU i (subset_tsupport _ h0)), mul_right_comm, hε, one_mul]
  obtain ⟨P, h1, h2, -, h3, K, hK⟩ := γ.exists_perturbation_majorant ht he hwb
  refine ⟨P, fun A i x h0 => ?_, fun A i x hA => ?_, fun A a i x hA ha => ?_, h3,
    fun f k x hfk => ?_, fun f x hx => ?_⟩
  · rw [h1]
    refine (spread_eq (v := 0) (w := 0) ht γ hθ0 fun p hp g hg => ?_).trans (by simp)
    rw [hw]
    beta_reduce
    rw [indicator_of_mem hp, ← hg, hWg, h0]
    simp
  · rw [h1]
    exact hwv i x (fun g hx => H.smul g hA hx) (hh A hA)
  · rw [h2]
    exact hwv i x (fun g hx => H.smul_deriv g hA ha hx) (hh' A a hA ha)
  · rw [hK]
    refine congrArg ((K : ENNReal) * ·) (Finset.sum_congr rfl fun g _ => ?_)
    by_cases hx : g • x ∈ γ.coord '' γ.box
    · have h4 := H.height_smul g⁻¹ (hγU hx)
      obtain ⟨p, hp, hpx⟩ := hx
      rw [← hpx, γ.sweep_coord _ hp, γ.sweep_coord _ hp]
      refine setLIntegral_congr_fun measurableSet_Icc fun s _ => hfk _ ?_
      rw [hπ p hp s, hpx, ← h4, inv_smul_smul]
    · rw [γ.sweep_eq_zero _ hx, γ.sweep_eq_zero _ hx]
  · rw [hK]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ => γ.sweep_eq_zero _ fun hgx => hx ?_)
    simpa using H.smul_mem g⁻¹ (hγU hgx)

/-- **Holonomies of closed paths are perturbations**: their imaginary parts, multiplied by invariant
weights with compact support.  The averages in their bounds vanish outside `U`. -/
theorem exists_perturbation (H : IsHolonomyField e q U π h h') (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (hW : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (W i))
    (hWc : ∀ i, HasCompactSupport (W i)) (hWU : ∀ i, tsupport (W i) ⊆ U)
    (hWg : ∀ i (g : G) x, W i (g • x) = W i x) :
    ∃ P : Perturbation (I := I) e q,
      (∀ A i x, IsConnection I q A → P.toFun A i x = W i x • (h A x).im) ∧
      (∀ A a i x, IsConnection I q A → IsConnection I q a →
        P.deriv A a i x = W i x • (h' A a x).im) ∧
      P.support = {x | ∃ i, W i x ≠ 0} ∧ P.HasCompactDomain ∧ P.IsLocalOver π ∧
      ∀ f, ∀ x ∉ U, P.majorant.toFun f x = 0 := by
  classical
  set K := ⋃ i, tsupport (W i) with hK
  have hKc : IsCompact K := isCompact_iUnion fun i => hWc i
  choose γ ε hε hxγ hγU hπ hh hh' using fun x : K =>
    H.exists_pathFamily (iUnion_subset hWU x.2)
  have hγo : ∀ x, IsOpen ((γ x).coord '' (γ x).box) := fun x => by
    obtain ⟨Φ, -, hΦ, -⟩ := (γ x).exists_partialDiffeomorph he
    exact hΦ ▸ Φ.open_target
  obtain ⟨t, hKt⟩ := hKc.elim_finite_subcover _ hγo fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxγ ⟨x, hx⟩⟩
  obtain ⟨θ, hθ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hKc.isClosed
    (fun x : t => (γ x).coord '' (γ x).box) (fun x => hγo x) fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
  have hs : ∀ s : Finset t, ∃ P : Perturbation (I := I) e q,
      (∀ A i x, W i x = 0 → P.toFun A i x = 0) ∧
      (∀ A i x, IsConnection I q A → P.toFun A i x =
        ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ∑ k ∈ s, θ k (g • x)) • W i x • (h A x).im) ∧
      (∀ A a i x, IsConnection I q A → IsConnection I q a → P.deriv A a i x =
        ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ∑ k ∈ s, θ k (g • x)) • W i x • (h' A a x).im) ∧
      P.HasCompactDomain ∧ P.IsLocalOver π ∧ ∀ f, ∀ x ∉ U, P.majorant.toFun f x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ _ _ => rfl, fun _ _ _ _ => by simp, fun _ _ _ _ _ _ => by simp,
        Perturbation.hasCompactDomain_zero, Perturbation.isLocalOver_zero, fun _ _ _ => rfl⟩
    | insert k s hk ih =>
      obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := ih
      obtain ⟨Q, k1, k2, k3, k4, k5, k6⟩ := H.exists_piece ht he hW hWc hWU hWg (γ k) (hε k) (hγU k)
        (hπ k) (hh k) (hh' k) (θ k).contMDiff (hθ k)
      refine ⟨Q + P, fun A i x h0 => ?_, fun A i x hA => ?_, fun A a i x hA ha => ?_, k4.add h4,
        k5.add h5, fun f x hx => ?_⟩
      · simp [h1 A i x h0, k1 A i x h0]
      · simp only [Perturbation.add_toFun, Pi.add_apply, h2 A i x hA, k2 A i x hA,
          Finset.sum_insert hk, Finset.sum_add_distrib, mul_add, add_smul]
      · simp only [Perturbation.add_deriv, Pi.add_apply, h3 A a i x hA ha, k3 A a i x hA ha,
          Finset.sum_insert hk, Finset.sum_add_distrib, mul_add, add_smul]
      · exact (congrArg₂ (· + ·) (k6 f x hx) (h6 f x hx)).trans (add_zero 0)
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := hs Finset.univ
  have hθ1 : ∀ i x (v : ℍ[ℝ]), ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ∑ k, θ k (g • x)) • W i x • v =
      W i x • v := fun i x v => by
    rcases eq_or_ne (W i x) 0 with h0 | h0
    · simp [h0]
    · have h6 : ∀ g : G, ∑ k, θ k (g • x) = 1 := fun g => by
        rw [← finsum_eq_sum_of_fintype]
        exact θ.sum_eq_one
          (mem_iUnion.2 ⟨i, subset_tsupport _ (by rwa [Function.mem_support, hWg])⟩)
      rw [Finset.sum_congr rfl fun g _ => h6 g]
      simp
  exact ⟨{ P with
      support := {x | ∃ i, W i x ≠ 0}
      eq_zero := fun {A} i {x} hx => h1 A i x (not_not.1 fun h0 => hx ⟨i, h0⟩) },
    fun A i x hA => (h2 A i x hA).trans (hθ1 _ _ _),
    fun A a i x hA ha => (h3 A a i x hA ha).trans (hθ1 _ _ _), rfl, h4, h5⟩

end IsHolonomyField

end FurtherProofs.PropertyP
