/-
The orbit manifold of a periodic map that turns the discs of a tube about its fixed knot.
-/
import Canon.Knot.Complement
import Canon.Knot.PeripheralPair
import Canon.Lemmas.CassonGordon.ZeroSurgery.TubeFilling
import Canon.Lemmas.Knot.OpenTubeMeridian
import Canon.Lemmas.Knot.Periodic.EquivariantLift
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.PeriodicQuotient
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The orbit manifold of a periodic map with an axis

Let `g` be a smooth map of a closed 3-manifold with `g^[p] = id` that turns the discs of a tube of
a knot by a primitive `p`-th root of unity and whose smaller powers fix no point off the knot.  The
orbit space is a closed 3-manifold in which the image of the knot is a knot with a tube, and the
projection raises the disc coordinate to the power `p`: the complement of the knot has an orbit
manifold (`Manifold.exists_periodicQuotient`), to which the tube is glued by the `p`-th power of
the discs.

The orbit space of a simply connected manifold is simply connected, because a path from a point of
a disc to its image is homotopic to one in the disc.

## Main results

* `Knot.exists_orbitManifold`: the orbit manifold.
* `Knot.IsAxisQuotient.simplyConnectedSpace`: it is simply connected if the manifold is.
* `Knot.IsAxisQuotient.parallelClass_eq_one`: a trivial parallel has a trivial image.
* `Knot.IsAxisQuotient.comp_diffeomorph`: axis quotients followed by diffeomorphisms.
-/

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The power map of the discs is a local diffeomorphism off the core. -/
theorem isLocalDiffeomorphAt_disc_pow {p : ℕ} (hp : p ≠ 0) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (fun q : ℝ × ℂ => (q.1, q.2 ^ p)) (t, w) := by
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, q.2 ^ p) :=
    contDiff_fst.prodMk (contDiff_snd.pow p)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun _ => hd.contMDiff.contMDiffAt) ?_
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.1, q.2 ^ p))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (((p : ℂ) * w ^ (p - 1)) • ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, w) := by
    refine hasFDerivAt_fst.prodMk ?_
    have h2 := ((hasDerivAt_pow p w).hasFDerivAt.restrictScalars ℝ).comp (t, w)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((t : ℝ), w)))
    refine h2.congr_fderiv ?_
    ext v <;> simp [mul_comm]
  rw [mfderiv_eq_fderiv, h1.fderiv]
  have hc : (p : ℂ) * w ^ (p - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hp) (pow_ne_zero _ hw)
  change Bijective fun v : ℝ × ℂ => (v.1, (p : ℂ) * w ^ (p - 1) * v.2)
  exact ⟨fun v v' h => Prod.ext (Prod.ext_iff.1 h).1 (mul_left_cancel₀ hc (Prod.ext_iff.1 h).2),
    fun v => ⟨(v.1, ((p : ℂ) * w ^ (p - 1))⁻¹ * v.2), Prod.ext rfl (mul_inv_cancel_left₀ hc _)⟩⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1}

/-- The orbit space of the complement of a knot by a map of finite order that preserves the
complement and whose smaller powers fix none of its points. -/
theorem exists_complementQuotient [CompactSpace M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {g : M → M} {p : ℕ} (hp : 0 < p) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hper : g^[p] = id)
    (hmaps : MapsTo g K.carrierᶜ K.carrierᶜ)
    (hfree : ∀ x ∉ K.carrier, ∀ i, 0 < i → i < p → g^[i] x ≠ x) (hK : K.carrierᶜ.Nonempty) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (q : M → Y), T2Space Y ∧
        (∀ x ∉ K.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q x) ∧
        (∀ x ∉ K.carrier, ∀ y ∉ K.carrier, q x = q y ↔ ∃ i : ℕ, g^[i] x = y) ∧
        (∀ y, ∃ x ∉ K.carrier, q x = y) ∧ IsCoveringMap fun x : ↥K.carrierᶜ => q x := by
  have : NeZero p := ⟨hp.ne'⟩
  have : LocallyCompactSpace M := inferInstance
  let X : Opens M := ⟨K.carrierᶜ, K.isClosed_carrier.isOpen_compl⟩
  let f : X → X := fun x => ⟨g x, hmaps x.2⟩
  have hfi : ∀ (i : ℕ) (x : X), (f^[i] x : M) = g^[i] x := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro x
      rw [iterate_succ_apply, iterate_succ_apply, ih]
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    Manifold.contMDiff_opens_iff.2 (hg.comp contMDiff_subtype_val)
  have : LocallyCompactSpace X := X.isOpen.locallyCompactSpace
  obtain ⟨Y, _, _, _, _, q, hY, hq, hqd, hsmul⟩ := Manifold.exists_periodicQuotient p hf
    (fun x => Subtype.ext (by rw [hfi, hper]; rfl))
    (fun x i hi hip h => hfree x x.2 i hi hip (by rw [← hfi, h]))
  obtain ⟨x₀, hx₀⟩ := hK
  let q' : M → Y := Function.extend Subtype.val q fun _ => q ⟨x₀, hx₀⟩
  have hq' : ∀ x : X, q' x = q x := fun x => Subtype.val_injective.extend_apply _ _ _
  refine ⟨Y, inferInstance, inferInstance, inferInstance, q', hY, fun x hx => ?_,
    fun x hx y hy => ?_, fun y => ?_, ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val X ⟨x, hx⟩) (hqd ⟨x, hx⟩) (.of_forall hq')
  · rw [show q' x = q ⟨x, hx⟩ from hq' ⟨x, hx⟩, show q' y = q ⟨y, hy⟩ from hq' ⟨y, hy⟩,
      eq_comm, hq.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a.toAdd.val, by rw [← hfi _ ⟨x, hx⟩, ← hsmul]; exact congrArg Subtype.val ha⟩
    · rintro ⟨i, hi⟩
      refine ⟨Multiplicative.ofAdd (i : ZMod p), Subtype.ext ?_⟩
      change ((Multiplicative.ofAdd (i : ZMod p) • (⟨x, hx⟩ : X) : X) : M) = y
      rw [hsmul, hfi, toAdd_ofAdd, ZMod.val_natCast, ← hi]
      conv_rhs => rw [← Nat.mod_add_div i p, iterate_add_apply, iterate_mul, hper, iterate_id]
      rfl
  · obtain ⟨x, rfl⟩ := hq.surjective y
    exact ⟨x, x.2, hq' x⟩
  · change IsCoveringMap fun x : X => q' x
    rw [funext hq']
    exact hq.isCoveringMap

/-- A map that is invariant under the rotation of the discs of a tube by a primitive `p`-th root of
unity factors through the `p`-th power of the discs. -/
theorem Tube.exists_comp_pow_eq {Y : Type*} (T : Tube K) {p : ℕ} (hp : 0 < p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {q : M → Y}
    (hq : ∀ t w, w ≠ 0 → q (T 0 (t, ζ * w)) = q (T 0 (t, w))) :
    ∃ σ : M → Y, ∀ t w, w ≠ 0 → σ (T 0 (t, w ^ p)) = q (T 0 (t, w)) := by
  have hqi : ∀ (i : ℕ) t w, w ≠ 0 → q (T 0 (t, ζ ^ i * w)) = q (T 0 (t, w)) := fun i t w hw => by
    induction i with
    | zero => rw [pow_zero, one_mul]
    | succ i ih =>
      rw [pow_succ', mul_assoc, hq _ _ (mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hp.ne')) hw), ih]
  refine ⟨T.descend fun x => q (T 0 (x.1, x.2 ^ (p : ℂ)⁻¹)), fun t w hw => ?_⟩
  rw [T.descend_apply fun t w => congrArg q (T.periodic 0 t _)]
  have : NeZero p := ⟨hp.ne'⟩
  have hu := Complex.cpow_nat_inv_pow (w ^ p) hp.ne'
  have hu0 : (w ^ p) ^ (p : ℂ)⁻¹ ≠ 0 := fun h => by
    rw [h, zero_pow hp.ne'] at hu
    exact pow_ne_zero p hw hu.symm
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := w / (w ^ p) ^ (p : ℂ)⁻¹)
    (by rw [div_pow, hu, div_self (pow_ne_zero p hw)])
  rw [← hqi i t _ hu0, hi, div_mul_cancel₀ _ hu0]

/-- A local diffeomorphism of `ℝ × ℂ` that is injective up to the period is a tube of a knot. -/
theorem exists_tube_of_isLocalDiffeomorph {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {τ : ℝ × ℂ → N}
    (hτ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ τ)
    (hper : ∀ t w, τ (t + 2 * Real.pi, w) = τ (t, w))
    (hinj : ∀ s t w w', τ (s, w) = τ (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ (L : Link (𝓡 3) N 1) (S : Tube L), ∀ x, S 0 x = τ x := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hτ.contMDiff
  have hd : ∀ x, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ x) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact fun x => ((hτ x).mfderivToContinuousLinearEquiv (by simp)).injective
  let L : Link (𝓡 3) N 1 :=
    { toFun := fun _ t => τ (t, 0)
      contMDiff' := fun _ => Tube.contMDiff_comp_curve hs contDiff_id contDiff_const
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t =>
        Tube.mfderiv_comp_ne_zero hs (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ))
          (Or.inl one_ne_zero) (hd _)
      injective' := fun _ _ s t h => ⟨Subsingleton.elim _ _, (hinj s t 0 0 h).2⟩ }
  exact ⟨L, { toFun := fun _ => τ
              contMDiff' := fun _ => hs
              periodic' := fun _ => hper
              mfderiv_injective' := fun _ => hd
              injective' := fun _ _ s t w w' h => ⟨Subsingleton.elim _ _, hinj s t w w' h⟩
              core' := fun _ _ => rfl }, fun _ => rfl⟩

/-- The powers of a map that turns the discs of a tube turn them by the powers of the root of
unity. -/
theorem Tube.iterate_apply_of_turning {g : M → M} {ζ : ℂ} (T : Tube K)
    (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w)) (i : ℕ) (t : ℝ) (w : ℂ) :
    g^[i] (T 0 (t, w)) = T 0 (t, ζ ^ i * w) := by
  induction i with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ i ih => rw [iterate_succ_apply', ih, hrot, pow_succ', mul_assoc]

/-- The orbit space of a map that turns the discs of a tube about its fixed knot. -/
theorem exists_orbitManifold [CompactSpace M] [IsManifold (𝓡 3) ∞ M] [T2Space M] (T : Tube K)
    {g : M → M} {p : ℕ} (hp : 0 < p) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hper : g^[p] = id)
    (hfree : ∀ x ∉ K.carrier, ∀ i, 0 < i → i < p → g^[i] x ≠ x)
    (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w)) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (L : Link (𝓡 3) N 1) (S : Tube L) (P : M → N),
      CompactSpace N ∧ Continuous P ∧ Surjective P ∧
        (∀ t w, P (T 0 (t, w)) = S 0 (t, w ^ p)) ∧ IsAxisQuotient T S g p P := by
  have hTd : ∀ x, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) x := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun _ => (T.contMDiff_self 0).contMDiffAt)
      (T.mfderiv_self_bijective 0 x)
  have hroti := T.iterate_apply_of_turning hrot
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  have hmaps := IsAxisQuotient.mapsTo_compl hp hper hrot
  have hne : ∀ t w, w ≠ 0 → T 0 (t, w) ∉ K.carrier := fun t w hw h =>
    hw ((T.mem_carrier_iff_snd_eq_zero _).1 h)
  obtain ⟨Y, _, _, _, q, _, hqd, hqe, hqs, hqc⟩ := exists_complementQuotient hp hg hper hmaps hfree
    ⟨T 0 (0, 1), hne 0 1 one_ne_zero⟩
  obtain ⟨σ, hσ⟩ := T.exists_comp_pow_eq hp hζ (q := q) fun t w hw => by
    rw [← hrot]
    exact ((hqe _ (hne t w hw) _ (hmaps (hne t w hw))).2 ⟨1, rfl⟩).symm
  let B : Opens M := ⟨range (T 0), (T.isOpenMap 0).isOpen_range⟩
  let U : Opens B := ⟨{b | (b : M) ∉ K.carrier},
    K.isClosed_carrier.isOpen_compl.preimage continuous_subtype_val⟩
  let β : ℝ × ℂ → B := fun x => ⟨T 0 x, mem_range_self x⟩
  have hβ : ∀ b : B, ∃ x, β x = b := fun b => by
    obtain ⟨x, hx⟩ := b.2
    exact ⟨x, Subtype.ext hx⟩
  have hβU : ∀ t w, β (t, w) ∈ U ↔ w ≠ 0 := fun t w => not_congr (T.mem_carrier_iff_snd_eq_zero _)
  have hroot : ∀ v : ℂ, ∃ w, w ^ p = v := fun v => ⟨_, Complex.cpow_nat_inv_pow v hp.ne'⟩
  have hU : ∀ b ∈ U, ∃ t w, w ≠ 0 ∧ β (t, w ^ p) = b := fun b hb => by
    obtain ⟨⟨t, v⟩, rfl⟩ := hβ b
    obtain ⟨w, rfl⟩ := hroot v
    exact ⟨t, w, fun h => (hβU _ _).1 hb (by rw [h, zero_pow hp.ne']), rfl⟩
  have hβd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ β :=
    Manifold.isLocalDiffeomorph_codRestrict_opens (fun x => hTd x) B _
  have hinj : InjOn (fun b : B => σ b) U := by
    intro b hb b' hb' h
    obtain ⟨t, w, hw, rfl⟩ := hU b hb
    obtain ⟨t', w', hw', rfl⟩ := hU b' hb'
    change σ (T 0 (t, w ^ p)) = σ (T 0 (t', w' ^ p)) at h
    rw [hσ t w hw, hσ t' w' hw', hqe _ (hne t w hw) _ (hne t' w' hw')] at h
    obtain ⟨i, hi⟩ := h
    rw [hroti] at hi
    obtain ⟨-, rfl, k, hk⟩ := T.injective hi
    refine Subtype.ext (T.apply_eq_iff.2 ⟨rfl, ?_, k, hk⟩)
    rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hloc : ∀ b ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun b : B => σ b) b := by
    intro b hb
    obtain ⟨t, w, hw, rfl⟩ := hU b hb
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := (t, w))
      (j := fun x : ℝ × ℂ => β (x.1, x.2 ^ p)) (j' := fun x => q (T 0 x))
      ((isLocalDiffeomorphAt_disc_pow hp.ne' t hw).comp _ _ (hβd _))
      ((hTd _).comp _ _ (hqd _ (hne t w hw))) ?_
    filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds
      (show (t, w) ∈ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ) from hw)] with x hx
    exact hσ x.1 x.2 hx
  have : Nonempty B := ⟨β 0⟩
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt U _ hinj hloc
  have : IsManifold (𝓡 3) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  -- the two pieces of the closed tube and of the exterior
  have hDU' : ∀ t w, β (t, w) ∈ D.U ↔ w ≠ 0 := fun t w => by rw [hDU]; exact hβU t w
  have hDσ' : ∀ t w, w ≠ 0 → D.σ (β (t, w ^ p)) = q (T 0 (t, w)) := fun t w hw => by
    rw [hDσ]
    exact hσ t w hw
  have hglue : ∀ t w, w ≠ 0 → D.inl (β (t, w ^ p)) = D.inr (q (T 0 (t, w))) := fun t w hw => by
    rw [← hDσ' t w hw, D.inr_σ ((hDU' t _).2 (pow_ne_zero p hw))]
  have hnorm : ∀ w : ℂ, ‖w ^ p‖ ≤ 1 ↔ ‖w‖ ≤ 1 := fun w => by
    rw [norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg w) hp.ne']
  have hclosed : ∀ x ∉ K.carrier, ∀ y ∉ K.carrier, q x = q y → x ∈ T.closedTube →
      y ∈ T.closedTube := by
    intro x hx y hy h hxT
    obtain ⟨i, rfl⟩ := (hqe x hx y hy).1 h
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxT
    obtain rfl := Subsingleton.elim j 0
    rw [hroti, T.apply_mem_closedTube_iff, norm_mul, norm_pow, hζ.norm'_eq_one hp.ne', one_pow,
      one_mul]
    exact mem_closedBall_zero_iff.1 hw
  have hext : ∀ x ∈ T.exterior, x ∉ K.carrier := by
    intro x hx hxK
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hxK
    rw [Subsingleton.elim j 0, ← T.core 0 t, T.apply_mem_exterior_iff, norm_zero] at hx
    exact absurd hx (by norm_num)
  have : T2Space D.Space := by
    refine D.t2Space fun b y hb hy => ?_
    refine ⟨Subtype.val ⁻¹' T.openTube, {z | ∀ x ∉ K.carrier, q x = z → x ∉ T.closedTube},
      T.isOpen_openTube.preimage continuous_subtype_val, ?_, ?_, ?_, ?_⟩
    · refine ((hqc.isQuotientMap fun z => ?_).isOpen_preimage).1 ?_
      · obtain ⟨x, hx, rfl⟩ := hqs z
        exact ⟨⟨x, hx⟩, rfl⟩
      · convert T.isClosed_closedTube.isOpen_compl.preimage
          (continuous_subtype_val : Continuous (Subtype.val : ↥K.carrierᶜ → M)) using 1
        ext x
        exact ⟨fun h => h x x.2 rfl, fun h y hy hxy hyT => h (hclosed y hy x x.2 hxy hyT)⟩
    · obtain ⟨⟨t, v⟩, rfl⟩ := hβ b
      rw [hDU', not_not] at hb
      exact T.apply_mem_openTube_iff.2 (by simp [hb])
    · intro x hx hxy hxT
      obtain ⟨j, ⟨t, w⟩, -, rfl⟩ := mem_iUnion.1 hxT
      obtain rfl := Subsingleton.elim j 0
      have hw : w ≠ 0 := fun h => hx ((T.mem_carrier_iff_snd_eq_zero _).2 h)
      rw [← hxy, ← hDσ' t w hw] at hy
      exact hy (D.σ_mem _ ((hDU' t _).2 (pow_ne_zero p hw)))
    · intro b' hb' hbU h
      obtain ⟨t, w, hw, rfl⟩ := hU b' (hDU ▸ hbU)
      refine h _ (hne t w hw) (hDσ' t w hw).symm (T.apply_mem_closedTube_iff.2 ?_)
      rw [← hnorm]
      exact (T.apply_mem_openTube_iff.1 hb').le
  have hcompact : CompactSpace D.Space := by
    refine D.compactSpace (K₁ := Subtype.val ⁻¹' T.closedTube)
      (K₂ := q '' T.exterior) ?_ ?_ (fun b => ?_) fun y => ?_
    · exact IsInducing.subtypeVal.isCompact_preimage' T.isCompact_closedTube fun x hx => by
        obtain ⟨j, z, -, rfl⟩ := mem_iUnion.1 hx
        exact ⟨⟨_, by rw [Subsingleton.elim j 0]; exact mem_range_self z⟩, rfl⟩
    · refine T.isCompact_exterior.image_of_continuousOn fun x hx => ?_
      exact (hqd x (hext x hx)).contMDiffAt.continuousAt.continuousWithinAt
    · obtain ⟨⟨t, v⟩, rfl⟩ := hβ b
      obtain ⟨w, rfl⟩ := hroot v
      rcases le_total ‖w‖ 1 with h | h
      · exact .inl (T.apply_mem_closedTube_iff.2 ((hnorm w).2 h))
      · have hw : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h)
        exact .inr ⟨(hDU' t _).2 (pow_ne_zero p hw), _, T.apply_mem_exterior_iff.2 h,
          (hDσ' t w hw).symm⟩
    · obtain ⟨x, hx, rfl⟩ := hqs y
      by_cases hxT : x ∈ T.exterior
      · exact .inl ⟨x, hxT, rfl⟩
      · obtain ⟨j, ⟨t, w⟩, ⟨-, hw1⟩, rfl⟩ := mem_iUnion.1 (not_not.1 hxT)
        obtain rfl := Subsingleton.elim j 0
        have hw : w ≠ 0 := fun h => hx ((T.mem_carrier_iff_snd_eq_zero _).2 h)
        have hU' := (hDU' t _).2 (pow_ne_zero p hw)
        rw [← hDσ' t w hw]
        refine .inr ⟨D.σ_mem _ hU', ?_⟩
        rw [D.τ_σ _ hU']
        exact T.apply_mem_closedTube_iff.2 ((hnorm w).2 (mem_ball_zero_iff.1 hw1).le)
  -- the tube of the core
  obtain ⟨L, S, hS⟩ := exists_tube_of_isLocalDiffeomorph (τ := fun x => D.inl (β x))
    (fun x => (hβd x).comp _ _ (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _))
    (fun t w => congrArg D.inl (Subtype.ext (T.periodic 0 t w)))
    fun s t w w' h => (T.injective (congrArg Subtype.val (D.inl_injective h))).2
  -- the projection
  classical
  have hKB : ∀ x ∈ K.carrier, x ∈ B := by
    intro x hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(t, 0), by rw [T.core, Subsingleton.elim j 0]⟩
  let P : M → D.Space := fun x =>
    if h : x ∈ K.carrier then D.inl ⟨x, hKB x h⟩ else D.inr (q x)
  have hP : ∀ x ∉ K.carrier, P x = D.inr (q x) := fun x hx => dif_neg hx
  have hPT : ∀ t w, P (T 0 (t, w)) = S 0 (t, w ^ p) := by
    intro t w
    rw [hS]
    rcases eq_or_ne w 0 with rfl | hw
    · rw [zero_pow hp.ne']
      exact dif_pos ((T.mem_carrier_iff_snd_eq_zero _).2 rfl)
    · rw [hP _ (hne t w hw)]
      exact (hglue t w hw).symm
  have hPd : ∀ x ∉ K.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P x := fun x hx => by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hqd x hx).comp _ _ (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _)) ?_
    filter_upwards [K.isClosed_carrier.isOpen_compl.mem_nhds hx] with y hy
    exact (hP y hy).symm
  have hinr : ∀ y, D.inr y ∉ L.carrier := by
    intro y hy
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hy
    rw [Subsingleton.elim j 0, ← S.core 0 t, hS] at ht
    exact (hDU' t 0).1 (D.inl_eq_inr_iff.1 ht).1 rfl
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, L, S, P, hcompact, ?_, ?_, hPT,
    hPd, fun x hx y hy => ?_, ?_, fun t w _ _ => hPT t w⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ K.carrier
    · obtain ⟨⟨t, w⟩, rfl⟩ := hKB x hx
      refine (tendsto_map'_iff.2 ?_).mono_left ((T.isOpenMap 0).nhds_le (t, w))
      rw [show P ∘ T 0 = fun x => S 0 (x.1, x.2 ^ p) from funext fun x => hPT x.1 x.2, hPT]
      exact ((S.continuous 0).comp (continuous_fst.prodMk (continuous_snd.pow p))).tendsto _
    · exact (hPd x hx).contMDiffAt.continuousAt
  · intro z
    obtain ⟨b | y, rfl⟩ := D.surjective_proj z
    · obtain ⟨⟨t, v⟩, rfl⟩ := hβ b
      obtain ⟨w, rfl⟩ := hroot v
      exact ⟨T 0 (t, w), (hPT t w).trans (hS _)⟩
    · obtain ⟨x, hx, rfl⟩ := hqs y
      exact ⟨x, hP x hx⟩
  · rw [hP x hx, hP y hy, D.inr_injective.eq_iff, hqe x hx y hy]
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hP x hx]
      exact hinr _
    · intro hz
      obtain ⟨b | y, rfl⟩ := D.surjective_proj z
      · obtain ⟨⟨t, v⟩, rfl⟩ := hβ b
        obtain ⟨w, rfl⟩ := hroot v
        refine ⟨T 0 (t, w), hne t w ?_, (hPT t w).trans (hS _)⟩
        rintro rfl
        refine hz (mem_iUnion.2 ⟨0, t, ?_⟩)
        rw [← S.core 0 t, hS, zero_pow hp.ne']
        rfl
      · obtain ⟨x, hx, rfl⟩ := hqs y
        exact ⟨x, hx, hP x hx⟩

/-- The orbit space of a simply connected manifold by a map that turns the discs of a tube about
its fixed knot is simply connected: a loop off the core lifts to a path with end points in one
disc, so it is homotopic to the image of a path in that disc. -/
theorem IsAxisQuotient.simplyConnectedSpace {N : Type} [TopologicalSpace N] [T2Space M]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [SimplyConnectedSpace M]
    {L : Link (𝓡 3) N 1} {T : Tube K} {S : Tube L} {g : M → M} {p : ℕ} {P : M → N}
    (h : IsAxisQuotient T S g p P) (hp : 0 < p) (hg : Continuous g) (hper : g^[p] = id)
    (hfree : ∀ x ∉ K.carrier, ∀ i, 0 < i → i < p → g^[i] x ≠ x)
    (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w))
    (hP : Continuous P) (hPs : Surjective P) (hPT : ∀ t w, P (T 0 (t, w)) = S 0 (t, w ^ p)) :
    SimplyConnectedSpace N := by
  have : NeZero p := ⟨hp.ne'⟩
  have : PathConnectedSpace N := hPs.pathConnectedSpace hP
  obtain ⟨act, π, hπ, hπP, hgen⟩ := h.exists_isQuotientCoveringMap hg hper hfree hrot
  -- loops off the core
  let τ : C(Circle × ℂ, N) :=
    ⟨fun x => S 0 (Complex.arg (x.1 : ℂ), x.2), S.isOpenEmbedding_apply_arg.continuous⟩
  have hτS : ∀ x, τ x ∈ L.carrierᶜ ↔ x.2 ≠ 0 := fun x => not_congr (S.mem_carrier_iff_snd_eq_zero _)
  have : PathConnectedSpace ↥L.carrierᶜ := by
    rw [← S.image_apply_arg_core]
    exact isPathConnected_iff_pathConnectedSpace.1
      (OpenTube.isPathConnected_compl_core S.isOpenEmbedding_apply_arg)
  have hmem : S 0 (0, 1) ∈ L.carrierᶜ := S.mem_complement 0 0 one_ne_zero
  have hsurj := CassonGordon.surjective_fundamentalGroup_inclusion (τ := τ) (S := L.carrierᶜ)
    S.isOpenEmbedding_apply_arg L.isClosed_carrier.isOpen_compl hτS
    (fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
      refine ⟨(Circle.exp t, 0), ?_⟩
      rw [Subsingleton.elim i 0, ← S.core 0 t]
      exact S.apply_arg_exp 0 t 0) (w := ⟨_, hmem⟩)
    ⟨(1, 1), by simp [τ]⟩
  -- the radii of the discs
  let ρ : ∀ u : ℂ, Path (T 0 (0, u)) (T 0 (0, 0)) := fun u =>
    { toFun := fun s => T 0 (0, (1 - (s : ℝ) : ℝ) * u)
      continuous_toFun := (T.continuous 0).comp (by fun_prop)
      source' := by simp
      target' := by simp }
  let r : Path (S 0 (0, 1)) (S 0 (0, 0)) :=
    { toFun := fun s => S 0 (0, ((1 - (s : ℝ) : ℝ) : ℂ) ^ p)
      continuous_toFun := (S.continuous 0).comp (by fun_prop)
      source' := by simp
      target' := by simp [hp.ne'] }
  have hone : Subsingleton (FundamentalGroup N (S 0 (0, 1))) := by
    refine subsingleton_of_forall_eq 1 fun a => ?_
    obtain ⟨b, rfl⟩ := hsurj a
    induction b using Path.Homotopic.Quotient.ind with | mk l => ?_
    let e : K.complement := ⟨T 0 (0, 1), T.mem_complement 0 0 one_ne_zero⟩
    have he : P e = S 0 (0, 1) := by rw [hPT, one_pow]
    let l' : C(unitInterval, L.complement) := ⟨fun s => l s, l.continuous⟩
    have he' : l' 0 = π e := Subtype.ext (by rw [hπP, he]; exact congrArg Subtype.val l.source)
    let Γ := hπ.isCoveringMap.liftPath l' e he'
    have hΓ : ∀ s, P (Γ s) = l s := fun s => by
      rw [← hπP]
      exact congrArg Subtype.val (congrFun (hπ.isCoveringMap.liftPath_lifts l' e he') s)
    obtain ⟨i, hi⟩ := (h.apply_eq_iff e e.2 (Γ 1) (Γ 1).2).1 (by
      rw [hΓ, he]
      exact congrArg Subtype.val l.target.symm)
    set u : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) ^ i
    have hu : u ^ p = 1 := by
      rw [pow_right_comm, (Complex.isPrimitiveRoot_exp p hp.ne').pow_eq_one, one_pow]
    have hΓ1 : (Γ 1 : M) = T 0 (0, u) := by
      rw [← hi, T.iterate_apply_of_turning hrot, mul_one]
    let Γ' : Path (T 0 (0, 1)) (T 0 (0, u)) :=
      { toFun := fun s => Γ s
        continuous_toFun := continuous_subtype_val.comp Γ.continuous
        source' := congrArg Subtype.val (hπ.isCoveringMap.liftPath_zero l' e he')
        target' := hΓ1 }
    have hhom := (SimplyConnectedSpace.paths_homotopic Γ' ((ρ 1).trans (ρ u).symm)).map ⟨P, hP⟩
    have hu' : S 0 (0, 1) = P (T 0 (0, u)) := by rw [hPT, hu]
    have h1 := hhom.pathCast he.symm hu'
    have h2 : ((((ρ 1).trans (ρ u).symm).map hP).cast he.symm hu') = r.trans r.symm := by
      ext s
      simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs <;> simp [ρ, r, hPT, mul_pow, hu]
    rw [h2] at h1
    have h3 : (Γ'.map hP).cast he.symm hu' = Path.map l continuous_subtype_val :=
      Path.ext (funext hΓ)
    exact Path.Homotopic.Quotient.eq.2 ((h3 ▸ h1).trans
      (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm r⟩))
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  have : Subsingleton (FundamentalGroup N x) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x (S 0 (0, 1)))).toEquiv.subsingleton
  exact Path.Homotopic.Quotient.eq.1
    (Subsingleton.elim (α := FundamentalGroup N x) (Path.Homotopic.Quotient.mk γ) _)

/-- The projection to an axis quotient carries the parallel of the tube to the parallel. -/
theorem IsAxisQuotient.parallelClass_eq_one {N : Type*} [TopologicalSpace N] [T2Space M]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {L : Link (𝓡 3) N 1} {T : Tube K}
    {S : Tube L} {g : M → M} {p : ℕ} {P : M → N} (h : IsAxisQuotient T S g p P)
    (hT : T.parallelClass 0 = 1) : S.parallelClass 0 = 1 := by
  let π : K.complement → L.complement :=
    fun x => ⟨P x, (h.image_compl ▸ mem_image_of_mem P x.2 : P x ∈ L.carrierᶜ)⟩
  have hπ : Continuous π := continuous_induced_rng.2 (continuous_iff_continuousAt.2
    fun x : K.complement => (h.isLocalDiffeomorphAt x x.2).contMDiffAt.continuousAt.comp
      continuousAt_subtype_val)
  have hone : ∀ t, P (T 0 (t, 1)) = S 0 (t, 1) := fun t => by
    rw [h.apply_tube t 1 one_ne_zero norm_one.le, one_pow]
  have hbase : S.basePoint 0 = π (T.basePoint 0) := Subtype.ext (hone 0).symm
  have h1 : (T.torusLoop 0 0 1).Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1 hT
  have h2 := (h1.map ⟨π, hπ⟩).pathCast hbase hbase
  have h3 : ((T.torusLoop 0 0 1).map hπ).cast hbase hbase = S.torusLoop 0 0 1 := by
    refine Path.ext (funext fun s => Subtype.ext ?_)
    show P (T 0 _) = S 0 _
    simp [hone]
  have h4 : ((Path.refl (T.basePoint 0)).map hπ).cast hbase hbase = Path.refl (S.basePoint 0) :=
    Path.ext (funext fun _ => hbase.symm)
  exact Path.Homotopic.Quotient.eq.2 (h3 ▸ h4 ▸ h2)

/-- An axis quotient followed by a diffeomorphism that carries the tube of its core to another
tube is an axis quotient. -/
theorem IsAxisQuotient.comp_diffeomorph {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
    {L : Link (𝓡 3) N 1} {L' : Link (𝓡 3) N' 1} {T : Tube K} {S : Tube L} {S' : Tube L'}
    {g : M → M} {p : ℕ} {P : M → N} (h : IsAxisQuotient T S g p P) (F : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N')
    (hF : ∀ t w, ‖w‖ ≤ 1 → F (S 0 (t, w)) = S' 0 (t, w)) : IsAxisQuotient T S' g p (F ∘ P) where
  isLocalDiffeomorphAt x hx :=
    (h.isLocalDiffeomorphAt x hx).comp _ _ (F.isLocalDiffeomorph _)
  apply_eq_iff x hx y hy := F.injective.eq_iff.trans (h.apply_eq_iff x hx y hy)
  image_compl := by
    have hL : F '' L.carrier = L'.carrier := by
      ext y
      simp only [Link.carrier, mem_image, mem_iUnion, mem_range]
      constructor
      · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
        refine ⟨i, t, ?_⟩
        rw [Subsingleton.elim i 0, ← S.core, ← S'.core, hF t 0 (by simp)]
      · rintro ⟨i, t, rfl⟩
        refine ⟨_, ⟨i, t, rfl⟩, ?_⟩
        rw [Subsingleton.elim i 0, ← S.core, ← S'.core, hF t 0 (by simp)]
    rw [image_comp, h.image_compl, image_compl_eq (show Bijective F from F.bijective), hL]
  apply_tube t w hw hw1 := by
    rw [comp_apply, h.apply_tube t w hw hw1]
    exact hF t _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg w) hw1)

end Knot
