/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.FaceProduct
import Canon.Lemmas.KTheory.FHT.Charts
import Canon.Lemmas.KTheory.FHT.PushforwardExists
import Canon.Lemmas.FurtherProofs.PushForward.RepUnits
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Open embeddings of representations

Let a simply connected compact group act on two spaces whose classes of functions are free of rank
one over the representation ring.  The extension by zero along an equivariant open embedding takes
a generator to a generator, up to sign: a squeeze of the target into a small ball factors through
the embedding and is isotopic to the identity, and the units of the representation ring are `1` and
`-1`.

## Main definitions

* `KTheory.orbitNorm`: the largest length on an orbit.

## Main results

* `KTheory.exists_scalarPush_eq`: the generators.
-/

open Topology Set Module
open KTheory.CompactOperatorBundle LieAlgebra.IsKilling KTheory.ConjugationTwisting

noncomputable section

namespace KTheory

section orbit

variable {G V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace V]
  [T2Space V] [AddCommGroup V] [Module ℝ V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [FiniteDimensional ℝ V] [MulAction G V] [ContinuousSMul G V]

variable (G) in
/-- The largest length on the orbit of a vector. -/
def orbitNorm (v : V) : ℝ :=
  ⨆ g : G, ‖toEuclidean (g • v)‖

/-- The largest length is continuous. -/
theorem continuous_orbitNorm : Continuous (orbitNorm G : V → ℝ) := by
  refine (isCompact_univ.continuous_sSup (f := fun (v : V) (g : G) => ‖toEuclidean (g • v)‖)
    (toEuclidean.continuous.comp (continuous_snd.smul continuous_fst)).norm).congr fun v => ?_
  rw [image_univ]
  rfl

omit [CompactSpace G] [TopologicalSpace G] [ContinuousSMul G V] in
/-- It is invariant. -/
theorem orbitNorm_smul (g : G) (v : V) : orbitNorm G (g • v) = orbitNorm G v := by
  simp only [orbitNorm, smul_smul]
  exact (Equiv.mulRight g).iSup_comp (g := fun h : G => ‖toEuclidean (h • v)‖)

/-- It bounds the length of the vector. -/
theorem norm_le_orbitNorm (v : V) : ‖toEuclidean v‖ ≤ orbitNorm G v := by
  have h := le_ciSup (f := fun g : G => ‖toEuclidean (g • v)‖) (isCompact_range
    (toEuclidean.continuous.comp (continuous_id.smul continuous_const)).norm).bddAbove 1
  rwa [one_smul] at h

omit [CompactSpace G] [TopologicalSpace G] [ContinuousSMul G V] in
/-- It is homogeneous. -/
theorem orbitNorm_real_smul (hlin : ∀ (g : G) (c : ℝ) (v : V), g • c • v = c • g • v) {c : ℝ}
    (hc : 0 ≤ c) (v : V) : orbitNorm G (c • v) = c * orbitNorm G v := by
  simp only [orbitNorm, hlin, map_smul, norm_smul, Real.norm_of_nonneg hc]
  exact (Real.mul_iSup_of_nonneg hc _).symm

/-- The vectors of small orbits are near the origin. -/
theorem exists_orbitNorm_lt_imp_mem {U : Set V} (hU : U ∈ 𝓝 (0 : V)) :
    ∃ δ, 0 < δ ∧ ∀ v, orbitNorm G v < δ → v ∈ U := by
  have h : toEuclidean.symm ⁻¹' U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin (finrank ℝ V))) :=
    toEuclidean.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨δ, hδ, fun v hv => ?_⟩
  have h1 := hball (mem_ball_zero_iff.2 ((norm_le_orbitNorm v).trans_lt hv))
  rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] at h1

/-- **A squeeze into a small ball is isotopic to the identity** through equivariant injective
maps. -/
theorem exists_isotopy_orbitNorm_lt (hlin : ∀ (g : G) (c : ℝ) (v : V), g • c • v = c • g • v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ j : ℝ → V → V, (Continuous fun q : V × ℝ => j q.2 q.1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (j t)) ∧ (∀ t (g : G) v, j t (g • v) = g • j t v) ∧
      (∀ v, j 0 v = v) ∧ (∀ t, j t 0 = 0) ∧ ∀ v, orbitNorm G (j 1 v) < δ := by
  have hN : ∀ v : V, 0 ≤ orbitNorm G v := fun v => (norm_nonneg _).trans (norm_le_orbitNorm v)
  have hN1 : ∀ v : V, 0 < 1 + orbitNorm G v := fun v => by linarith [hN v]
  let c : ℝ → ℝ → ℝ := fun t r => 1 - t + t * (δ / (1 + r))
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, 0 ≤ r → 0 < c t r := fun t ht r hr => by
    rcases ht.2.eq_or_lt with rfl | hlt
    · simp only [c, sub_self, zero_add, one_mul]
      positivity
    · have : 0 ≤ t * (δ / (1 + r)) := mul_nonneg ht.1 (by positivity)
      simp only [c]
      linarith
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun r => c t r * r) (Ici 0) :=
    fun t ht a ha b hb hab => by
      simp only [mem_Ici] at ha hb
      have h2 : δ / (1 + a) * a < δ / (1 + b) * b := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      simp only [c, add_mul, mul_assoc]
      rcases ht.2.eq_or_lt with rfl | hlt
      · simpa using h2
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab (by linarith))
          (mul_le_mul_of_nonneg_left h2.le ht.1)
  refine ⟨fun t v => c t (orbitNorm G v) • v, ?_, fun t ht v w h => ?_, fun t g v => ?_,
    fun v => by simp [c], fun t => smul_zero _, fun v => ?_⟩
  · have h1 : Continuous fun q : V × ℝ => orbitNorm G q.1 :=
      continuous_orbitNorm.comp continuous_fst
    exact ((continuous_const.sub continuous_snd).add (continuous_snd.mul
      (continuous_const.div (continuous_const.add h1) fun q => (hN1 q.1).ne'))).smul continuous_fst
  · have h1 := congrArg (orbitNorm G) h
    simp only [orbitNorm_real_smul hlin (hc t ht _ (hN _)).le] at h1
    have h2 := (hmono t ht).injOn (hN v) (hN w) h1
    simp only [h2] at h
    exact smul_right_injective V (hc t ht _ (hN w)).ne' h
  · simp only [orbitNorm_smul, hlin]
  · rw [orbitNorm_real_smul hlin (hc 1 (right_mem_Icc.2 zero_le_one) _ (hN v)).le]
    simp only [c, sub_self, zero_add, one_mul]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (hN1 v)]
    nlinarith

end orbit

section push

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Maps of algebras are linear over the representation ring. -/
theorem map_repAct {R S : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
    {σ : G →* (R →ₐ[ℂ] R)} {σ' : G →* (S →ₐ[ℂ] S)} (q : R →ₐ[ℂ] S)
    (hq : ∀ g r, q (σ g r) = σ' g (q r)) (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)))
    (z : equivariantK0 σ) :
    equivariantK0.map q hq (repAct r z) = repAct r (equivariantK0.map q hq z) := by
  have hp : IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ)) σ σ' (Algebra.ofId ℂ S) q :=
    ⟨fun a b => Algebra.commutes a (q b), fun g a => ((σ' g).commutes a).symm, hq⟩
  have hp' : IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ)) σ σ' (q.comp (Algebra.ofId ℂ R))
      (q.comp (AlgHom.id ℂ R)) := by
    rwa [AlgHom.comp_id, Subsingleton.elim (q.comp (Algebra.ofId ℂ R)) (Algebra.ofId ℂ S)]
  exact (map_k0Product _ q hq hp' r z).trans ((k0Product_congr (Subsingleton.elim _ _)
    (AlgHom.comp_id q) hp' hp r z).trans
      (k0Product_map_right (isCommutingPair_numbers σ') hp q hq (fun _ => rfl) r z).symm)

variable {V V' : Type*} [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace V'] [T2Space V'] [MulAction G V'] [ContinuousSMul G V']

/-- The extension by zero is linear over the representation ring. -/
theorem scalarPush_repAct (J : EquivariantMap G V V') (hJ : IsOpenEmbedding J.1)
    (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (u : ScalarK G V) :
    scalarPush J hJ (repAct r u) = repAct r (scalarPush J hJ u) :=
  map_repAct _ _ r u

/-- The extension by zero keeps the twisted classes. -/
theorem scalarPush_mem_twistedK (J : EquivariantMap G V V') (hJ : IsOpenEmbedding J.1)
    {u : ScalarK G V} (hu : u ∈ (trivialTwisting G V ℂ).twistedK) :
    scalarPush J hJ u ∈ (trivialTwisting G V' ℂ).twistedK :=
  (isBundleMap_scalar J).push_mem_twistedK hJ hu

/-- The extension by zero along isotopic embeddings. -/
theorem scalarPush_eq_of_isotopy {j : ℝ → V → V'} (hj : ∀ t (g : G) v, j t (g • v) = g • j t v)
    (hjt : ∀ t : Icc (0 : ℝ) 1, IsOpenEmbedding (j t))
    (hJ : IsOpenEmbedding fun q : V × Icc (0 : ℝ) 1 => (j q.2 q.1, q.2)) {u : ScalarK G V}
    (hu : u ∈ (trivialTwisting G V ℂ).twistedK) (s t : Icc (0 : ℝ) 1) :
    scalarPush ⟨⟨j s, (hjt s).continuous⟩, hj s⟩ (hjt s) u =
      scalarPush ⟨⟨j t, (hjt t).continuous⟩, hj t⟩ (hjt t) u :=
  IsBundleMap.push_eq_of_isotopy (fun t : Icc (0 : ℝ) 1 =>
      isBundleMap_scalar (⟨⟨j t, (hjt t).continuous⟩, hj t⟩ : EquivariantMap G V V')) hjt
    ((continuous_fst.comp (hJ.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      continuous_snd))).prodMk (continuous_snd.comp continuous_fst)) hJ hu s t

/-- The extension by zero along the identity. -/
theorem scalarPush_id {J : EquivariantMap G V' V'} (hJ : IsOpenEmbedding J.1) (h : ∀ v, J.1 v = v)
    (u : ScalarK G V') : scalarPush J hJ u = u :=
  ((isBundleMap_scalar J).push_congr hJ
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ IsOpenEmbedding.id
    (fun r => Prod.ext (h r.1) rfl) u).trans (push_id _ u)

/-- The extension by zero along a composite. -/
theorem scalarPush_scalarPush {V'' : Type*} [TopologicalSpace V''] [T2Space V''] [MulAction G V'']
    [ContinuousSMul G V''] {J : EquivariantMap G V V'} (hJ : IsOpenEmbedding J.1)
    {J' : EquivariantMap G V' V''} (hJ' : IsOpenEmbedding J'.1) {J'' : EquivariantMap G V V''}
    (hJ'' : IsOpenEmbedding J''.1) (h : ∀ v, J''.1 v = J'.1 (J.1 v)) (u : ScalarK G V) :
    scalarPush J' hJ' (scalarPush J hJ u) = scalarPush J'' hJ'' u :=
  ((isBundleMap_scalar J').push_push hJ' (isBundleMap_scalar J) hJ u).trans
    (((isBundleMap_scalar J').comp (isBundleMap_scalar J)).push_congr (hJ'.comp hJ)
      (isBundleMap_scalar J'') hJ'' (fun r => Prod.ext (h r.1).symm rfl) u)

/-- **A small squeeze keeps the classes** of functions on a representation. -/
theorem exists_squeeze [AddCommGroup V'] [Module ℝ V'] [IsTopologicalAddGroup V']
    [ContinuousSMul ℝ V'] [FiniteDimensional ℝ V']
    (hlin : ∀ (g : G) (c : ℝ) (v : V'), g • c • v = c • g • v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : EquivariantMap G V' V') (hs : IsOpenEmbedding s.1), s.1 0 = 0 ∧
      (∀ v, orbitNorm G (s.1 v) < δ) ∧
      ∀ u ∈ (trivialTwisting G V' ℂ).twistedK, scalarPush s hs u = u := by
  obtain ⟨j, hjc, hji, hjg, hj0, hj, hj1⟩ := exists_isotopy_orbitNorm_lt hlin hδ
  have hV' : HasModel V' (EuclideanSpace ℝ (Fin (finrank ℝ V'))) :=
    HasModel.of_homeomorph toEuclidean.toHomeomorph
  obtain ⟨hjo, hjt⟩ := isOpenEmbedding_family hV' hV' rfl j hjc hji
  exact ⟨⟨⟨j 1, (hjt ⟨1, right_mem_Icc.2 zero_le_one⟩).continuous⟩, hjg 1⟩,
    hjt ⟨1, right_mem_Icc.2 zero_le_one⟩, hj 1, hj1, fun u hu =>
      (scalarPush_eq_of_isotopy hjg hjt hjo hu ⟨1, right_mem_Icc.2 zero_le_one⟩
        ⟨0, left_mem_Icc.2 zero_le_one⟩).trans (scalarPush_id _ hj0 u)⟩

/-- **An open embedding of a representation in another takes a generator to a generator**, up to
sign, if the units of the representation ring are `1` and `-1`. -/
theorem exists_scalarPush_eq_of_units [T2Space V] [AddCommGroup V] [AddCommGroup V'] [Module ℝ V']
    [IsTopologicalAddGroup V'] [ContinuousSMul ℝ V'] [FiniteDimensional ℝ V']
    (hG : ∀ r r' : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)), repAct r r' = repOne G →
      r = repOne G ∨ r = -repOne G)
    (hlin : ∀ (g : G) (c : ℝ) (v : V'), g • c • v = c • g • v)
    {u : ScalarK G V} {u' : ScalarK G V'} (hu' : u' ∈ (trivialTwisting G V' ℂ).twistedK)
    (hu₀ : u ∈ (trivialTwisting G V ℂ).twistedK)
    (hu : ∀ z ∈ (trivialTwisting G V ℂ).twistedK, ∃ r, z = repAct r u)
    (hu'₁ : ∀ z ∈ (trivialTwisting G V' ℂ).twistedK, ∃ r, z = repAct r u')
    (hu'₂ : ∀ r, repAct r u' = 0 → r = 0) (J : EquivariantMap G V V') (hJ : IsOpenEmbedding J.1)
    (h0 : J.1 0 = 0) : ∃ ε : ℤˣ, scalarPush J hJ u = (ε : ℤ) • u' := by
  obtain ⟨δ, hδ, hball⟩ := exists_orbitNorm_lt_imp_mem (G := G)
    (hJ.isOpen_range.mem_nhds ⟨0, h0⟩)
  obtain ⟨s, hs, -, hsδ, hsu⟩ := exists_squeeze hlin hδ
  -- the squeeze factors through the embedding
  choose J' hJ' using fun v => hball _ (hsδ v)
  have hcomp : IsOpenEmbedding (J.1 ∘ J') := by rwa [show J.1 ∘ J' = s.1 from funext hJ']
  have hJ'o : IsOpenEmbedding J' := IsOpenEmbedding.of_comp J' hJ hcomp
  let K : EquivariantMap G V' V := ⟨⟨J', hJ'o.continuous⟩, fun g v => hJ.injective
    ((hJ' (g • v)).trans ((s.2 g v).trans ((congrArg (g • ·) (hJ' v).symm).trans
      (J.2 g (J' v)).symm)))⟩
  have hK : scalarPush J hJ (scalarPush K hJ'o u') = u' :=
    (scalarPush_scalarPush hJ'o hJ hs (fun v => (hJ' v).symm) u').trans (hsu u' hu')
  obtain ⟨r', hr'⟩ := hu _ (scalarPush_mem_twistedK K hJ'o hu')
  obtain ⟨r, hr⟩ := hu'₁ _ (scalarPush_mem_twistedK J hJ hu₀)
  have h2 : repAct (repAct r' r) u' = u' :=
    (repAct_repAct r' r u').symm.trans ((congrArg (repAct r') hr.symm).trans
      ((scalarPush_repAct J hJ r' u).symm.trans ((congrArg (scalarPush J hJ) hr'.symm).trans hK)))
  have h1 : repAct r' r = repOne G := sub_eq_zero.1 (hu'₂ _
    ((DFunLike.congr_fun (map_sub repAct (repAct r' r) (repOne G)) u').trans
      (sub_eq_zero.2 (h2.trans (repAct_repOne u').symm))))
  have h3 : ∀ ε : ℤˣ, r = (ε : ℤ) • repOne G → scalarPush J hJ u = (ε : ℤ) • u' := fun ε h =>
    hr.trans ((congrArg (fun r => repAct r u') h).trans
      ((DFunLike.congr_fun (map_zsmul repAct (ε : ℤ) (repOne G)) u').trans
        (congrArg ((ε : ℤ) • ·) (repAct_repOne u'))))
  rcases hG _ _ h1 with h | h
  · exact ⟨1, h3 1 (by rw [← h1, h, repAct_repOne, Units.val_one, one_smul])⟩
  · refine ⟨-1, h3 (-1) ?_⟩
    rw [← h1, h, map_neg, AddMonoidHom.neg_apply, repAct_repOne]
    simp

end push

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- **An open embedding of a representation in another takes a generator to a generator**, up to
sign.  The hypotheses on the classes hold for Thom classes by the Thom isomorphism. -/
theorem exists_scalarPush_eq (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {V V' : Type} [TopologicalSpace V] [T2Space V] [AddCommGroup V] [MulAction G V]
    [ContinuousSMul G V] [TopologicalSpace V'] [T2Space V'] [AddCommGroup V'] [Module ℝ V']
    [IsTopologicalAddGroup V'] [ContinuousSMul ℝ V'] [FiniteDimensional ℝ V'] [MulAction G V']
    [ContinuousSMul G V'] (hlin : ∀ (g : G) (c : ℝ) (v : V'), g • c • v = c • g • v)
    {u : ScalarK G V} {u' : ScalarK G V'} (hu' : u' ∈ (trivialTwisting G V' ℂ).twistedK)
    (hu₀ : u ∈ (trivialTwisting G V ℂ).twistedK)
    (hu : ∀ z ∈ (trivialTwisting G V ℂ).twistedK, ∃ r, z = repAct r u)
    (hu'₁ : ∀ z ∈ (trivialTwisting G V' ℂ).twistedK, ∃ r, z = repAct r u')
    (hu'₂ : ∀ r, repAct r u' = 0 → r = 0) (J : EquivariantMap G V V') (hJ : IsOpenEmbedding J.1)
    (h0 : J.1 0 = 0) : ∃ ε : ℤˣ, scalarPush J hJ u = (ε : ℤ) • u' :=
  exists_scalarPush_eq_of_units (fun _ _ => eq_repOne_or_neg hG) hlin hu' hu₀ hu hu'₁ hu'₂ J hJ h0

end KTheory
