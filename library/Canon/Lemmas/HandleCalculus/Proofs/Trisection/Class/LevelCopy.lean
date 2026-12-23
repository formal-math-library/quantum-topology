/-
Copies of levels and functions on them.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Invariant
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Tubed
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Level

/-!
# Copies of levels

The level of a cut in a closed oriented four-manifold is the image of an embedded three-manifold.
Smooth maps into the level are smooth into every copy, so functions on a copy extend to the
manifold, constant along the orbits near the level.

## Main results

* `HandleCalculus.Trisect.exists_isLevelCopy`: copies exist.
* `HandleCalculus.Trisect.IsLevelCopy.contMDiffOn_invFun`: maps into the level.
* `HandleCalculus.Trisect.IsLevelCopy.exists_extension`: families of functions extend.
* `HandleCalculus.Trisect.IsLevelCopy.linearIndependent_extension`: regular levels are transverse.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A cut with no tubes is a regular node. -/
theorem isRegular_node_of_isFlowCut (hh : IsFlowCut X h) :
    (⟨h, 0, fun i => i.elim0⟩ : Node M).IsRegular where
  contMDiff_cut := hh.contMDiff
  mfderiv_ne_zero x hx e := by
    have := hh.pos x hx
    rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) h x = 0 from e] at this
    simp at this
  isTubeSystem := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩

/-- The level of a cut has copies. -/
theorem exists_isLevelCopy [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 4) M)
    (hh : IsFlowCut X h) :
    ∃ (N : ClosedOrientedManifold 3) (κ : N.carrier → M), IsLevelCopy κ h :=
  let ⟨N, κ, hκ⟩ := HandleCalculus.exists_isLevelCopy (isRegular_node_of_isFlowCut hh) o
  ⟨N, κ, hκ.1, hκ.2.1.injective, hκ.2.2.2.1, hκ.2.2.1⟩

variable {N : ClosedOrientedManifold 3} {κ : N.carrier → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The points of a copy lie in the level. -/
theorem IsLevelCopy.apply_eq_zero (hκ : IsLevelCopy κ h) (q : N.carrier) : h (κ q) = 0 :=
  (hκ.range_eq ▸ mem_range_self q : κ q ∈ {x | h x = 0})

omit [IsManifold (𝓡 4) ∞ M] in
/-- Every point of the level is one of the copy. -/
theorem IsLevelCopy.apply_invFun [Nonempty N.carrier] (hκ : IsLevelCopy κ h) {x : M}
    (hx : h x = 0) : κ (invFun κ x) = x :=
  invFun_eq (hκ.range_eq.symm ▸ hx : x ∈ range κ)

omit [IsManifold (𝓡 4) ∞ M] in
/-- A point of a copy is found again. -/
theorem IsLevelCopy.invFun_apply [Nonempty N.carrier] (hκ : IsLevelCopy κ h) (q : N.carrier) :
    invFun κ (κ q) = q :=
  leftInverse_invFun hκ.injective q

/-- Smooth maps into the level are smooth into a copy. -/
theorem IsLevelCopy.contMDiffOn_invFun [Nonempty N.carrier] (hκ : IsLevelCopy κ h)
    (hh : IsFlowCut X h) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {f : P → M} {s : Set P} (hf : ContMDiffOn J (𝓡 4) ∞ f s)
    (hmem : MapsTo f s {x | h x = 0}) : ContMDiffOn J (𝓡 3) ∞ (invFun κ ∘ f) s := by
  have hr := isRegularZeroSet_cut (isRegular_node_of_isFlowCut hh)
  let _ := hr.chartedSpace
  have := hr.isManifold
  let G : N.carrier → Manifold.zeroSet (fun _ : Fin 1 => h) :=
    fun q => ⟨κ q, fun _ => hκ.apply_eq_zero q⟩
  have hG : ContMDiff (𝓡 3) (𝓡 3) ∞ G :=
    contMDiffOn_univ.1 (hr.contMDiffOn_of_comp_val hκ.contMDiff.contMDiffOn)
  have hbij : ∀ q, Bijective (mfderiv (𝓡 3) (𝓡 3) G q) := fun q => by
    have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) G q) := fun a b e => by
      refine hκ.mfderiv_injective q ?_
      have hc := mfderiv_comp q (hr.contMDiff_val.mdifferentiableAt (by simp) (x := G q))
        (hG.mdifferentiableAt (by simp))
      rw [show (Subtype.val ∘ G) = κ from rfl] at hc
      rw [hc]
      exact congrArg (mfderiv (𝓡 3) (𝓡 4) Subtype.val (G q)) e
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) G q
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ G := fun q =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hG z) (hbij q)
  let D := hloc.diffeomorphOfBijective ⟨fun a b e => hκ.injective (congrArg Subtype.val e),
    fun x => ⟨invFun κ x.1, Subtype.ext (hκ.apply_invFun (x.2 0))⟩⟩
  have h₀ : ContMDiffOn J (𝓡 3) ∞ (fun p => D (invFun κ (f p))) s :=
    hr.contMDiffOn_of_comp_val (hf.congr fun p hp => hκ.apply_invFun (hmem hp))
  exact (D.symm.contMDiff.comp_contMDiffOn h₀).congr fun p _ => (D.symm_apply_apply _).symm

variable [T2Space M] [CompactSpace M]

/-- A family of functions on a copy extends to one on the manifold. -/
theorem IsLevelCopy.exists_extension [Nonempty N.carrier] (hκ : IsLevelCopy κ h)
    (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {u : ℝ → N.carrier → ℝ}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × N.carrier => u q.1 q.2) :
    ∃ ν : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => ν q.1 q.2) ∧
      ∀ t q, ν t (κ q) = u t q := by
  have hlev : {x | h x = 0} ⊆ IsFlowCut.crossed φ h := fun x hx => ⟨0, by rwa [hφ.map_zero]⟩
  have hC : IsCompact {x | h x = 0} :=
    (isClosed_eq hh.contMDiff.continuous continuous_const).isCompact
  obtain ⟨K, hK, hCK, hKD⟩ := exists_compact_between hC (isOpen_crossed hh hφ) hlev
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
    (n := (⊤ : ℕ∞)) (isOpen_interior (s := K)).isClosed_compl hC.isClosed
    (disjoint_left.2 fun y hy hyC => hy (hCK hyC))
  refine ⟨fun t x => ρ x * u t (invFun κ (crossPoint φ h x)),
    contMDiff_of_tsupport fun y hy => ?_, fun t q => ?_⟩
  · have hyK : y.2 ∈ K := by
      refine closure_minimal (fun (z : ℝ × M) (hz : ρ z.2 ≠ 0) => show z.2 ∈ K from ?_)
        (hK.isClosed.preimage continuous_snd) (tsupport_mul_subset_left hy)
      by_contra hzK
      exact hz ((eventually_nhdsSet_iff_forall.1 hρ0 z.2
        fun hzi => hzK (interior_subset hzi)).self_of_nhds)
    have hr : ContMDiffAt (𝓡 4) (𝓡 3) ∞ (invFun κ ∘ crossPoint φ h) y.2 :=
      (hκ.contMDiffOn_invFun hh (fun z hz => (contMDiffAt_crossPoint hh hφ hz).contMDiffWithinAt)
        fun z hz => apply_crossPoint hz).contMDiffAt
          ((isOpen_crossed hh hφ).mem_nhds (hKD hyK))
    exact (ρ.contMDiff.comp contMDiff_snd).contMDiffAt.mul
      ((hu _).comp y (contMDiffAt_fst.prodMk (hr.comp y contMDiffAt_snd)))
  · have h0 := hκ.apply_eq_zero q
    show ρ (κ q) * u t (invFun κ (crossPoint φ h (κ q))) = u t q
    rw [(eventually_nhdsSet_iff_forall.1 hρ1 (κ q) h0).self_of_nhds, one_mul,
      (crossPoint_eq_of_flow_eq hh hφ (hφ.map_zero (κ q)) h0).2, hκ.invFun_apply]

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] in
/-- An extension of a function with a regular level cuts the level transversely there. -/
theorem IsLevelCopy.linearIndependent_extension (hκ : IsLevelCopy κ h) (hh : IsFlowCut X h)
    {ν : M → ℝ} (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν) {u : N.carrier → ℝ}
    (he : ∀ q, ν (κ q) = u q) (hreg : ∀ q, u q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u q ≠ 0)
    {x : M} (hx : h x = 0) (hνx : ν x = 0) :
    LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) h x, differential (𝓡 4) 𝓘(ℝ, ℝ) ν x] := by
  obtain ⟨q, rfl⟩ : x ∈ range κ := hκ.range_eq.symm ▸ hx
  have hd := hκ.contMDiff.mdifferentiableAt (by simp) (x := q)
  have hc : ∀ {w : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w → ∀ a,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (w ∘ κ) q a =
        differential (𝓡 4) 𝓘(ℝ, ℝ) w (κ q) (mfderiv (𝓡 3) (𝓡 4) κ q a) := fun {w} hw a => by
    rw [mfderiv_comp q (hw.mdifferentiableAt (by simp)) hd]
    rfl
  have h1 : ∀ a, differential (𝓡 4) 𝓘(ℝ, ℝ) h (κ q) (mfderiv (𝓡 3) (𝓡 4) κ q a) = 0 :=
    fun a => by
      rw [← hc hh.contMDiff, show h ∘ κ = fun _ => (0 : ℝ) from funext hκ.apply_eq_zero,
        mfderiv_const]
      rfl
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have ht : t = 0 := by
    by_contra ht
    refine hreg q (by rw [← he]; exact hνx) (ContinuousLinearMap.ext fun a => ?_)
    have h2 := DFunLike.congr_fun hst (mfderiv (𝓡 3) (𝓡 4) κ q a)
    change s * differential (𝓡 4) 𝓘(ℝ, ℝ) h (κ q) _ +
      t * differential (𝓡 4) 𝓘(ℝ, ℝ) ν (κ q) _ = 0 at h2
    rw [h1, mul_zero, zero_add] at h2
    rw [show u = ν ∘ κ from (funext he).symm, hc hν]
    exact (mul_eq_zero.1 h2).resolve_left ht
  have hp := DFunLike.congr_fun hst (X (κ q))
  rw [ht, zero_smul, add_zero] at hp
  change s * differential (𝓡 4) 𝓘(ℝ, ℝ) h (κ q) (X (κ q)) = 0 at hp
  exact ⟨(mul_eq_zero.1 hp).resolve_right (hh.pos _ hx).ne', ht⟩

end HandleCalculus.Trisect

end
