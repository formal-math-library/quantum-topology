/-
The holonomy and the two-form of connections through a faithful unitary representation.
-/
import Canon.Geometry.Manifold.LoopGroup
import Canon.Lemmas.Geometry.Manifold.LoopGroup.HolonomyForms

/-!
# The holonomy and the two-form on connections

Through a faithful unitary representation with an invariant extension of the inner product the
holonomy of a connection is the transport and the two-form on connections is the pullback of the
two-form of the representation. So the holonomy is smooth, the two-form is smooth with minus the
pullback of the Cartan three-form as differential, and its contraction with a gauge direction is
the pairing and the pullback of `θ + θ̄`.

## Main results

* `LieGroup.rep_loopHolonomy`: the holonomy is the transport in every representation.
* `LieGroup.exists_loopRepresentation`: the representation with both identifications.
* `LieGroup.loopPairing_eq_connPairing`: the pairing in the representation.
* `LieGroup.contMDiff_loopHolonomy`: smoothness of the holonomy.
* `LieGroup.isSmoothForm_loopConnectionForm`, `LieGroup.extDeriv_loopConnectionForm`: the form.
-/

open Set Function SobolevCircle LoopGauge Filter QuasiHamiltonian
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

set_option maxSynthPendingDepth 3

namespace LieGroup

open ChartCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- The pullback of a form along a continuous linear map, on two vectors. -/
theorem pullback_continuousLinearMap_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (K : X →L[ℝ] Y) (θ : Y → Y [⋀^Fin 2]→L[ℝ] ℝ)
    (a u w : X) :
    Manifold.pullback 𝓘(ℝ, X) 𝓘(ℝ, Y) (M := X) (N := Y) K θ a ![u, w] =
      θ (K a) ![K u, K w] := by
  refine (Manifold.pullback_apply _ _ _ _).trans (congrArg (θ (K a)) (funext fun i => ?_))
  rw [mfderiv_eq_fderiv, K.fderiv]
  fin_cases i <;> rfl

/-- **The holonomy in a representation** is the transport. -/
theorem rep_loopHolonomy {n : ℕ} {ι : G →* Matrix (Fin n) (Fin n) ℂ}
    {𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} {e : E ≃L[ℝ] 𝔤} (hι : Continuous ι)
    (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    (he : ∀ v, (e v : Matrix (Fin n) (Fin n) ℂ) = repDeriv (E := E) ι v)
    (a : LoopConnection E s) (t : ℝ) : ι (loopHolonomy a t) =
      transport (1 : ℝ) hs.out (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) a)) t := by
  let K : LoopConnection E s →L[ℝ] Vec 𝔤 (s - 1) := Vec.map (e : E →L[ℝ] 𝔤)
  obtain ⟨H, hH, -, -, hH0⟩ :=
    exists_groupTransport (T := (1 : ℝ)) (E := E) hι hinj hu h𝔤 hs.out
  have hG : IsHolonomy fun (c : LoopConnection E s) t => H t (K c) := by
    refine ⟨fun t => (hι.isClosedEmbedding hinj).isEmbedding.isInducing.continuous_iff.2 ?_,
      fun b => isLoopTransport_of_hasDerivAt hι hinj he (hH0 _) fun t => ?_⟩
    · have hsk : ∀ c : LoopConnection E s, Vec.map (starMap _) (Vec.map 𝔤.subtypeL (K c)) =
          -Vec.map 𝔤.subtypeL (K c) := fun c => map_star_subtype hu h𝔤 (K c)
      exact Continuous.congr (continuous_iff_continuousAt.2 fun c => tendsto_transport hs.out hsk
        (hsk c) (((Vec.map 𝔤.subtypeL).continuous.comp K.continuous).tendsto c) t)
          fun c => (hH t _).symm
    · have h := hasDerivAt_transport_incl (T := (1 : ℝ)) hs.out
        (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) b)) (map_star_subtype hu h𝔤 _) t
      rw [Vec.incl_map, Vec.incl_map] at h
      simp only [Vec.vals_map] at h
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u => hH u _)).congr_deriv ?_
      show _ = ι (H t _) * _
      rw [hH]
      rfl
  rw [loopHolonomy, existsUnique_isHolonomy.unique
    (existsUnique_isHolonomy (E := E) (G := G) (s := s)).choose_spec.1 hG]
  exact hH t _

/-- **The representation.** A faithful unitary representation with an invariant extension of the
inner product, in which the holonomy is the transport and the two-form on connections is the
pullback of the two-form of the representation. -/
theorem exists_loopRepresentation (m : OrthogonalStructure 𝓘(ℝ, E) G) :
    ∃ (n : ℕ) (ι : G →* Matrix (Fin n) (Fin n) ℂ)
      (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (e : E ≃L[ℝ] 𝔤)
      (B : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ),
      Continuous ι ∧ Injective ι ∧ (∀ g, ι g ∈ unitary _) ∧
      (∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) ∧
      (∀ v, (e v : Matrix (Fin n) (Fin n) ℂ) = repDeriv (E := E) ι v) ∧
      (∀ g v, (e (chartAd 𝓘(ℝ, E) g v) : Matrix (Fin n) (Fin n) ℂ) =
        ι g * e v * star (ι g)) ∧
      (∀ c d, B c d = B d c) ∧
      (∀ X ∈ 𝔤, ∀ c d, B (commutatorMap _ X c) d + B c (commutatorMap _ X d) = 0) ∧
      (∀ g c d, B (ι g * c * star (ι g)) (ι g * d * star (ι g)) = B c d) ∧
      (∀ X Y : E, B (e X) (e Y) = m.formCLM X Y) ∧
      (∀ (a : LoopConnection E s) t, ι (loopHolonomy a t) =
        transport (1 : ℝ) hs.out (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) a)) t) ∧
      loopConnectionForm m = Manifold.pullback 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, Vec 𝔤 (s - 1))
        (M := LoopConnection E s) (Vec.map (e : E →L[ℝ] 𝔤))
        (fun a => ContinuousLinearMap.toTwoForm (connForm B hs.out a)) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let eE : 𝔤 →L[ℝ] E := (e.symm : 𝔤 →L[ℝ] E)
  obtain ⟨B, hBe, hBs, hBinv, hBinf⟩ := exists_invariant_extension hι hu h𝔤
    (m.formCLM.bilinearComp eE eE) (fun X Y => m.isSymm.eq _ _) (fun g X Y X' Y' hX hY => by
      have hX' : e.symm X' = chartAd 𝓘(ℝ, E) g (e.symm X) :=
        e.injective (Subtype.ext (by rw [e.apply_symm_apply, hAd, e.apply_symm_apply, hX]))
      have hY' : e.symm Y' = chartAd 𝓘(ℝ, E) g (e.symm Y) :=
        e.injective (Subtype.ext (by rw [e.apply_symm_apply, hAd, e.apply_symm_apply, hY]))
      show m.formCLM (e.symm X') (e.symm Y') = m.formCLM (e.symm X) (e.symm Y)
      rw [hX', hY', chartAd_eq_adjointRep]
      exact m.adjoint_invariant g _ _)
  have hB : ∀ X Y : E, B (e X) (e Y) = m.formCLM X Y := fun X Y => by
    rw [hBe]
    simp [eE]
  let K : LoopConnection E s →L[ℝ] Vec 𝔤 (s - 1) := Vec.map (e : E →L[ℝ] 𝔤)
  obtain ⟨H, hH, hHsm, -, -⟩ :=
    exists_groupTransport (T := (1 : ℝ)) (E := E) hι hinj hu h𝔤 hs.out
  have hhol : ∀ (a : LoopConnection E s) t, ι (loopHolonomy a t) =
      transport (1 : ℝ) hs.out (Vec.map 𝔤.subtypeL (K a)) t := rep_loopHolonomy hι hinj hu h𝔤 he
  have hsw := connForm_swap hι hinj hu h𝔤 hBs hBinf hBinv hs.out
  have hval : ∀ a u w : LoopConnection E s,
      Manifold.pullback 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, Vec 𝔤 (s - 1)) (M := LoopConnection E s) K
        (fun a => ContinuousLinearMap.toTwoForm (connForm B hs.out a)) a ![u, w] =
      connForm B hs.out (K a) (K u) (K w) := fun a u w =>
    (pullback_continuousLinearMap_apply K _ a u w).trans
      (ContinuousLinearMap.toTwoForm_apply (hsw _) _ _)
  have hsmooth := (ContinuousLinearMap.isSmoothForm_toTwoForm
    (contDiff_connForm hι hinj hu h𝔤 hBs hBinf hBinv hs.out)).pullback K.contMDiff
  refine ⟨n, ι, 𝔤, e, B, hι, hinj, hu, h𝔤, he, hAd, hBs, hBinf, hBinv, hB, hhol, ?_⟩
  refine (existsUnique_isLoopConnectionForm m existsUnique_isHolonomy.choose_spec.1).unique
    (existsUnique_isLoopConnectionForm m existsUnique_isHolonomy.choose_spec.1).choose_spec.1
    ⟨((Manifold.isSmoothForm_self_iff _).1 hsmooth).continuous, fun b α β => ?_⟩
  refine (hval _ _ _).trans ?_
  refine Eq.trans ?_
    (connectionIntegral_eq_pathForm hι hinj he hu h𝔤 m hB hhol hH hHsm b α β).symm
  rw [
    show K (Vec.incl _ b) = Vec.incl (sub_le_self s zero_le_one) _ from (Vec.incl_map _ _ _).symm,
    show K (Vec.incl _ α) = Vec.incl (sub_le_self s zero_le_one) _ from (Vec.incl_map _ _ _).symm,
    show K (Vec.incl _ β) = Vec.incl (sub_le_self s zero_le_one) _ from (Vec.incl_map _ _ _).symm,
    connForm_incl hι hinj hu h𝔤 hBs hBinf hBinv hs.out]

/-- The holonomy is smooth. -/
theorem contMDiff_loopHolonomy :
    ContMDiff 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E) ∞
      (fun a : LoopConnection E s => (loopHolonomy a 1 : G)) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  obtain ⟨H, hH, hHsm, -, -⟩ :=
    exists_groupTransport (T := (1 : ℝ)) (E := E) hι hinj hu h𝔤 hs.out
  refine ((hHsm 1 ⟨zero_le_one, le_rfl⟩).comp
    (show LoopConnection E s →L[ℝ] Vec 𝔤 (s - 1) from Vec.map (e : E →L[ℝ] 𝔤)).contMDiff).congr
      fun a => hinj ?_
  rw [rep_loopHolonomy hι hinj hu h𝔤 he, comp_apply, hH]

variable (m : OrthogonalStructure 𝓘(ℝ, E) G)

omit [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] in
/-- The pairing in a representation. -/
theorem loopPairing_eq_connPairing {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A]
    {𝔤 : Submodule ℝ A} {e : E ≃L[ℝ] 𝔤} {B : A →L[ℝ] A →L[ℝ] ℝ}
    (hB : ∀ X Y : E, B (e X) (e Y) = m.formCLM X Y) (a : LoopConnection E s)
    (ξ : LoopAlgebra E s) :
    loopPairing m a ξ = connPairing B hs.out (Vec.map (e : E →L[ℝ] 𝔤) a)
      (Vec.map (e : E →L[ℝ] 𝔤) ξ) := by
  rw [connPairing_apply, pairing_apply, loopPairing, Vec.map_map, Vec.map_map,
    ← Vec.map_bilin (L := ContinuousLinearMap.id ℝ ℝ) (B := m.formCLM) (B' := B)
      (P := 𝔤.subtypeL.comp (e : E →L[ℝ] 𝔤)) (Q := 𝔤.subtypeL.comp (e : E →L[ℝ] 𝔤))
      (fun v w => (hB v w).symm) hs.out, Vec.map_eq_self (fun v => rfl)]

/-- The two-form on connections is smooth. -/
theorem isSmoothForm_loopConnectionForm :
    Manifold.IsSmoothForm 𝓘(ℝ, LoopConnection E s) (loopConnectionForm (s := s) m) := by
  obtain ⟨n, ι, 𝔤, e, B, hι, hinj, hu, h𝔤, -, -, hBs, hBinf, hBinv, -, -, hϖ⟩ :=
    exists_loopRepresentation (s := s) m
  rw [hϖ]
  exact (ContinuousLinearMap.isSmoothForm_toTwoForm
    (contDiff_connForm hι hinj hu h𝔤 hBs hBinf hBinv hs.out)).pullback
      (show LoopConnection E s →L[ℝ] Vec 𝔤 (s - 1) from Vec.map (e : E →L[ℝ] 𝔤)).contMDiff

/-- **The differential** of the two-form is minus the pullback of the Cartan three-form. -/
theorem extDeriv_loopConnectionForm :
    Manifold.extDeriv 𝓘(ℝ, LoopConnection E s) (loopConnectionForm (s := s) m) =
      -Manifold.pullback 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
        (fun a : LoopConnection E s => (loopHolonomy a 1 : G)) m.cartanThreeForm := by
  obtain ⟨n, ι, 𝔤, e, B, hι, hinj, hu, h𝔤, he, -, hBs, hBinf, hBinv, hB, hhol, hϖ⟩ :=
    exists_loopRepresentation (s := s) m
  let K : LoopConnection E s →L[ℝ] Vec 𝔤 (s - 1) := Vec.map (e : E →L[ℝ] 𝔤)
  let L : Vec 𝔤 (s - 1) →L[ℝ] LoopConnection E s := Vec.map (e.symm : 𝔤 →L[ℝ] E)
  let Hol : Vec 𝔤 (s - 1) → G := fun a => loopHolonomy (L a) 1
  have hKL : ∀ a, K (L a) = a := fun a => by
    show Vec.map _ (Vec.map _ a) = a
    rw [Vec.map_map]
    exact Vec.map_eq_self (fun v => e.apply_symm_apply v) a
  have hLK : ∀ a, L (K a) = a := fun a => by
    show Vec.map _ (Vec.map _ a) = a
    rw [Vec.map_map]
    exact Vec.map_eq_self (fun v => e.symm_apply_apply v) a
  have hHol : ∀ a, ι (Hol a) = transportPath hs.out a 1 := fun a => by
    show ι (loopHolonomy (L a) 1) = _
    rw [hhol]
    show transport (1 : ℝ) hs.out (Vec.map 𝔤.subtypeL (K (L a))) 1 = _
    rw [hKL]
    rfl
  rw [hϖ, Manifold.extDeriv_pullback (ContinuousLinearMap.isSmoothForm_toTwoForm
      (contDiff_connForm hι hinj hu h𝔤 hBs hBinf hBinv hs.out)) K.contMDiff,
    extDeriv_toTwoForm_connForm hι hinj hu h𝔤 hHol hBs hBinf hBinv
      (fun X Y => by rw [← he, ← he, hB])]
  show -Manifold.pullback _ _ K (Manifold.pullback _ _ Hol m.cartanThreeForm) = _
  rw [← Manifold.pullback_comp_form
    ((contMDiff_holonomy hι hinj hu h𝔤 hHol).mdifferentiable (by simp))
    ((K.contMDiff (n := ∞)).mdifferentiable (by simp))]
  congr
  funext a
  exact congrArg (fun b => loopHolonomy b 1) (hLK a)

end LieGroup
