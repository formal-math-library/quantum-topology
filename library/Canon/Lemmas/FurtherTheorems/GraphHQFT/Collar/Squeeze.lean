/-
Collars from inward pushes that are squeezed near the boundary.
-/
import Canon.Lemmas.Manifold.EmbeddedCollar

/-!
# Collars from given germs

`Manifold.exists_collar_of_embedding` finds some collar of an embedded boundary.  Here the germ of
the collar is given: an inward push with positive normal speed gives one, and every germ becomes a
collar when its heights are squeezed below a bound.

## Main results

* `FurtherTheorems.GraphHQFT.bijective_mfderiv_of_normalSpeed_pos`: the differential of an inward push
  along an embedded boundary.
* `FurtherTheorems.GraphHQFT.exists_collar_of_squeeze`: the collar of a germ.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Manifold

namespace FurtherTheorems.GraphHQFT

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] {j : M → W}

/-- An inward push of `W` with positive normal speed, restricted along a smooth map `j` into the
boundary with injective differential, has bijective differential along the bottom. -/
theorem bijective_mfderiv_of_normalSpeed_pos {Ψ : EuclideanHalfSpace 1 × W → W}
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ∞ Ψ)
    (hΨ0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hΨspeed : ∀ x ∈ (𝓡∂ (m + 1)).boundary W, 0 < normalSpeed (m + 1) Ψ x)
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) (hjb : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint (j x))
    (hjd : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x)) (x : M) :
    Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) (fun p => Ψ (p.1, j p.2))
      (halfLineMk 0, x)) := by
  have hcs : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (fun p : EuclideanHalfSpace 1 × M => Ψ (p.1, j p.2)) :=
    hΨ.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))
  set t₀ : EuclideanHalfSpace 1 := halfLineMk 0 with ht₀
  set D := mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) (fun p => Ψ (p.1, j p.2)) (t₀, x) with hD
  have hsplit : ∀ (τ : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin m)), D (τ, w) =
      mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => Ψ (t, j x)) t₀ τ +
        mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun z => Ψ (t₀, j z)) x w := fun τ w =>
    mfderiv_prod_eq_add_apply
      (v := ((τ, w) : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) (t₀, x)))
      (hcs.mdifferentiableAt (by simp))
  have hzero : ∀ w : EuclideanSpace ℝ (Fin m),
      (mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun z => Ψ (t₀, j z)) x w :
          EuclideanSpace ℝ (Fin (m + 1))) = mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x w := fun w => by
    rw [show (fun z => Ψ (t₀, j z)) = j from funext fun z => hΨ0 (j z)]
    rfl
  have hjz : ∀ w : EuclideanSpace ℝ (Fin m),
      EuclideanSpace.proj (0 : Fin (m + 1)) (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x w) = 0 := fun w =>
    mfderiv_apply_zero_eq_zero (hj.mdifferentiableAt (by simp))
      (BoundarylessManifold.isInteriorPoint' x) (hjb x) w
  have hfirst : ∀ (τ : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin m)),
      EuclideanSpace.proj (0 : Fin (m + 1)) (D (τ, w)) =
        τ 0 * normalSpeed (m + 1) Ψ (j x) := by
    intro τ w
    have hτ : τ = τ 0 • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      ext i
      fin_cases i
      simp
    have hA : EuclideanSpace.proj (0 : Fin (m + 1))
        (mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => Ψ (t, j x)) t₀ τ) =
        τ 0 * normalSpeed (m + 1) Ψ (j x) := by
      have h4 : mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => Ψ (t, j x)) t₀ τ =
          τ 0 • mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => Ψ (t, j x)) t₀
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
        (congrArg (mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => Ψ (t, j x)) t₀) hτ).trans
          (map_smul _ _ _)
      exact (congrArg (EuclideanSpace.proj (0 : Fin (m + 1))) h4).trans (map_smul _ _ _)
    refine (congrArg (EuclideanSpace.proj (0 : Fin (m + 1))) (hsplit τ w)).trans
      ((map_add (EuclideanSpace.proj (0 : Fin (m + 1))) _ _).trans ?_)
    exact (congrArg₂ (· + ·) hA ((congrArg _ (hzero w)).trans (hjz w))).trans (add_zero _)
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun p hp => ?_
    obtain ⟨τ, w⟩ := p
    have h0 : τ 0 * normalSpeed (m + 1) Ψ (j x) = 0 :=
      (hfirst τ w).symm.trans
        ((congrArg (EuclideanSpace.proj (0 : Fin (m + 1))) hp).trans (map_zero _))
    have hτ : τ = 0 := by
      ext i
      fin_cases i
      exact (mul_eq_zero.1 h0).resolve_right (hΨspeed _ (hjb x)).ne'
    subst hτ
    have h1 : mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x w = 0 := by
      refine ((hzero w).symm.trans ?_).trans hp
      exact ((congrArg₂ (· + ·) (map_zero _) rfl).trans (zero_add _)).symm.trans
        (hsplit 0 w).symm
    have hw : w = 0 := hjd x (h1.trans (map_zero _).symm)
    rw [hw]
    rfl
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, add_comm]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) hrank).1 hinj⟩

/-- **The collar of a germ.**  A smooth map `c₀ : [0, ∞) × M → W` that embeds the bottom in the
boundary and has bijective differential there becomes an injective local diffeomorphism when the
height is squeezed. -/
theorem exists_collar_of_squeeze [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    [T2Space W] [CompactSpace M] {c₀ : EuclideanHalfSpace 1 × M → W}
    (hc₀ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀)
    (hi : Function.Injective fun x => c₀ (halfLineMk 0, x))
    (hb : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint (c₀ (halfLineMk 0, x)))
    (hbij : ∀ x, Function.Bijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c₀ (halfLineMk 0, x))) :
    ∃ ε > 0, ∀ κ : ℝ → ℝ, ContDiff ℝ ∞ κ → (∀ t, 0 < deriv κ t) → κ 0 = 0 → (∀ t, κ t < ε) →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (c₀ ∘ Prod.map (halfLineMap κ) id) ∧
      Function.Injective (c₀ ∘ Prod.map (halfLineMap κ) id) := by
  have hloc : ∀ x, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀
      (halfLineMk 0, x) := fun x =>
    isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary hc₀ x (hbij x)
      (Eventually.of_forall hb)
  set S : Set (EuclideanHalfSpace 1 × M) := {halfLineMk 0} ×ˢ univ with hS
  have hScpt : IsCompact S := isCompact_singleton.prod isCompact_univ
  have hSeq : ∀ p ∈ S, p = (halfLineMk 0, p.2) := fun p hp => Prod.ext hp.1 rfl
  have hinjS : InjOn c₀ S := by
    intro p hp q hq h
    rw [hSeq p hp, hSeq q hq] at h ⊢
    rw [hi h]
  obtain ⟨T, hT, hinjT⟩ := hinjS.exists_mem_nhdsSet hScpt
    (fun p _ => hc₀.continuous.continuousAt)
    (fun p hp => by rw [hSeq p hp]; exact (hloc p.2).exists_injOn)
  set O : Set (EuclideanHalfSpace 1 × M) :=
    {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀ p} with hO
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun p hp => by
    obtain ⟨Φ, hx, hΦ⟩ := hp
    exact mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  have hSO : S ⊆ O ∩ interior T := fun p hp =>
    ⟨by rw [hSeq p hp]; exact hloc p.2, subset_interior_iff_mem_nhdsSet.2 hT hp⟩
  obtain ⟨u, v, hu, -, hSu, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hOo.inter isOpen_interior) hSO
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hSu rfl)
  refine ⟨ε, hε, fun κ hκ hκd hκ0 hκlt => ?_⟩
  have hκmono : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκnn : ∀ t, 0 ≤ t → 0 ≤ κ t := fun t ht => hκ0 ▸ hκmono.monotone ht
  have hsqmem : ∀ p : EuclideanHalfSpace 1 × M, Prod.map (halfLineMap κ) id p ∈ O ∩ interior T :=
    fun p => huv ⟨hεu _ (by
      change halfLineCoord (halfLineMap κ p.1) < ε
      rw [halfLineCoord_map (hκnn _ (halfLineCoord_nonneg _))]
      exact hκlt _), hSv (mem_univ _)⟩
  refine ⟨fun p => ?_, fun p q h => ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _
      (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd hκ0).prodMap
        (Diffeomorph.refl (𝓡 m) M ∞).isLocalDiffeomorph) p) (hsqmem p).1
  · exact injective_prodMap_halfLineMap hκmono hκ0
      (hinjT (interior_subset (hsqmem p).2) (interior_subset (hsqmem q).2) h)

end FurtherTheorems.GraphHQFT
