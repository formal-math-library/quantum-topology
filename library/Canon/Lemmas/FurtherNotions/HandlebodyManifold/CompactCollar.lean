/-
Collars over compact subsets of the boundary.
-/
import Canon.Lemmas.Manifold.EmbeddedCollar

/-!
# Collars over compact sets

Let `j : M → B` be an injective immersion of a three-manifold into the boundary of a four-manifold,
neither of them compact.  Every compact subset of `M` has a neighbourhood over which `j` extends to
a collar, an injective local diffeomorphism, and the collar can be taken in any neighbourhood of the
image of the compact set.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_collar_of_isCompact`: the collar.
-/

open Set Function Filter Topology TopologicalSpace Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {j : M → B}

/-- An inward push of the boundary is an immersion of the cylinder along the bottom. -/
theorem bijective_mfderiv_push {V : Set B} {Ψ : EuclideanHalfSpace 1 × B → B}
    (hΨ : IsInwardPush 4 V Ψ) (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) {x : M}
    (hd : Injective (mfderiv (𝓡 3) (𝓡∂ 4) j x)) (hb : (𝓡∂ 4).IsBoundaryPoint (j x))
    (hx : j x ∈ V) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4)
      (fun p : EuclideanHalfSpace 1 × M => Ψ (p.1, j p.2)) (halfLineMk 0, x)) := by
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv ((𝓡∂ 1).prod (𝓡∂ 4)) (𝓡∂ 4) Ψ (halfLineMk 0, j x)
  let l : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 3) (𝓡∂ 4) j x
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (fun p : EuclideanHalfSpace 1 × M => Ψ (p.1, j p.2))
      (halfLineMk 0, x)
  have hΨd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 4)) (𝓡∂ 4) Ψ (halfLineMk 0, j x) :=
    hΨ.contMDiff.mdifferentiableAt (by simp)
  have hjd : MDifferentiableAt (𝓡 3) (𝓡∂ 4) j x := hj.mdifferentiableAt (by simp)
  have hD : ∀ τ w, D (τ, w) = L (τ, l w) := fun τ w => by
    have h1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡∂ 4))
        (fun p : EuclideanHalfSpace 1 × M => (p.1, j p.2)) (halfLineMk 0, x) _ :=
      (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 3) (halfLineMk 0, x)).prodMk
        (hjd.hasMFDerivAt.comp (halfLineMk 0, x)
          (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 3) (halfLineMk 0, x)))
    exact DFunLike.congr_fun (hΨd.hasMFDerivAt.comp (halfLineMk 0, x) h1).mfderiv (τ, w)
  have hL : ∀ v, L (0, v) = v := fun v => by
    have h1 : HasMFDerivAt (𝓡∂ 4) ((𝓡∂ 1).prod (𝓡∂ 4)) (fun y : B => (halfLineMk 0, y)) (j x) _ :=
      (hasMFDerivAt_const (I := 𝓡∂ 4) (I' := 𝓡∂ 1) (halfLineMk 0) (j x)).prodMk
        (hasMFDerivAt_id (I := 𝓡∂ 4) (j x))
    have h2 := hΨd.hasMFDerivAt.comp (j x) h1
    rw [show Ψ ∘ (fun y : B => (halfLineMk 0, y)) = id from funext hΨ.zero] at h2
    exact DFunLike.congr_fun (hasMFDerivAt_unique h2 (hasMFDerivAt_id (j x))) v
  have hl : ∀ w, l w 0 = 0 := fun w =>
    mfderiv_apply_zero_eq_zero hjd BoundarylessManifold.isInteriorPoint hb w
  have hs : 0 < L (EuclideanSpace.single 0 1, 0) 0 := by
    have h1 := hΨ.normalSpeed_pos (j x) hb hx
    rwa [normalSpeed_eq_proj_mfderiv hΨd] at h1
  have hDe : ∀ (τ : EuclideanSpace ℝ (Fin 1)) w,
      D (τ, w) = τ 0 • L (EuclideanSpace.single 0 1, 0) + l w := fun τ w => by
    rw [hD, ← hL (l w), ← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ (by simp [hL])
    ext i
    fin_cases i
    simp
  have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun ⟨τ, w⟩ h => by
    rw [hDe] at h
    have h1 : τ 0 * L (EuclideanSpace.single 0 1, 0) 0 + l w 0 = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    rw [hl, add_zero] at h1
    have h2 : τ 0 = 0 := (mul_eq_zero.1 h1).resolve_right hs.ne'
    rw [h2, zero_smul, zero_add] at h
    refine Prod.ext ?_ (hd (h.trans (map_zero l).symm))
    ext i
    fin_cases i
    exact h2
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
    (by simp [finrank_prod])).1 hinj⟩

/-- **The collar over a compact set.**  An injective immersion into the boundary extends to a collar
over a neighbourhood of a given compact set, inside a given open set. -/
theorem exists_collar_of_isCompact [T2Space B] [IsManifold (𝓡∂ 4) ∞ B] [IsManifold (𝓡 3) ∞ M]
    (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hi : Injective j)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j x)) (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (j x))
    {K : Set M} (hK : IsCompact K) {W : Set B} (hW : IsOpen W) (hKW : j '' K ⊆ W) :
    ∃ (N : Opens M) (c : EuclideanHalfSpace 1 × N → B), K ⊆ N ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c ∧ Injective c ∧ range c ⊆ W ∧
      ∀ x : N, c (halfLineMk 0, x) = j x := by
  obtain ⟨V, Ψ, -, hV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := 4) (hK.image hj.continuous)
  let c₀ : EuclideanHalfSpace 1 × M → B := fun p => Ψ (p.1, j p.2)
  have hc₀ : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c₀ :=
    hΨ.contMDiff.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))
  have h0 : ∀ x, c₀ (halfLineMk 0, x) = j x := fun x => hΨ.zero _
  have hloc : ∀ x ∈ K, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c₀ (halfLineMk 0, x) :=
    fun x hx => isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary (m := 3) hc₀ x
      (bijective_mfderiv_push hΨ hj (hd x) (hb x) (hV (mem_image_of_mem j hx)))
      (Eventually.of_forall fun x' => by rw [h0]; exact hb x')
  let S : Set (EuclideanHalfSpace 1 × M) := {halfLineMk 0} ×ˢ K
  have hS : IsCompact S := isCompact_singleton.prod hK
  have hSeq : ∀ p ∈ S, p = (halfLineMk 0, p.2) := fun p hp => Prod.ext hp.1 rfl
  have hinj : InjOn c₀ S := fun p hp q hq h => by
    rw [hSeq p hp, hSeq q hq, h0, h0] at h
    rw [hSeq p hp, hSeq q hq, hi h]
  obtain ⟨T, hT, hST, hTi⟩ := hinj.exists_isOpen_superset hS
    (fun p _ => hc₀.continuous.continuousAt)
    (fun p hp => by rw [hSeq p hp]; exact (hloc p.2 hp.2).exists_injOn)
  let O : Set (EuclideanHalfSpace 1 × M) :=
    {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c₀ p}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun p ⟨Φ, hx, hΦ⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨u, v, hu, hv, hSu, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton hK
    ((hO.inter hT).inter (hW.preimage hc₀.continuous)) fun p hp => ⟨⟨by
      rw [hSeq p hp]
      exact hloc p.2 hp.2, hST hp⟩, by
        rw [hSeq p hp, mem_preimage, h0]
        exact hKW (mem_image_of_mem j hp.2)⟩
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hSu rfl)
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze hε
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκnn : ∀ t, 0 ≤ t → 0 ≤ κ t := fun t ht => hκ0 ▸ hκm.monotone ht
  let N : Opens M := ⟨v, hv⟩
  let sq : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × M :=
    Prod.map (halfLineMap κ) Subtype.val
  have hmem : ∀ p, sq p ∈ (O ∩ T) ∩ c₀ ⁻¹' W := fun p => huv ⟨hεu _ (by
    show halfLineCoord (halfLineMap κ p.1) < ε
    rw [halfLineCoord_map (hκnn _ (halfLineCoord_nonneg p.1))]
    exact hκlt _), p.2.2⟩
  refine ⟨N, c₀ ∘ sq, hSv, fun p => ?_, fun p q h => ?_, ?_, fun x => ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _ (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd
      hκ0).prodMap (isLocalDiffeomorph_subtype_val N)) p) (hmem p).1.1
  · have h1 := hTi (hmem p).1.2 (hmem q).1.2 h
    refine Prod.ext (halfLine_ext (hκm.injective ?_)) (Subtype.ext (congrArg Prod.snd h1))
    have h2 := congrArg halfLineCoord (congrArg Prod.fst h1)
    rwa [show (sq p).1 = halfLineMap κ p.1 from rfl, show (sq q).1 = halfLineMap κ q.1 from rfl,
      halfLineCoord_map (hκnn _ (halfLineCoord_nonneg p.1)),
      halfLineCoord_map (hκnn _ (halfLineCoord_nonneg q.1))] at h2
  · rintro _ ⟨p, rfl⟩
    exact (hmem p).2
  · have h1 : halfLineMap κ (halfLineMk 0) = halfLineMk 0 := halfLine_ext (by
      rw [halfLineCoord_map (hκnn _ (halfLineCoord_nonneg _)), halfLineCoord_mk_of_nonneg le_rfl,
        hκ0])
    show c₀ (halfLineMap κ (halfLineMk 0), x) = j x
    rw [h1, h0]

end FurtherNotions.RelativeHandlebody

end
