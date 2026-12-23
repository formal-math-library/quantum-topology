import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.HalfSpaceT2
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.StableMappingClass.Bridge.CollarGermIsotopy
import Canon.Manifold.Morse

/-!
# Collars by levels

A non-negative function which vanishes on an end without being critical there is, on a suitable
collar of the end, a function of the parameter of the collar alone.  An isotopy of the end is then
extended along such a collar to a diffeomorphism which keeps every level of the function.

## Main results

* `FurtherProofs.DInvariant.Manifold.exists_collar_levels`: the collar.
-/

open Set Filter Function Topology Module FurtherProofs.DInvariant.StableMappingClass

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N] [CompactSpace N] [T2Space N]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] {c₀ c : EuclideanHalfSpace 1 × N → X} {g : X → ℝ}

omit [T2Space X] [T2Space N] [CompactSpace N] [IsManifold (𝓡 m) ∞ N]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- In the height of a non-negative function vanishing, but not critical, on the end of a collar
the projection to the end completes the coordinates. -/
private theorem bijective_mfderiv_levelMap
    (hc₀ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀)
    (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) (hnn : ∀ x, 0 ≤ g x)
    (hg0 : ∀ y, g (c₀ (halfLineMk 0, y)) = 0)
    (hreg : ∀ y, ¬IsCriticalPoint (𝓡∂ (m + 1)) g (c₀ (halfLineMk 0, y))) (y : N) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m))
      (fun q => (halfLineMk (g (c₀ q)), q.2)) (halfLineMk 0, y)) := by
  have hB : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ) ∞ fun q => g (c₀ q) := hg.comp hc₀.contMDiff
  set D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ) (fun q => g (c₀ q)) (halfLineMk 0, y) with hD
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set D₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p => g (c₀ (p, y))) (halfLineMk 0)
  have hsplit : ∀ (τ : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin m)), D (τ, w) =
      τ 0 * D₁ e := fun τ w => by
    have h := mfderiv_prod_eq_add_apply
      (v := ((τ, w) : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) ((halfLineMk 0, y) :
        EuclideanHalfSpace 1 × N)))
      (hB.mdifferentiableAt (by simp) (x := (halfLineMk 0, y)))
    have h2 : mfderiv (𝓡 m) 𝓘(ℝ) (fun z => g (c₀ (halfLineMk 0, z))) y = 0 := by
      rw [show (fun z => g (c₀ (halfLineMk 0, z))) = fun _ => (0 : ℝ) from funext hg0]
      exact mfderiv_const
    have hτ : τ = τ 0 • e := by
      ext i
      fin_cases i
      simp [e]
    refine h.trans ?_
    refine (congrArg₂ (· + ·) ?_ (DFunLike.congr_fun h2 w)).trans (add_zero _)
    exact (congrArg D₁ hτ).trans (map_smul _ _ _)
  have hne : D₁ e ≠ 0 := by
    intro h0
    refine hreg y ⟨hg.mdifferentiableAt (by simp), ContinuousLinearMap.ext fun v => ?_⟩
    have hd := hc₀ (halfLineMk 0, y)
    obtain ⟨⟨τ, w⟩, hp⟩ := (hd.mfderivToContinuousLinearEquiv (by simp)).surjective v
    have hp' : mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c₀ (halfLineMk 0, y) (τ, w) = v := by
      rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hd (by simp)]
      exact hp
    have hcomp := mfderiv_comp (halfLineMk 0, y) (hg.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))
    have hDp : D (τ, w) = mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ) g (c₀ (halfLineMk 0, y)) v := by
      rw [← hp']
      exact DFunLike.congr_fun hcomp _
    rw [hsplit, h0, mul_zero] at hDp
    exact hDp.symm
  set L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m))
      (fun q => (halfLineMk (g (c₀ q)), q.2)) (halfLineMk 0, y)
  have hinj : Injective L := (injective_mfderiv_prodMk_halfLineMk_iff hB (fun q => hnn _) y).2 hne
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩

omit [T2Space X] in
/-- **A collar by levels.**  A non-negative smooth function which vanishes on the end of a collar
and is not critical there takes one value on each slice of some collar of this end, which lies in
the given one. -/
theorem exists_collar_levels (hc₀ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀)
    (hi₀ : Injective c₀) (hb : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint (c₀ (halfLineMk 0, y)))
    (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) (hnn : ∀ x, 0 ≤ g x)
    (hg0 : ∀ y, g (c₀ (halfLineMk 0, y)) = 0)
    (hreg : ∀ y, ¬IsCriticalPoint (𝓡∂ (m + 1)) g (c₀ (halfLineMk 0, y))) :
    ∃ c : EuclideanHalfSpace 1 × N → X,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Injective c ∧
      (∀ y, c (halfLineMk 0, y) = c₀ (halfLineMk 0, y)) ∧ range c ⊆ range c₀ ∧
      ∀ s y y', g (c (s, y)) = g (c (s, y')) := by
  set Θ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (halfLineMk (g (c₀ q)), q.2)
  have hΘ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ Θ :=
    (contMDiff_halfLineMk_comp (hg.comp hc₀.contMDiff) fun q => hnn _).prodMk contMDiff_snd
  have hΘ0 : ∀ y, Θ (halfLineMk 0, y) = (halfLineMk 0, y) := fun y => by simp [Θ, hg0]
  have hloc : ∀ y, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ Θ
      (halfLineMk 0, y) := fun y => by
    refine isLocalDiffeomorphAt_of_comp_left hi₀ (hc₀ _)
      (isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary
        (c := c₀ ∘ Θ) (hc₀.contMDiff.comp hΘ) y ?_ (Eventually.of_forall fun y' => ?_))
    · rw [mfderiv_comp _ (hc₀.contMDiff.mdifferentiableAt (by simp))
        (hΘ.mdifferentiableAt (by simp))]
      have hbij : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c₀
          (Θ (halfLineMk 0, y))) := by
        rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hc₀ _) (by simp)]
        exact ((hc₀ _).mfderivToContinuousLinearEquiv (by simp)).bijective
      exact hbij.comp (bijective_mfderiv_levelMap hc₀ hg hnn hg0 hreg y)
    · show c₀ (Θ (halfLineMk 0, y')) ∈ _
      rw [hΘ0]
      exact hb y'
  set S : Set (EuclideanHalfSpace 1 × N) := {halfLineMk 0} ×ˢ univ
  have hSeq : ∀ p ∈ S, p = (halfLineMk 0, p.2) := fun p hp => Prod.ext hp.1 rfl
  obtain ⟨T, hT, hinjT⟩ := InjOn.exists_mem_nhdsSet (s := S) (f := Θ)
    (fun p hp q hq h => by rw [hSeq p hp, hSeq q hq, hΘ0, hΘ0] at h; rw [hSeq p hp, hSeq q hq, h])
    (isCompact_singleton.prod isCompact_univ) (fun p _ => hΘ.continuous.continuousAt)
    (fun p hp => by rw [hSeq p hp]; exact (hloc p.2).exists_injOn)
  set O := {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ Θ p} ∩ interior T
  have hO : IsOpen O := by
    refine IsOpen.inter (isOpen_iff_mem_nhds.2 fun p hp => ?_) isOpen_interior
    obtain ⟨Φ, hx, hΦ⟩ := hp
    exact mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  have hO0 : ∀ y, (halfLineMk 0, y) ∈ O := fun y =>
    ⟨hloc y, subset_interior_iff_mem_nhdsSet.2 hT ⟨rfl, mem_univ y⟩⟩
  have hopen : IsOpen (Θ '' O) := isOpen_iff_mem_nhds.2 fun z ⟨p, hp, hz⟩ => by
    obtain ⟨Φ, hx, hΦ⟩ := hp.1
    have hmap : map Θ (𝓝 p) = 𝓝 (Θ p) :=
      (map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx))).trans
        ((Φ.toOpenPartialHomeomorph.map_nhds_eq hx).trans (congrArg 𝓝 (hΦ hx).symm))
    exact hz ▸ hmap ▸ image_mem_map (hO.mem_nhds hp)
  obtain ⟨ε, hε, hεO⟩ :=
    exists_forall_halfLineCoord_lt_mem hopen fun y => ⟨_, hO0 y, hΘ0 y⟩
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze hε
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  set sq : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N := Prod.map (halfLineMap κ) id
  have hsq : ∀ p, sq p ∈ Θ '' O := fun p => hεO _ (by
    show halfLineCoord (halfLineMap κ p.1) < ε
    rw [halfLineCoord_map (hκ0 ▸ hκm.monotone (halfLineCoord_nonneg _))]
    exact hκlt _)
  choose σ hσO hσ using hsq
  have hσd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ σ := fun p => by
    have hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ Θ (σ p) :=
      (hσO p).1
    have hsd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ sq p :=
      ((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd hκ0).prodMap
        (Diffeomorph.refl (𝓡 m) N ∞).isLocalDiffeomorph) p
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hsd.comp _ _ (hσ p ▸ hd.localInverse_isLocalDiffeomorphAt)) ?_
    have hback : Tendsto (fun q => hd.localInverse (sq q)) (𝓝 p) (𝓝 (σ p)) := by
      have h1 := (hsd.contMDiffAt.continuousAt).tendsto
      rw [← hσ p] at h1
      have h2 := hd.localInverse_contMDiffAt.continuousAt.tendsto.comp h1
      rwa [hd.localInverse_left_inv hd.localInverse_mem_target] at h2
    filter_upwards [hback.eventually (hO.mem_nhds (hσO p)),
      (hsd.contMDiffAt.continuousAt).tendsto.eventually
        (hσ p ▸ hd.localInverse_eventuallyEq_right)] with q hq hr
    exact hinjT (interior_subset hq.2) (interior_subset (hσO q).2) (hr.trans (hσ q).symm)
  have hσi : Injective σ := fun p q h =>
    injective_prodMap_halfLineMap hκm hκ0 ((hσ p).symm.trans ((congrArg Θ h).trans (hσ q)))
  refine ⟨c₀ ∘ σ, fun p => (hσd p).comp _ _ (hc₀ _), hi₀.comp hσi, fun y => ?_,
    range_comp_subset_range _ _, fun s y y' => ?_⟩
  · have h : sq (halfLineMk 0, y) = (halfLineMk 0, y) := prodMap_halfLineMap_of_eq (by
      show κ (halfLineCoord (halfLineMk 0)) = halfLineCoord (halfLineMk 0)
      rw [halfLineCoord_mk_of_nonneg le_rfl, hκ0])
    exact congrArg c₀ (hinjT (interior_subset (hσO _).2) (interior_subset (hO0 y).2)
      ((hσ _).trans (h.trans (hΘ0 y).symm)))
  · have key : ∀ z, g (c₀ (σ (s, z))) = halfLineCoord (halfLineMap κ s) := fun z => by
      have h := congrArg (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) (hσ (s, z))
      simpa [Θ, sq, hnn] using h
    exact (key y).trans (key y').symm

end FurtherProofs.DInvariant.Manifold
