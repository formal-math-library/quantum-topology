/-
The circle tubes of a handle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.GoodThin
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Handles
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.Orientation.SphereFrame.Basic
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The circle tubes of a handle

The tubes about the two circles of a handle are given near the circles only.  Pushed into small
neighbourhoods of the circles they are circle tubes.

## Main results

* `HandleCalculus.Gompf.IsRegularOver.surjective_mfderiv`: regularity in every tube of the surface.
* `HandleCalculus.Gompf.tubeParity_eq_zero_iff`: the parity is read from each thin tube.
* `HandleCalculus.Gompf.eventually_isCircleTube`: thin circle tubes from a tube near a circle.
-/

open Set Function Filter Topology Metric Module
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour}

/-! ### Regularity -/

/-- **The normal coordinate is regular in every tube** about the surface `D`. -/
theorem IsRegularOver.surjective_mfderiv {f : M.carrier → N.carrier} {D : Set N.carrier}
    {y : M.carrier} (h : IsRegularOver f D y) (hy : f y ∈ D) {φ : CellModel 2 2 → N.carrier}
    (hφ : IsCellTube N φ) (hD : ∀ p, φ p ∈ D ↔ p.2 = 0) (hr : f y ∈ range φ) :
    Surjective (mfderiv (𝓡∂ 4) (𝓡 2) (fun z => (invFun φ (f z)).2) y) := by
  obtain ⟨ψ, hψ, hψD, ⟨p, hp⟩, hf, hs⟩ := h
  obtain ⟨p', hp'⟩ := hr
  have hfy : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f y := hf.self_of_nhds.mdifferentiableAt (by simp)
  have hp2 : p.2 = 0 := (hψD p).1 (hp ▸ hy)
  have h1 : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ (invFun φ ∘ ψ) p := by
    refine (hψ.isLocalDiffeomorph p).comp _ _ ?_
    rw [hp, ← hp']
    exact hφ.isLocalDiffeomorphAt_invFun p'
  have h2 : HasMFDerivAt ((𝓡 2).prod (𝓡 2)) (𝓡 2) (fun q => (invFun φ (ψ q)).2) p
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) (invFun φ ∘ ψ) p)) :=
    (hasMFDerivAt_snd _).comp p (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : ∀ a : EuclideanSpace ℝ (Fin 2), mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 2)
      (fun q => (invFun φ (ψ q)).2) p (a, (0 : EuclideanSpace ℝ (Fin 2))) = 0 := fun a => by
    have h4 : HasMFDerivAt (𝓡 2) ((𝓡 2).prod (𝓡 2))
        (fun x : EuclideanSpace ℝ (Fin 2) => ((x, p.2) : CellModel 2 2)) p.1
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
      (hasMFDerivAt_id p.1).prodMk (hasMFDerivAt_const _ _)
    have h5 := HasMFDerivAt.comp p.1 (h2.mfderiv ▸ h2) h4
    have h6 : (fun q => (invFun φ (ψ q)).2) ∘ (fun x => ((x, p.2) : CellModel 2 2)) =ᶠ[𝓝 p.1]
        fun _ => 0 := by
      have h7 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) => ψ (x, p.2)) p.1 :=
        (hψ.isLocalDiffeomorph p).contMDiffAt.continuousAt.comp
          (continuousAt_id.prodMk continuousAt_const)
      filter_upwards [h7 (hφ.isOpen_range.mem_nhds ⟨p', hp'.trans hp.symm⟩)] with x hx
      exact (hD _).1 ((invFun_eq hx).symm ▸ (hψD _).2 hp2)
    have h8 : mfderiv (𝓡 2) (𝓡 2) ((fun q => (invFun φ (ψ q)).2) ∘
        fun x => ((x, p.2) : CellModel 2 2)) p.1 = 0 := h6.mfderiv_eq.trans mfderiv_const
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L a)
      (h5.mfderiv.symm.trans h8)
  have h8 : MDifferentiableAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) (fun z => invFun ψ (f z)) y := by
    refine MDifferentiableAt.comp (I' := 𝓡∂ 4) (g := invFun ψ) y ?_ hfy
    rw [← hp]
    exact (hψ.isLocalDiffeomorphAt_invFun p).mdifferentiableAt (by simp)
  have h9 : (fun z => (invFun φ (f z)).2) =ᶠ[𝓝 y]
      (fun q => (invFun φ (ψ q)).2) ∘ fun z => invFun ψ (f z) := by
    filter_upwards [hfy.continuousAt (hψ.isOpen_range.mem_nhds ⟨p, hp⟩)] with z hz
    exact congrArg (fun q => (invFun φ q).2) (invFun_eq hz).symm
  have h10 : invFun ψ (f y) = p := by rw [← hp, leftInverse_invFun hψ.injective]
  subst h10
  have h12 := (h1.mfderivToContinuousLinearEquiv (by simp)).surjective
  intro w
  obtain ⟨⟨a, b⟩, hab⟩ := h12 ((0 : EuclideanSpace ℝ (Fin 2)), w)
  obtain ⟨v, hv⟩ := hs b
  let A : CellModel 2 2 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 2) (fun q => (invFun φ (ψ q)).2) (invFun ψ (f y))
  let B : EuclideanSpace ℝ (Fin 4) →L[ℝ] CellModel 2 2 :=
    mfderiv (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) (fun z => invFun ψ (f z)) y
  have hA : ∀ x, A x = (mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) (invFun φ ∘ ψ)
      (invFun ψ (f y)) x).2 :=
    fun x => congrArg (fun L : CellModel 2 2 →L[ℝ] EuclideanSpace ℝ (Fin 2) => L x) h2.mfderiv
  have hB : (B v).2 = b :=
    (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
      ((hasMFDerivAt_snd _).comp y h8.hasMFDerivAt).mfderiv).symm.trans hv
  have h13 : mfderiv (𝓡∂ 4) (𝓡 2) (fun z => (invFun φ (f z)).2) y v = A (B v) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
      (h9.mfderiv_eq.trans (h2.mdifferentiableAt.hasMFDerivAt.comp y h8.hasMFDerivAt).mfderiv)
  have h14 : A (a, b) = A (B v) := by
    rw [← sub_eq_zero, ← map_sub, show (a, b) - B v = (a - (B v).1, 0) from
      Prod.ext rfl (by simp [hB])]
    exact h3 _
  exact ⟨v, h13.trans (h14.symm.trans ((hA _).trans (congrArg Prod.snd hab)))⟩

/-! ### Thin tubes -/

/-- **Thin circle tubes.**  A positive local diffeomorphism near a circle, injective on it, is a
circle tube after it is pushed into a small neighbourhood of the circle. -/
theorem eventually_isCircleTube {T : CircleModel → M.carrier}
    (hd : ∀ θ, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T (0, θ))
    (hp : ∀ θ, modelOrientation.PreservesAt M.orientation T (0, θ))
    (hi : Injective fun θ => T (0, θ)) : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCircleTube M (thinCircle r T) := by
  set K : Set CircleModel := ({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ (univ : Set Circle) with hK
  have hKc : IsCompact K := isCompact_singleton.prod isCompact_univ
  have hK' : ∀ p ∈ K, p = ((0, p.2) : CircleModel) := fun p hp => Prod.ext hp.1 rfl
  have h1 : ∀ᶠ p in 𝓝ˢ K, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T p ∧
      modelOrientation.PreservesAt M.orientation T p := by
    refine eventually_nhdsSet_iff_forall.2 fun p hpK => ?_
    rw [hK' p hpK]
    obtain ⟨Φ, hΦ, hT⟩ := id (hd p.2)
    exact ((Φ.open_source.eventually_mem hΦ).mono fun q hq => ⟨Φ, hq, hT⟩).and
      ((hp p.2).eventually ((hd p.2).contMDiffAt.of_le (by simp)))
  obtain ⟨O, hO, hOi⟩ := InjOn.exists_mem_nhdsSet (f := T) (s := K)
    (fun p hp q hq h => by
      rw [hK' p hp, hK' q hq] at h ⊢
      rw [hi h]) hKc
    (fun p hpK => hK' p hpK ▸ (hd p.2).contMDiffAt.continuousAt) fun p hpK => by
      rw [hK' p hpK]
      obtain ⟨Φ, hΦ, hT⟩ := id (hd p.2)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun a ha b hb h =>
        Φ.injOn ha hb ((hT ha).symm.trans (h.trans (hT hb)))⟩
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ p : CircleModel, ‖p.1‖ < ε → (IsLocalDiffeomorphAt
      ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T p ∧ modelOrientation.PreservesAt M.orientation T p) ∧
      p ∈ O := by
    have h2 := h1.and (show ∀ᶠ p in 𝓝ˢ K, p ∈ O from hO)
    rw [hK, isCompact_singleton.nhdsSet_prod_eq isCompact_univ, nhdsSet_singleton, nhdsSet_univ,
      ← principal_univ, eventually_prod_principal_iff] at h2
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨ε, hε, fun p hp => h3 (by rwa [dist_zero_right]) p.2 trivial⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hs := isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 3)) hr.1
  have hT : ∀ p : CircleModel, (IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T
      (squash r p.1, p.2) ∧ modelOrientation.PreservesAt M.orientation T (squash r p.1, p.2)) ∧
      ((squash r p.1, p.2) : CircleModel) ∈ O := fun p =>
    hball _ ((norm_squash_lt hr.1 _).trans hr.2)
  refine ⟨fun p => IsLocalDiffeomorphAt.comp (g := T) (f := Prod.map (squash r) id) _ _
    ((hs p.1).prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2)) (hT p).1.1,
    fun p q h => ?_, fun p => ?_⟩
  · have h4 := hOi (hT p).2 (hT q).2 h
    exact Prod.ext (injective_squash hr.1 (Prod.ext_iff.1 h4).1) (Prod.ext_iff.1 h4).2
  · exact Manifold.Orientation.PreservesAt.comp (hT p).1.2
      (Manifold.Orientation.PreservesAt.prodMap (preserves_squash hr.1 p.1)
        (Surface.circleOrientation.preservesAt_id p.2)
        ((hs p.1).contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((hT p).1.1.contMDiffAt.mdifferentiableAt (by simp))
      (((hs p.1).prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
        p.2)).contMDiffAt.mdifferentiableAt (by simp))

/-- **The parity of a tube** is read from each thin circle tube. -/
theorem tubeParity_eq_zero_iff {T : CircleModel → M.carrier} {r : ℝ} (hr : 0 < r)
    (h : IsCircleTube M (thinCircle r T)) : tubeParity T = 0 ↔ h.IsGoodNull := by
  have h1 : tubeParity T = 0 ↔ ∃ r > 0, ∃ h : IsCircleTube M (thinCircle r T), h.IsGoodNull := by
    simp [tubeParity]
  exact h1.trans ⟨fun ⟨r', hr', h', hg⟩ => (h'.isGoodNull_thinCircle_iff hr' hr h).2 hg,
    fun hg => ⟨r, hr, h, hg⟩⟩

/-! ### The models of the two tubes -/

/-- The first two coordinates and the last one. -/
private def split : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (!₂[v 0, v 1], v 2)
      map_add' := fun v w => Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      map_smul' := fun c v => Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      invFun := fun p => !₂[p.1 0, p.1 1, p.2]
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun p => Prod.ext (by ext i; fin_cases i <;> rfl) rfl }

private theorem preserves_split : (Manifold.Orientation.euclidean 3).Preserves
    ((Manifold.Orientation.euclidean 2).prod Manifold.lineOrientation) split := fun x => by
  let σ := _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  let b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  let b₁ := (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let b₃ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := by
    simp
  have key : ∀ i, split (b₃ i) = ((b₂.prod b₁).reindex σ) (Fin.cast hn i) := fun i => by
    have h2 : ∀ j : Fin 2, split (EuclideanSpace.single j.castSucc 1) =
        (EuclideanSpace.single j 1, 0) := fun j => by
      fin_cases j <;> refine Prod.ext ?_ ?_
      · ext i; fin_cases i <;> simp [split]
      · simp [split]
      · ext i; fin_cases i <;> simp [split]
      · simp [split]
    have h3 : split (EuclideanSpace.single 2 1) = (0, 1) := by
      refine Prod.ext ?_ ?_
      · ext i; fin_cases i <;> simp [split]
      · simp [split]
    obtain ⟨a, ha⟩ := σ.surjective (Fin.cast hn i)
    have h6 : (i : ℕ) = σ a := congrArg Fin.val ha.symm
    rw [← ha, Basis.reindex_apply (b₂.prod b₁), Equiv.symm_apply_apply]
    rcases a with a | a
    · have h7 : b₃ i =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a).castSucc 1 := by
        have h8 : Fin.cast finrank_euclideanSpace_fin i =
            (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) a).castSucc :=
          Fin.ext (by simpa [σ, _root_.Orientation.finSumFinrankEquiv] using h6)
        rw [← h8]
        simp [b₃]
      rw [h7, h2]
      simp [b₂]
    · have h7 : b₃ i = EuclideanSpace.single 2 1 := by
        have h8 : Fin.cast finrank_euclideanSpace_fin i = (2 : Fin 3) :=
          Fin.ext (by
            have := a.2
            simp only [finrank_self] at this
            simpa [σ, _root_.Orientation.finSumFinrankEquiv, show (a : ℕ) = 0 by omega] using h6)
        rw [← h8]
        simp [b₃]
      rw [h7, h3]
      simp [b₁]
  refine Manifold.Orientation.preservesAt_of_basis hn b₃ (Basis.orientation_reindex _ _)
    ((b₂.prod b₁).reindex σ) ?_ fun i => ?_
  · exact (_root_.Orientation.prod_basis_orientation b₂ b₁).symm.trans
      (congrArg (fun o => _root_.Orientation.prod o b₁.orientation) (Basis.orientation_reindex _ _))
  · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := split
    have h := ((ContinuousLinearMap.fst ℝ _ ℝ).comp L).hasMFDerivAt (x := x) |>.prodMk
      (((ContinuousLinearMap.snd ℝ _ ℝ).comp L).hasMFDerivAt (x := x))
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ =>
      A (b₃ i)) h.mfderiv).trans (key i)

/-- The orientation of the model of the tube about a handle. -/
abbrev handleOrientation : Manifold.Orientation (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) HandleModel :=
  (Surface.circleOrientation.prod Surface.circleOrientation).prod (Manifold.Orientation.euclidean 2)

section Models

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H H' H'' : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] [TopologicalSpace H''] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''} {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold I' 1 Y] [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold I'' 1 Z] {o : Manifold.Orientation I X} {o' : Manifold.Orientation I' Y}
  {o'' : Manifold.Orientation I'' Z}

/-- A positive local diffeomorphism. -/
def IsPositive (o : Manifold.Orientation I X) (o' : Manifold.Orientation I' Y) (f : X → Y) :
    Prop :=
  IsLocalDiffeomorph I I' ∞ f ∧ o.Preserves o' f

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
theorem IsPositive.comp {g : Y → Z} {f : X → Y} (hg : IsPositive o' o'' g)
    (hf : IsPositive o o' f) : IsPositive o o'' (g ∘ f) :=
  ⟨fun x => (hf.1 x).comp _ _ (hg.1 _), fun x => (hg.2 _).comp (hf.2 x)
    ((hg.1 _).mdifferentiableAt (by simp)) ((hf.1 x).mdifferentiableAt (by simp))⟩

theorem IsPositive.id_prodMap {f : Y → Z} (hf : IsPositive o' o'' f) :
    IsPositive (o.prod o') (o.prod o'') (Prod.map id f) :=
  ⟨fun p => ((Diffeomorph.refl I X ∞).isLocalDiffeomorph p.1).prodMap (hf.1 p.2),
    fun p => Manifold.Orientation.PreservesAt.prodMap (o.preservesAt_id p.1) (hf.2 p.2)
      mdifferentiableAt_id ((hf.1 p.2).mdifferentiableAt (by simp))⟩

theorem IsPositive.prodMap_id {f : Y → Z} (hf : IsPositive o' o'' f) :
    IsPositive (o'.prod o) (o''.prod o) (Prod.map f id) :=
  ⟨fun p => (hf.1 p.1).prodMap ((Diffeomorph.refl I X ∞).isLocalDiffeomorph p.2),
    fun p => Manifold.Orientation.PreservesAt.prodMap (hf.2 p.1) (o.preservesAt_id p.2)
      ((hf.1 p.1).mdifferentiableAt (by simp)) mdifferentiableAt_id⟩

end Models

private theorem isPositive_split : IsPositive (Manifold.Orientation.euclidean 3)
    ((Manifold.Orientation.euclidean 2).prod Manifold.lineOrientation) split := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := split
  let L' : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := split.symm
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ EuclideanSpace ℝ (Fin 2) × ℝ :=
    { toEquiv := split.toLinearEquiv.toEquiv
      contMDiff_toFun := ((ContinuousLinearMap.fst ℝ _ ℝ).comp L).contMDiff.prodMk
        ((ContinuousLinearMap.snd ℝ _ ℝ).comp L).contMDiff
      contMDiff_invFun := by
        refine (((L'.comp (ContinuousLinearMap.inl ℝ _ ℝ)).contMDiff.comp contMDiff_fst).add
          ((L'.comp (ContinuousLinearMap.inr ℝ _ ℝ)).contMDiff.comp contMDiff_snd)).congr
            fun p => ?_
        show L' p = L' (p.1, 0) + L' (0, p.2)
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add] }
  exact ⟨Φ.isLocalDiffeomorph, preserves_split⟩

private theorem isPositive_assoc : IsPositive
    (((Manifold.Orientation.euclidean 2).prod Manifold.lineOrientation).prod
      Surface.circleOrientation)
    ((Manifold.Orientation.euclidean 2).prod
      (Manifold.lineOrientation.prod Surface.circleOrientation))
    (Equiv.prodAssoc _ _ _) :=
  let Φ : ((EuclideanSpace ℝ (Fin 2) × ℝ) × Circle)
      ≃ₘ^∞⟮((𝓡 2).prod 𝓘(ℝ, ℝ)).prod (𝓡 1), (𝓡 2).prod (𝓘(ℝ, ℝ).prod (𝓡 1))⟯
        EuclideanSpace ℝ (Fin 2) × ℝ × Circle :=
    { toEquiv := Equiv.prodAssoc _ _ _
      contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
      contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd) }
  ⟨Φ.isLocalDiffeomorph, Manifold.Orientation.preserves_prodAssoc _ _ _⟩

private theorem isPositive_exchange : IsPositive ((Manifold.Orientation.euclidean 2).prod
    (Surface.circleOrientation.prod Surface.circleOrientation)) handleOrientation Prod.swap :=
  ⟨(Diffeomorph.prodComm _ _ _ _ ∞).isLocalDiffeomorph,
    Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simp; decide)⟩

theorem isPositive_exp : IsPositive Manifold.lineOrientation Surface.circleOrientation Circle.exp :=
  ⟨Manifold.isLocalDiffeomorph_circleExp, Surface.preserves_circleExp⟩

/-- The model of the second tube of a handle. -/
theorem isPositive_secondModel : IsPositive modelOrientation handleOrientation
    (secondTube (id : HandleModel → HandleModel)) :=
  ((isPositive_exchange.comp isPositive_exp.prodMap_id.id_prodMap).comp isPositive_assoc).comp
    isPositive_split.prodMap_id

/-- The model of the first tube of a handle. -/
theorem isPositive_firstModel : IsPositive modelOrientation handleOrientation
    (firstTube (id : HandleModel → HandleModel)) := by
  have h1 : IsPositive Manifold.lineOrientation (-Manifold.lineOrientation) fun t : ℝ => -t :=
    ⟨(ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph, fun t =>
      Manifold.Orientation.preservesAt_neg_real_of_deriv_neg rfl rfl (by simp)⟩
  have h2 : IsPositive (-Manifold.lineOrientation) (-Surface.circleOrientation) Circle.exp :=
    ⟨isPositive_exp.1, fun t => (isPositive_exp.2 t).neg⟩
  have h3 : IsPositive ((-Surface.circleOrientation).prod Surface.circleOrientation)
      (Surface.circleOrientation.prod Surface.circleOrientation) Prod.swap := by
    refine ⟨(Diffeomorph.prodComm _ _ _ _ ∞).isLocalDiffeomorph, fun p => ?_⟩
    have h := (Manifold.Orientation.reverses_prod_swap_of_odd Surface.circleOrientation
      Surface.circleOrientation (by simp) p).neg
    rwa [Manifold.Orientation.neg_neg, ← Manifold.Orientation.neg_prod] at h
  exact ((isPositive_exchange.comp (h3.comp (h2.comp h1).prodMap_id).id_prodMap).comp
    isPositive_assoc).comp isPositive_split.prodMap_id

/-- The core of the first tube is the first circle. -/
theorem firstTube_zero {X : Type*} (e : HandleModel → X) (θ : Circle) :
    firstTube e (0, θ) = e ((θ, 1), 0) := by
  have h : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
  simp [firstTube, h]

/-- The core of the second tube is the second circle. -/
theorem secondTube_zero {X : Type*} (e : HandleModel → X) (θ : Circle) :
    secondTube e (0, θ) = e ((1, θ), 0) := by
  have h : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
  simp [secondTube, h]

namespace IsHandle

variable {f : M.carrier → N.carrier} {D : Set N.carrier} {e : HandleModel → M.carrier}

end IsHandle

end HandleCalculus.Gompf
