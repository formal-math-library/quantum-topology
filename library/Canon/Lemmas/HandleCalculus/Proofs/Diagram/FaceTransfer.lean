/-
A face of a trisection read in a side of a middle surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.TubeField
import Canon.Trisection.Proofs.Standard.SideSystems

/-!
# A face read in a side with a collar

A face of a trisection is an immersed smooth handlebody bounded by the surface.  So it is the
image of any smooth handlebody of the same genus with a collar of its frontier, by a map which is
a diffeomorphism of that frontier onto the surface of a sector tube.

* `HandleCalculus.IsSectorTube.exists_faceTransfer`.
-/

open Set Function Topology Filter Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Canon Manifold3 Surface.StandardModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {T : Fin 3 → Set M} {Φ : S × EuclideanSpace ℝ (Fin 2) → M}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]
  {C : F × ℝ → N} {V : Set N} {g : ℕ}

omit [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ F] in
/-- The model coordinates of the middle of a collar. -/
theorem exists_frontierCoordinate {f : EuclideanSpace ℝ (Fin 3) → N}
    (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g))
    (hinj : InjOn f (smoothHandlebody g)) (hC : IsSideCollar C V)
    (hV : closure V = f '' smoothHandlebody g) :
    ∃ q : F → EuclideanSpace ℝ (Fin 3), ContMDiff (𝓡 2) (𝓡 3) ∞ q ∧
      (∀ p, q p ∈ frontier (smoothHandlebody g) ∧ f (q p) = C (p, 0)) ∧
      ∀ v ∈ frontier (smoothHandlebody g), ∃ p, q p = v := by
  have hfr := Standard.frontier_eq_range hC hV
  rw [IsSmoothHandlebody.frontier_eq hf hinj] at hfr
  have hcar : carrier g ⊆ smoothHandlebody g :=
    frontier_smoothHandlebody g ▸ (isClosed_smoothHandlebody g).frontier_subset
  set q : F → EuclideanSpace ℝ (Fin 3) :=
    fun p => invFunOn f (smoothHandlebody g) (C (p, 0))
  have hqe : ∀ p v, v ∈ carrier g → f v = C (p, 0) → q p = v := fun p v hv e => by
    show invFunOn f _ (C (p, 0)) = v
    rw [← e, hinj.leftInvOn_invFunOn (hcar hv)]
  have hq : ∀ p, q p ∈ carrier g ∧ f (q p) = C (p, 0) := fun p => by
    obtain ⟨v, hv, e⟩ := hfr.ge (mem_range_self p)
    exact hqe p v hv e ▸ ⟨hv, e⟩
  refine ⟨q, fun p₀ => ?_, fun p => ⟨frontier_smoothHandlebody g ▸ (hq p).1, (hq p).2⟩,
    fun v hv => ?_⟩
  · have hCs : ContMDiff (𝓡 2) (𝓡 3) ∞ fun p => C (p, 0) :=
      hC.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have hqc : Continuous q :=
      (Standard.continuousOn_invFunOn hf hinj).comp_continuous hCs.continuous fun p =>
        (hq p).2 ▸ mem_image_of_mem f (hcar (hq p).1)
    obtain ⟨Θ, hΘ, he⟩ := hf ⟨q p₀, hcar (hq p₀).1⟩
    have hev : ∀ᶠ p in 𝓝 p₀, q p ∈ Θ.source :=
      hqc.continuousAt.eventually (Θ.open_source.mem_nhds hΘ)
    have hmem : C (p₀, 0) ∈ Θ.target := by
      rw [← (hq p₀).2, he hΘ]
      exact Θ.map_source' hΘ
    refine (((Θ.contMDiffOn_invFun _ hmem).contMDiffAt (Θ.open_target.mem_nhds hmem)).comp p₀
      hCs.contMDiffAt).congr_of_eventuallyEq (hev.mono fun p hp => ?_)
    show q p = Θ.toPartialEquiv.symm (C (p, 0))
    rw [← (hq p).2, he hp]
    exact (Θ.toPartialEquiv.left_inv hp).symm
  · rw [frontier_smoothHandlebody] at hv
    obtain ⟨p, e⟩ := hfr.le (mem_image_of_mem f hv)
    exact ⟨p, hqe p v hv e.symm⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ F] in
/-- The coordinates have injective differentials. -/
theorem injective_mfderiv_frontierCoordinate {f : EuclideanSpace ℝ (Fin 3) → N}
    (hC : IsSideCollar C V) {q : F → EuclideanSpace ℝ (Fin 3)}
    (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g))
    (hq : ContMDiff (𝓡 2) (𝓡 3) ∞ q)
    (hqe : ∀ p, q p ∈ frontier (smoothHandlebody g) ∧ f (q p) = C (p, 0)) (p : F) :
    Injective (mfderiv (𝓡 2) (𝓡 3) q p) := by
  have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) f (q p) :=
    (hf ⟨q p, (isClosed_smoothHandlebody g).frontier_subset (hqe p).1⟩).contMDiffAt.mdifferentiableAt
      (by simp)
  have e1 := mfderiv_comp p hfd (hq.mdifferentiableAt (by simp))
  have e2 := mfderiv_comp p (f := fun p : F => (p, (0 : ℝ))) (g := C)
    (hC.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have e3 := ((hasMFDerivAt_id (I := 𝓡 2) p).prodMk
    (hasMFDerivAt_const (I' := 𝓘(ℝ)) (0 : ℝ) p)).mfderiv
  rw [show f ∘ q = C ∘ fun p : F => (p, (0 : ℝ)) from funext fun p => (hqe p).2, e2] at e1
  intro v w hvw
  let G : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (p, 0)
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) f (q p)
  have key : ∀ x : EuclideanSpace ℝ (Fin 2), G (x, 0) = B (mfderiv (𝓡 2) (𝓡 3) q p x) :=
    fun x => by
      have e := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L x) e1
      refine Eq.trans ?_ e
      exact congrArg G (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) × ℝ => L x) e3).symm
  exact congrArg Prod.fst (((hC.isLocalDiffeomorph (p, 0)).bijective_mfderiv (by simp)).1
    ((key v).trans ((congrArg B hvw).trans (key w).symm)))

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- **The transfer.**  A face is the image of a handlebody of the same genus with a collar, by a
map which is a diffeomorphism of the middle of the collar onto the surface. -/
theorem IsSectorTube.exists_faceTransfer (h : IsSectorTube T Φ) {A : Set M}
    {u : EuclideanSpace ℝ (Fin 3) → M} {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hHU : smoothHandlebody g ⊆ U) (hu : ContMDiffOn (𝓡 3) (𝓡 4) ∞ u U)
    (himm : ∀ x ∈ smoothHandlebody g, Injective (mfderiv (𝓡 3) (𝓡 4) u x))
    (hui : InjOn u (smoothHandlebody g)) (himg : u '' smoothHandlebody g = A)
    (hufr : u '' frontier (smoothHandlebody g) = ⋂ c', T c')
    {f : EuclideanSpace ℝ (Fin 3) → N}
    (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g))
    (hinj : InjOn f (smoothHandlebody g)) (hC : IsSideCollar C V)
    (hV : closure V = f '' smoothHandlebody g) :
    ∃ (α : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (θ : N → M), ContinuousOn θ (closure V) ∧ InjOn θ (closure V) ∧
      θ '' closure V = A ∧ (∀ p, θ (C (p, 0)) = Φ (α p, 0)) ∧
      ∀ x ∈ closure V, θ x ∈ ⋂ c', T c' ↔ x ∈ range fun p => C (p, 0) := by
  set H := smoothHandlebody g
  have hfrH : frontier H ⊆ H := (isClosed_smoothHandlebody g).frontier_subset
  obtain ⟨q, hq, hqe, hqs⟩ := exists_frontierCoordinate hf hinj hC hV
  have hex : ∀ p, ∃ y : S, Φ (y, 0) = u (q p) := fun p => by
    obtain ⟨⟨y, w⟩, ⟨-, hw⟩, e⟩ :=
      (hufr.trans h.iInter_eq).le (mem_image_of_mem u (hqe p).1)
    obtain rfl : w = 0 := hw
    exact ⟨y, e⟩
  choose α hα using hex
  have hαs : ContMDiff (𝓡 2) (𝓡 2) ∞ α := fun p₀ => by
    have : Nonempty S := ⟨α p₀⟩
    have hus : ContMDiffAt (𝓡 2) (𝓡 4) ∞ (fun p => u (q p)) p₀ :=
      (hu.contMDiffAt (hU.mem_nhds (hHU (hfrH (hqe p₀).1)))).comp p₀ (hq p₀)
    refine (contMDiffAt_fst.comp p₀ ((h.contMDiffOn_symm.contMDiffAt
      (h.isOpenEmbedding.isOpen_range.mem_nhds ⟨_, hα p₀⟩)).comp p₀ hus)).congr_of_eventuallyEq
        (Eventually.of_forall fun p => ?_)
    show α p = ((h.isOpenEmbedding.toOpenPartialHomeomorph Φ).symm (u (q p))).1
    rw [← hα p, h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hbij : Bijective α := by
    refine ⟨fun p p' e => ?_, fun y => ?_⟩
    · have : u (q p) = u (q p') := by rw [← hα, ← hα, e]
      have e' := hui (hfrH (hqe p).1) (hfrH (hqe p').1) this
      exact congrArg Prod.fst (hC.injective (a₁ := (p, 0)) (a₂ := (p', 0))
        (by rw [← (hqe p).2, ← (hqe p').2, e']))
    · obtain ⟨v, hv, e⟩ := (hufr.trans h.iInter_eq).ge
        (⟨(y, 0), ⟨mem_univ _, rfl⟩, rfl⟩ : Φ (y, 0) ∈ Φ '' (univ ×ˢ {0}))
      obtain ⟨p, rfl⟩ := hqs v hv
      exact ⟨p, congrArg Prod.fst (h.isOpenEmbedding.injective ((hα p).trans e))⟩
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ α := fun p => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem hαs.contMDiffOn ?_
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) α p
    have hi : Injective D := fun v w hvw => by
      have hud : MDifferentiableAt (𝓡 3) (𝓡 4) u (q p) :=
        (hu.contMDiffAt (hU.mem_nhds (hHU (hfrH (hqe p).1)))).mdifferentiableAt (by simp)
      have e1 := mfderiv_comp p hud (hq.mdifferentiableAt (by simp))
      have e2 := mfderiv_comp p (f := α) (g := fun y : S => Φ (y, 0))
        ((h.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (hαs.mdifferentiableAt (by simp))
      rw [show (fun y : S => Φ (y, 0)) ∘ α = u ∘ q from funext hα, e1] at e2
      refine injective_mfderiv_frontierCoordinate hC hf hq hqe p
        (himm _ (hfrH (hqe p).1) ?_)
      have ev := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v) e2
      have ew := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L w) e2
      exact ev.trans ((congrArg (mfderiv (𝓡 2) (𝓡 4) (fun y : S => Φ (y, 0)) (α p)) hvw).trans
        ew.symm)
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))).1 hi⟩
  set θ := u ∘ invFunOn f H
  have hθ : ∀ v ∈ H, θ (f v) = u v := fun v hv => congrArg u (hinj.leftInvOn_invFunOn hv)
  refine ⟨hloc.diffeomorphOfBijective hbij, θ, ?_, ?_, ?_, fun p => ?_, ?_⟩
  · rw [hV]
    exact (hu.continuousOn.mono hHU).comp (Standard.continuousOn_invFunOn hf hinj)
      fun y hy => invFunOn_mem hy
  · rw [hV]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [hθ a ha, hθ b hb] at e
    rw [hui ha hb e]
  · rw [hV, image_image, ← himg]
    exact image_congr hθ
  · show θ (C (p, 0)) = Φ (α p, 0)
    rw [← (hqe p).2, hθ _ (hfrH (hqe p).1), hα]
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := hV.le hx
    rw [hθ v hv, ← hufr]
    constructor
    · rintro ⟨w, hw, e⟩
      obtain rfl := hui (hfrH hw) hv e
      obtain ⟨p, rfl⟩ := hqs w hw
      exact ⟨p, (hqe p).2.symm⟩
    · rintro ⟨p, e⟩
      have : v = q p := hinj hv (hfrH (hqe p).1) (e.symm.trans (hqe p).2.symm)
      exact ⟨v, this ▸ (hqe p).1, rfl⟩

end HandleCalculus
