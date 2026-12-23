/-
The equations of the two factors of a triangle in a block.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.SplitTriple
import Canon.Lemmas.FloerAnalysis.HS.TriangleProduct

/-!
# Triangles in the block

A map of the disc into the block is smooth exactly when its two factors are, and its derivative
is the image of theirs under the derivative of gluing.  Hence, for a split triple, the further
factor of a holomorphic triangle in the block is holomorphic for the complex structure, and, for a
block of triangles, a triangle of the piece with the thin triangles is holomorphic and the first
factor is holomorphic for the structures of the piece where the second is the product of the thin
triangles.  On a connected part of the boundary the two factors stay on the tori of the factors.

## Main results

* `FloerTheory.BorderedUniqueness.IsTriangleBlock.isHolomorphic_glueTriangle`: gluing.
* `FloerTheory.BorderedUniqueness.IsSplitTriple.isHolomorphic_right`: the further factor.
* `FloerTheory.BorderedUniqueness.IsTriangleBlock.isHolomorphic_left`: the first factor.
* `FloerTheory.BorderedUniqueness.IsTorusBlock.mem_of_isPreconnected`: the boundary.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Torus

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The torus of compact sets is closed in a Hausdorff symmetric product. -/
theorem isClosed_torus_of_isCompact [T2Space (SymmetricProductSpace S d)] {a : Fin d → Set S}
    (ha : ∀ k, IsCompact (a k)) : IsClosed (torus a) := by
  refine (show torus a = SymmetricProductSpace.mk '' Set.pi univ a from ?_) ▸
    ((isCompact_univ_pi ha).image mk.continuous).isClosed
  ext s
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, fun k _ => hp k, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, fun k => hp k trivial, rfl⟩

variable {S' : Type*} [TopologicalSpace S'] {m : ℕ} {e : OpenPartialHomeomorph S S'} {U : Set S'}
  {a : Fin d → Set S} {α : Fin m → Set S'} {A : Fin (d + m) → Set S'}
  {Z : Set (SymmetricProductSpace S' m)} {X : Type*} [TopologicalSpace X]

/-- **The boundary of a map into the block.**  A connected family of tuples of the block on the
torus whose further tuple is once on the torus of the further circles stays on the product. -/
theorem IsTorusBlock.mem_of_isPreconnected (h : IsTorusBlock e U a α A Z)
    (hα : IsClosed (torus α)) {L : Set X} (hL : IsPreconnected L)
    {f : X → SymmetricProductSpace S d} {g : X → SymmetricProductSpace S' m} (hg : Continuous g)
    (hm : ∀ z, (f z, g z) ∈ blockPairs e U) (hA : ∀ z ∈ L, gluePair e (f z, g z) ∈ torus A)
    {z₀ : X} (hz₀ : z₀ ∈ L) (h₀ : g z₀ ∈ torus α) {z : X} (hz : z ∈ L) :
    f z ∈ torus a ∧ g z ∈ torus α := by
  refine (h.gluePair_mem_iff (hm z) fun hZ => ?_).1 (hA z hz)
  obtain ⟨x, -, hxα, hxZ⟩ := isPreconnected_closed_iff.1 hL (g ⁻¹' torus α) (g ⁻¹' Z)
    (hα.preimage hg) (h.isClosed.preimage hg)
    (fun x hx => (h.subset _ (hm x).1 (hm x).2 (hA x hx)).imp (fun h' => h'.2) id)
    ⟨z₀, hz₀, h₀⟩ ⟨z, hz, hZ⟩
  exact disjoint_left.1 h.disjoint hxZ hxα

end Torus

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d m : ℕ} {e : OpenPartialHomeomorph S S'} {U : Set S'}

section Smooth

variable (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
  (hU : IsOpen U) (hd : Disjoint e.target U)
  {f : ℂ → SymmetricProductSpace S d × SymmetricProductSpace S' m} {z : ℂ}

include he hes hU hd

/-- Gluing is smooth on the block. -/
theorem contMDiffAt_gluePair {q : SymmetricProductSpace S d × SymmetricProductSpace S' m}
    (hq : q ∈ blockPairs e U) :
    ContMDiffAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ) ∞
      (gluePair e) q := by
  have hm : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (Stab.mapPoints d e) q.1 :=
    (Stab.contMDiffOn_mapPoints_real he hes).contMDiffAt
      ((Stab.mapPoints d e).open_source.mem_nhds hq.1)
  have hΘ := (Stab.contMDiffOn_blockChart_real (a := d) (b := m) e.open_target hU hd).contMDiffAt
    ((Stab.blockChart (a := d) (b := m) e.open_target hU hd).open_source.mem_nhds
      (x := (Stab.mapPoints d e q.1, q.2)) ⟨(Stab.mapPoints d e).map_source hq.1, hq.2⟩)
  exact hΘ.comp q ((hm.comp q contMDiffAt_fst).prodMk contMDiffAt_snd)

/-- The factors of a smooth map into the block are smooth. -/
theorem contMDiffAt_of_gluePair_comp (hf : ∀ y, f y ∈ blockPairs e U)
    (h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) ∞ (fun y => gluePair e (f y)) z) :
    ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) ∞ f z := by
  set Θ := Stab.blockChart (a := d) (b := m) e.open_target hU hd
  set M := Stab.mapPoints d e
  have hsrc : ∀ y, (M (f y).1, (f y).2) ∈ Θ.source := fun y => ⟨M.map_source (hf y).1, (hf y).2⟩
  have hsym := ((Stab.contMDiffOn_blockChart_symm_real (a := d) (b := m) e.open_target hU
    hd).contMDiffAt (Θ.open_target.mem_nhds (x := Θ (M (f z).1, (f z).2))
      (Θ.map_source (hsrc z)))).comp z h
  have hm : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ M.symm
      ((Θ.symm ∘ fun y => gluePair e (f y)) z).1 :=
    (Stab.contMDiffOn_mapPoints_symm_real he hes).contMDiffAt
      (M.open_target.mem_nhds (by
        show (Θ.symm (Θ (M (f z).1, (f z).2))).1 ∈ M.target
        rw [Θ.left_inv (hsrc z)]
        exact M.map_source (hf z).1))
  refine ((hm.comp z (contMDiffAt_fst.comp z hsym)).prodMk
    (contMDiffAt_snd.comp z hsym)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  show f y = (M.symm (Θ.symm (Θ (M (f y).1, (f y).2))).1, (Θ.symm (Θ (M (f y).1, (f y).2))).2)
  rw [Θ.left_inv (hsrc y), M.left_inv (hf y).1]

/-- The derivative of a map into the block. -/
theorem mfderiv_gluePair_comp
    (h : MDifferentiableAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) f z)
    (hz : f z ∈ blockPairs e U) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) (fun y => gluePair e (f y)) z v =
      mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ) (gluePair e) (f z)
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y => (f y).1) z v,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) (fun y => (f y).2) z v) :
            (Fin d → ℂ) × (Fin m → ℂ)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y => (f y).1) z := h.fst
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) (fun y => (f y).2) z := h.snd
  have hh := HasMFDerivAt.comp z
    ((contMDiffAt_gluePair he hes hU hd hz).mdifferentiableAt (by simp)).hasMFDerivAt
    (h1.hasMFDerivAt.prodMk h2.hasMFDerivAt)
  exact DFunLike.congr_fun (hh.mfderiv :) v

end Smooth

section Triangles

variable {a b c : Fin d → Circle → S} {k' : ℕ} {wR : Fin k' → S}
  {A B C : Fin (d + m) → Circle → S'} {k : ℕ} {w : Fin k → S'}
  {α β γ : Fin m → Circle → S'} {xL yL vL : Fin m → S'}
  {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
  {KR : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + m))}
  {u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' m)}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S']
  [ChartedSpace ℂ S'] in
/-- The extension of a glued map to the plane. -/
theorem diskExtension_gluePair (hu : ∀ z, gluePair e (u₁ z, u₂ z) = u z) :
    diskExtension u = fun z => gluePair e (diskExtension u₁ z, diskExtension u₂ z) := by
  funext z
  simp only [diskExtension]
  split_ifs <;> exact (hu _).symm

/-- The product of the thin triangles is holomorphic for the complex structure. -/
theorem IsThinTriangles.isHolomorphicDisk_thinPart {P : Set S'}
    (h : IsThinTriangles U P α β γ xL yL vL Ψ) :
    IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) StandardDisk.smulI (thinPart Ψ) := by
  obtain ⟨f, hf, hol⟩ := exists_productDisc (Ψ := fun k => diskExtension (Ψ k))
    (fun k => MultiplicityUnique.continuousOn_diskExtension (Ψ k)) h.holomorphic
  obtain rfl : f = thinPart Ψ := ContinuousMap.ext fun z => by
    simp only [hf, thinPart_apply, Pinch.diskExtension_coe]
  exact hol

/-- The product of the thin triangles is a triangle of the further tori. -/
theorem IsThinTriangles.isWhitneyTriangle_thinPart {P : Set S'}
    (h : IsThinTriangles U P α β γ xL yL vL Ψ) :
    IsWhitneyTriangle (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (SymmetricProductSpace.mk xL) (SymmetricProductSpace.mk yL) (SymmetricProductSpace.mk vL)
      (thinPart Ψ) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz hre => ⟨_, fun k => (h.triangle k).2.2.2.1 z hz hre, rfl⟩,
    fun z hz hre him => ⟨_, fun k => (h.triangle k).2.2.2.2.1 z hz hre him, rfl⟩,
    fun z hz hre him => ⟨_, fun k => (h.triangle k).2.2.2.2.2 z hz hre him, rfl⟩⟩
  · simp only [thinPart_apply, fun k => (h.triangle k).1 z hz]
  · simp only [thinPart_apply, fun k => (h.triangle k).2.1 z hz]
  · simp only [thinPart_apply, fun k => (h.triangle k).2.2.1 z hz]

section Split

variable (h : IsSplitTriple e U a b c A B C α β γ J)
include h

variable (hm : ∀ z, (u₁ z, u₂ z) ∈ blockPairs e U) (hu : ∀ z, gluePair e (u₁ z, u₂ z) = u z)
  (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) ∞ (diskExtension u) (ball 0 1))
include hm hu hsm

/-- The factors of a smooth map into the block are smooth inside. -/
theorem IsSplitTriple.contMDiffAt_factors {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) ∞
      (fun y => (diskExtension u₁ y, diskExtension u₂ y)) z := by
  refine contMDiffAt_of_gluePair_comp h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjointU
    (fun y => ?_) (diskExtension_gluePair hu ▸ hsm.contMDiffAt (isOpen_ball.mem_nhds hz))
  simp only [diskExtension]
  split_ifs <;> exact hm _

variable (hhol : ∀ z ∈ ball (0 : ℂ) 1,
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) (diskExtension u) z Complex.I =
    J z (diskExtension u z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) (diskExtension u) z (1 : ℂ)))
include hhol

/-- **The further factor is holomorphic for the complex structure.** -/
theorem IsSplitTriple.isHolomorphic_right :
    IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) StandardDisk.smulI u₂ := by
  refine ⟨fun z hz => (h.contMDiffAt_factors hm hu hsm hz).snd.contMDiffWithinAt,
    fun z hz => ?_⟩
  set f : ℂ → SymmetricProductSpace S d × SymmetricProductSpace S' m :=
    fun y => (diskExtension u₁ y, diskExtension u₂ y)
  have hz' := ball_subset_closedBall hz
  have hfz : f z ∈ blockPairs e U := by
    simpa only [f, diskExtension, dif_pos hz'] using hm ⟨z, hz'⟩
  obtain ⟨J₁, hJ₁⟩ := h.triangular z hz (f z).2 hfz.2
  have hmd := (h.contMDiffAt_factors hm hu hsm hz).mdifferentiableAt (by simp)
  have heq := hhol z hz
  rw [diskExtension_gluePair hu,
    mfderiv_gluePair_comp h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjointU hmd hfz,
    mfderiv_gluePair_comp h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjointU hmd hfz] at heq
  exact congrArg Prod.snd ((hasMFDerivAt_gluePair h.contMDiffOn h.contMDiffOn_symm h.isOpen
    h.disjointU hfz.1 hfz.2).2.1
      (heq.trans (hJ₁ 0 ⟨le_rfl, zero_le_one⟩ (f z) hfz.1 rfl _ _)))

end Split

variable (h : IsTriangleBlock e U a b c wR A B C w α β γ xL yL vL Ψ KR J)
include h

omit u u₂ in
/-- **A triangle of the piece with the thin triangles is holomorphic.** -/
theorem IsTriangleBlock.isHolomorphic_glueTriangle (hs : ∀ z, ∀ r ∈ points (u₁ z), r ∈ e.source)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u₁) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z Complex.I =
        KR z (diskExtension u₁ z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z (1 : ℂ))) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) ∞ (diskExtension (glueTriangle e Ψ u₁))
        (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) (diskExtension (glueTriangle e Ψ u₁)) z Complex.I =
          J z (diskExtension (glueTriangle e Ψ u₁) z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) (diskExtension (glueTriangle e Ψ u₁)) z
              (1 : ℂ)) := by
  obtain ⟨hts, hth⟩ := h.thin.isHolomorphicDisk_thinPart
  obtain ⟨O, hO, hgraph, hprod⟩ := h.product
  set f : ℂ → SymmetricProductSpace S d × SymmetricProductSpace S' m :=
    fun z => (diskExtension u₁ z, diskExtension (thinPart Ψ) z)
  have hmem : ∀ z, f z ∈ blockPairs e U := fun z => by
    simp only [f, diskExtension]
    split_ifs <;> exact ⟨hs _, points_thinPart_subset h.thin.mem _⟩
  rw [diskExtension_gluePair (u := glueTriangle e Ψ u₁) fun z => (glueTriangle_apply hs z).symm]
  have hf : ∀ z ∈ ball (0 : ℂ) 1,
      ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) ∞ f z := fun z hz =>
    (hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).prodMk
      (hts.contMDiffAt (isOpen_ball.mem_nhds hz))
  refine ⟨fun z hz => ((contMDiffAt_gluePair h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjointU
    (hmem z)).comp z (hf z hz)).contMDiffWithinAt, fun z hz => ?_⟩
  have hmd := (hf z hz).mdifferentiableAt (by simp)
  have hO' : ((z, (f z).2) : ℂ × SymmetricProductSpace S' m) ∈ O := by
    simpa only [f, diskExtension, dif_pos (ball_subset_closedBall hz)] using
      hgraph ⟨z, ball_subset_closedBall hz⟩
  have hzp : z ∈ puncturedTriangle := by
    refine ⟨ball_subset_closedBall hz, fun hv => ?_⟩
    rcases hv with rfl | rfl | rfl <;> simp at hz
  rw [mfderiv_gluePair_comp h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjointU hmd (hmem z),
    mfderiv_gluePair_comp h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjointU hmd (hmem z)]
  refine Eq.trans ?_ (hprod z hzp 0 ⟨le_rfl, zero_le_one⟩ (f z) (hmem z).1
    ⟨hO', (hmem z).2⟩ _ _).symm
  congr 1
  exact Prod.ext (hhol z hz) (hth z hz)

variable (hm : ∀ z, (u₁ z, u₂ z) ∈ blockPairs e U) (hu : ∀ z, gluePair e (u₁ z, u₂ z) = u z)
  (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) ∞ (diskExtension u) (ball 0 1))
  (hhol : ∀ z ∈ ball (0 : ℂ) 1,
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) (diskExtension u) z Complex.I =
      J z (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) (diskExtension u) z (1 : ℂ)))
include hm hu hsm hhol

/-- **The first factor is holomorphic for the structures of the piece** where the further one is
the product of the thin triangles. -/
theorem IsTriangleBlock.isHolomorphic_left (ht : u₂ = thinPart Ψ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u₁) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z Complex.I =
          KR z (diskExtension u₁ z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z (1 : ℂ)) := by
  refine ⟨fun z hz => (h.isSplitTriple.contMDiffAt_factors hm hu hsm hz).fst.contMDiffWithinAt,
    fun z hz => ?_⟩
  obtain ⟨hth, hte⟩ := h.thin.isHolomorphicDisk_thinPart
  obtain ⟨O, -, hgraph, hprod⟩ := h.product
  set f : ℂ → SymmetricProductSpace S d × SymmetricProductSpace S' m :=
    fun y => (diskExtension u₁ y, diskExtension u₂ y)
  have hz' := ball_subset_closedBall hz
  have hfz : f z ∈ blockPairs e U := by
    simpa only [f, diskExtension, dif_pos hz'] using hm ⟨z, hz'⟩
  have hO : ((z, (f z).2) : ℂ × SymmetricProductSpace S' m) ∈ O := by
    simpa only [f, ht, diskExtension, dif_pos hz'] using hgraph ⟨z, hz'⟩
  have hzp : z ∈ puncturedTriangle := by
    refine ⟨hz', fun hv => ?_⟩
    rcases hv with rfl | rfl | rfl <;> simp at hz
  have hmd := (h.isSplitTriple.contMDiffAt_factors hm hu hsm hz).mdifferentiableAt (by simp)
  have heq := hhol z hz
  rw [diskExtension_gluePair hu,
    mfderiv_gluePair_comp h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjointU hmd hfz,
    mfderiv_gluePair_comp h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjointU hmd hfz] at heq
  exact congrArg Prod.fst ((hasMFDerivAt_gluePair h.contMDiffOn h.contMDiffOn_symm h.isOpen
    h.disjointU hfz.1 hfz.2).2.1
      (heq.trans (hprod z hzp 0 ⟨le_rfl, zero_le_one⟩ (f z) hfz.1 ⟨hO, hfz.2⟩ _ _)))

end Triangles

end FloerTheory.BorderedUniqueness

end
