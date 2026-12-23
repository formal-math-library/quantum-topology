/-
Families at the gates of two closed bands with one walk.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.GateFamily
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.SqueezeMap
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.TurnChart
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Walk

/-!
# The zones of two closed bands with one walk

Two closed bands of period one with one walk, whose cross fields are on one side at the base
point, are, squeezed, joined near every gate by families of bands; the base point is a gate.

## Main definitions

* `FurtherTheory.ColouredRelUnique.IsLoopPair`.

## Main results

* `FurtherTheory.ColouredRelUnique.IsLoopPair.exists_flip`,
  `FurtherTheory.ColouredRelUnique.IsLoopPair.exists_zones`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ} {N : ℕ}

/-- The closed bands `b 0` and `b 1` of period one run along one walk through the cells, which
passes from the last cell to the first at the base point. -/
structure IsLoopPair (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (t : Fin (N + 1) → ℝ)
    (cell : Fin N → Fin nV ⊕ Fin nE) (b : ℝ → ℝ × ℝ → F) : Prop where
  /-- The bands are smooth. -/
  smooth : ∀ j ∈ ({0, 1} : Set ℝ), ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (b j)
  /-- The bands have period one. -/
  periodic : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s r, b j (s + 1, r) = b j (s, r)
  /-- The bands are immersed along the cores. -/
  immersed : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s : ℝ,
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b j) ((s, 0) : ℝ × ℝ))
  /-- The cores are simple. -/
  simple : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s s', b j (s, 0) = b j (s', 0) → ∃ z : ℤ, s' = s + z
  /-- The cores lie in the interior. -/
  mem : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s, b j (s, 0) ∈ interior G.pointSurface
  /-- The cores have one walk. -/
  walk : ∀ j ∈ ({0, 1} : Set ℝ), IsGateWalk G colour t cell fun s => b j (s, 0)
  /-- They pass the same gates. -/
  same : ∀ k, b 0 (t k, 0) = b 1 (t k, 0)
  /-- The cells belong to the pointed surface. -/
  cell_disc : ∀ k v, cell k = .inl v → (G.halfEdges v).card ≠ 1
  /-- The walk turns at the base point. -/
  turn : ∀ k k' : Fin N, (k : ℕ) + 1 = N → (k' : ℕ) = 0 →
    Turns G colour (cell k) (cell k') (b 0 (0, 0))

/-- Within an interval with unique differentials the frame on the core is that of the band. -/
theorem coreDet_eq {f : ℝ × ℝ → F} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f) {J : Set ℝ} {s : ℝ}
    (hu : UniqueDiffWithinAt ℝ J s) :
    coreDet f J s = frameDet (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f ((s, 0) : ℝ × ℝ)) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact congrArg frameDet (mfderivWithin_eq_mfderiv
    (hu.prod (uniqueDiffOn_Icc (by norm_num) 0 h0)).uniqueMDiffWithinAt
    (hf.mdifferentiableAt (by simp)))

variable {t : Fin (N + 1) → ℝ} {cell : Fin N → Fin nV ⊕ Fin nE} {b : ℝ → ℝ × ℝ → F}

/-- One band of a pair with its cross field turned if the sides differ. -/
theorem IsLoopPair.exists_flip (hb : IsLoopPair G colour t cell b) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      IsLoopPair G colour t cell (fun j q => if j = 0 then b 0 q else b 1 (q.1, σ * q.2)) ∧
      0 < coreDet (b 0) (Icc 0 1) 0 *
        coreDet (fun q => b 1 (q.1, σ * q.2)) (Icc 0 1) 0 := by
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have m1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have hI : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
  let L : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun σ =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLs : ∀ σ : ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (L σ) := fun σ =>
    (L σ).contMDiff
  have hd : ∀ (σ : ℝ) (s : ℝ),
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => b 1 (q.1, σ * q.2)) ((s, 0) : ℝ × ℝ) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b 1) ((s, 0) : ℝ × ℝ)).comp (L σ) := by
    intro σ s
    have hp : L σ ((s, 0) : ℝ × ℝ) = (s, 0) := by simp [L]
    have hb1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b 1) (L σ (s, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b 1) ((s, 0) : ℝ × ℝ)) :=
      hp.symm ▸ ((hb.smooth 1 m1).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (hb1.comp ((s, 0) : ℝ × ℝ) (L σ).hasFDerivAt.hasMFDerivAt).mfderiv
  have hne : frameDet (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b 0) ((0, 0) : ℝ × ℝ)) *
      frameDet (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b 1) ((0, 0) : ℝ × ℝ)) ≠ 0 :=
    mul_ne_zero (frameDet_ne_zero (hb.immersed 0 m0 0)) (frameDet_ne_zero (hb.immersed 1 m1 0))
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < σ * (frameDet (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b 0) ((0, 0) : ℝ × ℝ)) *
        frameDet (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b 1) ((0, 0) : ℝ × ℝ))) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have hdet : frameDet ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b 1) ((0, 0) : ℝ × ℝ)).comp (L σ)) =
      σ * frameDet (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b 1) ((0, 0) : ℝ × ℝ)) := by
    let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b 1) ((0, 0) : ℝ × ℝ)
    show frameDet (A.comp (L σ)) = σ * frameDet A
    have e1 : L σ (1, 0) = (1, 0) := by simp [L]
    have e2 : L σ (0, 1) = σ • ((0, 1) : ℝ × ℝ) := by simp [L]
    simp only [frameDet, ContinuousLinearMap.comp_apply, e1, e2, map_smul, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hfun : ∀ j ∈ ({0, 1} : Set ℝ),
      (fun q => if j = 0 then b 0 q else b 1 (q.1, σ * q.2)) = b 0 ∧ j = 0 ∨
      (fun q => if j = 0 then b 0 q else b 1 (q.1, σ * q.2)) =
        (fun q => b 1 (q.1, σ * q.2)) ∧ j = 1 := by
    rintro j (rfl | rfl)
    · exact .inl ⟨by simp, rfl⟩
    · exact .inr ⟨by simp, rfl⟩
  have hcore : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s : ℝ,
      (if j = 0 then b 0 (s, 0) else b 1 ((s, (0 : ℝ)).1, σ * (s, (0 : ℝ)).2)) = b j (s, 0) := by
    rintro j (rfl | rfl) s <;> simp
  refine ⟨σ, hσ, ⟨fun j hj => ?_, fun j hj s r => ?_, fun j hj s => ?_,
    fun j hj s s' h => hb.simple j hj s s' (by simpa only [hcore j hj] using h),
    fun j hj s => by simpa only [hcore j hj] using hb.mem j hj s, fun j hj => ?_,
    fun k => by simpa using hb.same k, hb.cell_disc, fun k k' hk hk' => by
      simpa using hb.turn k k' hk hk'⟩, ?_⟩
  · rcases hfun j hj with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact hb.smooth 0 m0
    · exact (hb.smooth 1 m1).comp (hLs σ)
  · rcases hj with rfl | rfl
    · simpa using hb.periodic 0 m0 s r
    · simpa using hb.periodic 1 m1 s (σ * r)
  · rcases hfun j hj with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact hb.immersed 0 m0 s
    · rw [hd]
      refine (hb.immersed 1 m1 s).comp fun v w hvw => ?_
      have h1 := congrArg Prod.fst hvw
      have h2 := congrArg Prod.snd hvw
      simp [L] at h1 h2
      exact Prod.ext h1 (mul_left_cancel₀ (by rcases hσ with rfl | rfl <;> norm_num) h2)
  · simpa only [hcore j hj] using hb.walk j hj
  · rw [coreDet_eq (hb.smooth 0 m0) hI, coreDet_eq
      (show ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q : ℝ × ℝ => b 1 (q.1, σ * q.2)) from
        (hb.smooth 1 m1).comp (hLs σ)) hI, hd, hdet]
    linarith [hpos]

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- **The zones at the gates of two closed bands with one walk.** -/
theorem IsLoopPair.exists_zones (o : Manifold.Orientation (𝓡 2) F)
    (hb : IsLoopPair G colour t cell b)
    (hsign : 0 < coreDet (b 0) (Icc 0 1) 0 * coreDet (b 1) (Icc 0 1) 0) :
    ∃ (δ K : ℝ) (Z : Fin (N + 1) → ℝ × ℝ × ℝ → F),
      0 < δ ∧ (∀ k : Fin N, 2 * δ < t k.succ - t k.castSucc) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (Z 0)
        (Icc 0 1 ×ˢ (Icc (-δ) δ ×ˢ Icc (-1) 1)) ∧
      (∀ x : ℝ × ℝ × ℝ, Z (Fin.last N) x = Z 0 (x.1, x.2.1 - 1, x.2.2)) ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (Z k)
        (Icc 0 1 ×ˢ ((Icc (t k - δ) (t k + δ) ∩ Icc 0 1) ×ˢ Icc (-1) 1))) ∧
      (∀ k, ∀ j ∈ ({0, 1} : Set ℝ),
        ∀ q ∈ (Icc (t k - δ) (t k + δ) ∩ Icc 0 1) ×ˢ Icc (-1 : ℝ) 1,
          Z k (j, q) = b j (squeezeMap (fun _ => K) q)) ∧
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, Z k (u, t k, 0) = b 0 (t k, 0)) ∧
      (∀ k : Fin N, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (t k.castSucc) (t k.castSucc + δ),
        Z k.castSucc (u, s, 0) ∈ openCell G (cell k)) ∧
      (∀ k : Fin N, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (t k.succ - δ) (t k.succ),
        Z k.succ (u, s, 0) ∈ openCell G (cell k)) ∧
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
        InjOn (fun s => Z k (u, s, 0)) (Icc (t k - δ) (t k + δ) ∩ Icc 0 1)) ∧
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (t k - δ) (t k + δ) ∩ Icc (0 : ℝ) 1,
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => Z k (u, q))
          ((Icc (t k - δ) (t k + δ) ∩ Icc 0 1) ×ˢ Icc (-1) 1) (s, 0))) := by
  classical
  let T : Set ℝ := Icc (-1) 1
  have h0T : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have m1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  obtain ⟨hm, hz, hl, -, -, -⟩ := hb.walk 0 m0
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h
    exact zero_ne_one (hz.symm.trans hl)
  have htI : ∀ k, t k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨hz ▸ hm.monotone (Fin.zero_le k), hl ▸ hm.monotone (Fin.le_last k)⟩
  obtain ⟨δ₀, hδ₀, hgap⟩ : ∃ δ₀ > 0, ∀ k : Fin N, 2 * δ₀ < t k.succ - t k.castSucc := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨k₀, hk₀⟩ := Finite.exists_min fun k : Fin N => t k.succ - t k.castSucc
    have := hm (Fin.castSucc_lt_succ (i := k₀))
    exact ⟨(t k₀.succ - t k₀.castSucc) / 3, by linarith, fun k => by linarith [hk₀ k]⟩
  let first : Fin N := ⟨0, hN⟩
  let last : Fin N := ⟨N - 1, by omega⟩
  have hfirst : first.castSucc = 0 := Fin.ext rfl
  have hlast : last.succ = Fin.last N := Fin.ext (by simp [last]; omega)
  -- the frames are on one side at all gates
  let w₀ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  have hside : ∀ c ∈ Icc (0 : ℝ) 1, b 0 (c, 0) = b 1 (c, 0) →
      0 < coreDet (b 0) (Icc 0 1) c * coreDet (b 1) (Icc 0 1) c := by
    intro c hc he
    have himm : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b j) (Icc 0 1 ×ˢ Icc (-1) 1) (s, 0)) :=
      fun j hj s hs => by
        rw [mfderivWithin_eq_mfderiv (((uniqueDiffOn_Icc zero_lt_one).prod hT) (s, 0)
          ⟨hs, h0T⟩).uniqueMDiffWithinAt ((hb.smooth j hj).mdifferentiableAt (by simp))]
        exact hb.immersed j hj s
    have h := mul_pos
      (frameSide_mul_pos o w₀ zero_lt_one (hb.smooth 0 m0).contMDiffOn (himm 0 m0)
        (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) hc)
      (frameSide_mul_pos o w₀ zero_lt_one (hb.smooth 1 m1).contMDiffOn (himm 1 m1)
        (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) hc)
    rw [← he, show b 1 (0, 0) = b 0 (0, 0) by simpa [hz] using (hb.same 0).symm] at h
    set σ := o.sign w₀ (b 0 (0, 0)) * o.sign w₀ (b 0 (c, 0))
    have h' : 0 < (σ * σ * (coreDet (b 0) (Icc 0 1) 0 * coreDet (b 1) (Icc 0 1) 0)) *
        (coreDet (b 0) (Icc 0 1) c * coreDet (b 1) (Icc 0 1) c) := by
      refine lt_of_lt_of_eq h ?_
      simp only [σ]
      ring
    exact pos_of_mul_pos_right h' (mul_nonneg (mul_self_nonneg σ) hsign.le)
  -- the gates, the base point included
  let prev : Fin N → Fin N := fun k => if h : (k : ℕ) = 0 then last else ⟨k - 1, by omega⟩
  have hgate : ∀ k : Fin N, ∃ δ₁ K : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ 0 < K ∧
      ∀ κ : ℝ → ℝ, ContDiff ℝ ∞ κ →
      (∀ s ∈ Icc (t k.castSucc - δ₁) (t k.castSucc + δ₁), K ≤ κ s) →
      ∃ (d : ℝ) (Z : ℝ × ℝ × ℝ → F), 0 < d ∧ d ≤ δ₁ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ Z
          (Icc 0 1 ×ˢ (Icc (t k.castSucc - d) (t k.castSucc + d) ×ˢ T)) ∧
        (∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ Icc (t k.castSucc - d) (t k.castSucc + d) ×ˢ T,
          Z (j, q) = b j (squeezeMap κ q)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, Z (u, t k.castSucc, 0) = b 0 (t k.castSucc, 0)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (t k.castSucc - d) (t k.castSucc),
          Z (u, s, 0) ∈ openCell G (cell (prev k))) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (t k.castSucc) (t k.castSucc + d),
          Z (u, s, 0) ∈ openCell G (cell k)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => Z (u, s, 0))
          (Icc (t k.castSucc - d) (t k.castSucc + d))) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (t k.castSucc - d) (t k.castSucc + d),
          Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => Z (u, q))
            (Icc (t k.castSucc - d) (t k.castSucc + d) ×ˢ T) (s, 0)) := by
    intro k
    obtain ⟨htn, hbe⟩ : Turns G colour (cell (prev k)) (cell k) (b 0 (t k.castSucc, 0)) ∧
        ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ico (t k.castSucc - δ₀) (t k.castSucc),
          b j (s, 0) ∈ openCell G (cell (prev k)) := by
      rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
      · obtain rfl : k = first := Fin.ext h
        rw [hfirst, hz, show prev first = last by simp [prev, first]]
        refine ⟨hb.turn last first (by simp [last]; omega) rfl, fun j hj s hs => ?_⟩
        rw [← hb.periodic j hj s 0]
        refine (hb.walk j hj).mem last (s + 1) ⟨?_, ?_⟩
        · have := hgap last
          rw [hlast, hl] at this
          linarith [hs.1]
        · rw [hlast, hl]; linarith [hs.2]
      · have hp : prev k = ⟨k - 1, by omega⟩ := by simp [prev, h.ne']
        have hk : ((prev k : Fin N) : ℕ) + 1 = k := by rw [hp]; exact Nat.succ_pred_eq_of_pos h
        have hkk : (prev k).succ = k.castSucc := Fin.ext (by simpa using hk)
        have g := hgap (prev k)
        rw [hkk] at g
        exact ⟨(hb.walk 0 m0).turn _ _ hk, fun j hj s hs =>
          (hb.walk j hj).mem (prev k) s ⟨by linarith [hs.1], hkk ▸ hs.2⟩⟩
    obtain ⟨E, hE, hE', hEt, hpE, hp0, hhalf⟩ := htn.exists_chart
    have hcm : t k.castSucc ∈ Icc (t k.castSucc - δ₀) (t k.castSucc + δ₀) :=
      ⟨by linarith, by linarith⟩
    have huc := uniqueDiffOn_Icc
      (show t k.castSucc - δ₀ < t k.castSucc + δ₀ by linarith) _ hcm
    have hI := uniqueDiffOn_Icc (zero_lt_one' ℝ) _ (htI k.castSucc)
    refine exists_gateFamily (β := b) (c := t k.castSucc) (p := b 0 (t k.castSucc, 0)) hE hE'
      hEt hpE hp0 hhalf hδ₀ (fun j hj => (hb.smooth j hj).contMDiffOn) (fun j hj => ?_)
      hbe (fun j hj s hs => (hb.walk j hj).mem k s ⟨hs.1, by linarith [hs.2, hgap k]⟩) ?_
    · rcases hj with rfl | rfl
      exacts [rfl, (hb.same _).symm]
    · rw [coreDet_eq (hb.smooth 0 m0) huc, coreDet_eq (hb.smooth 1 m1) huc,
        ← coreDet_eq (hb.smooth 0 m0) hI, ← coreDet_eq (hb.smooth 1 m1) hI]
      exact hside _ (htI _) (hb.same _)
  choose dg Kg hdg hdg' hKg hfam using hgate
  obtain ⟨K, hK⟩ : ∃ K, ∀ k, Kg k ≤ K := (Finite.bddAbove_range Kg).imp fun K h k =>
    h (mem_range_self k)
  choose dg' Zg hdg₁ hdg₂ hZsm hZβ hZ0 hZl hZr hZc hZi using
    fun k => hfam k (fun _ => K) contDiff_const fun _ _ => hK k
  obtain ⟨δ, hδ, hδ₀', hδg⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ ∀ k, δ ≤ dg' k := by
    have : Nonempty (Fin N) := ⟨first⟩
    obtain ⟨k₀, hk₀⟩ := Finite.exists_min dg'
    exact ⟨min δ₀ (dg' k₀), lt_min hδ₀ (hdg₁ k₀), min_le_left _ _,
      fun k => (min_le_right _ _).trans (hk₀ k)⟩
  let Z : Fin (N + 1) → ℝ × ℝ × ℝ → F := fun k =>
    if h : (k : ℕ) = N then fun x => Zg first (x.1, x.2.1 - 1, x.2.2) else Zg ⟨k, by omega⟩
  have hZlast : Z (Fin.last N) = fun x => Zg first (x.1, x.2.1 - 1, x.2.2) := by
    simp only [Z, Fin.val_last, dite_true]
  have hZmid : ∀ k : Fin N, Z k.castSucc = Zg k := fun k => by
    simp only [Z, Fin.val_castSucc, dif_neg (Fin.is_lt k).ne]
  have hcases : ∀ k : Fin (N + 1), k = Fin.last N ∨ ∃ k' : Fin N, k'.castSucc = k := fun k => by
    rcases (Nat.lt_succ_iff.1 k.isLt).eq_or_lt with h | h
    · exact .inl (Fin.ext h)
    · exact .inr ⟨⟨k, h⟩, Fin.ext rfl⟩
  let W : Fin (N + 1) → Set ℝ := fun k => Icc (t k - δ) (t k + δ) ∩ Icc 0 1
  have hWu : ∀ k, UniqueDiffOn ℝ (W k) := fun k => by
    show UniqueDiffOn ℝ (Icc (t k - δ) (t k + δ) ∩ Icc 0 1)
    rw [Icc_inter_Icc]
    exact uniqueDiffOn_Icc (max_lt (lt_min (by linarith) (by linarith [(htI k).2]))
      (lt_min (by linarith [(htI k).1]) (by norm_num)))
  have hWm : ∀ k : Fin N, W k.castSucc ⊆
      Icc (t k.castSucc - dg' k) (t k.castSucc + dg' k) := fun k =>
    inter_subset_left.trans (Icc_subset_Icc (by linarith [hδg k]) (by linarith [hδg k]))
  have ht0 : t first.castSucc = 0 := by rw [hfirst, hz]
  have hW1 : MapsTo (fun s => s - 1) (W (Fin.last N))
      (Icc (t first.castSucc - dg' first) (t first.castSucc + dg' first)) := fun s hs => by
    have h := hs.1
    rw [hl] at h
    rw [ht0]
    exact ⟨by linarith [h.1, hδg first], by linarith [hs.2.2, hdg₁ first]⟩
  have hshift : ∀ q : ℝ × ℝ, q.1 ∈ W (Fin.last N) → q.2 ∈ T →
      ((q.1 - 1, q.2) : ℝ × ℝ) ∈
        Icc (t first.castSucc - dg' first) (t first.castSucc + dg' first) ×ˢ T :=
    fun q h h' => ⟨hW1 h, h'⟩
  refine ⟨δ, K, Z, hδ, fun k => by linarith [hgap k], ?_, fun x => ?_, fun k => ?_,
    fun k j hj q hq => ?_, fun k u hu => ?_, fun k u hu s hs => ?_, fun k u hu s hs => ?_,
    fun k u hu => ?_, fun k u hu s hs => ?_⟩
  · rw [← hfirst, hZmid]
    exact (hZsm first).mono (prod_mono_right (prod_mono_left
      (by rw [ht0]; exact Icc_subset_Icc (by linarith [hδg first]) (by linarith [hδg first]))))
  · rw [hZlast, ← hfirst, hZmid]
  · rcases hcases k with rfl | ⟨k', rfl⟩
    · rw [hZlast]
      exact (hZsm first).comp (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn
        fun x hx => ⟨hx.1, hshift x.2 hx.2.1 hx.2.2⟩
    · rw [hZmid]
      exact (hZsm k').mono (prod_mono_right (prod_mono_left (hWm k')))
  · rcases hcases k with rfl | ⟨k', rfl⟩
    · rw [hZlast]
      show Zg first (j, q.1 - 1, q.2) = _
      rw [hZβ first j hj (q.1 - 1, q.2) (hshift q hq.1 hq.2)]
      have := hb.periodic j hj (q.1 - 1) (squeeze K q.2)
      rw [sub_add_cancel] at this
      exact this.symm
    · rw [hZmid]
      exact hZβ k' j hj q ⟨hWm k' hq.1, hq.2⟩
  · rcases hcases k with rfl | ⟨k', rfl⟩
    · rw [hZlast, hl]
      show Zg first (u, 1 - 1, 0) = _
      have h := hZ0 first u hu
      rw [ht0] at h
      rw [sub_self, h, ← hb.periodic 0 m0 0 0, zero_add]
    · rw [hZmid]
      exact hZ0 k' u hu
  · rw [hZmid]
    exact hZr k u hu s ⟨hs.1, hs.2.trans (by linarith [hδg k])⟩
  · rcases hcases k.succ with h | ⟨k', h⟩
    · obtain rfl : k = last := Fin.succ_injective _ (h.trans hlast.symm)
      rw [hlast, hl] at hs
      rw [hlast, hZlast]
      have := hZl first u hu (s - 1)
        ⟨by rw [ht0]; linarith [hs.1, hδg first], by rw [ht0]; linarith [hs.2]⟩
      rwa [show prev first = last by simp [prev, first]] at this
    · rw [← h] at hs ⊢
      rw [hZmid]
      have hk : (k' : ℕ) = k + 1 := by simpa using congrArg Fin.val h
      have := hZl k' u hu s ⟨by linarith [hs.1, hδg k'], hs.2⟩
      rwa [show prev k' = k from (by
        simp only [prev, dif_neg (show ¬(k' : ℕ) = 0 by omega)]
        exact Fin.ext (by simp [hk]))] at this
  · rcases hcases k with rfl | ⟨k', rfl⟩
    · rw [hZlast]
      intro x hx x' hx' he
      have := hZc first u hu (x₁ := x - 1) (hW1 hx) (x₂ := x' - 1) (hW1 hx') he
      linarith
    · rw [hZmid]
      exact (hZc k' u hu).mono (hWm k')
  · rcases hcases k with rfl | ⟨k', rfl⟩
    · rw [hZlast]
      let g : ℝ × ℝ → F := fun q => Zg first (u, q)
      have hd : HasFDerivAt (fun p : ℝ × ℝ => ((p.1 - 1, p.2) : ℝ × ℝ))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
        (hasFDerivAt_fst.sub_const (1 : ℝ)).prodMk hasFDerivAt_snd
      have hgd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g
          (Icc (t first.castSucc - dg' first) (t first.castSucc + dg' first) ×ˢ T) (s - 1, 0) :=
        ((hZsm first).comp (contDiff_prodMk_right u).contMDiff.contMDiffOn
          fun q hq => ⟨hu, hq⟩).mdifferentiableOn (by simp) _ ⟨hW1 hs, h0T⟩
      have he := (hgd.hasMFDerivWithinAt.comp ((s, 0) : ℝ × ℝ)
        hd.hasFDerivWithinAt.hasMFDerivWithinAt
        (fun q hq => hshift q hq.1 hq.2 : W (Fin.last N) ×ˢ T ⊆
          (fun p : ℝ × ℝ => ((p.1 - 1, p.2) : ℝ × ℝ)) ⁻¹' _)).mfderivWithin
        (((hWu _).prod hT) (s, 0) ⟨hs, h0T⟩).uniqueMDiffWithinAt
      exact fun v w hvw => hZi first u hu (s - 1) (hW1 hs)
        ((DFunLike.congr_fun he v).symm.trans (hvw.trans (DFunLike.congr_fun he w)) :)
    · have hsd := hWm k' hs
      have hgd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => Zg k' (u, q))
          (Icc (t k'.castSucc - dg' k') (t k'.castSucc + dg' k') ×ˢ T) (s, 0) :=
        ((hZsm k').comp (contDiff_prodMk_right u).contMDiff.contMDiffOn
          fun q hq => ⟨hu, hq⟩).mdifferentiableOn (by simp) _ ⟨hsd, h0T⟩
      rw [hZmid, mfderivWithin_subset (prod_mono_left (hWm k'))
        (((hWu _).prod hT) (s, 0) ⟨hs, h0T⟩).uniqueMDiffWithinAt hgd]
      exact hZi k' u hu s hsd

end FurtherTheory.ColouredRelUnique
