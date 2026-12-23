/-
Regular sides in a copy of a level and the pieces built over them.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.LevelCopy

/-!
# Regular sides in a copy of a level

A regular open side in a copy of a level has built pieces as soon as it contains the points whose
orbits end at zeros of index two and some cut lies over these zeros.  Tubes in a level lie in every
copy of it.

## Main definitions and results

* `HandleCalculus.Trisect.IsRegularSide U`: a regular sublevel.
* `HandleCalculus.Trisect.IsBuiltOver X φ h κ U T`: pieces built over a side.
* `HandleCalculus.Trisect.IsLevelCopy.exists_isTubes`: tubes in a level lie in every copy.
* `HandleCalculus.Trisect.exists_isBuiltOver_of_cut`: pieces over a side below a cut.
-/

noncomputable section

open Set Filter Function Canon Bridge.HeegaardStable HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : ClosedOrientedManifold 3} {κ : N.carrier → M}
  {U D : Set N.carrier}

/-- The set is where a smooth function with zero a regular value is negative. -/
def IsRegularSide (U : Set N.carrier) : Prop :=
  ∃ k : N.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧
    (∀ q, k q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k q ≠ 0) ∧ {q | k q < 0} = U

/-- The lower side of a splitting is regular. -/
theorem IsRegularSide.of_isSplittingSet {f : N.carrier → ℝ} (hU : IsSplittingSet f U) :
    IsRegularSide U := by
  obtain ⟨Z, k, hk, rfl⟩ := hU
  refine ⟨k, hk.cut.contMDiff, fun q hq e => ?_, rfl⟩
  have := hk.cut.pos q hq
  rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) k q = 0 from e] at this
  simp at this

/-- A good side is regular. -/
theorem IsRegularSide.of_isGoodSide {g : N.carrier → ℝ} (hU : IsGoodSide g D U) :
    IsRegularSide U :=
  let ⟨_, _, _, hs, _⟩ := hU
  .of_isSplittingSet hs

/-- The image of a regular side under a diffeomorphism is regular. -/
theorem IsRegularSide.image (hU : IsRegularSide U) (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier) :
    IsRegularSide (Φ '' U) := by
  obtain ⟨k, hk, hreg, rfl⟩ := hU
  refine ⟨k ∘ Φ.symm, hk.comp Φ.symm.contMDiff, fun q hq e => ?_,
    (Φ.toEquiv.image_eq_preimage_symm {q | k q < 0}).symm⟩
  exact hreg _ hq ((isCriticalPoint_comp_diffeomorph_iff (g := k) Φ.symm).1
    ⟨(hk.comp Φ.symm.contMDiff).mdifferentiableAt (by simp), e⟩).2

/-- `T` are built from the level of `h` and a function whose sign cuts `U` out of the copy. -/
def IsBuiltOver (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (h : M → ℝ)
    (κ : N.carrier → M) (U : Set N.carrier) (T : Fin 3 → Set M) : Prop :=
  ∃ ν v, IsBuilt X φ ⟨h, ν, v⟩ T ∧ ∀ q, ν (κ q) < 0 ↔ q ∈ U

/-- Tubes in a level are the images of tubes in every copy. -/
theorem IsLevelCopy.exists_isTubes [Nonempty N.carrier] {X : M → EuclideanSpace ℝ (Fin 4)}
    {h : M → ℝ} (hκ : IsLevelCopy κ h) (hh : IsFlowCut X h) {m : ℕ} {tube : Fin m → ℝ × ℂ → M}
    (ht : IsTubeSystem {x | h x = 0} tube) :
    IsTubes (fun i p => invFun κ (tube i p)) ∧ ∀ i p, κ (invFun κ (tube i p)) = tube i p := by
  have hlift : ∀ i p, κ (invFun κ (tube i p)) = tube i p :=
    fun i p => hκ.apply_invFun (ht.mem i p)
  have hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (fun p => invFun κ (tube i p)) :=
    fun i => contMDiffOn_univ.1
      (hκ.contMDiffOn_invFun hh (ht.contMDiff i).contMDiffOn fun p _ => ht.mem i p)
  refine ⟨⟨hs, fun i t w => by rw [ht.periodic], fun i p => ?_, fun i j s t w w' e => ?_⟩, hlift⟩
  · let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun p => invFun κ (tube i p)) p
    have hinj : Injective D := fun a b e => ht.mfderiv_injective i p (by
      rw [← show κ ∘ (fun p => invFun κ (tube i p)) = tube i from funext (hlift i),
        mfderiv_comp p (hκ.contMDiff.mdifferentiableAt (by simp))
          ((hs i).mdifferentiableAt (by simp))]
      exact congrArg (mfderiv (𝓡 3) (𝓡 4) κ _) e)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp)).1 hinj⟩
  · exact ht.injective i j s t w w' (by rw [← hlift i, ← hlift j, e])

variable [T2Space M] [CompactSpace M]

/-- A regular side in a copy of a level has built pieces, as soon as some cut lies over the zeros
of index two. -/
theorem exists_isBuiltOver_of_cut [Nonempty N.carrier] {X : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} {h k : M → ℝ} (hf : IsConvergentFlow X φ) (hh : IsFlowCut X h)
    (hk : IsFlowCut X k) (hn : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 1) ∧ (k p < 0 ↔ i ≤ 2))
    (hκ : IsLevelCopy κ h) {U : Set N.carrier} (hU : IsRegularSide U)
    (hK : ∀ q, κ q ∈ twoSet X φ h → q ∈ U) : ∃ T, IsBuiltOver X φ h κ U T := by
  obtain ⟨u, hu, hreg, rfl⟩ := hU
  obtain ⟨ν, hνs, hν⟩ := hκ.exists_extension hh hf.isFlow (u := fun _ => u) (hu.comp contMDiff_snd)
  have hν0 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ν 0) := hνs.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨S, hS⟩ := exists_isCornerFamily (P := Unit) hf (isCutFamily_const hf.contMDiff_field hh)
    (isRatedFamily_const hf.contMDiff_field hν0) (fun _ p i hp => (hn p i hp).1) hk
    (fun p i hp => (hn p i hp).2)
    (fun _ x hx hx0 => hκ.linearIndependent_extension hh hν0 (hν 0) hreg hx hx0)
    fun _ y q hy hq ht => by
      obtain ⟨p, rfl⟩ : y ∈ range κ := hκ.range_eq.symm ▸ hy
      rw [hν 0 p]
      exact hK p ⟨hy, q, hq, ht⟩
  obtain ⟨δ₀, hδ₀, hex⟩ := Corner.IsOf.exists_isBuilt
    (A := ⟨h, ν 0, fun x => k (φ S x)⟩) (hS S le_rfl)
  obtain ⟨η, -, hb⟩ := hex δ₀ ⟨hδ₀, le_rfl⟩
  exact ⟨_, ν 0, _, hb, fun q => by rw [hν 0 q]; rfl⟩

end HandleCalculus.Trisect
