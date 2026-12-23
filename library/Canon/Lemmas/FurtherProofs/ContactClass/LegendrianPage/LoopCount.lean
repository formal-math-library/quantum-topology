/-
Loops in a part of a surface without saddles off them.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.BouquetEuler
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.PeakFunction
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CutDisc
import Canon.Lemmas.StableMappingClass.HomSpaces.SurfaceEuler
import Canon.Manifold.ModelChange

/-!
# The number of loops without saddles off them

Let a regular level cut a closed surface into two parts of one type.  If a function has its peaks on
loops in one part and no other critical points there, then its levels push the complement of the
loops into the other part.  So the Euler characteristics determine the number of the loops.

## Main results

* `FurtherProofs.ContactClass.IsPeakFunction.eulerCharacteristic_compl`: off the peaks.
* `FurtherProofs.ContactClass.IsPositiveSystem.card_add_one_eq`: the number of the loops.
-/

open Set Function Filter Topology AlgebraicTopology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace X] {h : X → ℝ}

/-- **The complement of the peaks** of a function without other critical points where it is positive
has the Euler characteristic of the part where it is negative. -/
theorem IsPeakFunction.eulerCharacteristic_compl {Γ : Set X} {c : ℝ} {ν : X → ℝ}
    (hν : IsPeakFunction h Γ c ν) (hc : 0 < c) (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y ≠ 0)
    (hcrit : ∀ q, 0 < h q → q ∉ Γ → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ν q ≠ 0) :
    eulerCharacteristic ↥Γᶜ = eulerCharacteristic ↥{y | h y < 0} := by
  have hΓ : IsClosed Γ := by
    rw [show Γ = {x | ν x = c} from Set.ext fun x => (hν.eq_iff x).symm]
    exact isClosed_eq hν.continuous continuous_const
  -- the critical points
  obtain ⟨ε, hε, hcr⟩ : ∃ ε > 0, ∀ y, |h y| < ε → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y ≠ 0 := by
    have hK : IsClosed {y | mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y = 0} := isOpen_compl_iff.1
      (isOpen_iff_mem_nhds.2 fun y hy =>
        eventually_mfderiv_ne_zero (Eventually.of_forall fun z => hh z) hy)
    obtain ⟨ε, hε, hK'⟩ := hK.isCompact.exists_forall_le' (f := fun y => |h y|)
      hh.continuous.abs.continuousOn (a := 0) fun y hy => abs_pos.2 fun h0 => hreg y h0 hy
    exact ⟨ε, hε, fun y hy h0 => hy.not_ge (hK' y h0)⟩
  have hνr : ∀ q ∉ Γ, -ε < ν q → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ν q ≠ 0 := fun q hq hq' => by
    rcases lt_or_ge 0 (h q) with h0 | h0
    · exact hcrit q h0 hq
    · have h1 := hν.eventuallyEq q h0
      rw [h1.mfderiv_eq]
      exact hcr q (abs_lt.2 ⟨h1.self_of_nhds ▸ hq', by linarith⟩)
  -- the complement of the peaks with charts in the complex plane
  let U : TopologicalSpace.Opens X := ⟨Γᶜ, hΓ.isOpen_compl⟩
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let ψ := L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source := L.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ.symm ψ.target := L.symm.contDiff.contMDiff.contMDiffOn
  have hs : ∀ x : U, chartAt (EuclideanSpace ℝ (Fin 2)) x x ∈ ψ.source := fun _ => mem_univ _
  let T := Manifold.ModelChange ψ U hs
  have : IsManifold 𝓘(ℝ, ℂ) ∞ T := Manifold.ModelChange.isManifold (𝓡 2) 𝓘(ℝ, ℂ) hψ hψ' U hs
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) X
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) U
  let d : U ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ T := Manifold.ModelChange.diffeomorph (𝓡 2) 𝓘(ℝ, ℂ) hψ hψ' U hs
  let k : T → X := fun x => (d.symm x : U)
  have hk : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ k := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 2) X (d.symm.isLocalDiffeomorph x)
      (Manifold.isLocalDiffeomorph_subtype_val U _)
  have hke : IsEmbedding k := IsEmbedding.subtypeVal.comp d.symm.toHomeomorph.isEmbedding
  have hkr : range k = Γᶜ := (d.symm.surjective.range_comp _).trans Subtype.range_val
  have hkΓ : ∀ x, k x ∉ Γ := fun x => (d.symm x : U).2
  -- the function
  let f : T → ℝ := fun x => c - ν (k x)
  have hνk : ∀ x, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => c - ν y) (k x) := fun x =>
    contMDiffAt_const.sub (hν.contMDiffAt _ (hkΓ x))
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f := fun x => (hνk x).comp x (hk.contMDiff x)
  have hfr : ∀ x, f x < c + ε → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x ≠ 0 := fun x hx h0 => by
    refine hνr (k x) (hkΓ x) (by linarith [show f x = c - ν (k x) from rfl]) ?_
    have h1 := mfderiv_comp x ((hνk x).mdifferentiableAt (by simp))
      ((hk.contMDiff x).mdifferentiableAt (by simp))
    have h2 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => c - ν y) (k x) = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨u, rfl⟩ := ((hk x).mfderivToContinuousLinearEquiv (by simp)).surjective v
      exact (congrArg (fun l : ℂ →L[ℝ] ℝ => l u) (h1.symm.trans h0) :)
    have h3 : ν = (fun t => c - t) ∘ fun y => c - ν y := by
      ext y
      simp
    rw [h3, mfderiv_comp (k x) (g := fun t : ℝ => c - t) (I' := 𝓘(ℝ, ℝ))
      ((differentiableAt_const c).sub differentiableAt_id).mdifferentiableAt
      ((hνk x).mdifferentiableAt (by simp)), h2]
    exact ContinuousLinearMap.comp_zero _
  have hK : ∀ a, 0 < a → IsCompact {x | x ∈ (univ : Set T) ∧ a ≤ f x} := fun a ha => by
    have h1 : k '' {x | x ∈ (univ : Set T) ∧ a ≤ f x} = {y | ν y ≤ c - a} := by
      ext y
      constructor
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩
        exact le_sub_comm.1 hx
      · intro hy
        obtain ⟨x, rfl⟩ := hkr.ge (show y ∉ Γ from fun hyΓ => by
          linarith [(hν.eq_iff y).2 hyΓ, show ν y ≤ c - a from hy])
        exact ⟨x, ⟨mem_univ x, le_sub_comm.1 hy⟩, rfl⟩
    rw [hke.isInducing.isCompact_iff, h1]
    exact (isClosed_le hν.continuous continuous_const).isCompact
  obtain ⟨e₁⟩ := FloerAnalysis.MorseCount.nonempty_homotopyEquiv_region isOpen_univ hf
    (fun x _ => sub_pos.2 (lt_of_le_of_ne (hν.le _) fun h0 => hkΓ x ((hν.eq_iff _).1 h0)))
    hK (half_pos hc) fun x _ hx => hfr x (by linarith)
  obtain ⟨e₂⟩ := FloerAnalysis.MorseCount.nonempty_homotopyEquiv_above isOpen_univ hf
    (show c / 4 < c / 2 by linarith) (show c / 2 ≤ c by linarith) (show c < c + ε / 2 by linarith)
    (FloerAnalysis.MorseCount.isCompact_band hf.continuous (hK _ (by linarith)))
    fun x _ hx => hfr x (by linarith [hx.2])
  have h1 : range (fun x : ↥(FloerAnalysis.MorseCount.above univ f c) => k x) = {y | h y < 0} := by
    ext y
    constructor
    · rintro ⟨⟨x, -, hx⟩, rfl⟩
      have h1 : ν (k x) < 0 := by linarith [show c < c - ν (k x) from hx]
      rcases lt_or_ge 0 (h (k x)) with h0 | h0
      · exact absurd (hν.pos _ h0) h1.not_gt
      · exact (hν.eventuallyEq _ h0).self_of_nhds.symm.trans_lt h1
    · intro hy
      have h1 : ν y < 0 := (hν.eventuallyEq y (le_of_lt hy)).self_of_nhds.trans_lt hy
      obtain ⟨x, rfl⟩ := hkr.ge (show y ∉ Γ from fun hyΓ => by linarith [(hν.eq_iff y).2 hyΓ])
      exact ⟨⟨x, mem_univ x, show c < c - ν (k x) by linarith⟩, rfl⟩
  rw [← eulerCharacteristic_congr ((hke.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr h1)), eulerCharacteristic_eq_of_homotopyEquiv e₂,
    eulerCharacteristic_eq_of_homotopyEquiv e₁,
    ← eulerCharacteristic_congr (hke.toHomeomorph.trans (Homeomorph.setCongr hkr)),
    eulerCharacteristic_congr (Homeomorph.Set.univ T)]

/-- **Loops without saddles off them are as many as they can be.** -/
theorem IsPositiveSystem.card_add_one_eq {κ : Type} [Finite κ] [Nonempty κ] {g : κ → ℝ → X} {w : X}
    {χ : ℂ → X} {a : κ × Bool → ℂ} {S : κ → ℝ × ℝ → X} (hg : IsPositiveSystem h g w χ a S)
    (o : Manifold.Orientation (𝓡 2) X) (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y)) {G n : ℕ}
    (hT : Surface.IsOfType {y | 0 ≤ h y} G n 0) (hT' : Surface.IsOfType {y | h y ≤ 0} G n 0)
    {c : ℝ} {ν : X → ℝ} (hν : IsPeakFunction h (⋃ i, g i '' Icc 0 1) c ν)
    (hcrit : ∀ q, 0 < h q → q ∉ ⋃ i, g i '' Icc 0 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ν q ≠ 0) :
    Nat.card κ + 1 = 2 * G + n := by
  have hc : 0 < c := by
    obtain ⟨i⟩ := ‹Nonempty κ›
    rw [← (hν.eq_iff (g i 0)).2 (mem_iUnion.2 ⟨i, 0, by simp, rfl⟩)]
    exact hν.pos _ (hg.pos i 0)
  have hreg' : ∀ y, -h y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => -h y) y) :=
    fun y hy v => by
      obtain ⟨u, hu⟩ := hreg y (neg_eq_zero.1 hy) (-v)
      refine ⟨u, ?_⟩
      rw [show (fun y => -h y) = -h from rfl, mfderiv_neg]
      exact neg_eq_iff_eq_neg.2 hu
  rw [show {y | h y ≤ 0} = {y | 0 ≤ -h y} by simp] at hT'
  -- the closed surface
  have hX : eulerCharacteristic X = (2 - 2 * G - n) + (2 - 2 * G - n) := by
    obtain ⟨_, _, -, -, hb, ⟨o₁⟩, -⟩ := exists_superlevelSurface o hh hreg
    obtain ⟨_, _, -, -, hb', ⟨o₂⟩, -⟩ := exists_superlevelSurface o hh.neg hreg'
    have : CompactSpace {y | 0 ≤ h y} :=
      isCompact_iff_compactSpace.1 (isClosed_le continuous_const hh.continuous).isCompact
    have : CompactSpace {y | 0 ≤ -h y} :=
      isCompact_iff_compactSpace.1 (isClosed_le continuous_const hh.neg.continuous).isCompact
    have h1 := StableMappingClass.HomSpaces.eulerCharacteristic_union_of_levels o₂ o₁ hT
      (j := Subtype.val) (j' := Subtype.val) continuous_subtype_val continuous_subtype_val
      Subtype.val_injective Subtype.val_injective hh.continuous (a := 1) (b := 0) (c := 1)
      one_ne_zero one_ne_zero (fun x => neg_nonneg.1 x.2) (fun x => x.2)
      (fun x hx => Or.inr (neg_eq_zero.1 (hb'.le hx))) (fun x hx => Or.inr (hb.le hx))
      (fun x hx => hb'.ge (neg_eq_zero.2 hx)) (fun x hx => hb.ge hx) fun y hy =>
        iff_of_true ⟨⟨y, (neg_eq_zero.2 hy).ge⟩, rfl⟩ ⟨⟨y, hy.ge⟩, rfl⟩
    have h2 : range (Subtype.val : {y | 0 ≤ -h y} → X) ∪
        range (Subtype.val : {y | 0 ≤ h y} → X) = univ := by
      rw [Subtype.range_val, Subtype.range_val]
      exact eq_univ_of_forall fun y => (le_total (h y) 0).imp neg_nonneg.2 id
    rw [h2, ← eulerCharacteristic_congr (Homeomorph.Set.univ X).symm] at h1
    rw [h1, StableMappingClass.HomSpaces.eulerCharacteristic_eq_of_isOfType hT,
      StableMappingClass.HomSpaces.eulerCharacteristic_eq_of_isOfType hT']
  have hp : IsPlaneStrips (fun y => -h y) (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → X)) :=
    ⟨fun i => i.elim0, fun {i} => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  have h1 := hp.eulerCharacteristic_compl o hh.neg hreg' hT'
  rw [iUnion_of_empty, sdiff_empty, show {y | 0 < -h y} = {y | h y < 0} by simp,
    ← hν.eulerCharacteristic_compl hc hh (fun y hy h0 => ?_) hcrit] at h1
  · obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 2) X
    have h2 := (Surface.lowersEuler_loops hN (fun i => (hg.contMDiff i).continuous) hg.apply_zero
      hg.apply_one hg.eq_of_eq).eq
    rw [h1, hX] at h2
    push_cast at h2
    omega
  · obtain ⟨u, hu⟩ := hreg y hy (1 : ℝ)
    rw [h0] at hu
    exact zero_ne_one (α := ℝ) hu

end FurtherProofs.ContactClass
