/-
The frame of a neck turns equally often over all lifts of the core of a band.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Banded
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.OddRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TurnSign
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.LoopSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleDegree

/-!
# Turns over the lifts of the core of a band

The `k` lifts of the core of a band to the surface of `k`-th roots are levels of one map to the
circle, so every sign on the loops of this surface has the same value on them.  Hence a matrix of
positive determinant over the product of a circle and this surface is homotopic to the same rotation
over each of the tori around the lifts.

## Main results

* `FurtherProofs.PropertyP.sign_eq_of_core_lift`
* `FurtherProofs.PropertyP.BandedSurface.exists_turns`
-/

open Function FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [T2Space S] [CompactSpace S] [IsManifold (𝓡 2) ∞ S] {e : ℝ × ℝ → S} {k : ℕ} [NeZero k]

omit [CompactSpace S] [IsManifold (𝓡 2) ∞ S] in
theorem pathConnectedSpace_rootSpace (he : IsAnnularBand (𝓡 2) e)
    (hcon : IsConnected {s | dualMap e s = 1}) : PathConnectedSpace (RootSpace k (bandFun he)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (RootSpace k (bandFun he))
  exact pathConnectedSpace_iff_connectedSpace.2 (connectedSpace_rootSpace he hcon)

/-- **Signs have one value on all lifts of the core.** -/
theorem sign_eq_of_core_lift (o : Manifold.Orientation (𝓡 2) S) (hS : Surface.IsOfType S 2 0 0)
    (he : IsAnnularBand (𝓡 2) e) (hcon : IsConnected {s | dualMap e s = 1})
    {x : RootSpace k (bandFun he)} (φ : FundamentalGroup (RootSpace k (bandFun he)) x →* ℤˣ)
    {a a' : FundamentalGroup (RootSpace k (bandFun he)) x}
    {γ γ' : C(Circle, RootSpace k (bandFun he))} (ha : RepresentsLoop a γ)
    (ha' : RepresentsLoop a' γ')
    (hγ : ∀ t, (γ (Circle.exp (2 * Real.pi * t))).proj = e (t, 0))
    (hγ' : ∀ t, (γ' (Circle.exp (2 * Real.pi * t))).proj = e (t, 0)) : φ a = φ a' := by
  have hcov := RootSpace.isQuotientCoveringMap_proj (k := k) (F := bandFun he) fun s =>
    Circle.coe_ne_zero _
  have := connectedSpace_rootSpace he hcon (k := k)
  have := hcov.compactSpace_of_finite
  obtain ⟨j, -, hE⟩ := exists_isOfType_of_isQuotientCoveringMap hS hcov
  obtain ⟨d, hd, rfl⟩ := exists_windingSign_eq hE x φ
  have hloc := RootSpace.isLocalDiffeomorph_proj (k := k) (F := bandFun he) (𝓡 2) ∞
  have : IsManifold (𝓡 2) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 (RootSpace k (bandFun he)) := inferInstance
  let oE : Manifold.Orientation (𝓡 2) (RootSpace k (bandFun he)) :=
    o.comap RootSpace.proj (hloc.contMDiff.of_le (by simp)) fun p =>
      ((hloc p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have h1 (γ : C(Circle, RootSpace k (bandFun he)))
      (hγ : ∀ t, (γ (Circle.exp (2 * Real.pi * t))).proj = e (t, 0)) :=
    abs_circlePairing_root_eq he oE hd (fun p => Circle.norm_coe _)
      (γ.continuous.comp (by fun_prop)) hγ (hasDegree_circle d γ)
  have h2 := (h1 γ hγ).symm.trans (h1 γ' hγ')
  rw [windingSign_of_representsLoop d ha, windingSign_of_representsLoop d ha']
  rcases abs_eq_abs.1 h2 with h | h
  · rw [Int.cast_inj.1 h]
  · rw [← Int.cast_neg] at h
    rw [Int.cast_inj.1 h]
    simp

/-- The number of turns over the lifts of the core. -/
theorem turn_eq_of_core_lift (o : Manifold.Orientation (𝓡 2) S) (hS : Surface.IsOfType S 2 0 0)
    (he : IsAnnularBand (𝓡 2) e) (hcon : IsConnected {s | dualMap e s = 1})
    {M : RootSpace k (bandFun he) → Matrix (Fin 4) (Fin 4) ℝ} (hM : Continuous M)
    (hdet : ∀ p, 0 < (M p).det) {c c' : ℝ → RootSpace k (bandFun he)} (hc : Continuous c)
    (hc' : Continuous c') (hce : ∀ t, (c t).proj = e (t, 0)) (hce' : ∀ t, (c' t).proj = e (t, 0))
    {ε ε' : ZMod 2} (h : HasTurn (fun t => M (c t)) ε) (h' : HasTurn (fun t => M (c' t)) ε') :
    ε = ε' := by
  have := pathConnectedSpace_rootSpace he hcon (k := k)
  have hcircle {c : ℝ → RootSpace k (bandFun he)} (hc : Continuous c)
      (hce : ∀ t, (c t).proj = e (t, 0)) := exists_circleMap_eq hc fun t => RootSpace.ext
    ((hce _).trans ((he.periodic t 0).trans (hce t).symm))
    ((root_eq_of_core_lift he hc hce _).trans (root_eq_of_core_lift he hc hce t).symm)
  obtain ⟨γ, hγ⟩ := hcircle hc hce
  obtain ⟨γ', hγ'⟩ := hcircle hc' hce'
  let F : C(RootSpace k (bandFun he), Manifold.ClosedBall.PositiveFrames 4) :=
    ⟨fun p => positiveRows (M p) (hdet p), continuous_positiveRows hM hdet⟩
  obtain ⟨ξ, hξ⟩ := Manifold.ClosedBall.PositiveFrames.exists_monoidHom_four (F (γ 1))
  have ha := representsLoop_circleClass γ
  obtain ⟨a', ha'⟩ := exists_representsLoop (γ 1) γ'
  have h1 := h.sign_eq (fun t => hdet _) hξ (ha.map F) fun t => congrArg F (hγ t)
  have h2 := h'.sign_eq (fun t => hdet _) hξ (ha'.map F) fun t => congrArg F (hγ' t)
  exact eq_of_neg_one_pow_val (h1.symm.trans ((sign_eq_of_core_lift o hS he hcon
    (ξ.comp (FundamentalGroup.map F _)) ha ha' (fun t => by rw [hγ, hce]) fun t => by
      rw [hγ', hce']).trans h2))

/-- **Turns of a frame over the tori around the core.**  A matrix of positive determinant over the
product of a circle and the surface of roots is homotopic to one and the same rotation over the
products of the circle and the lifts of the core. -/
theorem BandedSurface.exists_turns (B : BandedSurface) {k : ℕ} [NeZero k]
    {M : ℝ × RootSpace k (bandFun B.isAnnularBand) → Matrix (Fin 4) (Fin 4) ℝ} (hM : Continuous M)
    (hdet : ∀ p, 0 < (M p).det) (hper : ∀ q, Periodic (fun t => M (t, q)) 1) :
    ∃ n : Fin 2 → ℤ, ∀ (c : ℝ → RootSpace k (bandFun B.isAnnularBand))
      (N : (Fin 2 → ℝ) × ℂ → Matrix (Fin 4) (Fin 4) ℝ), Continuous c →
      (∀ t, (c t).proj = B.band (t, 0)) → (∀ i j, ContDiff ℝ ∞ fun p => N p i j) →
      (∀ p, 0 < (N p).det) → (∀ i, Periodic N (Pi.single i 1, 0)) →
      (∀ s, N (s, 0) = M (s 0, c (s 1))) →
      ∃ γ : ℝ × (Fin 2 → ℝ) × ℂ → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ i j, ContDiff ℝ ∞ fun p => γ p i j) ∧ (∀ p, 0 < (γ p).det) ∧
        (∀ p, γ (0, p) = planeTurn (2 * Real.pi * ∑ i, n i * p.1 i)) ∧ (∀ p, γ (1, p) = N p) ∧
        ∀ t i, Periodic (fun p => γ (t, p)) (Pi.single i 1, 0) := by
  by_cases h : ∃ (c₀ : ℝ → RootSpace k (bandFun B.isAnnularBand))
      (N₀ : (Fin 2 → ℝ) × ℂ → Matrix (Fin 4) (Fin 4) ℝ), Continuous c₀ ∧
      (∀ t, (c₀ t).proj = B.band (t, 0)) ∧ (∀ i j, ContDiff ℝ ∞ fun p => N₀ p i j) ∧
      (∀ p, 0 < (N₀ p).det) ∧ (∀ i, Periodic N₀ (Pi.single i 1, 0)) ∧
      ∀ s, N₀ (s, 0) = M (s 0, c₀ (s 1))
  swap
  · exact ⟨0, fun c N h1 h2 h3 h4 h5 h6 => absurd ⟨c, N, h1, h2, h3, h4, h5, h6⟩ h⟩
  obtain ⟨c₀, N₀, hc₀, hce₀, hN₀, hdet₀, hper₀, hM₀⟩ := h
  obtain ⟨ε₀, γ₀, hγ₀, hγ₀', h0, h1, h2⟩ := exists_planeTurn_path hN₀ hdet₀ hper₀
  refine ⟨fun i => (ε₀ i).val, fun c N hc hce hN hdetN hperN hMN => ?_⟩
  obtain ⟨ε, γ, hγ, hγ', h3, h4, h5⟩ := exists_planeTurn_path hN hdetN hperN
  have h6 := hasTurn_of_path (fun i j => (hγ₀ i j).continuous) hγ₀' h0 h1 h2 (b := 0)
  have h7 := hasTurn_of_path (fun i j => (hγ i j).continuous) hγ' h3 h4 h5 (b := 0)
  simp only [hM₀, hMN] at h6 h7
  have h8 : ε = ε₀ := by
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have := pathConnectedSpace_rootSpace B.isAnnularBand B.isConnected (k := k)
      let q := PathConnectedSpace.somePath (c 0) (c₀ 0)
      refine (h7 0).unique (h6 0) (γ := fun s t => M (t, q.extend s))
        (hM.comp (continuous_snd.prodMk (q.continuous_extend.comp continuous_fst)))
        (fun s t => hdet _) (fun s => hper _) (funext fun t => ?_) (funext fun t => ?_)
      · simp
      · simp
    · refine turn_eq_of_core_lift B.orientation B.isOfType B.isAnnularBand B.isConnected
        (M := fun q => M (0, q)) (hM.comp (by fun_prop)) (fun q => hdet _) hc hc₀ hce hce₀ ?_ ?_
      · simpa using h7 1
      · simpa using h6 1
  subst h8
  exact ⟨γ, hγ, hγ', fun p => by simp [h3, torusAngle], h4, h5⟩

end FurtherProofs.PropertyP
