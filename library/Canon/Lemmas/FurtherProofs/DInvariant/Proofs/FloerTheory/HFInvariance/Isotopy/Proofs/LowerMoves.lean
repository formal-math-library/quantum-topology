import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.Segments

/-!
# Guards and moves of the first system

A guard stays one when the first system moves off it and the basepoint, since a diffeotopy that
fixes these points carries the move to one of the second system.  So a first system can be wound
to have a guard with each of finitely many second systems in a neighbourhood of the basepoint
that they miss (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Lemmas 5.4 and 5.6).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.IsGuard.moveLower`: guards follow isotopies of the first
  system.
* `FurtherProofs.DInvariant.FloerTheory.exists_isGuard_winding_lower`: wound first systems with
  guards. -/

open Set Function Topology Canon HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.Isotopy
  FurtherProofs.DInvariant.FloerAnalysis.Isotopy _root_.FloerAnalysis.SpinAdmissible

open HeegaardFloer.CurveFamily

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a a' b b' : Fin A.diagram.d → Circle → A.diagram.Surface} {Q : Set A.diagram.Surface}

/-- A guard depends on the circles as sets of points. -/
theorem IsGuard.congr (hQ : IsGuard o f s A a b Q)
    (ha : Manifold3.circleSet a' = Manifold3.circleSet a)
    (hb : Manifold3.circleSet b' = Manifold3.circleSet b) : IsGuard o f s A a' b' Q := by
  obtain ⟨hd, F, G, h, hF, hG, hh, hw⟩ := hQ
  exact ⟨ha.symm ▸ hb.symm ▸ hd, F, G, h, hF.trans ha.symm, hG.trans hb.symm, hh, hw⟩

/-- **Guards follow isotopies of the first system** that avoid them and the basepoint. -/
theorem IsGuard.moveLower (hQ : IsGuard o f s A a b Q) (hQf : Q.Finite)
    (hb : IsSystem (range A.diagram.w) b)
    (hiso : IsSmoothCircleIsotopy (range A.diagram.w ∪ Q) a a') : IsGuard o f s A a' b Q := by
  obtain ⟨Φ, hΦ, hfix, hcarry⟩ := exists_isBasedDiffeotopy
    ((finite_range A.diagram.w).union hQf).isClosed subset_union_left hiso
  have hQ' := hQ.map hΦ hcarry (carries_comp (Φ 1) b)
  rw [(image_congr fun x hx => hfix 1 x (.inr hx)).trans (image_id' Q)] at hQ'
  exact hQ'.move hQf (isSmoothCircleIsotopy_symm
    (isotopy_comp hΦ hfix (isSystem_union hb (disjoint_union_right.1 hQ.1).2)).2)

/-- Winding witnesses of the first system are guards, when they wind more often than a bound of
the pairing as a function of the coefficients on it asks. -/
theorem isGuard_of_isWindingWitness_lower {F G : CutFamily A.diagram.Surface (Fin A.diagram.d)}
    (hF : F.union = Manifold3.circleSet a) (hG : G.union = Manifold3.circleSet b)
    {h : (Fin A.diagram.d → ℤ) →+ ℝ}
    (hh : IsPairingFunction o (closure A.side) A.sideᶜ A.map F s h) {C N : ℕ}
    (hC : ∀ v, |h v| ≤ C * ∑ i, |(v i : ℝ)|) (hN : C * A.diagram.d < N)
    (hQ : Disjoint Q (Manifold3.circleSet a ∪ Manifold3.circleSet b))
    (hw : IsWindingWitness F G (range A.diagram.w) Q N) : IsGuard o f s A a b Q := by
  refine ⟨hQ, F, G, h, hF, hG, hh, fun v u L hL hv => ?_⟩
  obtain ⟨hval, -⟩ := hw v u L hL
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (lt_of_le_of_lt (Nat.zero_le _) hN)
  refine ⟨fun _ k hk => ?_, fun _ _ => ?_⟩
  · refine hw.exists_lt hL (fun h0 => hv h0.1) (C := C) (by rwa [Fintype.card_fin]) ?_
    have h1 := (le_abs_self (h (-v))).trans (hC (-v))
    simp only [Pi.neg_apply, Int.cast_neg, abs_neg] at h1
    have h2 : h (-v) = 2 * k := hk
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · obtain ⟨q, hq, hqv⟩ := hval i 1 (Or.inl rfl)
    obtain ⟨q', hq', hqv'⟩ := hval i (-1) (Or.inr rfl)
    have hne : (N : ℝ) * v i ≠ 0 := mul_ne_zero hNpos.ne' (Int.cast_ne_zero.2 hi)
    rcases lt_or_gt_of_ne hne with h0 | h0
    · exact ⟨⟨q', hq', by linarith⟩, q, hq, by linarith⟩
    · exact ⟨⟨q, hq, by linarith⟩, q', hq', by linarith⟩

/-- **Wound first systems with guards**: a system is isotopic off a finite set with the basepoint
to one that crosses finitely many given systems and has with each a guard in a given
neighbourhood of the basepoint that they miss. -/
theorem exists_isGuard_winding_lower [ConnectedSpace M.carrier] (hside : IsSide A.side)
    (f : Flavour) (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
    {avoid : Set A.diagram.Surface} (hfin : avoid.Finite) (hwa : range A.diagram.w ⊆ avoid)
    (ha : IsSystem avoid a) (haB : A.BoundsIn (closure A.side) a) {κ : Type*} [Finite κ]
    {β : κ → Fin A.diagram.d → Circle → A.diagram.Surface}
    (hβ : ∀ k, IsSystem (range A.diagram.w) (β k))
    (hβB : ∀ k, A.BoundsIn A.sideᶜ (β k)) {U : Set A.diagram.Surface} (hU : IsOpen U)
    (hwU : range A.diagram.w ⊆ U) (hβU : ∀ k, Disjoint U (Manifold3.circleSet (β k))) :
    ∃ (a' : Fin A.diagram.d → Circle → A.diagram.Surface) (Q : Set A.diagram.Surface),
      IsSystem avoid a' ∧ IsSmoothCircleIsotopy avoid a a' ∧ Q.Finite ∧ Q ⊆ U ∧
      ∀ k, A.IsSystemPair a' (β k) ∧ IsGuard o f s A a' (β k) Q := by
  obtain ⟨a', Q, F, h, C, N, ha', hiso, hQf, hQU, hQa, hF, hh, hC, hN, hk⟩ :=
    exists_wound_system hside o s hfin hwa ha hβ hU hwU hβU
  refine ⟨a', Q, ha', hiso, hQf, hQU, fun k => ?_⟩
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles (hβ k).isSmoothEmbedding (hβ k).disjoint
  have hGu : G.union = Manifold3.circleSet (β k) := by
    simp only [CutFamily.union, Manifold3.circleSet, hG]
  exact ⟨⟨rfl, ha'.mono hwa, hβ k, (hk k).1,
      haB.of_isotopy (fun x _ => (A.map_mem x).1) hiso, hβB k⟩,
    isGuard_of_isWindingWitness_lower hF hGu hh hC hN
      (disjoint_union_right.2 ⟨hQa, (hβU k).mono_left hQU⟩) ((hk k).2 G hGu)⟩

end FurtherProofs.DInvariant.FloerTheory

end
