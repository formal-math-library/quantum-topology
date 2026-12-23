import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.WoundSystems

/-!
# Guards from winding

A system on the surface of a stage is isotopic, off a given finite set, to one wound so often
that it has, with each of finitely many given systems, a guard in a given neighbourhood of the
basepoint which these systems miss (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Lemmas 5.4 and 5.6).  The neighbourhood is at the choice
of the caller, so that an isotopy of the given systems can avoid the guard.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.isGuard_of_isWindingWitness`: winding witnesses are guards.
* `FurtherProofs.DInvariant.FloerTheory.exists_isGuard_winding`: wound systems with guards in a
  neighbourhood. -/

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
  {a b : Fin A.diagram.d → Circle → A.diagram.Surface} {Q : Set A.diagram.Surface}

/-- **Winding witnesses are guards**, when they wind more often than a bound of the pairing as a
function of the coefficients on the wound system asks. -/
theorem isGuard_of_isWindingWitness [ConnectedSpace M.carrier] (hside : IsSide A.side)
    (g : A.IsSystemPair a b) {F G : CutFamily A.diagram.Surface (Fin A.diagram.d)}
    (hF : F.union = Manifold3.circleSet a) (hG : G.union = Manifold3.circleSet b)
    {h : (Fin A.diagram.d → ℤ) →+ ℝ}
    (hh : IsPairingFunction o (closure A.side) A.sideᶜ A.map G s h) {C N : ℕ}
    (hC : ∀ v, |h v| ≤ C * ∑ i, |(v i : ℝ)|) (hN : C * A.diagram.d < N)
    (hQ : Disjoint Q (Manifold3.circleSet a ∪ Manifold3.circleSet b))
    (hw : IsWindingWitness G F (range A.diagram.w) Q N) : IsGuard o f s A a b Q := by
  classical
  have hι := A.placed.isEmbedding
  have hS := A.closure_inter_compl
  have hfa := isCurveFamily_of_isSystem g.lower
  have hfb := isCurveFamily_of_isSystem g.upper
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hw₀ := range_w A m₀
  rw [hw₀] at hw
  obtain ⟨h', hh'⟩ := exists_isPairingFunction hside F o s
  refine ⟨hQ, F, G, h', hF, hG, hh', ?_⟩
  rw [hw₀]
  intro v u L hL hv
  -- the two functions agree on the coefficients of a lift
  have hpair : (h'.comp (-AddMonoidHom.id (Fin A.diagram.d → ℤ))) v = h u := by
    obtain ⟨ψ, hψ, hψv⟩ := hL.exists_isPeriodicDomain
    set φ : M.carrier → ℤ := Function.extend A.map ψ 0
    have hφ : ∀ x, φ (A.map x) = ψ x := fun x => hι.injective.extend_apply _ _ x
    have hper : Manifold3.IsPeriodicDomain (range A.map)
        (Manifold3.circleSet fun i => A.map ∘ a i) (Manifold3.circleSet fun i => A.map ∘ b i)
        {A.map (A.diagram.w m₀)} φ := by
      rw [← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_singleton,
        ← hF, ← hG]
      exact Diag.isPeriodicDomain_image hι ((funext hφ : φ ∘ A.map = ψ).symm ▸ hψ)
    obtain ⟨k, hk⟩ := exists_pairing hside g hper o s
    have e₁ := (hh'.eq_of_lift hι hS hfa hfb g.crosses hF hG hL
      (fun x _ => by rw [hφ, hψv]) ).1 hk
    have e₂ := (hh.eq_of_lift hι hS hfb hfa (crosses_symm g.crosses) hG hF hL.swap
      (fun x _ => by rw [liftValue_swap, hφ, hψv])).2 hk
    simp [← e₂, e₁]
  obtain ⟨hval, hzero⟩ := hw u v L hL.swap
  have hu : u ≠ 0 := fun h0 => hv (hzero h0)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (lt_of_le_of_lt (Nat.zero_le _) hN)
  have hpos : (0 : ℝ) < |(u i : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hi)
  refine ⟨fun _ k hk => ?_, fun _ _ => ?_⟩
  · obtain ⟨q, hq, hlt⟩ := hw.exists_lt hL.swap (fun h0 => hu h0.1)
      (C := C) (k := k) (by rwa [Fintype.card_fin]) <| by
        have h1 := (le_abs_self (h u)).trans (hC u)
        rw [← hpair, hk] at h1
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact ⟨q, hq, by rwa [liftValue_swap] at hlt⟩
  · obtain ⟨q, hq, hqv⟩ := hval i 1 (Or.inl rfl)
    obtain ⟨q', hq', hqv'⟩ := hval i (-1) (Or.inr rfl)
    rw [liftValue_swap] at hqv hqv'
    have hne : (N : ℝ) * u i ≠ 0 := mul_ne_zero hNpos.ne' (Int.cast_ne_zero.2 hi)
    rcases lt_or_gt_of_ne hne with h0 | h0
    · exact ⟨⟨q', hq', by linarith⟩, q, hq, by linarith⟩
    · exact ⟨⟨q, hq, by linarith⟩, q', hq', by linarith⟩

/-- **Wound systems with guards**: a system is isotopic off a finite set with the basepoint to
one that crosses finitely many given systems and has with each a guard in a given neighbourhood
of the basepoint that they miss. -/
theorem exists_isGuard_winding [ConnectedSpace M.carrier] (hside : IsSide A.side) (f : Flavour)
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
    {avoid : Set A.diagram.Surface} (hfin : avoid.Finite) (hwa : range A.diagram.w ⊆ avoid)
    (hb : IsSystem avoid b) (hbB : A.BoundsIn A.sideᶜ b) {κ : Type*} [Finite κ]
    {α : κ → Fin A.diagram.d → Circle → A.diagram.Surface}
    (hα : ∀ k, IsSystem (range A.diagram.w) (α k))
    (hαB : ∀ k, A.BoundsIn (closure A.side) (α k)) {U : Set A.diagram.Surface} (hU : IsOpen U)
    (hwU : range A.diagram.w ⊆ U) (hαU : ∀ k, Disjoint U (Manifold3.circleSet (α k))) :
    ∃ (b' : Fin A.diagram.d → Circle → A.diagram.Surface) (Q : Set A.diagram.Surface),
      IsSystem avoid b' ∧ IsSmoothCircleIsotopy avoid b b' ∧ Q.Finite ∧ Q ⊆ U ∧
      ∀ k, A.IsSystemPair (α k) b' ∧ IsGuard o f s A (α k) b' Q := by
  obtain ⟨b', Q, G, h, C, N, hb', hiso, hQf, hQU, hQb, hG, hh, hC, hN, hk⟩ :=
    exists_wound_system hside o s hfin hwa hb hα hU hwU hαU
  refine ⟨b', Q, hb', hiso, hQf, hQU, fun k => ?_⟩
  have g : A.IsSystemPair (α k) b' :=
    { card_eq := rfl
      lower := hα k
      upper := hb'.mono hwa
      crosses := crosses_symm (hk k).1
      lower_bounds := hαB k
      upper_bounds := hbB.of_isotopy (fun x _ => (A.map_mem x).2) hiso }
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles (hα k).isSmoothEmbedding (hα k).disjoint
  have hFu : F.union = Manifold3.circleSet (α k) := by
    simp only [CutFamily.union, Manifold3.circleSet, hF]
  exact ⟨g, isGuard_of_isWindingWitness hside g hFu hG hh hC hN
    (disjoint_union_right.2 ⟨(hαU k).mono_left hQU, hQb⟩) ((hk k).2 F hFu)⟩

end FurtherProofs.DInvariant.FloerTheory

end
