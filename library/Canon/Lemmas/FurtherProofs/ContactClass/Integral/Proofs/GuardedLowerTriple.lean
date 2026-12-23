/-
Lemmas only: a guard of a pair makes admissible triples with another first system.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.GuardedTriple

/-!
# Admissible triples from guards, for two first systems

On the surface of a stage let the circles of a second first system be combinations of those of the
first one in homology, and let the periodic domains of the two vanish on a guard of the first one
and an upper system.  A multiple of a sum of periodic domains of the three pairs takes on the guard
the values of a periodic domain of the guarded pair, and the pairing of either pair is one function
of the coefficients on the upper system.  So the triple is admissible.

## Main results

* `FurtherProofs.ContactClass.isAdmissibleForPairings_of_isGuard_lower`: the triple.
-/

open Set Function Topology Canon HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy FloerTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Pairings

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a b : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- The pairings of a lift read on the first and on the second family agree. -/
private theorem pairing_neg_eq (hside : IsSide A.side) (g : A.IsSystemPair a b)
    {F G : CutFamily A.diagram.Surface (Fin A.diagram.d)} (hF : F.union = Manifold3.circleSet a)
    (hG : G.union = Manifold3.circleSet b) {h h' : (Fin A.diagram.d → ℤ) →+ ℝ}
    (hh : IsPairingFunction o (closure A.side) A.sideᶜ A.map F s h)
    (hh' : IsPairingFunction o (closure A.side) A.sideᶜ A.map G s h') {w : A.diagram.Surface}
    {v u : Fin A.diagram.d → ℤ} {L : C(A.diagram.Surface, ℝ)}
    (hL : IsPeriodicLift F G {w} v u L) : h (-v) = h' u := by
  have hι := A.placed.isEmbedding
  have hfa := isCurveFamily_of_isSystem g.lower
  have hfb := isCurveFamily_of_isSystem g.upper
  obtain ⟨ψ, hψ, hψv⟩ := hL.exists_isPeriodicDomain
  have hφ : ∀ x, extend A.map ψ 0 (A.map x) = ψ x := fun x => hι.injective.extend_apply _ _ x
  obtain ⟨k, hk⟩ := exists_pairing hside g (z := A.map w) (φ := extend A.map ψ 0) (by
    rw [← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_singleton,
      ← hF, ← hG]
    exact Diag.isPeriodicDomain_image hι ((funext hφ : extend A.map ψ 0 ∘ A.map = ψ).symm ▸ hψ))
    o s
  exact ((hh.eq_of_lift hι A.closure_inter_compl hfa hfb g.crosses hF hG hL fun x _ => by
    rw [hφ, hψv]).1 hk).symm.trans <|
      (hh'.eq_of_lift hι A.closure_inter_compl hfb hfa (crosses_symm g.crosses) hG hF hL.swap
        fun x _ => by rw [liftValue_swap, hφ, hψv]).2 hk

end Pairings

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {A : Stage X.toClosed}
  {a a' b : Fin A.diagram.d → Circle → A.diagram.Surface} {Q : Set A.diagram.Surface}

/-- **Guards make admissible triples** with another first system. -/
theorem isAdmissibleForPairings_of_isGuard_lower (hside : IsSide A.side)
    (hw : A.map '' range A.diagram.w = {X.basepoint})
    (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b) (haa' : Crosses a a')
    (hguard : IsGuard X.orientation f s A a b Q)
    (hadm : Manifold3.IsAdmissibleDiagram univ a a' (range A.diagram.w))
    (hspan : ∀ i, ∃ n : Fin A.diagram.d → ℤ, ∀ u : C(A.diagram.Surface, Circle),
      Circle.degree (u.comp ⟨a' i, (g'.lower.isSmoothEmbedding i).isEmbedding.continuous⟩) =
        ∑ k, n k * Circle.degree
          (u.comp ⟨a k, (g.lower.isSmoothEmbedding k).isEmbedding.continuous⟩))
    (hQa' : Disjoint Q (Manifold3.circleSet a'))
    (hQ : ∀ φ : A.diagram.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a)
      (Manifold3.circleSet a') (range A.diagram.w) φ → ∀ q ∈ Q, φ q = 0) :
    IsAdmissibleForPairings (closure A.side ∩ A.sideᶜ) (fun i => A.map ∘ a i)
      (fun i => A.map ∘ a' i) (fun i => A.map ∘ b i) X.basepoint (fun _ k => k = 0)
      (A.pairing s a' b) (A.pairing s a b) f := by
  obtain ⟨hQd, F, G, h, hFu, hGu, hh, hwit⟩ := hguard
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hw₀ := range_w A m₀
  rw [hw₀] at hwit
  have hι := A.placed.isEmbedding
  have hS := A.closure_inter_compl
  have hz : A.map (A.diagram.w m₀) = X.basepoint := by
    have h' := hw
    rwa [hw₀, image_singleton, singleton_eq_singleton_iff] at h'
  have hfa := isCurveFamily_of_isSystem g.lower
  have hfb := isCurveFamily_of_isSystem g.upper
  have hfa' := isCurveFamily_of_isSystem g'.lower
  obtain ⟨H, hH⟩ := exists_cutFamily_of_circles g'.lower.isSmoothEmbedding g'.lower.disjoint
  have hHu : H.union = Manifold3.circleSet a' := by
    simp only [CutFamily.union, Manifold3.circleSet, hH]
  obtain ⟨hG, hhG⟩ := exists_isPairingFunction hside G X.orientation s
  have hwn : A.diagram.w m₀ ∉ G.union ∪ F.union ∪ H.union := by
    rw [hFu, hGu, hHu]
    rintro ((h' | h') | h') <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    · exact disjoint_left.1 (g.upper.disjoint_avoid i) hi (mem_range_self _)
    · exact disjoint_left.1 (g.lower.disjoint_avoid i) hi (mem_range_self _)
    · exact disjoint_left.1 (g'.lower.disjoint_avoid i) hi (mem_range_self _)
  have hQn : Q ⊆ (G.union ∪ F.union ∪ H.union)ᶜ := by
    rw [hFu, hGu, hHu, union_comm (Manifold3.circleSet b)]
    rintro q hq (h' | h')
    · exact disjoint_left.1 hQd hq h'
    · exact disjoint_left.1 hQa' hq h'
  have key : IsAdmissibleForPairings (range A.map) (fun i => A.map ∘ b i) (fun i => A.map ∘ a i)
      (fun i => A.map ∘ a' i) (A.map (A.diagram.w m₀)) (A.pairing s a b) (fun _ k => k = 0)
      (A.pairing s a' b) f := by
    refine isAdmissibleForPairings_of_sums (h := hG) hι hfb hfa hfa' (crosses_symm g.crosses) haa'
      (crosses_symm g'.crosses) hGu hFu hHu hwn hQn
      (fun φ k v u L hL hv => (hhG.eq_of_lift hι hS hfb hfa (crosses_symm g.crosses) hGu hFu hL
        hv).2) (fun _ _ hk => hk)
      (fun φ k v u L hL hv => (hhG.eq_of_lift hι hS hfb hfa' (crosses_symm g'.crosses) hGu hHu hL
        hv).2) (hw₀ ▸ hadm)
      fun v₁ u₁ L₁ u₂ w₂ L₂ v₃ w₃ L₃ hL₁ hL₂ hL₃ hv => ?_
    obtain ⟨N, u', L', hN, hL'⟩ := exists_isPeriodicLift_nsmul g.lower g'.lower hFu hHu hspan
      (A.diagram.w m₀) (w₂ + w₃)
    obtain ⟨u, L, hL, hval⟩ := exists_isPeriodicLift_of_sum hL₁ hL₂ hL₃ hL'
    refine isFlavourWitness_of_nsmul hN ?_ fun q hq => (hval q).trans ?_
    · have hu : u ≠ 0 := by
        rintro rfl
        exact smul_ne_zero (Int.natCast_ne_zero.2 hN.ne') hv
          (coeff_eq_zero_of_isSystem g.upper hGu hL.swap)
      have hW := hwit _ _ _ hL.swap hu
      rw [AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, AddMonoidHom.id_apply,
        pairing_neg_eq hside g hFu hGu hh hhG hL.swap, map_zsmul, zsmul_eq_mul,
        Int.cast_natCast] at hW
      exact hW.congr fun q _ => (liftValue_swap ..).symm
    · obtain ⟨ψ, hψ, hψv⟩ := hL'.exists_isPeriodicDomain
      rw [hψv, hQ ψ (by rwa [← hFu, ← hHu, hw₀]) q hq, Int.cast_zero, sub_zero]
  rw [hS, ← hz]
  exact isAdmissibleForPairings_reverse (isAdmissibleForPairings_swap key) rfl
    (fun _ _ h => h) (fun _ _ h => h) fun _ _ h => h

end FurtherProofs.ContactClass

end
