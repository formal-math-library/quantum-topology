import Canon.Lemmas.FloerApplications.Signs.Finger.StepMoves
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.Segments

/-!
# Guarded moves as small moves

A move of the second system of a pair off a guard and the basepoint is a chain of small translates
by the sine and of small fingers at tangencies, all off the guard, so that every pair on the way is
admitted for the class and the flavour.  So a symmetric relation of pairs which follows
diffeotopies, is transitive through admitted pairs and holds for the two small moves relates any
two admitted pairs of isotopic systems (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Proposition 2.2 and Theorem 7.3).

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.IsGuardedTranslateInvariant`,
  `FurtherProofs.DInvariant.FloerTheory.IsGuardedFingerInvariant`: the small moves.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.isIsotopyRelation_of_small_moves`: such relations follow
  guarded moves. -/

open Set Function Filter Topology Canon HeegaardFloer

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.Isotopy

open HeegaardFloer.CurveFamily

open FarFloer.Signs (HasSmallMoves IsTangencyAt isCircleSystem_core)

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- `R` holds from a guarded pair, the second system the cores of bands off the basepoint and the
guard, to its small translates by the sine. -/
def IsGuardedTranslateInvariant (o : _root_.Manifold.Orientation (𝓡 3) M.carrier) (f : Flavour)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (A : Stage M)
    (R : (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) → Prop) : Prop :=
  ∀ (a : Fin A.diagram.d → Circle → A.diagram.Surface) (Q : Set A.diagram.Surface)
    (G : Fin A.diagram.d → ℝ × ℝ → A.diagram.Surface) (_ : A.IsSystemPair a (bandCurve G 0)),
    Q.Finite → IsGuard o f s A a (bandCurve G 0) Q →
    IsBandFamily (range A.diagram.w ∪ Q) G →
    (∀ i u, Real.sin u = 0 → G i (u, 0) ∉ Manifold3.circleSet a) →
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ _ : A.IsSystemPair a (bandCurve G (c, 0)),
      R a (bandCurve G 0) a (bandCurve G (c, 0))

/-- `R` holds across small fingers at a tangency of guarded cores. -/
def IsGuardedFingerInvariant (o : _root_.Manifold.Orientation (𝓡 3) M.carrier) (f : Flavour)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (A : Stage M)
    (R : (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) → Prop) : Prop :=
  ∀ (a : Fin A.diagram.d → Circle → A.diagram.Surface) (Q : Set A.diagram.Surface)
    (G : Fin A.diagram.d → ℝ × ℝ → A.diagram.Surface) (r : ℝ) (i₀ : Fin A.diagram.d) (u₀ : ℝ)
    (q : ℝ → ℝ) (ρ : ℝ),
    Q.Finite → IsGuard o f s A a (bandCurve G 0) Q →
    IsBandFamily (range A.diagram.w ∪ Q) G →
    IsTangencyAt G (fun _ u => r * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ →
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (_ : A.IsSystemPair a (bandCurve G (-(c * r), 0)))
      (_ : A.IsSystemPair a (bandCurve G (c * r, 0))),
      R a (bandCurve G (-(c * r), 0)) a (bandCurve G (c * r, 0))

variable {a b b' : Fin A.diagram.d → Circle → A.diagram.Surface} {Q : Set A.diagram.Surface}

/-- An isotopic family is a system. -/
theorem isSystem_of_isotopy {S : Set A.diagram.Surface} (hS : IsClosed S)
    (hwS : range A.diagram.w ⊆ S) (hb : IsSystem (range A.diagram.w) b)
    (hiso : IsSmoothCircleIsotopy S b b')
    (hemb : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hdis : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j))) :
    IsSystem (range A.diagram.w) b' := by
  obtain ⟨Φ, hΦ, -, hcarry⟩ := exists_isBasedDiffeotopy hS hwS hiso
  refine ⟨hemb, hdis, fun i => ?_, ?_⟩
  · exact (((disjoint_of_isotopy hiso).mono_left hwS).mono_right
      (subset_iUnion (fun i => range (b' i)) i)).symm
  · show IsPreconnected (Manifold3.circleSet b')ᶜ
    rw [hcarry.circleSet_eq, ← image_compl_eq (f := Φ 1) (Φ 1).bijective]
    exact hb.isPreconnected_compl.image _ (Φ 1).continuous.continuousOn

/-- A pair stays one, with its guard, while the second system moves off the guard. -/
theorem isSystemPair_guard_move (g : A.IsSystemPair a b) (hQ : IsGuard o f s A a b Q)
    (hQf : Q.Finite) (hiso : IsSmoothCircleIsotopy (range A.diagram.w ∪ Q) b b')
    (hemb : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hdis : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j))) (hx : Crosses a b') :
    A.IsSystemPair a b' ∧ IsGuard o f s A a b' Q :=
  ⟨{ card_eq := rfl
     lower := g.lower
     upper := isSystem_of_isotopy ((finite_range A.diagram.w).union hQf).isClosed
       subset_union_left g.upper hiso hemb hdis
     crosses := hx
     lower_bounds := g.lower_bounds
     upper_bounds := g.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hiso },
    hQ.move hQf hiso⟩

/-- The identity at all times. -/
theorem isBasedDiffeotopy_refl (A : Stage M) :
    IsBasedDiffeotopy A fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) A.diagram.Surface ∞ :=
  ⟨contMDiff_snd, contMDiff_snd, fun _ => rfl, fun _ _ => rfl⟩

/-- **Relations that hold for small moves follow guarded moves**, and so are relations of
isotopies. -/
theorem isIsotopyRelation_of_small_moves (hside : IsSide A.side)
    {R : (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) → Prop}
    (hsymm : ∀ a b a' b', R a b a' b' → R a' b' a b)
    (htrans : ∀ a₁ b₁ a₂ b₂ a₃ b₃ (g₁ : A.IsSystemPair a₁ b₁) (g₂ : A.IsSystemPair a₂ b₂)
      (g₃ : A.IsSystemPair a₃ b₃), g₁.stage.IsAdmissibleFor o f s →
      g₂.stage.IsAdmissibleFor o f s → g₃.stage.IsAdmissibleFor o f s →
      R a₁ b₁ a₂ b₂ → R a₂ b₂ a₃ b₃ → R a₁ b₁ a₃ b₃)
    (hdiff : ∀ a b a' b' (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b')
      (Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface),
      g.stage.IsAdmissibleFor o f s → g'.stage.IsAdmissibleFor o f s → IsBasedDiffeotopy A Φ →
      Carries (Φ 1) a a' → Carries (Φ 1) b b' → R a b a' b')
    (htr : IsGuardedTranslateInvariant o f s A R) (hfi : IsGuardedFingerInvariant o f s A R) :
    IsIsotopyRelation o f s A R := by
  refine ⟨htrans, hdiff, fun a c c' g g' Q hQ hguard hiso => ?_⟩
  set K : Set A.diagram.Surface := range A.diagram.w ∪ Q
  have hK : IsClosed K := ((finite_range A.diagram.w).union hQ).isClosed
  set α : Fin A.diagram.d → ℝ → A.diagram.Surface := fun i => a i ∘ Circle.exp
  have hα : IsCircleSystem ∅ α := isCircleSystem_comp_exp g.lower.isSmoothEmbedding
    g.lower.disjoint fun i => disjoint_empty _
  have hexp : ∀ (b : Fin A.diagram.d → Circle → A.diagram.Surface) i,
      range (b i ∘ Circle.exp) = range (b i) :=
    fun b i => Surjective.range_comp (f := Circle.exp) (fun u => ⟨_, Circle.exp_arg u⟩) (b i)
  have hmemα : ∀ {p}, p ∈ Manifold3.circleSet a → ∃ j σ, α j σ = p := by
    intro p hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨σ, hσ⟩ := (hexp a j).ge hj
    exact ⟨j, σ, hσ⟩
  set N : (Fin A.diagram.d → ℝ → A.diagram.Surface) → Fin A.diagram.d → Circle →
      A.diagram.Surface := fun X i => _root_.Manifold.circleDescent (X i)
  have hNr : ∀ X, IsCircleSystem K X → ∀ i, range (N X i) = range (X i) := fun X hX i =>
    _root_.Manifold.range_circleDescent (hX.periodic i)
  have hNx : ∀ X, IsCircleSystem K X → IsTransverse α X → Crosses a (N X) := by
    intro X hX ht i j s u hsu
    have := ht.velocity_circleDescent hα hX i j s u
      (by simpa [α, N, _root_.Manifold.circleDescent_comp_exp] using hsu)
    simpa [α, N, _root_.Manifold.circleDescent_comp_exp] using this
  have hNd : ∀ X, IsCircleSystem K X →
      Pairwise fun i j => Disjoint (range (N X i)) (range (N X j)) :=
    fun X hX i j hij => by simpa only [hNr X hX] using hX.disjoint hij
  -- nodes: guarded pairs
  let Node : (Fin A.diagram.d → Circle → A.diagram.Surface) → Prop :=
    fun b => A.IsSystemPair a b ∧ IsGuard o f s A a b Q
  have hadm : ∀ {b} (u : Node b), u.1.stage.IsAdmissibleFor o f s :=
    fun u => u.2.isAdmissibleFor u.1 hside
  have hrefl : ∀ {b b'}, Node b → Node b' → range (range ∘ b') = range (range ∘ b) →
      R a b a b' := fun {b b'} u v hab =>
    hdiff a b a b' u.1 v.1 (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) A.diagram.Surface ∞) (hadm u)
      (hadm v) (isBasedDiffeotopy_refl A)
      (congrArg range (funext fun i => image_id _))
      ((congrArg range (funext fun i => image_id _)).trans hab.symm)
  set T : (Fin A.diagram.d → ℝ → A.diagram.Surface) →
      (Fin A.diagram.d → ℝ → A.diagram.Surface) → Prop := fun X Y =>
    (Node (N X) ↔ Node (N Y)) ∧ (Node (N X) → Node (N Y) → R a (N X) a (N Y))
  have hiff : ∀ X Y, IsCircleSystem K X → IsCircleSystem K Y → IsTransverse α X →
      IsTransverse α Y → IsSmoothCircleIsotopy K (N X) (N Y) →
      (Node (N X) ↔ Node (N Y)) := fun X Y hX hY hXt hYt hiso =>
    ⟨fun h => isSystemPair_guard_move h.1 h.2 hQ hiso (hY.isSmoothEmbedding_circleDescent ·)
        (hNd Y hY) (hNx Y hY hYt),
      fun h => isSystemPair_guard_move h.1 h.2 hQ (isSmoothCircleIsotopy_symm hiso)
        (hX.isSmoothEmbedding_circleDescent ·) (hNd X hX) (hNx X hX hXt)⟩
  have hT : HasSmallMoves K α T := by
    refine ⟨fun X Y hX hY hXt hYt hr => ?_, fun F hF hz₀ hFt => ?_,
      fun F r i₀ u₀ q ρ hF htan => ?_⟩
    · have hN : range (range ∘ N X) = range (range ∘ N Y) := congrArg range (funext fun i => by
        simp only [comp_apply, hNr X hX i, hNr Y hY i, hr i])
      refine ⟨hiff X Y hX hY hXt hYt ?_, fun u v => hrefl u v hN.symm⟩
      refine ⟨fun i p => N X i p.2,
        fun i => (hX.isSmoothEmbedding_circleDescent i).contMDiff.comp contMDiff_snd, rfl, hN,
        fun t _ => ⟨fun i => ⟨hX.isSmoothEmbedding_circleDescent i, ?_⟩, hNd X hX⟩⟩
      show Disjoint (range (N X i)) K
      rw [hNr X hX]
      exact disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hX.notMem i θ
    · have hsys₀ : IsCircleSystem K fun i u => F i (u, 0) := isCircleSystem_core hF
      have hsmall : ∀ᶠ c in 𝓝[≠] (0 : ℝ), |c| < 1 := nhdsWithin_le_nhds
        ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simp))
      have hev : ∀ᶠ c in 𝓝[≠] (0 : ℝ), Node (bandCurve F 0) → Node (bandCurve F (c, 0)) →
          R a (bandCurve F 0) a (bandCurve F (c, 0)) := by
        by_cases hnode : Node (bandCurve F 0)
        · exact (htr a Q F hnode.1 hQ hnode.2 hF fun i u hu hm => by
              obtain ⟨j, σ, hσ⟩ := hmemα hm
              exact hz₀ i j σ u hu hσ).mono fun c hc _ v => hc v.1
        · exact Eventually.of_forall fun c u => absurd u hnode
      filter_upwards [hev, hsmall] with c hc hc1 hsys htr'
      have hg : FarFloer.Signs.bandGraph F (fun _ => Real.sin) c = waveGraph F (c, 0) :=
        funext₂ fun i u => by simp [FarFloer.Signs.bandGraph, waveGraph, FloerAnalysis.Isotopy.wave]
      rw [hg] at hsys htr' ⊢
      rw [← FarFloer.Signs.waveGraph_zero] at hsys₀ hFt ⊢
      exact ⟨hiff _ _ hsys₀ hsys hFt htr'
        (hF.isSmoothCircleIsotopy_bandCurve (by simp) (by simpa using hc1)), hc⟩
    · have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * r| < 1 := by
        have h : Tendsto (fun c : ℝ => |c * r|) (𝓝 0) (𝓝 0) := by
          simpa using ((continuous_id.mul continuous_const).abs).tendsto (0 : ℝ)
        exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
      by_cases hcore : IsGuard o f s A a (bandCurve F 0) Q
      · filter_upwards [hfi a Q F r i₀ u₀ q ρ hQ hcore hF htan, hsmall]
          with c hc hca hsys hsys' ht ht'
        simp only [FarFloer.Signs.bandGraph_sin, neg_mul] at hsys hsys' ht ht' ⊢
        exact ⟨hiff _ _ hsys' hsys ht' ht (hF.isSmoothCircleIsotopy_bandCurve
          (by simpa using hca) (by simpa using hca)), fun u v => hc u.1 v.1⟩
      · filter_upwards [hsmall] with c hca hsys hsys' ht ht'
        simp only [FarFloer.Signs.bandGraph_sin, neg_mul] at hsys hsys' ht ht' ⊢
        exact ⟨hiff _ _ hsys' hsys ht' ht (hF.isSmoothCircleIsotopy_bandCurve
          (by simpa using hca) (by simpa using hca)), fun u => absurd (u.2.move hQ
            (hF.isSmoothCircleIsotopy_bandCurve (v := (-(c * r), 0)) (v' := 0)
              (by simpa using hca) (by simp))) hcore⟩
  have key : ∀ {X Y}, Relation.EqvGen T X Y → T X Y := by
    intro X Y h
    induction h with
    | rel X Y h => exact h
    | refl X => exact ⟨Iff.rfl, fun u v => hrefl u v rfl⟩
    | symm X Y _ ih => exact ⟨ih.1.symm, fun u v => hsymm _ _ _ _ (ih.2 v u)⟩
    | trans X Y W _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun u w => htrans _ _ _ _ _ _ u.1 (ih.1.1 u).1 w.1 (hadm u)
        (hadm (ih.1.1 u)) (hadm w) (ih.2 u (ih.1.1 u)) (ih'.2 (ih.1.1 u) w)⟩
  -- the isotopy as a family of periodic curves, transverse at both ends
  obtain ⟨γ, hγ, hγp, hsys, h0, h1⟩ := exists_periodic_isotopy hiso
  have hs0 := hsys 0 (by simp)
  have hs1 := hsys 1 (by simp)
  have hend : ∀ (b : Fin A.diagram.d → Circle → A.diagram.Surface) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      A.IsSystemPair a b → (range fun i => range fun θ => γ i (t, θ)) = range (range ∘ b) →
      IsTransverse α fun i θ => γ i (t, θ) := by
    intro b t ht hb heq
    refine (isTransverse_comp_exp g.lower.isSmoothEmbedding hb.upper.isSmoothEmbedding
      hb.crosses).of_range_eq (isCircleSystem_comp_exp (K := ∅) hb.upper.isSmoothEmbedding
        hb.upper.disjoint fun i => disjoint_empty _) (hsys t ht) fun i => ?_
    obtain ⟨j, hj⟩ := heq.le (mem_range_self i)
    exact ⟨j, hj.symm.trans (hexp b j).symm⟩
  have ht0 := hend c 0 (by simp) g h0
  have ht1 := hend c' 1 (by simp) g' h1
  obtain ⟨hiff', hrel⟩ := key (FarFloer.Signs.eqvGen_of_isotopy hT hK
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) hα hγ hsys hγp ht0 ht1)
  have hu : Node c := ⟨g, hguard⟩
  have hv : Node c' := ⟨g', hguard.move hQ hiso⟩
  have hN0 : range (range ∘ N fun i θ => γ i (0, θ)) = range (range ∘ c) := by
    rw [← h0]
    exact congrArg range (funext fun i => hNr _ hs0 i)
  have hN1 : range (range ∘ N fun i θ => γ i (1, θ)) = range (range ∘ c') := by
    rw [← h1]
    exact congrArg range (funext fun i => hNr _ hs1 i)
  have hu0 : Node (N fun i θ => γ i (0, θ)) :=
    isSystemPair_guard_move g hguard hQ
      ((isSystem_union g.upper (disjoint_union_right.1 hguard.1).2).isSmoothCircleIsotopy hN0)
      (hs0.isSmoothEmbedding_circleDescent ·) (hNd _ hs0) (hNx _ hs0 ht0)
  have hv1 := hiff'.1 hu0
  exact htrans _ _ _ _ _ _ g hv1.1 g' (hadm hu) (hadm hv1) (hadm hv)
    (htrans _ _ _ _ _ _ g hu0.1 hv1.1 (hadm hu) (hadm hu0) (hadm hv1) (hrefl hu hu0 hN0)
      (hrel hu0 hv1))
    (hrefl hv1 hv hN1.symm)

end FurtherProofs.DInvariant.FloerTheory

end
