/-
Inner moves of one family of circles from small translates and fingers.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Pairs
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift

/-!
# Inner moves from small moves

An inner move of the upper circles is a chain of small translates by the sine and of small fingers
at tangencies, all in bands off the cap `X` and one witness, so every pair on the way is inner.

## Main results

* `FarFloer.Sutured.Nodes.IsInnerMoveRelation.of_innerMove`: a move of the upper circles.
-/

noncomputable section

open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsCircleWitness IsBandFamily IsCircleSystem IsTransverse bandCurve
  waveGraph exists_periodic_isotopy isCircleSystem_comp_exp isTransverse_comp_exp
  disjoint_of_isotopy)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily)
open FarFloer.Signs (isCircleSystem_core)
open scoped Manifold ContDiff Topology Real

namespace FarFloer.Sutured.Nodes

variable {D : BasedDiagram} {X Q : Set D.Surface} {a : Fin D.d → Circle → D.Surface}

/-- The circles `c` form with `a` an inner pair with the witness `Q`. -/
structure IsNode (D : BasedDiagram) (X Q : Set D.Surface) (a c : Fin D.d → Circle → D.Surface) :
    Prop where
  /-- An inner pair. -/
  pair : IsInnerPair D X (a, c)
  /-- With the witness. -/
  witness : IsCircleWitness (range D.w) Q a c

/-- Isotopic crossing families are nodes together. -/
theorem IsNode.move {c c' : Fin D.d → Circle → D.Surface} (h : IsNode D X Q a c)
    (hX : IsClosed X) (hwX : range D.w ⊆ X) (hQ : Q.Finite)
    (hiso : IsSmoothCircleIsotopy (X ∪ Q) c c')
    (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i))
    (hdis : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)))
    (hx : CurveFamily.Crosses a c') : IsNode D X Q a c' :=
  have hK : IsClosed (X ∪ Q) := hX.union hQ.isClosed
  have hw := h.witness.move hK (union_subset_union_left Q hwX) hiso
  ⟨.of_witness h.pair.lower
      (h.pair.upper.move hK (hwX.trans subset_union_left) hiso hemb hdis) hx
      (disjoint_union_right.1 h.pair.disjoint).1
      ((disjoint_of_isotopy hiso).mono_left subset_union_left) hw, hw⟩

/-- **An inner move of the upper circles keeps a relation** that holds for small translates and
small fingers. -/
theorem IsInnerMoveRelation.of_innerMove {R : CirclePair D → CirclePair D → Prop}
    (hR : IsInnerMoveRelation X R) (htr : IsInnerTranslateInvariant X R)
    (hfi : IsInnerFingerInvariant X R) (hX : IsClosed X) (hwX : range D.w ⊆ X)
    {c c' : Fin D.d → Circle → D.Surface} (hp : IsInnerPair D X (a, c))
    (hp' : IsInnerPair D X (a, c')) (h : IsInnerMove X a c c') : R (a, c) (a, c') := by
  obtain ⟨Q, hQ, hwit, hiso⟩ := h
  set K : Set D.Surface := X ∪ Q
  have hK : IsClosed K := hX.union hQ.isClosed
  have hXK : X ⊆ K := subset_union_left
  set α : Fin D.d → ℝ → D.Surface := fun i => a i ∘ Circle.exp
  have hα : IsCircleSystem ∅ α := isCircleSystem_comp_exp hp.lower.isSmoothEmbedding
    hp.lower.disjoint fun i => disjoint_empty _
  have hexp : ∀ (b : Fin D.d → Circle → D.Surface) i, range (b i ∘ Circle.exp) = range (b i) :=
    fun b i => Surjective.range_comp (f := Circle.exp) (fun u => ⟨_, Circle.exp_arg u⟩) (b i)
  have hmemα : ∀ {p}, p ∈ circleSet a → ∃ j σ, α j σ = p := by
    intro p hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨σ, hσ⟩ := (hexp a j).ge hj
    exact ⟨j, σ, hσ⟩
  set N : (Fin D.d → ℝ → D.Surface) → Fin D.d → Circle → D.Surface :=
    fun Y i => Manifold.circleDescent (Y i)
  have hNr : ∀ Y, IsCircleSystem K Y → ∀ i, range (N Y i) = range (Y i) := fun Y hY i =>
    Manifold.range_circleDescent (hY.periodic i)
  have hNx : ∀ Y, IsCircleSystem K Y → IsTransverse α Y → CurveFamily.Crosses a (N Y) := by
    intro Y hY ht i j s u hsu
    have := ht.velocity_circleDescent hα hY i j s u
      (by simpa [α, N, Manifold.circleDescent_comp_exp] using hsu)
    simpa [α, N, Manifold.circleDescent_comp_exp] using this
  have hmove : ∀ {Y} {b : Fin D.d → Circle → D.Surface}, IsCircleSystem K Y → IsTransverse α Y →
      IsNode D X Q a b → IsSmoothCircleIsotopy K b (N Y) → IsNode D X Q a (N Y) :=
    fun {Y} _ hY hYt h hi => h.move hX hwX hQ hi (hY.isSmoothEmbedding_circleDescent ·)
      (fun i j hij => by simpa only [hNr Y hY] using hY.disjoint hij) (hNx Y hY hYt)
  -- the relation between systems, and that it is one of small moves
  set T : (Fin D.d → ℝ → D.Surface) → (Fin D.d → ℝ → D.Surface) → Prop := fun Y Z =>
    (IsNode D X Q a (N Y) ↔ IsNode D X Q a (N Z)) ∧
      (IsNode D X Q a (N Y) → R (a, N Y) (a, N Z))
  have hiff : ∀ Y Z, IsCircleSystem K Y → IsCircleSystem K Z → IsTransverse α Y →
      IsTransverse α Z → IsSmoothCircleIsotopy K (N Y) (N Z) →
      (IsNode D X Q a (N Y) ↔ IsNode D X Q a (N Z)) := fun Y Z hY hZ hYt hZt hiso =>
    ⟨fun h => hmove hZ hZt h hiso, fun h => hmove hY hYt h (MOV.isSmoothCircleIsotopy_symm hiso)⟩
  have hT : Signs.HasSmallMoves K α T := by
    refine ⟨fun Y Z hY hZ hYt hZt hr => ?_, fun F hF hz₀ hFt => ?_,
      fun F s i₀ u₀ q ρ hF htan => ?_⟩
    · have hN : range (range ∘ N Y) = range (range ∘ N Z) := congrArg range (funext fun i => by
        simp only [comp_apply, hNr Y hY i, hNr Z hZ i, hr i])
      have hi : IsSmoothCircleIsotopy K (N Y) (N Z) := by
        refine ⟨fun i p => N Y i p.2,
          fun i => (hY.isSmoothEmbedding_circleDescent i).contMDiff.comp contMDiff_snd, rfl, hN,
          fun t _ => ⟨fun i => ⟨hY.isSmoothEmbedding_circleDescent i, ?_⟩, fun i j hij => ?_⟩⟩
        · show Disjoint (range (N Y i)) K
          rw [hNr Y hY]
          exact disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hY.notMem i θ
        · show Disjoint (range (N Y i)) (range (N Y j))
          simpa only [hNr Y hY] using hY.disjoint hij
      exact ⟨hiff Y Z hY hZ hYt hZt hi, fun u =>
        hR.range_eq u.pair (hmove hZ hZt u hi).pair rfl hN⟩
    · have hsys₀ : IsCircleSystem K fun i u => F i (u, 0) := isCircleSystem_core hF
      have hsmall : ∀ᶠ c in 𝓝[≠] (0 : ℝ), |c| < 1 := nhdsWithin_le_nhds
        ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simp))
      have hev : ∀ᶠ c in 𝓝[≠] (0 : ℝ), IsNode D X Q a (bandCurve F 0) →
          IsInnerPair D X (a, bandCurve F (c, 0)) →
            R (a, bandCurve F 0) (a, bandCurve F (c, 0)) := by
        by_cases hnode : IsNode D X Q a (bandCurve F 0)
        · exact (htr a Q F hnode.pair hQ hnode.witness hF fun i u hu hm => by
              obtain ⟨j, σ, hσ⟩ := hmemα hm
              exact hz₀ i j σ u hu hσ).mono fun c hc _ => hc
        · exact Eventually.of_forall fun c u => absurd u hnode
      filter_upwards [hev, hsmall] with c hc hc1 hsys htr'
      have hg : Signs.bandGraph F (fun _ => Real.sin) c = waveGraph F (c, 0) :=
        funext₂ fun i u => by simp [Signs.bandGraph, waveGraph, FloerAnalysis.Isotopy.wave]
      rw [hg] at hsys htr' ⊢
      rw [← Signs.waveGraph_zero] at hsys₀ hFt ⊢
      have h := hiff _ _ hsys₀ hsys hFt htr'
        (hF.isSmoothCircleIsotopy_bandCurve (by simp) (by simpa using hc1))
      exact ⟨h, fun u => hc u (h.1 u).pair⟩
    · have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * s| < 1 := by
        have h : Tendsto (fun c : ℝ => |c * s|) (𝓝 0) (𝓝 0) := by
          simpa using ((continuous_id.mul continuous_const).abs).tendsto (0 : ℝ)
        exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
      by_cases hcore : IsDiagramFamily D (bandCurve F 0) ∧
          IsCircleWitness (range D.w) Q a (bandCurve F 0)
      · have hsys₀ : IsCircleSystem K (waveGraph F 0) := hF.isCircleSystem_waveGraph (by simp)
        have hXc : Disjoint X (circleSet (bandCurve F 0)) := by
          refine disjoint_iUnion_right.2 fun i => disjoint_left.2 fun x hx hxc => ?_
          rw [bandCurve, Manifold.range_circleDescent (hsys₀.periodic i)] at hxc
          obtain ⟨θ, rfl⟩ := hxc
          exact hsys₀.notMem i θ (hXK hx)
        filter_upwards [hfi a Q F s i₀ u₀ q ρ hp.lower hcore.1
          (disjoint_union_right.2 ⟨(disjoint_union_right.1 hp.disjoint).1, hXc⟩) hQ hcore.2 hF
          htan, hsmall] with c hc hca hsys hsys' ht ht'
        simp only [Signs.bandGraph_sin, neg_mul] at hsys hsys' ht ht' ⊢
        have h := hiff _ _ hsys' hsys ht' ht (hF.isSmoothCircleIsotopy_bandCurve
          (by simpa using hca) (by simpa using hca))
        exact ⟨h, fun u => hc u.pair (h.1 u).pair⟩
      · filter_upwards [hsmall] with c hca hsys hsys' ht ht'
        simp only [Signs.bandGraph_sin, neg_mul] at hsys hsys' ht ht' ⊢
        refine ⟨hiff _ _ hsys' hsys ht' ht (hF.isSmoothCircleIsotopy_bandCurve
          (by simpa using hca) (by simpa using hca)), fun u => absurd ?_ hcore⟩
        have hiso := hF.isSmoothCircleIsotopy_bandCurve (v := (-(c * s), 0)) (v' := 0)
          (by simpa using hca) (by simp)
        have hsys₀ : IsCircleSystem K (waveGraph F 0) := hF.isCircleSystem_waveGraph (by simp)
        exact ⟨u.pair.upper.move hK (hwX.trans hXK) hiso
            (hsys₀.isSmoothEmbedding_circleDescent ·) (fun i j hij => by
              simpa only [bandCurve, Manifold.range_circleDescent (hsys₀.periodic _)]
                using hsys₀.disjoint hij),
          u.witness.move hK (union_subset_union_left Q hwX) hiso⟩
  have key : ∀ {Y Z}, Relation.EqvGen T Y Z → (IsNode D X Q a (N Y) ↔ IsNode D X Q a (N Z)) ∧
      (IsNode D X Q a (N Y) → R (a, N Y) (a, N Z)) := by
    intro Y Z h
    induction h with
    | rel Y Z h => exact h
    | refl Y => exact ⟨Iff.rfl, fun u => hR.range_eq u.pair u.pair rfl rfl⟩
    | symm Y Z _ ih => exact ⟨ih.1.symm, fun u => hR.symm (ih.2 (ih.1.2 u))⟩
    | trans Y Z W _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun u => hR.trans (ih.2 u) (ih'.2 (ih.1.1 u))⟩
  -- the isotopy as a family of periodic curves, transverse at both ends
  obtain ⟨γ, hγ, hγp, hsys, h0, h1⟩ := exists_periodic_isotopy hiso
  have hs0 := hsys 0 (by simp)
  have hs1 := hsys 1 (by simp)
  have hend : ∀ (b : Fin D.d → Circle → D.Surface) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      IsDiagramFamily D b → CurveFamily.Crosses a b →
      (range fun i => range fun θ => γ i (t, θ)) = range (range ∘ b) →
      IsTransverse α fun i θ => γ i (t, θ) := by
    intro b t ht hb hbx heq
    refine (isTransverse_comp_exp hp.lower.isSmoothEmbedding hb.isSmoothEmbedding hbx).of_range_eq
      (isCircleSystem_comp_exp (K := ∅) hb.isSmoothEmbedding hb.disjoint fun i => disjoint_empty _)
      (hsys t ht) fun i => ?_
    obtain ⟨j, hj⟩ := heq.le (mem_range_self i)
    exact ⟨j, hj.symm.trans (hexp b j).symm⟩
  have ht0 := hend c 0 (by simp) hp.upper hp.crosses h0
  have ht1 := hend c' 1 (by simp) hp'.upper hp'.crosses h1
  obtain ⟨hiff', hrel⟩ := key (Signs.eqvGen_of_isotopy hT hK (show (0 : ℝ) < 1 / 4 by norm_num)
    (by norm_num) hα hγ hsys hγp ht0 ht1)
  have hN0 : range (range ∘ N fun i θ => γ i (0, θ)) = range (range ∘ c) := by
    rw [← h0]
    exact congrArg range (funext fun i => hNr _ hs0 i)
  have hN1 : range (range ∘ N fun i θ => γ i (1, θ)) = range (range ∘ c') := by
    rw [← h1]
    exact congrArg range (funext fun i => hNr _ hs1 i)
  have hset0 : circleSet (N fun i θ => γ i (0, θ)) = circleSet c :=
    Based.Isotopy.circleSet_eq_of_range hN0
  obtain ⟨hd, F, G, hF, hG, hW⟩ := hwit
  have hw0 : IsCircleWitness (range D.w) Q a (N fun i θ => γ i (0, θ)) :=
    ⟨by rwa [hset0], F, G, hF, hG.trans hN0.symm, hW⟩
  have hu0 : IsNode D X Q a (N fun i θ => γ i (0, θ)) := by
    refine ⟨.of_witness hp.lower ⟨fun i => hs0.isSmoothEmbedding_circleDescent i, fun i j hij => ?_,
      ?_, ?_⟩ (hNx _ hs0 ht0) (disjoint_union_right.1 hp.disjoint).1
      (hset0 ▸ (disjoint_union_right.1 hp.disjoint).2) hw0, hw0⟩
    · simpa only [hNr _ hs0] using hs0.disjoint hij
    · rw [hset0]
      exact hp.upper.w_notMem
    · rw [hset0]
      exact hp.upper.component
  exact hR.trans (hR.trans (hR.range_eq hp hu0.pair rfl hN0.symm) (hrel hu0))
    (hR.range_eq (hiff'.1 hu0).pair hp' rfl hN1)

end FarFloer.Sutured.Nodes
