/-
Lemmas only: isotopies off a closed set as chains of small moves beside a fixed system.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.StepMoves
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.BandTranslate
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift

/-!
# Isotopies off a closed set

An isotopy of the second system of circles of a pair off a closed set is a chain of small translates
of bands and of small fingers at tangencies, all off this set.  The translates are carried by
diffeotopies that keep the circles of the first system.  So a relation between the partners of the
first system that follows such diffeotopies and holds across small fingers relates isotopic partners
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Proposition 2.2 and Theorem 7.3).

## Main results

* `FurtherProofs.ContactClass.rel_of_isotopy`
-/

open Set Function Filter Topology HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy
open HeegaardFloer.CurveFamily
open FarFloer.Signs (HasSmallMoves IsTangencyAt isCircleSystem_core)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- **Isotopies off a closed set**: a symmetric relation of partners of a fixed system which is
transitive, follows diffeotopies that fix the set and keep each circle of the system, and holds
across small fingers off the set, relates isotopic partners. -/
theorem rel_of_isotopy {d : ℕ} {K : Set S} (hK : IsClosed K) {a : Fin d → Circle → S}
    (ha : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    {N : (Fin d → Circle → S) → Prop} {R : (Fin d → Circle → S) → (Fin d → Circle → S) → Prop}
    (hemb : ∀ b, N b → (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) ∧
      (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) ∧
      (∀ i, Disjoint (range (b i)) K) ∧ Crosses a b)
    (hmove : ∀ b b', N b → IsSmoothCircleIsotopy K b b' →
      (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i)) →
      (Pairwise fun i j => Disjoint (range (b' i)) (range (b' j))) → Crosses a b' → N b')
    (hsymm : ∀ b b', R b b' → R b' b)
    (htrans : ∀ b₁ b₂ b₃, N b₁ → N b₂ → N b₃ → R b₁ b₂ → R b₂ b₃ → R b₁ b₃)
    (hdiff : ∀ b b' (Φ : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S), N b → N b' →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => Φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => (Φ p.1).symm p.2) →
      (∀ x, Φ 0 x = x) → (∀ t, ∀ x ∈ K, Φ t x = x) →
      (∀ t i, Φ t '' range (a i) = range (a i)) →
      range (fun i => Φ 1 '' range (b i)) = range (range ∘ b') → R b b')
    (hfinger : ∀ (G : Fin d → ℝ × ℝ → S) (r : ℝ) (i₀ : Fin d) (u₀ : ℝ) (q : ℝ → ℝ) (ρ : ℝ),
      IsBandFamily K G →
      IsTangencyAt G (fun _ u => r * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ →
      ∀ᶠ c in 𝓝[>] (0 : ℝ), N (bandCurve G (-(c * r), 0)) → N (bandCurve G (c * r, 0)) →
        R (bandCurve G (-(c * r), 0)) (bandCurve G (c * r, 0)))
    {b b' : Fin d → Circle → S} (hb : N b) (hb' : N b') (hiso : IsSmoothCircleIsotopy K b b') :
    R b b' := by
  set α : Fin d → ℝ → S := fun i => a i ∘ Circle.exp
  have hα : IsCircleSystem ∅ α := isCircleSystem_comp_exp ha had fun i => disjoint_empty _
  have hexp : ∀ (b : Fin d → Circle → S) i, range (b i ∘ Circle.exp) = range (b i) :=
    fun b i => Surjective.range_comp (f := Circle.exp) (fun u => ⟨_, Circle.exp_arg u⟩) (b i)
  -- the circles of a system of periodic curves
  set C : (Fin d → ℝ → S) → Fin d → Circle → S := fun X i => _root_.Manifold.circleDescent (X i)
  have hCr : ∀ X, IsCircleSystem K X → ∀ i, range (C X i) = range (X i) := fun X hX i =>
    _root_.Manifold.range_circleDescent (hX.periodic i)
  have hCx : ∀ X, IsCircleSystem K X → IsTransverse α X → Crosses a (C X) := by
    intro X hX ht i j s u hsu
    have := ht.velocity_circleDescent hα hX i j s u
      (by simpa [α, C, _root_.Manifold.circleDescent_comp_exp] using hsu)
    simpa [α, C, _root_.Manifold.circleDescent_comp_exp] using this
  have hCd : ∀ X, IsCircleSystem K X →
      Pairwise fun i j => Disjoint (range (C X i)) (range (C X j)) :=
    fun X hX i j hij => by simpa only [hCr X hX] using hX.disjoint hij
  have hrefl : ∀ {b b'}, N b → N b' → range (range ∘ b') = range (range ∘ b) → R b b' :=
    fun {b b'} u v hab => hdiff b b' (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞) u v contMDiff_snd
      contMDiff_snd (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => image_id _)
      ((congrArg range (funext fun i => image_id _)).trans hab.symm)
  have hconst : ∀ b b' : Fin d → Circle → S,
      (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) →
      (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) → (∀ i, Disjoint (range (b i)) K) →
      range (range ∘ b) = range (range ∘ b') → IsSmoothCircleIsotopy K b b' :=
    fun b b' h1 h2 h3 h4 => ⟨fun i p => b i p.2, fun i => (h1 i).contMDiff.comp contMDiff_snd, rfl,
      h4, fun t _ => ⟨fun i => ⟨h1 i, h3 i⟩, h2⟩⟩
  set T : (Fin d → ℝ → S) → (Fin d → ℝ → S) → Prop := fun X Y =>
    (N (C X) ↔ N (C Y)) ∧ (N (C X) → N (C Y) → R (C X) (C Y))
  have hiff : ∀ X Y, IsCircleSystem K X → IsCircleSystem K Y → IsTransverse α X →
      IsTransverse α Y → IsSmoothCircleIsotopy K (C X) (C Y) → (N (C X) ↔ N (C Y)) :=
    fun X Y hX hY hXt hYt hiso =>
    ⟨fun h => hmove _ _ h hiso (hY.isSmoothEmbedding_circleDescent ·) (hCd Y hY) (hCx Y hY hYt),
      fun h => hmove _ _ h (isSmoothCircleIsotopy_symm hiso)
        (hX.isSmoothEmbedding_circleDescent ·) (hCd X hX) (hCx X hX hXt)⟩
  have hT : HasSmallMoves K α T := by
    refine ⟨fun X Y hX hY hXt hYt hr => ?_, fun F hF hz₀ hFt => ?_,
      fun F r i₀ u₀ q ρ hF htan => ?_⟩
    · have hN : range (range ∘ C X) = range (range ∘ C Y) := congrArg range (funext fun i => by
        simp only [comp_apply, hCr X hX i, hCr Y hY i, hr i])
      refine ⟨hiff X Y hX hY hXt hYt (hconst _ _ (hX.isSmoothEmbedding_circleDescent ·) (hCd X hX)
        (fun i => ?_) hN), fun u v => hrefl u v hN.symm⟩
      rw [hCr X hX]
      exact disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hX.notMem i θ
    · have hsys₀ : IsCircleSystem K fun i u => F i (u, 0) := isCircleSystem_core hF
      filter_upwards [nhdsWithin_le_nhds (SmallTranslate.eventually_exists_translateIsotopy hF hα
          hFt (h := fun _ => Real.sin) (fun _ => Real.contDiff_sin) (fun _ => Real.sin_periodic)),
        nhdsWithin_le_nhds ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const
          (show |(0 : ℝ)| < 1 by simp))] with c hc hc1 hsys ht
      obtain ⟨Φ, hΦ, hΦ', hΦ0, -, -, hfix, hkeep, hcarry⟩ := hc
      refine ⟨?_, fun u v => hdiff _ _ Φ u v hΦ hΦ' (fun x => by rw [hΦ0]; rfl) hfix
        (fun t i => by simpa only [α, hexp] using hkeep t i) (congrArg range (funext fun i => ?_))⟩
      · have hg : FarFloer.Signs.bandGraph F (fun _ => Real.sin) c = waveGraph F (c, 0) :=
          funext₂ fun i u => by
            simp [FarFloer.Signs.bandGraph, waveGraph, FloerAnalysis.Isotopy.wave]
        rw [hg] at hsys ht ⊢
        rw [← FarFloer.Signs.waveGraph_zero] at hsys₀ hFt ⊢
        exact hiff _ _ hsys₀ hsys hFt ht
          (hF.isSmoothCircleIsotopy_bandCurve (by simp) (by simpa using hc1))
      · rw [hCr _ hsys₀, comp_apply, hCr _ hsys, hcarry]
    · have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * r| < 1 := by
        have h : Tendsto (fun c : ℝ => |c * r|) (𝓝 0) (𝓝 0) := by
          simpa using ((continuous_id.mul continuous_const).abs).tendsto (0 : ℝ)
        exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
      filter_upwards [hfinger F r i₀ u₀ q ρ hF htan, hsmall] with c hc hca hsys hsys' ht ht'
      simp only [FarFloer.Signs.bandGraph_sin, neg_mul] at hsys hsys' ht ht' ⊢
      exact ⟨hiff _ _ hsys' hsys ht' ht (hF.isSmoothCircleIsotopy_bandCurve
        (by simpa using hca) (by simpa using hca)), hc⟩
  have key : ∀ {X Y}, Relation.EqvGen T X Y → T X Y := by
    intro X Y h
    induction h with
    | rel X Y h => exact h
    | refl X => exact ⟨Iff.rfl, fun u v => hrefl u v rfl⟩
    | symm X Y _ ih => exact ⟨ih.1.symm, fun u v => hsymm _ _ (ih.2 v u)⟩
    | trans X Y W _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun u w => htrans _ _ _ u (ih.1.1 u) w
        (ih.2 u (ih.1.1 u)) (ih'.2 (ih.1.1 u) w)⟩
  -- the isotopy as a family of periodic curves, transverse at both ends
  obtain ⟨γ, hγ, hγp, hsys, h0, h1⟩ := exists_periodic_isotopy hiso
  have hend : ∀ (b : Fin d → Circle → S) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → N b →
      (range fun i => range fun θ => γ i (t, θ)) = range (range ∘ b) →
      IsTransverse α fun i θ => γ i (t, θ) := by
    intro b t ht hb heq
    obtain ⟨h1, h2, -, h3⟩ := hemb b hb
    refine (isTransverse_comp_exp ha h1 h3).of_range_eq (isCircleSystem_comp_exp (K := ∅) h1 h2
      fun i => disjoint_empty _) (hsys t ht) fun i => ?_
    obtain ⟨j, hj⟩ := heq.le (mem_range_self i)
    exact ⟨j, hj.symm.trans (hexp b j).symm⟩
  have hs0 := hsys 0 (by simp)
  have hs1 := hsys 1 (by simp)
  have ht0 := hend b 0 (by simp) hb h0
  have ht1 := hend b' 1 (by simp) hb' h1
  obtain ⟨hiff', hrel⟩ := key (FarFloer.Signs.eqvGen_of_isotopy hT hK
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) hα hγ hsys hγp ht0 ht1)
  have hN0 : range (range ∘ C fun i θ => γ i (0, θ)) = range (range ∘ b) := by
    rw [← h0]
    exact congrArg range (funext fun i => hCr _ hs0 i)
  have hN1 : range (range ∘ C fun i θ => γ i (1, θ)) = range (range ∘ b') := by
    rw [← h1]
    exact congrArg range (funext fun i => hCr _ hs1 i)
  have hu0 : N (C fun i θ => γ i (0, θ)) := by
    obtain ⟨h1, h2, h3, -⟩ := hemb b hb
    exact hmove _ _ hb (hconst _ _ h1 h2 h3 hN0.symm) (hs0.isSmoothEmbedding_circleDescent ·)
      (hCd _ hs0) (hCx _ hs0 ht0)
  have hv1 := hiff'.1 hu0
  exact htrans _ _ _ hb hv1 hb' (htrans _ _ _ hb hu0 hv1 (hrefl hb hu0 hN0) (hrel hu0 hv1))
    (hrefl hv1 hb' hN1.symm)

end FurtherProofs.ContactClass

end
