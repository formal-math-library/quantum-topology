/-
Isotopies of based diagrams keep the dimension of the hat homology modulo two.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Reduction
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.TopCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.WaveShifts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.HatSquare
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Extend.HatRank

/-!
# Isotopies keep the dimension of the hat homology

A move of upper circles is matched when the generators before it have partners after it, with one
small triangle through a cycle of the middle pair each, and the others are pairs that count one,
without cycles of domains along this matching.  A matched move keeps the dimension of the hat
homology modulo two.  Small translates and small fingers are matched, so isotopies off the
basepoints keep it.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Sections 7 and 9.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.hasSameHatRank_of_matched`: matched moves.
* `FloerTheory.BorderedUniqueness.Extend.hasSameHatRank_of_isotopic`: isotopies.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve topPoint)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower
  IsTranslateInvariant IsFingerInvariant)
open FloerTheory.BorderedUniqueness.Slide (CoreGenerator SlideArrow)
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Extend

variable {D : BasedDiagram} {b c : Fin D.d → Circle → D.Surface} {hb : IsDiagramFamily D b}
  {hc : IsDiagramFamily D c} {hab : CurveFamily.Crosses D.lower b}
  {hac : CurveFamily.Crosses D.lower c} {hbc : CurveFamily.Crosses b c}
  {h3 : circleSet D.lower ∩ circleSet b ∩ circleSet c = ∅}

/-- **A matched move keeps the dimension of the hat homology.** -/
theorem hasSameHatRank_of_matched
    (hadm : (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3).IsAdmissible)
    (θ : (withCircles hb hc hbc).Generator)
    (hθ : ∀ A : AnalyticData (withCircles hb hc hbc),
      ∀ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
      ∃ J ∈ O, A.IsPath J ∧ IsRegularBothWays (withCircles hb hc hbc) J ∧
        (withCircles hb hc hbc).hatDifferential J (Finsupp.single θ 1) = 0)
    {E : Type} [Fintype E] (e : CoreGenerator hb hab ⊕ (E ⊕ E) ≃ CoreGenerator hc hac)
    (units : ∀ Δ : MultiAnalyticData (withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3),
      ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)))) →
      ∀ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ n, IsTriangleFamily (range ∘ D.lower) (range ∘ b) (range ∘ c)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (L n)) →
        Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) →
        ∀ᶠ n in atTop, ∀ x : CoreGenerator hb hab,
          (rigidTriangles (range ∘ D.lower) (range ∘ b) (range ∘ c) D.w
            (L n) x.1 θ.1 (e (.inl x)).1).ncard = 1)
    (unitsPair : ∀ A : AnalyticData (withCircles (isDiagramFamily_lower D) hc hac),
      ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
        𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
        ∀ i, hatMatrix (withCircles (isDiagramFamily_lower D) hc hac) J (e (.inr (.inl i)))
          (e (.inr (.inr i))) = 1)
    (acyclic : ∀ p, ¬ Relation.TransGen (SlideArrow e θ.1) p p) :
    HasSameHatRank (withCircles (isDiagramFamily_lower D) hb hab)
      (withCircles (isDiagramFamily_lower D) hc hac) := by
  classical
  set N := withTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3
  have k01 : (0 : Fin 3) ≠ 1 := by decide
  have k02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData N
  have := (N.pair 0 1 k01).finite_generator
  have := (N.pair 0 2 k02).finite_generator
  let _ : Fintype (N.Generator 0 1) := Fintype.ofFinite (N.pair 0 1 k01).Generator
  let _ : Fintype (N.Generator 0 2) := Fintype.ofFinite (N.pair 0 2 k02).Generator
  refine hasSameHatRank_of_generic (P := N.pair 0 1 k01) (Q := N.pair 0 2 k02) (hadm.pair k01)
    (hadm.pair k02) (Δ.pairData 0 1 k01) (Δ.pairData 0 2 k02) fun X X' hX hX' => ?_
  obtain ⟨J, F, hJ, hlim, hF, hFlim, h⟩ := exists_triangleMatrix Δ hadm θ
    (hθ (Δ.pairData 1 2 (by decide)))
    (NearlySymmetricData.HoldsForGenericPath.and hX
      (holdsForGenericPath_isRegularBothWays (Δ.pairData 0 1 k01)))
    (NearlySymmetricData.HoldsForGenericPath.and hX'
      (holdsForGenericPath_isRegularBothWays (Δ.pairData 0 2 k02)))
  obtain ⟨n, hunit, hborn⟩ := ((units Δ J hJ hlim F hF hFlim).and ((tendsto_nhdsWithin_iff.2
    ⟨hlim 2, Eventually.of_forall fun n => hJ n 2⟩).eventually
      (unitsPair (Δ.pairData 0 2 k02)))).exists
  obtain ⟨⟨hXJ, hreg⟩, ⟨hXJ', hreg'⟩, hcomm⟩ := h n
  refine ⟨J n 0, J n 2, hXJ, hXJ', ?_⟩
  have hone : ∀ {r : ZMod 2}, r = 1 → r ≠ 0 := fun hr => hr ▸ one_ne_zero
  refine (nonempty_homologyEquiv_of_isMatrixEquivalence (s := fun _ => 0) (t := fun _ => 0)
    (isMatrixEquivalence_of_birth (E := E) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
      (fun _ _ h => absurd rfl h)
      (hatMatrix_mul_self (Δ.pairData 0 1 k01) (hadm.pair k01) (hJ n 0) hreg)
      (hatMatrix_mul_self (Δ.pairData 0 2 k02) (hadm.pair k02) (hJ n 2) hreg') hcomm e
      (fun x => hone ?_) (fun i => hone (hborn i)) fun p hp => acyclic p
        (Relation.TransGen.mono (fun p q h => ⟨h.1, ?_⟩) _ _ hp))).some.finrank_eq
  · exact (congrArg Nat.cast (hunit x)).trans Nat.cast_one
  · rcases p with x | i
    · obtain ⟨f, hf, hfw, hnn⟩ := exists_domain_of_triangleMatrix_ne_zero Δ (hF n) h.2
      exact ⟨f, Or.inl ⟨x, rfl, hf⟩, hfw, hnn⟩
    · obtain ⟨φ, f, hf, hfw, hnn⟩ :=
        Finger.exists_domain_of_hatMatrix_ne_zero (Δ.pairData 0 2 k02) (hJ n 2) h.2
      exact ⟨f, Or.inr ⟨i, φ, rfl, hf⟩, hfw, fun u hu => hnn u fun hu' =>
        hu'.elim (fun h => hu.1.2 (Or.inl h)) hu.2⟩

variable {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}

/-- **The top of two small waves is a cycle** at regular paths near the complex structure. -/
theorem exists_cycle_topPoint (hG : IsBandFamily (range D.w ∪ Q) G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') {hb : IsDiagramFamily D (bandCurve G v)}
    {hc : IsDiagramFamily D (bandCurve G v')}
    {hbc : CurveFamily.Crosses (bandCurve G v) (bandCurve G v')} :
    ∃ θ : (withCircles hb hc hbc).Generator, θ.1 = SymmetricProductSpace.mk (topPoint G v v') ∧
      ∀ A : AnalyticData (withCircles hb hc hbc),
      ∀ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
      ∃ J ∈ O, A.IsPath J ∧ IsRegularBothWays (withCircles hb hc hbc) J ∧
        (withCircles hb hc hbc).hatDifferential J (Finsupp.single θ 1) = 0 := by
  have hG' : IsBandFamily (range D.w) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun k p hp hm => hG.notMem k p hp (Or.inl hm)⟩
  let θ : (withCircles hb hc hbc).Generator := ⟨SymmetricProductSpace.mk (topPoint G v v'),
    ⟨_, fun k => (FloerAnalysis.Isotopy.topPoint_mem hG v v' k).1, rfl⟩,
    ⟨_, fun k => (FloerAnalysis.Isotopy.topPoint_mem hG v v' k).2, rfl⟩⟩
  refine ⟨θ, rfl, fun A O hO => ?_⟩
  obtain ⟨U, hU, hcyc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (eventually_hatDifferential_topPoint_eq_zero (D := withCircles hb hc hbc) hG' hv hv' hne
      (fun _ => rfl) (fun _ => rfl) A θ rfl)
  obtain ⟨J, hJ, hp, hreg⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
    (holdsForGenericPath_isRegularBothWays A) (inter_mem hO hU)
  exact ⟨J, hJ.1, hp, hreg, hcyc ⟨hJ.2, hp⟩⟩

/-- **Small translates** keep the dimension. -/
theorem isTranslateInvariant_hasSameHatRank : IsTranslateInvariant HasSameHatRank := by
  intro D Q G hc hx hQ hwit hG hoff
  obtain ⟨τ, hτ, ε, -, hwave⟩ := exists_waveShifts (ι := Fin 2) hc hx hQ hwit hG hoff
    (U := fun _ => univ) fun _ _ => univ_mem
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((continuous_abs.tendsto' (0 : ℝ) 0
    abs_zero).eventually_lt_const (lt_min hτ one_pos))] with s (hs : s ≠ 0) hsτ hc' hx'
  obtain ⟨hsτ, hs1⟩ := lt_min_iff.1 hsτ
  obtain ⟨hd, hy, e, hW⟩ := hwave ![0, s] (Fin.forall_fin_two.2 ⟨by simpa using hτ, hsτ⟩)
  have hne : (![0, s] : Fin 2 → ℝ) 0 ≠ ![0, s] 1 := hs.symm
  obtain ⟨hbc, h3⟩ := hW.generic 0 1 hne
  obtain ⟨hadm, hm⟩ := hW.matched 0 1 hne hbc h3
  obtain ⟨θ, hθ, hcyc⟩ := exists_cycle_topPoint (v := (0, 0)) (v' := (s, 0)) hG (by simp)
    (by simpa using hs1) (by simpa using hs.symm) (hb := hd 0) (hc := hd 1) (hbc := hbc)
  let σ : CoreGenerator (hd 0) (hy 0) ⊕ (PEmpty.{1} ⊕ PEmpty.{1}) ≃ CoreGenerator (hd 1) (hy 1) :=
    (Equiv.sumEmpty _ _).trans ((e 0).symm.trans (e 1))
  refine hasSameHatRank_of_matched (E := PEmpty.{1}) hadm θ hcyc σ
    (fun Δ J hJ hlim L hL hLlim => ?_) (fun _ => Eventually.of_forall fun _ i => i.elim)
    fun p hp => ?_
  · filter_upwards [hm.units Δ 1 le_rfl J hJ hlim L hL hLlim] with n hn x
    rw [hθ]
    exact hn x ((e 1) ((e 0).symm x))
      ⟨(e 0).symm x, congrArg Subtype.val ((e 0).apply_symm_apply x), rfl⟩
  · let u : CoreGenerator (hd 0) (hy 0) ⊕ PEmpty.{1} ≃ _ := (Equiv.sumEmpty _ _).trans (e 0).symm
    refine hW.acyclic (u p) (Relation.TransGen.lift u (fun x x' h =>
      ⟨fun he => h.1 (u.injective he), ?_⟩) _ _ hp)
    obtain ⟨f, hf, hfw, hnn⟩ := h.2
    rcases x' with x' | i'
    swap
    · exact i'.elim
    rcases hf with ⟨y, rfl, hf⟩ | ⟨i, -⟩
    · exact ⟨0, 1, _, f, by erw [Equiv.apply_symm_apply]; exact hf, hfw, hnn⟩
    · exact i.elim

/-- **Small fingers** keep the dimension. -/
theorem isFingerInvariant_hasSameHatRank : IsFingerInvariant HasSameHatRank := by
  intro D Q G a i₀ u₀ q ρ hc₀ hQ hwit hG W
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  filter_upwards [Finger.eventually_isFingerBirth_of_birth hc₀ hQ hwit hG W,
    Finger.eventually_waves hQ hwit hG ha] with s hs hw h₁ x₁ h₂ x₂
  obtain ⟨-, hv, hv', hsum, -, hne, hwitX, -⟩ := hw
  obtain ⟨-, -, E, _, e, hm⟩ := hs h₁ x₁ h₂ x₂
  have hbc : CurveFamily.Crosses (bandCurve G (-(s * a), 0)) (bandCurve G (s * a, 0)) :=
    fun i j x y h => (hG.isTransverse_waveGraph hv' hv hne).velocity_circleDescent
      (hG.isCircleSystem_waveGraph hv') (hG.isCircleSystem_waveGraph hv) i j x y h
  have h3 := FarFloer.Based.Isotopy.inter_waves_eq_empty (v := (-(s * a), 0)) (v' := (s * a, 0))
    hG hv' hv (A := circleSet D.lower)
    fun i u hu hm => by
      have h0 : Real.sin u = 0 := (mul_eq_zero.1 (show (-(s * a) - s * a) * Real.sin u = 0 by
        simpa [FloerAnalysis.Isotopy.wave] using hu)).resolve_left
          (sub_ne_zero.2 fun h => hne (congrArg (·, (0 : ℝ)) h))
      obtain ⟨k, z, hz⟩ := mem_iUnion.1 hm
      obtain ⟨σ, rfl⟩ := Circle.exp_surjective z
      exact W.ne_of_eq_zero i k σ u (by simp [h0])
        (hz.trans (by simp [FloerAnalysis.Isotopy.wave, h0]))
  have hadm := FarFloer.Based.Isotopy.isAdmissible_waveTriple (v := (-(s * a), 0))
    (v' := (s * a, 0)) hG (by linarith) (isDiagramFamily_lower D) h₁ h₂ x₁ hbc x₂ h3 hwitX
  obtain ⟨θ, hθ, hcyc⟩ := exists_cycle_topPoint hG hv' hv hne (hb := h₁) (hc := h₂) (hbc := hbc)
  refine hasSameHatRank_of_matched hadm θ hcyc e (fun Δ J hJ hlim L hL hLlim => ?_) hm.unitsPair
    (hm.acyclic _)
  filter_upwards [(hm.matched hbc h3).units Δ 1 le_rfl J hJ hlim L hL hLlim] with n hn x
  rw [hθ]
  exact hn x _ ⟨x, rfl, rfl⟩

/-- **Isotopies keep the dimension of the hat homology.** -/
theorem hasSameHatRank_of_isotopic {a c : Fin D.d → Circle → D.Surface} (hD : D.IsAdmissible)
    (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c)
    (hP : (withCircles ha hc hx).IsAdmissible)
    (hl : IsSmoothCircleIsotopy (range D.w) D.lower a)
    (hu : IsSmoothCircleIsotopy (range D.w) D.upper c) :
    HasSameHatRank D (withCircles ha hc hx) :=
  isMoveRelation_hasSameHatRank.of_isotopic isTranslateInvariant_hasSameHatRank
    isFingerInvariant_hasSameHatRank hD ha hc hx hP hl hu

end FloerTheory.BorderedUniqueness.Extend

end FurtherProofs.ImmersedCurves
