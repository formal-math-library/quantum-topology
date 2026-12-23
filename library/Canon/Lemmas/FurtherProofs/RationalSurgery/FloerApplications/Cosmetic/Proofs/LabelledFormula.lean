/-
The rational surgery formula with the labels of the classes kept.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.DehnSurgery.Cosmetic.Proofs.MeridianDiagrams
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelChoices
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelExistence

/-!
# The rational surgery formula with labelled classes

In the proof of the rational surgery formula the class of the index `i` is the one in which `q`
times the turn label of a generator of the diagram of the surgery is `c - i`, for one residue `c`;
the surface of that diagram lies in the surgered manifold through a surgery map.
So whatever holds of every such naming of the classes holds of a bijection with which the cones
compute the plus homology, structure by structure.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `FarFloer.Cosmetic.exists_diagrams_of_labels`: one pair of diagrams with the labelled classes.
* `FarFloer.Cosmetic.exists_rationalSurgery_of_labels`: the formula with labelled classes.
-/

open scoped Manifold ContDiff Topology Real DirectSum Polynomial ENNReal
open Set Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer KnotFloer
  KnotFloer.SurgeryFormula FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open _root_.FarFloer
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **One pair of diagrams with the pieces of all classes and their labels.**  A property of every
naming of the classes of a surgery diagram by `c - i`, through `q` times the turn label, holds of
a naming with which, at generic paths, the classes have the homology of the cones. -/
theorem exists_diagrams_of_labels {q : ℕ} {n : ℤ} (hz : T.IsZeroFramed) (hq : 0 < q) (hn : n ≠ 0)
    (hqn : IsCoprime (q : ℤ) n)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
      (fun _ => (q : ℤ)) o)
    {Ξ : (Fin n.natAbs → SmoothEulerStructure (𝓡 3) Y) → Prop}
    (hΞ : ∀ (G : SurgeryGeometry T q n) (Hb : Fin (G.t + 1) → ℝ → ℝ)
      (M : Fin (G.t + 1) → ℝ × ℝ → ℝ) (R : ℝ × ℝ → ℝ) (Hw : ℝ → ℝ), G.F.IsBandLifts Hb M →
      IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R →
      IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ
        (M G.F.μ) R Hw →
      ∀ (A₁ : AnalyticData G.knotPair) (A : AnalyticData G.surgeryPair)
        (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
          (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
          (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
        (U₁ U₂ : Set Y) (j : G.S → Y)
        (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
          (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
          (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j),
        (∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y,
          IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => n) (fun _ => (q : ℤ)) o g ∧
            j = g ∘ (level G.collar ∘ G.Φ)) →
        IsSecondBasepoint K (G.knotDiagram A₁ hc₁) G.F.zPoint →
        (G.surgeryDiagram A hc).IsAdmissible →
        ∀ r : ZMod n.natAbs → SmoothEulerStructure (𝓡 3) Y, Bijective r →
          (∀ i, (G.surgeryDiagram A hc).spinGenerators (r i) =
            {x | (q : ZMod n.natAbs) * surgeryLabel n.natAbs (shiftedFamily G.F G.φ G.γ)
              (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw) x.1 = i}) →
          ∀ c : ZMod n.natAbs, Ξ fun i => r (c - (i : ℕ))) :
    ∃ (D₁ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₁ : D₁.Surface)
      (D : AnalyticDiagram o) (t : Fin n.natAbs → SmoothEulerStructure (𝓡 3) Y),
      0 < D₁.genus ∧ IsSecondBasepoint K D₁ z₁ ∧ D.IsAdmissible ∧ Bijective t ∧ Ξ t ∧
      ∀ P, FarFloer.HoldsForKnotComplex K D₁ z₁ P →
        D.HoldsForGenericPath fun J => ∀ i : Fin n.natAbs,
          ∃ M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators (t i)) M},
          ∃ (C₁ : KnotComplex D₁.Generator) (hC₁ : HasFlipEquivalence C₁), P C₁ ∧
            HasRelativelyGradedEquiv (R := ZMod 2)
              (coneHomologyDegree C₁ hC₁ (fun k => ((i : ℤ) + n * k) / q) 1)
              (D.homologyDegree J .plus (D.spinGenerators (t i)) M) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨k, M₀, A₀, δ₀, hall⟩ := exists_invariant_self (exists_knotComplex_model K)
  obtain ⟨G⟩ := exists_surgeryGeometry T hz hY.2.1 hq hqn
  obtain ⟨Hb, M, R, Hw, hM, hR, hHw⟩ := G.exists_lifts
  obtain ⟨Hb', H, -, hW, hM', hH, -⟩ := G.exists_bandWindow hM hR
  obtain ⟨κ, hκ⟩ := G.exists_alexanderShift hY.2.1 hW
  obtain ⟨A₁⟩ := Diag.nonempty_analyticData G.knotPair
  obtain ⟨A⟩ := Diag.nonempty_analyticData G.surgeryPair
  obtain ⟨H₁, H₂, ι, hc₁, U₁, U₂, j, hc, hg, hK, hadm, r, hr, hclass⟩ :=
    exists_diagrams_filling G hz hn hY A₁ A hM hHw
  have : Finite (G.surgeryDiagram A hc).Generator := AnalyticBridge.finite_generator _
  set t : Fin n.natAbs → SmoothEulerStructure (𝓡 3) Y :=
    fun i => r (((q * κ : ℤ) : ZMod n.natAbs) - (i : ℕ))
  have ht : Bijective t := hr.comp
    ⟨fun i i' h => by
      have h' := congrArg ZMod.val (sub_right_inj.1 h)
      rwa [ZMod.val_cast_of_lt i.isLt, ZMod.val_cast_of_lt i'.isLt, Fin.val_inj] at h',
      fun x => ⟨⟨(((q * κ : ℤ) : ZMod n.natAbs) - x).val, ZMod.val_lt _⟩, by simp⟩⟩
  obtain ⟨gr, hgr⟩ := RationalGrading.exists_isRelativeGrading
    (hY.isRationalHomologySphere hz hn) (G.surgeryDiagram A hc) G.t.succ_pos
  refine ⟨_, _, G.surgeryDiagram A hc, t, G.t.succ_pos, hK, hadm, ht,
    hΞ G Hb M R Hw hM hR hHw A₁ A _ _ _ hc₁ _ _ _ hc hg hK hadm r hr hclass _, fun P hP => ?_⟩
  obtain ⟨J₁, ⟨⟨C₁, hC₁⟩, hP₁⟩, -, h₁⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (FlavourLevels.holdsForGenericPath_and _ hP (hall _ _ G.t.succ_pos hK))
  obtain ⟨hf₁, hcol₁, hrow₁⟩ := h₁ C₁ hC₁
  have hd : 0 < (G.surgeryDiagram A hc).genus + 1 - 1 := Nat.succ_pos G.t
  refine holdsForGenericPath_mono
    (AnalyticBridge.holdsForGenericPath_isRegular (G.surgeryDiagram A hc) hd) fun J hJ i => ?_
  have hlevel : ∀ N₁, HasLevelComparisons G M Hw A₁ A hc₁ hc (fun C =>
      FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece C.maslov)
          (alexanderLevel id fun x _ => (C.alexander x : ℚ)) C.differential (maslovPiece M₀)
          (alexanderLevel id A₀) δ₀ ∧
        HasSphereColumn C ∧ HasSphereRow C) gr κ N₁ := fun N₁ =>
    hasLevelComparisons_of_numbers G hz hn hY hW hM' hHw hκ hc₁ hc hK
      (G.hasLevelTargets hY.2.1 hz hn hW hM' hH hR hHw κ hc₁)
      (fun A₂ => hall (G.knotDiagram A₂ hc₁) G.F.zPoint G.t.succ_pos hK) hgr N₁
  have hlab : ((q * κ : ℤ) : ZMod n.natAbs) - (i : ℕ) =
      ((q * κ - (i : ℕ) : ℤ) : ZMod n.natAbs) := by push_cast; ring
  obtain ⟨M', hM₁⟩ := exists_piece_of_levels hadm
    (hclass (((q * κ : ℤ) : ZMod n.natAbs) - (i : ℕ))).symm
    (RationalGrading.gradingIndeterminacy_eq_zero (hY.isRationalHomologySphere hz hn) _
      G.t.succ_pos _)
    (A := AnalyticBridge.data (G.surgeryDiagram A hc) hd) hJ (hasFlipEquivalence hcol₁ hrow₁)
    (l := fun k => ((i : ℤ) + n * k) / q) (σ := n.sign) (by
      rcases lt_or_gt_of_ne hn with h | h
      exacts [Or.inr (Int.sign_eq_neg_one_of_neg h), Or.inl (Int.sign_eq_one_of_pos h)])
    (tendsto_signedLabel (i : ℤ) hn (by exact_mod_cast hq))
    ⟨⟨gr, hgr _⟩, fun N₁ => by
      obtain ⟨N, hN, C, hC, ⟨hf, -, -⟩, A', J', hreg, hE⟩ := hlevel N₁
      refine ⟨N, hN, C, hC, nonempty_knotEquivalence hf hf₁, A', J', hreg, ?_⟩
      have e : (fun k => ((i : ℤ) + n * (n.sign * k)) / q) =
          fun k => (((i : ℕ) : ℤ) + |n| * k) / q := by
        funext k
        rw [← mul_assoc, mul_comm n, Int.sign_mul_self_eq_abs]
      rw [e, hlab]
      exact hE i i.isLt⟩
  exact ⟨M', C₁, _, hP₁ C₁ hC₁, hM₁⟩

/-- **The rational surgery formula with labelled classes.**  A property of every naming of the
classes of a surgery diagram by `c - i`, through `q` times the turn label, holds of a bijection
with which the cones compute the plus homology, structure by structure. -/
theorem exists_rationalSurgery_of_labels {p : ℤ} {q : ℕ} (hT : T.IsZeroFramed) (hp : p ≠ 0)
    (hq : 0 < q) (hpq : IsCoprime (q : ℤ) p)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => (q : ℤ)) o)
    {Ξ : (Fin p.natAbs → SmoothEulerStructure (𝓡 3) Y) → Prop}
    (hΞ : ∀ (G : SurgeryGeometry T q p) (Hb : Fin (G.t + 1) → ℝ → ℝ)
      (M : Fin (G.t + 1) → ℝ × ℝ → ℝ) (R : ℝ × ℝ → ℝ) (Hw : ℝ → ℝ), G.F.IsBandLifts Hb M →
      IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R →
      IsFractionalLift G.F G.a₀ G.δ₀ q p G.ε G.b (fun j θ => G.b + turnLevel q p G.ε j θ) G.γ
        (M G.F.μ) R Hw →
      ∀ (A₁ : AnalyticData G.knotPair) (A : AnalyticData G.surgeryPair)
        (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
          (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
          (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
        (U₁ U₂ : Set Y) (j : G.S → Y)
        (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
          (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
          (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j),
        (∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y,
          IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => (q : ℤ)) o g ∧
            j = g ∘ (level G.collar ∘ G.Φ)) →
        IsSecondBasepoint K (G.knotDiagram A₁ hc₁) G.F.zPoint →
        (G.surgeryDiagram A hc).IsAdmissible →
        ∀ r : ZMod p.natAbs → SmoothEulerStructure (𝓡 3) Y, Bijective r →
          (∀ i, (G.surgeryDiagram A hc).spinGenerators (r i) =
            {x | (q : ZMod p.natAbs) * surgeryLabel p.natAbs (shiftedFamily G.F G.φ G.γ)
              (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw) x.1 = i}) →
          ∀ c : ZMod p.natAbs, Ξ fun i => r (c - (i : ℕ))) :
    ∃ t : Fin p.natAbs → SmoothEulerStructure (𝓡 3) Y, Bijective t ∧ Ξ t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → FarFloer.HoldsForKnotComplex K D₀ z₀ fun C =>
          ∃ hC : HasFlipEquivalence C, ∀ i : Fin p.natAbs, IsSpinPlusHomology o (t i)
            (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1) := by
  obtain ⟨D₁, z₁, D, t, hg₁, hK₁, hD, ht, hΞt, h⟩ := exists_diagrams_of_labels hT hq hp hpq hY hΞ
  obtain ⟨P, hP, hall⟩ := exists_generic_equivalent
    (exists_invariant_self (exists_knotComplex_model K)) hg₁ hK₁
  refine ⟨t, ht, hΞt, fun D₀ z₀ hg₀ hK₀ =>
    holdsForGenericPath_mono (hall D₀ z₀ hg₀ hK₀) fun J₀ hJ₀ => ⟨hJ₀.1, fun C hC => ?_⟩⟩
  obtain ⟨hflip, hE⟩ := hJ₀.2 C hC
  refine ⟨hflip, (rationalSurgery_of_pieces C hflip p q D hD t
    (SpinClass.existsUnique_index_mem_spinGenerators D ht)
    (holdsForGenericPath_mono (h P hP) fun J hJ => ⟨fun i x y m hx hy =>
      SpinClass.levelCount_eq_zero_of_notMem_spinGenerators D hx hy J m, fun i => ?_⟩)).2⟩
  obtain ⟨M, C₁, hC₁, hPC, hM⟩ := hJ i
  obtain ⟨E⟩ := hE C₁ hPC
  exact ⟨M, hasRelativelyGradedEquiv_trans (E.symm.hasRelativelyGradedEquiv _ hflip hC₁) hM⟩

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
