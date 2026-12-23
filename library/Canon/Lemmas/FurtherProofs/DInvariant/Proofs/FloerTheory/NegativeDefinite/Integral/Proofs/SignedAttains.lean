import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedTurn
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedTurns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedWindow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.LevelEndsPushed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.HasTriangleFacts

/-!
# Signed maps bijective at multiplicity zero at one frame

At an inner basepoint of a pushed frame let a selection of the triangles with the first top, kept
by splicing of discs, raise the degree between two structures by `r + 2 n`, and let its count of
multiplicity zero be bijective at paths and families near the complex structure, as the spiral
triangles make it for a very negative framing.  Then, for one of finitely many systems of
orientations, the selection is a signed chain map, so the two structures have signed maps of
degree `r` bijective at multiplicity zero.  Maps of degree `(c₁² + b₂) / 4` make the cobordism
attain both correction terms (Ozsváth and Szabó 2003, Section 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.hasSignedHatBijectiveMaps_of_selection`:
  the signed maps.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.attains_of_signedHatBijectiveMaps`: both
  correction terms are attained.
-/

open scoped Manifold ContDiff Topology

open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily AlgebraicTopology FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.Plus
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus FloerAnalysis.FlavourLevels
  FloerAnalysis.BasepointChange FloerAnalysis.Winding FloerTheory.CorrectionTerm
  FloerTheory.TriangleLevels

open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S] {n : ℕ}
  {F : TriangleFrame S n} {a m : ℕ} {w ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {Q Kc : Set S} {circ : S → Fin (n + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hS : _root_.Surface.IsOfType S (n + 1) 0 0}

/-- **Signed maps bijective at multiplicity zero from one frame.**  The selection may depend on
the absolute grading. -/
theorem hasSignedHatBijectiveMaps_of_selection (h : IsPush F a w) (ha : 0 < a) (hm₀ : 0 < m)
    (hma : m < a) (hε20 : ε < 1 / 20) (hεw : 4 * ε ≤ w)
    (hall : ∀ i (hi : i ≤ a), (h.frame ha hi).IsSmall Q Kc circ lo up ch q hε hε')
    {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hma.le).families hε hε' k))ᶜ}
    {Δ : MultiAnalyticData ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc)}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).d → ℂ)
      (SymmetricProductSpace ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).Surface
        ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).d))}
    (HT : PlusTops Δ O ((hall m hma.le).topFirst hS hc) ((hall m hma.le).topSecond hS hc))
    (hadm : IsAdmissibleInside hall hS hc)
    (hmarked : ∀ i ≤ a, pushPoint F w a i ∈ Δ.marked)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    {A₀ B₀ : Set M.carrier} {ι₀ : S → M.carrier} {A₁ B₁ : Set N.carrier} {ι₁ : S → N.carrier}
    {d₀ : IsComplexHeegaardDiagram M.orientation (n + 1) 1 A₀ B₀
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₀ ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₀ ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 1 k)
      (fun _ => ι₀ (pushPoint F w a m)) ι₀}
    {hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 1) →
      ∀ z, u z = u 0}
    {d₁ : IsComplexHeegaardDiagram N.orientation (n + 1) 1 A₁ B₁
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₁ ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 0 k)
      (fun k : Fin (n + 1 + 1 - 1) =>
        ι₁ ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 2 k)
      (fun _ => ι₁ (pushPoint F w a m)) ι₁}
    {hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 2) →
      ∀ z, u z = u 0}
    {s : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {s' : Manifold.VectorFieldClass (𝓡 3) N.carrier} {r : ℚ}
    (hsel : ∀ deg, IsAbsoluteGrading deg →
      let Q₄ := (h.frame ha hma.le).quadruple (hall m hma.le) hS hc
      let D := pairDiagramAt Δ 1 zero_ne_one (hmarked m hma.le) d₀ hs₀
      let D' := pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hma.le) d₁ hs₁
      ∃ P : ∀ x y v : SymmetricProductSpace S (n + 1),
          TriangleClass (torus (range ∘ Q₄.curve 0)) (torus (range ∘ Q₄.curve 1))
            (torus (range ∘ Q₄.curve 2)) x y v → Prop,
        ((∀ (x x' : Gen (S := S) (Q₄.curve 0) (Q₄.curve 1))
            (y : Gen (S := S) (Q₄.curve 1) (Q₄.curve 2))
            (v : Gen (S := S) (Q₄.curve 0) (Q₄.curve 2))
            (φ : WhitneyClass (torus (range ∘ Q₄.curve 0)) (torus (range ∘ Q₄.curve 1)) x.1 x'.1)
            (ψ : TriangleClass _ _ _ x'.1 y.1 v.1), P _ _ _ (spliceFirst φ ψ) ↔ P _ _ _ ψ) ∧
          (∀ (x : Gen (S := S) (Q₄.curve 0) (Q₄.curve 1))
            (y y' : Gen (S := S) (Q₄.curve 1) (Q₄.curve 2))
            (v : Gen (S := S) (Q₄.curve 0) (Q₄.curve 2))
            (φ : WhitneyClass (torus (range ∘ Q₄.curve 1)) (torus (range ∘ Q₄.curve 2)) y.1 y'.1)
            (ψ : TriangleClass _ _ _ x.1 y'.1 v.1), P _ _ _ (spliceSecond φ ψ) ↔ P _ _ _ ψ) ∧
          ∀ (x : Gen (S := S) (Q₄.curve 0) (Q₄.curve 1))
            (y : Gen (S := S) (Q₄.curve 1) (Q₄.curve 2))
            (v' v : Gen (S := S) (Q₄.curve 0) (Q₄.curve 2))
            (ψ : TriangleClass _ _ _ x.1 y.1 v'.1)
            (φ : WhitneyClass (torus (range ∘ Q₄.curve 0)) (torus (range ∘ Q₄.curve 2)) v'.1 v.1),
            P _ _ _ (spliceThird ψ φ) ↔ P _ _ _ ψ) ∧
        (∀ (x : D.spinGenerators s) (y : D'.spinGenerators s')
          (ψ : TriangleClass (torus (range ∘ Q₄.curve 0)) (torus (range ∘ Q₄.curve 1))
            (torus (range ∘ Q₄.curve 2)) x.1.1 ((hall m hma.le).topFirst hS hc).1 y.1.1) (k : ℤ),
          P _ _ _ ψ →
          IsTriangleIndex (range ∘ Q₄.curve 0) (range ∘ Q₄.curve 1) (range ∘ Q₄.curve 2) ψ 0 →
          IsTriangleMultiplicity (S := Q₄.Surface) (pushPoint (S := S) F w a m) ψ k →
          deg D' y.1 - deg D x.1 = r + 2 * k) ∧
        ∃ U ∈ 𝓝 (complexStructurePath (d := Q₄.d) (SymmetricProductSpace Q₄.Surface Q₄.d)),
          ∀ J₁ ∈ U, ∀ J₂ ∈ U, ∀ J₃ ∈ U, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
            (Δ.pairData 1 2 (by decide)).IsPath J₂ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
            ∀ PK, HoldsForGenericTriangleFamily (range ∘ Q₄.curve 0) (range ∘ Q₄.curve 1)
                (range ∘ Q₄.curve 2) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ PK →
              ∃ L, PK L ∧ Function.Bijective
                (levelMap (fun (x : D.spinGenerators s) (y : D'.spinGenerators s') =>
                  selectedLevelCount (range ∘ Q₄.curve 0) (range ∘ Q₄.curve 1)
                    (range ∘ Q₄.curve 2) (pushPoint (S := S) F w a m)
                    (θ := ((hall m hma.le).topFirst hS hc).1)
                    (fun x' v' ψ => P x' ((hall m hma.le).topFirst hS hc).1 v' ψ) L x.1.1 y.1.1)
                  Flavour.hat.levels)) :
    HasSignedHatBijectiveMaps M N s s' r := by
  classical
  refine hasSignedHatBijectiveMaps_of_systems hM hN fun deg hdeg => ?_
  obtain ⟨P, ⟨hP₁, hP₂, hP₃⟩, hr, U, hU, hbij⟩ := hsel deg hdeg
  obtain ⟨V, hV, o₁, o₂, hsigned⟩ := exists_signedStep_pushPoints hε20 hεw hall Δ hmarked
  let σ : Fin (Fintype.card (Fin n → ℤˣ)) ≃ (Fin n → ℤˣ) := (Fintype.equivFin _).symm
  refine ⟨pairDiagramAt Δ 1 zero_ne_one (hmarked m hma.le) d₀ hs₀,
    pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hma.le) d₁ hs₁,
    Fintype.card (Fin n → ℤˣ), fun l => o₁ ⟨m, Nat.lt_succ_of_le hma.le⟩ (σ l),
    fun l => o₂ ⟨m, Nat.lt_succ_of_le hma.le⟩ (σ l), Nat.succ_pos n, Nat.succ_pos n,
    fun P₀ P₁ hP₀ hP₁' => ?_⟩
  obtain ⟨U₀, hU₀, hP₀'⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram
    (pairDiagramAt Δ 1 zero_ne_one (hmarked m hma.le) d₀ hs₀)
    (show 0 < n + 1 + 1 - 1 by omega) hP₀
  obtain ⟨U₁, hU₁, hP₁''⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram
    (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked m hma.le) d₁ hs₁)
    (show 0 < n + 1 + 1 - 1 by omega) hP₁'
  obtain ⟨G, hG, hQ⟩ := holdsForGenericPaths_families_forall (Δ := Δ) (ι := Bool)
    (Q := fun b J L => cond b
      (J 1 2 ∈ V →
        (∀ y (k : ℤ),
          DiscLevels.count (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 1)
          (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 2) (h.frame ha hma.le).base
          (J 1 2) ((hall m hma.le).topFirst hS hc) y k = 0) →
        ∀ i : Fin (a + 1),
          MinusTriangle.LevelEnds (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 0)
            (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 1)
            (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 2)
            (pushPoint (S := S) F w a i) (J 0 1) (J 1 2) (J 0 2) (L 0 1 2) →
          ∃ l, HasSignedSelections ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc)
            (pushPoint (S := S) F w a i) ((hall m hma.le).topFirst hS hc) (o₁ i l) (o₂ i l)
            (J 0 1) (J 0 2) (L 0 1 2))
      (∀ i, 0 < i → i < a →
        MinusTriangle.LevelEnds (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 0)
          (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 1)
          (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 2)
          (pushPoint (S := S) F w a i) (J 0 1) (J 1 2) (J 0 2) (L 0 1 2)))
    (Bool.rec (holdsForGenericPaths_levelEnds_pushPoints hall hmarked hasPlusTriangleFacts hadm)
      hsigned)
  let C : Fin 4 → ∀ i j : Fin 4, i < j → (ℝ → ∀ x : SymmetricProductSpace
      ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).Surface
      ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).d,
      TangentSpace 𝓘(ℝ, Fin ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).d → ℂ) x) →
      Prop :=
    ![fun i j _ J => G i j J,
      fun i j _ J => i = 0 → j = 1 → J ∈ U₀ → P₀ J,
      fun i j _ J => i = 0 → j = 2 → J ∈ U₁ → P₁ J,
      fun i j _ J => i = 1 → j = 2 → ∀ y (k : ℤ),
        DiscLevels.count (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 1)
          (((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).curve 2) (h.frame ha hma.le).base
          J ((hall m hma.le).topFirst hS hc) y k = 0]
  have hC : ∀ b i j (h' : i < j), (Δ.pairData i j h'.ne).HoldsForGenericPath (C b i j h') := by
    intro b i j h'
    fin_cases b
    · exact hG i j h'
    · by_cases e : i = 0 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := e
        obtain ⟨K, hK, hd, hP⟩ := hP₀'
        exact ⟨K, hK, hd, fun J hJ _ _ => hP J hJ⟩
      exact HS.holdsForGenericPath_of_forall _ fun J h₀ h₁ => absurd ⟨h₀, h₁⟩ e
    · by_cases e : i = 0 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e
        obtain ⟨K, hK, hd, hP⟩ := hP₁''
        exact ⟨K, hK, hd, fun J hJ _ _ => hP J hJ⟩
      exact HS.holdsForGenericPath_of_forall _ fun J h₀ h₁ => absurd ⟨h₀, h₁⟩ e
    · by_cases e : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e
        obtain ⟨K, hK, hd, hP⟩ := HT.cycle₁₂
        exact ⟨K, hK, hd, fun J hJ _ _ => hP J hJ ⟨0, Nat.one_pos⟩⟩
      exact HS.holdsForGenericPath_of_forall _ fun J h₀ h₁ => absurd ⟨h₀, h₁⟩ e
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ
    (Filter.inter_mem (Filter.inter_mem hU hV) (Filter.inter_mem hU₀ hU₁)) C hC
  obtain ⟨GK, hGK, hK⟩ := hQ (fun i j => J i j) fun i j h' => (hJ i j h').2.2 0
  obtain ⟨L₀, hL₀⟩ := HS.exists_families Δ (fun i j h' => (hJ i j h').2.1) (ι := Unit)
    (fun _ i j l L => GK i j l L) fun _ => hGK
  obtain ⟨L₁, hL₁, hbij⟩ := hbij _ (hJ 0 1 (by decide)).1.1.1 _ (hJ 1 2 (by decide)).1.1.1 _
    (hJ 0 2 (by decide)).1.1.1 (hJ 0 1 (by decide)).2.1 (hJ 1 2 (by decide)).2.1
    (hJ 0 2 (by decide)).2.1 _ (hGK 0 1 2 (by decide) (by decide))
  set L : Fin 4 → Fin 4 → Fin 4 →
      ((h.frame ha hma.le).quadruple (hall m hma.le) hS hc).FamilyOn :=
    fun i j l => if i = 0 ∧ j = 1 ∧ l = 2 then L₁ else L₀ i j l with hLdef
  have hL : ∀ i j l, i < j → j < l → GK i j l (L i j l) := by
    intro i j l hij hjl
    simp only [hLdef]
    split_ifs with e
    · obtain ⟨rfl, rfl, rfl⟩ := e
      exact hL₁
    · exact hL₀ () i j l hij hjl
  have hends := hK L L hL hL false m hm₀ hma
  obtain ⟨l, hsel'⟩ := hK L L hL hL true (hJ 1 2 (by decide)).1.1.2
    ((hJ 1 2 (by decide)).2.2 3 rfl rfl) ⟨m, Nat.lt_succ_of_le hma.le⟩ hends
  obtain ⟨f, hneg, hd, hcomm, hmod⟩ := exists_signedCoefficients_of_selection hM hN hdeg
    (hp := hmarked m hma.le) (d₀ := d₀) (hs₀ := hs₀) (d₁ := d₁) (hs₁ := hs₁) _ _ hends hsel'
    P hP₁ hP₂ hP₃ hr
  refine ⟨σ.symm l, J 0 1, J 0 2, (hJ 0 1 (by decide)).2.2 1 rfl rfl (hJ 0 1 (by decide)).1.2.1,
    (hJ 0 2 (by decide)).2.2 2 rfl rfl (hJ 0 2 (by decide)).1.2.2, f, hneg, hd, ?_, ?_⟩
  · simp only [Equiv.apply_symm_apply]
    exact hcomm
  · rw [hmod]
    exact hbij

/-- **Both correction terms are attained** when over every structure of the incoming end some
structure of the cobordism is realised by signed maps bijective at multiplicity zero. -/
theorem attains_of_signedHatBijectiveMaps {W : BordismB M N}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hTM : HasIntegralTowers M) (hTN : HasIntegralTowers N)
    (h : ∀ t, ∃ (s : SpinCStructure W.orientation)
      (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier) (q : ℚ),
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' ∧
      IsChernSquare W.orientation s q ∧ HasSignedHatBijectiveMaps M N t t'
        ((q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2)) / 4)) :
    Attains integralCorrectionTerms W ∧ Attains modTwoCorrectionTerms W := by
  refine ⟨attains_integral_of_hasSignedHatBijectiveMaps hM hN hTM hTN h,
    attains_modTwo_of_hasHatBijectiveMaps hM hN fun t => ?_⟩
  obtain ⟨s, t', q, hin, hout, hq, hmaps⟩ := h t
  exact ⟨s, t', q, hin, hout, hq, hmaps.hasHatBijectiveMaps hM hN⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
