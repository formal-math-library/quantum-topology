/-
A small wave beside bigons puts a quadruple in the position of a translate.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.Diagram.AddFamilyAdmissible
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.JoinedWaves
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TranslateQuadruple
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TranslateTop

/-!
# The translate of a family with bigons

Let the third family of an admissible triple lie beside the middle one as bigons and let the two
be joined to waves in common bands.  For every small wave about the middle family the quadruple
with the wave last is admissible and in the position of a translate: the first corners and the
crossings near the second are cycles, their product is one at the top of the wave, whose map is
one at the translates and has no cycle off them.

## Main definitions

* `FloerAnalysis.Surgery.IsTranslatePosition`: the position, for given data.

## Main results

* `FloerAnalysis.Surgery.IsBigonSystem.eventually_isTranslatePosition`: small waves give it.
-/

noncomputable section

open Set Filter Function Topology HeegaardFloer Manifold3 Finsupp
open scoped Manifold ContDiff Real ENNReal TensorProduct

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy (wave bandCurve)

/-- *The position of a translate*: in the quadruple `θ` and `θ'` are cycles of the middle pairs,
near the complex structure their product is one at `θ''`, whose map is one at the translates
`e x`, and the triangle steps between these form no cycle. -/
structure IsTranslatePosition {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q)
    (θ : Q.Generator 1 2) (θ' : Q.Generator 2 3) (θ'' : Q.Generator 1 3)
    (e : Q.Generator 0 1 ≃ Q.Generator 0 3)
    (O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))) :
    Prop where
  /-- No cycle of triangle steps. -/
  acyclic : ∀ x, ¬ Relation.TransGen (TriangleStep e) x x
  /-- No other generator leads to the translate. -/
  diag : ∀ (x : Q.Generator 0 1) (v : Q.Generator 1 3) (f : Q.Surface → ℤ), v ≠ θ'' →
    HS.IsTriangleDomain (Q.curve 0) (Q.curve 1) (Q.curve 3) x.1 v.1 (e x).1 f →
    (∀ q ∈ range Q.w, f q = 0) →
    ¬ ∀ q ∈ (univ \ (circleSet (Q.curve 0) ∪ circleSet (Q.curve 1))) \ circleSet (Q.curve 3),
      0 ≤ f q
  /-- The neighbourhood of the complex structure. -/
  mem_nhds : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d))
  /-- The first corners are a cycle. -/
  cycle : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
    (Q.pair 1 2 (by decide)).hatDifferential J (single θ 1) = 0
  /-- So are the second. -/
  cycle' : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
    (Q.pair 2 3 (by decide)).hatDifferential J (single θ' 1) = 0
  /-- The product. -/
  top : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
    (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 1) (range ∘ Q.curve 2)
        (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ K, P K ∧ triangleMap (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) Q.w K
        (single θ 1 ⊗ₜ single θ' 1) θ'' = 1
  /-- The map of the top at the translates. -/
  one : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
    (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
        (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ K, P K ∧ ∀ x, triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
        Q.w K (single x 1 ⊗ₜ single θ'' 1) (e x) = 1

namespace IsBigonSystem

variable {T : MultiDiagram 3} {G : Fin T.d → ℝ × ℝ → T.Surface} {μ : Fin T.d} {φ m ρ : ℝ}
  {lo hi u v : Fin T.d → ℝ} {g : Fin T.d → ℝ → ℝ}

/-- **Small waves give the position of a translate.** -/
theorem eventually_isTranslatePosition (B : IsBigonSystem T G μ φ m ρ lo hi u v g)
    (I : BP.MoveInputs) (hadm : T.IsAdmissible)
    (hwaves : IsJoinedToWaves (range T.w) (T.curve 1) (T.curve 2))
    (hzeros : ∀ j ≠ 1, ∀ k s, Real.sin (s - φ) = 0 → G k (s, 0) ∉ circleSet (T.curve j)) :
    ∀ᶠ A in 𝓝[>] (0 : ℝ),
      ∃ (h : T.IsFurtherFamily (bandCurve G (A * Real.cos φ, -(A * Real.sin φ))))
        (θ : (T.addFamily h).Generator 1 2) (θ' : (T.addFamily h).Generator 2 3)
        (θ'' : (T.addFamily h).Generator 1 3)
        (e : (T.addFamily h).Generator 0 1 ≃ (T.addFamily h).Generator 0 3),
        (T.addFamily h).IsAdmissible ∧
        θ.1 = SymmetricProductSpace.mk (fun k => G k (u k, 0)) ∧
        ∀ Δ : MultiAnalyticData (T.addFamily h), ∃ O, IsTranslatePosition Δ θ θ' θ'' e O := by
  have : PreconnectedSpace T.Surface := T.isOfType.connectedSpace.toPreconnectedSpace
  have : CompactSpace T.Surface := T.isOfType.compactSpace
  have : T2Space T.Surface := T.isOfType.t2Space
  have : Nonempty (Fin T.d) := ⟨⟨0, T.d_pos⟩⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h23 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨A₀, hA₀, htr⟩ := exists_pos_translate (T.isCurveFamily_curve 2) (T.isCurveFamily_curve 1)
    (T.transverse 2 1 (by decide)) (finite_range T.w)
    (by
      rintro _ ⟨i, rfl⟩
      exact ⟨trivial, fun e => e.elim (T.w_notMem i 2) (T.w_notMem i 1)⟩)
    (hadm.pair (by decide : (2 : Fin 3) ≠ 1)) B.bands.isBand B.positive B.core
    B.bands.eq_of_apply_eq (hzeros 2 (by decide)) (U := fun _ => univ) fun _ _ => univ_mem
  filter_upwards [Ioo_mem_nhdsGT hA₀.1, Ioo_mem_nhdsGT (one_half_pos (α := ℝ)),
    T.eventually_isFurtherFamily 1 B.bands B.core hzeros,
    T.eventually_isAdmissible_addFamily 1 hadm B.bands B.core (φ := φ),
    B.eventually_topCoefficient,
    eventually_translateQuadruple T (hadm.pair (by decide : (0 : Fin 3) ≠ 1)) B.bands B.positive
      B.core (hzeros 0 (by decide))] with A hA hA' h hadmA htop hquad
  have hQ := hadmA h
  obtain ⟨θ, θ', θ'', hθ, hθ'', htop⟩ := htop h hQ
  obtain ⟨e, hacyc, hdiag, -, hone⟩ := hquad h θ'' hθ''
  refine ⟨h, θ, θ', θ'', e, hQ, hθ, fun Δ => ?_⟩
  obtain ⟨hF, hI⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath h23 h3
    (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) 1
  obtain ⟨hF', hI'⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath h23 h3
    (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide) 1
  obtain ⟨O₁, hO₁, htop⟩ := htop Δ h23 h3 hF hI
  obtain ⟨O₂, hO₂, hone⟩ := hone Δ h23 h3 hQ hF' hI'
  refine ⟨O₁ ∩ O₂, hacyc, hdiag, inter_mem hO₁ hO₂, ?_, ?_,
    fun J₁ h₁ J₂ h₂ J₃ h₃ => htop J₁ h₁.1 J₂ h₂.1 J₃ h₃.1,
    fun J₁ h₁ J₂ h₂ J₃ h₃ => hone J₁ h₁.2 J₂ h₂.2 J₃ h₃.2⟩
  · obtain ⟨U, hU, hUd, hUP⟩ := IsJoinedToWaves.holdsForGenericPath_eq_zero I
      (D := (T.addFamily h).pair 1 2 (by decide)) hwaves B.k_eq_one (hQ.pair (by decide))
      (Δ.pairData 1 2 (by decide))
    exact ⟨U, hU, hUd, fun J hJ => LinearMap.congr_fun (hUP J hJ) _⟩
  -- the wave is isotopic to the middle family, so the second pair is joined to the waves too
  let vA : ℝ × ℝ := (A * Real.cos φ, -(A * Real.sin φ))
  have hvA : |vA.1| + |vA.2| < 1 := by
    simp only [vA, abs_neg, abs_mul, abs_of_pos hA.1]
    nlinarith [Real.abs_cos_le_one φ, Real.abs_sin_le_one φ, hA.1, hA'.2]
  obtain ⟨G₀, v₁, v₂, a, b, hG₀, hv₁, hv₂, hne, ha, hb, hx, hl, hu, hja, hjb⟩ := hwaves.waves
  have hsys : MOV.IsSystem (range T.w) (bandCurve G vA) := by
    rw [← union_empty (range T.w)]
    exact MOV.isSystem_upper (D := (T.addFamily h).pair 0 3 (by decide)) B.k_eq_one
      (z := ∅) fun i => disjoint_empty _
  have hsys' : MOV.IsSystem (range T.w) (T.curve 1) := by
    simpa using MOV.isSystem_upper (D := T.pair 0 1 (by decide)) B.k_eq_one (z := ∅)
      fun i => disjoint_empty _
  have hstep : MOV.SystemsJoined (range T.w) (bandCurve G vA) a := by
    refine (Relation.ReflTransGen.single ⟨hsys, hsys', Or.inl ?_⟩).trans hja
    obtain ⟨F, hF, hF0, hF1, ht⟩ :=
      B.bands.isSmoothCircleIsotopy_bandCurve (v := vA) (v' := 0) hvA (by simp)
    refine ⟨F, hF, hF0, hF1.trans (congrArg range (funext fun i => ?_)), ht⟩
    show range (bandCurve G 0 i) = range (T.curve 1 i)
    rw [B.bands.range_bandCurve_zero, ← Circle.exp_surjective.range_comp (T.curve 1 i)]
    exact congrArg range (funext fun s => (B.core i s).symm)
  have hGc : ∀ k s, bandCurve G vA k (Circle.exp s) = G k (s, A * Real.sin (s - φ)) := fun k s =>
    (B.bandCurve_exp k s).trans (by rw [Isotopy.wave_phase])
  obtain ⟨-, -, eT, -⟩ := htr A hA (bandCurve G vA) ((T.addFamily h).isCurveFamily_curve 3) hGc
    (h.crosses 2) (h.crosses 1)
  have hcard : Nat.card ((T.addFamily h).pair 2 3 (by decide)).Generator = 2 ^ T.d :=
    (Nat.card_congr eT).symm.trans (HS.natCard_generator_of_paired (D := T.pair 2 1 (by decide))
      (fun i j hij => (hwaves.paired j i hij.symm).symm)
      fun i => by rw [inter_comm]; exact hwaves.two i)
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_eq_zero_of_systemsJoined I
    (D := (T.addFamily h).pair 2 3 (by decide)) B.k_eq_one (hQ.pair (by decide)) hcard hG₀ hv₂
    hv₁ hne.symm hb ha (Isotopy.crosses_swap hx) hu hl hjb hstep (Δ.pairData 2 3 (by decide))
  exact ⟨U, hU, hUd, fun J hJ => LinearMap.congr_fun (hUP J hJ) _⟩

end IsBigonSystem

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
