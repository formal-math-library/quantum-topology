/-
The map of a move backwards in the position of a translate.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.GenericEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TranslateStep
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTriangle

/-!
# The move backwards

In a quadruple in which the map of the first corners is generically injective, three paths in some
generic sets have a family whose ends hold at three points and whose coefficients at multiplicity
zero commute with the differentials and reflect boundaries.  This is what a step of the seam asks
of its move backwards.

## Main results

* `KnotFloer.SurgeryFormula.IsGenericallyInjective.exists_backMove`: the family.
-/

open scoped Manifold ContDiff Topology ENNReal TensorProduct
open Set Function Finsupp HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
  FloerAnalysis.FlavourLevels
open FloerAnalysis.Degeneration (Gen exponent)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

variable {Q : MultiDiagram 4}

/-- **The move backwards**: at paths of the first three pairs in some generic sets near the complex
structure, some family has its ends at the three points, and the coefficients of its map at
multiplicity zero commute with the differentials and reflect boundaries. -/
theorem IsGenericallyInjective.exists_backMove [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData Q}
    {θ : Q.Generator 1 2} (hinj : IsGenericallyInjective Δ θ) (I : MinusParity.SystemInputs)
    (hk : Q.k = 1) (hadm : Q.IsAdmissible) (hfacts : Plus.HasPlusTriangleFacts) (m₀ : Fin Q.k)
    {w z : Q.Surface} (hw : ∀ i, w ∉ circleSet (Q.curve i)) (hz : ∀ i, z ∉ circleSet (Q.curve i))
    {T : Set Q.Surface} (hT : IsPreconnected T) (hwT : w ∈ T) (hzT : z ∈ T)
    (hTd : ∀ i, i ≠ 3 → Disjoint T (circleSet (Q.curve i))) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)),
      ∃ G₁ G G₂ : Q.PathOn → Prop,
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath G₁ ∧
      (Δ.pairData 1 2 (by decide)).HoldsForGenericPath G ∧
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath G₂ ∧
      ∀ J₁ ∈ O, ∀ J ∈ O, ∀ J₂ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
        (Δ.pairData 1 2 (by decide)).IsPath J → (Δ.pairData 0 2 (by decide)).IsPath J₂ →
        G₁ J₁ → G J → G₂ J₂ → ∀ {N m : ℕ}, 0 < N →
        ∀ [Fintype (Gen (Q.curve 0) (Q.curve 1))] [Fintype (Gen (Q.curve 0) (Q.curve 2))],
        ∃ K : Q.FamilyOn,
          TriangleEnds (baseValue N) (Q.curve 0) (Q.curve 1) (Q.curve 2) ![Q.w m₀, w, z]
            J₁ J J₂ K ∧
          levelMap (coefficientsAt (middleMoveMap N m (Q.curve 0) (Q.curve 1) (Q.curve 2)
                ![Q.w m₀, w, z] K fun _ : Unit => θ)) Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleDifferential N m (Q.curve 0) (Q.curve 1)
                ![Q.w m₀, w, z] J₁)) Flavour.hat.levels =
            levelMap (coefficientsAt (middleDifferential N m (Q.curve 0) (Q.curve 2)
                ![Q.w m₀, w, z] J₂)) Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleMoveMap N m (Q.curve 0) (Q.curve 1) (Q.curve 2)
                ![Q.w m₀, w, z] K fun _ : Unit => θ)) Flavour.hat.levels ∧
          ∀ v, levelMap (coefficientsAt (middleDifferential N m (Q.curve 0) (Q.curve 1)
              ![Q.w m₀, w, z] J₁)) Flavour.hat.levels v = 0 →
            levelMap (coefficientsAt (middleMoveMap N m (Q.curve 0) (Q.curve 1) (Q.curve 2)
                ![Q.w m₀, w, z] K fun _ : Unit => θ)) Flavour.hat.levels v ∈
              LinearMap.range (levelMap (coefficientsAt (middleDifferential N m (Q.curve 0)
                (Q.curve 2) ![Q.w m₀, w, z] J₂)) Flavour.hat.levels) →
            v ∈ LinearMap.range (levelMap (coefficientsAt (middleDifferential N m (Q.curve 0)
              (Q.curve 1) ![Q.w m₀, w, z] J₁)) Flavour.hat.levels) := by
  classical
  obtain ⟨O, hO, G₁, G, G₂, h₁, h, h₂, hgen⟩ := hinj
  obtain ⟨S, hS, hT'⟩ := Plus.exists_generic_families Δ I hk hadm (hfacts _ Δ hk hadm) m₀
  obtain ⟨J', hJ'⟩ := HS.exists_paths Δ hO (fun (_ : Unit) i j h J => S i j h J)
    fun _ i j h => hS i j h
  refine ⟨O, hO, fun J => ∀ a : Bool, if a then S 0 1 (by decide) J else G₁ J,
    fun J => ∀ a : Bool, if a then S 1 2 (by decide) J else G J,
    fun J => ∀ a : Bool, if a then S 0 2 (by decide) J else G₂ J,
    (Δ.pairData 0 1 (by decide)).holdsForGenericPath_forall (fun a => by
      cases a
      exacts [h₁, hS 0 1 (by decide)]),
    (Δ.pairData 1 2 (by decide)).holdsForGenericPath_forall (fun a => by
      cases a
      exacts [h, hS 1 2 (by decide)]),
    (Δ.pairData 0 2 (by decide)).holdsForGenericPath_forall (fun a => by
      cases a
      exacts [h₂, hS 0 2 (by decide)]), ?_⟩
  intro J₁ j₁ J j J₂ j₂ p₁ p p₂ g₁ g g₂ N m hN _ _
  have gS₁ : S 0 1 (by decide) J₁ := by simpa using g₁ true
  have gS : S 1 2 (by decide) J := by simpa using g true
  have gS₂ : S 0 2 (by decide) J₂ := by simpa using g₂ true
  let P : Fin 4 → Fin 4 → Q.PathOn := fun i k => if i = 0 ∧ k = 1 then J₁
    else if i = 1 ∧ k = 2 then J else if i = 0 ∧ k = 2 then J₂ else J' i k
  have hP : ∀ i k (hik : i < k), (Δ.pairData i k hik.ne).IsPath (P i k) ∧ S i k hik (P i k) := by
    intro i k hik
    fin_cases i <;> fin_cases k <;> first
      | exact absurd hik (by decide)
      | exact ⟨p₁, gS₁⟩
      | exact ⟨p, gS⟩
      | exact ⟨p₂, gS₂⟩
      | exact ⟨(hJ' _ _ hik).2.1, (hJ' _ _ hik).2.2 ()⟩
  obtain ⟨F, hF, hfam, hd, hQ⟩ := hT' P hP
  have hU := hgen J₁ j₁ J j J₂ j₂ p₁ p p₂ (by simpa using g₁ false)
    (by simpa using g false) (by simpa using g₂ false)
  -- one family in both generic sets
  obtain ⟨L, hL'⟩ := HS.exists_families Δ (fun i k hik => (hP i k hik).1)
    (fun (a : Bool) i k l K => if a then F i k l K else (i = 0 ∧ k = 1 ∧ l = 2) →
      (triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) Q.w K ∘ₗ
          (TensorProduct.mk (ZMod 2) _ _).flip (single θ 1)) ∘ₗ
          (Q.pair 0 1 (by decide)).hatDifferential J₁ =
        (Q.pair 0 2 (by decide)).hatDifferential J₂ ∘ₗ
          triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) Q.w K ∘ₗ
            (TensorProduct.mk (ZMod 2) _ _).flip (single θ 1) ∧
      ∀ v, (Q.pair 0 1 (by decide)).hatDifferential J₁ v = 0 →
        (triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) Q.w K ∘ₗ
            (TensorProduct.mk (ZMod 2) _ _).flip (single θ 1)) v ∈
          LinearMap.range ((Q.pair 0 2 (by decide)).hatDifferential J₂) →
        v ∈ LinearMap.range ((Q.pair 0 1 (by decide)).hatDifferential J₁))
    fun a i k l hik hkl => by
      cases a
      · by_cases e : i = 0 ∧ k = 1 ∧ l = 2
        · obtain ⟨rfl, rfl, rfl⟩ := e
          exact fun τ hτ => ⟨(hU τ hτ).1, (hU τ hτ).2.imp fun V hV =>
            ⟨hV.1, hV.2.1, fun K hK _ => hV.2.2 K hK⟩⟩
        · exact fun τ hτ => ⟨(hF i k l hik hkl τ hτ).1, (hF i k l hik hkl τ hτ).2.imp fun V hV =>
            ⟨hV.1, hV.2.1, fun K _ h => absurd h e⟩⟩
      · exact hF i k l hik hkl
  have hL : ∀ i k l, i < k → k < l → F i k l (L i k l) := fun i k l a b => by
    simpa using hL' true i k l a b
  obtain ⟨hc, hr⟩ : _ ∧ _ := hL' false 0 1 2 (by decide) (by decide) ⟨rfl, rfl, rfl⟩
  obtain ⟨htri, -⟩ := hQ L hL
  have hJP : ∀ i k (hik : i < k), (Δ.pairData i k hik.ne).IsPath (P i k) := fun i k hik =>
    (hP i k hik).1
  have hends : TriangleEnds (baseValue N) (Q.curve 0) (Q.curve 1) (Q.curve 2) ![Q.w m₀, w, z]
      (P 0 1) (P 1 2) (P 0 2) (L 0 1 2) :=
    threePoints_triangleEnds Δ m₀ hw hz (by decide) (by decide) hJP
      (hfam 0 1 2 _ (by decide) (by decide) (hL 0 1 2 (by decide) (by decide)))
      (htri 0 1 2 (by decide) (by decide) N)
  have hoff := threePoints_offCurves m₀ hw hz
  have hT₂ : ∀ {i k : Fin 4}, i ≠ 3 → k ≠ 3 → ∀ {x y : Gen (Q.curve i) (Q.curve k)}
      (φ : Degeneration.Cls (Q.curve i) (Q.curve k) x y),
      exponent (Q.curve i) (Q.curve k) ![Q.w m₀, w, z] φ 1 =
        exponent (Q.curve i) (Q.curve k) ![Q.w m₀, w, z] φ 2 :=
    fun {i k} hi hk {x y} φ => exponent_eq_of_isPreconnected (i := 1) (j := 2)
      (Q.isCurveFamily_curve i) (Q.isCurveFamily_curve k) hT hwT hzT (hTd i hi) (hTd k hk)
      (hoff i k) φ
  have hlab : ∀ {x : Gen (Q.curve 0) (Q.curve 1)} {y : Gen (Q.curve 1) (Q.curve 2)}
      {v : Gen (Q.curve 0) (Q.curve 2)}
      (t : Weighted.Triangle (Q.curve 0) (Q.curve 1) (Q.curve 2) (L 0 1 2) x y v),
      triangleExponent (Q.curve 0) (Q.curve 1) (Q.curve 2) ![Q.w m₀, w, z] t.1.1 1 =
        triangleExponent (Q.curve 0) (Q.curve 1) (Q.curve 2) ![Q.w m₀, w, z] t.1.1 2 :=
    fun t => triangleExponent_eq_of_isPreconnected (i := 1) (j := 2)
      (Q.isCurveFamily_curve 0) (Q.isCurveFamily_curve 1) (Q.isCurveFamily_curve 2) hT hwT hzT
      (hTd 0 (by decide)) (hTd 1 (by decide)) (hTd 2 (by decide))
      (fun a => ⟨threePoints_notMem m₀ hw hz a 0, threePoints_notMem m₀ hw hz a 1,
        threePoints_notMem m₀ hw hz a 2⟩) t.1.1
  have hsub : Subsingleton (Fin Q.k) := by
    rw [hk]
    infer_instance
  have hsum : (∑ _i : Unit, single θ (1 : ZMod 2)) = single θ 1 := by simp
  refine ⟨L 0 1 2, hends, reflects_middleMoveMap Q.w m₀ hN (Q.isCurveFamily_curve 0)
    (Q.isCurveFamily_curve 1) (Q.isCurveFamily_curve 2) (HS.crosses_curve (by decide))
    (HS.crosses_curve (by decide)) (HS.crosses_curve (by decide)) rfl
    ((hd N 1 (by decide)).add_points (f := fun _ => 0) (fun _ => rfl)
      (weight_baseValue_eq_zero (N := N)) (hoff 0 1) fun _ _ t a _ =>
        threePoints_disc_nonneg Δ m₀ hw hz (by decide) (hJP 0 1 (by decide)) t a)
    ((hd N 2 (by decide)).add_points (f := fun _ => 0) (fun _ => rfl)
      (weight_baseValue_eq_zero (N := N)) (hoff 0 2) fun _ _ t a _ =>
        threePoints_disc_nonneg Δ m₀ hw hz (by decide) (hJP 0 2 (by decide)) t a)
    hends (fun _ _ t => hT₂ (by decide) (by decide) t.1.1)
    (fun _ _ t => hT₂ (by decide) (by decide) t.1.1) (fun _ _ _ t => hlab t) ?_ ?_⟩
  · rw [hsum]
    exact hc
  · intro v
    rw [hsum]
    exact hr v

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
