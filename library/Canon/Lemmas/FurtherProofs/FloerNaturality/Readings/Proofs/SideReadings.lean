/-
The chain maps of changes of the upper and lower circles, read on one surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CarriedMulti
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Marking
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ReadingMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepCoefficients
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepTriangles

/-!
# Changes of circles, read on one surface

The chain map of a change of the upper or lower circles counts triangles on the surface of its first
vertex.  Over this surface, as a marked surface of another diagram on the same embedded surface, it
is a triangle map of three families of circles of that diagram.

## Main results

* `FurtherProofs.FloerNaturality.exists_isUpperRule`,
  `FurtherProofs.FloerNaturality.exists_isLowerRule`: the triangle maps.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.TriangleEdges
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Families of circles with the same images in the manifold are the same. -/
theorem range_range_eq_of_inclusion {S S' M : Type*} {ι : S → M} {ι' : S' → M} (hinj : Injective ι')
    {h : S → S'} (hι : ι' ∘ h = ι) {m m' : ℕ} {c : Fin m → Circle → S} {a : Fin m' → Circle → S'}
    (e : (range fun i => range (ι ∘ c i)) = range fun i => range (ι' ∘ a i)) :
    (range fun i => range (h ∘ c i)) = range (range ∘ a) := by
  refine hinj.image_injective.image_injective ?_
  rw [← range_comp, ← range_comp]
  refine (congrArg range (funext fun i => ?_)).trans (e.trans
    (congrArg range (funext fun i => range_comp ι' (a i))))
  rw [← hι, comp_assoc]
  exact (range_comp ι' (h ∘ c i)).symm

/-- A path whose number of points has another name corresponds to the same paths. -/
theorem intertwinesPaths_castPath {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {m m' m'' : ℕ} (e : m' = m)
    {J : EndomorphismPath 𝓘(ℝ, Fin m' → ℂ) (SymmetricProductSpace S m')}
    {J' : EndomorphismPath 𝓘(ℝ, Fin m'' → ℂ) (SymmetricProductSpace S' m'')} {h : S → S'}
    (hJ : IntertwinesPaths h J J') : IntertwinesPaths h (castPath e J) J' := by
  subst e
  exact hJ

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {B : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {n n' : FloerVertex X f s}
  {c : Fin 3 → Fin (B.genus + 1 - 1) → Circle → B.Surface}
  (hc : AreFamilies (AnalyticBridge.pointed B hd) c)

/-- **The chain map of a change of the upper circles** is an upper triangle map on the surface of
`B`. -/
theorem exists_isUpperRule (hB : B.inclusion B.basepoint = X.basepoint)
    (h₀₁ : IsPair hd (c 0) (c 1)) (h₀₂ : IsPair hd (c 0) (c 2))
    {σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path} {φ}
    (hφ : IsUpperChainMap n n' σ φ) (h₁ : n.diagram.lowerBody = B.lowerBody)
    (h₂ : n.diagram.upperBody = B.upperBody)
    (ha : (range fun i => range (B.inclusion ∘ c 0 i)) =
      range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i))
    (hb : (range fun i => range (B.inclusion ∘ c 1 i)) =
      range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i))
    (hb' : (range fun i => range (B.inclusion ∘ c 2 i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.upper i)) :
    ∃ (Z : MarkedSurface B.Surface) (r : PathDatum (h₀₁.generators s) Z)
      (q : PathDatum (h₀₂.generators s) Z) (k : _) (k' : _) (Δ : MultiAnalyticData hc.multi)
      (φ₁ : _),
      IsReading s h₀₁ n Z r k ∧ IsReading s h₀₂ n' Z q k' ∧
      (markedData (D := hc.multi.pair 0 1 (by decide)) Z (Δ.pairData 0 1 (by decide))).IsPath
        r.2.1 ∧
      (markedData (D := hc.multi.pair 0 2 (by decide)) Z (Δ.pairData 0 2 (by decide))).IsPath
        q.2.1 ∧
      IsUpperRule (M := hc.multi) (i := 0) (j := 1) (l := 2) (by decide) 0 f (hc.generators s) Z Δ
        r.2.1 q.2.1 φ₁ ∧
      AreEquivariantlyHomotopic n.chainU n.chainDifferential
        (lowerLevel (ZMod 2) (h₀₂.generators s) f.levels)
        (levelDifferential (markedCount (D := h₀₂.diagram) 0 (h₀₂.generators s) Z q.2.1) f.levels)
        (readingMap s h₀₂ n' (k' ∘ Z.map) ∘ₗ φ) (φ₁ ∘ₗ readingMap s h₀₁ n (k ∘ Z.map)) := by
  obtain ⟨Φ, hΦ, hι⟩ := exists_marking hd h₁ h₂
  have hg : n.diagram.genus = B.genus := genus_eq_of_homeomorph Φ.toHomeomorph
  have hd' : 0 < n.diagram.genus + 1 - 1 := by rwa [hg]
  have hinj := n.diagram.isDiagram.complexStructure.isEmbedding.injective
  have hinj' := n'.diagram.isDiagram.complexStructure.isEmbedding.injective
  have hw : Φ B.basepoint = n.diagram.basepoint :=
    hinj ((congrFun hι _).trans (hB.trans n.inclusion_basepoint.symm))
  -- the circles
  have hthird : (range fun i => range (n.diagram.inclusion ∘ σ.third i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.upper i) := by
    simpa using image_family_eq σ.inclusion_eq.1 σ.upper_eq
  have hlower : (range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.lower i) := by
    simpa using image_family_eq σ.inclusion_eq.1 σ.lower_eq
  have hC : IsCarriedMulti hc.multi (triple σ.toTripleData hd') id Φ :=
    { surjective := surjective_id
      genus := hg
      one := rfl
      one' := rfl
      curve := Fin.forall_fin_succ.2 ⟨range_range_eq_of_inclusion hinj hι ha,
        Fin.forall_fin_succ.2 ⟨range_range_eq_of_inclusion hinj hι hb,
          Fin.forall_fin_succ.2 ⟨range_range_eq_of_inclusion hinj hι (hb'.trans hthird.symm),
            fun i => i.elim0⟩⟩⟩
      w := fun _ _ => hw }
  obtain ⟨Δ, e, he, hreg, hrule⟩ := hC.exists_data hΦ (tripleData σ.toTripleData hd')
  obtain ⟨J₂, θ, K, hJ₂, hθ, hK, hφ'⟩ := exists_upperTriangles hd' hφ
  obtain ⟨hJ, hJ'⟩ := FurtherTheory.TriangleEdges.isRegularPath_upper σ hd' n.mem_generic
    n'.mem_generic
  have hr := hreg 0 1 (by decide) _ _ hJ
  have hq := hreg 0 2 (by decide) _ _ hJ'
  let Z : MarkedSurface B.Surface := ⟨n.diagram.Surface, Φ, hΦ⟩
  have hr' := (isNearlySymmetricPathFor_markedMultiData Z Δ (i := 0) (j := 1) (by decide)).1 hr.path
  have hq' := (isNearlySymmetricPathFor_markedMultiData Z Δ (i := 0) (j := 2) (by decide)).1 hq.path
  let r : PathDatum (h₀₁.generators s) Z :=
    ⟨Δ.pairData 0 1 (by decide), _, hr', isLowRegular_of_isRegularPath hr _⟩
  let q : PathDatum (h₀₂.generators s) Z :=
    ⟨Δ.pairData 0 2 (by decide), _, hq', isLowRegular_of_isRegularPath hq _⟩
  have H : IsReading s h₀₁ n Z r (Homeomorph.refl _) :=
    { holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
      bodies := ⟨h₁, h₂⟩
      inclusion := hι
      basepoint := hw
      lower := hC.curve 0
      upper := hC.curve 1
      path := intertwinesPaths_castPath hC.d_eq (intertwinesPaths_id n.path) }
  have hι' : n'.diagram.inclusion ∘ σ.surfaceEquiv ∘ Φ = B.inclusion := by
    rw [← comp_assoc, σ.inclusion_eq.1, hι]
  have H' : IsReading s h₀₂ n' Z q σ.surfaceEquiv :=
    { holomorphic := σ.holomorphic
      bodies := ⟨σ.bodies_eq.1.trans h₁, σ.bodies_eq.2.trans h₂⟩
      inclusion := hι'
      basepoint := (congrArg _ hw).trans σ.inclusion_eq.2
      lower := range_range_eq_of_inclusion hinj' hι' (ha.trans hlower)
      upper := range_range_eq_of_inclusion hinj' hι' hb'
      path := intertwinesPaths_castPath hC.d_eq σ.intertwines }
  refine ⟨Z, r, q, _, _, Δ, _, H, H', hr', hq', ((hrule 0 1 2 (by decide) (by decide) 0 0 f
    (hc.generators s) _ K hK).1 _ θ hJ₂ hθ).1, ?_⟩
  convert hφ'.comp_left H'.isEquivariantChainMap.1 using 1
  obtain ⟨e₁, he₁⟩ := H.exists_equiv
  obtain ⟨e₂, he₂⟩ := H'.exists_equiv
  rw [show readingMap s h₀₁ n _ = relabel (ZMod 2) f.levels e₁ from
      levelMap_pointCoefficient_equiv e₁ he₁ f.levels,
    show readingMap s h₀₂ n' _ = relabel (ZMod 2) f.levels e₂ from
      levelMap_pointCoefficient_equiv e₂ he₂ f.levels]
  refine levelMap_comp_lmapDomain e₁ e₂ (fun x y m => ?_) f.levels
  have hx : (e 0 1 (e₁ x).1).1 = x.1.1 := (he 0 1 (e₁ x).1).unique ((he₁ x _).2 rfl)
  have hy : Carries σ.surfaceEquiv (e 0 2 (e₂ y).1).1 y.1.1 := by
    have h3 := (Carries.symm (h := Φ.toHomeomorph) (he 0 2 (e₂ y).1)).comp ((he₂ y _).2 rfl)
    rwa [show (σ.surfaceEquiv ∘ Φ) ∘ Φ.toHomeomorph.symm = σ.surfaceEquiv from
      funext fun p => congrArg _ (Φ.apply_symm_apply p)] at h3
  refine Eq.trans ?_ (finsum_carries_eq (v := e 0 2 (e₂ y).1) hy _).symm
  rw [← hx]
  rfl

/-- **The chain map of a change of the lower circles** is a lower triangle map on the surface of
`B`. -/
theorem exists_isLowerRule (hB : B.inclusion B.basepoint = X.basepoint)
    (h₁₂ : IsPair hd (c 1) (c 2)) (h₀₂ : IsPair hd (c 0) (c 2))
    {σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path} {φ}
    (hφ : IsLowerChainMap n n' σ φ) (h₁ : n.diagram.lowerBody = B.lowerBody)
    (h₂ : n.diagram.upperBody = B.upperBody)
    (ha' : (range fun i => range (B.inclusion ∘ c 0 i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.lower i))
    (ha : (range fun i => range (B.inclusion ∘ c 1 i)) =
      range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i))
    (hb : (range fun i => range (B.inclusion ∘ c 2 i)) =
      range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) :
    ∃ (Z : MarkedSurface B.Surface) (r : PathDatum (h₁₂.generators s) Z)
      (q : PathDatum (h₀₂.generators s) Z) (k : _) (k' : _) (Δ : MultiAnalyticData hc.multi)
      (φ₁ : _),
      IsReading s h₁₂ n Z r k ∧ IsReading s h₀₂ n' Z q k' ∧
      (markedData (D := hc.multi.pair 1 2 (by decide)) Z (Δ.pairData 1 2 (by decide))).IsPath
        r.2.1 ∧
      (markedData (D := hc.multi.pair 0 2 (by decide)) Z (Δ.pairData 0 2 (by decide))).IsPath
        q.2.1 ∧
      IsLowerRule (M := hc.multi) (i := 0) (j := 1) (l := 2) (by decide) 0 f (hc.generators s) Z Δ
        r.2.1 q.2.1 φ₁ ∧
      AreEquivariantlyHomotopic n.chainU n.chainDifferential
        (lowerLevel (ZMod 2) (h₀₂.generators s) f.levels)
        (levelDifferential (markedCount (D := h₀₂.diagram) 0 (h₀₂.generators s) Z q.2.1) f.levels)
        (readingMap s h₀₂ n' (k' ∘ Z.map) ∘ₗ φ) (φ₁ ∘ₗ readingMap s h₁₂ n (k ∘ Z.map)) := by
  obtain ⟨Φ, hΦ, hι⟩ := exists_marking hd h₁ h₂
  have hg : n.diagram.genus = B.genus := genus_eq_of_homeomorph Φ.toHomeomorph
  have hd' : 0 < n.diagram.genus + 1 - 1 := by rwa [hg]
  have hinj := n.diagram.isDiagram.complexStructure.isEmbedding.injective
  have hinj' := n'.diagram.isDiagram.complexStructure.isEmbedding.injective
  have hw : Φ B.basepoint = n.diagram.basepoint :=
    hinj ((congrFun hι _).trans (hB.trans n.inclusion_basepoint.symm))
  -- the circles
  have hthird : (range fun i => range (n.diagram.inclusion ∘ σ.third i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.lower i) := by
    simpa using image_family_eq σ.inclusion_eq.1 σ.lower_eq
  have hupper : (range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.upper i) := by
    simpa using image_family_eq σ.inclusion_eq.1 σ.upper_eq
  have hC : IsCarriedMulti hc.multi (triple σ.toTripleData hd') ![2, 0, 1] Φ :=
    { surjective := by decide
      genus := hg
      one := rfl
      one' := rfl
      curve := Fin.forall_fin_succ.2 ⟨range_range_eq_of_inclusion hinj hι (ha'.trans hthird.symm),
        Fin.forall_fin_succ.2 ⟨range_range_eq_of_inclusion hinj hι ha,
          Fin.forall_fin_succ.2 ⟨range_range_eq_of_inclusion hinj hι hb, fun i => i.elim0⟩⟩⟩
      w := fun _ _ => hw }
  obtain ⟨Δ, e, he, hreg, hrule⟩ := hC.exists_data hΦ (tripleData σ.toTripleData hd')
  obtain ⟨J₂, θ, K, hJ₂, hθ, hK, hφ'⟩ := exists_lowerTriangles hd' hφ
  obtain ⟨hJ, hJ'⟩ := FurtherTheory.TriangleEdges.isRegularPath_lower σ hd' n.mem_generic
    n'.mem_generic
  have hr := hreg 1 2 (by decide) _ _ hJ
  have hq := hreg 0 2 (by decide) _ _ hJ'
  let Z : MarkedSurface B.Surface := ⟨n.diagram.Surface, Φ, hΦ⟩
  have hr' := (isNearlySymmetricPathFor_markedMultiData Z Δ (i := 1) (j := 2) (by decide)).1 hr.path
  have hq' := (isNearlySymmetricPathFor_markedMultiData Z Δ (i := 0) (j := 2) (by decide)).1 hq.path
  let r : PathDatum (h₁₂.generators s) Z :=
    ⟨Δ.pairData 1 2 (by decide), _, hr', isLowRegular_of_isRegularPath hr _⟩
  let q : PathDatum (h₀₂.generators s) Z :=
    ⟨Δ.pairData 0 2 (by decide), _, hq', isLowRegular_of_isRegularPath hq _⟩
  have H : IsReading s h₁₂ n Z r (Homeomorph.refl _) :=
    { holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
      bodies := ⟨h₁, h₂⟩
      inclusion := hι
      basepoint := hw
      lower := hC.curve 1
      upper := hC.curve 2
      path := intertwinesPaths_castPath hC.d_eq (intertwinesPaths_id n.path) }
  have hι' : n'.diagram.inclusion ∘ σ.surfaceEquiv ∘ Φ = B.inclusion := by
    rw [← comp_assoc, σ.inclusion_eq.1, hι]
  have H' : IsReading s h₀₂ n' Z q σ.surfaceEquiv :=
    { holomorphic := σ.holomorphic
      bodies := ⟨σ.bodies_eq.1.trans h₁, σ.bodies_eq.2.trans h₂⟩
      inclusion := hι'
      basepoint := (congrArg _ hw).trans σ.inclusion_eq.2
      lower := range_range_eq_of_inclusion hinj' hι' ha'
      upper := range_range_eq_of_inclusion hinj' hι' (hb.trans hupper)
      path := intertwinesPaths_castPath hC.d_eq σ.intertwines }
  refine ⟨Z, r, q, _, _, Δ, _, H, H', hr', hq', ((hrule 0 1 2 (by decide) (by decide) 0 0 f
    (hc.generators s) _ K hK).2 _ θ hJ₂ hθ).1, ?_⟩
  convert hφ'.comp_left H'.isEquivariantChainMap.1 using 1
  obtain ⟨e₁, he₁⟩ := H.exists_equiv
  obtain ⟨e₂, he₂⟩ := H'.exists_equiv
  rw [show readingMap s h₁₂ n _ = relabel (ZMod 2) f.levels e₁ from
      levelMap_pointCoefficient_equiv e₁ he₁ f.levels,
    show readingMap s h₀₂ n' _ = relabel (ZMod 2) f.levels e₂ from
      levelMap_pointCoefficient_equiv e₂ he₂ f.levels]
  refine levelMap_comp_lmapDomain e₁ e₂ (fun x y m => ?_) f.levels
  have hx : (e 1 2 (e₁ x).1).1 = x.1.1 := (he 1 2 (e₁ x).1).unique ((he₁ x _).2 rfl)
  have hy : Carries σ.surfaceEquiv (e 0 2 (e₂ y).1).1 y.1.1 := by
    have h3 := (Carries.symm (h := Φ.toHomeomorph) (he 0 2 (e₂ y).1)).comp ((he₂ y _).2 rfl)
    rwa [show (σ.surfaceEquiv ∘ Φ) ∘ Φ.toHomeomorph.symm = σ.surfaceEquiv from
      funext fun p => congrArg _ (Φ.apply_symm_apply p)] at h3
  refine Eq.trans ?_ (finsum_carries_eq (v := e 0 2 (e₂ y).1) hy _).symm
  rw [← hx]
  rfl

end FurtherProofs.FloerNaturality
