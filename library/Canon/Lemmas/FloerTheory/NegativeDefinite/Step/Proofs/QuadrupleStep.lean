/-
The paths of a surgery quadruple read as paths of diagrams with analytic data.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Reindex
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.QuadrupleTriangle
import Canon.Lemmas.FloerAnalysis.Flavours.DataGenericPath
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.Assembly
import Canon.Lemmas.KnotFloer.SurgeryFormula.AnalyticOfData

/-!
# The pairs of a surgery quadruple as diagrams with analytic data

A pair of the lower circles of a quadruple of the surgery triangle with another family, embedded
as a diagram of a three-manifold and without spheres through its generators, is a diagram with
analytic data on the surface of the frame.  What holds for generic paths of two such diagrams
holds at paths at which the triangles with the top generator are the first map of the exact
triangle of `+`.

## Main definitions

* `FloerTheory.NegativeDefinite.pairDiagramAt`, `FloerTheory.NegativeDefinite.pairDiagram`: a pair as
  a diagram with analytic data, at a marked point and at the basepoint of the frame.

## Main results

* `FloerTheory.NegativeDefinite.exists_holdsForGenericPath_of_points`: generic paths of the diagrams
  at several marked points at once.
* `FloerTheory.NegativeDefinite.exists_paths_of_quadruple`: the paths, family and coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Surgery.Plus
  FloerAnalysis.FlavourLevels
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {h : F.IsSmall Q K circ lo hi ch q hε hε'}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  (Δ : MultiAnalyticData (F.quadruple h hS hc))

/-- A pair of the quadruple with the lower circles, with a marked point as basepoint, as a diagram
with analytic data. -/
abbrev pairDiagramAt {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {ι : S → M} (j : Fin 4)
    (hj : (0 : Fin 4) ≠ j) {p : S} (hp : p ∈ Δ.marked)
    (hd : IsComplexHeegaardDiagram o (t + 1) 1 H₁ H₂
      (fun k : Fin (t + 1 + 1 - 1) => ι ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι ∘ (F.quadruple h hS hc).curve j k)
      (fun _ => ι p) ι)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve j) → ∀ z, u z = u 0) : AnalyticDiagram o :=
  KnotFloer.SurgeryFormula.analyticDiagramOfData hd hs (Δ.pairData 0 j hj).exists_isNearlySymmetric
    (Δ.pairData 0 j hj).meetsEveryRegion hp (Δ.pairData 0 j hj).disjoint_closure

/-- A pair of the quadruple with the lower circles as a diagram with analytic data. -/
abbrev pairDiagram {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {ι : S → M} (j : Fin 4)
    (hj : (0 : Fin 4) ≠ j)
    (hd : IsComplexHeegaardDiagram o (t + 1) 1 H₁ H₂
      (fun k : Fin (t + 1 + 1 - 1) => ι ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι ∘ (F.quadruple h hS hc).curve j k)
      (fun _ => ι F.base) ι)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve j) → ∀ z, u z = u 0) : AnalyticDiagram o :=
  pairDiagramAt Δ j hj ((Δ.pairData 0 j hj).w_mem ⟨0, Nat.one_pos⟩) hd hs

variable {Δ} in
omit [CompactSpace S] in
/-- Properties of generic paths of the diagrams of a pair at finitely many marked points hold
together for the data of the pair near the complex structure. -/
theorem exists_holdsForGenericPath_of_points {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {I : Type} [Finite I] {H₁ H₂ : I → Set M} {ι : I → S → M}
    {j : Fin 4} {hj : (0 : Fin 4) ≠ j} {p : I → S} {hp : ∀ i, p i ∈ Δ.marked}
    {hd : ∀ i, IsComplexHeegaardDiagram o (t + 1) 1 (H₁ i) (H₂ i)
      (fun k : Fin (t + 1 + 1 - 1) => ι i ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι i ∘ (F.quadruple h hS hc).curve j k)
      (fun _ => ι i (p i)) (ι i)}
    {hs : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve j) → ∀ z, u z = u 0}
    {P : ∀ i, (pairDiagramAt Δ j hj (hp i) (hd i) hs).StructurePath → Prop}
    (hP : ∀ i, (pairDiagramAt Δ j hj (hp i) (hd i) hs).HoldsForGenericPath (P i)) :
    ∃ U ∈ 𝓝 (complexStructurePath
        (SymmetricProductSpace (F.quadruple h hS hc).Surface (F.quadruple h hS hc).d)),
      (Δ.pairData 0 j hj).HoldsForGenericPath fun J => J ∈ U → ∀ i, P i J := by
  choose U hU hP' using fun i => AnalyticBridge.exists_holdsForGenericPath_of_diagram
    (pairDiagramAt Δ j hj (hp i) (hd i) hs) (show 0 < t + 1 + 1 - 1 by omega) (hP i)
  obtain ⟨G, hG, hGd, hGP⟩ := (Δ.pairData 0 j hj).holdsForGenericPath_forall
    (P := fun i J => J ∈ U i → P i J) hP'
  exact ⟨⋂ i, U i, Filter.iInter_mem.2 hU, G, hG, hGd,
    fun J hJ hJU i => hGP J hJ i (mem_iInter.1 hJU i)⟩

variable {Δ}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin (F.quadruple h hS hc).d → ℂ)
    (SymmetricProductSpace (F.quadruple h hS hc).Surface (F.quadruple h hS hc).d))}
  {z : Finset S}
  {g : (F.quadruple h hS hc).Generator 0 1 ⊕ (F.quadruple h hS hc).Generator 0 3 ≃
    (F.quadruple h hS hc).Generator 0 2}

omit [CompactSpace S] in
/-- **The paths of a quadruple.**  Properties of generic paths of the two diagrams, of the data
of the three pairs, and of generic paths and families, hold at some paths with a family over the
triangles of the first three families whose counts with the top obey the identities of ends and are
the first coefficients of a triangle of `+`. -/
theorem exists_paths_of_quadruple
    (H : TriangleModel Δ F.coarseSystem Q K circ lo hi ch q z O (h.topFirst hS hc)
      (h.topSecond hS hc) g)
    (T : PlusTops Δ O (h.topFirst hS hc) (h.topSecond hS hc))
    (hadm : (F.quadruple h hS hc).IsAdmissible) (hsq : HasPlusSquareZero)
    (hfacts : HasPlusTriangleFacts)
    {A₀ B₀ : Set M₀} {ι₀ : S → M₀} {A₁ B₁ : Set M₁} {ι₁ : S → M₁}
    {d₀ : IsComplexHeegaardDiagram o₀ (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ (F.quadruple h hS hc).curve 1 k)
      (fun _ => ι₀ F.base) ι₀}
    {hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve 1) → ∀ z, u z = u 0}
    {d₁ : IsComplexHeegaardDiagram o₁ (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ (F.quadruple h hS hc).curve 2 k)
      (fun _ => ι₁ F.base) ι₁}
    {hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve 2) → ∀ z, u z = u 0}
    {P₀ : (pairDiagram Δ 1 (by decide) d₀ hs₀).StructurePath → Prop}
    (hP₀ : (pairDiagram Δ 1 (by decide) d₀ hs₀).HoldsForGenericPath P₀)
    {P₁ : (pairDiagram Δ 2 (by decide) d₁ hs₁).StructurePath → Prop}
    (hP₁ : (pairDiagram Δ 2 (by decide) d₁ hs₁).HoldsForGenericPath P₁)
    {R₀ : PlusPath ((F.quadruple h hS hc).pair 0 1 (by decide)) → Prop}
    {R₁ : PlusPath ((F.quadruple h hS hc).pair 0 2 (by decide)) → Prop}
    {R₃ : PlusPath ((F.quadruple h hS hc).pair 0 3 (by decide)) → Prop}
    (hR₀ : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath R₀)
    (hR₁ : (Δ.pairData 0 2 (by decide)).HoldsForGenericPath R₁)
    (hR₃ : (Δ.pairData 0 3 (by decide)).HoldsForGenericPath R₃)
    {X : (Fin 4 → Fin 4 → (F.quadruple h hS hc).PathOn) →
      (Fin 4 → Fin 4 → Fin 4 → (F.quadruple h hS hc).FamilyOn) → Prop}
    (hX : Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun L _ => X J L) :
    ∃ (J : Fin 4 → Fin 4 → (F.quadruple h hS hc).PathOn)
      (L : (F.quadruple h hS hc).FamilyOn),
      (∃ L', X J L' ∧ L' 0 1 2 = L) ∧ P₀ (J 0 1) ∧ P₁ (J 0 2) ∧ R₀ (J 0 1) ∧ R₁ (J 0 2) ∧ R₃ (J 0 3) ∧
      (∀ i j, i < j → J i j ∈ O) ∧
      MinusTriangle.LevelEnds ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1)
        ((F.quadruple h hS hc).curve 2) F.base (J 0 1) (J 1 2) (J 0 2) L ∧
      (∀ y (k : ℤ), DiscLevels.count ((F.quadruple h hS hc).curve 1)
        ((F.quadruple h hS hc).curve 2) F.base (J 1 2) (h.topFirst hS hc) y k = 0) ∧
      ∃ (e : Gen ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1) ⊕
            (univ : Set ((F.quadruple h hS hc).pair 0 3 (by decide)).Generator) ≃
          Gen ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 2))
        (lt : _ → _ → Prop) (_ : IsStrictOrder _ lt) (f₂ : _ → _ → ℤ → ZMod 2)
        (H' : _ → _ → ℤ → ZMod 2),
        OrderedData
          (DiscLevels.count ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1)
            F.base (J 0 1))
          (DiscLevels.count ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 2)
            F.base (J 0 2))
          (plusCount ((F.quadruple h hS hc).pair 0 3 (by decide)) ⟨0, Nat.one_pos⟩ (J 0 3))
          (fun x v => triangleLevelCount (range ∘ (F.quadruple h hS hc).curve 0)
            (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2)
            F.base L x.1 (h.topFirst hS hc).1 v.1) f₂ H' e lt := by
  have hd : 0 < t + 1 + 1 - 1 := by omega
  obtain ⟨U₀, hU₀, hP₀'⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram
    (pairDiagram Δ 1 (by decide) d₀ hs₀) hd hP₀
  obtain ⟨U₁, hU₁, hP₁'⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram
    (pairDiagram Δ 2 (by decide) d₁ hs₁) hd hP₁
  have hboth : ∀ {j : Fin 4} (hj : (0 : Fin 4) ≠ j) {A B : (F.quadruple h hS hc).PathOn → Prop},
      (Δ.pairData 0 j hj).HoldsForGenericPath A → (Δ.pairData 0 j hj).HoldsForGenericPath B →
      (Δ.pairData 0 j hj).HoldsForGenericPath fun J => A J ∧ B J := fun hj A B hA hB => by
    obtain ⟨U, hU, hd, h⟩ := (Δ.pairData 0 _ hj).holdsForGenericPath_forall (ι := Bool)
      (P := fun i => cond i A B) (Bool.forall_bool.2 ⟨hB, hA⟩)
    exact ⟨U, hU, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩
  obtain ⟨J, L, hJO, hJ₀, hJ₁, hJ₃, hLX, hrest⟩ := exists_orderedData_of_model
    (O := O ∩ (U₀ ∩ U₁))
    (H.mono inter_subset_left (Filter.inter_mem H.nhds (Filter.inter_mem hU₀ hU₁)))
    (T.mono inter_subset_left) rfl hadm hsq (hfacts _ Δ rfl hadm) hX
    (R₁ := fun J => (J ∈ U₀ → P₀ J) ∧ R₀ J) (R₂ := fun J => (J ∈ U₁ → P₁ J) ∧ R₁ J) (R₃ := R₃)
    (hboth _ hP₀' hR₀) (hboth _ hP₁' hR₁) hR₃
  obtain ⟨hends, hcyc, e, lt, _, f₂, H', hD⟩ := hrest ⟨0, Nat.one_pos⟩
  let E₀ := (Equiv.Set.univ (Gen ((F.quadruple h hS hc).curve 0)
    ((F.quadruple h hS hc).curve 1))).symm
  let E₂ := (Equiv.Set.univ (Gen ((F.quadruple h hS hc).curve 0)
    ((F.quadruple h hS hc).curve 2))).symm
  exact ⟨J, L, hLX, hJ₀.1 (hJO 0 1 (by decide)).2.1, hJ₁.1 (hJO 0 2 (by decide)).2.2, hJ₀.2, hJ₁.2,
    hJ₃, fun i j hij => (hJO i j hij).1, Weighted.TriangleEnds.levelEnds hends, hcyc, _,
    fun u v => lt (Sum.map E₀ id u) (Sum.map E₀ id v),
    { irrefl := fun u => irrefl (r := lt) _
      trans := fun u v w => trans_of lt }, _, _, orderedData_comp_equiv hD E₀ E₂⟩

end FloerTheory.NegativeDefinite

end
