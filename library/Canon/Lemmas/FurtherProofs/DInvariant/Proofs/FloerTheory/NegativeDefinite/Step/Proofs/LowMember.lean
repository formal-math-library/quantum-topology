import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.Member
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.PlusBound
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.QuadrupleStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.HasTriangleFacts

/-!
# The low member of a quadruple

In a small quadruple whose pairs of the lower circles are diagrams of two rational homology
spheres and a third manifold, with the bound on the total group of the third one, some value of a
sorting of triangle classes is, at paths with any generic properties, onto on `HF^∞` from a given
structure and raises its correction term by at most the degree of that value and twice the bound.
The degree is asked of the classes of index zero alone.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_lowMember_of_quadruple`: the member
  at some such paths. -/

open scoped Manifold ContDiff Topology Polynomial

open Set Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Surgery.Plus FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus
  FloerAnalysis.FlavourLevels FloerAnalysis.BasepointChange

open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- A selection with a non-zero count has a class of index zero with that multiplicity. -/
theorem exists_class_of_selectedLevelCount_ne_zero {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {z : S}
    {θ : SymmetricProductSpace S d}
    {Sel : ∀ x v, TriangleClass (torus a) (torus b) (torus c) x θ v → Prop}
    {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x v : SymmetricProductSpace S d} {n : ℤ}
    (h : selectedLevelCount a b c z (θ := θ) Sel J x v n ≠ 0) :
    ∃ ψ, Sel x v ψ ∧ IsTriangleIndex a b c ψ 0 ∧ IsTriangleMultiplicity z ψ n := by
  by_contra hno
  refine h ?_
  have he : ({u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x θ v, Sel x v ψ ∧
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ} :
      Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) = ∅ :=
    eq_empty_of_forall_notMem fun u ⟨ψ, hs, hμ, hm, _⟩ =>
      hno ⟨ψ, hs, (hμ 0).2 rfl, (hm n).2 rfl⟩
  rw [selectedLevelCount, he, ncard_empty, Nat.cast_zero]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {h : F.IsSmall Q K circ lo hi ch q hε hε'}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
  {Δ : MultiAnalyticData (F.quadruple h hS hc)}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin (F.quadruple h hS hc).d → ℂ)
    (SymmetricProductSpace (F.quadruple h hS hc).Surface (F.quadruple h hS hc).d))}
  {z : Finset S}
  {g : (F.quadruple h hS hc).Generator 0 1 ⊕ (F.quadruple h hS hc).Generator 0 3 ≃
    (F.quadruple h hS hc).Generator 0 2}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃] [CompactSpace M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}

omit [CompactSpace M₃] in
/-- **The low member of a quadruple.**  At paths with any generic properties, and with any
property of generic paths and families, some value of the sorting is onto on `HF^∞` from the
structure `s` and raises its bottom by at most `r γ + 2 n`. -/
theorem exists_lowMember_of_quadruple
    (H : TriangleModel Δ F.coarseSystem Q K circ lo hi ch q z O (h.topFirst hS hc)
      (h.topSecond hS hc) g)
    (T : PlusTops Δ O (h.topFirst hS hc) (h.topSecond hS hc))
    (hadm : (F.quadruple h hS hc).IsAdmissible)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) M₁)
    {A₀ B₀ : Set M₀} {ι₀ : S → M₀} {A₁ B₁ : Set M₁} {ι₁ : S → M₁} {A₃ B₃ : Set M₃} {ι₃ : S → M₃}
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
    {d₃ : IsComplexHeegaardDiagram o₃ (t + 1) 1 A₃ B₃
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ (F.quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ (F.quadruple h hS hc).curve 3 k)
      (fun _ => ι₃ F.base) ι₃}
    {hs₃ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.quadruple h hS hc).curve 0) ∩
        torus (range ∘ (F.quadruple h hS hc).curve 3) → ∀ z, u z = u 0}
    {deg : DegreeFamily} {d : Manifold.VectorFieldClass (𝓡 3) M₀ → ℚ}
    {d' : Manifold.VectorFieldClass (𝓡 3) M₁ → ℚ}
    (hbot : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).HoldsForGenericPath fun J =>
      ∀ s, CorrectionTerm.HasTowerBottom deg (pairDiagram Δ 1 zero_ne_one d₀ hs₀) s J (d s) ∧
        MirrorDegree.HasInfinityTower (pairDiagram Δ 1 zero_ne_one d₀ hs₀) s J)
    (hbot' : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).HoldsForGenericPath fun J
      =>
      ∀ s, CorrectionTerm.HasTowerBottom deg (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁) s
          J (d' s) ∧
        MirrorDegree.HasInfinityTower (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁)
          s J)
    {n : ℕ}
    (hn : (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃).HoldsForGenericPath fun J =>
      HasPlusBound (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃) J n)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) M₁) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M₀) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃))
    {Γ : Type*}
    (κ : ∀ x y v : SymmetricProductSpace S (t + 1),
      TriangleClass (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 1))
        (torus (range ∘ (F.quadruple h hS hc).curve 2)) x y v → Γ)
    (hκ₁ : ∀ (x x' : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1))
      (y : Gen (S := S) ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2))
      (v : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 2))
      (φ : WhitneyClass (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 1)) x.1 x'.1)
      (ψ : TriangleClass _ _ _ x'.1 y.1 v.1), κ _ _ _ (spliceFirst φ ψ) = κ _ _ _ ψ)
    (hκ₂ : ∀ (x : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1))
      (y y' : Gen (S := S) ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2))
      (v : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 2))
      (φ : WhitneyClass (torus (range ∘ (F.quadruple h hS hc).curve 1))
        (torus (range ∘ (F.quadruple h hS hc).curve 2)) y.1 y'.1)
      (ψ : TriangleClass _ _ _ x.1 y'.1 v.1), κ _ _ _ (spliceSecond φ ψ) = κ _ _ _ ψ)
    (hκ₃ : ∀ (x : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1))
      (y : Gen (S := S) ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2))
      (v' v : Gen (S := S) ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 2))
      (ψ : TriangleClass _ _ _ x.1 y.1 v'.1)
      (φ : WhitneyClass (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 2)) v'.1 v.1),
      κ _ _ _ (spliceThird ψ φ) = κ _ _ _ ψ)
    {r : Γ → ℚ}
    (hr : ∀ (x : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).Generator)
      (y : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).Generator)
      (ψ : TriangleClass (torus (range ∘ (F.quadruple h hS hc).curve 0))
        (torus (range ∘ (F.quadruple h hS hc).curve 1))
        (torus (range ∘ (F.quadruple h hS hc).curve 2)) x.1 (h.topFirst hS hc).1 y.1) (m : ℤ),
      IsTriangleIndex (range ∘ (F.quadruple h hS hc).curve 0)
        (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2) ψ 0 →
      IsTriangleMultiplicity (S := (F.quadruple h hS hc).Surface) F.base ψ m →
      deg (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁) y - deg
        (pairDiagram Δ 1 zero_ne_one d₀ hs₀) x =
        r (κ _ _ _ ψ) + 2 * m)
    (s : Manifold.VectorFieldClass (𝓡 3) M₀)
    {X : (Fin 4 → Fin 4 → (F.quadruple h hS hc).PathOn) →
      (Fin 4 → Fin 4 → Fin 4 → (F.quadruple h hS hc).FamilyOn) → Prop}
    (hX : Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun L _ => X J L)
    {P₀ : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).StructurePath → Prop}
    (hP₀ : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).HoldsForGenericPath P₀)
    {P₁ : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).StructurePath → Prop}
    (hP₁ : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).HoldsForGenericPath P₁) :
    ∃ (J : Fin 4 → Fin 4 → (F.quadruple h hS hc).PathOn)
      (L : Fin 4 → Fin 4 → Fin 4 → (F.quadruple h hS hc).FamilyOn)
      (s' : Manifold.VectorFieldClass (𝓡 3) M₁) (γ₀ : Γ),
      X J L ∧ (∀ i j, i < j → J i j ∈ O) ∧ P₀ (J 0 1) ∧ P₁ (J 0 2) ∧
      MinusTriangle.LevelEnds ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1)
        ((F.quadruple h hS hc).curve 2) F.base (J 0 1) (J 1 2) (J 0 2) (L 0 1 2) ∧
      (∀ y (k : ℤ), DiscLevels.count ((F.quadruple h hS hc).curve 1)
        ((F.quadruple h hS hc).curve 2) F.base (J 1 2) (h.topFirst hS hc) y k = 0) ∧
      d' s' ≤ d s + r γ₀ + 2 * n ∧
      (∃ (x : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).spinGenerators s)
        (y : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).spinGenerators s')
          (m : ℤ),
        selectedLevelCount (range ∘ (F.quadruple h hS hc).curve 0)
          (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2)
          F.base (θ := (h.topFirst hS hc).1)
          (fun x' v' ψ => κ x' (h.topFirst hS hc).1 v' ψ = γ₀) (L 0 1 2) x.1.1 y.1.1 m ≠ 0) ∧
      ∀ v', levelDifferential
        (fun u v : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).spinGenerators s' =>
            totalCount (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁) (J 0 2) u.1
              v.1) Flavour.infinity.levels v' = 0 →
        ∃ v, levelDifferential (fun u v : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).spinGenerators s =>
            totalCount (pairDiagram Δ 1 zero_ne_one d₀ hs₀) (J 0 1) u.1 v.1)
              Flavour.infinity.levels v = 0 ∧
          levelMap (fun (x : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).spinGenerators s)
              (y : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).spinGenerators s')
                =>
              selectedLevelCount (range ∘ (F.quadruple h hS hc).curve 0)
                (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2)
                F.base (θ := (h.topFirst hS hc).1)
                (fun x' v' ψ => κ x' (h.topFirst hS hc).1 v' ψ = γ₀) (L 0 1 2) x.1.1 y.1.1)
              Flavour.infinity.levels v - v' ∈
            LinearMap.range (levelDifferential
              (fun u v : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁
                hs₁).spinGenerators s' =>
            totalCount (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁) (J 0 2) u.1
              v.1) Flavour.infinity.levels) := by
  classical
  obtain ⟨U, hU, hR₃⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram
    (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃) (show 0 < t + 1 + 1 - 1 by omega)
      hn
  obtain ⟨J, L, ⟨L', hXL, rfl⟩, ⟨hp₀, hb₀⟩, ⟨hp₁, hb₁⟩, -, -, hr₃, hJO, hends, hcyc, e, lt, hlt,
      f₂, H', hD⟩ := exists_paths_of_quadruple (O := O ∩ U)
    (H.mono inter_subset_left (Filter.inter_mem H.nhds hU)) (T.mono inter_subset_left) hadm
    (hasPlusSquareZero MinusParity.systemInputs) hasPlusTriangleFacts
    (holdsForGenericPath_and _ hP₀ hbot) (holdsForGenericPath_and _ hP₁ hbot')
    (R₀ := fun _ => True) (R₁ := fun _ => True)
    (HS.holdsForGenericPath_of_forall _ fun _ => trivial)
    (HS.holdsForGenericPath_of_forall _ fun _ => trivial) hR₃ hX
  have := finite_vectorFieldClass hM₀ (pairDiagram Δ 1 zero_ne_one d₀ hs₀) (Nat.succ_pos t)
  have := finite_vectorFieldClass hM₁ (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁)
    (Nat.succ_pos t)
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) M₀)
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) M₁)
  have : Finite (Gen ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2)) :=
    ((F.quadruple h hS hc).pair 1 2 (by decide)).finite_generator
  have : Finite (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃).Generator :=
    AnalyticBridge.finite_generator _
  let r₃ : (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃).Generator ≃
      (univ : Set ((F.quadruple h hS hc).pair 0 3 (by decide)).Generator) :=
    (Equiv.Set.univ _).symm
  let lt₃ := fun u v => lt (Sum.map id r₃ u) (Sum.map id r₃ v)
  have : IsStrictOrder _ lt₃ :=
    { irrefl := fun u => irrefl (r := lt) _
      trans := fun u v w => trans_of lt }
  let : Module (ZMod 2)
    (levelHomology (totalCount (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃) (J 0 3))
      Flavour.plus.levels) := Module.compHom _ (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
  have : IsScalarTower (ZMod 2) (ZMod 2)[X] (levelHomology
      (totalCount (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃) (J 0 3))
        Flavour.plus.levels) :=
    .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨hfin, hidx, V, hV, hVn, hdiv⟩ := hr₃ (hJO 0 3 (by decide)).2
  obtain ⟨s', γ₀, hle, hne, honto⟩ := exists_selected_member_le hM₀ hM₁ (deg := deg)
    (pairDiagram Δ 1 zero_ne_one d₀ hs₀) (Nat.succ_pos t)
    (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁) (Nat.succ_pos t) (J := J 0 1)
      (J' := J 0 2)
    (d := d) (d' := d') (fun u => (hb₀ u).1) (fun u => (hb₁ u).1) (fun u => (hb₀ u).2.2)
    (fun u => (hb₁ u).2.2)
    (Diag.isCurveFamily_of_isSmoothEmbedding ((F.quadruple h hS hc).curve_isSmoothEmbedding 0)
      ((F.quadruple h hS hc).curve_disjoint 0))
    (Diag.isCurveFamily_of_isSmoothEmbedding ((F.quadruple h hS hc).curve_isSmoothEmbedding 1)
      ((F.quadruple h hS hc).curve_disjoint 1))
    (Diag.isCurveFamily_of_isSmoothEmbedding ((F.quadruple h hS hc).curve_isSmoothEmbedding 2)
      ((F.quadruple h hS hc).curve_disjoint 2))
    (h.crosses 0 1 (by decide)) (h.crosses 1 2 (by decide)) (h.crosses 0 2 (by decide))
    hends (θ := h.topFirst hS hc) hcyc
    (cC := totalCount (pairDiagram Δ 3 (Fin.succ_ne_zero (2 : Fin 3)).symm d₃ hs₃) (J 0 3))
    (Equiv.refl _) (Equiv.refl _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (lt := lt₃) (orderedData_comp_equiv_third hD r₃) (LinearEquiv.refl _ _) hfin
    (by rw [hidx, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact_mod_cast hcard)
    V hdiv κ hκ₁ hκ₂ hκ₃ (r := fun _ _ => r)
    (fun u u' γ x _ y _ m hne => by
      obtain ⟨ψ, rfl, hμ, hm⟩ := exists_class_of_selectedLevelCount_ne_zero hne
      exact hr x y ψ m hμ hm) s
  refine ⟨J, L', s', γ₀, hXL, fun i j hij => (hJO i j hij).1, hp₀, hp₁, hends, hcyc, ?_, hne, honto⟩
  have : (Module.finrank (ZMod 2) (_ ⧸ V) : ℚ) ≤ n := Nat.cast_le.2 hVn
  linarith

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
