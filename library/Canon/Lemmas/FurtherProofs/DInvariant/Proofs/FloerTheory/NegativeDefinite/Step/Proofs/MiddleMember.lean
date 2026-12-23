import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.BoundedMember
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.LowMember

/-!
# The middle member

In a small quadruple of two rational homology spheres and a third manifold one value of a sorting,
with one structure of the second, has correction term at most that of the given structure of the
first plus its degree and twice the bound of the third, and is onto on `HF^∞` at paths with any
generic properties.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_middleMember`: the member.
-/

open scoped Manifold ContDiff Topology Polynomial

open Set Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Surgery.Plus
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus FloerAnalysis.FlavourLevels
  FloerAnalysis.BasepointChange

open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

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
/-- **The middle member.**  One value of the sorting and one structure of the second manifold
bound the correction terms and are onto at paths with any generic properties. -/
theorem exists_middleMember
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
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) (hinf : MirrorDegree.HaveInfinityTowers)
    (hd₀ : ∀ s, ∃! e, IsCorrectionTermModTwo o₀ s e)
    (hd₁' : ∀ s, ∃! e, IsCorrectionTermModTwo o₁ s e)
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
    (hrfin : ∀ c : ℚ, {γ | c ≤ r γ}.Finite)
    (s : Manifold.VectorFieldClass (𝓡 3) M₀)
    {X : (Fin 4 → Fin 4 → (F.quadruple h hS hc).PathOn) →
      (Fin 4 → Fin 4 → Fin 4 → (F.quadruple h hS hc).FamilyOn) → Prop}
    (hX : Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun L _ => X J L) :
    ∃ (s' : Manifold.VectorFieldClass (𝓡 3) M₁) (γ₀ : Γ),
      (∀ e e', IsCorrectionTermModTwo o₀ s e → IsCorrectionTermModTwo o₁ s' e' →
        e' ≤ e + r γ₀ + 2 * n) ∧
      ∀ (P₀ : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).StructurePath → Prop)
        (P₁ : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).StructurePath → Prop),
      (pairDiagram Δ 1 zero_ne_one d₀ hs₀).HoldsForGenericPath P₀ →
      (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).HoldsForGenericPath P₁ →
      ∃ (J : Fin 4 → Fin 4 → (F.quadruple h hS hc).PathOn)
        (L : Fin 4 → Fin 4 → Fin 4 → (F.quadruple h hS hc).FamilyOn),
      X J L ∧ (∀ i j, i < j → J i j ∈ O) ∧ P₀ (J 0 1) ∧ P₁ (J 0 2) ∧
      MinusTriangle.LevelEnds ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1)
        ((F.quadruple h hS hc).curve 2) F.base (J 0 1) (J 1 2) (J 0 2) (L 0 1 2) ∧
      (∀ y (k : ℤ), DiscLevels.count ((F.quadruple h hS hc).curve 1)
        ((F.quadruple h hS hc).curve 2) F.base (J 1 2) (h.topFirst hS hc) y k = 0) ∧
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
  have hg₀ : 0 < (pairDiagram Δ 1 zero_ne_one d₀ hs₀).genus := Nat.succ_pos t
  have hg₁ : 0 < (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).genus :=
    Nat.succ_pos t
  have := finite_vectorFieldClass hM₀ _ hg₀
  have := finite_vectorFieldClass hM₁ _ hg₁
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) M₀)
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) M₁)
  choose d hd hdu using hd₀
  choose d' hd' hdu' using hd₁'
  have hbot := holdsForGenericPath_finset _
    (SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators _ hg₀ (isAdmissible hM₀ _))
    (fun u => holdsForGenericPath_and _
      (CorrectionTerm.holdsForGenericPath_bottom hM₀ hdeg (pairDiagram Δ 1 zero_ne_one d₀ hs₀) hg₀
        (hd u))
      (hinf _ u hM₀ hg₀)) Finset.univ
  have hbot' := holdsForGenericPath_finset _
    (SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators _ hg₁ (isAdmissible hM₁ _))
    (fun u => holdsForGenericPath_and _
      (CorrectionTerm.holdsForGenericPath_bottom hM₁ hdeg
        (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁) hg₁ (hd' u))
      (hinf _ u hM₁ hg₁)) Finset.univ
  obtain ⟨s', γ₀, hle, honto⟩ := exists_fixedMember hM₀ hM₁ hg₀ hg₁ (d := d s) (d' := d') (n := n)
    hrfin
    (Q := fun t' γ J₀ J₁ => ∃ (J : Fin 4 → Fin 4 → (F.quadruple h hS hc).PathOn)
      (L : Fin 4 → Fin 4 → Fin 4 → (F.quadruple h hS hc).FamilyOn),
      J 0 1 = J₀ ∧ J 0 2 = J₁ ∧ X J L ∧ (∀ i j, i < j → J i j ∈ O) ∧
      MinusTriangle.LevelEnds ((F.quadruple h hS hc).curve 0) ((F.quadruple h hS hc).curve 1)
        ((F.quadruple h hS hc).curve 2) F.base (J 0 1) (J 1 2) (J 0 2) (L 0 1 2) ∧
      (∀ y (k : ℤ), DiscLevels.count ((F.quadruple h hS hc).curve 1)
        ((F.quadruple h hS hc).curve 2) F.base (J 1 2) (h.topFirst hS hc) y k = 0) ∧
      (∃ (x : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).spinGenerators s)
        (y : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).spinGenerators t')
          (m : ℤ),
        selectedLevelCount (range ∘ (F.quadruple h hS hc).curve 0)
          (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2)
          F.base (θ := (h.topFirst hS hc).1)
          (fun x' v' ψ => κ x' (h.topFirst hS hc).1 v' ψ = γ) (L 0 1 2) x.1.1 y.1.1 m ≠ 0) ∧
      ∀ v', levelDifferential
        (fun u v : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).spinGenerators t' =>
            totalCount (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁) (J 0 2) u.1
              v.1) Flavour.infinity.levels v' = 0 →
        ∃ v, levelDifferential (fun u v : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).spinGenerators s =>
            totalCount (pairDiagram Δ 1 zero_ne_one d₀ hs₀) (J 0 1) u.1 v.1)
              Flavour.infinity.levels v = 0 ∧
          levelMap (fun (x : (pairDiagram Δ 1 zero_ne_one d₀ hs₀).spinGenerators s)
              (y : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁).spinGenerators t')
                =>
              selectedLevelCount (range ∘ (F.quadruple h hS hc).curve 0)
                (range ∘ (F.quadruple h hS hc).curve 1) (range ∘ (F.quadruple h hS hc).curve 2)
                F.base (θ := (h.topFirst hS hc).1)
                (fun x' v' ψ => κ x' (h.topFirst hS hc).1 v' ψ = γ) (L 0 1 2) x.1.1 y.1.1)
              Flavour.infinity.levels v - v' ∈
            LinearMap.range (levelDifferential
              (fun u v : (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁
                hs₁).spinGenerators t' =>
            totalCount (pairDiagram Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm d₁ hs₁) (J 0 2) u.1
              v.1) Flavour.infinity.levels))
    fun P P' hP hP' => by
      obtain ⟨J, L, t', γ, hXL, hJO, hp₀, hp₁, hends, hcyc, hle, hrest⟩ :=
        exists_lowMember_of_quadruple H T hadm hM₀ hM₁
          (holdsForGenericPath_imp _ hbot fun J hJ u => hJ.2 u (Finset.mem_univ u))
          (holdsForGenericPath_imp _ hbot' fun J hJ u => hJ.2 u (Finset.mem_univ u))
          hn hcard κ hκ₁ hκ₂ hκ₃ hr s hX hP hP'
      exact ⟨J 0 1, J 0 2, t', γ, hp₀, hp₁, hle, J, L, rfl, rfl, hXL, hJO, hends, hcyc, hrest⟩
  refine ⟨s', γ₀, fun e e' he he' => ?_, fun P P' hP hP' => ?_⟩
  · rw [hdu s e he, hdu' s' e' he']
    exact hle
  obtain ⟨J₀, J₁, hp₀, hp₁, J, L, rfl, rfl, hrest⟩ := honto P P' hP hP'
  exact ⟨J, L, hrest.1, hrest.2.1, hp₀, hp₁, hrest.2.2⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
