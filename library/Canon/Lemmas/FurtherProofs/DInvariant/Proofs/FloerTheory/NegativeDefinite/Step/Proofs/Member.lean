import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.BlockMap
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Reindex
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.SelectedEnds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.MemberTotal

/-!
# The low onto member of the triangles of a knot

Let two diagrams with analytic data be read in three families of circles on one surface and let
the triangles with a cycle at the second corner be the first coefficients of a triangle of `+`.
Sort the classes of triangles by a function that is invariant under splicing, as the structures of
the trace are, and let a rigid triangle of multiplicity `n` raise the absolute degree by
`r + 2 n`, `r` depending on the value alone.  Then from every `Spin^c` structure some value has
triangles to a structure with `d' ≤ d + r + 2 N` whose map on `HF^∞` is onto.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_selected_member_le`: the low onto
  member. -/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.PolynomialHomology FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.Degeneration
  FloerAnalysis.MinusTriangle FloerAnalysis.BasepointChange FloerAnalysis.Surgery.Plus
  FloerAnalysis.IndexAdditivity

open Polynomial (X C)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

/-- A selection of no triangles is not onto on `HF^∞`. -/
theorem exists_ne_zero_of_onto {G G' : Type*} [Finite G'] {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} {ψ : G → G' → ℤ → ZMod 2}
    (hc' : Commute (lowerLevel (ZMod 2) G' Flavour.infinity.levels)
      (levelDifferential c' Flavour.infinity.levels))
    (e : Nonempty (levelHomology c' Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹]))
    (honto : ∀ v', levelDifferential c' Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential c Flavour.infinity.levels v = 0 ∧
        levelMap ψ Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential c' Flavour.infinity.levels)) :
    ∃ x y n, ψ x y n ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨e⟩ := e
  have hzero : ∀ v, levelMap ψ Flavour.infinity.levels v = 0 := fun v => Finsupp.ext fun q => by
    rw [levelMap_apply (isSummable_of_finite (fun x y => by simp [hno]) _)]
    simp [hno]
  obtain ⟨v', hv', he⟩ := exists_cycleClass_eq hc' (e.symm 1)
  obtain ⟨v, -, hv⟩ := honto v' hv'
  rw [hzero, zero_sub, Submodule.neg_mem_iff] at hv
  refine one_ne_zero (e.symm.injective (a₂ := 0) ?_)
  rw [map_zero, ← he]
  exact (cycleClass_eq_zero hc').2 hv

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}

/-- **The low onto member of the triangles of a knot.**  For two diagrams whose generators and
counts are those of the first and third pair of three families, a cycle at the second pair and a
triangle of `+` whose first coefficients count the triangles with it, from every structure some
value of a splice invariant sorting has a rigid triangle to a structure with `d' ≤ d + r + 2 N`
and is onto on `HF^∞`. -/
theorem exists_selected_member_le (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y')
    [Fintype (Manifold.VectorFieldClass (𝓡 3) Y)] [Fintype (Manifold.VectorFieldClass (𝓡 3) Y')]
    {deg : DegreeFamily} (D : AnalyticDiagram o) (hg : 0 < D.genus) (D' : AnalyticDiagram o')
    (hg' : 0 < D'.genus) {J : D.StructurePath} {J' : D'.StructurePath}
    {d : Manifold.VectorFieldClass (𝓡 3) Y → ℚ} {d' : Manifold.VectorFieldClass (𝓡 3) Y' → ℚ}
    (hd : ∀ t, ∃ (M : D.Generator → ℤ) (a : ℚ), IsLiftedGrading deg D t M a ∧
      IsLevelTowerBottom (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
        (y.1 : D.SymProduct)) (fun x => M x) a (d t))
    (hd' : ∀ t, ∃ (M : D'.Generator → ℤ) (a : ℚ), IsLiftedGrading deg D' t M a ∧
      IsLevelTowerBottom (fun x y : D'.spinGenerators t => levelCount SymmetricProductSpace.mk
        (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J' (x.1 : D'.SymProduct)
        (y.1 : D'.SymProduct)) (fun x => M x) a (d' t))
    (he : ∀ t, Nonempty (levelHomology (fun x y : D.spinGenerators t => levelCount
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]]
      (ZMod 2)[T;T⁻¹]))
    (he' : ∀ t, Nonempty (levelHomology (fun x y : D'.spinGenerators t => levelCount
        SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
        (x.1 : D'.SymProduct) (y.1 : D'.SymProduct)) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]]
      (ZMod 2)[T;T⁻¹]))
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {g : ℕ} {α β γ : Fin g → Circle → S} (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ) {p : S}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S g,
      TangentSpace 𝓘(ℝ, Fin g → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin g → ℂ) x}
    {K : ℂ → ∀ x : SymmetricProductSpace S g,
      TangentSpace 𝓘(ℝ, Fin g → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin g → ℂ) x}
    (h : LevelEnds α β γ p Jab Jbc Jac K) [Finite (Gen β γ)]
    {θ : Gen β γ} (hθ : ∀ y (k : ℤ), DiscLevels.count β γ p Jbc θ y k = 0)
    {GC : Type} [Finite GC] {cC : GC → GC → ℤ → ZMod 2} (E : D.Generator ≃ Gen α β)
    (E' : D'.Generator ≃ Gen α γ)
    (hE : ∀ (x y : D.Generator) n, levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint J (x : D.SymProduct) (y : D.SymProduct) n =
        DiscLevels.count α β p Jab (E x) (E y) n)
    (hE' : ∀ (x y : D'.Generator) n, levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper)
      D'.basepoint J' (x : D'.SymProduct) (y : D'.SymProduct) n =
        DiscLevels.count α γ p Jac (E' x) (E' y) n)
    {f₂ : Gen α γ → GC → ℤ → ZMod 2} {H : Gen α β → GC → ℤ → ZMod 2}
    {e : Gen α β ⊕ GC ≃ Gen α γ} {lt : Gen α β ⊕ GC → Gen α β ⊕ GC → Prop} [IsStrictOrder _ lt]
    (T : OrderedData (DiscLevels.count α β p Jab) (DiscLevels.count α γ p Jac) cC
      (fun x v => triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K x.1 θ.1 v.1)
      f₂ H e lt)
    {C' : Type*} [AddCommGroup C'] [Module (ZMod 2)[X] C'] [Module (ZMod 2) C']
    [IsScalarTower (ZMod 2) (ZMod 2)[X] C']
    (η : levelHomology cC Flavour.plus.levels ≃ₗ[(ZMod 2)[X]] C')
    (hfin : HasFiniteIndex ((LinearMap.lsmul (ZMod 2)[X] C' X).restrictScalars (ZMod 2)))
    (hsum : (Fintype.card (Manifold.VectorFieldClass (𝓡 3) Y') : ℤ) =
      Fintype.card (Manifold.VectorFieldClass (𝓡 3) Y) +
        ((LinearMap.lsmul (ZMod 2)[X] C' X).restrictScalars (ZMod 2)).index)
    (N : Submodule (ZMod 2) C') [FiniteDimensional (ZMod 2) (C' ⧸ N)]
    (hdiv : ∀ x ∈ N, ∃ y ∈ N, (X : (ZMod 2)[X]) • y = x)
    {Γ : Type*}
    (κ : ∀ x y v : SymmetricProductSpace S g,
      TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v → Γ)
    (hκ₁ : ∀ (x x' : Gen α β) (y : Gen β γ) (v : Gen α γ)
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 x'.1)
      (ψ : TriangleClass _ _ _ x'.1 y.1 v.1), κ _ _ _ (spliceFirst φ ψ) = κ _ _ _ ψ)
    (hκ₂ : ∀ (x : Gen α β) (y y' : Gen β γ) (v : Gen α γ)
      (φ : WhitneyClass (torus (range ∘ β)) (torus (range ∘ γ)) y.1 y'.1)
      (ψ : TriangleClass _ _ _ x.1 y'.1 v.1), κ _ _ _ (spliceSecond φ ψ) = κ _ _ _ ψ)
    (hκ₃ : ∀ (x : Gen α β) (y : Gen β γ) (v' v : Gen α γ)
      (ψ : TriangleClass _ _ _ x.1 y.1 v'.1)
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) v'.1 v.1),
      κ _ _ _ (spliceThird ψ φ) = κ _ _ _ ψ)
    {r : Manifold.VectorFieldClass (𝓡 3) Y → Manifold.VectorFieldClass (𝓡 3) Y' → Γ → ℚ}
    (hr : ∀ t t' γ₀, ∀ x ∈ D.spinGenerators t, ∀ y ∈ D'.spinGenerators t', ∀ n : ℤ,
      selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p (θ := θ.1)
          (fun x' v' ψ => κ x' θ.1 v' ψ = γ₀) K (E x).1 (E' y).1 n ≠ 0 →
        deg D' y - deg D x = r t t' γ₀ + 2 * n)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ t' γ₀, d' t' ≤ d t + 2 * Module.finrank (ZMod 2) (C' ⧸ N) + r t t' γ₀ ∧
      (∃ (x : D.spinGenerators t) (y : D'.spinGenerators t') (n : ℤ),
        selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p (θ := θ.1)
          (fun x' v' ψ => κ x' θ.1 v' ψ = γ₀) K (E x.1).1 (E' y.1).1 n ≠ 0) ∧
      ∀ v', levelDifferential (fun x y : D'.spinGenerators t' => levelCount
          SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
          (x.1 : D'.SymProduct) (y.1 : D'.SymProduct)) Flavour.infinity.levels v' = 0 →
        ∃ v, levelDifferential (fun x y : D.spinGenerators t => levelCount
            SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
            (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels v = 0 ∧
          levelMap (fun (x : D.spinGenerators t) (y : D'.spinGenerators t') =>
              selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p (θ := θ.1)
                (fun x' v' ψ => κ x' θ.1 v' ψ = γ₀) K (E x.1).1 (E' y.1).1)
              Flavour.infinity.levels v - v' ∈
            LinearMap.range (levelDifferential (fun x y : D'.spinGenerators t' => levelCount
              SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
              (x.1 : D'.SymProduct) (y.1 : D'.SymProduct)) Flavour.infinity.levels) := by
  classical
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  have : Finite (Gen α β) := Finite.of_equiv _ E
  have : Finite (Gen α γ) := Finite.of_equiv _ E'
  set lt' := fun u v : D.Generator ⊕ GC => lt (Sum.map E id u) (Sum.map E id v) with hlt'
  have : IsStrictOrder _ lt' :=
    { irrefl := fun u => irrefl (r := lt) _
      trans := fun u v w => trans_of lt }
  have T₁ := orderedData_comp_equiv T E E'
  have hcA : (fun (x y : D.Generator) n => DiscLevels.count α β p Jab (E x) (E y) n) =
      fun (x y : D.Generator) n => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J (x : D.SymProduct) (y : D.SymProduct) n :=
    funext fun x => funext fun y => funext fun n => (hE x y n).symm
  have hcB : (fun (x y : D'.Generator) n => DiscLevels.count α γ p Jac (E' x) (E' y) n) =
      fun (x y : D'.Generator) n => levelCount SymmetricProductSpace.mk (range ∘ D'.lower)
        (range ∘ D'.upper) D'.basepoint J' (x : D'.SymProduct) (y : D'.SymProduct) n :=
    funext fun x => funext fun y => funext fun n => (hE' x y n).symm
  rw [hcA, hcB] at T₁
  obtain ⟨u, v, w, huv, hvw, hwu, hu⟩ := T₁.exists_exact_triangle_apply
  have huv' : Function.Exact u (η.toLinearMap ∘ₗ v) := fun b => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, huv b]
  have hvw' : Function.Exact (η.toLinearMap ∘ₗ v) (w ∘ₗ η.symm.toLinearMap) := fun c => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hvw (η.symm c)]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, by simp [hb]⟩, fun ⟨b, hb⟩ => ⟨b, by simp [← hb]⟩⟩
  have hwu' : Function.Exact (w ∘ₗ η.symm.toLinearMap) u := fun a => (hwu a).trans
    ⟨fun ⟨c, hc⟩ => ⟨η c, by simp [hc]⟩, fun ⟨c, hc⟩ => ⟨η.symm c, hc⟩⟩
  let ψ := fun (γ₀ : Γ) (x : D.Generator) (y : D'.Generator) =>
    selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p (θ := θ.1)
      (fun x' v' ψ => κ x' θ.1 v' ψ = γ₀) K (E x).1 (E' y).1
  have hψneg : ∀ γ₀ x y n, n < 0 → ψ γ₀ x y n = 0 := fun γ₀ x y n hn =>
    selectedLevelCount_eq_zero_of_neg hα hβ hγ hαβ hβγ hαγ h
      (fun x y v ψ => κ x y v ψ = γ₀) (E x) θ (E' y) hn
  have hψfin : ∀ s s' γ₀, ∀ x ∈ D.spinGenerators s, ∀ y ∈ D'.spinGenerators s',
      {n | ψ γ₀ x y n ≠ 0}.Finite := fun s s' γ₀ x hx y hy =>
    Set.Subsingleton.finite fun n hn m hm => by
      have e₁ := hr s s' γ₀ x hx y hy n hn
      have e₂ := hr s s' γ₀ x hx y hy m hm
      exact_mod_cast (by linarith : (n : ℚ) = m)
  choose σ hσ hσu using fun x => SpinClass.existsUnique_mem_spinGenerators D x
  choose σ' hσ' hσu' using fun x => SpinClass.existsUnique_mem_spinGenerators D' x
  have hcfin : ∀ s, ∀ x ∈ D.spinGenerators s, ∀ y ∈ D.spinGenerators s,
      {n | levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (x : D.SymProduct) (y : D.SymProduct) n ≠ 0}.Finite := fun s x hx y hy => by
    obtain ⟨M, a, hM, -⟩ := hd s
    exact (GradedTower.isGradedBy_levelCount J hM.1
      (RationalGrading.gradingIndeterminacy_eq_zero hY D hg _)).finite ⟨x, hx⟩ ⟨y, hy⟩
  have hc'fin : ∀ s, ∀ x ∈ D'.spinGenerators s, ∀ y ∈ D'.spinGenerators s,
      {n | levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint
        J' (x : D'.SymProduct) (y : D'.SymProduct) n ≠ 0}.Finite := fun s x hx y hy => by
    obtain ⟨M, a, hM, -⟩ := hd' s
    exact (GradedTower.isGradedBy_levelCount J' hM.1
      (RationalGrading.gradingIndeterminacy_eq_zero hY' D' hg' _)).finite ⟨x, hx⟩ ⟨y, hy⟩
  have hψcomm : ∀ γ₀, convolve (fun x y : D.Generator => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x : D.SymProduct) (y : D.SymProduct))
          (ψ γ₀) =
      convolve (ψ γ₀) (fun x y : D'.Generator => levelCount SymmetricProductSpace.mk
        (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J' (x : D'.SymProduct)
        (y : D'.SymProduct)) := fun γ₀ => by
    have e₁ := convolve_selectedLevelCount_comm hα hβ hγ hαβ hβγ hαγ h
      (fun x y v ψ => κ x y v ψ = γ₀)
      (fun x x' y v φ ψ' => iff_of_eq (congrArg (· = γ₀) (hκ₁ x x' y v φ ψ')))
      (fun x y y' v φ ψ' => iff_of_eq (congrArg (· = γ₀) (hκ₂ x y y' v φ ψ')))
      (fun x y v' v ψ' φ => iff_of_eq (congrArg (· = γ₀) (hκ₃ x y v' v ψ' φ))) θ hθ
    rw [← hcA, ← hcB]
    exact (convolve_comp_equiv _ _ E E E').trans
      ((congrArg (fun k (x : D.Generator) (y : D'.Generator) => k (E x) (E' y)) e₁).trans
        (convolve_comp_equiv _ _ E E' E').symm)
  obtain ⟨t', γ₀, hle, honto⟩ := exists_member_bottom_le hY hY' D hg D' hg' hd hd' he he'
    (C' := C') hfin hsum N hdiv
    (φ := fun x y => triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K (E x).1 θ.1
      (E' y).1)
    (fun x y n hn => h.triangleLevelCount_eq_zero_of_neg (E x) θ (E' y) n hn) T₁.f_comm.symm
    huv' hvw' hwu' hu (ψ := fun s s' γ₀ x y => ψ γ₀ x.1 y.1) (r := r)
    (fun s s' γ₀ x y => hψneg γ₀ x.1 y.1)
    (fun s s' γ₀ x y n hn => hr s s' γ₀ x.1 x.2 y.1 y.2 n hn)
    (fun s s' γ₀ v => levelMap_infinity_block_comm (levelCount_of_neg D J)
      (levelCount_of_neg D' J') (hψneg γ₀)
      (fun x y n hn hx => eq_of_levelCount_ne_zero D hx (hσ y) hn ▸ hσ y)
      (fun x y n hn hy => eq_of_levelCount_ne_zero D' (hσ' x) hy hn ▸ hσ' x)
      (hcfin s) (hc'fin s') (hψfin s s' γ₀) (hψcomm γ₀) v)
    (fun s s' x y n => (finsum_selectedLevelCount hα hβ hγ hαβ hβγ hαγ h κ (E x.1) θ (E' y.1)
      n).1)
    (fun s s' x y n => (finsum_selectedLevelCount hα hβ hγ hαβ hβγ hαγ h κ (E x.1) θ (E' y.1)
      n).2)
    t
  obtain ⟨M, a, hM, -⟩ := hd' t'
  have hne := exists_ne_zero_of_onto
    ((GradedTower.isGradedBy_levelCount J' hM.1
      (RationalGrading.gradingIndeterminacy_eq_zero hY' D' hg' _)).commute Flavour.infinity)
    (he' t') honto
  exact ⟨t', γ₀, hle, hne, honto⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
