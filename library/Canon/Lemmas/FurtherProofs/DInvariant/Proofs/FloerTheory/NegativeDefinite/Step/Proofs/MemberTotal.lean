import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.NegativeDefiniteFilling.StepTotal
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses

/-!
# A member that is onto and low

When the sum of the members of a knot is the first map of an exact triangle of total plus groups
and the number of structures grows by the index of the third group, over each structure some
member is onto on `HF^∞` and lowers the bottom of the tower by no more than its degree and twice
the reduced rank of the third group.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_member_bottom_le`: the member.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.FlavourLevels

open FloerAnalysis.GradedTower FloerAnalysis.IndexAdditivity

open Polynomial (X C)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel {R : Type*} [CommRing R] {G : Type*} [Finite G]
    {c : G → G → ℤ → R} (F : Flavour) (hfin : IsSummable c F.levels)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G F.levels) (levelDifferential c F.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G F.levels (levelMap c F.levels v) =
    levelMap c F.levels (lowerLevel R G F.levels v)
  exact lowerLevel_levelMap F hfin hneg v

/-- The low onto member for sets of generators that are the labels, with gradings of each set and
members of rational degree. -/
private theorem exists_member_bottom_le_of_labels {K : Type*} [Field K] {S S' : Type*} [Fintype S]
    [Fintype S'] {Gen Gen' : Type*} [Finite Gen] [Finite Gen'] {c : Gen → Gen → ℤ → K}
    {c' : Gen' → Gen' → ℤ → K} {σ : Gen → S} {σ' : Gen' → S'} {G : S → Set Gen}
    {G' : S' → Set Gen'} (hG : ∀ a x, x ∈ G a ↔ σ x = a) (hG' : ∀ b y, y ∈ G' b ↔ σ' y = b)
    {M : S → Gen → ℤ} {M' : S' → Gen' → ℤ} {C' : Type*} [AddCommGroup C'] [Module K[X] C']
    [Module K C'] [IsScalarTower K K[X] C'] {φ : Gen → Gen' → ℤ → K}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hσ' : ∀ x y n, c' x y n ≠ 0 → σ' x = σ' y)
    (hφneg : ∀ x y n, n < 0 → φ x y n = 0) (hcomm : convolve φ c' = convolve c φ)
    (H : ∀ a, IsGradedBy (fun x y : G a => c x y) fun x => M a x)
    (H' : ∀ b, IsGradedBy (fun x y : G' b => c' x y) fun y => M' b y)
    {u : levelHomology c Flavour.plus.levels →ₗ[K[X]] levelHomology c' Flavour.plus.levels}
    {v : levelHomology c' Flavour.plus.levels →ₗ[K[X]] C'}
    {w : C' →ₗ[K[X]] levelHomology c Flavour.plus.levels}
    (huv : Function.Exact u v) (hvw : Function.Exact v w) (hwu : Function.Exact w u)
    (hu : ∀ x hx hx', u (cycleClass
        (commute_lowerLevel Flavour.plus (isSummable_hat_plus hc).2 hc) x hx) =
      cycleClass (commute_lowerLevel Flavour.plus (isSummable_hat_plus hc').2 hc')
        (levelMap φ Flavour.plus.levels x) hx')
    (e : ∀ a, Nonempty (levelHomology (fun x y : G a => c x y) Flavour.infinity.levels
      ≃ₗ[K[X]] K[T;T⁻¹]))
    (e' : ∀ b, Nonempty (levelHomology (fun x y : G' b => c' x y) Flavour.infinity.levels
      ≃ₗ[K[X]] K[T;T⁻¹]))
    {Γ : Type*} {ψ : ∀ a b, Γ → G a → G' b → ℤ → K} {r : S → S' → Γ → ℚ} {α d : S → ℚ}
    {α' d' : S' → ℚ} (hψneg : ∀ a b γ x y n, n < 0 → ψ a b γ x y n = 0)
    (hψdeg : ∀ a b γ (x : G a) (y : G' b) n, ψ a b γ x y n ≠ 0 →
      (M' b y + α' b) - (M a x + α a) = r a b γ + 2 * n)
    (hψcomm : ∀ a b γ v, levelDifferential (fun x y : G' b => c' x y) Flavour.infinity.levels
        (levelMap (ψ a b γ) Flavour.infinity.levels v) =
      levelMap (ψ a b γ) Flavour.infinity.levels
        (levelDifferential (fun x y : G a => c x y) Flavour.infinity.levels v))
    (hψfin : ∀ a b x y n, (Function.support fun γ => ψ a b γ x y n).Finite)
    (hψsum : ∀ a b (x : G a) (y : G' b) n, ∑ᶠ γ, ψ a b γ x y n = φ x y n)
    (hd : ∀ a, IsLevelTowerBottom (fun x y : G a => c x y) (fun x => M a x) (α a) (d a))
    (hd' : ∀ b, IsLevelTowerBottom (fun x y : G' b => c' x y) (fun y => M' b y) (α' b) (d' b))
    (hfin : HasFiniteIndex ((LinearMap.lsmul K[X] C' X).restrictScalars K))
    (hsum : (Fintype.card S' : ℤ) =
      Fintype.card S + ((LinearMap.lsmul K[X] C' X).restrictScalars K).index)
    (N : Submodule K C') [FiniteDimensional K (C' ⧸ N)]
    (hdiv : ∀ x ∈ N, ∃ y ∈ N, (X : K[X]) • y = x) (a : S) :
    ∃ b γ, d' b ≤ d a + 2 * Module.finrank K (C' ⧸ N) + r a b γ ∧
      ∀ v', levelDifferential (fun x y : G' b => c' x y) Flavour.infinity.levels v' = 0 →
        ∃ v, levelDifferential (fun x y : G a => c x y) Flavour.infinity.levels v = 0 ∧
          levelMap (ψ a b γ) Flavour.infinity.levels v - v' ∈
            LinearMap.range (levelDifferential (fun x y : G' b => c' x y)
              Flavour.infinity.levels) := by
  obtain rfl : G = fun a => σ ⁻¹' {a} := funext fun a => Set.ext (hG a)
  obtain rfl : G' = fun b => σ' ⁻¹' {b} := funext fun b => Set.ext (hG' b)
  have hM : ∀ a, (fun x : (σ ⁻¹' {a} : Set Gen) => M (σ x.1) x.1) = fun x => M a x.1 :=
    fun a => funext fun x => by rw [show σ x.1 = a from x.2]
  have hM' : ∀ b, (fun y : (σ' ⁻¹' {b} : Set Gen') => M' (σ' y.1) y.1) = fun y => M' b y.1 :=
    fun b => funext fun y => by rw [show σ' y.1 = b from y.2]
  let mA : ∀ a, Module K (levelHomology (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a}))
      Flavour.plus.levels) := fun a => Module.compHom _ (Polynomial.C : K →+* K[X])
  let mB : ∀ b, Module K (levelHomology (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b}))
      Flavour.plus.levels) := fun b => Module.compHom _ (Polynomial.C : K →+* K[X])
  have : ∀ a, IsScalarTower K K[X] (levelHomology (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a}))
      Flavour.plus.levels) := fun a =>
    ⟨fun k p x => by rw [Polynomial.smul_eq_C_mul, mul_smul]; rfl⟩
  have : ∀ b, IsScalarTower K K[X] (levelHomology (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b}))
      Flavour.plus.levels) := fun b =>
    ⟨fun k p x => by rw [Polynomial.smul_eq_C_mul, mul_smul]; rfl⟩
  have hψ : ∀ a b γ, IsTowerMap (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a}))
      (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b})) (fun x => M (σ x.1) x.1)
      (fun y => M' (σ' y.1) y.1) ⌊r a b γ + α a - α' b⌋ (ψ a b γ) := fun a b γ => by
    rw [hM a, hM' b]
    refine ⟨hψneg a b γ, fun x y n hn => ?_, hψcomm a b γ⟩
    have h := hψdeg a b γ x y n hn
    rw [show r a b γ + α a - α' b = ((M' b y.1 - M a x.1 - 2 * n : ℤ) : ℚ) by push_cast; linarith,
      Int.floor_intCast]
    omega
  obtain ⟨b, γ, hle, honto⟩ := exists_member_bottom_le_total
    (σ := σ) (σ' := σ') (M := fun x => M (σ x) x) (M' := fun y => M' (σ' y) y)
    hc hσ hc' hσ' hφneg hcomm (fun a => by rw [hM a]; exact H a)
    (fun b => by rw [hM' b]; exact H' b) huv hvw hwu hu
    (fun a => (e a).some) (fun b => (e' b).some) hψ hψfin hψsum (α := α) (d := d) (α' := α')
    (d' := d') (fun a => by rw [hM a]; exact hd a) (fun b => by rw [hM' b]; exact hd' b)
    hfin hsum N hdiv a
  exact ⟨b, γ, by linarith [Int.floor_le (r a b γ + α a - α' b)], honto⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}

omit [CompactSpace Y] in
/-- The counts of discs vanish at negative multiplicities. -/
theorem levelCount_of_neg (D : AnalyticDiagram o) (J : D.StructurePath) :
    ∀ (x y : D.Generator) (n : ℤ), n < 0 → levelCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J (x : D.SymProduct) (y : D.SymProduct) n = 0 :=
  fun _ _ _ hn => if_pos hn

/-- Joined generators with a non-zero count lie in one class. -/
theorem eq_of_levelCount_ne_zero (D : AnalyticDiagram o) {J : D.StructurePath}
    {x y : D.Generator} {s s' : Manifold.VectorFieldClass (𝓡 3) Y} {n : ℤ}
    (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s')
    (hne : levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (x : D.SymProduct) (y : D.SymProduct) n ≠ 0) : s = s' := by
  obtain ⟨φ⟩ : Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) (y : D.SymProduct)) := by
    simp only [levelCount] at hne
    split_ifs at hne with hn
    · exact absurd rfl hne
    by_contra hno
    exact hne (finsum_eq_zero_of_forall_eq_zero fun φ => absurd ⟨φ⟩ hno)
  exact SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D hx hy φ

/-- **The low onto member.**  Let the coefficients `φ` between two diagrams at given paths give
the first map of an exact triangle of the total plus groups with a module of `X` of index the
difference of the numbers of structures, and be the sums of members that are chain maps of degree
`r`.  Then from every structure some member is onto on `HF^∞` with `d' ≤ d + r + 2 N`, for `N`
the dimension of the module over a divisible part. -/
theorem exists_member_bottom_le (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y')
    [Fintype (Manifold.VectorFieldClass (𝓡 3) Y)] [Fintype (Manifold.VectorFieldClass (𝓡 3) Y')]
    {deg : DegreeFamily} (D : AnalyticDiagram o) (hg : 0 < D.genus) (D' : AnalyticDiagram o')
    (hg' : 0 < D'.genus) [Finite D.Generator] [Finite D'.Generator] {J : D.StructurePath}
    {J' : D'.StructurePath}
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
    {C' : Type*} [AddCommGroup C'] [Module (ZMod 2)[X] C'] [Module (ZMod 2) C']
    [IsScalarTower (ZMod 2) (ZMod 2)[X] C']
    (hfin : HasFiniteIndex ((LinearMap.lsmul (ZMod 2)[X] C' X).restrictScalars (ZMod 2)))
    (hsum : (Fintype.card (Manifold.VectorFieldClass (𝓡 3) Y') : ℤ) =
      Fintype.card (Manifold.VectorFieldClass (𝓡 3) Y) +
        ((LinearMap.lsmul (ZMod 2)[X] C' X).restrictScalars (ZMod 2)).index)
    (N : Submodule (ZMod 2) C') [FiniteDimensional (ZMod 2) (C' ⧸ N)]
    (hdiv : ∀ x ∈ N, ∃ y ∈ N, (X : (ZMod 2)[X]) • y = x)
    {φ : D.Generator → D'.Generator → ℤ → ZMod 2} (hφneg : ∀ x y n, n < 0 → φ x y n = 0)
    (hcomm : convolve φ (fun x y : D'.Generator => levelCount SymmetricProductSpace.mk
        (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J' (x : D'.SymProduct)
        (y : D'.SymProduct)) =
      convolve (fun x y : D.Generator => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J (x : D.SymProduct) (y : D.SymProduct)) φ)
    {u : levelHomology (fun x y : D.Generator => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x : D.SymProduct) (y : D.SymProduct))
        Flavour.plus.levels →ₗ[(ZMod 2)[X]]
      levelHomology (fun x y : D'.Generator => levelCount SymmetricProductSpace.mk
        (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J' (x : D'.SymProduct)
        (y : D'.SymProduct)) Flavour.plus.levels}
    {v : levelHomology (fun x y : D'.Generator => levelCount SymmetricProductSpace.mk
        (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J' (x : D'.SymProduct)
        (y : D'.SymProduct)) Flavour.plus.levels →ₗ[(ZMod 2)[X]] C'}
    {w : C' →ₗ[(ZMod 2)[X]] levelHomology (fun x y : D.Generator => levelCount
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (x : D.SymProduct) (y : D.SymProduct)) Flavour.plus.levels}
    (huv : Function.Exact u v) (hvw : Function.Exact v w) (hwu : Function.Exact w u)
    (hu : ∀ x hx hx', u (cycleClass (commute_lowerLevel Flavour.plus
        (isSummable_hat_plus (levelCount_of_neg D J)).2 (levelCount_of_neg D J)) x hx) =
      cycleClass (commute_lowerLevel Flavour.plus
        (isSummable_hat_plus (levelCount_of_neg D' J')).2 (levelCount_of_neg D' J'))
        (levelMap φ Flavour.plus.levels x) hx')
    {Γ : Type*} {ψ : ∀ t t', Γ → D.spinGenerators t → D'.spinGenerators t' → ℤ → ZMod 2}
    {r : Manifold.VectorFieldClass (𝓡 3) Y → Manifold.VectorFieldClass (𝓡 3) Y' → Γ → ℚ}
    (hψneg : ∀ t t' γ x y n, n < 0 → ψ t t' γ x y n = 0)
    (hψdeg : ∀ t t' γ x y n, ψ t t' γ x y n ≠ 0 →
      deg D' y.1 - deg D x.1 = r t t' γ + 2 * n)
    (hψcomm : ∀ t t' γ v, levelDifferential (fun x y : D'.spinGenerators t' => levelCount
        SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
        (x.1 : D'.SymProduct) (y.1 : D'.SymProduct)) Flavour.infinity.levels
        (levelMap (ψ t t' γ) Flavour.infinity.levels v) =
      levelMap (ψ t t' γ) Flavour.infinity.levels (levelDifferential
        (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
        Flavour.infinity.levels v))
    (hψfin : ∀ t t' x y n, (Function.support fun γ => ψ t t' γ x y n).Finite)
    (hψsum : ∀ t t' (x : D.spinGenerators t) (y : D'.spinGenerators t') n,
      ∑ᶠ γ, ψ t t' γ x y n = φ x.1 y.1 n)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ t' γ, d' t' ≤ d t + 2 * Module.finrank (ZMod 2) (C' ⧸ N) + r t t' γ ∧
      ∀ v', levelDifferential (fun x y : D'.spinGenerators t' => levelCount
          SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
          (x.1 : D'.SymProduct) (y.1 : D'.SymProduct)) Flavour.infinity.levels v' = 0 →
        ∃ v, levelDifferential (fun x y : D.spinGenerators t => levelCount
            SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
            (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels v = 0 ∧
          levelMap (ψ t t' γ) Flavour.infinity.levels v - v' ∈
            LinearMap.range (levelDifferential (fun x y : D'.spinGenerators t' => levelCount
              SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
              (x.1 : D'.SymProduct) (y.1 : D'.SymProduct)) Flavour.infinity.levels) := by
  choose M a hM hb using hd
  choose M' a' hM' hb' using hd'
  choose σ hσ hσu using fun x => SpinClass.existsUnique_mem_spinGenerators D x
  choose σ' hσ' hσu' using fun x => SpinClass.existsUnique_mem_spinGenerators D' x
  exact exists_member_bottom_le_of_labels (σ := σ) (σ' := σ')
    (G := D.spinGenerators) (G' := D'.spinGenerators) (M := M) (M' := M')
    (fun s x => ⟨fun h => (hσu x s h).symm, fun h => h ▸ hσ x⟩)
    (fun s x => ⟨fun h => (hσu' x s h).symm, fun h => h ▸ hσ' x⟩)
    (levelCount_of_neg D J) (fun x y n => eq_of_levelCount_ne_zero D (hσ x) (hσ y))
    (levelCount_of_neg D' J') (fun x y n => eq_of_levelCount_ne_zero D' (hσ' x) (hσ' y))
    hφneg hcomm
    (fun s => GradedTower.isGradedBy_levelCount J (hM s).1
      (RationalGrading.gradingIndeterminacy_eq_zero hY D hg _))
    (fun s => GradedTower.isGradedBy_levelCount J' (hM' s).1
      (RationalGrading.gradingIndeterminacy_eq_zero hY' D' hg' _))
    huv hvw hwu hu he he' (α := a) (α' := a') hψneg
    (fun s s' γ x y n hn => by
      rw [← (hM' s').2 y.1 y.2, ← (hM s).2 x.1 x.2]
      exact hψdeg s s' γ x y n hn)
    hψcomm hψfin hψsum hb hb' hfin hsum N hdiv t

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
