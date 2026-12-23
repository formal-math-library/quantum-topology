/-
Closed points of the charts of the lattice ambient in any frames.
-/
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts

/-!
# Closed points of frame charts

The closed points of the chart of the columns `J` in frames `g` are the points `x` of the affine
space; the point of a loop is `x` exactly when its windows are the row spans of `M * g`, `M` the
matrices of `x`, and it lies in the basic open of a coordinate exactly when that is non-zero at `x`.

## Main results

* `AlgebraicGeometry.mem_basicOpen_chartSections_iff`: basic opens on a chart.
* `MatrixRealisation.loopClosedPoint_eq_frameChart_iff`: the criterion for the points of loops.
* `MatrixRealisation.exists_eq_frameChart_pointToPoint`: the closed points of a chart.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial DerivedGeometry
open scoped Matrix

universe u

namespace AlgebraicGeometry

/-- On a chart the basic open of a function consists of the primes not containing it. -/
theorem mem_basicOpen_chartSections_iff {X : Scheme.{u}} {P : CommRingCat.{u}} (c : Spec P ⟶ X)
    [IsOpenImmersion c] (a : P) (z : Spec P) :
    c z ∈ X.basicOpen ((chartSections c).hom a) ↔ a ∉ z.asIdeal := by
  have h := Scheme.basicOpen_appLE c (Y := X) ⊤ c.opensRange (le_preimage_opensRange c)
    ((chartSections c).hom a)
  rw [show c.appLE c.opensRange ⊤ (le_preimage_opensRange c) ((chartSections c).hom a) =
    (Scheme.ΓSpecIso P).inv a from
      congrArg (fun f => f.hom a) (chartSections_appLE c), basicOpen_eq_of_affine'] at h
  simp only [top_inf_eq] at h
  rw [← Scheme.Hom.mem_preimage, ← h]
  simp only [Iso.inv_hom_id_apply]
  exact PrimeSpectrum.mem_basicOpen a z

end AlgebraicGeometry

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] sectionsAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N : ℕ} {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
  (hJ : ∀ j, Function.Injective (J j))
  (g : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) k)

/-- A frame of the windows gives the point of a loop, and conversely. -/
theorem loopPoint_left_eq_ambientPoint_iff {M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) k}
    {J' : ∀ j, Fin (d j) → ρ.Slots j N} (h : ∀ j, IsUnit ((M j).submatrix id (J' j)).det)
    (x : LoopGroup k H k) :
    (ρ.loopPoint N x).left = ρ.ambientPoint N M J' h ↔
      ∀ j, ρ.window N x j = Submodule.span k (Set.range (M j).row) := by
  constructor
  · intro he j
    obtain ⟨d₁, J₁, hJ₁, x₁, hx₁⟩ := ρ.exists_pointMatrix x N
    rw [ρ.loopPoint_left_eq_ambientPoint hJ₁ x₁ hx₁] at he
    have hj := congrArg (· ≫ ρ.ambientFactor N k j) he
    simp only [ambientPoint_factor] at hj
    have hd : d₁ j = d j :=
      latticeFactorι_eq k (ρ.Slots j N)
        (z := (Grassmannian.chartPoint (k := k) (ρ.pointMatrix J₁ x₁ j) (J₁ j)
          (ρ.isUnit_det_pointMatrix hJ₁ x₁ j)).base (IsLocalRing.closedPoint k))
        (z' := (Grassmannian.chartPoint (k := k) (M j) (J' j) (h j)).base
          (IsLocalRing.closedPoint k))
        (congrArg (fun f => f.base (IsLocalRing.closedPoint k)) hj)
    rw [hx₁ j]
    revert hj
    generalize ρ.isUnit_det_pointMatrix hJ₁ x₁ j = u'
    generalize ρ.pointMatrix J₁ x₁ j = M' at u' ⊢
    generalize J₁ j = C' at u' ⊢
    revert u' M' C'
    generalize d₁ j = e at hd ⊢
    subst hd
    exact fun M' C' u' hj => Grassmannian.span_row_eq_of_chartPoint_eq
      ((cancel_mono (latticeFactorι k (ρ.Slots j N) _)).1 hj)
  · intro he
    refine ρ.ambient_hom_ext N ?_ fun j => ?_
    · rw [ambientPoint_hom]
      exact Over.w (ρ.loopPoint N x)
    · rw [loopPoint_left_factor, ambientPoint_factor]
      exact subspacePoint_left_eq _ _ _ (he j)

include hJ in
/-- The rows of `M * g` are independent, so some maximal minor is non-zero. -/
theorem exists_minor_pointMatrix_mul (y : Grassmannian.ProductVariables J → k) :
    ∃ J' : ∀ j, Fin (d j) → ρ.Slots j N, ∀ j, IsUnit ((ρ.pointMatrix J y j *
      (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)).submatrix id (J' j)).det := by
  suffices h : ∀ j, LinearIndependent k (ρ.pointMatrix J y j *
      (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)).row by
    choose J' hJ' using fun j => Grassmannian.exists_minor_isUnit (h j)
    exact ⟨J', hJ'⟩
  refine fun j => Fintype.linearIndependent_iff.2 fun c hc a => ?_
  have h0 : (c ᵥ* ρ.pointMatrix J y j) ᵥ* (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) k) = 0 := by
    rw [Matrix.vecMul_vecMul]
    funext q
    simpa [Matrix.vecMul, dotProduct, Matrix.row] using congrFun hc q
  have h1 := congrArg (fun v => v ᵥ* (↑(g j)⁻¹ : Matrix (ρ.Slots j N) (ρ.Slots j N) k)) h0
  rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
  have h2 := congrFun h1 (J j a)
  have hone := fun b => congrFun (congrFun (ρ.pointMatrix_submatrix hJ y j) b) a
  simp only [Matrix.submatrix_apply, id] at hone
  simpa [Matrix.vecMul, dotProduct, hone, Matrix.one_apply] using h2

/-- The rational point `y` of a chart is that of the rows of `M * g`. -/
theorem map_aeval_frameChart (y : Grassmannian.ProductVariables J → k)
    {J' : ∀ j, Fin (d j) → ρ.Slots j N}
    (h : ∀ j, IsUnit ((ρ.pointMatrix J y j *
      (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)).submatrix id (J' j)).det) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) y).toRingHom) ≫
        ρ.frameChart N k hJ g =
      ρ.ambientPoint N (fun j => ρ.pointMatrix J y j *
        (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)) J' h := by
  have hmap : ∀ j, ((g j : Matrix (ρ.Slots j N) (ρ.Slots j N) k).map
      (algebraMap k k)).map (algebraMap k k) = g j := fun j => Matrix.ext fun _ _ => rfl
  rw [frameChart, ← Category.assoc, ρ.map_aeval_standardChart hJ, frameMap,
    ρ.ambientPoint_ambientMap N (RingHom.id k) _ _ (RingHom.comp_id _) _ _ J' _
      fun j => by rw [hmap]; exact h j]
  simp only [hmap]

include hJ in
/-- **The point of a loop in a chart.** -/
theorem loopClosedPoint_eq_frameChart_iff (x : LoopGroup k H k)
    (y : Grassmannian.ProductVariables J → k) :
    ρ.loopClosedPoint N x = ρ.frameChart N k hJ g (MvPolynomial.pointToPoint y) ↔
      ∀ j, ρ.window N x j = Submodule.span k (Set.range
        (ρ.pointMatrix J y j * (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)).row) := by
  have hval : ∀ y' : Grassmannian.ProductVariables J → k, (∀ j, ρ.window N x j =
      Submodule.span k (Set.range
        (ρ.pointMatrix J y' j * (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)).row)) →
      ρ.loopClosedPoint N x = ρ.frameChart N k hJ g (MvPolynomial.pointToPoint y') := by
    intro y' h'
    obtain ⟨J', hJ'⟩ := ρ.exists_minor_pointMatrix_mul hJ g y'
    rw [loopClosedPoint, (ρ.loopPoint_left_eq_ambientPoint_iff hJ' x).2 h',
      ← ρ.map_aeval_frameChart hJ g y' hJ', ← aeval_closedPoint]
    rfl
  refine ⟨fun h => ?_, hval y⟩
  have hrange : Set.range (ρ.loopPoint N x).left ⊆ Set.range (ρ.frameChart N k hJ g) := by
    rintro _ ⟨z, rfl⟩
    obtain rfl : z = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
    exact ⟨_, h.symm⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective
    (IsOpenImmersion.lift (ρ.frameChart N k hJ g) (ρ.loopPoint N x).left hrange)
  have hfac : Spec.map φ ≫ ρ.frameChart N k hJ g = (ρ.loopPoint N x).left := by
    rw [hφ, IsOpenImmersion.lift_fac]
  have hw := congrArg (· ≫ (ρ.latticeAmbient N k).hom) hfac
  simp only [Category.assoc, frameChart_hom] at hw
  rw [← Spec.map_comp, show (ρ.loopPoint N x).left ≫ (ρ.latticeAmbient N k).hom = _ from
    Over.w (ρ.loopPoint N x)] at hw
  have hc := Spec.map_injective hw
  let φ' : MvPolynomial (Grassmannian.ProductVariables J) k →ₐ[k] k :=
    { φ.hom with commutes' := fun c => RingHom.congr_fun (congrArg CommRingCat.Hom.hom hc) c }
  have hφ' : φ = CommRingCat.ofHom (MvPolynomial.aeval (R := k) fun p => φ' (X p)).toRingHom := by
    refine Eq.trans ?_ (congrArg (fun f : MvPolynomial _ k →ₐ[k] k =>
      CommRingCat.ofHom f.toRingHom) (MvPolynomial.aeval_unique φ'))
    rfl
  obtain ⟨J', hJ'⟩ := ρ.exists_minor_pointMatrix_mul hJ g fun p => φ' (X p)
  rw [hφ', ρ.map_aeval_frameChart hJ g _ hJ'] at hfac
  have hwin := (ρ.loopPoint_left_eq_ambientPoint_iff hJ' x).1 hfac.symm
  have h3 := MvPolynomial.pointToPoint_injective
    ((ρ.frameChart N k hJ g).isOpenEmbedding.injective (h.symm.trans (hval _ hwin)))
  rw [h3]
  exact hwin

/-- The closed points of a chart are the points of affine space. -/
theorem exists_eq_frameChart_pointToPoint [IsAlgClosed k] {z : (ρ.latticeAmbient N k).left}
    (hz : IsClosed ({z} : Set (ρ.latticeAmbient N k).left))
    (hmem : z ∈ (ρ.frameChart N k hJ g).opensRange) :
    ∃ y : Grassmannian.ProductVariables J → k,
      z = ρ.frameChart N k hJ g (MvPolynomial.pointToPoint y) := by
  obtain ⟨w, rfl⟩ := hmem
  have hw := hz.preimage (ρ.frameChart N k hJ g).continuous
  rw [← Set.image_singleton, Set.preimage_image_eq _
    (ρ.frameChart N k hJ g).isOpenEmbedding.injective] at hw
  obtain ⟨y, hy⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal w).1 hw)
  exact ⟨y, congrArg _ (PrimeSpectrum.ext hy)⟩

/-- The basic open of a coordinate meets the points of a chart where it is non-zero. -/
theorem frameChart_pointToPoint_mem_basicOpen_iff (y : Grassmannian.ProductVariables J → k)
    (i : Grassmannian.ProductVariables J) :
    ρ.frameChart N k hJ g (MvPolynomial.pointToPoint y) ∈
      (ρ.latticeAmbient N k).left.basicOpen
        (ρ.frameChartEquiv N k hJ g (MvPolynomial.X i)) ↔ y i ≠ 0 := by
  refine (mem_basicOpen_chartSections_iff (ρ.frameChart N k hJ g) (MvPolynomial.X i)
    (MvPolynomial.pointToPoint y)).trans ?_
  change ¬MvPolynomial.X i ∈ MvPolynomial.vanishingIdeal k {y} ↔ _
  simp [MvPolynomial.mem_vanishingIdeal_iff]

end LanglandsStatement.MatrixRealisation

end
