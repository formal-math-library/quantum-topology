/-
Chart points of the de Rham prestack of the line.
-/
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerModel
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.Leibniz
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.PuncturedPointTower

/-!
# The coordinate rings of the charts among the points of the de Rham prestack

A *chart point* of a class of points of the de Rham prestack of the line is a point from which
the maps to each member are given by the elements near its coordinate. The polynomials are one
for the points of finite type, the Laurent polynomials for those with invertible coordinate. Its
algebra has a derivation taking the coordinate to one, and two maps out of it differ by the
Taylor series of that derivation in the difference of the images of the coordinate. We also
record the algebras `R ⊗ z.alg` of a family over these points.

## Main definitions

* `DerivedGeometry.DeRhamLine.LinePoint.IsChartPoint`
* `DerivedGeometry.DeRhamLine.LinePoint.values`

## Main results

* `DerivedGeometry.DeRhamLine.LinePoint.IsChartPoint.exists_derivation`
* `DerivedGeometry.DeRhamLine.LinePoint.IsChartPoint.eq_taylor`
-/

noncomputable section

open CategoryTheory Polynomial
open scoped TensorProduct LaurentPolynomial

namespace DerivedGeometry.DeRhamLine.LinePoint

universe u

variable {k : Type u} [CommRing k]

/-- The algebras `R ⊗ z.alg` of a family over the points. -/
def values (R : Type u) [CommRing R] [Algebra k R] : LinePoint k ⥤ CommAlgCat.{u} k where
  obj z := CommAlgCat.of k (R ⊗[k] z.alg)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f.toAlgHom)
  map_id _ := CommAlgCat.hom_ext Algebra.TensorProduct.map_id
  map_comp _ _ := CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)

/-- The map of values along a map of points. -/
abbrev valuesMap (R : Type u) [CommRing R] [Algebra k R] {z w : LinePoint k} (f : z ⟶ w) :
    R ⊗[k] z.alg →ₐ[k] R ⊗[k] w.alg :=
  Algebra.TensorProduct.map (AlgHom.id k R) f.toAlgHom

/-- The points of finite type with invertible coordinate. -/
abbrev puncturedFinitePoints : ObjectProperty (LinePoint k) :=
  fun z ↦ Algebra.FiniteType k z.alg ∧ IsUnit z.pt

/-- A point among `E` whose maps to the members of `E` are the elements near the coordinate. -/
structure IsChartPoint (E : ObjectProperty (LinePoint k)) (τ : LinePoint k) : Prop where
  /-- It is a member. -/
  mem : E τ
  /-- The members are closed under thickenings. -/
  thickening_mem : ∀ {z : LinePoint k}, E z → ∀ m, E (z.thickening m)
  /-- A map out of it is determined by the image of the coordinate. -/
  hom_ext : ∀ {w : LinePoint k} {f g : τ ⟶ w}, f.toAlgHom τ.pt = g.toAlgHom τ.pt → f = g
  /-- Every element near the coordinate of a member is such an image. -/
  exists_hom : ∀ {w : LinePoint k}, E w → ∀ b : w.alg, IsNilpotent (b - w.pt) →
    ∃ f : τ ⟶ w, f.toAlgHom τ.pt = b

/-- A map of points moves the element by a nilpotent. -/
theorem isNilpotent_pt {z w : LinePoint k} (f : z ⟶ w) :
    IsNilpotent (f.toAlgHom z.pt - w.pt) := by
  have h := f.isNilpotent
  rwa [coord_alg, coord_alg] at h

/-- The element of a thickening. -/
theorem pt_thickening (z : LinePoint k) (m : ℕ) :
    (z.thickening m).pt =
      algebraMap z.alg (Thickening k z.alg m) z.pt + Thickening.eps k z.alg m := by
  rw [← coord_alg z]
  rfl

section Field

variable {k : Type u} [Field k]

/-- The polynomial ring is a chart point of the points of finite type. -/
theorem isChartPoint_taut : IsChartPoint (finitePoints k) (taut k) where
  mem := inferInstanceAs (Algebra.FiniteType k k[X])
  thickening_mem {z} hz m := (finiteType_thickening (k := k) (A := z.alg) m :)
  hom_ext h := taut_hom_ext h
  exists_hom {w} _ b hb := ⟨ofTaut w b (by rwa [coord_alg]), ofTaut_X _ _ _⟩

/-- The Laurent polynomials are a chart point of the points of finite type with invertible
coordinate. -/
theorem isChartPoint_puncturedTaut : IsChartPoint puncturedFinitePoints (puncturedTaut k) where
  mem := ⟨inferInstanceAs (Algebra.FiniteType k k[T;T⁻¹]),
    (LaurentPolynomial.isUnit_T 1 : _)⟩
  thickening_mem {z} hz m :=
    ⟨have := hz.1; (finiteType_thickening (k := k) (A := z.alg) m :),
      isUnit_pt_of_hom (toThickening z m) hz.2⟩
  hom_ext {w f g} h := punctured_hom_ext <| taut_hom_ext <| by
    have hX : (tautToPunctured k).toAlgHom (X : k[X]) = (puncturedTaut k).pt := by
      rw [tautToPunctured, ofTaut_X, coord_alg]
    exact (congrArg f.toAlgHom hX).trans (h.trans (congrArg g.toAlgHom hX).symm)
  exists_hom {w} hw b hb := ⟨extendPunctured (ofTaut w b (by rwa [coord_alg])) hw.2, by
    have := congrArg (fun f : taut k ⟶ w ↦ f.toAlgHom (X : k[X]))
      (tautToPunctured_extend (ofTaut w b (by rwa [coord_alg])) hw.2)
    have hX : (tautToPunctured k).toAlgHom (X : k[X]) = (puncturedTaut k).pt := by
      rw [tautToPunctured, ofTaut_X, coord_alg]
    exact (congrArg (extendPunctured (ofTaut w b (by rwa [coord_alg])) hw.2).toAlgHom hX).symm.trans
      (this.trans (ofTaut_X _ _ _))⟩

end Field

namespace IsChartPoint

variable {E : ObjectProperty (LinePoint k)} {τ : LinePoint k}

/-- The algebra of a chart point has a derivation taking the coordinate to one. -/
theorem exists_derivation (hτ : IsChartPoint E τ) :
    ∃ D : Derivation k τ.alg τ.alg, D τ.pt = 1 := by
  let w := τ.thickening 2
  let ε := Thickening.eps k τ.alg 2
  obtain ⟨f, hf⟩ := hτ.exists_hom (hτ.thickening_mem hτ.mem 2) w.pt
    (by rw [sub_self]; exact .zero)
  let φ : τ.alg →ₐ[k] Thickening k τ.alg 2 := f.toAlgHom
  -- the projection to the point
  obtain ⟨q, ⟨hqi, hqc⟩, -⟩ := Thickening.existsUnique_lift (m := 2) (AlgHom.id k τ.alg)
    (coord k τ.alg) (by rw [AlgHom.id_apply, sub_self, zero_pow two_ne_zero])
  let q' : w ⟶ τ := ⟨q, by
    have h0 : q (coord k (Thickening k τ.alg 2)) - coord k τ.alg = 0 := sub_eq_zero.2 hqc
    exact h0.symm ▸ IsNilpotent.zero⟩
  have hq : ∀ b, q (φ b) = b := fun b ↦ by
    have hid : f ≫ q' = 𝟙 τ := hτ.hom_ext (by
      show q (f.toAlgHom τ.pt) = τ.pt
      exact (congrArg q hf).trans ((congrArg q (coord_alg w).symm).trans (hqc.trans (coord_alg τ))))
    exact AlgHom.congr_fun (congrArg Hom.toAlgHom hid) b
  have hqε : q ε = 0 := by
    have := hqc
    rw [Thickening.coord_eq, map_add, show q (algebraMap _ _ (coord k τ.alg)) = coord k τ.alg from
      AlgHom.congr_fun hqi _] at this
    exact add_eq_left.1 this
  let c (i : ℕ) := Thickening.coeff k τ.alg 2 i
  have hexp : ∀ x : Thickening k τ.alg 2, x =
      algebraMap τ.alg _ (q x) + algebraMap τ.alg _ (c 1 x) * ε := fun x ↦ by
    have hx : algebraMap τ.alg _ (c 0 x) + algebraMap τ.alg _ (c 1 x) * ε = x := by
      simpa [Finset.sum_range_succ] using Thickening.sum_coeff (k := k) x
    have h0 : q x = c 0 x := by
      conv_lhs => rw [← hx]
      rw [map_add, map_mul, hqε, mul_zero, add_zero]
      exact AlgHom.congr_fun hqi _
    rw [h0, hx]
  have hc1 : ∀ a b : τ.alg, c 1 (algebraMap τ.alg _ a + algebraMap τ.alg _ b * ε) = b :=
    fun a b ↦ by
      have e0 : c 1 (ε ^ 0) = 0 := (Thickening.coeff_eps_pow one_lt_two 0).trans (if_neg (by omega))
      have e1 : c 1 (ε ^ 1) = 1 := (Thickening.coeff_eps_pow one_lt_two 1).trans (if_pos rfl)
      rw [pow_zero] at e0
      rw [pow_one] at e1
      rw [map_add, ← Algebra.smul_def b ε, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
        e0, e1]
      simp
  let L : τ.alg →ₗ[k] τ.alg := (c 1).restrictScalars k ∘ₗ φ.toLinearMap
  refine ⟨Derivation.mk' L fun a b ↦ ?_, ?_⟩
  · show c 1 (φ (a * b)) = a • c 1 (φ b) + b • c 1 (φ a)
    have hab : φ (a * b) = algebraMap τ.alg _ (a * b) +
        algebraMap τ.alg _ (a • c 1 (φ b) + b • c 1 (φ a)) * ε := by
      have hε : ε ^ 2 = 0 := Thickening.eps_pow
      conv_lhs => rw [map_mul, hexp (φ a), hexp (φ b), hq, hq]
      simp only [map_mul, map_add, smul_eq_mul]
      linear_combination
        algebraMap τ.alg (Thickening k τ.alg 2) (c 1 (φ a)) *
          algebraMap τ.alg (Thickening k τ.alg 2) (c 1 (φ b)) * hε
    rw [hab, hc1]
  · show c 1 (φ τ.pt) = 1
    have : φ τ.pt = algebraMap τ.alg _ τ.pt + algebraMap τ.alg _ 1 * ε := by
      rw [map_one, one_mul]; exact hf.trans (pt_thickening τ 2)
    rw [this, hc1]

variable [Algebra ℚ k]

/-- Two maps out of a chart point differ by the Taylor series of the derivation in the difference
of the images of the coordinate. -/
theorem eq_taylor (hτ : IsChartPoint E τ) {D : Derivation k τ.alg τ.alg} (hD : D τ.pt = 1)
    {w : LinePoint k} (p p' : τ ⟶ w) (b : τ.alg) :
    p'.toAlgHom b = taylor (D : τ.alg →ₗ[k] τ.alg) (p'.toAlgHom τ.pt - p.toAlgHom τ.pt)
      p.toAlgHom.toLinearMap b := by
  set e := p'.toAlgHom τ.pt - p.toAlgHom τ.pt with he'
  have he : IsNilpotent e := by
    rw [he', ← sub_sub_sub_cancel_right _ _ w.pt]
    exact (Commute.all _ _).isNilpotent_sub (isNilpotent_pt p') (isNilpotent_pt p)
  obtain ⟨g, hg⟩ := exists_algHom_eq_taylor D p.toAlgHom he
  have hgpt : g τ.pt = p'.toAlgHom τ.pt := by
    obtain ⟨n, hn⟩ := he
    have hn' : e ^ (n + 2) = 0 := pow_eq_zero_of_le (by omega) hn
    have hz : ∀ i : ℕ, ((D : τ.alg →ₗ[k] τ.alg) ^ (i + 2)) τ.pt = 0 := fun i ↦ by
      rw [pow_succ, Module.End.mul_apply, show (D : τ.alg →ₗ[k] τ.alg) τ.pt = 1 from hD,
        pow_succ, Module.End.mul_apply, show (D : τ.alg →ₗ[k] τ.alg) 1 = 0 from D.map_one_eq_zero,
        map_zero]
    rw [hg, taylor_apply _ hn', Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [add_assoc, one_add_one_eq_two, hz, map_zero, smul_zero, Finset.sum_const_zero]
    simp [dividedPow, hD, he']
  let g' : τ ⟶ w := ⟨g, by rw [coord_alg, coord_alg, hgpt]; exact isNilpotent_pt p'⟩
  rw [← hτ.hom_ext (f := g') (g := p') hgpt]
  exact hg b

end IsChartPoint

end DerivedGeometry.DeRhamLine.LinePoint

end
