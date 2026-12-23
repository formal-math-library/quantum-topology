import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.SphereCycles
import Canon.Lemmas.DerivedGeometry.ReducedPoints.TowerMappingSpace
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.PointContraction

/-!
# Fibres of mapping spaces over a point along a square-zero map

Let `p : S → T` have a kernel that squares to zero after tensoring with forms, and `u : R → T`
factor through an augmentation `ε : R → k`. The maps `R → S ⊗ Ω(Δᵐ)` over `u` are the derivations
over `ε` into the kernel. If the indecomposables of `R` at `ε` contract onto coordinates
`g₁, …, gₙ`, restriction along a map `k[x₁, …, xₙ] → R` with `xᵢ ↦ gᵢ` is a simplicial homotopy
equivalence of the fibres: the values on coordinates give a strict right inverse, and the
contraction, with the coordinate of the interval, a homotopy.

## Main definitions

* `DerivedGeometry.homVertex u`: the vertex of the mapping space of a map.
* `DerivedGeometry.fibrePrecomp`: restriction on fibres of mapping spaces.

## Main results

* `DerivedGeometry.mem_fibre_homVertex`: the simplices of a fibre.
* `DerivedGeometry.eq_of_variableValue`, `DerivedGeometry.exists_variableValue_eq`: the fibres for
  polynomial algebras.
* `DerivedGeometry.isWeakEquivalence_fibrePrecomp`: the equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat
open CommDGAlgCat (PointContraction pointDecomposables)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {P R S T : CommDGAlgCat.{u} k}

/-- A map of algebras as a vertex of the mapping space. -/
def homVertex (u : R ⟶ T) : (mapsUnderForms R T : SSet.{u}) _⦋0⦌ :=
  (mapsUnderFormsEquiv R T (op ⦋0⦌)).symm (u ≫ constants T (op ⦋0⦌))

theorem mapsUnderFormsEquiv_map_homVertex (u : R ⟶ T) {d : SimplexCategoryᵒᵖ}
    (θ : op ⦋0⦌ ⟶ d) :
    mapsUnderFormsEquiv R T d ((mapsUnderForms R T : SSet.{u}).map θ (homVertex u)) =
      u ≫ constants T d := by
  rw [mapsUnderFormsEquiv_map, homVertex, Equiv.apply_symm_apply, Category.assoc, constants_map]

/-- The simplices of the fibre of `mapsPostcomp R p` over a map `u` are the maps over it. -/
theorem mem_fibre_homVertex (p : S ⟶ T) (u : R ⟶ T) {d : SimplexCategoryᵒᵖ}
    (φ : (mapsUnderForms R S : SSet.{u}).obj d) :
    φ ∈ (fibre (mapsPostcomp R p) (homVertex u)).obj d ↔
      mapsUnderFormsEquiv R S d φ ≫ (tensorFormsHom p).app d = u ≫ constants T d := by
  rw [← mapsUnderFormsEquiv_postcomp]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨θ, hθ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff (homVertex u) _).1 h
    rw [← hθ]
    exact mapsUnderFormsEquiv_map_homVertex u θ.op
  · refine (SSet.Subcomplex.mem_ofSimplex_obj_iff (homVertex u) _).2
      ⟨SimplexCategory.const _ _ 0, (mapsUnderFormsEquiv R T d).injective ?_⟩
    exact (mapsUnderFormsEquiv_map_homVertex u _).trans h.symm

theorem mapsPrecomp_mem_fibre (p : S ⟶ T) (u : R ⟶ T) (q : P ⟶ R) {d : SimplexCategoryᵒᵖ}
    (φ : (mapsUnderForms R S : SSet.{u}).obj d)
    (hφ : φ ∈ (fibre (mapsPostcomp R p) (homVertex u)).obj d) :
    (mapsPrecomp S q).app d φ ∈ (fibre (mapsPostcomp P p) (homVertex (q ≫ u))).obj d :=
  (mem_fibre_homVertex p (q ≫ u) _).2
    ((congrArg (· ≫ (tensorFormsHom p).app d) (mapsUnderFormsEquiv_mapsPrecomp S q d φ)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (q ≫ ·) ((mem_fibre_homVertex p u φ).1 hφ)).trans
          (Category.assoc _ _ _).symm)))

/-- Restriction along `q : P ⟶ R` from the fibre over `u` to that over `q ≫ u`. -/
def fibrePrecomp (p : S ⟶ T) (u : R ⟶ T) (q : P ⟶ R) :
    (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}) ⟶
      (fibre (mapsPostcomp P p) (homVertex (q ≫ u)) : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibre (mapsPostcomp R p) (homVertex u)).ι ≫ mapsPrecomp S q) (by
    rintro d _ ⟨φ, rfl⟩
    exact mapsPrecomp_mem_fibre p u q φ.1 φ.2)

section FibreSimplices

variable {p : S ⟶ T} {u : R ⟶ T} {d : SimplexCategoryᵒᵖ}

/-- The simplex of the fibre of a map over `u`. -/
def fibreMk (F : R ⟶ (tensorForms S).obj d)
    (hF : F ≫ (tensorFormsHom p).app d = u ≫ constants T d) :
    (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).obj d :=
  ⟨(mapsUnderFormsEquiv R S d).symm F, (mem_fibre_homVertex p u _).2
    ((congrArg (· ≫ (tensorFormsHom p).app d)
      ((mapsUnderFormsEquiv R S d).apply_symm_apply F)).trans hF)⟩

/-- The map of a simplex of the fibre over `u`. -/
def fibreHom (φ : (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).obj d) :
    R ⟶ (tensorForms S).obj d :=
  mapsUnderFormsEquiv R S d φ.1

theorem fibreHom_fibreMk (F : R ⟶ (tensorForms S).obj d)
    (hF : F ≫ (tensorFormsHom p).app d = u ≫ constants T d) :
    fibreHom (fibreMk F hF) = F :=
  (mapsUnderFormsEquiv R S d).apply_symm_apply F

theorem fibreHom_comp (φ : (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).obj d) :
    fibreHom φ ≫ (tensorFormsHom p).app d = u ≫ constants T d :=
  (mem_fibre_homVertex p u φ.1).1 φ.2

theorem fibre_ext {φ ψ : (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).obj d}
    (h : fibreHom φ = fibreHom ψ) : φ = ψ :=
  Subtype.ext ((mapsUnderFormsEquiv R S d).injective h)

theorem fibreHom_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (φ : (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).obj d) :
    fibreHom ((fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).map θ φ) =
      fibreHom φ ≫ (tensorForms S).map θ :=
  mapsUnderFormsEquiv_map θ φ.1

theorem fibreHom_fibrePrecomp (q : P ⟶ R)
    (φ : (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).obj d) :
    fibreHom ((fibrePrecomp p u q).app d φ) = q ≫ fibreHom φ :=
  mapsUnderFormsEquiv_mapsPrecomp S q d φ.1

end FibreSimplices

section Parameter

variable (S)

theorem map_intervalCoordinate {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d')
    (θ : (Δ[1] : SSet.{u}).obj d) :
    ((tensorForms S).map f).hom.toAlgHom (intervalCoordinate S θ) =
      intervalCoordinate S ((Δ[1] : SSet.{u}).map f θ) :=
  (formsAlgMap_comp S (SSet.stdSimplex.objEquiv θ).op f (coordinateElt S 1 1)).symm

/-- At the first end the coordinate is `0`, at the second `1`. -/
theorem intervalCoordinate_const (d : SimplexCategoryᵒᵖ) (v : Fin 2) :
    intervalCoordinate S (d := d)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ v)) =
      if v = 1 then 1 else 0 := by
  rw [intervalCoordinate, Equiv.apply_symm_apply]
  refine (congrArg (fun F : (polynomialForms k).obj (op ⦋1⦌) ⟶ (tensorForms S).obj d =>
    F.hom.toAlgHom (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1)
      (PolynomialForm.vertexCoordinate 1)))
        ((formsIncl S).naturality (SimplexCategory.const d.unop ⦋1⦌ v).op)).symm.trans ?_
  show ((formsIncl S).app d).hom.toAlgHom (PolynomialForm.pullback (k := k)
    (fun _ : Fin (d.unop.len + 1) => v) (algebraMap _ _ (PolynomialForm.vertexCoordinate 1))) = _
  rw [PolynomialForm.pullback_algebraMap, PolynomialForm.coordinateMap_vertexCoordinate]
  fin_cases v
  · simp
    exact map_zero ((formsIncl S).app d).hom.toAlgHom
  · simp [PolynomialForm.sum_vertexCoordinate]
    exact map_one ((formsIncl S).app d).hom.toAlgHom

end Parameter

section PointMaps

variable {X : CommDGAlgCat.{u} k} {ε : R.obj.carrier →ₐ[k] k}
  (hε : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ R.obj.deg n, ε x = 0) (hεd : ∀ x, ε (R.obj.d x) = 0)

/-- The map of dg algebras given by a derivation over `ε` with values that multiply to zero. -/
def homOfPointMap (Φ : R.obj.carrier →ₗ[k] X.obj.carrier)
    (hN : ∀ z ∈ pointDecomposables R ε, Φ z = 0) (hmul : ∀ a b, Φ a * Φ b = 0)
    (hmem : ∀ m : ℤ, ∀ x ∈ R.obj.deg m, Φ x ∈ X.obj.deg m)
    (hd : ∀ x, Φ (R.obj.d x) = X.obj.d (Φ x)) : R ⟶ X :=
  ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap ((Algebra.linearMap k X.obj.carrier).comp ε.toLinearMap + Φ)
        (by simp [hN _ (CommDGAlgCat.one_mem_pointDecomposables R ε)])
        (fun a b => by
          simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            Algebra.linearMap_apply, map_mul,
            CommDGAlgCat.map_mul_of_pointDecomposables hε Φ hN, add_mul, mul_add, hmul, add_zero,
            Algebra.smul_def, ← Algebra.commutes (ε b) (Φ a)]
          abel)
      map_mem := fun {m x} hx => by
        show algebraMap k X.obj.carrier (ε x) + Φ x ∈ X.obj.deg m
        refine add_mem ?_ (hmem m x hx)
        rcases eq_or_ne m 0 with rfl | hm
        · exact SetLike.algebraMap_mem_graded X.obj.deg _
        · rw [hε m hm x hx, map_zero]; exact zero_mem _
      map_d := fun x => by
        show algebraMap k X.obj.carrier (ε (R.obj.d x)) + Φ (R.obj.d x) =
          X.obj.d (algebraMap k X.obj.carrier (ε x) + Φ x)
        rw [hεd, map_zero, zero_add, hd, map_add, Algebra.algebraMap_eq_smul_one, map_smul,
          DGAlgCat.d_unit, smul_zero, zero_add] }

theorem homOfPointMap_apply (Φ : R.obj.carrier →ₗ[k] X.obj.carrier) (hN hmul hmem hd)
    (x : R.obj.carrier) :
    (homOfPointMap hε hεd Φ hN hmul hmem hd).hom.toAlgHom x = algebraMap k _ (ε x) + Φ x :=
  rfl

variable (ε) in
/-- The derivation part of a map over `ε`. -/
def pointPart (F : R ⟶ X) : R.obj.carrier →ₗ[k] X.obj.carrier :=
  F.hom.toAlgHom.toLinearMap - (Algebra.linearMap k X.obj.carrier).comp ε.toLinearMap

theorem pointPart_apply (F : R ⟶ X) (x : R.obj.carrier) :
    pointPart ε F x = F.hom.toAlgHom x - algebraMap k _ (ε x) :=
  rfl

theorem pointPart_decomposable (F : R ⟶ X)
    (hF : ∀ a b, pointPart ε F a * pointPart ε F b = 0) {z : R.obj.carrier}
    (hz : z ∈ pointDecomposables R ε) : pointPart ε F z = 0 :=
  CommDGAlgCat.map_eq_zero_of_mem_pointDecomposables _
    (by simp [pointPart_apply]) (fun a b ha hb => by
      simpa [pointPart_apply, ha, hb, map_mul] using hF a b) hz

include hεd in
theorem pointPart_d (F : R ⟶ X) (x : R.obj.carrier) :
    pointPart ε F (R.obj.d x) = X.obj.d (pointPart ε F x) := by
  simp [pointPart_apply, hεd, F.hom.map_d, Algebra.algebraMap_eq_smul_one, DGAlgCat.d_unit]

include hε in
theorem pointPart_mem (F : R ⟶ X) (m : ℤ) (x : R.obj.carrier) (hx : x ∈ R.obj.deg m) :
    pointPart ε F x ∈ X.obj.deg m := by
  rw [pointPart_apply]
  refine sub_mem (F.hom.map_mem hx) ?_
  rcases eq_or_ne m 0 with rfl | hm
  · exact SetLike.algebraMap_mem_graded X.obj.deg _
  · rw [hε m hm x hx, map_zero]; exact zero_mem _

end PointMaps

section Equivalence

variable {ε : R.obj.carrier →ₐ[k] k} {n : ℕ} {g : Fin n → R.obj.carrier}
  (hε : ∀ m : ℤ, m ≠ 0 → ∀ x ∈ R.obj.deg m, ε x = 0) (hεd : ∀ x, ε (R.obj.d x) = 0)
  (c : PointContraction R ε g) (p : S ⟶ T) {d : SimplexCategoryᵒᵖ}
  (hsq : ∀ (d : SimplexCategoryᵒᵖ) (x y : ((tensorForms S).obj d).obj.carrier),
    ((tensorFormsHom p).app d).hom.toAlgHom x = 0 →
    ((tensorFormsHom p).app d).hom.toAlgHom y = 0 → x * y = 0)
  (u : R ⟶ T) (hu : ∀ x, u.hom.toAlgHom x = algebraMap k _ (ε x))

include hu in
theorem tensorFormsHom_pointPart {F : R ⟶ (tensorForms S).obj d}
    (hF : F ≫ (tensorFormsHom p).app d = u ≫ constants T d) (x : R.obj.carrier) :
    ((tensorFormsHom p).app d).hom.toAlgHom (pointPart ε F x) = 0 := by
  rw [pointPart_apply, map_sub, sub_eq_zero, AlgHom.commutes]
  refine (congrArg (fun G : R ⟶ (tensorForms T).obj d => G.hom.toAlgHom x) hF).trans ?_
  show (constants T d).hom.toAlgHom (u.hom.toAlgHom x) = _
  rw [hu, AlgHom.commutes]

include hu in
theorem comp_tensorFormsHom_eq {F : R ⟶ (tensorForms S).obj d}
    (hF : ∀ x, ((tensorFormsHom p).app d).hom.toAlgHom (F.hom.toAlgHom x) =
      algebraMap k _ (ε x)) :
    F ≫ (tensorFormsHom p).app d = u ≫ constants T d :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => (hF x).trans (by
    show _ = (constants T d).hom.toAlgHom (u.hom.toAlgHom x)
    rw [hu, AlgHom.commutes])))

/-- The map over `ε` with given values on the coordinates. -/
def coordinateHom (v : Fin n → ((tensorForms S).obj d).obj.carrier)
    (hv₀ : ∀ i, ((tensorFormsHom p).app d).hom.toAlgHom (v i) = 0)
    (hvm : ∀ i, v i ∈ ((tensorForms S).obj d).obj.deg 0)
    (hvd : ∀ i, ((tensorForms S).obj d).obj.d (v i) = 0) : R ⟶ (tensorForms S).obj d :=
  homOfPointMap hε hεd (∑ i, (c.coord i).smulRight (v i))
    (fun z hz => by simp [c.coord_decomposable _ z hz])
    (fun a b => hsq d _ _ (by simp [hv₀]) (by simp [hv₀]))
    (fun m x hx => by
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
      refine Submodule.sum_mem _ fun i _ => ?_
      rcases eq_or_ne m 0 with rfl | hm
      · exact Submodule.smul_mem _ _ (hvm i)
      · rw [c.coord_of_ne i m hm x hx, zero_smul]; exact zero_mem _)
    (fun x => by simp [c.coord_d, hvd])

theorem coordinateHom_apply (v : Fin n → ((tensorForms S).obj d).obj.carrier) (hv₀ hvm hvd)
    (x : R.obj.carrier) :
    (coordinateHom hε hεd c p hsq v hv₀ hvm hvd).hom.toAlgHom x =
      algebraMap k _ (ε x) + ∑ i, c.coord i x • v i := by
  rw [coordinateHom, homOfPointMap_apply]
  simp

/-- The derivation part moved by the parameter `t` from its projection to the coordinates to
itself. -/
def contractedPart (F : R ⟶ (tensorForms S).obj d) (t : ((tensorForms S).obj d).obj.carrier) :
    R.obj.carrier →ₗ[k] ((tensorForms S).obj d).obj.carrier :=
  ∑ i, (c.coord i).smulRight (pointPart ε F (g i)) +
    ((tensorForms S).obj d).obj.d ∘ₗ LinearMap.mulLeft k t ∘ₗ pointPart ε F ∘ₗ c.homotopy +
      LinearMap.mulLeft k t ∘ₗ pointPart ε F ∘ₗ c.homotopy ∘ₗ R.obj.d

theorem contractedPart_apply (F : R ⟶ (tensorForms S).obj d)
    (t : ((tensorForms S).obj d).obj.carrier) (x : R.obj.carrier) :
    contractedPart c F t x = ∑ i, c.coord i x • pointPart ε F (g i) +
      ((tensorForms S).obj d).obj.d (t * pointPart ε F (c.homotopy x)) +
        t * pointPart ε F (c.homotopy (R.obj.d x)) := by
  simp [contractedPart]

variable (hg : ∀ i, g i ∈ R.obj.deg 0) (hgd : ∀ i, R.obj.d (g i) = 0)

include hu in
theorem tensorFormsHom_contractedPart {F : R ⟶ (tensorForms S).obj d}
    (hF : F ≫ (tensorFormsHom p).app d = u ≫ constants T d)
    (t : ((tensorForms S).obj d).obj.carrier) (x : R.obj.carrier) :
    ((tensorFormsHom p).app d).hom.toAlgHom (contractedPart c F t x) = 0 := by
  simp only [contractedPart_apply, map_add, map_sum, map_smul, map_mul,
    tensorFormsHom_pointPart p u hu hF, smul_zero, Finset.sum_const_zero, mul_zero, add_zero,
    ((tensorFormsHom p).app d).hom.map_d, map_zero]

/-- The homotopy of a map over `ε` to its projection to the coordinates, at the parameter `t`. -/
def contractedHom {F : R ⟶ (tensorForms S).obj d}
    (hF : F ≫ (tensorFormsHom p).app d = u ≫ constants T d)
    {t : ((tensorForms S).obj d).obj.carrier} (ht : t ∈ ((tensorForms S).obj d).obj.deg 0) :
    R ⟶ (tensorForms S).obj d :=
  homOfPointMap hε hεd (contractedPart c F t)
    (fun z hz => by
      have h₀ : ∀ w ∈ pointDecomposables R ε, pointPart ε F w = 0 := fun w hw =>
        pointPart_decomposable F (fun a b => hsq d _ _ (tensorFormsHom_pointPart p u hu hF a)
          (tensorFormsHom_pointPart p u hu hF b)) hw
      rw [contractedPart_apply, h₀ _ (c.homotopy_decomposable _ hz),
        h₀ _ (c.homotopy_decomposable _
          (CommDGAlgCat.d_mem_pointDecomposables hε hεd hz))]
      simp [c.coord_decomposable _ z hz])
    (fun a b => hsq d _ _ (tensorFormsHom_contractedPart c p u hu hF t a)
      (tensorFormsHom_contractedPart c p u hu hF t b))
    (fun m x hx => by
      rw [contractedPart_apply]
      refine add_mem (add_mem (Submodule.sum_mem _ fun i _ => ?_) ?_) ?_
      · rcases eq_or_ne m 0 with rfl | hm
        · exact Submodule.smul_mem _ _ (pointPart_mem hε F 0 _ (hg i))
        · rw [c.coord_of_ne i m hm x hx, zero_smul]; exact zero_mem _
      · have h := SetLike.mul_mem_graded ht
          (pointPart_mem hε F _ _ (c.homotopy_mem m x hx))
        rw [zero_add] at h
        simpa using ((tensorForms S).obj d).obj.d_mem h
      · have h := SetLike.mul_mem_graded ht
          (pointPart_mem hε F _ _ (c.homotopy_mem _ _ (R.obj.d_mem hx)))
        simpa using h)
    (fun x => by
      simp only [contractedPart_apply, c.coord_d, R.obj.d_d, map_zero, zero_smul,
        Finset.sum_const_zero, mul_zero, add_zero, zero_add, map_add, map_sum, map_smul,
        ← pointPart_d hεd, hgd, smul_zero, ((tensorForms S).obj d).obj.d_d])

theorem contractedHom_apply {F : R ⟶ (tensorForms S).obj d}
    (hF : F ≫ (tensorFormsHom p).app d = u ≫ constants T d)
    {t : ((tensorForms S).obj d).obj.carrier} (ht : t ∈ ((tensorForms S).obj d).obj.deg 0)
    (x : R.obj.carrier) :
    (contractedHom hε hεd c p hsq u hu hg hgd hF ht).hom.toAlgHom x =
      algebraMap k _ (ε x) + contractedPart c F t x :=
  rfl

theorem map_pointPart {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (F : R ⟶ (tensorForms S).obj d)
    (x : R.obj.carrier) :
    ((tensorForms S).map θ).hom.toAlgHom (pointPart ε F x) =
      pointPart ε (F ≫ (tensorForms S).map θ) x := by
  rw [pointPart_apply, pointPart_apply, map_sub, AlgHom.commutes]
  rfl

theorem map_contractedPart {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (F : R ⟶ (tensorForms S).obj d) (t : ((tensorForms S).obj d).obj.carrier)
    (x : R.obj.carrier) :
    ((tensorForms S).map θ).hom.toAlgHom (contractedPart c F t x) =
      contractedPart c (F ≫ (tensorForms S).map θ)
        (((tensorForms S).map θ).hom.toAlgHom t) x := by
  simp only [contractedPart_apply, map_add, map_sum, map_smul, map_mul, map_pointPart,
    ((tensorForms S).map θ).hom.map_d]

include hsq hu in
theorem contractedPart_one {F : R ⟶ (tensorForms S).obj d}
    (hF : F ≫ (tensorFormsHom p).app d = u ≫ constants T d) (hεd : ∀ x, ε (R.obj.d x) = 0)
    (x : R.obj.carrier) : contractedPart c F 1 x = pointPart ε F x := by
  have h := pointPart_decomposable F (fun a b => hsq d _ _ (tensorFormsHom_pointPart p u hu hF a)
    (tensorFormsHom_pointPart p u hu hF b)) (c.sub_mem x)
  simp only [map_sub, map_add, map_sum, map_smul, pointPart_d hεd] at h
  rw [contractedPart_apply, one_mul, one_mul]
  rw [sub_sub, sub_eq_zero] at h
  rw [h, add_assoc]

variable (q : (polynomialDGAlgebra k n).1 ⟶ R)
  (hq : ∀ i, q.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin n) k) = g i)
  (hεg : ∀ i, ε (g i) = 0)

/-- The values at the variables of a simplex over the restriction of `u`. -/
def variableValue (ψ : (fibre (mapsPostcomp (polynomialDGAlgebra k n).1 p) (homVertex (q ≫ u)) :
    SSet.{u}).obj d) (i : Fin n) : ((tensorForms S).obj d).obj.carrier :=
  (fibreHom ψ).hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin n) k)

include hu hq hεg in
theorem tensorFormsHom_variableValue
    (ψ : (fibre (mapsPostcomp (polynomialDGAlgebra k n).1 p) (homVertex (q ≫ u)) :
      SSet.{u}).obj d) (i : Fin n) :
    ((tensorFormsHom p).app d).hom.toAlgHom (variableValue p u q ψ i) = 0 := by
  refine (congrArg (fun G : (polynomialDGAlgebra k n).1 ⟶ (tensorForms T).obj d =>
    G.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin n) k)) (fibreHom_comp ψ)).trans ?_
  show (constants T d).hom.toAlgHom (u.hom.toAlgHom (q.hom.toAlgHom _)) = 0
  rw [hq, hu, hεg, map_zero, map_zero]

/-- The simplex over `u` with the values on the coordinates of a simplex over its restriction. -/
def extendCoordinates (ψ : (fibre (mapsPostcomp (polynomialDGAlgebra k n).1 p)
    (homVertex (q ≫ u)) : SSet.{u}).obj d) :
    (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).obj d :=
  fibreMk (coordinateHom hε hεd c p hsq (variableValue p u q ψ)
      (tensorFormsHom_variableValue p u hu q hq hεg ψ)
      (fun i => (CommDGAlgCat.mem_zeroCycles_of_hom (fibreHom ψ)
        (MvPolynomial.X i : MvPolynomial (Fin n) k)).1)
      (fun i => (CommDGAlgCat.mem_zeroCycles_of_hom (fibreHom ψ)
        (MvPolynomial.X i : MvPolynomial (Fin n) k)).2))
    (comp_tensorFormsHom_eq p u hu fun x => by
      refine (congrArg ((tensorFormsHom p).app d).hom.toAlgHom
        (coordinateHom_apply hε hεd c p hsq _ _ _ _ x)).trans ?_
      rw [map_add, AlgHom.commutes, map_sum]
      simp [tensorFormsHom_variableValue p u hu q hq hεg ψ])

theorem fibreHom_extendCoordinates (ψ : (fibre (mapsPostcomp (polynomialDGAlgebra k n).1 p)
    (homVertex (q ≫ u)) : SSet.{u}).obj d) (x : R.obj.carrier) :
    (fibreHom (extendCoordinates hε hεd c p hsq u hu q hq hεg ψ)).hom.toAlgHom x =
      algebraMap k _ (ε x) + ∑ i, c.coord i x • variableValue p u q ψ i := by
  rw [extendCoordinates, fibreHom_fibreMk]
  exact coordinateHom_apply hε hεd c p hsq _ _ _ _ x

theorem variableValue_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (ψ : (fibre (mapsPostcomp (polynomialDGAlgebra k n).1 p) (homVertex (q ≫ u)) :
      SSet.{u}).obj d) (i : Fin n) :
    variableValue p u q (((fibre (mapsPostcomp (polynomialDGAlgebra k n).1 p)
      (homVertex (q ≫ u))) : SSet.{u}).map θ ψ) i =
      ((tensorForms S).map θ).hom.toAlgHom (variableValue p u q ψ i) := by
  rw [variableValue, fibreHom_map]
  rfl

/-- The inverse of restriction to the coordinates. -/
def coordinateSection :
    (fibre (mapsPostcomp (polynomialDGAlgebra k n).1 p) (homVertex (q ≫ u)) : SSet.{u}) ⟶
      (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}) where
  app d := ↾fun ψ => extendCoordinates hε hεd c p hsq u hu q hq hεg ψ
  naturality d d' θ := by
    apply ConcreteCategory.hom_ext
    intro ψ
    refine fibre_ext (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_)))
    refine (fibreHom_extendCoordinates hε hεd c p hsq u hu q hq hεg _ x).trans ?_
    refine Eq.trans ?_ (congrArg (fun G : R ⟶ (tensorForms S).obj d' => G.hom.toAlgHom x)
      (fibreHom_map θ (extendCoordinates hε hεd c p hsq u hu q hq hεg ψ))).symm
    refine Eq.trans ?_ (congrArg ((tensorForms S).map θ).hom.toAlgHom
      (fibreHom_extendCoordinates hε hεd c p hsq u hu q hq hεg ψ x)).symm
    rw [map_add, AlgHom.commutes, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ =>
      (congrArg (c.coord i x • ·) (variableValue_map p u q θ ψ i)).trans (map_smul _ _ _).symm)

theorem eq_of_variableValue
    {ψ ψ' : (fibre (mapsPostcomp (polynomialDGAlgebra k n).1 p) (homVertex (q ≫ u)) :
      SSet.{u}).obj d} (h : ∀ i, variableValue p u q ψ i = variableValue p u q ψ' i) : ψ = ψ' :=
  fibre_ext (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (MvPolynomial.algHom_ext h)))

/-- Families of cycles of degree zero in the kernel are the simplices of the fibre of the maps out
of the polynomial algebra over a map that kills the variables; by `eq_of_variableValue` they
determine them. -/
theorem exists_variableValue_eq
    (hqu : ∀ i, u.hom.toAlgHom (q.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin n) k)) = 0)
    (v : Fin n → CommDGAlgCat.zeroCycles ((tensorForms S).obj d))
    (hv : ∀ i, ((tensorFormsHom p).app d).hom.toAlgHom (v i).1 = 0) :
    ∃ ψ, ∀ i, variableValue p u q (d := d) ψ i = (v i).1 := by
  have hX : ∀ i, (CommDGAlgCat.ofZeroCyclesHom (MvPolynomial.aeval v)).hom.toAlgHom
      (MvPolynomial.X i : MvPolynomial (Fin n) k) = (v i).1 := fun i =>
    congrArg Subtype.val (MvPolynomial.aeval_X v i)
  have hF : CommDGAlgCat.ofZeroCyclesHom (MvPolynomial.aeval v) ≫ (tensorFormsHom p).app d =
      (q ≫ u) ≫ constants T d :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (MvPolynomial.algHom_ext fun i =>
      ((congrArg ((tensorFormsHom p).app d).hom.toAlgHom (hX i)).trans (hv i)).trans
        ((congrArg (constants T d).hom.toAlgHom (hqu i)).trans (map_zero _)).symm))
  refine ⟨fibreMk (p := p) (u := q ≫ u)
    (CommDGAlgCat.ofZeroCyclesHom (MvPolynomial.aeval v)) hF, fun i => ?_⟩
  rw [variableValue, fibreHom_fibreMk]
  exact hX i

include hq in
theorem variableValue_fibrePrecomp
    (φ : (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).obj d) (i : Fin n) :
    variableValue p u q ((fibrePrecomp p u q).app d φ) i =
      (fibreHom φ).hom.toAlgHom (g i) :=
  (congrArg (fun G : (polynomialDGAlgebra k n).1 ⟶ (tensorForms S).obj d =>
    G.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin n) k)) (fibreHom_fibrePrecomp q φ)).trans
      (congrArg (fibreHom φ).hom.toAlgHom (hq i))

theorem coordinateSection_fibrePrecomp :
    coordinateSection hε hεd c p hsq u hu q hq hεg ≫ fibrePrecomp p u q = 𝟙 _ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro ψ
  refine eq_of_variableValue p u q fun i =>
    (variableValue_fibrePrecomp p u q hq (extendCoordinates hε hεd c p hsq u hu q hq hεg ψ) i).trans
      ((fibreHom_extendCoordinates hε hεd c p hsq u hu q hq hεg ψ (g i)).trans ?_)
  rw [hεg, map_zero, zero_add]
  simp [c.coord_gen]

/-- The homotopy on the fibre, at a point of the interval. -/
def contractSimplex (φ : (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).obj d)
    (θ : (Δ[1] : SSet.{u}).obj d) :
    (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).obj d :=
  fibreMk (contractedHom hε hεd c p hsq u hu hg hgd (fibreHom_comp φ)
      (intervalCoordinate_mem S θ))
    (comp_tensorFormsHom_eq p u hu fun x => by
      rw [contractedHom_apply, map_add, AlgHom.commutes,
        tensorFormsHom_contractedPart c p u hu (fibreHom_comp φ), add_zero])

theorem fibreHom_contractSimplex (φ : (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}).obj d)
    (θ : (Δ[1] : SSet.{u}).obj d) (x : R.obj.carrier) :
    (fibreHom (contractSimplex hε hεd c p hsq u hu hg hgd φ θ)).hom.toAlgHom x =
      algebraMap k _ (ε x) + contractedPart c (fibreHom φ) (intervalCoordinate S θ) x := by
  rw [contractSimplex, fibreHom_fibreMk]
  rfl

/-- The homotopy on the fibre. -/
def fibreContraction :
    (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}) ⊗ Δ[1] ⟶
      (fibre (mapsPostcomp R p) (homVertex u) : SSet.{u}) where
  app d := ↾fun z => contractSimplex hε hεd c p hsq u hu hg hgd z.1 z.2
  naturality d d' θ := by
    apply ConcreteCategory.hom_ext
    intro z
    refine fibre_ext (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_)))
    refine (fibreHom_contractSimplex hε hεd c p hsq u hu hg hgd _ _ x).trans ?_
    refine Eq.trans ?_ (congrArg (fun G : R ⟶ (tensorForms S).obj d' => G.hom.toAlgHom x)
      (fibreHom_map θ (contractSimplex hε hεd c p hsq u hu hg hgd z.1 z.2))).symm
    refine Eq.trans ?_ (congrArg ((tensorForms S).map θ).hom.toAlgHom
      (fibreHom_contractSimplex hε hεd c p hsq u hu hg hgd z.1 z.2 x)).symm
    rw [map_add, AlgHom.commutes, map_contractedPart, map_intervalCoordinate]
    exact congrArg (fun G => _ + contractedPart c G _ x) (fibreHom_map θ z.1)

theorem ι₁_fibreContraction :
    SSet.ι₁ ≫ fibreContraction hε hεd c p hsq u hu hg hgd = 𝟙 _ := by
  ext d φ
  refine fibre_ext (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_)))
  refine (fibreHom_contractSimplex hε hεd c p hsq u hu hg hgd _ _ x).trans ?_
  show _ + contractedPart c (fibreHom φ) (intervalCoordinate S
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))) x = _
  rw [intervalCoordinate_const, if_pos rfl, contractedPart_one c p hsq u hu (fibreHom_comp φ) hεd,
    pointPart_apply, add_sub_cancel]
  rfl

theorem ι₀_fibreContraction :
    SSet.ι₀ ≫ fibreContraction hε hεd c p hsq u hu hg hgd =
      fibrePrecomp p u q ≫ coordinateSection hε hεd c p hsq u hu q hq hεg := by
  ext d φ
  refine fibre_ext (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_)))
  refine (fibreHom_contractSimplex hε hεd c p hsq u hu hg hgd _ _ x).trans ?_
  refine Eq.trans ?_ (fibreHom_extendCoordinates hε hεd c p hsq u hu q hq hεg _ x).symm
  show _ + contractedPart c (fibreHom φ) (intervalCoordinate S
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0))) x = _
  rw [intervalCoordinate_const, if_neg (by decide), contractedPart_apply]
  simp only [zero_mul, map_zero, add_zero]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg (c.coord i x • ·) ?_)
  rw [pointPart_apply, hεg, map_zero, sub_zero]
  exact (variableValue_fibrePrecomp p u q hq φ i).symm

include hε hεd c hsq hu hg hgd hq hεg in
/-- **Restriction to the coordinates is an equivalence of the fibres.** -/
theorem isWeakEquivalence_fibrePrecomp :
    HigherCat.IsWeakEquivalence (fibrePrecomp p u q) :=
  HigherCat.isWeakEquivalence_of_homotopyInverse _
    (coordinateSection hε hεd c p hsq u hu q hq hεg)
    (HigherCat.HomotopyClass.mk_eq_of_homotopy
      { h := fibreContraction hε hεd c p hsq u hu hg hgd
        h₀ := ι₀_fibreContraction hε hεd c p hsq u hu hg hgd q hq hεg
        h₁ := ι₁_fibreContraction hε hεd c p hsq u hu hg hgd
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx })
    (by rw [coordinateSection_fibrePrecomp])

end Equivalence

end DerivedGeometry

end
