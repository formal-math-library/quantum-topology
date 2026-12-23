import Canon.Lemmas.FoundationalLemmas.SAlgebra.UnitFamily

/-!
# The product on the sphere at a fixed second point

Let `R` be an `𝕃`-spectrum whose underlying spectrum is a suspension spectrum of `S⁰` with unit
`η`. For `g ∈ ℒ(2)` and `z ∈ R_{V₁}` there is exactly one map of spectra
`R_V → R_{g(V ⊕ V₁)}` with value `(g ∘ i₂) z + g(v, 0)` at `η v`.

## Main definitions

* `FoundationalLemmas.SAlgebra.leftHom`: that map, for a compact family, into the sections.
* `FoundationalLemmas.SAlgebra.productHom`: the map of one pair `(g, z)`.

## Main results

* `FoundationalLemmas.SAlgebra.productHom_base`, `productHom_shift`: it is based and commutes with
  structure maps in `z`.
* `FoundationalLemmas.SAlgebra.eq_productHom_of_family`: any family of maps with these values is it.
* `FoundationalLemmas.SAlgebra.productHom_act`: the action passes through it.
-/

universe u

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

noncomputable section

namespace FoundationalLemmas.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, u} U} {R : LSpectrum 𝕃}
  (η : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) R.A.obj)
  (huniv : ∀ (Y : Spectrum.{u, u} (allLevels U))
    (f : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) Y.obj),
    ∃! φ : R.A ⟶ Y, ∀ V, (φ.hom.map V).comp (η.map V) = f.map V)

include huniv in
/-- Maps out of the sphere agree when they agree on the points of the unit. -/
theorem hom_ext_unit {Y : Spectrum.{u, u} (allLevels U)} {φ ψ : R.A ⟶ Y}
    (h : ∀ (V : allLevels U) (v : V.1),
      φ.hom.map V (η.map V (OnePoint.some v, OnePoint.some 0)) =
        ψ.hom.map V (η.map V (OnePoint.some v, OnePoint.some 0))) : φ = ψ := by
  refine SphereLSpectrum.suspension_hom_ext ⟨R.A, η, huniv⟩ fun V v x => ?_
  induction x using OnePoint.rec with
  | infty =>
    exact ((congrArg (φ.hom.map V) (η.map_base V _)).trans (φ.hom.map_base V)).trans
      ((congrArg (ψ.hom.map V) (η.map_base V _)).trans (ψ.hom.map_base V)).symm
  | coe x =>
    rw [SphereLSpectrum.coe_eq_one x]
    exact h V v

section Family

variable {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] (ξ : C(K, Iso2 U))
  {V₁ : allLevels U} (y : C(K, R.A.obj.space V₁))

/-- The product at a compact family of isometries and second points. -/
def leftHom : R.A ⟶ slice (ThomSection.sections ξ R.A) V₁ :=
  (huniv _ (leftFamily R ξ y)).choose

/-- The family has the forced values on the unit. -/
theorem evalLevel_leftHom (k : K) (V : allLevels U) (v : V.1) :
    ThomSection.evalLevel ξ R.A (pair V V₁) k
        ((leftHom η huniv ξ y).hom.map V (η.map V (OnePoint.some v, OnePoint.some 0))) =
      leftValue R (ξ k) (y k) V v :=
  (congrArg (ThomSection.evalLevel ξ R.A (pair V V₁) k)
    (DFunLike.congr_fun ((huniv _ (leftFamily R ξ y)).choose_spec.1 V)
      (OnePoint.some v, OnePoint.some 0))).trans (evalLevel_leftLevel R ξ y V v k)

end Family

variable (g : Iso2 U) {V₁ : allLevels U}

/-- The product `x ↦ μ_g(x, z)`. -/
def productHom (z : R.A.obj.space V₁) :
    R.A ⟶ slice ((Spectrum.pullback g.toLinearIsometry).obj R.A) V₁ :=
  leftHom η huniv (ContinuousMap.const PUnit g) (ContinuousMap.const PUnit z) ≫
    sliceMap V₁ (ThomSection.eval (ContinuousMap.const PUnit g) R.A PUnit.unit)

/-- `μ_g(η v, z) = (g ∘ i₂) z + g(v, 0)`. -/
theorem productHom_unit (z : R.A.obj.space V₁) (V : allLevels U) (v : V.1) :
    (productHom η huniv g z).hom.map V (η.map V (OnePoint.some v, OnePoint.some 0)) =
      leftValue R g z V v :=
  evalLevel_leftHom η huniv (ContinuousMap.const PUnit g) (ContinuousMap.const PUnit z)
    PUnit.unit V v

/-- The family evaluates to the products. -/
theorem evalLevel_leftHom_apply {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (ξ : C(K, Iso2 U)) (y : C(K, R.A.obj.space V₁)) (k : K) (V : allLevels U)
    (x : R.A.obj.space V) :
    ThomSection.evalLevel ξ R.A (pair V V₁) k ((leftHom η huniv ξ y).hom.map V x) =
      (productHom η huniv (ξ k) (y k)).hom.map V x := by
  suffices h : leftHom η huniv ξ y ≫ sliceMap V₁ (ThomSection.eval ξ R.A k) =
      productHom η huniv (ξ k) (y k) from congrArg (fun φ => φ.hom.map V x) h
  exact hom_ext_unit η huniv fun V v =>
    (evalLevel_leftHom η huniv ξ y k V v).trans (productHom_unit η huniv (ξ k) (y k) V v).symm

/-- A family of based maps that commute with structure maps and have the forced values on the unit
is the product. -/
theorem eq_productHom_of_family (z : R.A.obj.space V₁)
    (F : ∀ V : allLevels U,
      C(R.A.obj.space V, R.A.obj.space (mapIsometry g.toLinearIsometry (pair V V₁))))
    (hbase : ∀ V, F V (R.A.obj.base V) = R.A.obj.base _)
    (hstr : ∀ V W (h : V.1 ≤ W.1) (x : R.A.obj.space V) (a : ↥(W.1 ⊓ V.1ᗮ)),
      F W (R.A.obj.structureMap V W h (x, OnePoint.some a)) =
        (slice ((Spectrum.pullback g.toLinearIsometry).obj R.A) V₁).obj.structureMap V W h
          (F V x, OnePoint.some a))
    (hunit : ∀ (V : allLevels U) (v : V.1),
      F V (η.map V (OnePoint.some v, OnePoint.some 0)) = leftValue R g z V v)
    (V : allLevels U) (x : R.A.obj.space V) :
    F V x = (productHom η huniv g z).hom.map V x := by
  let φ : R.A ⟶ slice ((Spectrum.pullback g.toLinearIsometry).obj R.A) V₁ :=
    ObjectProperty.homMk
      { map := F
        map_base := hbase
        map_structureMap := fun V W h p => by
          obtain ⟨x, a⟩ := p
          induction a using OnePoint.rec with
          | infty =>
            exact ((congrArg (F W) (R.A.obj.structureMap_infty V W h x)).trans (hbase W)).trans
              ((slice ((Spectrum.pullback g.toLinearIsometry).obj R.A) V₁).obj.structureMap_infty
                V W h (F V x)).symm
          | coe a => exact hstr V W h x a }
  suffices h : φ = productHom η huniv g z from congrArg (fun ψ => ψ.hom.map V x) h
  exact hom_ext_unit η huniv fun V v =>
    (hunit V v).trans (productHom_unit η huniv g z V v).symm

/-- `μ_g(x, *) = *`. -/
theorem productHom_base (V : allLevels U) (x : R.A.obj.space V) :
    (productHom η huniv g (R.A.obj.base V₁)).hom.map V x = R.A.obj.base _ := by
  refine (eq_productHom_of_family η huniv g _ (fun V => .const _ (R.A.obj.base _)) (fun _ => rfl)
    (fun V W h x a => ?_) (fun V v => ?_) V x).symm
  · exact ((slice ((Spectrum.pullback g.toLinearIsometry).obj R.A) V₁).obj.structureMap_base
      V W h _).symm
  · exact ((congrArg (fun y => R.A.obj.structureMap _ _ (map_restrictSecond_le g V V₁)
      (y, OnePoint.some ⟨_, left_vector_mem g v⟩)) (act_base R g.restrictSecond V₁)).trans
      (R.A.obj.structureMap_base _ _ _ _)).symm

/-- `μ_g(x, z + b) = μ_g(x, z) + g(0, b)`. -/
theorem productHom_shift {V₁' : allLevels U} (h : V₁.1 ≤ V₁'.1) (z : R.A.obj.space V₁)
    (b : ↥(V₁'.1 ⊓ V₁.1ᗮ)) (V : allLevels U) (x : R.A.obj.space V) :
    (productHom η huniv g (R.A.obj.structureMap V₁ V₁' h (z, OnePoint.some b))).hom.map V x =
      (sliceShift ((Spectrum.pullback g.toLinearIsometry).obj R.A) V₁ h b).hom.map V
        ((productHom η huniv g z).hom.map V x) := by
  suffices e : productHom η huniv g (R.A.obj.structureMap V₁ V₁' h (z, OnePoint.some b)) =
      productHom η huniv g z ≫
        sliceShift ((Spectrum.pullback g.toLinearIsometry).obj R.A) V₁ h b from
    congrArg (fun ψ => ψ.hom.map V x) e
  refine hom_ext_unit η huniv fun V v => ?_
  refine (productHom_unit η huniv g _ V v).trans ?_
  refine Eq.trans ?_ (congrArg ((sliceShift ((Spectrum.pullback g.toLinearIsometry).obj R.A) V₁
    h b).hom.map V) (productHom_unit η huniv g z V v)).symm
  have hb : g.restrictSecond (b : U) ∈ (mapIsometry g.restrictSecond.toLinearIsometry V₁').1 ⊓
      (mapIsometry g.restrictSecond.toLinearIsometry V₁).1ᗮ := by
    refine ⟨Submodule.mem_map_of_mem b.2.1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (g.restrictSecond.toLinearIsometry.inner_map_map u _).trans (b.2.2 u hu)
  refine (congrArg (fun y => R.A.obj.structureMap _ _ (map_restrictSecond_le g V V₁')
    (y, OnePoint.some ⟨_, left_vector_mem g v⟩))
    (act_structureMap_apply R g.restrictSecond h z b ⟨_, hb⟩ rfl)).trans ?_
  refine structureMap_square R.A.obj _ _ _ _ _ _ _ _ _ ?_
  change g.restrictSecond (b : U) + g (toLp 2 ![(v : U), 0]) =
    g (toLp 2 ![(v : U), 0]) + g (toLp 2 ![0, (b : U)])
  rw [restrictSecond_toLp, add_comm]

/-- A structure map between equal levels does not move points. -/
theorem structureMap_zero_heq {P Q : allLevels U} (e : P = Q) (h : P.1 ≤ Q.1)
    (z : R.A.obj.space P) :
    R.A.obj.structureMap P Q h (z, OnePoint.some 0) ≍ z := by
  subst e
  exact heq_of_eq (R.A.obj.structureMap_self P z)

/-- Structure maps out of equal levels at equal points agree. -/
theorem structureMap_congr_source {P P' W : allLevels U} (e : P = P') (h : P.1 ≤ W.1)
    (h' : P'.1 ≤ W.1) {z : R.A.obj.space P} {z' : R.A.obj.space P'} (hz : z ≍ z')
    (c : ↥(W.1 ⊓ P.1ᗮ)) (c' : ↥(W.1 ⊓ P'.1ᗮ)) (hc : (c : U) = c') :
    R.A.obj.structureMap P W h (z, OnePoint.some c) =
      R.A.obj.structureMap P' W h' (z', OnePoint.some c') := by
  subst e
  cases eq_of_heq hz
  cases Subtype.ext hc
  rfl

/-- `k(g(V ⊕ V₁)) = (k ∘ g)(V ⊕ V₁)`. -/
theorem map_map_pair (k : LinearIsometrySpace U U) (g : Iso2 U) (V V₁ : allLevels U) :
    mapIsometry k.toLinearIsometry (mapIsometry g.toLinearIsometry (pair V V₁)) =
      mapIsometry (k.toLinearIsometry.comp g.toLinearIsometry) (pair V V₁) :=
  Subtype.ext (Submodule.map_comp g.toLinearIsometry.toLinearMap k.toLinearIsometry.toLinearMap
    (pair V V₁).1).symm

variable (g : Iso2 U)

include huniv in
/-- `k μ_g(x, z) = μ_{k ∘ g}(x, z)`. -/
theorem productHom_act (k : LinearIsometrySpace U U) (g : Iso2 U) {V₁ : allLevels U}
    (z : R.A.obj.space V₁) (V : allLevels U) (x : R.A.obj.space V) :
    LSpectrum.act R k _ ((productHom η huniv g z).hom.map V x) ≍
      (productHom η huniv ⟨k.toLinearIsometry.comp g.toLinearIsometry⟩ z).hom.map V x := by
  let g' : Iso2 U := ⟨k.toLinearIsometry.comp g.toLinearIsometry⟩
  have hlev : ∀ V₀ : allLevels U, (mapIsometry k.toLinearIsometry
      (mapIsometry g.toLinearIsometry (pair V₀ V₁))).1 ≤
      (mapIsometry g'.toLinearIsometry (pair V₀ V₁)).1 :=
    fun V₀ => (congrArg Subtype.val (map_map_pair k g V₀ V₁)).le
  refine (structureMap_zero_heq (map_map_pair k g V V₁) (hlev V) _).symm.trans (heq_of_eq ?_)
  refine eq_productHom_of_family η huniv g' z
    (fun V₀ => (R.A.obj.structureMap _ _ (hlev V₀)).comp
      (((LSpectrum.act R k _).comp ((productHom η huniv g z).hom.map V₀)).prodMk
        (.const _ (OnePoint.some 0))))
    (fun V₀ => ?_) (fun V₀ V₀' hVV w a => ?_) (fun V₀ v => ?_) V x
  · exact ((congrArg (fun y => R.A.obj.structureMap _ _ (hlev V₀)
      (LSpectrum.act R k _ y, OnePoint.some 0)) (
        (productHom η huniv g z).hom.map_base V₀)).trans
        (congrArg (fun y => R.A.obj.structureMap _ _ (hlev V₀) (y, OnePoint.some 0))
          (act_base R k _))).trans (R.A.obj.structureMap_base _ _ _ _)
  · have ha : k (g (toLp 2 ![(a : U), 0])) ∈ (mapIsometry k.toLinearIsometry
        (mapIsometry g.toLinearIsometry (pair V₀' V₁))).1 ⊓
        (mapIsometry k.toLinearIsometry (mapIsometry g.toLinearIsometry (pair V₀ V₁))).1ᗮ := by
      refine ⟨⟨_, ⟨_, (left_mem V₁ a).1, rfl⟩, rfl⟩, ?_⟩
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ((k.toLinearIsometry.inner_map_map _ _).trans
        (g.toLinearIsometry.inner_map_map _ _)).trans
        ((left_mem V₁ a).2 u hu)
    change R.A.obj.structureMap _ _ (hlev V₀') (LSpectrum.act R k _
      ((productHom η huniv g z).hom.map V₀' (R.A.obj.structureMap V₀ V₀' hVV
        (w, OnePoint.some a))), OnePoint.some 0) = _
    refine (congrArg (fun y => R.A.obj.structureMap _ _ (hlev V₀')
      (LSpectrum.act R k _ y, OnePoint.some 0))
      ((productHom η huniv g z).hom.map_structureMap V₀ V₀' hVV
        (w, OnePoint.some a))).trans ?_
    refine (congrArg (fun y => R.A.obj.structureMap _ _ (hlev V₀') (y, OnePoint.some 0))
      (act_structureMap_apply R k _ _ _ ⟨_, ha⟩ rfl)).trans ?_
    refine structureMap_square R.A.obj _ _ _ _ _ _ _ _ _ ?_
    exact (add_zero _).trans (zero_add _).symm
  · have hv : k (g (toLp 2 ![(v : U), 0])) ∈ (mapIsometry k.toLinearIsometry
        (mapIsometry g.toLinearIsometry (pair V₀ V₁))).1 ⊓
        (mapIsometry k.toLinearIsometry
          (mapIsometry g.restrictSecond.toLinearIsometry V₁)).1ᗮ := by
      refine ⟨⟨_, (left_vector_mem g v).1, rfl⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (k.toLinearIsometry.inner_map_map _ _).trans ((left_vector_mem g v).2 u hu)
    refine (congrArg (fun y => R.A.obj.structureMap _ _ (hlev V₀) (y, OnePoint.some 0))
      ((congrArg (LSpectrum.act R k _) (productHom_unit η huniv g z V₀ v)).trans
        (act_structureMap_apply R k _ _ _ ⟨_, hv⟩ rfl))).trans ?_
    refine (R.A.obj.structureMap_trans _ _ _ _ _ _ _ _).trans ?_
    exact structureMap_congr_source (Subtype.ext (Submodule.map_comp _ _ V₁.1).symm) _ _
      (act_act R k g.restrictSecond V₁ z) _ _ (add_zero _)

end FoundationalLemmas.SAlgebra
