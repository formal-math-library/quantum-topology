import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LisseParts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.FrobeniusZeros
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.NeighbourhoodStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenPoints
import Canon.StatementNotions.WebsterWilliamson.PointwiseWeights

/-!
# Pointwise pure sheaves on a variety

A variety is a quotient stack by the trivial group. Its geometric points in the sense of stacks lie
on smooth schemes over it. The stalks of a sheaf at such a point, with their Frobenius
automorphisms, depend only on the point of the variety.

## Main results

* `FurtherNotions.WebsterWilliamson.isPointwisePure_iff_forall_fixedPoint`: a sheaf on a variety is
  pointwise pure if its stalks at the fixed points of the powers of the Frobenius map are pure.
-/

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open WebsterWilliamson QuotientStack LisseEtale GeometricPoint
open Supplements.WebsterWilliamson (exists_map_comp_eq eq_of_map_comp_eq isSmooth_schemePoint
  mapPoint_schemePoint)

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {X : Over (Spec (.of k))} (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)
  {A : CommAlgCat.{0} k} {j : (algSpec (.of k)).obj (op A) ⟶ X}

/-- Points with values in an affine open part are determined by their images. -/
theorem eq_of_mapPoint_eq [IsOpenImmersion j.left] {B : Type} [CommRing B] [Algebra k B]
    {f g : A →ₐ[k] B} (h : mapPoint f (Supplements.WebsterWilliamson.schemePoint e j) =
      mapPoint g (Supplements.WebsterWilliamson.schemePoint e j)) : f = g := by
  rw [mapPoint_schemePoint, mapPoint_schemePoint] at h
  exact congrArg (·.hom) (eq_of_map_comp_eq (B := .of k B)
    ((Supplements.WebsterWilliamson.schemePoint e).injective h))

/-- Every point of a variety lies on an affine open part. -/
theorem exists_mapPoint_schemePoint_eq [LocallyOfFiniteType X.hom] (x : S.Points F) :
    ∃ (A : CommAlgCat.{0} k) (_ : Algebra.FiniteType k A) (j : (algSpec (.of k)).obj (op A) ⟶ X)
      (_ : IsOpenImmersion j.left) (a : A →ₐ[k] F),
      mapPoint a (Supplements.WebsterWilliamson.schemePoint e j) = x := by
  obtain ⟨y, rfl⟩ := (Supplements.WebsterWilliamson.schemePoint e (A := .of k F)).surjective x
  obtain ⟨A, j, a, hj, ha⟩ := exists_algSpec_isOpenImmersion (y.left (⊥ : PrimeSpectrum F))
  have h : LocallyOfFiniteType ((algSpec (.of k)).obj (op A)).hom := by
    rw [← Over.w j]
    infer_instance
  obtain ⟨f, hf⟩ := exists_map_comp_eq (B := .of k F) (j := j) (y := y) (by
    rintro _ ⟨T, rfl⟩
    obtain rfl : T = (⊥ : PrimeSpectrum F) := Subsingleton.elim (α := PrimeSpectrum F) _ _
    exact ⟨a, ha⟩)
  exact ⟨A, RingHom.finiteType_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h), j, hj, f.hom,
    (mapPoint_schemePoint e f.hom j).trans (congrArg _ hf)⟩

variable [Fintype k] [IsAlgClosure k F] {P Q : GeometricPoint S F}
  [∀ (B : Type) [CommRing B] [Algebra k B], Subsingleton (S.Group B)]

theorem mapPoint_algHom {p q : LisseEtale S F} (f : p ⟶ q) :
    mapPoint f.algHom q.point = p.point := by
  have h := f.translation_smul
  rw [Subsingleton.elim f.translation 1, one_smul] at h
  exact h.symm

theorem point_eq_of_algHom (f : P.scheme ⟶ Q.scheme) (hf : P.value.comp f.algHom = Q.value) :
    P.point = Q.point := by
  rw [GeometricPoint.point, ← mapPoint_algHom f, ← mapPoint_comp, hf]
  rfl

/-- The maps between the geometric points of a variety preserve its points. -/
theorem point_eq_of_hom (π : P.toPoint ⟶ Q.toPoint) : P.point = Q.point := by
  obtain ⟨V, g, hg⟩ := exists_mapGerm_eq (π.hom.app _ (mapGerm (Over.mk (𝟙 Q)) (𝟙 _)))
  exact (point_eq_of_algHom V.hom.1 V.hom.2.2).symm.trans
    (point_eq_of_algHom g (value_comp_eq_of_hom π hg.symm))

variable {e} [IsOpenImmersion j.left] [Algebra.FiniteType k A]
  (hy : IsSmooth (Supplements.WebsterWilliamson.schemePoint e j))

/-- The maps to an affine open part are unique. -/
theorem hom_scheme_ext {p : LisseEtale S F} (f g : p ⟶ hy.scheme F) : f = g := by
  have h (f : p ⟶ hy.scheme F) := (mapPoint_comp f.algHom Algebra.TensorProduct.includeRight
    (Supplements.WebsterWilliamson.schemePoint e j)).trans (mapPoint_algHom f)
  exact Hom.ext (Algebra.TensorProduct.ext (f.comp_structureMap.trans g.comp_structureMap.symm)
    (eq_of_mapPoint_eq e (j := j) ((h f).trans (h g).symm))) (Subsingleton.elim _ _)

/-- The maps to a geometric point of an affine open part are unique. -/
theorem hom_atlasPoint_ext {a : A →ₐ[k] F} (π π' : P.toPoint ⟶ (atlasPoint F hy a).toPoint) :
    π = π' := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  refine GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun X ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ ?_))
  obtain ⟨W, f, rfl⟩ := exists_mapGerm_eq y
  obtain ⟨V, g, hg⟩ := exists_mapGerm_eq (π.hom.app _ (mapGerm W (𝟙 _)))
  obtain ⟨V', g', hg'⟩ := exists_mapGerm_eq (π'.hom.app _ (mapGerm W (𝟙 _)))
  have h : mapGerm V g = mapGerm V' g' := by
    obtain ⟨V₁, c, d, -⟩ := IsCofilteredOrEmpty.cone_objs V V'
    exact mapGerm_eq_of_comp W.hom.2.1 ((value_comp_eq_of_hom π hg.symm).trans
      (value_comp_eq_of_hom π' hg'.symm).symm) (mapGerm_eq_iff.2 ⟨V₁, c, d, hom_scheme_ext hy _ _⟩)
  have e : mapGerm W f = (atlasPoint F hy a).toPoint.fiber.map f (mapGerm W (𝟙 _)) :=
    (congrArg (mapGerm W) (Category.id_comp f).symm).trans (map_mapGerm ..).symm
  rw [e, NatTrans.naturality_apply, NatTrans.naturality_apply, ← hg, ← hg', h]

/-- A geometric point over an affine open part has a map to the point of this part. -/
theorem nonempty_hom_atlasPoint {a : A →ₐ[k] F}
    (h : mapPoint a (Supplements.WebsterWilliamson.schemePoint e j) = P.point) :
    Nonempty (P.toPoint ⟶ (atlasPoint F hy a).toPoint) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have h₁ : schemePoint e P.scheme.point P.prime ∈ Set.range j.left := by
    refine ⟨(⊥ : PrimeSpectrum F).comap a.toRingHom, Eq.trans ?_ ((schemePoint_mapPoint e a _
      ⊥).symm.trans ((congrArg (schemePoint e · ⊥) h).trans (schemePoint_mapPoint e P.value _ ⊥)))⟩
    exact congr(($(e.inv_hom_id_app A) j).left ((⊥ : PrimeSpectrum F).comap a.toRingHom)).symm
  obtain ⟨q, f, hf, ⟨T, hT⟩, ⟨c⟩⟩ := exists_hom_scheme (F := F) e hy h₁
  obtain ⟨Q, u, v, -, -⟩ := P.exists_lift (𝟙 _) hf T hT.symm
  obtain ⟨i⟩ := nonempty_toPoint_iso_of_hom u
  have h₂ : mapPoint (Q.value.comp (v ≫ c).algHom) (hy.scheme F).point = Q.point :=
    (mapPoint_comp _ _ _).trans (congrArg (mapPoint Q.value) (mapPoint_algHom (v ≫ c)))
  have h₃ : Q.value.comp (v ≫ c).algHom = (atlasPoint F hy a).value :=
    Algebra.TensorProduct.ext ((congrArg Q.value.comp (v ≫ c).comp_structureMap).trans
      (Q.value_comp_structureMap.trans (atlasPoint F hy a).value_comp_structureMap.symm))
      (eq_of_mapPoint_eq e (j := j) ((mapPoint_comp _ _ _).trans (h₂.trans
        ((point_eq_of_algHom u.1 u.2.2).trans (h.symm.trans ((point_atlasPoint hy a).symm.trans
          (mapPoint_comp _ _ _).symm))))))
  obtain ⟨π, -⟩ := exists_hom (P := Q) (Q := atlasPoint F hy a) (v ≫ c) h₃
  exact ⟨i.inv ≫ π⟩

/-- **Pointwise pure sheaves on a variety.** A constructible `ℓ`-adic sheaf on a variety `X` over
the field with `q` elements is pointwise pure of weight `u` if and only if, for every `n ≠ 0` and
every point of `X` that the `n`-th power of the Frobenius map fixes, the eigenvalues of
`F_(q ^ n)^*` on the stalk at this point have the weight `u`. -/
theorem isPointwisePure_iff_forall_fixedPoint [S.IsAlgebraic] {O : Type} [CommRing O] [IsDomain O]
    [CharZero O] {ℓ : ℕ} {V : WeilSystem S F O} (hV : Weil.IsConstructible ℓ V.obj.a) {u : ℤ} :
    IsPointwisePure V u ↔ ∀ (x : S.Points F) (n : ℕ), n ≠ 0 →
      mapPoint (FiniteField.frobeniusAlgEquivOfAlgebraic k F ^ n).toAlgHom x = x →
        ∃ (P : GeometricPoint S F) (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), P.point = x ∧
          ∀ α : AlgebraicClosure (FractionRing O), Module.End.HasEigenvalue
            (LinearMap.baseChange (AlgebraicClosure (FractionRing O)) (pointFrobenius V f).hom) α →
              IsWeilNumber (Nat.card k ^ n) u α := by
  obtain ⟨X, _, -, -, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  have key (x : S.Points F) {n : ℕ}
      (hx : mapPoint (FiniteField.frobeniusAlgEquivOfAlgebraic k F ^ n).toAlgHom x = x) :
      ∃ (Q : GeometricPoint S F) (_ : frobeniusPoint^[n] Q.toPoint ≅ Q.toPoint), Q.point = x ∧
        ∀ P : GeometricPoint S F, P.point = x →
          ∃ π : P.toPoint ⟶ Q.toPoint, ∀ π' : P.toPoint ⟶ Q.toPoint, π' = π := by
    obtain ⟨A, _, j, _, a, rfl⟩ := exists_mapPoint_schemePoint_eq e x
    have hy := isSmooth_schemePoint e j
    rw [← mapPoint_comp] at hx
    obtain ⟨f⟩ := nonempty_iterate_atlasPoint_iso F hy a (r := n) fun b ↦
      (frobenius_pow_apply F n (a b)).symm.trans congr($(eq_of_mapPoint_eq e hx) b)
    exact ⟨atlasPoint F hy a, f, point_atlasPoint hy a, fun P hP ↦
      (nonempty_hom_atlasPoint hy hP.symm).elim fun π ↦ ⟨π, fun π' ↦ hom_atlasPoint_ext hy π' π⟩⟩
  refine ⟨fun h x n hn hx ↦ ?_, fun h P n f hn α hα ↦ ?_⟩
  · exact (key x hx).elim fun Q hQ ↦ hQ.elim fun f hf ↦ ⟨Q, f, hf.1, h Q n f hn⟩
  · have hP : mapPoint (FiniteField.frobeniusAlgEquivOfAlgebraic k F ^ n).toAlgHom P.point =
        P.point := by
      obtain ⟨i⟩ := P.nonempty_iterate_frobeniusPoint_iso n
      exact (mapPoint_comp _ P.value P.scheme.point).symm.trans (point_eq_of_hom (i.inv ≫ f.hom))
    obtain ⟨P', f', hP', h'⟩ := h P.point n hn hP
    obtain ⟨Q, g, -, hQ⟩ := key P.point hP
    obtain ⟨π, hπ⟩ := hQ P rfl
    obtain ⟨π', hπ'⟩ := hQ P' hP'
    obtain ⟨i⟩ := nonempty_frobeniusStalk_iso_of_hom π hπ (fun m ↦ (hV m.unop).2.1) f g
    obtain ⟨i'⟩ := nonempty_frobeniusStalk_iso_of_hom π' hπ' (fun m ↦ (hV m.unop).2.1) f' g
    have hα' := ((withEigenvalue α).prop_iff_of_iso i).2 hα
    exact h' α (((withEigenvalue α).prop_iff_of_iso i').1 hα')

end FurtherNotions.WebsterWilliamson
