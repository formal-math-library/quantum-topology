import Canon.Lemmas.FoundationalLemmas.SAlgebra.SphereProductHom

/-!
# Induction on the points of a suspension spectrum of the zero sphere

A property of the points of a suspension spectrum of `S⁰` that holds at the base points and at the
unit, passes to suspensions and is reflected by the adjoint structure maps holds everywhere: the
points with the property form a subspectrum through which the unit factors.

## Main results

* `FoundationalLemmas.SAlgebra.unit_induction`: the induction principle.
* `FoundationalLemmas.SAlgebra.eq_of_unit`: functions into a spectrum, based and commuting with
  structure maps, are determined by their values on the unit, continuous or not.
-/

universe u

open CategoryTheory CoordinateFree OnePoint Topology
open FoundationalLemmas.SphereLSpectrum (allLevels)

noncomputable section

namespace FoundationalLemmas.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, u} U} {R : LSpectrum 𝕃}
  (η : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) R.A.obj)
  (huniv : ∀ (Y : Spectrum.{u, u} (allLevels U))
    (f : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) Y.obj),
    ∃! φ : R.A ⟶ Y, ∀ V, (φ.hom.map V).comp (η.map V) = f.map V)

section Subspectrum

variable (P : ∀ V : allLevels U, Set (R.A.obj.space V))
  (hbase : ∀ V, R.A.obj.base V ∈ P V)
  (hpush : ∀ V W (h : V.1 ≤ W.1) x a, x ∈ P V → R.A.obj.structureMap V W h (x, a) ∈ P W)

/-- The points with a property that is stable under suspension, as a prespectrum. -/
def pointsWith : Prespectrum.{u, u} (allLevels U) where
  space V := P V
  base V := ⟨R.A.obj.base V, hbase V⟩
  structureMap V W h := ⟨fun p => ⟨R.A.obj.structureMap V W h (p.1.1, p.2),
      hpush V W h _ _ p.1.2⟩,
    ((R.A.obj.structureMap V W h).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  structureMap_base V W h a := Subtype.ext (R.A.obj.structureMap_base V W h a)
  structureMap_infty V W h x := Subtype.ext (R.A.obj.structureMap_infty V W h x.1)
  structureMap_self V x := Subtype.ext (R.A.obj.structureMap_self V x.1)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b :=
    Subtype.ext (R.A.obj.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x.1 a b)

/-- They form a spectrum when the property is reflected by the adjoint structure maps. -/
theorem isSpectrum_pointsWith
    (hlift : ∀ V W (h : V.1 ≤ W.1) x,
      (∀ a, R.A.obj.structureMap V W h (x, a) ∈ P W) → x ∈ P V) :
    Prespectrum.IsSpectrum (pointsWith P hbase hpush) := by
  intro V W h
  let incl : C(P W, R.A.obj.space W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hR := R.A.property V W h
  let J (φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
      ((pointsWith P hbase hpush).base W)) :
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (R.A.obj.base W) :=
    ⟨incl.comp φ.1, congrArg Subtype.val φ.2⟩
  have hJ : IsEmbedding J :=
    .of_comp (((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val
      ((ContinuousMap.isEmbedding_postcomp incl IsEmbedding.subtypeVal).comp
        IsEmbedding.subtypeVal)
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨?_, fun φ => ?_⟩
  · exact .of_comp (Prespectrum.continuous_adjointStructureMap _ V W h) hJ.continuous
      (hR.isEmbedding.comp IsEmbedding.subtypeVal :)
  · obtain ⟨x, hx⟩ := hR.surjective (J φ)
    have hmem : x ∈ P V := hlift V W h x fun a => by
      have e : R.A.obj.structureMap V W h (x, a) = (φ.1 a).1 :=
        congrArg (fun ψ : ContinuousMap.BasedMap _ _ => ψ.1 a) hx
      exact e ▸ (φ.1 a).2
    exact ⟨⟨x, hmem⟩, Subtype.ext (ContinuousMap.ext fun a =>
      Subtype.ext (congrArg (fun ψ : ContinuousMap.BasedMap _ _ => ψ.1 a) hx))⟩

end Subspectrum

include huniv in
/-- A property of points that holds at base points and at the unit, passes to suspensions and is
reflected by the adjoint structure maps holds at every point. -/
theorem unit_induction (P : ∀ V : allLevels U, Set (R.A.obj.space V))
    (hbase : ∀ V, R.A.obj.base V ∈ P V)
    (hpush : ∀ V W (h : V.1 ≤ W.1) x a, x ∈ P V → R.A.obj.structureMap V W h (x, a) ∈ P W)
    (hlift : ∀ V W (h : V.1 ≤ W.1) x,
      (∀ a, R.A.obj.structureMap V W h (x, a) ∈ P W) → x ∈ P V)
    (hunit : ∀ (V : allLevels U) (v : V.1),
      η.map V (OnePoint.some v, OnePoint.some 0) ∈ P V)
    (V : allLevels U) (x : R.A.obj.space V) : x ∈ P V := by
  let Q : Spectrum.{u, u} (allLevels U) :=
    ⟨pointsWith P hbase hpush, isSpectrum_pointsWith P hbase hpush hlift⟩
  have hmem : ∀ V p, η.map V p ∈ P V := by
    rintro V ⟨q, z⟩
    induction q using OnePoint.rec with
    | infty => exact η.map_infty V z ▸ hbase V
    | coe v =>
      induction z using OnePoint.rec with
      | infty => exact η.map_base V _ ▸ hbase V
      | coe z => exact (SphereLSpectrum.coe_eq_one z).symm ▸ hunit V v
  let f : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) Q.obj :=
    { map := fun V => ⟨fun p => ⟨η.map V p, hmem V p⟩, (η.map V).continuous.subtype_mk _⟩
      map_infty := fun V z => Subtype.ext (η.map_infty V z)
      map_base := fun V v => Subtype.ext (η.map_base V v)
      map_structureMap := fun V W h v a z => Subtype.ext (η.map_structureMap V W h v a z) }
  obtain ⟨φ, hφ, -⟩ := huniv Q f
  let incl : Q ⟶ R.A := ObjectProperty.homMk
    ⟨fun _ => ⟨Subtype.val, continuous_subtype_val⟩, fun _ => rfl, fun _ _ _ _ => rfl⟩
  have key : φ ≫ incl = 𝟙 R.A := hom_ext_unit η huniv fun W v =>
    congrArg Subtype.val (DFunLike.congr_fun (hφ W) (OnePoint.some v, OnePoint.some 0))
  have e : (φ.hom.map V x).1 = x := congrArg (fun ψ => ψ.hom.map V x) key
  exact e ▸ (φ.hom.map V x).2

include huniv in
/-- Functions into a spectrum that are based and commute with structure maps agree when they agree
on the unit. -/
theorem eq_of_unit {Z : Spectrum.{u, u} (allLevels U)}
    (F F' : ∀ V, R.A.obj.space V → Z.obj.space V)
    (hF : ∀ V, F V (R.A.obj.base V) = Z.obj.base V)
    (hF' : ∀ V, F' V (R.A.obj.base V) = Z.obj.base V)
    (hFs : ∀ V W (h : V.1 ≤ W.1) x a,
      F W (R.A.obj.structureMap V W h (x, a)) = Z.obj.structureMap V W h (F V x, a))
    (hF's : ∀ V W (h : V.1 ≤ W.1) x a,
      F' W (R.A.obj.structureMap V W h (x, a)) = Z.obj.structureMap V W h (F' V x, a))
    (hunit : ∀ (V : allLevels U) (v : V.1),
      F V (η.map V (OnePoint.some v, OnePoint.some 0)) =
        F' V (η.map V (OnePoint.some v, OnePoint.some 0)))
    (V : allLevels U) (x : R.A.obj.space V) : F V x = F' V x := by
  refine unit_induction η huniv (fun V => {x | F V x = F' V x})
    (fun V => (hF V).trans (hF' V).symm) (fun V W h x a hx => ?_) (fun V W h x hx => ?_) hunit V x
  · exact (hFs V W h x a).trans
      ((congrArg (fun y => Z.obj.structureMap V W h (y, a)) hx).trans (hF's V W h x a).symm)
  · exact (Z.property V W h).injective (Subtype.ext (ContinuousMap.ext fun a =>
      (hFs V W h x a).symm.trans ((hx a).trans (hF's V W h x a))))

end FoundationalLemmas.SAlgebra
