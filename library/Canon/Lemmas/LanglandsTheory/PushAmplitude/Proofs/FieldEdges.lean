import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyDetection
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality
import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.SmoothChart
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound

/-!
# Edges of dg points over fields

A map of semifree algebras from one with homology in degree zero alone to a field algebra is flat
when it is injective on homology in degree zero.  So vanishing of the homology of a sheaf in one
degree passes along such maps of dg points, and between field algebras it also descends.  Every
map from the homology of degree zero of a semifree algebra to a field is induced by a map to the
resolution of the field.

## Main results

* `LanglandsTheory.isFlatMap_of_injective`: flatness.
* `LanglandsTheory.forall_homologyVanishes_iff_of_fieldEdge`: vanishing along maps between fields.
* `LanglandsTheory.exists_map_resolvedAlgebra`: maps to resolutions.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry

noncomputable section

namespace LanglandsTheory

/-- An injective map of rings into a field is flat. -/
theorem flat_of_injective_of_isField {A L : Type*} [CommRing A] [CommRing L] (f : A →+* L)
    (hL : IsField L) (hf : Function.Injective f) : f.Flat := by
  let _ : Field L := hL.toField
  have : IsDomain A := hf.isDomain f
  algebraize [f]
  let _ : Algebra (FractionRing A) L := (IsFractionRing.lift hf : FractionRing A →+* L).toAlgebra
  have : IsScalarTower A (FractionRing A) L :=
    .of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hf x).symm
  have : Module.Flat A (FractionRing A) := IsLocalization.flat _ (nonZeroDivisors A)
  exact Module.Flat.trans A (FractionRing A) L

variable {k : Type u} [Field k] [CharZero k] {P R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [CharZero k] in
/-- A map of a field algebra is injective on homology in degree zero. -/
theorem injective_zeroHomologyMap (f : R.1 ⟶ S.1) (hR : IsFieldAlgebra R)
    (hS : IsFieldAlgebra S) : Function.Injective (zeroHomologyMap f) := by
  let _ : Field R.1.zeroHomology := hR.1.toField
  let _ : Field S.1.zeroHomology := hS.1.toField
  exact (zeroHomologyMap f).toRingHom.injective

omit [CharZero k] in
/-- **A map into a field algebra that is injective on `H₀` is flat**, when its source has
homology in degree zero alone. -/
theorem isFlatMap_of_injective (f : P.1 ⟶ R.1)
    (hP : ∀ n : ℤ, n ≠ 0 → Subsingleton (P.1.homologyModule n)) (hR : IsFieldAlgebra R)
    (hf : Function.Injective (zeroHomologyMap f)) : IsFlatMap f := by
  refine isFlatMap_of_subsingleton f (flat_of_injective_of_isField _
    ((zeroClassEquiv R.1).symm.toMulEquiv.isField hR.1) fun a b h => ?_) hP hR.2
  obtain ⟨a, rfl⟩ := (zeroClassEquiv P.1).surjective a
  obtain ⟨b, rfl⟩ := (zeroClassEquiv P.1).surjective b
  rw [← zeroClassEquiv_zeroHomologyMap, ← zeroClassEquiv_zeroHomologyMap] at h
  exact congrArg _ (hf ((zeroClassEquiv R.1).injective h))

variable {Y : Prestack k} (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
  {x y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- **Vanishing of homology is the same at both ends of a map of dg points over fields.** -/
theorem forall_homologyVanishes_iff_of_fieldEdge (e : Edge x y)
    (hx : (Prestack.dgPoints.algebra Y).app _ x = algebraVertex R)
    (hy : (Prestack.dgPoints.algebra Y).app _ y = algebraVertex S)
    (hR : IsFieldAlgebra R) (hS : IsFieldAlgebra S) (n : ℤ) :
    (∀ a, ((Prestack.valueTuple Y F x).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((Prestack.valueTuple Y F y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R', S', φ, hφ⟩ := exists_eq_algebraEdge ((Prestack.dgPoints.algebra Y).app _ e.edge)
  obtain rfl : R' = R := by
    refine congrArg algebraOf (a₁ := algebraVertex R') (a₂ := algebraVertex R) ?_
    rw [← hx, ← (algebraEdge φ).src_eq, ← hφ, ← SSet.δ_naturality_apply]
    exact congrArg ((Prestack.dgPoints.algebra Y).app _) e.src_eq
  obtain rfl : S' = S := by
    refine congrArg algebraOf (a₁ := algebraVertex S') (a₂ := algebraVertex S) ?_
    rw [← hy, ← (algebraEdge φ).tgt_eq, ← hφ, ← SSet.δ_naturality_apply]
    exact congrArg ((Prestack.dgPoints.algebra Y).app _) e.tgt_eq
  have hflat := isFlatMap_of_injective φ hR.2 hS (injective_zeroHomologyMap φ hR hS)
  refine ⟨Prestack.homologyVanishes_of_flatEdge F e hflat hφ, fun h => ?_⟩
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F hx
  rw [← e.tgt_eq] at h
  have hb := (Prestack.forall_homologyVanishes_valueTuple_iff F φ hφ
    (e.src_eq.symm ▸ hM) n).1 h
  have hM' : M.toDGModule.HomologyVanishes n := by
    refine SemifreeModule.homologyVanishes_of_baseChange (fun _ : PUnit.{1} => φ)
      (fun _ => hflat) (fun p => ⟨⟨⟩, ?_⟩) M fun _ => hb
    let _ : Field R'.1.zeroHomology := hR.1.toField
    let _ : Field S'.1.zeroHomology := hS.1.toField
    exact ⟨⊥, Subsingleton.elim _ p⟩
  rw [hM]
  exact fun _ => hM'

omit [CharZero k] in
/-- The resolution of a field is a field algebra. -/
theorem isFieldAlgebra_resolvedAlgebra [Algebra ℚ k] (L : Type u) [Field L] [Algebra k L] :
    IsFieldAlgebra (resolvedAlgebra (ofAlgebra k L)) := by
  refine ⟨(AlgEquiv.ofBijective (zeroHomologyProj (k := k) L)
    (bijective_zeroHomologyProj L)).toMulEquiv.isField (Field.toIsField L), fun n hn => ?_⟩
  have h := subsingleton_homologyModule_ofAlgebra k L hn
  exact (isHomologyBijective_of_surjective _ (surjective_resolutionProj _ fun i hi x hx =>
    eq_zero_of_mem_degreeZeroDeg hi.ne hx) (resolutionProj_exists_primitive _)
    |>.bijective_homologyModuleMap n).1.subsingleton

omit [CharZero k] in
/-- **Every map from `H₀` of a semifree algebra to an algebra lifts to the resolution.** -/
theorem exists_map_resolvedAlgebra [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    {L : Type u} [CommRing L] [Algebra k L] (χ : R.1.zeroHomology →ₐ[k] L) :
    ∃ f : R.1 ⟶ (resolvedAlgebra (ofAlgebra k L)).1,
      (zeroHomologyProj L).comp (zeroHomologyMap f) = χ := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  obtain ⟨f, hf⟩ := G.exists_lift (B := semifreeResolution (ofAlgebra k L))
    (fun _ : PUnit.{1} => resolutionProj _) (fun _ => G.toOfAlgebra χ)
    (fun i => by
      obtain ⟨b, hb, e⟩ := CellExtension.Factorization.exists_proj_eq
        (fromGround (ofAlgebra k L)) (fun _ hm _ hc => eq_zero_of_mem_degreeZeroDeg hm.ne hc) _
        _ ((G.toOfAlgebra χ).hom.map_mem (G.gen_mem i))
      exact ⟨b, hb, fun _ => e⟩)
    fun m b hb hb₀ hdb => by
      obtain ⟨c, hc, hc₀, hdc⟩ := CellExtension.Factorization.exists_primitive
        (fromGround (ofAlgebra k L)) groundAlgebra_deg_eq_zero _ b hb (hb₀ ⟨⟩) hdb
      exact ⟨c, sub_add_cancel (m : ℤ) 1 ▸ hc, fun _ => hc₀, hdc⟩
  refine ⟨f, AlgHom.ext fun t => ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
  refine (congrArg (fun g : R.1 ⟶ ofAlgebra k L => g.hom.toAlgHom z.1) (hf ⟨⟩)).trans
    (congrArg χ ?_)
  exact congrArg R.1.toZeroHomology (Subtype.ext (DirectSum.decompose_of_mem_same _ z.2.1))

end LanglandsTheory

end
