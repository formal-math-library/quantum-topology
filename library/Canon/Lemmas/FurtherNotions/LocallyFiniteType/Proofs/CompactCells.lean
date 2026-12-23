import Canon.Bridge.Proofs.DerivedGeometry.CellExtensionPushout
import Canon.Bridge.Proofs.InfinityCat.Filtered.SpacesPointCompact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.UniversalArrowCompact
import Canon.Bridge.Proofs.InfinityCat.Presheaves.MapsOutUniversal
import Canon.Bridge.Proofs.InfinityCat.Sifted.Filtered
import Canon.Lemmas.DerivedGeometry.GroundModules
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TrivialCells
import Canon.Lemmas.DerivedGeometry.ProperPushforward.PushoutFiniteness
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PolynomialSiftedCompact

/-!
# Finitely many cells keep an algebra compact

Over a `ℚ`-algebra the polynomial algebras in finitely many variables are compact objects of the
infinity-category of commutative dg algebras.  Cells of degree `m + 1` are a cobase change of the
cells that bound free generators of degree `m`, and compact objects are closed under pushouts, so an
algebra stays compact when finitely many cells are attached to it.

See more: Lurie, *Higher algebra*, Section 7.2.4.

* `FurtherNotions.LocallyFiniteType.isCardinalCompact_polynomial`: polynomial algebras.
* `FurtherNotions.LocallyFiniteType.isCardinalCompact_ofCycles`: cells.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry
open DerivedGeometry.GroundModules (ground)

noncomputable section

namespace FurtherNotions.LocallyFiniteType

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Polynomial algebras in finitely many variables are compact. -/
theorem isCardinalCompact_polynomial (a : PolynomialAlgebraCat k) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0
      (CoherentNerve.vertexOf ((polynomialInclusion k).obj a) : (DGAlgebra k) _⦋0⦌) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory SSet.kanComplexNerve.{u} := SSet.quasicategory_kanComplexNerve
  have : ∀ R S : (semifreeAlgebras k).Obj, SSet.KanComplex (SimplicialCategory.sHom R S) :=
    fun R S => kanComplex_mapsUnderForms S.1 R.2
  obtain ⟨η, hη⟩ := CoherentNerve.exists_isUniversalArrow_mapsOutFunctor
    ((polynomialInclusion k).obj a)
  refine isCardinalCompact_of_isUniversalArrow hη (isCardinalCompact_point le_rfl)
    fun K hK p c hf hc => ?_
  exact (mapsToColimit_iff_isColimitCocone _ c).2
    (LanglandsSpectral.isColimitCocone_comp_of_isUniversalArrow_polynomial a hη hK
      (isSifted_of_isCardinalFiltered Cardinal.isRegular_aleph0 hf) (isColimitCocone_of_sset hc))

/-- Algebras joined by an invertible edge are compact together. -/
theorem isCardinalCompact_iff_of_isInvertibleEdge {R S : (DGAlgebra k) _⦋0⦌} {e : SSet.Edge R S}
    (he : InfinityCat.IsInvertibleEdge e) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 R ↔
      SSet.IsCardinalCompact.{u} Cardinal.aleph0 S := by
  have := quasicategory_dgAlgebra k
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 he)
  let θ := asIso (Truncated.HomotopyCategory.homMk e.toTruncated)
  exact ⟨isCardinalCompact_of_retract θ.symm.retract, isCardinalCompact_of_retract θ.retract⟩

attribute [local instance 2000] Preorder.smallCategory

variable {B B' : (semifreeAlgebras k).Obj}

/-- The cobase change of a cell extension of compact algebras along a map to a compact algebra is
compact. -/
theorem isCardinalCompact_push (E : CellExtension B.1) (φ : B.1 ⟶ B'.1)
    (hB : SSet.IsCardinalCompact.{u} Cardinal.aleph0 (algebraVertex B))
    (hE : SSet.IsCardinalCompact.{u} Cardinal.aleph0 (algebraVertex E.semifreeTotal))
    (hB' : SSet.IsCardinalCompact.{u} Cardinal.aleph0 (algebraVertex B')) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (algebraVertex (E.push φ).semifreeTotal) := by
  have := quasicategory_dgAlgebra k
  have hv : ∀ a b : Fin 2,
      (CoherentNerve.strictSquare (E.pushSquare φ)).app _ (unitSquareVertex a b) =
        algebraVertex ((E.pushSquare φ).obj (a, b)) := fun a b =>
    congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  have h := isCardinalCompact_corner.{u} (E.isPushoutSquare_pushSquare φ) fun a b hab => by
    rw [hv]
    fin_cases a <;> fin_cases b
    · exact hB
    · exact hB'
    · exact hE
    · exact absurd ⟨rfl, rfl⟩ hab
  rw [hv] at h
  exact h

/-- Compactness passes along maps that are bijective on homology. -/
theorem isCardinalCompact_iff_of_isHomologyBijective {R S : (semifreeAlgebras k).Obj}
    {f : R.1 ⟶ S.1} (hf : IsHomologyBijective f) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (algebraVertex R) ↔
      SSet.IsCardinalCompact.{u} Cardinal.aleph0 (algebraVertex S) :=
  isCardinalCompact_iff_of_isInvertibleEdge (hf.isInvertibleEdge_algebraEdge (R := R) (S := S))

/-- The extension of the ground ring by finitely many variables of degree zero is compact. -/
theorem isCardinalCompact_withVariables (σ : Type u) [Finite σ] :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (algebraVertex
      (CellExtension.withVariables (ground k).1 σ).semifreeTotal) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let q : groundAlgebra k ⟶ CommDGAlgCat.ofAlgebra k k := fromGround _
  have hq : ∀ a : k, q.hom.toAlgHom a = a := fun a => q.hom.toAlgHom.commutes a
  let r := CommDGAlgCat.ofAlgebraMap (k := k) (MvPolynomial.renameEquiv k e).toAlgHom
  have hr : Function.Bijective r.hom.toAlgHom := (MvPolynomial.renameEquiv k e).bijective
  let f : (CellExtension.withVariables (ground k).1 σ).total ⟶ (polynomialDGAlgebra k n).1 :=
    CellExtension.toPolynomial σ q ≫ r
  have hf : IsHomologyBijective f := by
    refine isHomologyBijective_of_surjective f
      (hr.2.comp (CellExtension.surjective_toPolynomial σ fun a => ⟨a, hq a⟩)) fun a ha hda => ?_
    obtain ⟨w, hw, hdw⟩ := CellExtension.toPolynomial_exists_primitive σ (q := q)
      (fun b hb _ => ⟨0, map_zero _, (map_zero _).trans ((hq b).symm.trans hb).symm⟩) a
      (hr.1 (ha.trans (map_zero r.hom.toAlgHom).symm)) hda
    exact ⟨w, (congrArg r.hom.toAlgHom hw).trans (map_zero _), hdw⟩
  refine (isCardinalCompact_iff_of_isHomologyBijective hf).2 ?_
  have h := isCardinalCompact_polynomial (k := k) ⟨n⟩
  exact h

/-- The ground ring is compact. -/
theorem isCardinalCompact_ground :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (algebraVertex (ground k)) := by
  let f : (ground k).1 ⟶ (polynomialDGAlgebra k 0).1 := fromGround _
  have hf : ∀ a : k, f.hom.toAlgHom a = MvPolynomial.C a := fun a => f.hom.toAlgHom.commutes a
  have hb : IsHomologyBijective f := isHomologyBijective_of_surjective f
    (fun x => (MvPolynomial.C_surjective (Fin 0) x).imp fun a ha => (hf a).trans ha)
    fun a ha _ => ⟨0, map_zero _, (map_zero _).trans (MvPolynomial.C_injective (Fin 0) k
      (((hf a).symm.trans ha).trans MvPolynomial.C_0.symm)).symm⟩
  exact (isCardinalCompact_iff_of_isHomologyBijective hb).2 (isCardinalCompact_polynomial ⟨0⟩)

open TrivialCells in
/-- Cells of degree `m + 1` attached along cycles are a cobase change of the cells that bound free
generators of degree `m`. -/
theorem exists_push_top_eq {R : CommDGAlgCat.{u} k} {ι : Type u} {m : ℕ}
    {z : ι → R.obj.carrier} (hz : ∀ i, z i ∈ R.obj.deg (((m + 1 : ℕ) : ℤ) - 1))
    (hdz : ∀ i, R.obj.d (z i) = 0) :
    ∃ φ : (bottom (groundAlgebra k) (fun _ : ι => m)).total ⟶ R,
      (top (groundAlgebra k) (fun _ : ι => m)).push φ =
        CellExtension.ofCycles R (fun _ => m + 1) z hz hdz := by
  have hz' : ∀ i, z i ∈ R.obj.deg (m : ℤ) := fun i => by simpa using hz i
  let φ : (bottom (groundAlgebra k) (fun _ : ι => m)).total ⟶ R :=
    CellExtension.liftCycles (fun _ => m) 0 _ _ (fromGround R) (y := z) hz'
      fun i => (hdz i).trans (map_zero _).symm
  refine ⟨φ, ?_⟩
  unfold top CellExtension.push CellExtension.ofCycles
  congr 1
  funext i
  refine (CellExtension.pushCoeff_coeff _ φ _).trans ?_
  refine congrArg (FreeExtension.monomial R _ 0) ?_
  exact CellExtension.lift_gen (E := bottom (groundAlgebra k) fun _ : ι => m) _ _ _ i

/-- **Finitely many cells of one degree keep an algebra compact.** -/
theorem isCardinalCompact_ofCycles (m : ℕ) {ι : Type u} [Finite ι] {R : (semifreeAlgebras k).Obj}
    (hR : SSet.IsCardinalCompact.{u} Cardinal.aleph0 (algebraVertex R)) {z : ι → R.1.obj.carrier}
    (hz : ∀ i, z i ∈ R.1.obj.deg ((m : ℤ) - 1)) (hdz : ∀ i, R.1.obj.d (z i) = 0) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0
      (algebraVertex (CellExtension.ofCycles R.1 (fun _ => m) z hz hdz).semifreeTotal) := by
  induction m generalizing R with
  | zero =>
    obtain rfl : z = fun _ => 0 := funext fun i =>
      (Submodule.mem_bot k).1 (R.2.deg_eq_bot (((0 : ℕ) : ℤ) - 1) (by simp) ▸ hz i)
    have h := isCardinalCompact_push (CellExtension.withVariables (ground k).1 ι)
      (fromGround R.1) isCardinalCompact_ground (isCardinalCompact_withVariables ι) hR
    rw [CellExtension.push_withVariables] at h
    exact h
  | succ m ih =>
    obtain ⟨φ, hφ⟩ := exists_push_top_eq hz hdz
    have hb := ih (R := ground k) isCardinalCompact_ground (z := 0) (fun _ => zero_mem _)
      (fun _ => map_zero _)
    obtain ⟨e, -, ⟨I⟩⟩ := TrivialCells.exists_invStruct (ground k) (fun _ : ι => m)
    have h := isCardinalCompact_push (B := (TrivialCells.bottom (ground k).1
      (fun _ : ι => m)).semifreeTotal) (TrivialCells.top (ground k).1 (fun _ : ι => m)) φ hb
      ((isCardinalCompact_iff_of_isInvertibleEdge (e := e)
        ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩).1 isCardinalCompact_ground) hR
    rw [hφ] at h
    exact h

end FurtherNotions.LocallyFiniteType
