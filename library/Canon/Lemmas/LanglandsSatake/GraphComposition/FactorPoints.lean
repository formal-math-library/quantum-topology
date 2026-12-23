/-
Points of the disjoint union of Grassmannians by their submodules.
-/
import Canon.Lemmas.LanglandsSatake.GraphComposition.Submodule
import Canon.Lemmas.LanglandsStatement.Satake.AmbientPoints
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Quotient

/-!
# Points of the disjoint union of Grassmannians

A morphism to the disjoint union of the Grassmannians of `k^ι` through one of the Grassmannians
is given by the submodule of equations of its subspace.  Point and submodule determine one
another, base change extends the submodule, kernels of right invertible matrices are points, and
locally every point is one.

## Main definitions

* `LanglandsSatake.IsPointOf`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry LanglandsStatement Grassmannian

universe u v

namespace LanglandsSatake

variable {k : Type u} [CommRing k] {ι : Type u} [Fintype ι]

/-- The morphism `z` from `Spec A` to the disjoint union of the Grassmannians of `k^ι` is the point
of the subspace with equations `N`: it is the point of `N` in one of the Grassmannians. -/
def IsPointOf {A : Type u} [CommRing A] [Algebra k A]
    (z : Spec (CommRingCat.of A) ⟶ (latticeFactor k ι).left) (N : Submodule A (ι → A)) : Prop :=
  ∃ (d : Fin (Fintype.card ι + 1))
    (φ : {φ : Spec (CommRingCat.of A) ⟶ Grassmannian.scheme k ι d //
      φ ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A))}),
    (pointsEquiv k ι d A φ).1 = N ∧ z = φ.1 ≫ latticeFactorι k ι d

variable {A : Type u} [CommRing A] [Algebra k A]
  {z z' : Spec (CommRingCat.of A) ⟶ (latticeFactor k ι).left} {N N' : Submodule A (ι → A)}

/-- Such a point is one over `k`. -/
theorem IsPointOf.comp_hom (h : IsPointOf z N) :
    z ≫ (latticeFactor k ι).hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  obtain ⟨d, φ, -, rfl⟩ := h
  exact (Category.assoc _ _ _).trans ((congrArg (φ.1 ≫ ·) (latticeFactorι_hom k ι d)).trans φ.2)

/-- Base change extends the submodule. -/
theorem IsPointOf.map (h : IsPointOf z N) (B : Type u) [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] :
    IsPointOf (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ z) (extendSubmodule B N) := by
  obtain ⟨d, φ, rfl, rfl⟩ := h
  refine ⟨d, ⟨Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ φ.1, ?_⟩, ?_,
    (Category.assoc _ _ _).symm⟩
  · rw [Category.assoc, φ.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  · refine (pointsEquiv_map (IsScalarTower.toAlgHom k A B) φ
      (by
        change (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ φ.1) ≫ _ = _
        rw [Category.assoc, φ.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq])).trans ?_
    congr 1

/-- Two morphisms out of the spectrum of the zero ring agree. -/
theorem specHom_eq_of_subsingleton [Subsingleton A] {Y : Scheme.{u}}
    (f g : Spec (CommRingCat.of A) ⟶ Y) : f = g := by
  have : IsEmpty ↑(Spec (CommRingCat.of A)) := inferInstanceAs (IsEmpty (PrimeSpectrum A))
  exact (isInitialOfIsEmpty (X := Spec (CommRingCat.of A))).hom_ext f g

omit [Fintype ι] [Algebra k A] in
/-- Submodules over the zero ring agree. -/
theorem submodule_eq_of_subsingleton [Subsingleton A] (N N' : Submodule A (ι → A)) : N = N' :=
  Submodule.ext fun v => by simp [Subsingleton.elim v 0]

omit [Algebra k A] in
/-- A submodule is locally presented by matrices with one number of rows only. -/
theorem isLocallyPresented_unique [Nontrivial A] {d d' : ℕ} (h : IsLocallyPresented d N)
    (h' : IsLocallyPresented d' N) : d = d' := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  exact (h.quotient_properties.2.2 p).symm.trans (h'.quotient_properties.2.2 p)

/-- A submodule has one point. -/
theorem IsPointOf.unique (h : IsPointOf z N) (h' : IsPointOf z' N) : z = z' := by
  obtain hA | hA := subsingleton_or_nontrivial A
  · exact specHom_eq_of_subsingleton z z'
  obtain ⟨d, φ, hφ, rfl⟩ := h
  obtain ⟨d', φ', hφ', rfl⟩ := h'
  obtain rfl : d = d' := Fin.ext (isLocallyPresented_unique
    (hφ ▸ (pointsEquiv k ι d A φ).2) (hφ' ▸ (pointsEquiv k ι d' A φ').2))
  rw [(pointsEquiv k ι d A).injective (Subtype.ext (hφ.trans hφ'.symm))]

/-- A point has one submodule. -/
theorem IsPointOf.submodule_unique (h : IsPointOf z N) (h' : IsPointOf z N') : N = N' := by
  obtain hA | hA := subsingleton_or_nontrivial A
  · exact submodule_eq_of_subsingleton N N'
  obtain ⟨d, φ, rfl, rfl⟩ := h
  obtain ⟨d', φ', rfl, e⟩ := h'
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  obtain rfl : d = d' := latticeFactorι_eq k ι
    (congrArg (fun f : Spec (CommRingCat.of A) ⟶ (latticeFactor k ι).left => f p) e)
  rw [Subtype.ext ((cancel_mono (latticeFactorι k ι d)).1 e)]

omit [Algebra k A] in
/-- The kernel of a matrix with a right inverse is locally presented. -/
theorem isLocallyPresented_ker {m : ℕ} {P : Matrix (Fin m) ι A} {T : Matrix ι (Fin m) A}
    (hT : P * T = 1) : IsLocallyPresented m (LinearMap.ker P.mulVecLin) := fun p => by
  obtain ⟨J, hJ⟩ := exists_minor_notMem hT p.asIdeal p.isPrime.ne_top
  refine ⟨_, hJ, P.map (algebraMap A (Localization.Away (P.submatrix id J).det)), ⟨J, ?_⟩,
    extendSubmodule_ker hT _⟩
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- The point of a matrix with a unit maximal minor has the kernel as equations. -/
theorem pointsEquiv_chartPoint {d : ℕ} (M : Matrix (Fin d) ι A) (J : Fin d → ι)
    (h : IsUnit (M.submatrix id J).det) (hb : chartPoint (k := k) M J h ≫ toBase k ι d =
      Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    (pointsEquiv k ι d A ⟨_, hb⟩).1 = LinearMap.ker M.mulVecLin := by
  obtain ⟨S, hS⟩ := exists_rightInverse h
  refine Classifies.submodule_unique (pointsEquiv k ι d A ⟨_, hb⟩).2 (isLocallyPresented_ker hS)
    (classifies_pointsEquiv _) ?_
  intro B _ _ _ _ M' J' h' hM'
  rw [extendSubmodule_ker hS] at hM'
  have hu : IsUnit ((M.map (algebraMap A B)).submatrix id J).det := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact h.map _
  refine Eq.trans ?_ (chartPoint_eq_of_presents (k := k) (M := M.map (algebraMap A B))
    ⟨⟨J, hu⟩, rfl⟩ hM' hu h')
  exact point_map (IsScalarTower.toAlgHom k A B) M _ one_pos _

omit [Algebra k A] in
/-- The kernel of a matrix with a right inverse, its rows indexed by any finite type, is locally
presented. -/
theorem isLocallyPresented_ker_of_mul_eq_one {n : Type v} [Fintype n] [DecidableEq n]
    {P : Matrix n ι A} {T : Matrix ι n A} (h : P * T = 1) :
    IsLocallyPresented (Fintype.card n) (LinearMap.ker P.mulVecLin) := by
  let e := (Fintype.equivFin n).symm
  have he : P.submatrix e id * T.submatrix id e = 1 := by
    rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, h, Matrix.submatrix_one_equiv]
  have hker : LinearMap.ker (P.submatrix e id).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun hv => funext fun x => ?_, fun hv => funext fun x => congrFun hv (e x)⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    exact congrFun hv x
  exact hker ▸ isLocallyPresented_ker he

/-- The kernel of a matrix with a right inverse is the submodule of some point. -/
theorem exists_isPointOf_ker {n : Type v} [Fintype n] [DecidableEq n]
    {P : Matrix n ι A} {T : Matrix ι n A} (h : P * T = 1) :
    ∃ z : Spec (CommRingCat.of A) ⟶ (latticeFactor k ι).left,
      IsPointOf z (LinearMap.ker P.mulVecLin) := by
  obtain hA | hA := subsingleton_or_nontrivial A
  · refine ⟨_, 0, (pointsEquiv k ι _ A).symm
      ⟨LinearMap.ker P.mulVecLin, fun p => isEmptyElim p⟩, by rw [Equiv.apply_symm_apply], rfl⟩
  have hn : Fintype.card n ≤ Fintype.card ι := by
    refine card_le_of_surjective A P.mulVecLin fun w => ⟨T.mulVec w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  exact ⟨_, ⟨Fintype.card n, Nat.lt_succ_of_le hn⟩, (pointsEquiv k ι _ A).symm
    ⟨_, isLocallyPresented_ker_of_mul_eq_one h⟩, by rw [Equiv.apply_symm_apply], rfl⟩

/-- Near a point, a morphism into the union over `k` is the point of a kernel of a matrix with a
unit minor, and in any given neighbourhood. -/
theorem exists_away_isPointOf (z : Spec (CommRingCat.of A) ⟶ (latticeFactor k ι).left)
    (hz : z ≫ (latticeFactor k ι).hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (p : PrimeSpectrum A) :
    ∃ g ∉ p.asIdeal, ∃ (d : Fin (Fintype.card ι + 1))
      (M : Matrix (Fin d) ι (Localization.Away g)) (J : Fin d → ι)
      (h : IsUnit (M.submatrix id J).det),
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ z =
        chartPoint M J h ≫ latticeFactorι k ι d ∧
      IsPointOf (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ z)
        (LinearMap.ker M.mulVecLin) := by
  obtain ⟨d, w, hw⟩ := exists_latticeFactorι k ι (z p)
  obtain ⟨J, hJ⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_basicOpen_coordinate k ι d).ge (Set.mem_univ w))
  let j := Proj.awayι (grading k ι d) _ (coordinate_mem_grading J) one_pos ≫ latticeFactorι k ι d
  have hp : z p ∈ j.opensRange := by
    rw [Scheme.Hom.opensRange_comp, Proj.opensRange_awayι]
    exact ⟨w, hJ, hw⟩
  obtain ⟨_, ⟨g, rfl⟩, hpg, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
    |>.exists_subset_of_mem_open (a := p) (ou := (z ⁻¹ᵁ j.opensRange).isOpen) hp
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ z)
      ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    refine hsub ?_
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).le ⟨x, rfl⟩
  have hfac := IsOpenImmersion.lift_fac _ _ hrange
  have hbase : IsOpenImmersion.lift _ _ hrange ≫
      Proj.awayι (grading k ι d) _ (coordinate_mem_grading J) one_pos ≫ toBase k ι d =
        Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away g))) := by
    rw [← latticeFactorι_hom k ι d, ← Category.assoc (Proj.awayι _ _ _ _), ← Category.assoc]
    refine (congrArg (· ≫ (latticeFactor k ι).hom) hfac).trans ?_
    rw [Category.assoc, hz, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  obtain ⟨M, h, hM⟩ := exists_chartPoint_eq J (IsOpenImmersion.lift _ _ hrange) hbase
  have e : Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ z =
      chartPoint M J h ≫ latticeFactorι k ι d := by
    rw [← hM, Category.assoc]
    exact hfac.symm
  exact ⟨g, hpg, d, M, J, h, e, d, ⟨chartPoint M J h, point_toBase _ _ _ _⟩,
    pointsEquiv_chartPoint M J h _, e⟩

end LanglandsSatake
