import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinUniversal
import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelComparison
import Canon.Lemmas.DerivedGeometry.EtaleLift.VariableZeroHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.MixedFibrePower
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.ChartCover

/-!
# Points of affine space over the algebras under a given one

The dg algebras under `R` with `m` points of affine space are the dg algebras under the polynomials
over `R` in the coordinates of the points.  If `R` itself has a point, the `m` points agree with it
in the de Rham prestack where the differences of the coordinates are nilpotent, and the Koszul
algebras of the powers of these differences are flat over `R`.

## Main definitions and results

* `DerivedGeometry.SpacePoints.pointCopy`, `DerivedGeometry.SpacePoints.familyObject`;
* `DerivedGeometry.SpacePoints.existsUnique_restrictSlice_pointHom`: families of points;
* `DerivedGeometry.SpacePoints.sliceVertex_mem_mixedImage_iff`: agreeing points;
* `DerivedGeometry.SpacePoints.isFlatMap_toAdjoinVariables_comp_koszulStage`: flatness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat InfinityCat CoherentNerve
open SimplicialCategory (sHom homEquiv')

noncomputable section

namespace DerivedGeometry.SpacePoints

open DGExamples (polynomialDesc polynomialDesc_X polynomial_hom_ext)

section Families

variable {k : Type u} [CommRing k] (R : CommDGAlgCat.{u} k) (n m : ℕ)

/-- The coordinates of one of `m` points, as a map to the polynomials over an algebra. -/
def pointCopy (a : Fin m) : (polynomialDGAlgebra k n).1 ⟶ adjoinVariables R (Fin (m * n)) :=
  polynomialDesc fun i => adjoinedVariable R _ (finProdFinEquiv (a, i))

/-- The coordinates of the point are variables. -/
theorem zeroCyclesMap_pointCopy (a : Fin m) (i : Fin n) :
    zeroCyclesMap (pointCopy R n m a) (polynomialCoordinate k n i) =
      adjoinedVariable R _ (finProdFinEquiv (a, i)) :=
  Subtype.ext (polynomialDesc_X _ i)

variable {R n m}

/-- A map from the polynomials over `R` in the coordinates of `m` points is known on `R` and on the
points. -/
theorem adjoinVariables_hom_ext_pointCopy {T : CommDGAlgCat.{u} k}
    {g h : adjoinVariables R (Fin (m * n)) ⟶ T}
    (h₀ : toAdjoinVariables R _ ≫ g = toAdjoinVariables R _ ≫ h)
    (hp : ∀ a, pointCopy R n m a ≫ g = pointCopy R n m a ≫ h) : g = h := by
  refine adjoinVariables_hom_ext h₀ fun s => ?_
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective s
  rw [← zeroCyclesMap_pointCopy]
  exact Subtype.ext (congrArg (fun f => f.hom.toAlgHom (polynomialCoordinate k n i).1) (hp a))

/-- **Maps from the polynomials over `R` in the coordinates of `m` points.** -/
theorem exists_desc_pointCopy {T : CommDGAlgCat.{u} k} (g : R ⟶ T)
    (p : Fin m → ((polynomialDGAlgebra k n).1 ⟶ T)) :
    ∃ h, toAdjoinVariables R (Fin (m * n)) ≫ h = g ∧ ∀ a, pointCopy R n m a ≫ h = p a := by
  obtain ⟨h, h₀, hp⟩ := exists_desc_adjoinVariables g fun s : Fin (m * n) =>
    zeroCyclesMap (p (finProdFinEquiv.symm s).1)
      (polynomialCoordinate k n (finProdFinEquiv.symm s).2)
  refine ⟨h, h₀, fun a => polynomial_hom_ext fun i => ?_⟩
  refine (congrArg (fun z => h.hom.toAlgHom z) (polynomialDesc_X _ i)).trans
    ((congrArg Subtype.val (hp (finProdFinEquiv (a, i)))).trans ?_)
  rw [Equiv.symm_apply_apply]
  rfl

end Families

section Slices

/-- The vertex of a map, restricted along a map. -/
theorem restrictSlice_sliceVertex_homOfMap {k : Type u} [CommRing k]
    {X Y Z : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) :
    (restrictSlice (homOfMap (X := X) (Y := Y) f)).app _
      (sliceVertex (homOfMap (X := Y) (Y := Z) g)) =
        sliceVertex (homOfMap (X := X) (Y := Z) (f ≫ g)) :=
  (restrictSlice_sliceVertex _ _).trans (congrArg sliceVertex (homOfMap_comp f g).symm)

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : (semifreeAlgebras k).Obj) (n m : ℕ)

/-- The polynomials over an algebra in the coordinates of `m` points. -/
abbrev familyObject : (semifreeAlgebras k).Obj :=
  ⟨adjoinVariables R.1 (Fin (m * n)), isSemifree_adjoinVariables R.2 _⟩

/-- The constants of the polynomials. -/
abbrev constantsHom : R ⟶ familyObject R n m :=
  homOfMap (Y := familyObject R n m) (toAdjoinVariables R.1 _)

/-- One of the points. -/
abbrev pointHom (a : Fin m) : polynomialObject k n ⟶ familyObject R n m :=
  homOfMap (X := polynomialObject k n) (Y := familyObject R n m) (pointCopy R.1 n m a)

/-- **Algebras under `R` with `m` points** are algebras under the polynomials over `R`. -/
theorem existsUnique_restrictSlice_pointHom (d : SimplexCategoryᵒᵖ) (a : (underSlice R).obj d)
    (x : Fin m → (underSlice (polynomialObject k n)).obj d)
    (hx : ∀ i, (altSlice.forget _).app d (x i) = (altSlice.forget _).app d a) :
    ∃! z : (underSlice (familyObject R n m)).obj d,
      (restrictSlice (constantsHom R n m)).app d z = a ∧
        ∀ i, (restrictSlice (pointHom R n m i)).app d z = x i := by
  have hr (y : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) :
      Subsingleton ((sHom (polynomialObject k 0) y).obj d) :=
    ⟨fun a b => (mapsUnderFormsEquiv _ y.1 d).injective (polynomial_hom_ext fun i => i.elim0)⟩
  let σ (o : Option (Fin m)) : (semifreeAlgebras k).Obj := o.elim R fun _ => polynomialObject k n
  let p (o : Option (Fin m)) : σ o ⟶ familyObject R n m :=
    match o with
    | none => constantsHom R n m
    | some a => pointHom R n m a
  have hp (y : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) :
      Function.Bijective fun (x : (sHom (familyObject R n m) y).obj d) o =>
        sComp (constSimplex (p o) d) x := by
    let e := mapsUnderFormsEquiv (adjoinVariables R.1 (Fin (m * n))) y.1 d
    have h₀ (x : (sHom (familyObject R n m) y).obj d) :=
      mapsUnderFormsEquiv_constSimplex_sComp (Y := familyObject R n m)
        (toAdjoinVariables R.1 _) y d x
    have h₁ (i) (x : (sHom (familyObject R n m) y).obj d) :=
      mapsUnderFormsEquiv_constSimplex_sComp (X := polynomialObject k n)
        (Y := familyObject R n m) (pointCopy R.1 n m i) y d x
    refine ⟨fun x x' h => e.injective (adjoinVariables_hom_ext_pointCopy ?_ fun i => ?_),
      fun w => ?_⟩
    · exact (h₀ x).symm.trans ((congrArg _ (congrFun h none)).trans (h₀ x'))
    · exact (h₁ i x).symm.trans ((congrArg _ (congrFun h (some i))).trans (h₁ i x'))
    · obtain ⟨h, hR, hP⟩ := exists_desc_pointCopy (mapsUnderFormsEquiv R.1 y.1 d (w none))
        fun i => mapsUnderFormsEquiv (polynomialDGAlgebra k n).1 y.1 d (w (some i))
      refine ⟨e.symm h, funext fun o => ?_⟩
      cases o with
      | none =>
        refine (mapsUnderFormsEquiv R.1 y.1 d).injective ((h₀ _).trans ?_)
        exact (congrArg _ (e.apply_symm_apply h)).trans hR
      | some i =>
        refine (mapsUnderFormsEquiv (polynomialDGAlgebra k n).1 y.1 d).injective ((h₁ i _).trans ?_)
        exact (congrArg _ (e.apply_symm_apply h)).trans (hP i)
  obtain ⟨d⟩ := d
  let u (o : Option (Fin m)) : Δ[d.len] ⟶ underSlice (σ o) :=
    match o with
    | none => yonedaEquiv.symm a
    | some i => yonedaEquiv.symm (x i)
  obtain ⟨e, he, heu⟩ := existsUnique_lift_restrictSlice_coproduct
    (fun o => homOfMap (X := polynomialObject k 0) (Y := σ o) (polynomialDesc fun i => i.elim0))
    hr p hp
    (v := yonedaEquiv.symm ((altSlice.forget _).app _ a)) u fun o => yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      cases o with
      | none => exact congrArg _ (yonedaEquiv.apply_symm_apply a)
      | some i => exact (congrArg _ (yonedaEquiv.apply_symm_apply (x i))).trans (hx i))
  have key {r : (semifreeAlgebras k).Obj} (p : r ⟶ familyObject R n m)
      (e : Δ[d.len] ⟶ underSlice (familyObject R n m)) (u : (underSlice r).obj (op d)) :
      e ≫ restrictSlice p = yonedaEquiv.symm u ↔
        (restrictSlice p).app _ (yonedaEquiv e) = u := by
    rw [Equiv.eq_symm_apply, SSet.yonedaEquiv_comp]
  refine ⟨yonedaEquiv e, ⟨(key _ e _).1 (he none), fun i => (key _ e _).1 (he (some i))⟩,
    fun z hz => yonedaEquiv.symm_apply_eq.1 (heu (yonedaEquiv.symm z) fun o => ?_)⟩
  cases o with
  | none => exact (key _ _ _).2 ((congrArg _ (yonedaEquiv.apply_symm_apply z)).trans hz.1)
  | some i => exact (key _ _ _).2 ((congrArg _ (yonedaEquiv.apply_symm_apply z)).trans (hz.2 i))

end Slices

section Differences

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

/-- The differences between the coordinates of `m` points and those of a given one. -/
def familyDifference {R : CommDGAlgCat.{u} k} (ι : (polynomialDGAlgebra k n).1 ⟶ R) (m : ℕ)
    (s : Fin (m * n)) : zeroCycles (adjoinVariables R (Fin (m * n))) :=
  adjoinedVariable R _ s - zeroCyclesMap (toAdjoinVariables R _)
    (zeroCyclesMap ι (polynomialCoordinate k n (finProdFinEquiv.symm s).2))

variable {φ : underSlice (polynomialObject k n) ⟶
    (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1})}
  (hφ : φ ≫ Prestack.dgPoints.algebra _ = altSlice.forget _)
  (hφ₀ : φ.app _ (sliceVertex (𝟙 (polynomialObject k n))) = affineSpaceChart k n)

include hφ hφ₀ in
/-- **Points agree with a given one where the differences of the coordinates are nilpotent.** -/
theorem sliceVertex_mem_mixedImage_iff {R : (semifreeAlgebras k).Obj}
    (ι : (polynomialDGAlgebra k n).1 ⟶ R.1) {U : SSet.{u + 1}}
    {s : U ⟶ underSlice (polynomialObject k n)} {t : underSlice R ⟶ U}
    (hts : t ≫ s = restrictSlice (homOfMap (X := polynomialObject k n) (Y := R) ι))
    {m : SimplexCategory} {Z : (semifreeAlgebras k).Obj} (g : familyObject R n m.len ⟶ Z) :
    sliceVertex g ∈ mixedImage φ s t (restrictSlice (constantsHom R n m.len))
        (fun a => restrictSlice (pointHom R n m.len a)) ↔
      ∀ f ∈ List.ofFn (familyDifference ι m.len), IsNilpotent
        (ReducedPoints.mapsClass (S := Z.1) (homEquiv' _ Z g) (𝟙 _) f) := by
  obtain ⟨γ, rfl⟩ : ∃ γ, homOfMap γ = g := ⟨_, homOfMap_underlyingAlgMap g⟩
  have h (a : Fin m.len) := restrictSlice_sliceVertex_homOfMap (X := polynomialObject k n)
    (Y := familyObject R n m.len) (pointCopy R.1 n m.len a) γ
  have h₀ : (restrictSlice (constantsHom R n m.len) ≫ t ≫ s).app _ (sliceVertex (homOfMap γ)) =
      sliceVertex (homOfMap (X := polynomialObject k n) (Y := Z)
        (ι ≫ toAdjoinVariables R.1 _ ≫ γ)) := by
    rw [hts]
    exact (congrArg ((restrictSlice (homOfMap (X := polynomialObject k n) (Y := R) ι)).app _)
      (restrictSlice_sliceVertex_homOfMap (Y := familyObject R n m.len) (toAdjoinVariables R.1 _)
        γ)).trans (restrictSlice_sliceVertex_homOfMap (X := polynomialObject k n) ι _)
  obtain ⟨e₀, he₀⟩ := exists_edge_cover hφ hφ₀ (Z := Z) (ι ≫ toAdjoinVariables R.1 _ ≫ γ)
  choose e he using fun a => exists_edge_cover hφ hφ₀ (pointCopy R.1 n m.len a ≫ γ)
  have key (a : Fin m.len) := eq_iff e₀ he₀ (e a) (he a)
  have hd (s : Fin (m.len * n)) :=
    isNilpotent_mapsClass_homOfMap_iff γ (familyDifference ι m.len s)
  rw [List.forall_mem_ofFn_iff, forall_congr' hd]
  change (∀ a, φ.app _ ((restrictSlice (pointHom R n m.len a)).app _ (sliceVertex (homOfMap γ))) =
    φ.app _ ((restrictSlice (constantsHom R n m.len) ≫ t ≫ s).app _
      (sliceVertex (homOfMap γ)))) ↔ _
  simp only [h, h₀]
  have hs (a : Fin m.len) (i : Fin n) : zeroCyclesMap γ (familyDifference ι m.len
      (finProdFinEquiv (a, i))) = zeroCyclesMap (pointCopy R.1 n m.len a ≫ γ)
        (polynomialCoordinate k n i) - zeroCyclesMap (ι ≫ toAdjoinVariables R.1 _ ≫ γ)
          (polynomialCoordinate k n i) := by
    rw [familyDifference, Equiv.symm_apply_apply, map_sub, ← zeroCyclesMap_pointCopy]
    rfl
  refine ⟨fun H s => ?_, fun H a => ((key a).2 fun i => ?_).symm⟩
  · obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective s
    rw [hs]
    exact (key a).1 (H a).symm i
  · rw [← hs]
    exact H _

/-- **The Koszul algebras of powers of the differences are flat.** -/
theorem isFlatMap_toAdjoinVariables_comp_koszulStage {R : CommDGAlgCat.{u} k}
    (hR : ∀ q ≠ 0, Subsingleton (R.homologyModule q)) (ι : (polynomialDGAlgebra k n).1 ⟶ R)
    (m N : ℕ) : IsFlatMap (toAdjoinVariables R (Fin (m * n)) ≫
      (koszulStage (List.ofFn (familyDifference ι m))).base.app (op N)) := by
  refine isFlatMap_koszulStage hR
    (fun q hq => subsingleton_homologyModule_adjoinVariables _ (hR q hq)) ?_ N
  exact (MvPolynomial.bijective_eval₂Hom_sub (fun s : Fin (m * n) => CommDGAlgCat.toZeroHomology _
    (zeroCyclesMap ι (polynomialCoordinate k n (finProdFinEquiv.symm s).2)))
      (bijective_eval₂Hom_adjoinedVariable R _) :)

end Differences

end DerivedGeometry.SpacePoints
