import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Detection
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldEdges
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.SemifreeFibres

/-!
# Smooth quasi-finite charts and bounds at field points

For a crystal on a prestack in groupoids with isomorphism algebras, vanishing of the homology in
one degree at all smooth quasi-finite charts that avoid a set `Z` passes to every dg point over a
field whose point has, after an extension, a model of finite type avoiding `Z`: a smooth chart
domain reaches the field injectively, so by a flat map.  Conversely the bound at field points
gives the bound at every dg point over a Noetherian algebra without higher homology, so at every
chart.

## Main results

* `LanglandsTheory.forall_homologyVanishes_of_charts`: from charts to field points, in one degree;
* `LanglandsTheory.fieldBound_of_charts`: from charts to the bound at field points;
* `LanglandsTheory.forall_homologyVanishes_of_fieldBound`: from field points to Noetherian points;
* `LanglandsTheory.valueVanishes_of_fieldBound`: from field points to charts.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

section Converse

variable {Y : Prestack k}

/-- **A bound at field points holds at every dg point over a Noetherian algebra without higher
homology.** -/
theorem forall_homologyVanishes_of_fieldBound {m : ℤ}
    {F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (hF : fieldBound Y m (SSet.hoObj F))
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} [IsNoetherianRing R.1.zeroHomology]
    (hd : ∀ q : ℤ, q ≠ 0 → Subsingleton (R.1.homologyModule q))
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra Y).app _ y = algebraVertex R) {n : ℤ} (hn : m < n) :
    ∀ a, ((Prestack.valueTuple Y F y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F hy
  rw [hM]
  refine fun _ => homologyVanishes_of_fieldAlgebras R (fun q hq x hx => ?_) M
    (fun S φ hS j hj => ?_) hn
  · have := hd q hq
    exact (toHomologyModule_eq_zero_iff ⟨x, hx⟩).1 (Subsingleton.elim _ _)
  obtain ⟨e, he₁, he⟩ := Prestack.exists_edge_of_algebraEdge φ hy
  refine (Prestack.forall_homologyVanishes_valueTuple_iff F φ he (he₁.symm ▸ hM) j).1
    ((fieldBound_hoObj_iff F).1 hF S _ ?_ hS j hj)
  rw [SSet.δ_naturality_apply, he]
  exact (algebraEdge φ).tgt_eq

end Converse

variable {X : ClassicalPrestack k}

/-- **A bound at field points holds at every smooth quasi-finite chart.** -/
theorem valueVanishes_of_fieldBound [IsAlgClosed k] {m : ℤ}
    {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} (hF : fieldBound X.deRham m (SSet.hoObj F))
    {d : ℕ} {z : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : IsSmoothQuasiFiniteChart X d z) {n : ℤ} (hn : m < n) : ValueVanishes X F z n := by
  obtain ⟨R, hR⟩ : ∃ R, (Prestack.dgPoints.algebra X.deRham).app _ z = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have h := hz.1
  rw [hR] at h
  change IsSmoothIntegralOfDimension R.1 d at h
  have : Algebra.Smooth k R.1.zeroHomology := h.smooth
  have : IsNoetherianRing R.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  unfold ValueVanishes
  rw [tupleOf_sectionValue]
  exact forall_homologyVanishes_of_fieldBound hF h.discrete hR hn

/-- A map out of a reduced `H₀` that is injective on reduced components is injective on `H₀`. -/
theorem injective_zeroHomologyMap_of_reducedComponents
    {P R : {R : CommDGAlgCat.{u} k // IsSemifree R}} [IsReduced P.1.zeroHomology] (φ : P.1 ⟶ R.1)
    (r : reducedComponents P ⟶ reducedComponents R)
    (hr : ∀ z, r.hom (toReducedComponents P z) = toReducedComponents R (zeroCyclesMap φ z))
    (hinj : Function.Injective r.hom) : Function.Injective (zeroHomologyMap φ) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨eP, heP⟩ := exists_zeroHomology_reducedComponents P
  obtain ⟨eR, heR⟩ := exists_zeroHomology_reducedComponents R
  have h0 : toReducedComponents R (zeroCyclesMap φ z) = 0 := by
    rw [← heR]
    exact (congrArg (fun t => eR (Ideal.Quotient.mk _ t)) ha).trans (by simp)
  have h1 : Ideal.Quotient.mk (nilradical P.1.zeroHomology) (P.1.toZeroHomology z) = 0 := by
    refine eP.injective ((heP z).trans ?_)
    rw [map_zero]
    exact hinj ((hr z).trans (h0.trans (map_zero r.hom).symm))
  exact IsReduced.eq_zero _ (mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1))

/-- **Vanishing in one degree under a smooth quasi-finite point**, at the field points that it
reaches injectively. -/
theorem forall_homologyVanishes_of_fieldChart [IsAlgClosed k]
    (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) {Z : Set X.obj} {n : ℤ} {b : X.obj}
    (hF : ∀ (d : ℕ) z, ringKrullDim (X.p.obj b) = d → IsSmoothQuasiFiniteChart X d z →
      AvoidsPoints X (deRhamPointObject X z) Z → ValueVanishes X F z n)
    [Algebra.Smooth k (X.p.obj b)] [IsDomain (X.p.obj b)]
    (hfin : HasFiniteRationalFibres X b) (havoid : AvoidsPoints X b Z)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R)
    (φ : b ⟶ ClassicalPrestack.classicalPointAt y)
    (hφ : Function.Injective (X.p.map φ).hom) :
    ∀ a, ((Prestack.valueTuple X.deRham F y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨ε, hε⟩ := exists_resolution_reducedComponents (X.p.obj b)
  obtain ⟨d, z, m, hb, hza, hm, hchart, hzZ⟩ := exists_chart hfin havoid ε
  have hobj : X.p.obj (ClassicalPrestack.classicalPointAt y) = reducedComponents R :=
    (ClassicalPrestack.obj_classicalPointAt hy).trans rfl
  obtain ⟨φP, r, hr, hεr⟩ := exists_resolution_map (X.p.obj b) R ε hε (X.p.map φ ≫ eqToHom hobj)
  obtain ⟨y₁, e₁, h₁, h₂, hy₁, he₁, hmap⟩ := exists_edge_over_algebraEdge z hza φP r hr
  have hflat : IsFlatMap φP := by
    obtain ⟨d', hd⟩ := exists_isSmoothIntegralOfDimension_resolution (k := k) (X.p.obj b)
    have := hd.isDomain
    obtain ⟨r', hr', hrx⟩ := exists_reducedPiZero_algebraEdge
      (R := resolvedAlgebra (ofAlgebra k (X.p.obj b))) (S := R) φP
    obtain rfl : r' = r := InfinityCat.mk₁_injective (hr'.symm.trans hr)
    refine isFlatMap_of_injective φP hd.discrete hR
      (injective_zeroHomologyMap_of_reducedComponents φP _ hrx ?_)
    have he : Function.Injective (eqToHom hobj).hom :=
      (CommAlgCat.algEquivOfIso (eqToIso hobj)).injective
    intro s t hst
    obtain ⟨s, rfl⟩ := (CommAlgCat.algEquivOfIso ε).surjective s
    obtain ⟨t, rfl⟩ := (CommAlgCat.algEquivOfIso ε).surjective t
    refine congrArg _ (hφ (he ?_))
    exact ((ConcreteCategory.congr_hom hεr s).symm.trans hst).trans
      (ConcreteCategory.congr_hom hεr t)
  obtain ⟨θ, ⟨hθ, -⟩, -⟩ := X.existsUnique_factor
    (m ≫ ClassicalPrestack.classicalHom e₁) φ (eqToHom (h₂.symm.trans hobj.symm)) (by
      rw [X.p.map_comp, hm, hmap]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hεr]
      simp)
  obtain ⟨e₂, -⟩ := LanglandsSpectral.exists_invertible_edge_of_vertical (W := X) (x := y₁)
    (y := y) (b := ClassicalPrestack.classicalPointAt y₁)
    (nerveEquiv.symm_apply_apply _).symm (hy₁.trans hy.symm) θ (h₂.symm.trans hobj.symm) hθ
  refine (forall_homologyVanishes_iff_of_fieldEdge F e₂ hy₁ hy hR hR n).1
    (Prestack.homologyVanishes_of_flatEdge F e₁ hflat he₁ fun a => ?_)
  have hdim : ringKrullDim (X.p.obj b) = d := by
    have h := hchart.1
    rw [hza] at h
    exact (ringKrullDim_eq_of_ringEquiv (AlgEquiv.ofBijective (zeroHomologyProj (k := k) (X.p.obj b))
      (bijective_zeroHomologyProj _)).toRingEquiv).symm.trans h.dimension
  have h := hF d z hdim hchart hzZ
  unfold ValueVanishes at h
  rw [tupleOf_sectionValue] at h
  exact h a

/-- A map from the reduced components to an algebra `L` lifts to a map to an algebra `S` with
reduced components `L` when every map from `H₀` to `L` does. -/
theorem exists_map_of_reducedComponents {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {L : Type u}
    [CommRing L] [Algebra k L] (q : S.1.zeroHomology →ₐ[k] L)
    (hq : ∀ χ : R.1.zeroHomology →ₐ[k] L, ∃ f : R.1 ⟶ S.1, q.comp (zeroHomologyMap f) = χ)
    {ε : CommAlgCat.of k L ≅ reducedComponents S}
    (hε : ∀ z, ε.hom.hom (q (S.1.toZeroHomology z)) = toReducedComponents S z)
    (χ : reducedComponents R ⟶ CommAlgCat.of k L) :
    ∃ f : R.1 ⟶ S.1, (animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _
      (algebraEdge (R := R) (S := S) f).edge) = ComposableArrows.mk₁ (χ ≫ ε.hom) := by
  obtain ⟨eR, heR⟩ := exists_zeroHomology_reducedComponents R
  obtain ⟨f, hf⟩ :=
    hq (χ.hom.comp (eR.toAlgHom.comp (Ideal.Quotient.mkₐ k (nilradical R.1.zeroHomology))))
  obtain ⟨r, hr, hrx⟩ := exists_reducedPiZero_algebraEdge (R := R) (S := S) f
  have hr₀ : r = χ ≫ ε.hom := CommAlgCat.hom_ext <| AlgHom.ext fun t => by
    obtain ⟨z, rfl⟩ := surjective_toReducedComponents R t
    refine (hrx z).trans ((hε _).symm.trans (congrArg ε.hom.hom ?_))
    exact (AlgHom.congr_fun hf (R.1.toZeroHomology z)).trans (congrArg χ.hom (heR z))
  exact ⟨f, hr₀ ▸ hr⟩

/-- An extension of the algebra of a dg point comes from an edge to a point over an algebra with
those reduced components and liftings. -/
theorem exists_edge_of_extension {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R) {x : X.obj}
    (m : ClassicalPrestack.classicalPointAt y ⟶ x) {L : Type u} [CommRing L] [Algebra k L]
    (q : S.1.zeroHomology →ₐ[k] L)
    (hq : ∀ χ : R.1.zeroHomology →ₐ[k] L, ∃ f : R.1 ⟶ S.1, q.comp (zeroHomologyMap f) = χ)
    {ε : CommAlgCat.of k L ≅ reducedComponents S}
    (hε : ∀ z, ε.hom.hom (q (S.1.toZeroHomology z)) = toReducedComponents S z)
    (g : X.p.obj x →ₐ[k] L) :
    ∃ (y' : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (_ : Edge y y')
      (ψ : x ⟶ ClassicalPrestack.classicalPointAt y')
      (h : reducedComponents S = X.p.obj (ClassicalPrestack.classicalPointAt y')),
      (Prestack.dgPoints.algebra X.deRham).app _ y' = algebraVertex S ∧
        X.p.map ψ = CommAlgCat.ofHom g ≫ ε.hom ≫ eqToHom h := by
  have hobj : reducedComponents R = X.p.obj (ClassicalPrestack.classicalPointAt y) :=
    ((ClassicalPrestack.obj_classicalPointAt hy).trans rfl).symm
  obtain ⟨f, hr⟩ := exists_map_of_reducedComponents q hq hε
    (eqToHom hobj ≫ X.p.map m ≫ CommAlgCat.ofHom g)
  obtain ⟨y', e, h₁, h₂, hy', -, hmap⟩ := exists_edge_over_algebraEdge y hy f _ hr
  obtain ⟨ψ, ⟨hψ, -⟩, -⟩ := X.existsUnique_factor m (ClassicalPrestack.classicalHom e)
    (CommAlgCat.ofHom g ≫ ε.hom ≫ eqToHom h₂) (by rw [hmap]; simp)
  exact ⟨y', e, ψ, h₂, hy', hψ⟩

/-- Maps of the fields of two dg points over field algebras to one field come from edges to two
points over one field algebra. -/
theorem exists_common_fieldExtension {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y y' : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R)
    (hy' : (Prestack.dgPoints.algebra X.deRham).app _ y' = algebraVertex R') {x x' : X.obj}
    (m : ClassicalPrestack.classicalPointAt y ⟶ x) (m' : ClassicalPrestack.classicalPointAt y' ⟶ x')
    (L : Type u) [Field L] [Algebra k L] (g : X.p.obj x →ₐ[k] L) (g' : X.p.obj x' →ₐ[k] L) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (ε : CommAlgCat.of k L ≅ reducedComponents S)
      (z z' : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (_ : Edge y z) (_ : Edge y' z')
      (ψ : x ⟶ ClassicalPrestack.classicalPointAt z)
      (ψ' : x' ⟶ ClassicalPrestack.classicalPointAt z')
      (h : reducedComponents S = X.p.obj (ClassicalPrestack.classicalPointAt z))
      (h' : reducedComponents S = X.p.obj (ClassicalPrestack.classicalPointAt z')),
      IsFieldAlgebra S ∧ (Prestack.dgPoints.algebra X.deRham).app _ z = algebraVertex S ∧
        (Prestack.dgPoints.algebra X.deRham).app _ z' = algebraVertex S ∧
        X.p.map ψ = CommAlgCat.ofHom g ≫ ε.hom ≫ eqToHom h ∧
        X.p.map ψ' = CommAlgCat.ofHom g' ≫ ε.hom ≫ eqToHom h' := by
  suffices key : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (q : S.1.zeroHomology →ₐ[k] L),
      IsFieldAlgebra S →
      (∀ (P : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : P.1.zeroHomology →ₐ[k] L),
        ∃ f : P.1 ⟶ S.1, q.comp (zeroHomologyMap f) = χ) →
      (∃ ε : CommAlgCat.of k L ≅ reducedComponents S,
        ∀ z, ε.hom.hom (q (S.1.toZeroHomology z)) = toReducedComponents S z) → _ by
    exact key (resolvedAlgebra (ofAlgebra k L)) (zeroHomologyProj L)
      (isFieldAlgebra_resolvedAlgebra L)
      (fun P χ => exists_map_resolvedAlgebra P χ)
      (exists_resolution_reducedComponents (CommAlgCat.of k L))
  rintro S q hS hq ⟨ε, hε⟩
  obtain ⟨z, d, ψ, h, hz, hψ⟩ := exists_edge_of_extension hy m q (hq R) hε g
  obtain ⟨z', d', ψ', h', hz', hψ'⟩ := exists_edge_of_extension hy' m' q (hq R') hε g'
  exact ⟨S, ε, z, z', d, d', ψ, ψ', h, h', hS, hz, hz', hψ, hψ'⟩

/-- The reduced components of a field algebra are a field. -/
theorem isField_classicalPointAt {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : IsFieldAlgebra R) {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R) :
    IsField (X.p.obj (ClassicalPrestack.classicalPointAt y)) := by
  rw [show X.p.obj (ClassicalPrestack.classicalPointAt y) = reducedComponents R from
    (ClassicalPrestack.obj_classicalPointAt hy).trans rfl]
  obtain ⟨e, -⟩ := exists_zeroHomology_reducedComponents R
  let _ : Field R.1.zeroHomology := hR.1.toField
  exact (((AlgEquiv.quotientBot k R.1.zeroHomology).symm.trans
    (Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero R.1.zeroHomology).symm)).trans
      e).symm.toMulEquiv.isField hR.1

/-- A point over a field underlies a dg point over a field algebra. -/
theorem exists_fieldDGPoint {b : X.obj} (hb : IsField (X.p.obj b)) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (z : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
      (ψ : b ⟶ ClassicalPrestack.classicalPointAt z) (_ : ClassicalPrestack.classicalPointAt z ⟶ b),
      IsFieldAlgebra S ∧ (Prestack.dgPoints.algebra X.deRham).app _ z = algebraVertex S ∧
        Function.Injective (X.p.map ψ).hom := by
  suffices key : ∀ S : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsFieldAlgebra S →
      (∃ ε : X.p.obj b ≅ reducedComponents S, True) → _ by
    let _ : Field (X.p.obj b) := hb.toField
    obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (X.p.obj b)
    exact key (resolvedAlgebra (ofAlgebra k (X.p.obj b))) (isFieldAlgebra_resolvedAlgebra _) ⟨ε, trivial⟩
  rintro S hS ⟨ε, -⟩
  obtain ⟨z, ψ, h, hz, hψ⟩ := exists_dgPoint_of_classicalPoint ε
  obtain ⟨χ, -, -⟩ := X.existsUnique_factor ψ (𝟙 b) (eqToHom h.symm ≫ ε.inv) (by
    rw [hψ]; simp)
  exact ⟨S, z, ψ, χ, hS, hz,
    hψ ▸ (CommAlgCat.algEquivOfIso (ε ≪≫ eqToIso h)).injective⟩

variable [IsAlgClosed k]

/-- **Vanishing at charts passes to field points, in one degree.**  If a crystal has no homology
in degree `n` at the smooth quasi-finite charts avoiding `Z`, it has none at a dg point over a
field whose point has, after an extension, a model of finite type avoiding `Z`. -/
theorem forall_homologyVanishes_of_charts (hX : HasIsomorphismAlgebras X)
    (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) {Z : Set X.obj} {n : ℤ}
    (hF : ∀ d z, IsSmoothQuasiFiniteChart X d z → AvoidsPoints X (deRhamPointObject X z) Z →
      ValueVanishes X F z n)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R)
    {a x : X.obj} [Algebra.FiniteType k (X.p.obj a)] (ha : AvoidsPoints X a Z)
    (hx : IsField (X.p.obj x)) (φ : a ⟶ x) (m : ClassicalPrestack.classicalPointAt y ⟶ x) :
    ∀ i, ((Prestack.valueTuple X.deRham F y).obj i).toDGModule.HomologyVanishes n := by
  let _ : Field (X.p.obj x) := hx.toField
  obtain ⟨L', _, _, g, hL'⟩ := exists_extension_forall hX
    (Q := fun y => ∀ R, (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R →
      IsFieldAlgebra R →
        ∀ i, ((Prestack.valueTuple X.deRham F y).obj i).toDGModule.HomologyVanishes n)
    (fun b _ _ hfin havoid L _ _ γ hγ y φ ι h R hy hR =>
      forall_homologyVanishes_of_fieldChart F (fun d z _ => hF d z) hfin havoid hR hy φ (by
        have : Nontrivial (X.p.obj (ClassicalPrestack.classicalPointAt y)) :=
          (isField_classicalPointAt hR hy).nontrivial
        rw [h]
        exact ι.hom.toRingHom.injective.comp hγ)) a ha _ (X.p.map φ).hom
  obtain ⟨S, ε, y', -, e, -, ψ, -, hobj, -, hS, hy', -, hψ, -⟩ :=
    exists_common_fieldExtension hy hy m m L' g g
  refine (forall_homologyVanishes_iff_of_fieldEdge F e hy hy' hR hS n).2
    (hL' y' (φ ≫ ψ) (ε.hom ≫ eqToHom hobj) ?_ _ hy' hS)
  rw [X.p.map_comp, hψ]
  rfl

/-- **Charts bound crystals at field points.**  If every field point of `X` has, after an
extension, a model of finite type, a crystal without homology above `m` at all smooth quasi-finite
charts has none at field points. -/
theorem fieldBound_of_charts (hX : HasIsomorphismAlgebras X)
    (hmodel : ∀ y : X.obj, IsField (X.p.obj y) →
      ∃ (a x : X.obj) (_ : a ⟶ x) (_ : y ⟶ x),
        Algebra.FiniteType k (X.p.obj a) ∧ IsField (X.p.obj x))
    (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) {m : ℤ}
    (hF : ∀ d z, IsSmoothQuasiFiniteChart X d z → ∀ n, m < n → ValueVanishes X F z n) :
    fieldBound X.deRham m (SSet.hoObj F) := by
  refine (fieldBound_hoObj_iff F).2 fun R y hy hR n hn => ?_
  obtain ⟨a, x, φ, g, ha, hx⟩ :=
    hmodel (ClassicalPrestack.classicalPointAt y) (isField_classicalPointAt hR hy)
  exact forall_homologyVanishes_of_charts hX F (Z := ∅) (fun d z hz _ => hF d z hz n hn) hR hy
    (fun c hc => hc.elim) hx φ g

end LanglandsTheory

end
