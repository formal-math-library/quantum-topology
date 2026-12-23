import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartDeformations

/-!
# Automorphisms of trivial deformations on an affine curve with a coordinate

In the chart the automorphisms over the identity of a deformation with a horizontal section are
those of the tensors killed by the derivative, composed by adding, naturally in maps of
deformations.

## Main definitions

* `LanglandsSpectral.Internal.IsRowTwist`

## Main results

* `LanglandsSpectral.Internal.IsRowDeformation.exists_isRowTwist`
* `LanglandsSpectral.Internal.IsRowDeformation.exists_of_automorphism`
* `LanglandsSpectral.Internal.IsRowTwist.comm`, `LanglandsSpectral.Internal.IsRowTwist.add`,
  `LanglandsSpectral.Internal.IsRowTwist.injective`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open DerivedGeometry (squareZeroOfModule squareZeroFst)
open ClassicalLanglands
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

namespace LanglandsSpectral.Internal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {S : Type u} [CommRing S] [Algebra k S]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U}
  {D : Derivation k S S} {A : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
  (r : AffineRestriction A.toBunPoint.torsor (prodChart j A.toBunPoint.algebra))
  {δ : Derivation k r.torsor.A r.torsor.A} {n : ℕ} [Algebra.FiniteType k H]
  {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- In some chart the automorphism adds the derivation of the row of the tensor `ε`. -/
def IsRowTwist (x : SystemDeformation A)
    (ε : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module)
    (u : x ⟶ x) : Prop :=
  u.linear = 𝟙 _ ∧
    ∃ (E : AffineRestriction x.obj.toBunPoint.torsor (prodChart j x.obj.toBunPoint.algebra))
      (q : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr x) (AlgHom.id k S))
        E.torsor r.torsor)
      (c : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationIncl x) (AlgHom.id k S))
        r.torsor E.torsor),
      algHomEquivSpec q.toAlgHom ≫ E.point = r.point ≫ x.hom.toBunHom.torsor.hom ∧
        (∀ a, q.toAlgHom (c.toAlgHom a) = a) ∧
        algHomEquivSpec (twistRow hb q ((isSplitExtension_deformation x).ker_sq q)
          (splitRows (isSplitExtension_deformation x) c ε)
          (mapRows_splitRows_eq_zero _ c q ε)).toAlgHom ≫ E.point =
            E.point ≫ u.map.toBunHom.torsor.hom

/-- Points carried by two squares of affine maps that commute. -/
theorem algHomEquivSpec_comp_squares {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {Y Y' : Over (Spec (CommRingCat.of k))} {tw : B →ₐ[k] B} {tw' : B' →ₐ[k] B'}
    {F : B →ₐ[k] B'} {p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}
    {p' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ Y'} {f : Y' ⟶ Y} {g : Y ⟶ Y}
    (hF : algHomEquivSpec F ≫ p = p' ≫ f) (hg : algHomEquivSpec tw ≫ p = p ≫ g)
    (h : ∀ a, F (tw a) = tw' (F a)) : p' ≫ f ≫ g = algHomEquivSpec tw' ≫ p' ≫ f := by
  rw [← Category.assoc, ← hF, Category.assoc, ← hg, ← algHomEquivSpec_comp_assoc,
    ← algHomEquivSpec_comp_assoc]
  exact congrArg (algHomEquivSpec · ≫ p) (AlgHom.ext h)

omit [Algebra.FiniteType k H] in
/-- Two endomorphisms given by affine maps compose as those. -/
theorem algHomEquivSpec_comp_endos {B : Type u} [CommRing B] [Algebra k B]
    {Y : Over (Spec (CommRingCat.of k))} {a b c : B →ₐ[k] B}
    {p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y} {f g : Y ⟶ Y}
    (hf : algHomEquivSpec a ≫ p = p ≫ f) (hg : algHomEquivSpec b ≫ p = p ≫ g)
    (h : ∀ z, a (b z) = c z) : algHomEquivSpec c ≫ p = p ≫ f ≫ g := by
  rw [← Category.assoc, ← hf, Category.assoc, ← hg, ← algHomEquivSpec_comp_assoc]
  exact congrArg (algHomEquivSpec · ≫ p) (AlgHom.ext h).symm

variable {r}

/-- Automorphisms of tensors, carried along a map of deformations to any chart of the target. -/
private theorem IsRowTwist.point_map {x y : SystemDeformation A}
    {ε : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    {u : x ⟶ x} (h : IsRowTwist r hb x ε u) (φ : x ⟶ y)
    (E' : AffineRestriction y.obj.toBunPoint.torsor (prodChart j y.obj.toBunPoint.algebra))
    {q' : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr y) (AlgHom.id k S))
      E'.torsor r.torsor}
    (hq' : algHomEquivSpec q'.toAlgHom ≫ E'.point = r.point ≫ y.hom.toBunHom.torsor.hom)
    (c' : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationIncl y) (AlgHom.id k S))
      r.torsor E'.torsor) (hc' : ∀ a, q'.toAlgHom (c'.toAlgHom a) = a)
    {ε' : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] y.module}
    (hε' : φ.linear.hom.lTensor (r.torsor.rows (fun i l ↦ antipode k (d l i))) ε = ε') :
    E'.point ≫ (u ≫ φ).map.toBunHom.torsor.hom =
      algHomEquivSpec (twistRow hb q' ((isSplitExtension_deformation y).ker_sq q')
        (splitRows (isSplitExtension_deformation y) c' ε')
        (mapRows_splitRows_eq_zero _ c' q' _)).toAlgHom ≫
          E'.point ≫ φ.map.toBunHom.torsor.hom := by
  subst hε'
  obtain ⟨-, E, q, c, hq, hqc, hu⟩ := h
  have hex := exists_chartHom E E' φ.map
  obtain ⟨F, hF⟩ := hex
  have hx : algHomEquivSpec q.toAlgHom ≫ E.point =
      r.point ≫ (φ.map ≫ y.hom).toBunHom.torsor.hom := by rw [φ.comm]; exact hq
  let q₁ : AffineTorsor.Hom
      (Algebra.TensorProduct.map (φ.map ≫ y.hom).toBunHom.map.hom (AlgHom.id k S))
      E.torsor r.torsor :=
    ⟨q.toAlgHom, q.isEquivariant, fun a ↦ by rw [φ.comm]; exact q.map_algebraMap a⟩
  have hqF : ∀ a, q'.toAlgHom (F.toAlgHom a) = q.toAlgHom a :=
    LocalSystemPoint.hom_comp_apply φ.map y.hom hF hq' (p := q₁) hx
  let Fc := F.comp c (χ := Algebra.TensorProduct.map (deformationIncl y) (AlgHom.id k S))
    fun a ↦ by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [map_add, ha, ha']
      | tmul a s => simp [map_deformationIncl φ]
  have hrow : F.mapRows (splitRows (isSplitExtension_deformation x) c ε) =
      splitRows (isSplitExtension_deformation y) c'
        (φ.linear.hom.lTensor (r.torsor.rows (fun i l ↦ antipode k (d l i))) ε) :=
    (mapRows_splitRows (isSplitExtension_deformation x) c (isSplitExtension_deformation y) Fc
      φ.linear.hom (map_deformationInr φ) F (fun _ ↦ rfl) ε).trans
      (splitRows_congr (isSplitExtension_deformation y) q' c' Fc
        (fun a ↦ ((hqF _).trans (hqc a)).trans (hc' a).symm) _)
  refine algHomEquivSpec_comp_squares hF hu fun a ↦ ?_
  refine (congrArg F.toAlgHom (AffineTorsor.Hom.twistRow_apply hb _ _ _ _ a)).trans
    (((map_add F.toAlgHom _ _).trans (congrArg (F.toAlgHom a + ·) ?_)).trans
      (AffineTorsor.Hom.twistRow_apply hb _ _ _ _ _).symm)
  exact (F.apply_rowDerivation hb _ a).trans
    (congrArg (fun w ↦ E'.torsor.rowDerivation hb w (F.toAlgHom a)) hrow)

/-- The automorphism of a tensor, in any chart. -/
theorem IsRowTwist.point_eq {x : SystemDeformation A}
    {ε : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    {u : x ⟶ x} (h : IsRowTwist r hb x ε u)
    (E : AffineRestriction x.obj.toBunPoint.torsor (prodChart j x.obj.toBunPoint.algebra))
    {q : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr x) (AlgHom.id k S))
      E.torsor r.torsor}
    (hq : algHomEquivSpec q.toAlgHom ≫ E.point = r.point ≫ x.hom.toBunHom.torsor.hom)
    (c : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationIncl x) (AlgHom.id k S))
      r.torsor E.torsor) (hc : ∀ a, q.toAlgHom (c.toAlgHom a) = a) :
    algHomEquivSpec (twistRow hb q ((isSplitExtension_deformation x).ker_sq q)
      (splitRows (isSplitExtension_deformation x) c ε)
      (mapRows_splitRows_eq_zero _ c q ε)).toAlgHom ≫ E.point =
        E.point ≫ u.map.toBunHom.torsor.hom := by
  have e := h.point_map hb (𝟙 x) E hq c hc (LinearMap.lTensor_id_apply _ _ ε)
  exact ((congrArg (fun m : x ⟶ x ↦ E.point ≫ m.map.toBunHom.torsor.hom)
    (Category.comp_id u)).symm.trans (e.trans (congrArg (_ ≫ ·) (Category.comp_id E.point)))).symm

/-- **Composing automorphisms adds the tensors.** -/
theorem IsRowTwist.add {x : SystemDeformation A}
    {ε ε' : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    {u u' : x ⟶ x} (h : IsRowTwist r hb x ε u) (h' : IsRowTwist r hb x ε' u') :
    IsRowTwist r hb x (ε + ε') (u ≫ u') := by
  obtain ⟨hl, E, q, c, hq, hqc, hu⟩ := h
  refine ⟨by show u.linear ≫ u'.linear = _; rw [hl, h'.1, Category.id_comp], E, q, c, hq, hqc, ?_⟩
  refine algHomEquivSpec_comp_endos (h'.point_eq hb E hq c hqc) hu fun a ↦ ?_
  refine (q.twistRow_add hb ((isSplitExtension_deformation x).ker_sq q)
    (mapRows_splitRows_eq_zero _ c q ε) (mapRows_splitRows_eq_zero _ c q ε') a).trans ?_
  exact (AffineTorsor.Hom.twistRow_apply hb _ _ _ _ a).trans
    ((congrArg (fun w ↦ a + E.torsor.rowDerivation hb w a) (map_add _ ε ε').symm).trans
      (AffineTorsor.Hom.twistRow_apply hb _ _ _ _ a).symm)

/-- **An automorphism determines its tensor.** -/
theorem IsRowTwist.injective (hd : FDComod.IsComatrix (k := k) d) {x : SystemDeformation A}
    {ε ε' : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    {u : x ⟶ x} (h : IsRowTwist r hb x ε u) (h' : IsRowTwist r hb x ε' u) : ε = ε' := by
  obtain ⟨-, E, q, c, hq, hqc, hu⟩ := h
  exact splitRows_injective _ c hd.transpose_antipode (q.twistRow_injective hb _ _ _
    (E.hom_ext E (hu.trans (h'.point_eq hb E hq c hqc).symm)))

/-- **Automorphisms commute with maps of deformations.** -/
theorem IsRowTwist.comm [IsIso j] {x y : SystemDeformation A}
    {ε : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    {u : x ⟶ x} (h : IsRowTwist r hb x ε u) (φ : x ⟶ y) {v : y ⟶ y}
    (h' : IsRowTwist r hb y
      (φ.linear.hom.lTensor (r.torsor.rows (fun i l ↦ antipode k (d l i))) ε) v) :
    u ≫ φ = φ ≫ v := by
  have hl : (u ≫ φ).linear = (φ ≫ v).linear := by
    show u.linear ≫ φ.linear = φ.linear ≫ v.linear
    rw [h.1, h'.1, Category.id_comp, Category.comp_id]
  obtain ⟨-, E', q', c', hq', hc', hv⟩ := h'
  refine ObjectDeformation.hom_ext hl (localSystem_hom_ext (j := j) E' ?_ ?_)
  · rw [toBunHom_map_eq, toBunHom_map_eq, hl]
  · exact (h.point_map hb φ E' hq' c' hc' rfl).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ.map.toBunHom.torsor.hom) hv).trans (Category.assoc _ _ _)))

variable (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)

omit [Algebra.FiniteType k H] in
/-- An automorphism of the torsor in a chart is one of the deformation. -/
private theorem exists_automorphism_of_hom [IsIso j] [Algebra (Polynomial k) S]
    [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
    (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1) {x : SystemDeformation A}
    {E : AffineRestriction x.obj.toBunPoint.torsor (prodChart j x.obj.toBunPoint.algebra)}
    {δE : Derivation k E.torsor.A E.torsor.A}
    (hE : E.torsor.IsConnectionOver (baseDerivation x.obj.toBunPoint.algebra D) δE)
    (hxE : x.obj.connection.HasDerivation E δE)
    {q : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr x) (AlgHom.id k S))
      E.torsor r.torsor}
    (hq : algHomEquivSpec q.toAlgHom ≫ E.point = r.point ≫ x.hom.toBunHom.torsor.hom)
    (f : AffineTorsor.Hom (AlgHom.id k _) E.torsor E.torsor)
    (hqf : ∀ a, q.toAlgHom (f.toAlgHom a) = q.toAlgHom a) (hf : f.IsRestriction 1 δE δE) :
    ∃ u : x ⟶ x, u.linear = 𝟙 _ ∧
      algHomEquivSpec f.toAlgHom ≫ E.point = E.point ≫ u.map.toBunHom.torsor.hom := by
  let f' : AffineTorsor.Hom
      (Algebra.TensorProduct.map (𝟙 x.obj.toBunPoint.algebra : _ ⟶ _).hom (AlgHom.id k S))
      E.torsor E.torsor :=
    ⟨f.toAlgHom, f.isEquivariant, fun a ↦ (f.map_algebraMap a).trans (by simp)⟩
  obtain ⟨m, hm, hmpt⟩ := exists_hom_of_isRestriction hD hxE hE hxE (𝟙 _) f' hf
  have hlift : (LocalSystemPoint.toAlgebra U _).IsHomLift
      ((squareZeroOfModule A.toBunPoint.algebra).map (𝟙 x.module)) m :=
    IsHomLift.of_fac' _ _ _ (ObjectDeformation.obj_algebra x) (ObjectDeformation.obj_algebra x)
      (hm.trans (by rw [CategoryTheory.Functor.map_id]; simp; rfl))
  refine ⟨⟨𝟙 _, m, hlift, localSystem_hom_ext (j := j) r ?_ ?_⟩, rfl, hmpt⟩
  · show m.toBunHom.map ≫ x.hom.toBunHom.map = x.hom.toBunHom.map
    rw [hm, Category.id_comp]
  · show r.point ≫ x.hom.toBunHom.torsor.hom ≫ m.toBunHom.torsor.hom =
      r.point ≫ x.hom.toBunHom.torsor.hom
    refine (algHomEquivSpec_comp_squares (tw' := AlgHom.id k r.torsor.A) hq hmpt hqf).trans ?_
    exact (congrArg (· ≫ r.point ≫ x.hom.toBunHom.torsor.hom) algHomEquivSpec_id).trans
      (Category.id_comp _)

omit [Algebra.FiniteType k H] in
/-- An automorphism over the identity is one of the torsor in a chart. -/
private theorem exists_hom_of_automorphism {x : SystemDeformation A}
    {E : AffineRestriction x.obj.toBunPoint.torsor (prodChart j x.obj.toBunPoint.algebra)}
    {δE : Derivation k E.torsor.A E.torsor.A}
    (hE : E.torsor.IsConnectionOver (baseDerivation x.obj.toBunPoint.algebra D) δE)
    (hxE : x.obj.connection.HasDerivation E δE)
    {q : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr x) (AlgHom.id k S))
      E.torsor r.torsor}
    (hq : algHomEquivSpec q.toAlgHom ≫ E.point = r.point ≫ x.hom.toBunHom.torsor.hom)
    {u : x ⟶ x} (hu : u.linear = 𝟙 _) :
    ∃ f : AffineTorsor.Hom (AlgHom.id k _) E.torsor E.torsor,
      (∀ a, q.toAlgHom (f.toAlgHom a) = q.toAlgHom a) ∧ f.IsRestriction 1 δE δE ∧
        algHomEquivSpec f.toAlgHom ≫ E.point = E.point ≫ u.map.toBunHom.torsor.hom := by
  have hex := LocalSystemPoint.exists_hom_isRestriction u.map hE hxE hE hxE
  obtain ⟨F, hF, hFr⟩ := hex
  have hid : u.map.toBunHom.map = 𝟙 _ := by
    refine (toBunHom_map_eq u).trans ?_
    rw [hu, CategoryTheory.Functor.map_id]
    simp
    rfl
  have hx : algHomEquivSpec q.toAlgHom ≫ E.point =
      r.point ≫ (u.map ≫ x.hom).toBunHom.torsor.hom :=
    hq.trans (congrArg (fun m : x.obj ⟶ A ↦ r.point ≫ m.toBunHom.torsor.hom) u.comm).symm
  let q₁ : AffineTorsor.Hom
      (Algebra.TensorProduct.map (u.map ≫ x.hom).toBunHom.map.hom (AlgHom.id k S))
      E.torsor r.torsor :=
    ⟨q.toAlgHom, q.isEquivariant, fun a ↦ by rw [u.comm]; exact q.map_algebraMap a⟩
  refine ⟨⟨F.toAlgHom, F.isEquivariant, fun a ↦ (F.map_algebraMap a).trans (by simp [hid])⟩,
    LocalSystemPoint.hom_comp_apply u.map x.hom hF hq (p := q₁) hx, hFr, hF⟩

/-- **Every killed tensor is that of an automorphism.** -/
theorem IsRowDeformation.exists_isRowTwist [IsIso j] [Algebra (Polynomial k) S]
    [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
    (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
    (hd : FDComod.IsComatrix (k := k) d) {x : SystemDeformation A}
    (h : IsRowDeformation D r δ hb x 0)
    {ε : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    (hε : (rowsDerivativeLinear hδ).rTensor x.module ε = 0) :
    ∃ u, IsRowTwist r hb x ε u := by
  obtain ⟨E, δE, q, hE, hxE, hq, ht⟩ := h
  refine Exists.elim (ht.exists_horizontal (isSplitExtension_deformation x) q hb) fun c hc ↦ ?_
  refine Exists.elim (exists_automorphism_of_hom hD hE hxE hq _
    (q.apply_twistRow hb ((isSplitExtension_deformation x).ker_sq q)
      (mapRows_splitRows_eq_zero (isSplitExtension_deformation x) c q ε))
    ((isRestriction_twistRow_splitRows_iff (isSplitExtension_deformation x) q hb
      hd.transpose_antipode hδ hE c hc.2 ε).2 hε)) fun u hu ↦ ?_
  exact ⟨u, hu.1, E, q, c, hq, hc.1, hu.2⟩

/-- **Every automorphism over the identity is that of a killed tensor.** -/
theorem IsRowDeformation.exists_of_automorphism (hd : FDComod.IsComatrix (k := k) d)
    {x : SystemDeformation A} (h : IsRowDeformation D r δ hb x 0) {u : x ⟶ x}
    (hu : u.linear = 𝟙 _) :
    ∃ ε, (rowsDerivativeLinear hδ).rTensor x.module ε = 0 ∧ IsRowTwist r hb x ε u := by
  obtain ⟨E, δE, q, hE, hxE, hq, ht⟩ := h
  refine Exists.elim (ht.exists_horizontal (isSplitExtension_deformation x) q hb) fun c hc ↦ ?_
  refine Exists.elim (exists_hom_of_automorphism hE hxE hq hu) fun f hf ↦ ?_
  refine Exists.elim (q.exists_twistRow_eq hb ((isSplitExtension_deformation x).ker_sq q) f hf.1)
    fun w hw ↦ ?_
  refine Exists.elim hw fun hw₀ hwf ↦ ?_
  refine Exists.elim (exists_splitRows_eq (isSplitExtension_deformation x) c hd.transpose_antipode
    q hc.1 hw₀) fun ε hεw ↦ ?_
  subst hεw hwf
  exact ⟨ε, (isRestriction_twistRow_splitRows_iff (isSplitExtension_deformation x) q hb
    hd.transpose_antipode hδ hE c hc.2 ε).1 hf.2.1, hu, E, q, c, hq, hc.1, hf.2.2⟩

end LanglandsSpectral.Internal

end
