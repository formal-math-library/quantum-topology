/-
Locally constant cohomology classes on the pro-étale site of a domain.
-/
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.FunctionRing
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.LocallyConstant
import Canon.Lemmas.GeometricCanonicalBasis.CocycleClass
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SpecFunctions
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.ClassCount
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.LocallyConstant

/-!
# Locally constant cohomology classes

Let `V` be an integrally closed domain with algebraically closed field of fractions `K` and let `T`
be a complex of flasque functors on `V`-algebras whose cohomology does not change from `B` to
`B ⊗ K` for weakly étale algebras `B`. If a presheaf on the pro-étale site of the spectrum of `V` is
the cohomology of `T` on affine objects and if there are finitely many classes over `K`, then this
presheaf looks like the locally constant functions to a finite group.

## Main results

* `exists_specFunctions_map_eq`: the maps from functions on affine objects to functions come from
  morphisms.
* `isLocallyConstantPresheaf_of_isClassMapAt`: the presheaf is locally constant.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry StatementNotions.EtaleCohomology TensorProduct
  Algebra.TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- An idempotent function gives an open and closed subset. A morphism maps to this subset if and
only if the inverse image of the function is `1`. -/
theorem exists_isClosed_of_isIdempotentElem {Y : Scheme.{u}} {b : Γ(Y, ⊤)}
    (hb : IsIdempotentElem b) : ∃ W : Y.Opens, IsClosed (W : Set Y) ∧ (IsAffine Y → IsAffine W) ∧
      ∀ {X : Scheme.{u}} (f : X ⟶ Y), Set.range f ⊆ W ↔ f.appTop b = 1 := by
  refine ⟨Y.basicOpen b, ?_, fun _ ↦ ?_, fun {X} f ↦ ?_⟩
  · have h : (Y.basicOpen b : Set Y)ᶜ = Y.basicOpen (1 - b) := by
      ext x
      have h₁ := hb.map (Y.presheaf.germ ⊤ x trivial).hom
      change x ∉ Y.basicOpen b ↔ x ∈ Y.basicOpen (1 - b)
      rw [Scheme.mem_basicOpen_top, Scheme.mem_basicOpen_top, map_sub, map_one]
      refine ⟨(IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_left, fun h h' ↦ ?_⟩
      rw [show Y.presheaf.germ ⊤ x trivial b = 1 from
        (IsIdempotentElem.iff_eq_one_of_isUnit h').1 h₁, sub_self] at h
      exact not_isUnit_zero h
    rw [← isOpen_compl_iff, h]
    exact (Y.basicOpen (1 - b)).isOpen
  · exact (isAffineOpen_top Y).basicOpen b
  · have h₁ : Set.range f ⊆ (Y.basicOpen b : Set Y) ↔ X.basicOpen (f.appTop b) = ⊤ := by
      rw [← Scheme.preimage_basicOpen_top, ← Set.preimage_eq_univ_iff]
      exact SetLike.coe_set_eq (p := f ⁻¹ᵁ Y.basicOpen b) (q := ⊤)
    rw [h₁]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (IsIdempotentElem.iff_eq_one_of_isUnit (RingedSpace.isUnit_of_isUnit_germ _ _ _
        fun x _ ↦ (Scheme.mem_basicOpen_top _ _ _).1 (h.ge trivial))).1 (hb.map f.appTop.hom)
    · rw [h, Scheme.basicOpen_one]

/-- The functions on an affine scheme that is weakly étale over an affine scheme. -/
theorem weaklyEtale_specMap {R : Type u} [CommRing R] {Y : Scheme.{u}} (hY : IsAffine Y)
    (f : Y ⟶ Spec (.of R)) [WeaklyEtale f] :
    WeaklyEtale (Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop)) := by
  rw [(Iso.eq_inv_comp Y.isoSpec).2 (toSpecΓ_comp f)]
  infer_instance

/-- Morphisms to affine schemes over an affine base are given by the maps of functions. -/
theorem exists_appTop_eq {R : Type u} [CommRing R] {X Y : Scheme.{u}} (hY : IsAffine Y)
    (p : X ⟶ Spec (.of R)) (f : Y ⟶ Spec (.of R)) (φ : Γ(Y, ⊤) ⟶ Γ(X, ⊤))
    (hφ : f.appTop ≫ φ = p.appTop) : ∃ g : X ⟶ Y, g ≫ f = p ∧ g.appTop = φ := by
  refine ⟨X.toSpecΓ ≫ Spec.map φ ≫ Y.isoSpec.inv, ?_, ?_⟩
  · rw [← toSpecΓ_comp p, ← hφ, Category.assoc, Category.assoc,
      (Iso.inv_comp_eq Y.isoSpec).2 (toSpecΓ_comp f).symm, ← Spec.map_comp, Category.assoc]
  · have h : Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso _).inv := by
      rw [← Iso.hom_comp_eq_id, ← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop,
        Scheme.isoSpec_inv_toSpecΓ, Scheme.Hom.id_appTop]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality, h, Iso.inv_hom_id_assoc]

variable {V : Type u} [CommRing V] {U : (Spec (.of V)).ProEt}

/-- The functions on affine objects of the pro-étale site are weakly étale algebras. -/
theorem weaklyEtale_specFunctions (hU : IsAffine U.left) :
    Algebra.WeaklyEtale V ((specFunctions V).obj (op U)) :=
  (weaklyEtale_SpecMap_iff _ _).1 (weaklyEtale_specMap hU U.hom)

/-- The homomorphisms from the functions on an affine object come from morphisms. -/
theorem exists_specFunctions_map_eq (hU : IsAffine U.left) {W : (Spec (.of V)).ProEt}
    (φ : (specFunctions V).obj (op U) ⟶ (specFunctions V).obj (op W)) :
    ∃ ψ : W ⟶ U, (specFunctions V).map ψ.op = φ := by
  obtain ⟨g, hg, hg'⟩ := exists_appTop_eq hU W.hom U.hom (CommRingCat.ofHom φ.hom.toRingHom) (by
    rw [← cancel_epi (Scheme.ΓSpecIso _).inv]
    exact CommRingCat.hom_ext φ.hom.comp_algebraMap)
  refine ⟨MorphismProperty.Over.homMk g hg trivial, ?_⟩
  exact CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ConcreteCategory.congr_hom hg' x)

variable (V) in
/-- The functions on the generic point of a domain form its field of fractions. -/
noncomputable def fractionPointIso :
    (specFunctions V).obj (op (fractionPoint V)) ≅ .of V (FractionRing V) :=
  CommAlgCat.isoMk (AlgEquiv.ofRingEquiv (R := V)
    (A₁ := (specFunctions V).obj (op (fractionPoint V))) (A₂ := FractionRing V)
    (f := (Scheme.ΓSpecIso (.of (FractionRing V))).commRingCatIsoToRingEquiv) fun v ↦ by
      have h : ((Scheme.ΓSpecIso (.of V)).inv ≫ (Spec.map (CommRingCat.ofHom
          (algebraMap V (FractionRing V)))).appTop) ≫ (Scheme.ΓSpecIso _).hom =
            CommRingCat.ofHom (algebraMap V (FractionRing V)) := by
        rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact ConcreteCategory.congr_hom h v)

variable {T : FunctorComplex.{u} (CommAlgCat.{u} V)} {n : ℤ}
  {P : (Spec (.of V)).ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
  {γ : specFunctions V ⋙ cocycles T (n + 1) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶ P}

/-- If the complex is exact over the field of fractions, then the presheaf is zero at the generic
point. -/
theorem subsingleton_of_isClassMapAt (hγ : IsClassMapAt γ (op (fractionPoint V)))
    (h : T.IsExactAt n (.of V (FractionRing V))) :
    Subsingleton (P.obj (op (fractionPoint V))) := by
  refine subsingleton_of_forall_eq 0 fun t ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := hγ.surjective t
  exact (hγ.eq_zero_iff hx).2
    (hasClassesLE_one_iff.1 ((hasClassesLE_one_iff.2 h).of_iso (fractionPointIso V).symm) x hx)

variable [IsDomain V] [IsIntegrallyClosed V] [IsAlgClosed (FractionRing V)]
  (hT : ∀ n, IsFlasque (T.X n))
  (hB : ∀ (B : Type u) [CommRing B] [Algebra V B] [Algebra.WeaklyEtale V B] (n : ℤ),
    T.IsEquivAt n (CommAlgCat.ofHom (includeLeft : B →ₐ[V] B ⊗[V] FractionRing V)))
  (hγ : ∀ U : (Spec (.of V)).ProEt, IsAffine U.left → IsClassMapAt γ (op U))

include hT hB hγ

/-- If there are finitely many classes over the field of fractions, then the presheaf looks like the
locally constant functions to a finite group. -/
theorem isLocallyConstantPresheaf_of_isClassMapAt {m : ℕ}
    (hm : HasClassesLE T n m (.of V (FractionRing V))) :
    IsLocallyConstantPresheaf (fractionPoint V) P := by
  let A := specFunctions V
  let κ := fractionPointIso V
  have hΩ : IsAffine (fractionPoint V).left :=
    inferInstanceAs (IsAffine (Spec (.of (FractionRing V))))
  have heq {U : (Spec (.of V)).ProEt} (hU : IsAffine U.left) {x x' : T.obj (n + 1) (A.obj (op U))}
      (hx : T.d (n + 1) _ x = 0) (hx' : T.d (n + 1) _ x' = 0) {y} (hy : T.d n _ y = x - x') :
      γ.app (op U) (ULift.up ⟨x, hx⟩) = γ.app (op U) (ULift.up ⟨x', hx'⟩) := by
    exact sub_eq_zero.1 ((map_sub (γ.app (op U)).hom _ _).symm.trans
      (((hγ U hU).eq_zero_iff (x := x - x') (by rw [map_sub, hx, hx', sub_zero])).2 ⟨y, hy⟩))
  have hf {U W : (Spec (.of V)).ProEt} (hW : IsAffine W.left) (f : W ⟶ U)
      {x : T.obj (n + 1) (A.obj (op U))} (hx : T.d (n + 1) _ x = 0) :
      P.map f.op (γ.app (op U) (ULift.up ⟨x, hx⟩)) = 0 ↔
        ∃ y, T.d n _ y = T.map _ (A.map f.op) x := by
    rw [← (hγ W hW).eq_zero_iff (x := T.map _ (A.map f.op) x) (by rw [T.d_map, hx, map_zero])]
    exact (ConcreteCategory.congr_hom (γ.naturality f.op) (ULift.up ⟨x, hx⟩)).congr_left.symm
  have hψ {U : (Spec (.of V)).ProEt} (ψ : fractionPoint V ⟶ U)
      {x : T.obj (n + 1) (A.obj (op U))} (hx : T.d (n + 1) _ x = 0) :
      P.map ψ.op (γ.app (op U) (ULift.up ⟨x, hx⟩)) = 0 ↔
        ∃ y, T.d n _ y = T.map _ (A.map ψ.op ≫ κ.hom) x := by
    rw [hf hΩ]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨T.map _ κ.hom y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨T.map _ κ.inv y, ?_⟩⟩
    · rw [T.d_map, hy, ← T.map_comp]
    · rw [T.d_map, hy, ← T.map_comp, Category.assoc, κ.hom_inv_id, Category.comp_id]
  have key {U : (Spec (.of V)).ProEt} (hU : IsAffine U.left) (ψ : fractionPoint V ⟶ U)
      {x : T.obj (n + 1) (A.obj (op U))} (hx : T.d (n + 1) _ x = 0) :
      ∃ W : U.left.Opens, IsClosed (W : Set U.left) ∧ IsAffine W ∧ Set.range ψ.left ⊆ W ∧
        ∀ ψ' : fractionPoint V ⟶ U, Set.range ψ'.left ⊆ W →
          (P.map ψ'.op (γ.app (op U) (ULift.up ⟨x, hx⟩)) = 0 ↔
            P.map ψ.op (γ.app (op U) (ULift.up ⟨x, hx⟩)) = 0) := by
    have := weaklyEtale_specFunctions hU
    obtain ⟨b, hb, hψb, h⟩ := exists_isIdempotentElem_map (B := A.obj (op U)) hT (hB _) hx
      (A.map ψ.op ≫ κ.hom).hom
    obtain ⟨W, hW, hW', h'⟩ := exists_isClosed_of_isIdempotentElem (Y := U.left) (b := b) hb
    refine ⟨W, hW, hW' hU, (h' ψ.left).2 ?_, fun ψ' hψ' ↦ ?_⟩
    · exact (ConcreteCategory.bijective_of_isIso κ.hom).1 (hψb.trans (map_one κ.hom.hom).symm)
    · obtain ⟨y, hy⟩ := h (A.map ψ'.op ≫ κ.hom).hom
        ((congrArg κ.hom ((h' ψ'.left).1 hψ')).trans (map_one κ.hom.hom))
      rw [hψ ψ' hx, hψ ψ hx]
      refine ⟨fun ⟨z, hz⟩ ↦ ⟨z - y, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z + y, ?_⟩⟩
      · rw [map_sub, hz, hy]
        exact sub_sub_cancel _ _
      · rw [map_add, hz, hy]
        exact add_sub_cancel _ _
  refine ⟨?_, fun {U} hU ψ t ↦ ?_, fun {U} hU ψ t h ↦ ?_, fun {U} hU ψ t h ↦ ?_⟩
  · classical
    obtain ⟨b, hb⟩ := hm.of_iso κ.symm
    let f (i : Fin m) : P.obj (op (fractionPoint V)) :=
      if h : T.d (n + 1) _ (b i) = 0 then γ.app _ (ULift.up ⟨b i, h⟩) else 0
    refine Finite.of_surjective f fun t ↦ ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := (hγ _ hΩ).surjective t
    obtain ⟨i, y, hy⟩ := hb x hx
    have hi : T.d (n + 1) _ (b i) = 0 := by
      rw [← sub_sub_cancel x (b i), ← hy, map_sub, hx, T.d_d, sub_zero]
    exact ⟨i, (dif_pos hi).trans (heq hΩ hx hi hy).symm⟩
  · obtain ⟨⟨y, hy⟩, rfl⟩ := (hγ _ hΩ).surjective t
    have := weaklyEtale_specFunctions hU
    obtain ⟨x, hx, h⟩ := exists_map_eq (B := A.obj (op U)) hT (hB _) (y := T.map _ κ.hom y)
      (by rw [T.d_map, hy, map_zero]) .one
    obtain ⟨z, hz⟩ := (h (A.map ψ.op ≫ κ.hom).hom).1 (map_one _)
    have h₁ : T.map (n + 1) κ.inv (T.map _ κ.hom y) = y := by
      rw [← T.map_comp, κ.hom_inv_id, T.map_id]
    have h₂ : T.map (n + 1) κ.inv (T.map _ (A.map ψ.op ≫ κ.hom) x) = T.map _ (A.map ψ.op) x := by
      rw [← T.map_comp, Category.assoc, κ.hom_inv_id, Category.comp_id]
    refine ⟨γ.app _ (ULift.up ⟨x, hx⟩), (ConcreteCategory.congr_hom (γ.naturality ψ.op)
      (ULift.up ⟨x, hx⟩)).symm.trans (heq hΩ _ _ (y := T.map _ κ.inv z) ?_)⟩
    exact (T.d_map _ _ _).trans ((congrArg _ hz).trans ((map_sub _ _ _).trans
      (congrArg₂ _ h₂ h₁)))
  · obtain ⟨⟨x, hx⟩, rfl⟩ := (hγ U hU).surjective t
    obtain ⟨W, hW, hW', hψW, h'⟩ := key hU ψ hx
    refine ⟨W, hW, hψW, ?_⟩
    have hW'' : IsAffine (proEtOpen U W).left := hW'
    have := weaklyEtale_specFunctions hW''
    refine (hf hW'' _ hx).2 (exists_d_eq_of_forall_map (B := A.obj (op (proEtOpen U W))) hT (hB _)
      (by rw [T.d_map, hx, map_zero]) fun φ ↦ ?_)
    let φ' := CommAlgCat.ofHom (X := A.obj (op (proEtOpen U W))) φ
    obtain ⟨ψ', hψ'⟩ := exists_specFunctions_map_eq hW'' (φ' ≫ κ.inv)
    have hr : Set.range (ψ' ≫ proEtOpenι U W).left ⊆ W :=
      Set.range_subset_iff.2 fun x ↦ (ψ'.left x).2
    obtain ⟨y, hy⟩ := (hψ (ψ' ≫ proEtOpenι U W) hx).1 ((h' _ hr).2 h)
    have h₁ : A.map (ψ' ≫ proEtOpenι U W).op ≫ κ.hom = A.map (proEtOpenι U W).op ≫ φ' := by
      rw [op_comp, A.map_comp, Category.assoc, hψ', Category.assoc, κ.inv_hom_id, Category.comp_id]
    exact ⟨y, by rw [hy, h₁, T.map_comp]⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ := (hγ U hU).surjective t
    obtain ⟨W, hW, hW', hψW, h'⟩ := key hU ψ hx
    exact ⟨W, hW, hψW, fun ψ' hψ' h₀ ↦ h ((h' ψ' hψ').1 h₀)⟩

end ComparisonTheorems.GeometricCanonicalBasis
