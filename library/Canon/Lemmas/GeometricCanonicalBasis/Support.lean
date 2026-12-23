import Canon.Lemmas.GeometricCanonicalBasis.Constructible
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Conservative

/-!
# Supports of constructible sheaves

A point lies outside the support of a sheaf of `ℚ̄_ℓ`-modules if and only if the inverse image of
the sheaf on some open neighbourhood is zero. The support of a constructible sheaf on a noetherian
scheme consists of the specialisations of the points at which the sheaf is not zero.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {F : AdicSheaf ℓ X}

/-- The inverse image of a sheaf on a weakly étale scheme `W` is zero if and only if the sheaf has
no nonzero sections over the weakly étale schemes over `W`. -/
theorem isZero_pullback_hom_iff (W : X.ProEt) : IsZero ((AdicSheaf.pullback ℓ W.hom).obj F) ↔
    ∀ V : X.ProEt, (V ⟶ W) → Subsingleton (F.val.obj (op V)) := by
  have h : IsZero ((AdicSheaf.pullback ℓ W.hom).obj F) ↔
      Nonempty ((AdicSheaf.restriction ℓ W.hom).obj F ≅ SheafOfModules.free PEmpty) :=
    ⟨fun h ↦ ⟨(restrictionIsoPullback ℓ W.hom).app F ≪≫ h.iso (isZero_free PEmpty)⟩,
      fun ⟨e⟩ ↦ (isZero_free PEmpty).of_iso ((restrictionIsoPullback ℓ W.hom).symm.app F ≪≫ e)⟩
  rw [h, nonempty_restriction_iso_free_iff]
  exact ⟨fun ⟨_, he⟩ V g ↦ (he g).2.subsingleton, fun h ↦ ⟨PEmpty.elim, fun V g ↦
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨0, (h V g).elim _ _⟩⟩⟩⟩

/-- A point lies outside the support if and only if the sheaf is zero on some neighbourhood. -/
theorem notMem_support_iff {x : X} : x ∉ F.support ↔
    ∃ U : X.Opens, x ∈ U ∧ IsZero ((AdicSheaf.pullback ℓ U.ι).obj F) := by
  simp only [AdicSheaf.support, Set.mem_ofPred_eq, not_forall, not_exists, exists_prop,
    not_nontrivial_iff_subsingleton]
  exact exists_congr fun U ↦ and_congr_right fun _ ↦
    (isZero_pullback_hom_iff (Scheme.ProEt.mk U.ι)).symm

/-- The support of a sheaf is closed. -/
theorem isClosed_support : IsClosed F.support := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_)
  obtain ⟨U, hU, h⟩ := notMem_support_iff.1 hx
  exact ⟨U, fun y hy ↦ notMem_support_iff.2 ⟨U, hy, h⟩, U.2, hU⟩

/-- The inverse image along a composition is zero if and only if the iterated inverse image is. -/
theorem isZero_pullback_comp_iff {Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) :
    IsZero ((AdicSheaf.pullback ℓ (g ≫ f)).obj F) ↔
      IsZero ((AdicSheaf.pullback ℓ g).obj ((AdicSheaf.pullback ℓ f).obj F)) :=
  ((AdicSheaf.pullbackComp ℓ g f).app F).symm.isZero_iff

/-- If the inverse image of a sheaf along `f` is zero, so is the one along `g ≫ f`. -/
theorem isZero_pullback_comp {Z : Scheme.{u}} (g : Z ⟶ Y) {f : Y ⟶ X}
    (h : IsZero ((AdicSheaf.pullback ℓ f).obj F)) : IsZero ((AdicSheaf.pullback ℓ (g ≫ f)).obj F) :=
  (isZero_pullback_comp_iff g f).2 (Functor.map_isZero _ h)

/-- The support of an inverse image is contained in the inverse image of the support. -/
theorem support_pullback_subset (f : Y ⟶ X) :
    ((AdicSheaf.pullback ℓ f).obj F).support ⊆ f ⁻¹' F.support := fun y hy ↦ by
  by_contra hy'
  obtain ⟨U, hU, h⟩ := notMem_support_iff.1 hy'
  exact notMem_support_iff.2
    ⟨f ⁻¹ᵁ U, hU, (isZero_pullback_comp_iff _ f).1 (morphismRestrict_ι f U ▸
      isZero_pullback_comp _ h)⟩ hy

/-- The support of the middle term of an exact sequence is contained in the union of the supports of
the other two terms. -/
theorem support_subset_of_exact {S : ShortComplex (AdicSheaf ℓ X)} (hS : S.Exact) :
    S.X₂.support ⊆ S.X₁.support ∪ S.X₃.support := fun x hx ↦ by
  by_contra! h
  obtain ⟨U, hU, h₁⟩ := notMem_support_iff.1 fun h' ↦ h (.inl h')
  obtain ⟨V, hV, h₃⟩ := notMem_support_iff.1 fun h' ↦ h (.inr h')
  have h₁ := isZero_pullback_comp (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) h₁
  have h₃ := isZero_pullback_comp (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) h₃
  rw [X.homOfLE_ι] at h₁ h₃
  exact notMem_support_iff.2 ⟨U ⊓ V, ⟨hU, hV⟩,
    (hS.map (AdicSheaf.pullback ℓ (U ⊓ V).ι)).isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)⟩ hx

/-- A sheaf is zero if its restrictions to the members of an open cover are zero. -/
theorem isZero_of_isOpenImmersion {ι : Type*} {Z : ι → Scheme.{u}} (i : ∀ j, Z j ⟶ X)
    [∀ j, IsOpenImmersion (i j)] (hi : ∀ x, ∃ j, x ∈ Set.range (i j))
    (h : ∀ j, IsZero ((AdicSheaf.pullback ℓ (i j)).obj F)) : IsZero F :=
  support_eq_empty_iff.1 <| Set.eq_empty_of_forall_notMem fun x ↦ notMem_support_iff.2 <| by
    obtain ⟨j, hj⟩ := hi x
    exact ⟨(i j).opensRange, hj, (i j).isoOpensRange_inv_comp ▸ isZero_pullback_comp _ (h j)⟩

/-- The image of the restriction of a morphism to an open subscheme. -/
theorem mem_range_morphismRestrict_iff (f : Y ⟶ X) (U : X.Opens) {x : U} :
    x ∈ Set.range (f ∣_ U) ↔ x.1 ∈ Set.range f := by
  rw [morphismRestrict_base]
  exact Set.ext_iff.1 (Set.range_restrictPreimage _ _) x

/-- A sheaf is zero if its inverse images along the members of a finite family of quasi-compact
morphisms that covers the scheme are zero. -/
theorem isZero_of_finite {ι : Type*} [Finite ι] {Z : ι → Scheme.{u}} (i : ∀ j, Z j ⟶ X)
    [∀ j, QuasiCompact (i j)] (hi : ∀ x, ∃ j, x ∈ Set.range (i j))
    (h : ∀ j, IsZero ((AdicSheaf.pullback ℓ (i j)).obj F)) : IsZero F := by
  refine isZero_of_isOpenImmersion (fun U : X.affineOpens ↦ U.1.ι) (fun x ↦ ?_) fun U ↦ ?_
  · obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    exact ⟨⟨U, hU⟩, ⟨x, hxU⟩, rfl⟩
  · have hU : IsAffine U.1 := U.2
    have (j : ι) : ∃ (R : CommRingCat.{u}) (g : Spec R ⟶ i j ⁻¹ᵁ U.1), Function.Surjective g :=
      compactSpace_iff_exists.1 (isCompact_iff_compactSpace.1
        (QuasiCompact.isCompact_preimage _ U.1.2 U.2.isCompact))
    choose R g hg using this
    let f : ∐ (fun j ↦ Spec (R j)) ⟶ U.1 := Sigma.desc fun j ↦ g j ≫ i j ∣_ U.1
    have hf (j : ι) : Sigma.ι (fun j ↦ Spec (R j)) j ≫ f = g j ≫ i j ∣_ U.1 := Sigma.ι_desc _ _
    have : Surjective f := ⟨fun x ↦ by
      obtain ⟨j, hj⟩ := hi x.1
      obtain ⟨w, hw⟩ := (mem_range_morphismRestrict_iff (i j) U.1).2 hj
      obtain ⟨y, rfl⟩ := hg j w
      exact ⟨_, (congrArg (fun f : Spec (R j) ⟶ U.1 ↦ f y) (hf j)).trans hw⟩⟩
    refine isZero_of_isZero_pullback ℓ (f := f) (isZero_of_isOpenImmersion
      (Sigma.ι fun j ↦ Spec (R j)) (fun x ↦ (sigmaOpenCover fun j ↦ Spec (R j)).exists_eq x)
        fun j ↦ ?_)
    rw [← isZero_pullback_comp_iff, ← isZero_pullback_comp_iff, hf j, Category.assoc,
      morphismRestrict_ι, ← Category.assoc]
    exact isZero_pullback_comp _ (h j)

/-- The sheaf is zero at every point outside its support. -/
theorem isZero_pullback_fromSpecResidueField {x : X} (hx : x ∉ F.support) :
    IsZero ((AdicSheaf.pullback ℓ (X.fromSpecResidueField x)).obj F) := by
  obtain ⟨U, hU, h⟩ := notMem_support_iff.1 hx
  have h₁ : Set.range (X.fromSpecResidueField x) ⊆ Set.range U.ι := by
    simpa [Scheme.range_fromSpecResidueField] using hU
  exact IsOpenImmersion.lift_fac U.ι (X.fromSpecResidueField x) h₁ ▸ isZero_pullback_comp _ h

/-- An inverse image is zero at a point if and only if the sheaf is zero at the image of the
point. -/
theorem isZero_pullback_pullback_iff (f : Y ⟶ X) (y : Y) :
    IsZero ((AdicSheaf.pullback ℓ (Y.fromSpecResidueField y)).obj
      ((AdicSheaf.pullback ℓ f).obj F)) ↔
        IsZero ((AdicSheaf.pullback ℓ (X.fromSpecResidueField (f y))).obj F) := by
  rw [← isZero_pullback_comp_iff, ← f.SpecMap_residueFieldMap_fromSpecResidueField y,
    isZero_pullback_comp_iff]
  have : Surjective (Spec.map (f.residueFieldMap y)) := inferInstance
  exact ⟨isZero_of_isZero_pullback ℓ, Functor.map_isZero _⟩

/-- **The support of a constructible sheaf** on a noetherian scheme consists of the specialisations
of the points at which the sheaf is not zero. -/
theorem mem_support_iff [NoetherianSpace X] (hF : F.IsConstructible) {x : X} : x ∈ F.support ↔
    ∃ y, y ⤳ x ∧ ¬ IsZero ((AdicSheaf.pullback ℓ (X.fromSpecResidueField y)).obj F) := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy, h⟩ ↦ by_contra fun hx ↦ h (isZero_pullback_fromSpecResidueField
    fun hy' ↦ hx (hy.mem_closed isClosed_support hy'))⟩
  by_contra! h
  obtain ⟨ι, hι, Z, i, hi, hZ, hc, hF, -⟩ := exists_stratification hF hF
  let J := {j // IsZero ((AdicSheaf.pullback ℓ (i j)).obj F)}
  let U : X.Opens := ⟨(⋃ j : {j // ¬ IsZero ((AdicSheaf.pullback ℓ (i j)).obj F)},
    closure (Set.range (i j)))ᶜ, (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure).isOpen_compl⟩
  have (j : ι) : NoetherianSpace (Z j) := (i j).isEmbedding.isInducing.noetherianSpace
  refine notMem_support_iff.2 ⟨U, fun hx ↦ ?_, isZero_of_finite (fun j : J ↦ i j ∣_ U)
    (fun y ↦ ?_) fun j ↦ ?_⟩ hx
  · obtain ⟨⟨j, hj⟩, hx⟩ := Set.mem_iUnion.1 hx
    let η : Z j := genericPoint (Z j)
    have hη : i j η ⤳ x := by
      refine specializes_iff_mem_closure.2 (closure_minimal ?_ isClosed_closure hx)
      rintro _ ⟨z, rfl⟩
      exact specializes_iff_mem_closure.1 ((genericPoint_specializes z).map (i j).continuous)
    exact hj ((hF j).isZero_of_isZero_pullback ((Z j).fromSpecResidueField η)
      ((isZero_pullback_pullback_iff _ _).2 (h _ hη)))
  · obtain ⟨j, hy⟩ := hc y.1
    exact ⟨⟨j, by_contra fun hj ↦ y.2 (Set.mem_iUnion.2 ⟨⟨j, hj⟩, subset_closure hy⟩)⟩,
      (mem_range_morphismRestrict_iff (i j) U).2 hy⟩
  · exact (isZero_pullback_comp_iff _ _).1 (morphismRestrict_ι (i j) U ▸ isZero_pullback_comp _ j.2)

end ComparisonTheorems.GeometricCanonicalBasis
