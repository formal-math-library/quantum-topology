import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.Diagram
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The diagram of a stable affine cover of a smooth variety

A finite cover of a smooth separated scheme by stable affine opens, closed under intersection, whose
members are cut out by one function in the larger ones, gives the diagram of a smooth variety.

## Main results

* `FurtherTheory.EquivariantSheaf.isSmoothVariety_stableDiagram`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothLifting
open TensorProduct

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {X : Over (Spec (.of ℂ))} {V W T : X.left.Opens}

/-- The spectrum of the functions on the intersection of two affine opens is their fibre product. -/
theorem isPullback_fromSpec (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hT : IsAffineOpen T)
    (h1 : T ≤ V) (h2 : T ≤ W) (h : V ⊓ W ≤ T) :
    IsPullback (Spec.map (X.left.presheaf.map (homOfLE h1).op))
      (Spec.map (X.left.presheaf.map (homOfLE h2).op)) hV.fromSpec hW.fromSpec := by
  have h3 := hV.map_fromSpec hT (homOfLE h1).op
  have h4 := hW.map_fromSpec hT (homOfLE h2).op
  have : IsOpenImmersion (Spec.map (X.left.presheaf.map (homOfLE h2).op) ≫ hW.fromSpec) :=
    h4 ▸ inferInstance
  have : IsOpenImmersion (Spec.map (X.left.presheaf.map (homOfLE h2).op)) :=
    IsOpenImmersion.of_comp _ hW.fromSpec
  refine IsOpenImmersion.isPullback _ _ _ _ (h4.trans h3.symm) (le_antisymm (fun x hx => ?_) ?_)
  · obtain ⟨y, hy⟩ : hW.fromSpec x ∈ Set.range hT.fromSpec := by
      rw [hT.range_fromSpec]
      refine h ⟨?_, ?_⟩
      · rw [hV.opensRange_fromSpec] at hx
        exact hx
      · exact hW.range_fromSpec.le ⟨x, rfl⟩
    refine ⟨y, hW.fromSpec.isOpenEmbedding.injective ?_⟩
    rw [← hy, ← h4, Scheme.Hom.comp_apply]
  · rintro _ ⟨y, rfl⟩
    refine ⟨Spec.map (X.left.presheaf.map (homOfLE h1).op) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h3, h4]

/-- The functions on two affine opens of a separated scheme generate those on their
intersection. -/
theorem range_res_sup_range_res [IsSeparated X.hom] (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hT : IsAffineOpen T) (h1 : T ≤ V) (h2 : T ≤ W) (h : V ⊓ W ≤ T) :
    (res X.hom h1).range ⊔ (res X.hom h2).range = ⊤ := by
  let π := Algebra.TensorProduct.productMap (res X.hom h1) (res X.hom h2)
  let i : Spec (.of (Functions X.hom V)) ⟶ X.left := hV.fromSpec
  let j : Spec (.of (Functions X.hom W)) ⟶ X.left := hW.fromSpec
  have hi : i ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Functions X.hom V))) :=
    fromSpec_comp hV
  have hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Functions X.hom W))) :=
    fromSpec_comp hW
  have e1 : IsPullback (Spec.map (CommRingCat.ofHom (res X.hom h1).toRingHom))
      (Spec.map (CommRingCat.ofHom (res X.hom h2).toRingHom)) i j :=
    isPullback_fromSpec hV hW hT h1 h2 h
  have e2 : IsPullback (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℂ)
        (A := Functions X.hom V)).toRingHom)) (i ≫ X.hom) (j ≫ X.hom) := by
    rw [hi, hj]
    exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct ℂ (Functions X.hom V) (Functions X.hom W))
  have key : Spec.map (CommRingCat.ofHom π.toRingHom) =
      e1.isoPullback.hom ≫ pullback.mapDesc i j X.hom ≫ e2.isoPullback.inv := by
    refine e2.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, e2.isoPullback_inv_fst, pullback.lift_fst,
        Category.comp_id, e1.isoPullback_hom_fst, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x =>
        Algebra.TensorProduct.productMap_left_apply (res X.hom h1) (res X.hom h2) x))
    · rw [Category.assoc, Category.assoc, e2.isoPullback_inv_snd, pullback.lift_snd,
        Category.comp_id, e1.isoPullback_hom_snd, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x =>
        Algebra.TensorProduct.productMap_right_apply (res X.hom h1) (res X.hom h2) x))
  have h3 : IsClosedImmersion (Spec.map (CommRingCat.ofHom π.toRingHom)) := key ▸ inferInstance
  rw [← Algebra.TensorProduct.productMap_range]
  refine (AlgHom.range_eq_top π).2 fun b => ?_
  obtain ⟨x, hx⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine
    (Spec.map (CommRingCat.ofHom π.toRingHom))).2
      ((Scheme.ΓSpecIso (.of (Functions X.hom T))).inv b)
  refine ⟨(Scheme.ΓSpecIso (.of (Functions X.hom V ⊗[ℂ] Functions X.hom W))).hom x, ?_⟩
  have h4 := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom π.toRingHom)) x
  refine h4.symm.trans ((congrArg (Scheme.ΓSpecIso (.of (Functions X.hom T))).hom hx).trans ?_)
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (Functions X.hom T))).inv_hom_id b

variable [ModObj multiplicativeGroup X] {κ : Type} [Preorder κ] {V : κ → X.left.Opens}
  (hV : ∀ k, IsAffineOpen (V k)) (hs : ∀ k, IsStableOpen multiplicativeGroup (V k))
  (hle : ∀ {k l}, k ≤ l → V l ≤ V k)

/-- **A stable affine cover of a smooth separated scheme**, closed under intersection and with each
member cut out by one function in the larger ones, gives the diagram of a smooth variety. -/
theorem isSmoothVariety_stableDiagram [Smooth X.hom] [IsSeparated X.hom] [Finite κ] [Nonempty κ]
    (hlub : ∀ k l : κ, ∃ m, IsLUB {k, l} m)
    (hinf : ∀ {k l m : κ}, IsLUB {k, l} m → V k ⊓ V l ≤ V m)
    (hg : ∀ {k l}, k ≤ l → ∃ g : Γ(X.left, V k), V l = X.left.basicOpen g) :
    IsSmoothVariety (stableDiagram hV hs hle) where
  finite := inferInstance
  nonempty := inferInstance
  exists_isLUB := hlub
  smooth k := smooth_functions (hV k)
  exists_function {k l} h := by
    obtain ⟨g, hg⟩ := hg h
    refine ⟨g, fun {m n} hm hn hn' => ?_⟩
    refine (hV m).isLocalization_of_eq_basicOpen (X.left.presheaf.map (homOfLE (hle hm)).op g)
      (homOfLE (hle hn)) ?_
    rw [Scheme.basicOpen_res, ← hg]
    exact le_antisymm (le_inf (hle hn) (hle (hn'.1 (Set.mem_insert _ _))))
      ((inf_comm _ _).le.trans (hinf hn'))
  separated {k l m} hk hl h :=
    range_res_sup_range_res (hV k) (hV l) (hV m) (hle hk) (hle hl) (hinf h)

end FurtherTheory.EquivariantSheaf
