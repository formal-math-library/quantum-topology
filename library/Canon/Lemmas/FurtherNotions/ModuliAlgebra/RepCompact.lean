/-
The locally finite-dimensional objects of `Rep_q(G)` form a locally finitely presentable category.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepAbelian
import Canon.Lemmas.PrTensor.ModuleCompact
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Compact objects among the locally finite-dimensional objects of `Rep_q(G)`

A linear map from a finite-dimensional object to an object of a filtered diagram that becomes a
morphism in the colimit is one at a later stage, since the failure to be one lies in a
finite-dimensional subobject.  So the finite-dimensional objects are compact, and they generate.

* `isLocallyFinitelyPresentable`: the category is locally finitely presentable.
* `isFinitelyPresentable_iff_finite`: an object is compact exactly when it is finite-dimensional.
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace FurtherNotions.ModuliAlgebra

open QuantumGroup

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {I : Type u} [Fintype I] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

/-- Every finite-dimensional subspace of a locally finite-dimensional object lies in a
finite-dimensional subobject. -/
theorem exists_finite_subobject_of_fg (X : LocallyFiniteLusztigRep G k q)
    (S : Submodule k X.obj.V) (hS : S.FG) : ∃ N : Submodule k X.obj.V, S ≤ N ∧
      Module.Finite k N ∧ (∀ a, ∀ w ∈ N, X.obj.ρ a w ∈ N) ∧
        ∀ x, ∀ w ∈ N, X.obj.proj x w ∈ N := by
  refine Submodule.fg_induction (motive := fun S _ => ∃ N : Submodule k X.obj.V, S ≤ N ∧
      Module.Finite k N ∧ (∀ a, ∀ w ∈ N, X.obj.ρ a w ∈ N) ∧
        ∀ x, ∀ w ∈ N, X.obj.proj x w ∈ N) (fun v => ?_) ?_ S hS
  · obtain ⟨N, hv, hN, hNρ, hNW⟩ := X.property v
    exact ⟨N, (Submodule.span_singleton_le_iff_mem v N).2 hv, hN, hNρ,
      fun x w => proj_mem_of_le hNW x⟩
  · rintro S T - - ⟨N, hSN, hN, hNρ, hNp⟩ ⟨M, hTM, hM, hMρ, hMp⟩
    refine ⟨N ⊔ M, sup_le_sup hSN hTM, inferInstance, fun a u hu => ?_, fun x u hu => ?_⟩ <;>
    · obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add]
      first
      | exact Submodule.add_mem_sup (hNρ a n hn) (hMρ a m hm)
      | exact Submodule.add_mem_sup (hNp x n hn) (hMp x m hm)

/-- A linear map from a finite-dimensional object to an object of a filtered diagram that is a
morphism in the colimit becomes a morphism at a later stage. -/
theorem exists_hom_of_linearMap {J : Type u} [SmallCategory J] [IsFiltered J]
    {K : J ⥤ LocallyFiniteLusztigRep G k q} {s : Cocone K}
    (hs : IsColimit ((underlying G k q).mapCocone s)) {X : LocallyFiniteLusztigRep G k q}
    [Module.Finite k X.obj.V] (f : X ⟶ s.pt) {j : J} (i : K.obj j ⟶ s.pt) (hi : i = s.ι.app j)
    (φ : X.obj.V →ₗ[k] (K.obj j).obj.V) (hφ : ∀ v, i.hom.1 (φ v) = f.hom.1 v) :
    ∃ (l : J) (a : j ⟶ l) (g : X ⟶ K.obj l), ∀ v, g.hom.1 v = (K.map a).hom.1 (φ v) := by
  obtain ⟨N, hφN, hN, hNρ, hNp⟩ := exists_finite_subobject_of_fg (K.obj j) (LinearMap.range φ)
    (Module.Finite.iff_fg.1 inferInstance)
  let D : Submodule k (K.obj j).obj.V := N ⊓ LinearMap.ker i.hom.1
  have hD : IsFinitelyPresentable.{u} (ModuleCat.of k D) :=
    (PrTensorLemmas.isFinitelyPresentable_iff_finite (R := k) _).2
      (inferInstanceAs (Module.Finite k D))
  obtain ⟨l, a, b, hab⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hs
    (X := ModuleCat.of k D) (i := j) (j := j)
    (ModuleCat.ofHom D.subtype) 0 (ModuleCat.hom_ext (LinearMap.ext fun w => by
      subst hi
      exact (LinearMap.mem_ker.1 w.2.2).trans (map_zero (s.ι.app j).hom.1).symm))
  have hD0 : ∀ w ∈ D, (K.map a).hom.1 w = 0 := fun w hw =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hab.trans zero_comp)) ⟨w, hw⟩
  have key : ∀ u v, u ∈ N → v ∈ N → i.hom.1 u = i.hom.1 v →
      (K.map a).hom.1 u = (K.map a).hom.1 v := fun u v hu hv h => by
    rw [← sub_eq_zero, ← map_sub]
    exact hD0 _ ⟨sub_mem hu hv, by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, h, sub_self]⟩
  have hφ' : ∀ v, φ v ∈ N := fun v => hφN ⟨v, rfl⟩
  refine ⟨l, a, ObjectProperty.homMk ⟨(K.map a).hom.1 ∘ₗ φ, fun c => LinearMap.ext fun v => ?_,
    fun x v hv => ?_⟩, fun v => rfl⟩
  · have h := LinearMap.congr_fun ((K.map a).hom.2.1 c) (φ v)
    refine (key _ _ (hφ' _) (hNρ c _ (hφ' v)) ?_).trans h
    have h1 := LinearMap.congr_fun (i.hom.2.1 c) (φ v)
    have h2 := LinearMap.congr_fun (f.hom.2.1 c) v
    exact (hφ _).trans (h2.trans ((congrArg _ (hφ v).symm).trans h1.symm))
  · have h1 := LinearMap.congr_fun ((K.obj j).obj.comp_proj i.hom.2.2 x) (φ v)
    have h2 := LinearMap.congr_fun (X.obj.comp_proj f.hom.2.2 x) v
    have h3 : (K.map a).hom.1 (φ v) = (K.map a).hom.1 ((K.obj j).obj.proj x (φ v)) :=
      key _ _ (hφ' v) (hNp x _ (hφ' v)) (((hφ v).trans (congrArg f.hom.1
        (X.obj.proj_of_mem hv).symm)).trans
          (h2.trans ((congrArg (s.pt.obj.proj x) (hφ v).symm).trans h1.symm)))
    exact (congrArg (· ∈ (K.obj l).obj.weight x) h3).mpr
      ((K.map a).hom.2.2 x _ ((K.obj j).obj.proj_mem x _))

/-- **A finite-dimensional object is compact.** -/
theorem isFinitelyPresentable_of_finite (X : LocallyFiniteLusztigRep G k q)
    [Module.Finite k X.obj.V] : IsFinitelyPresentable.{u} X := by
  have := preservesColimits_underlying G k q
  have hX : IsFinitelyPresentable.{u} ((underlying G k q).obj X) :=
    (PrTensorLemmas.isFinitelyPresentable_iff_finite (R := k) _).2
      (inferInstanceAs (Module.Finite k X.obj.V))
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {s} hs => ⟨Types.FilteredColimit.isColimitOf _ _
    (fun (f : X ⟶ s.pt) => ?_) fun i j (g : X ⟶ K.obj i) (g' : X ⟶ K.obj j) h => ?_⟩⟩⟩⟩
  · have hU := isColimitOfPreserves (underlying G k q) hs
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hU
      ((underlying G k q).map f)
    obtain ⟨l, a, g, hg⟩ := exists_hom_of_linearMap hU f (s.ι.app j) rfl p.hom fun v =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hp) v
    refine ⟨l, g, ObjectProperty.hom_ext _ (LusztigRep.hom_ext (LinearMap.ext fun v => ?_))⟩
    have h1 := LinearMap.congr_fun (congrArg (fun h : K.obj j ⟶ s.pt => h.hom.1) (s.w a)) (p.hom v)
    have h2 : f.hom.1 v = (s.ι.app j).hom.1 (p.hom v) :=
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hp) v).symm
    exact h2.trans (h1.symm.trans (congrArg (s.ι.app l).hom.1 (hg v).symm))
  · have hU := isColimitOfPreserves (underlying G k q) hs
    obtain ⟨l, a, b, hab⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hU
      ((underlying G k q).map g) ((underlying G k q).map g')
      (congrArg (underlying G k q).map h)
    exact ⟨l, a, b, (underlying G k q).map_injective
      (((underlying G k q).map_comp _ _).trans (hab.trans ((underlying G k q).map_comp _ _).symm))⟩

variable (G k q) in
/-- There is a small family of finite-dimensional objects such that every finite-dimensional
object is isomorphic to one of them. -/
theorem exists_small_finite : ∃ P : ObjectProperty (LocallyFiniteLusztigRep G k q),
    ObjectProperty.Small.{u} P ∧ (∀ X, P X → Module.Finite k X.obj.V) ∧
      ∀ X : LocallyFiniteLusztigRep G k q, Module.Finite k X.obj.V →
        ∃ Y, P Y ∧ Nonempty (X ≅ Y) := by
  -- the structure of a finite-dimensional object in coordinates
  let T : Type u := Σ n : ℕ, (RestrictedUq G.latticeDatum k q → Module.End k (Fin n → k)) ×
    (Λ → Submodule k (Fin n → k))
  let R : T → LocallyFiniteLusztigRep G k q → Prop := fun t X =>
    ∃ e : X.obj.V ≃ₗ[k] (Fin t.1 → k), (∀ a v, e (X.obj.ρ a v) = t.2.1 a (e v)) ∧
      ∀ x v, v ∈ X.obj.weight x ↔ e v ∈ t.2.2 x
  let F : {t : T // ∃ X, R t X} → LocallyFiniteLusztigRep G k q := fun t => t.2.choose
  refine ⟨ObjectProperty.ofObj F, inferInstance, ?_, fun X hX => ?_⟩
  · rintro _ ⟨t⟩
    obtain ⟨e, -⟩ := t.2.choose_spec
    exact Module.Finite.equiv e.symm
  · let e := (Module.finBasis k X.obj.V).equivFun
    let t : T := ⟨_, fun a => e.conj (X.obj.ρ a), fun x => (X.obj.weight x).map e.toLinearMap⟩
    have h1 : ∀ a v, e (X.obj.ρ a v) = t.2.1 a (e v) := fun a v => by
      simp [t, LinearEquiv.conj_apply]
    have h2 : ∀ x v, v ∈ X.obj.weight x ↔ e v ∈ t.2.2 x := fun x v => by simp [t]
    have ht : ∃ X, R t X := ⟨X, e, h1, h2⟩
    obtain ⟨e', h1', h2'⟩ := ht.choose_spec
    refine ⟨F ⟨t, ht⟩, ⟨_⟩, ⟨ObjectProperty.isoMk _ (LusztigRep.isoOfLinearEquiv
      (e.trans e'.symm) (fun a => LinearMap.ext fun v => e'.injective ?_)
      (fun x v hv => (h2' x _).2 ?_) fun x w hw => (h2 x _).2 ?_)⟩⟩
    · refine (e'.apply_symm_apply _).trans ((h1 a v).trans ?_)
      refine Eq.trans ?_ (h1' a _).symm
      exact congrArg _ (e'.apply_symm_apply _).symm
    · exact (congrArg (· ∈ t.2.2 x) (e'.apply_symm_apply (e v))).mpr ((h2 x v).1 hv)
    · exact (congrArg (· ∈ t.2.2 x) (e.apply_symm_apply (e' w))).mpr ((h2' x w).1 hw)

/-- Every vector of an object lies in the image of a morphism from a finite-dimensional one. -/
theorem exists_finite_hom (X : LocallyFiniteLusztigRep G k q) (v : X.obj.V) :
    ∃ (Y : LocallyFiniteLusztigRep G k q) (f : Y ⟶ X), Module.Finite k Y.obj.V ∧
      v ∈ LinearMap.range f.hom.1 := by
  obtain ⟨N, hv, hN, hNρ, hNp⟩ := exists_finite_subobject_of_fg X _ (Submodule.fg_span_singleton v)
  exact ⟨⟨X.obj.restrict N hNρ hNp, isLocallyFiniteDim_of_injective
    (X.obj.restrictι N hNρ hNp) Subtype.val_injective X.property⟩,
    ObjectProperty.homMk (X.obj.restrictι N hNρ hNp), hN,
    ⟨v, hv (Submodule.mem_span_singleton_self v)⟩, rfl⟩

variable (G k q) in
/-- A small family of finite-dimensional objects is a strong generator. -/
theorem exists_isStrongGenerator : ∃ P : ObjectProperty (LocallyFiniteLusztigRep G k q),
    ObjectProperty.Small.{u} P ∧ (∀ X, P X → Module.Finite k X.obj.V) ∧ P.IsStrongGenerator := by
  obtain ⟨P, hP, hfin, hiso⟩ := exists_small_finite G k q
  have hcov : ∀ (X : LocallyFiniteLusztigRep G k q) (v : X.obj.V),
      ∃ Y, P Y ∧ ∃ f : Y ⟶ X, v ∈ LinearMap.range f.hom.1 := fun X v => by
    obtain ⟨Y, f, hY, w, hw⟩ := exists_finite_hom X v
    obtain ⟨Z, hZ, ⟨e⟩⟩ := hiso Y hY
    exact ⟨Z, hZ, e.inv ≫ f, e.hom.hom.1 w, (congrArg f.hom.1 (LinearMap.congr_fun
      (congrArg (fun h : Y ⟶ Y => h.hom.1) e.hom_inv_id) w)).trans hw⟩
  refine ⟨P, hP, hfin, ObjectProperty.isStrongGenerator_iff.2 ⟨fun X Y f g h => ?_,
    fun X Y i _ hi => isIso_of_bijective i ⟨?_, fun y => ?_⟩⟩⟩
  · refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (LinearMap.ext fun v => ?_))
    obtain ⟨Z, hZ, p, w, rfl⟩ := hcov X v
    exact LinearMap.congr_fun (congrArg (fun h : Z ⟶ Y => h.hom.1) (h Z hZ p)) w
  · exact injective_of_mono i
  · obtain ⟨Z, hZ, p, w, rfl⟩ := hcov Y y
    obtain ⟨r, hr⟩ := hi Z hZ p
    exact ⟨r.hom.1 w, LinearMap.congr_fun (congrArg (fun h : Z ⟶ Y => h.hom.1) hr) w⟩

variable (G k q) in
/-- **The category of locally finite-dimensional objects of `Rep_q(G)` is locally finitely
presentable.** -/
theorem isLocallyFinitelyPresentable :
    IsLocallyFinitelyPresentable.{u} (LocallyFiniteLusztigRep G k q) := by
  have := hasColimits G k q
  obtain ⟨P, hP, hfin, hgen⟩ := exists_isStrongGenerator G k q
  exact (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2 ⟨P, hP, hgen,
    fun X hX => have := hfin X hX; isFinitelyPresentable_of_finite X⟩

/-- **An object is compact exactly when it is finite-dimensional.** -/
theorem isFinitelyPresentable_iff_finite (X : LocallyFiniteLusztigRep G k q) :
    IsFinitelyPresentable.{u} X ↔ Module.Finite k X.obj.V := by
  refine ⟨fun h => ?_, fun _ => isFinitelyPresentable_of_finite X⟩
  have := hasColimits G k q
  have := preservesColimits_underlying G k q
  obtain ⟨P, hP, hfin, hgen⟩ := exists_isStrongGenerator G k q
  let Q : ObjectProperty (LocallyFiniteLusztigRep G k q) := fun X => Module.Finite k X.obj.V
  have hQ : ∀ (J : Type u) [SmallCategory J] (_ : HasCardinalLT (Arrow J) Cardinal.aleph0.{u}),
      Q.IsClosedUnderColimitsOfShape J := fun J _ hJ => ⟨fun Y ⟨c⟩ => by
    have : Finite (Arrow J) := (hasCardinalLT_aleph0_iff _).1 hJ
    have : Finite J := Finite.of_injective (fun j => Arrow.mk (𝟙 j)) fun i j h =>
      congrArg Arrow.leftFunc.obj h
    have hU := isColimitOfPreserves (underlying G k q) c.isColimit
    have h : (⊤ : Submodule k ((underlying G k q).mapCocone (Cocone.mk Y c.ι)).pt).FG := by
      rw [← iSup_range_leg hU]
      refine Submodule.fg_iSup _ fun j => ?_
      have : Module.Finite k (c.diag.obj j).obj.V := c.prop_diag_obj j
      exact Module.Finite.iff_fg.1 (Module.Finite.range _)
    exact ⟨h⟩⟩
  have : Q.IsClosedUnderIsomorphisms := ⟨fun {X Y} e h =>
    have : Module.Finite k X.obj.V := h
    Module.Finite.of_surjective e.hom.hom.1
      (ConcreteCategory.bijective_of_isIso ((underlying G k q).map e.hom)).2⟩
  have h1 := IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hgen
    (κ := Cardinal.aleph0.{u}) fun X hX => have := hfin X hX; isFinitelyPresentable_of_finite X
  exact P.colimitsCardinalClosure_le _ hQ hfin _ (h1 ▸ h)

end FurtherNotions.ModuliAlgebra

end
