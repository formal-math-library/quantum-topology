import Canon.Lemmas.HigherCat.ConstantObjects
import Canon.Lemmas.HigherCat.NerveComponents
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ConstantBundles
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Existence
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.RigidSlide
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.VertexFibres

/-!
# Constructible bundles in products with given fibres are all constructible bundles

The map from the simplicial space of constructible bundles in products with given fibres, which has
a set of objects, to the one of all constructible bundles is fully faithful in all degrees, and it
meets every path component of objects.

## Main results

* `HigherFusion.FibredBundle.isFullyFaithfulAt_toManifolds`
* `HigherFusion.FibredBundle.surjective_mapπ₀_toManifolds`
-/

open CategoryTheory Opposite

noncomputable section

namespace HigherFusion.FibredBundle

open ConstructibleBundle
open HigherCat (constObj diagNerve sigmaDesc vertexPower IsWeakEquivalence
  isWeakEquivalence_of_isIso)
open ParameterSpace (simplex)
open Region (toVertexHom)

variable {P : ParameterSpace} {n : ℕ}

/-- The isomorphism of the fibres given by one of the restrictions to a vertex. -/
def fibreIsoOfPoint {V : WalledFibre} {b : Family (fun _ : Fin (0 + 1) => V) P}
    {X : ConstructibleBundle P n} {v : Fin (n + 1)}
    (e : b.toConstructible ≅ X.reindex (toVertexHom v)) : (V.const P).Iso (X.fibre v) Set.univ :=
  (fibreIso e 0).congr (fibre_toConstructible b _ _ 0) (fibre_reindex (toVertexHom v) X 0)

variable {N L : SimplexCategoryᵒᵖ} {D : Fin (N.unop.len + 1) → WalledFibre}

/-- Isomorphisms from given fibres to the restrictions of a constructible bundle to the vertices
lift to an isomorphism from a bundle with these fibres. -/
theorem exists_lift (c : (bundleGroupoid linkedBundles N.unop.len).obj L)
    (e : constObj (vertexFibres D) L ⟶ ((vertexFunctor linkedBundles N).app L).toFunctor.obj c) :
    ∃ (a : Rigid D (simplex L.unop.len)) (f : (Rigid.toBundles D L).obj a ≅ c),
      ((vertexFunctor linkedBundles N).app L).toFunctor.map f.hom =
        eqToHom (vertexFunctor_obj a) ≫ e := by
  let X : ConstructibleBundle (simplex L.unop.len) N.unop.len :=
    (groupoidForget linkedBundles N.unop.len L).obj c
  have h v : (constObj (vertexFibres D) L) v = pointBundle (D v) L := constObj_pointBundle (D v) L
  let e' (v) : pointBundle (D v) L ⟶
      ((groupoidReindex linkedBundles (toVertexHom v)).app L).toFunctor.obj c :=
    eqToHom (h v).symm ≫ e v
  let b₀ (v) : Family (fun _ : Fin (0 + 1) => D v) (simplex L.unop.len) :=
    (nonempty_unique_space (fun _ => D v) L).some.default.1
  let E (v) : (b₀ v).toConstructible ≅ X.reindex (toVertexHom v) :=
    (ObjectProperty.ι _).mapIso (e' v).iso
  obtain ⟨b, Φ, hΦ⟩ := X.exists_fibredBundle (fun v => (D v).isManifold_const _)
    (fun v => (D v).isFibreBundle_const _) fun v => fibreIsoOfPoint (E v)
  let a : Rigid D (simplex L.unop.len) := ⟨b, HasConstructibleLinks.of_iso Φ.symm c.of.property⟩
  refine ⟨a, Core.isoMk (x := (Rigid.toBundles D L).obj a) (y := c) (ObjectProperty.isoMk _ Φ),
    funext fun v => ?_⟩
  have h₁ : (eqToHom (vertexFunctor_obj a) ≫ e) v = eqToHom (groupoidReindex_obj a v) ≫ e' v :=
    (congrArg (· ≫ e v) (Functor.eqToHom_proj (vertexFunctor_obj a) v)).trans
      (eqToHom_trans_assoc _ _ _).symm
  have h₂ := congrArg (groupoidForget linkedBundles 0 L).obj (groupoidReindex_obj a v)
  have h₃ : (groupoidForget linkedBundles 0 L).map (eqToHom (groupoidReindex_obj a v) ≫ e' v) =
      eqToHom h₂ ≫ (E v).hom :=
    (Functor.map_comp _ _ _).trans (congrArg (· ≫ (E v).hom) (eqToHom_map _ _))
  refine Eq.trans (groupoidForget_map_injective (Eq.trans ?_ h₃.symm)) h₁.symm
  refine (reindexFunctor_map_eq_iff Φ.hom v _).2 fun x hx hx' => ?_
  have e₀ : (x.1, x.2.1, 1) = x := Prod.ext rfl (Prod.ext rfl hx'.symm)
  have h₄ := hΦ v (x.1, x.2.1) hx.1
  rw [e₀] at h₄
  have h₅ := map_eqToHom_comp h₂ (E v).hom 0 (w := (x.1, x.2.1, 1)) (w' := (x.1, x.2.1, 1))
    HEq.rfl rfl
  exact ⟨h₄.1.trans h₅.1.symm, (funext h₄.2).trans h₅.2.symm⟩

/-- The map to the constructible bundles, in terms of classifying spaces. -/
theorem toManifolds_comp (N : SimplexCategoryᵒᵖ) :
    toManifolds.app N ≫ (diagBundleGroupoid linkedBundles N).hom = sigmaDesc toGroupoid := by
  have h (D : Fin (N.unop.len + 1) → WalledFibre) :
      (toGroupoid D ≫ (diagBundleGroupoid linkedBundles N).inv) ≫
        (diagBundleGroupoid linkedBundles N).hom = toGroupoid D := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg sigmaDesc (funext h)

/-- **The map to the constructible bundles is fully faithful in every degree.** -/
theorem isFullyFaithfulAt_toManifolds (N : SimplexCategoryᵒᵖ) :
    HigherCat.IsFullyFaithfulAt toManifolds N := by
  have h := HigherCat.isHomotopyPullback_constantObjects (vertexFunctor linkedBundles N)
    (fun L => inferInstanceAs (IsGroupoid (Fin (N.unop.len + 1) → Core
      (ObjectProperty.FullSubcategory
        (linkedBundles.holds : ConstructibleBundle (simplex L.unop.len) 0 → Prop)))))
    (exists_hom_constObj_simplicialPower N) vertexFibres rigidGroupoidι toBundles_comp_vertexFunctor
    (fun _ _ _ _ f hf => existsUnique_rigid ((vertexFunctor_map_eq_iff f _).1 hf))
    fun _ _ => exists_lift
  let p := HigherCat.diagNervePower (bundleGroupoid linkedBundles 0) N
  refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_sigmaMap _ isWeakEquivalence_rigidObjects)
    (isWeakEquivalence_of_isIso (diagBundleGroupoid linkedBundles N).hom)
    (isWeakEquivalence_of_isIso
      (HigherCat.SpacesWithVertices.vertexPowerIso nonempty_unique_space N).hom)
    (isWeakEquivalence_of_isIso ((vertexPower.obj N).mapIso
      (diagBundleGroupoid linkedBundles (op (.mk 0))) ≪≫ p.symm).hom) (toManifolds_comp N) rfl
    ?_ ?_ (HigherCat.toVertexObjects_naturality toManifolds N) h.w).2 h
  · exact (Category.assoc ..).symm.trans ((Iso.comp_inv_eq _).2
      ((diagBundleGroupoid_vertexFunctor linkedBundles N).symm.trans (Category.assoc ..).symm))
  · have h₁ := (Functor.map_comp (vertexPower.obj N) _ _).symm.trans
      (congrArg (vertexPower.obj N).map (toManifolds_comp (op (.mk 0))))
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ p.inv) h₁).trans ?_)
    ext L y : 4
    exact congrArg (Functor.const (Fin (L.unop.len + 1))).obj (funext fun v =>
      (toBundles_obj_point (y v).2).trans (constObj_pointBundle ((y v).1 0) L).symm)

/-- **The map to the constructible bundles meets every path component of objects.** -/
theorem surjective_mapπ₀_toManifolds :
    Function.Surjective (SSet.mapπ₀ (toManifolds.app (op (.mk 0)))) := fun c => by
  let ε := diagBundleGroupoid linkedBundles (op (.mk 0))
  obtain ⟨F, hF⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ ε.hom c)
  let F : Fin (0 + 1) ⥤ (bundleGroupoid linkedBundles 0).obj (op (.mk 0)) := F
  let X : ConstructibleBundle (simplex 0) 0 := (groupoidForget linkedBundles 0 _).obj (F.obj 0)
  let D (j : Fin (0 + 1)) : WalledFibre := ⟨X.fibre j, X.isManifold_fibre j⟩
  obtain ⟨b, Φ, -⟩ := X.exists_fibredBundle (fun j => (D j).isManifold_const _)
    (fun j => (D j).isFibreBundle_const _) fun j =>
      (FramedFamily.exists_iso_constant _ (D j).2.1 (D j).2.2 _).some
  let a : Rigid D (simplex 0) := ⟨b, HasConstructibleLinks.of_iso Φ.symm (F.obj 0).of.property⟩
  let f : (Rigid.toBundles D (op (.mk 0))).obj a ⟶ F.obj 0 := ⟨ObjectProperty.isoMk _ Φ⟩
  let y : (spaces.total.obj (op (.mk 0))).obj (op (.mk 0)) := ⟨D, a⟩
  have h : SSet.π₀.mk ((sigmaDesc toGroupoid).app (op (.mk 0)) y) = SSet.mapπ₀ ε.hom c :=
    (HigherCat.π₀_mk_eq_of_hom (F := (Functor.const _).obj _) (G := F) f).trans hF
  have hε : Function.LeftInverse (SSet.mapπ₀ ε.inv) (SSet.mapπ₀ ε.hom) := fun x => by
    rw [← SSet.mapπ₀_comp_apply, ε.hom_inv_id, SSet.mapπ₀_id_apply]
  refine ⟨.mk y, hε.injective ?_⟩
  rw [← SSet.mapπ₀_comp_apply, toManifolds_comp]
  exact h

end HigherFusion.FibredBundle

end
