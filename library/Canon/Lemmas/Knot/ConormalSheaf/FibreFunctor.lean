/-
Lemmas only: equivalences of categories of representations that keep the vector spaces.
-/
import Canon.Lemmas.GroupRing.TrivialUnits
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The fibre functor determines the group

Let the ring `k` have no unit but `1`, and let the group `G` have unique products.  An equivalence
between the representations of `G` and `G'` over `k` that keeps the underlying modules comes from an
isomorphism of the groups.

## Main result

* `Knot.ConormalSheaf.exists_mulEquiv_forall_apply`
-/

open CategoryTheory

noncomputable section

namespace Knot.ConormalSheaf

variable {k : Type} [CommRing k] [IsDomain k] [Subsingleton kˣ] {G G' : Type} [Group G] [Group G']

/-- A functor that keeps the underlying modules is given by a homomorphism of the groups. -/
private theorem exists_monoidHom_forall_apply [UniqueProds G] (E : Rep.{0} k G ⥤ Rep.{0} k G')
    (ε : E ⋙ forget₂ (Rep.{0} k G') (ModuleCat k) ≅ forget₂ (Rep.{0} k G) (ModuleCat k)) :
    ∃ φ : G' →* G, ∀ V g x, (ε.hom.app V).hom ((E.obj V).ρ g x) =
      V.ρ (φ g) ((ε.hom.app V).hom x) := by
  let e (V : Rep.{0} k G) : E.obj V ≃ₗ[k] V := (ε.app V).toLinearEquiv
  have he {V W : Rep.{0} k G} (f : V ⟶ W) (y : E.obj V) : e W (E.map f y) = f (e V y) :=
    congrArg (fun f => f.hom y) (ε.hom.naturality f)
  let T (V : Rep.{0} k G) (g : G') (x : V) : V := e V ((E.obj V).ρ g ((e V).symm x))
  have hT {V W : Rep.{0} k G} (f : V ⟶ W) (g : G') (x : V) : T W g (f x) = f (T V g x) := by
    obtain ⟨y, rfl⟩ := (e V).surjective x
    simp only [T, ← he, LinearEquiv.symm_apply_apply]
    exact (congrArg (e W) (Rep.hom_comm_apply (E.map f) g y).symm)
  -- the action on the group ring is a multiplication
  let a (g : G') : MonoidAlgebra k G := T (Rep.leftRegular k G) g (.single 1 1)
  have ha (V : Rep.{0} k G) (g : G') (x : V) : T V g x = V.ρ.asAlgebraHom (a g) x := by
    have h1 := hT (Rep.leftRegularHom V x) g (.single 1 1)
    have h2 (z : MonoidAlgebra k G) : Rep.leftRegularHom V x z = V.ρ.asAlgebraHom z x := by
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add, hy, hz, LinearMap.add_apply]
      | single g r => simp
    rwa [h2, h2, ← MonoidAlgebra.one_def, map_one] at h1
  have hmul (g g' : G') : a (g * g') = a g * a g' := by
    rw [← Representation.asAlgebraHom_ofMulAction_smul_eq_mul]
    exact Eq.trans (by simp [a, T]) (ha (Rep.leftRegular k G) g (a g'))
  have hone : a 1 = 1 := by simp [a, T, MonoidAlgebra.one_def]
  have hs (g : G') : ∃ h : G, a g = .single h 1 := by
    obtain ⟨h, r, s, hr, -, hrs⟩ := MonoidAlgebra.exists_eq_single_of_mul_eq_one
      (x := a g) (y := a g⁻¹) (by rw [← hmul, mul_inv_cancel, hone])
    refine ⟨h, hr.trans (congrArg _ ?_)⟩
    exact congrArg Units.val (Subsingleton.elim (Units.mkOfMulEqOne r s hrs) 1)
  choose φ hφ using hs
  refine ⟨⟨⟨φ, (MonoidAlgebra.single_left_inj (one_ne_zero (α := k))).1 ?_⟩, fun g g' =>
    (MonoidAlgebra.single_left_inj (one_ne_zero (α := k))).1 ?_⟩, fun V g x => ?_⟩
  · rw [← hφ, hone, MonoidAlgebra.one_def]
  · rw [← hφ, hmul, hφ, hφ, MonoidAlgebra.single_mul_single, one_mul]
  · have h1 := ha V g (e V x)
    rw [hφ, Representation.asAlgebraHom_single, one_smul] at h1
    exact (congrArg (fun y => e V ((E.obj V).ρ g y)) ((e V).symm_apply_apply x).symm).trans h1

/-- **The fibre functor determines the group.** -/
theorem exists_mulEquiv_forall_apply [UniqueProds G] (E : Rep.{0} k G ⥤ Rep.{0} k G')
    [E.IsEquivalence]
    (ε : E ⋙ forget₂ (Rep.{0} k G') (ModuleCat k) ≅ forget₂ (Rep.{0} k G) (ModuleCat k)) :
    ∃ φ : G' ≃* G, ∀ V g x, (ε.hom.app V).hom ((E.obj V).ρ g x) =
      V.ρ (φ g) ((ε.hom.app V).hom x) := by
  obtain ⟨φ, hφ⟩ := exists_monoidHom_forall_apply E ε
  let e (V : Rep.{0} k G) : E.obj V ≃ₗ[k] V := (ε.app V).toLinearEquiv
  have he {V W : Rep.{0} k G} (f : V ⟶ W) (y : E.obj V) : e W (E.map f y) = f (e V y) :=
    congrArg (fun f => f.hom y) (ε.hom.naturality f)
  refine ⟨MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one φ).2 fun g hg => ?_, fun g => ?_⟩, hφ⟩
  · let i := E.objObjPreimageIso (Rep.leftRegular k G')
    have h1 (x) : (E.obj _).ρ g (i.inv x) = i.inv x := (e _).injective (by
      refine (hφ _ g _).trans ?_
      rw [hg, map_one]
      rfl)
    have h2 := (Rep.hom_comm_apply i.hom g (i.inv (.single 1 1))).symm.trans
      (congrArg i.hom (h1 (.single 1 1)))
    rw [show i.hom.hom (i.inv (.single 1 1)) = .single 1 1 from Iso.inv_hom_id_apply i _] at h2
    exact MonoidAlgebra.single_left_injective (one_ne_zero (α := k)) (by simpa using h2)
  · let W := Rep.ofMulAction k G (G ⧸ φ.range)
    let m : k →ₗ[k] W := LinearMap.toSpanSingleton k W (.single ((1 : G) : G ⧸ φ.range) 1)
    have hm (g : G') (r : k) : W.ρ (φ g) (m r) = m r := by
      have h1 : ((φ g : G) : G ⧸ φ.range) = (1 : G) := by
        simp [QuotientGroup.eq]
      simp [m, W, h1]
    obtain ⟨f, hf⟩ := E.map_surjective (X := Rep.trivial k G k) (Y := W)
      (Rep.ofHom ⟨(e W).symm.toLinearMap ∘ₗ m ∘ₗ (e _).toLinearMap, fun g => by
        ext x
        apply (e W).injective
        refine ((e W).apply_symm_apply _).trans (Eq.trans ?_ (hφ W g ((e W).symm (m (e _ x)))).symm)
        exact (congrArg m (hφ _ g x)).trans ((hm g _).symm.trans
          (congrArg (W.ρ (φ g)) ((e W).apply_symm_apply _).symm))⟩)
    have h1 (y) : f (e _ y) = m (e _ y) := by
      rw [← he, hf]
      exact (e W).apply_symm_apply _
    have h2 (r : k) : f r = m r := by
      simpa using h1 ((e _).symm r)
    have h3 := (h2 1).symm.trans ((Rep.hom_comm_apply f g (1 : k)).trans
      (congrArg (W.ρ g) (h2 1)))
    have h4 : ((1 : G) : G ⧸ φ.range) = g :=
      MonoidAlgebra.single_left_injective (one_ne_zero (α := k)) (by simpa [m, W] using h3)
    rwa [QuotientGroup.eq, inv_one, one_mul] at h4

/-- Groups with equivalent categories of representations are isomorphic, when the equivalence keeps
the underlying modules. -/
theorem nonempty_mulEquiv_of_equivalence [UniqueProds G] (E : Rep.{0} k G ≌ Rep.{0} k G')
    (ε : E.functor ⋙ forget₂ (Rep.{0} k G') (ModuleCat k) ≅ forget₂ (Rep.{0} k G) (ModuleCat k)) :
    Nonempty (G ≃* G') :=
  (exists_mulEquiv_forall_apply E.functor ε).elim fun φ _ => ⟨φ.symm⟩

end Knot.ConormalSheaf
