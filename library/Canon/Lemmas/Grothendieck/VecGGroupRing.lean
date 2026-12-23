/-
The Grothendieck ring of graded vector spaces is the group ring, for every group.
-/
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.Tensor

/-!
# The Grothendieck ring of `Vec_G^ω` is the group ring of `G`

For every group `G`, finite or not, every field `k` and every 3-cocycle `ω`, the category
`TensorCat.VecG k ω` is a semisimple tensor category, and its Grothendieck ring is the group
ring of `G` over `ℤ`: the group element `g` corresponds to the class of the one-dimensional
object of degree `g`, and the group elements correspond to the classes of the simple objects.

* `TensorCat.VecG.isSemisimple`: `Vec_G^ω` is semisimple.
* `TensorCat.VecG.exists_ringEquiv_grothendieckRing`: the isomorphism with the group ring.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

namespace TensorCat

namespace VecG

variable (k : Type u) [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- For every group `G` and every field `k`, the category `Vec_G^ω` is semisimple. -/
theorem isSemisimple : IsSemisimple (VecG k ω) :=
  SemisimpleAbelian.isSemisimple_of_family (single k ω)
    (fun _ _ f => or_iff_not_imp_left.2 fun hf => isIso_of_ne_zero_single f hf)
    exists_bicone_single

/-- For every group `G`, the Grothendieck ring of `Vec_G^ω` is the group ring of `G` over
`ℤ`, by an isomorphism that sends the group element `g` to the class of the one-dimensional
object of degree `g` and the set of group elements onto the set of classes of simple
objects. -/
theorem exists_ringEquiv_grothendieckRing :
    ∃ e : MonoidAlgebra ℤ G ≃+* GrothendieckRing (VecG k ω),
      (∀ g : G, e (MonoidAlgebra.of ℤ G g) = GrothendieckRing.mk (single k ω g)) ∧
        e '' Set.range (MonoidAlgebra.of ℤ G) = GrothendieckRing.simpleClasses (VecG k ω) := by
  have : IsMultitensor k (VecG k ω) := (isTensor (k := k) (ω := ω)).toIsMultitensor
  have : IsSemisimple (VecG k ω) := isSemisimple k ω
  let φ : G →* GrothendieckRing (VecG k ω) :=
    { toFun := fun g => GrothendieckRing.mk (single k ω g)
      map_one' := (GrothendieckRing.mk_eq_of_iso
        (nonempty_unit_iso_single (k := k) (ω := ω)).some).symm.trans GrothendieckRing.mk_unit
      map_mul' := fun g h => by
        rw [← GrothendieckRing.mk_tensor]
        exact (GrothendieckRing.mk_eq_of_iso
          (nonempty_single_tensor_single_iso (k := k) (ω := ω) g h).some).symm }
  let f : MonoidAlgebra ℤ G →+* GrothendieckRing (VecG k ω) :=
    (MonoidAlgebra.lift ℤ (GrothendieckRing (VecG k ω)) G φ : MonoidAlgebra ℤ G →+* _)
  have hf : ∀ g, f (MonoidAlgebra.of ℤ G g) = GrothendieckRing.mk (single k ω g) := fun g => by
    simp only [f, RingHom.coe_coe, MonoidAlgebra.lift_of]
    rfl
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := VecG k ω)
  have hb' : ∀ g, b (simpleClassEquiv k ω g) = GrothendieckRing.mk (single k ω g) := fun g => by
    rw [hb]
    exact GrothendieckRing.mk_eq_of_iso (nonempty_out_simpleClassEquiv_iso k ω g).some
  have hlin : (f : MonoidAlgebra ℤ G →+ GrothendieckRing (VecG k ω)).toIntLinearMap =
      ((MonoidAlgebra.basis G ℤ).equiv b (simpleClassEquiv k ω)).toLinearMap := by
    refine (MonoidAlgebra.basis G ℤ).ext fun g => ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, hb']
    exact hf g
  have hbij : Function.Bijective f := by
    have h : ⇑f = ⇑((MonoidAlgebra.basis G ℤ).equiv b (simpleClassEquiv k ω)) :=
      funext fun x => congrArg (fun l => l x) hlin
    rw [h]
    exact LinearEquiv.bijective _
  refine ⟨RingEquiv.ofBijective f hbij, hf, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨single k ω g, inferInstance, hf g⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨g, hg⟩ := (simpleClassEquiv k ω).surjective (SimpleClass.mk X)
    rw [simpleClassEquiv_apply, SimpleClass.mk_eq_mk_iff] at hg
    obtain ⟨e⟩ := hg
    exact ⟨MonoidAlgebra.of ℤ G g, ⟨g, rfl⟩, (hf g).trans (GrothendieckRing.mk_eq_of_iso e)⟩

end VecG

end TensorCat
