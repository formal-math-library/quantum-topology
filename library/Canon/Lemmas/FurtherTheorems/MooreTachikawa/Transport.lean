/-
Composition of correspondences and isomorphisms of groups.
-/
import Canon.FurtherTheorems.MooreTachikawa.Transport

/-!
# Reading the legs of a correspondence through homomorphisms

The composite of two correspondences does not change when its middle group is replaced by an
isomorphic one, and reading an outer leg through a homomorphism commutes with composition.

## Main results

* `Correspondence.IsComposite.pullSource`, `Correspondence.IsComposite.pullTarget`: the outer legs.
* `Correspondence.IsComposite.pullMiddle`: the middle group.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup

namespace FurtherTheorems.MooreTachikawa

variable {G H K G' H' K' : ComplexAlgebraicGroup}

/-- An isomorphism of groups is bijective on points. -/
theorem pullPoint_symm_pullPoint (e : H.functions ≃ₐc[ℂ] H'.functions) (h : H.Point) :
    pullPoint e.toBialgHom
      (pullPoint e.symm.toBialgHom h) = h :=
  AlgHom.ext fun f ↦ congrArg h (e.symm_apply_apply f)

/-- An isomorphism of groups is bijective on the Lie algebras. -/
theorem surjective_map (e : H.functions ≃ₐc[ℂ] H'.functions) :
    Function.Surjective (PointDerivation.map e.toBialgHom) :=
  fun η ↦ ⟨PointDerivation.map e.symm.toBialgHom η,
    PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ H.functions η)
      (e.symm_apply_apply f)⟩

namespace Correspondence

variable {X : Correspondence G H} {Y : Correspondence H K} {Z : Correspondence G K}

/-- The target of a composite may be read through a homomorphism. -/
theorem IsComposite.pullTarget (φ : K.functions →ₐc[ℂ] K'.functions) (h : IsComposite X Y Z) :
    IsComposite X (Y.pullTarget φ) (Z.pullTarget φ) := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π, hπ.surjective, hπ.eq_zero_iff, hπ.bracket, hπ.source_act, fun k z ↦ ?_,
    hπ.source_comoment, fun ζ ↦ hπ.target_comoment _, hπ.scaling_act⟩
  obtain ⟨r, hr, hr'⟩ := hπ.target_act (pullPoint φ k) z
  refine ⟨r, hr.trans ?_, hr'.trans ?_⟩
  · exact DFunLike.congr_fun (congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier))
      (pullAction_act φ Y.target k)).symm z.1
  · exact DFunLike.congr_fun (pullAction_act φ Z.target k).symm (π z)

/-- The source of a composite may be read through a homomorphism. -/
theorem IsComposite.pullSource (φ : G.functions →ₐc[ℂ] G'.functions) (h : IsComposite X Y Z) :
    IsComposite (X.pullSource φ) Y (Z.pullSource φ) := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π, hπ.surjective, hπ.eq_zero_iff, hπ.bracket, fun g z ↦ ?_, hπ.target_act,
    fun ζ ↦ hπ.source_comoment _, hπ.target_comoment, hπ.scaling_act⟩
  obtain ⟨r, hr, hr'⟩ := hπ.source_act (pullPoint φ g) z
  refine ⟨r, hr.trans ?_, hr'.trans ?_⟩
  · exact DFunLike.congr_fun (congrArg (fun f : X.carrier →ₐ[ℂ] X.carrier ↦
      Algebra.TensorProduct.map f (AlgHom.id ℂ Y.carrier)) (pullAction_act φ X.source g)).symm z.1
  · exact DFunLike.congr_fun (pullAction_act φ Z.source g).symm (π z)

/-- The invariant functions are those fixed by all points of the middle group. -/
theorem mem_invariants {z : X.carrier ⊗[ℂ] Y.carrier} : z ∈ invariants X Y ↔
    ∀ h : H.Point, Algebra.TensorProduct.map (X.target.act h) (Y.source.act h) z = z := by
  simp [invariants, Algebra.mem_iInf, AlgHom.mem_equalizer]

/-- The invariants do not change with an isomorphic middle group. -/
theorem mem_invariants_pull (e : H.functions ≃ₐc[ℂ] H'.functions)
    {z : X.carrier ⊗[ℂ] Y.carrier} :
    z ∈ invariants (X.pullTarget e.toBialgHom)
      (Y.pullSource e.toBialgHom) ↔ z ∈ invariants X Y := by
  have key : ∀ k : H'.Point, Algebra.TensorProduct.map
      ((X.pullTarget e.toBialgHom).target.act k)
      ((Y.pullSource e.toBialgHom).source.act k) =
      Algebra.TensorProduct.map
        (X.target.act (pullPoint e.toBialgHom k))
        (Y.source.act (pullPoint e.toBialgHom k)) := fun k ↦
    congrArg₂ (fun (f : X.carrier →ₐ[ℂ] X.carrier) (g : Y.carrier →ₐ[ℂ] Y.carrier) ↦
      Algebra.TensorProduct.map f g) (pullAction_act _ X.target k) (pullAction_act _ Y.source k)
  refine mem_invariants.trans (Iff.trans ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩ mem_invariants.symm)
  · have := (DFunLike.congr_fun (key (pullPoint e.symm.toBialgHom k))
      z).symm.trans (h _)
    rwa [pullPoint_symm_pullPoint] at this
  · exact (DFunLike.congr_fun (key k) z).trans (h _)

/-- The zero locus does not change with an isomorphic middle group. -/
theorem zeroLocusIdeal_pull (e : H.functions ≃ₐc[ℂ] H'.functions) :
    zeroLocusIdeal (X.pullTarget e.toBialgHom)
      (Y.pullSource e.toBialgHom) = zeroLocusIdeal X Y :=
  congrArg (fun s ↦ (Ideal.span s).radical) ((surjective_map e).range_comp fun η : H.LieAlg ↦
    X.target.comoment η ⊗ₜ[ℂ] (1 : Y.carrier) + (1 : X.carrier) ⊗ₜ[ℂ] Y.source.comoment η)

/-- The composite does not change with an isomorphic middle group. -/
theorem IsComposite.pullMiddle (e : H.functions ≃ₐc[ℂ] H'.functions) (h : IsComposite X Y Z) :
    IsComposite (X.pullTarget e.toBialgHom)
      (Y.pullSource e.toBialgHom) Z := by
  obtain ⟨π, hπ⟩ := h
  have hle : invariants (X.pullTarget e.toBialgHom)
      (Y.pullSource e.toBialgHom) ≤ invariants X Y :=
    fun z hz ↦ (mem_invariants_pull e).mp hz
  have hge := fun z hz ↦ (mem_invariants_pull (X := X) (Y := Y) e (z := z)).mpr hz
  exact ⟨π.comp (Subalgebra.inclusion hle),
    fun y ↦ (hπ.surjective y).elim fun r hr ↦ ⟨⟨r.1, hge _ r.2⟩, hr⟩,
    fun z ↦ (hπ.eq_zero_iff ⟨z.1, hle z.2⟩).trans (by rw [zeroLocusIdeal_pull]; rfl),
    fun z w ↦ (hπ.bracket ⟨z.1, hle z.2⟩ ⟨w.1, hle w.2⟩).elim
      fun r hr ↦ ⟨⟨r.1, hge _ r.2⟩, hr.1, hr.2⟩,
    fun g z ↦ (hπ.source_act g ⟨z.1, hle z.2⟩).elim fun r hr ↦ ⟨⟨r.1, hge _ r.2⟩, hr.1, hr.2⟩,
    fun k z ↦ (hπ.target_act k ⟨z.1, hle z.2⟩).elim fun r hr ↦ ⟨⟨r.1, hge _ r.2⟩, hr.1, hr.2⟩,
    fun ξ ↦ (hπ.source_comoment ξ).elim fun r hr ↦ ⟨⟨r.1, hge _ r.2⟩, hr.1, hr.2⟩,
    fun ζ ↦ (hπ.target_comoment ζ).elim fun r hr ↦ ⟨⟨r.1, hge _ r.2⟩, hr.1, hr.2⟩,
    fun t z ↦ (hπ.scaling_act t ⟨z.1, hle z.2⟩).elim fun r hr ↦ ⟨⟨r.1, hge _ r.2⟩, hr.1, hr.2⟩⟩

end FurtherTheorems.MooreTachikawa.Correspondence
