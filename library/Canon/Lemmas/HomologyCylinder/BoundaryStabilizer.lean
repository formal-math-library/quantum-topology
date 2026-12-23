import Canon.Lemmas.HomologyCylinder.BoundaryPowers
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection

/-!
# The automorphisms that fix the boundary word

## Main results

* `Surface.OneBoundary.map_boundaryStabilizer`: an isomorphism of the fundamental group with any
  group `F` takes the automorphisms that fix the boundary to those that fix the boundary word.
* `Surface.OneBoundary.exists_map_boundaryStabilizer`: in a free basis this word is the product of
  the commutators.
-/

open Set

noncomputable section

namespace Surface.OneBoundary

variable {g : ℕ} (S : OneBoundary g) {γ : C(Circle, S.carrier)}

/-- Let `ω` be the image, in a group `F` isomorphic to the fundamental group, of the class of a loop
that runs once round the boundary.  The isomorphism takes the automorphisms that fix the boundary
exactly to the automorphisms of `F` that fix `ω`. -/
theorem map_boundaryStabilizer (hinj : Function.Injective γ) (hrange : range γ = S.boundary)
    (hx : γ 1 = S.basepoint) {F : Type*} [Group F]
    (e : FundamentalGroup S.carrier S.basepoint ≃* F) :
    S.boundaryStabilizer.map (MulAut.congr e).toMonoidHom =
      MulAction.stabilizer (MulAut F) (e (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm)))) := by
  ext a
  rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff, MulAut.smul_def,
    ← MulEquiv.symm_apply_eq]
  refine ⟨fun h => ?_, fun h => S.mem_boundaryStabilizer_of_apply_eq hinj hrange hx h⟩
  let δ : Path (⟨S.basepoint, S.basepoint_mem⟩ : S.boundary) ⟨S.basepoint, S.basepoint_mem⟩ :=
    { toFun := fun t => ⟨γ (Circle.exp (2 * Real.pi * (t : ℝ))), hrange ▸ mem_range_self _⟩
      continuous_toFun := (γ.continuous.comp (f := fun t : unitInterval =>
        Circle.exp (2 * Real.pi * (t : ℝ))) (by fun_prop)).subtype_mk fun _ =>
          hrange ▸ mem_range_self _
      source' := Subtype.ext (by simp [hx])
      target' := Subtype.ext (by simp [hx]) }
  exact (mem_fixingSubgroup_iff _).1 h _
    ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ),
      congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))⟩

/-- **The group `A₀(F)`.**  There is an isomorphism of the fundamental group with the free group on
`xᵢ`, `yᵢ` that takes the automorphisms fixing the boundary exactly to those that fix the word
`ω = [x₁, y₁] ⋯ [x_g, y_g]`, which is the image of a loop running once round the boundary. -/
theorem exists_map_boundaryStabilizer :
    ∃ (γ : C(Circle, S.carrier)) (hx : γ 1 = S.basepoint)
      (e : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin g ⊕ Fin g)),
      Function.Injective γ ∧ range γ = S.boundary ∧
      e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator g ∧
      S.boundaryStabilizer.map (MulAut.congr e).toMonoidHom =
        MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g) := by
  obtain ⟨γ, hx, e, hinj, hrange, he⟩ := S.exists_boundaryBasis
  exact ⟨γ, hx, e, hinj, hrange, he, he ▸ S.map_boundaryStabilizer hinj hrange hx e⟩

end Surface.OneBoundary

end
