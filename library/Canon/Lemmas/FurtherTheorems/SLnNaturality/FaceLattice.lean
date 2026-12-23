/-
The balanced algebras of triangulations with relabelled faces.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FlipBalanced
import Canon.Lemmas.FurtherTheorems.SLnNaturality.Relabel
import Canon.Lemmas.RingTheory.AlgEquivRestrict

/-!
# Balanced algebras and relabelled faces

In the torus of the faces the balanced algebra of a triangulation is spanned by the monomials whose
exponents are balanced on every face and agree at glued small vertices.  So a relabelling of the
faces that respects the gluing carries one balanced algebra to another.

## Main results

* `FurtherTheorems.SLnNaturality.range_toFaceTorus_comp_val`: the balanced algebra in this torus.
* `FurtherTheorems.SLnNaturality.exists_balanced_algEquiv_relabel`: the isomorphism.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Surface Skein SLnTriangle SLnQuantumTrace

variable {n : ℕ} {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] {R : Type*} [CommRing R]

/-- The balanced algebra in the torus of the faces. -/
theorem range_toFaceTorus_comp_val (w : Rˣ) (lam : IdealTriangulation S F E) :
    ((toFaceTorus n lam w).comp (balanced w lam n).val).range =
      QuantumTorus.latticeSubalgebra w (faceForm n F) ((faceExponent n lam).comp
        (SLnQuantumTrace.balancedExponents lam n).subtype).range.toAddSubmonoid := by
  rw [AlgHom.range_comp, Subalgebra.range_val, ← AddMonoidHom.map_range, AddSubgroup.range_subtype]
  refine Subalgebra.toSubmodule_injective ?_
  show (Submodule.span R _).map (toFaceTorus n lam w).toLinearMap = Submodule.span R _
  rw [Submodule.map_span, ← Set.image_comp, AddSubgroup.coe_toAddSubmonoid,
    AddSubgroup.coe_toAddSubmonoid, AddSubgroup.coe_map, ← Set.image_comp]
  exact congrArg _ (Set.image_congr fun a _ => toFaceTorus_e lam w a)

omit [Fintype F] in
/-- Turning a triangle keeps the balanced exponents. -/
theorem comp_turn_mem_balancedExponents {K : SmallVertex n → ℤ}
    (hK : K ∈ SLnTriangle.balancedExponents n) (r : Fin 3) :
    K ∘ turn r ∈ SLnTriangle.balancedExponents n := by
  obtain ⟨c, hc⟩ := hK
  refine ⟨fun a => c (a - r), fun b => ?_⟩
  rw [← Equiv.sum_comp (Equiv.addRight r)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  exact hc (turn r b)

variable {S' : Type*} [TopologicalSpace S'] {F' E' : Type*} [Fintype F']
  {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S' F' E'} {σ : E ≃ E'} {φ : F ≃ F'}
  {r : F → Fin 3}

omit [Fintype F] [Fintype F'] in
/-- A relabelling that respects the gluing of the faces carries the exponents of one balanced
algebra to those of the other. -/
theorem comp_vertexEquiv_symm_mem_iff (h : ∀ f k, lam'.side (φ f) (k + r f) = σ (lam.side f k))
    {x : F × SmallVertex n → ℤ} :
    x ∘ (vertexEquiv φ r).symm ∈ ((faceExponent n lam').comp
        (SLnQuantumTrace.balancedExponents lam' n).subtype).range ↔
      x ∈ ((faceExponent n lam).comp (SLnQuantumTrace.balancedExponents lam n).subtype).range := by
  have hx : ∀ f b, (x ∘ (vertexEquiv φ r).symm) (φ f, b) = x (f, turn (r f) b) := fun f b => by
    show x (φ.symm (φ f), turn (r (φ.symm (φ f))) b) = _
    rw [φ.symm_apply_apply]
  rw [mem_range_balanced, mem_range_balanced]
  refine and_congr ⟨fun hg f g k l b c hne hs hb hc hbc => ?_,
    fun hg f g k l b c hne hs hb hc hbc => ?_⟩ ⟨fun hb f => ?_, fun hb f => ?_⟩
  · have := hg (φ f) (φ g) (k + r f) (l + r g) ((turn (r f)).symm b) ((turn (r g)).symm c)
      ?_ ?_ ?_ ?_ ?_
    · simpa only [hx, Equiv.apply_symm_apply] using this
    · rintro e
      obtain ⟨e1, e2⟩ := Prod.mk.injEq _ _ _ _ ▸ e
      obtain rfl := φ.injective e1
      exact hne (Prod.ext rfl (add_right_cancel e2))
    · rw [h, h, hs]
    · show (b.1 (k + r f + 2 - r f) : ℕ) = 0
      rwa [add_right_comm, add_sub_cancel_right]
    · show (c.1 (l + r g + 2 - r g) : ℕ) = 0
      rwa [add_right_comm, add_sub_cancel_right]
    · show (c.1 (l + r g - r g) : ℕ) = b.1 (k + r f + 1 - r f)
      rwa [add_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  · obtain ⟨f, rfl⟩ := φ.surjective f
    obtain ⟨g, rfl⟩ := φ.surjective g
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + r f := ⟨k - r f, (sub_add_cancel _ _).symm⟩
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + r g := ⟨l - r g, (sub_add_cancel _ _).symm⟩
    rw [hx, hx]
    refine hg f g k l (turn (r f) b) (turn (r g) c) ?_ ?_ ?_ ?_ ?_
    · rintro e
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
      exact hne rfl
    · rw [h, h] at hs
      exact σ.injective hs
    · rwa [turn_apply, add_right_comm]
    · rwa [turn_apply, add_right_comm]
    · rwa [turn_apply, turn_apply, add_right_comm]
  · have h1 := comp_turn_mem_balancedExponents (hb (φ f)) (0 - r f)
    convert h1 using 1
    funext b
    rw [Function.comp_apply, hx]
    refine congrArg (fun c => x (f, c)) (Subtype.ext (funext fun k => ?_))
    rw [turn_apply, turn_apply, add_assoc, add_sub_cancel, add_zero]
  · obtain ⟨f, rfl⟩ := φ.surjective f
    simp only [hx]
    exact comp_turn_mem_balancedExponents (hb f) (r f)

/-- **Relabelling the faces** is an isomorphism of the balanced algebras. -/
theorem exists_balanced_algEquiv_relabel (w : Rˣ)
    (h : ∀ f k, lam'.side (φ f) (k + r f) = σ (lam.side f k)) :
    ∃ ε : balanced w lam' n ≃ₐ[R] balanced w lam n, ∀ a a',
      toFaceTorus n lam' w a'.1 = relabel w φ r (toFaceTorus n lam w a.1) → ε a' = a := by
  have hrel : Function.Injective (relabel (R := R) (n := n) w φ r) :=
    QuantumTorus.map_injective _ _ fun a b hab => funext fun p => by
      simpa using congrFun hab (vertexEquiv φ r p)
  have hi : Function.Injective ((toFaceTorus n lam' w).comp (balanced w lam' n).val) :=
    (toFaceTorus_injective lam' w).comp Subtype.val_injective
  have hj : Function.Injective
      ((relabel w φ r).comp ((toFaceTorus n lam w).comp (balanced w lam n).val)) :=
    hrel.comp ((toFaceTorus_injective lam w).comp Subtype.val_injective)
  have hrange : ((toFaceTorus n lam' w).comp (balanced w lam' n).val).range =
      ((relabel w φ r).comp ((toFaceTorus n lam w).comp (balanced w lam n).val)).range := by
    rw [AlgHom.range_comp (g := relabel w φ r), range_toFaceTorus_comp_val,
      range_toFaceTorus_comp_val]
    refine Subalgebra.toSubmodule_injective ?_
    show Submodule.span R _ = (Submodule.span R _).map (relabel w φ r).toLinearMap
    rw [Submodule.map_span, ← Set.image_comp]
    refine congrArg _ (Set.ext fun y => ⟨?_, ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x ∘ vertexEquiv φ r, (comp_vertexEquiv_symm_mem_iff h).1 ?_, ?_⟩
      · rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
        exact hx
      · exact (relabel_e w φ r _).trans (congrArg _ (funext fun p =>
          congrArg x ((vertexEquiv φ r).apply_symm_apply p)))
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (comp_vertexEquiv_symm_mem_iff h).2 hx, (relabel_e w φ r x).symm⟩
  exact ⟨AlgEquiv.restrictAlong _ hi _ hj AlgEquiv.refl (fun x => hrange ▸ ⟨x, rfl⟩)
    fun x => hrange ▸ ⟨x, rfl⟩, fun a a' haa' => hj
      ((AlgEquiv.restrictAlong_spec _ hi _ hj AlgEquiv.refl _ _ a').trans haa')⟩

end FurtherTheorems.SLnNaturality
