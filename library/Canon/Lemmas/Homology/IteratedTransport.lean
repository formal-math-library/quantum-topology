import Canon.Lemmas.Homology.Iterated

/-!
# Transport of the iterated homology of two endomorphisms

The iterated homology `iterHomology D E P₀ P` is a quotient of two submodules of the module on
which `D` and `E` act.  A linear equivalence that carries the two submodules of one module onto
those of another induces a linear equivalence of the quotients.  Two cases:

* `nonempty_iterHomology_linearEquiv_of_linearEquiv`: a linear equivalence that intertwines the
  two pairs of endomorphisms and carries the pieces onto the pieces;
* `nonempty_iterHomology_linearEquiv_of_smul`: the second endomorphism is replaced by a unit
  multiple of it on the pieces; then the two submodules do not change.
-/

universe u v w

section Subquotient

variable {R : Type u} [Ring R] {V : Type v} [AddCommGroup V] [Module R V] {V' : Type w}
  [AddCommGroup V'] [Module R V']

/-- A linear equivalence that carries a submodule `Z` onto `Z'` and a submodule `B` onto `B'`
induces a linear equivalence between the quotient of `Z` by its part in `B` and the quotient of
`Z'` by its part in `B'`. -/
theorem Submodule.nonempty_quotient_submoduleOf_linearEquiv (Ψ : V ≃ₗ[R] V')
    {Z B : Submodule R V} {Z' B' : Submodule R V'} (hZ : Z.map Ψ.toLinearMap = Z')
    (hB : B.map Ψ.toLinearMap = B') :
    Nonempty ((↥Z ⧸ B.submoduleOf Z) ≃ₗ[R] (↥Z' ⧸ B'.submoduleOf Z')) := by
  subst hZ hB
  refine ⟨Submodule.Quotient.equiv _ _ (Ψ.submoduleMap Z) ?_⟩
  ext ⟨x', hx'⟩
  constructor
  · rintro ⟨⟨x, hxZ⟩, hxB, e⟩
    exact ⟨x, hxB, congrArg Subtype.val e⟩
  · rintro ⟨x, hxB, e⟩
    have hxZ : x ∈ Z := by
      obtain ⟨y, hy, e'⟩ := hx'
      rwa [← Ψ.injective (e'.trans e.symm)]
    exact ⟨⟨x, hxZ⟩, hxB, Subtype.ext e⟩

end Subquotient

section Transport

variable {R : Type u} [Ring R] {V : Type v} [AddCommGroup V] [Module R V] {V' : Type w}
  [AddCommGroup V'] [Module R V']

/-- A linear equivalence that intertwines the two pairs of endomorphisms, the second pair on the
two pieces only, and carries the pieces onto the pieces, carries the cycles of the iterated
homology onto the cycles. -/
theorem map_iterCycles_of_linearEquiv (D E : V →ₗ[R] V) (D' E' : V' →ₗ[R] V')
    (P : Submodule R V) (Ψ : V ≃ₗ[R] V') (hD : ∀ v, Ψ (D v) = D' (Ψ v))
    (hE : ∀ v ∈ P, Ψ (E v) = E' (Ψ v)) :
    (iterCycles D E P).map Ψ.toLinearMap = iterCycles D' E' (P.map Ψ.toLinearMap) := by
  ext z'
  simp only [Submodule.mem_map, mem_iterCycles, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨z, ⟨hzP, hDz, y, hy⟩, rfl⟩
    refine ⟨⟨z, hzP, rfl⟩, by rw [← hD, hDz, map_zero], Ψ y, ?_⟩
    rw [← hD, hy, hE z hzP]
  · rintro ⟨⟨z, hzP, rfl⟩, hDz, y', hy'⟩
    refine ⟨z, ⟨hzP, Ψ.injective (by rw [hD, hDz, map_zero]), Ψ.symm y', ?_⟩, rfl⟩
    apply Ψ.injective
    rw [hD, Ψ.apply_symm_apply, hy', hE z hzP]

/-- A linear equivalence that intertwines the two pairs of endomorphisms, the second pair on the
first piece only, and carries the pieces onto the pieces, carries the boundaries of the iterated
homology onto the boundaries. -/
theorem map_iterBoundaries_of_linearEquiv (D E : V →ₗ[R] V) (D' E' : V' →ₗ[R] V')
    (P₀ P : Submodule R V) (Ψ : V ≃ₗ[R] V') (hD : ∀ v, Ψ (D v) = D' (Ψ v))
    (hE : ∀ v ∈ P₀, Ψ (E v) = E' (Ψ v)) :
    (iterBoundaries D E P₀ P).map Ψ.toLinearMap =
      iterBoundaries D' E' (P₀.map Ψ.toLinearMap) (P.map Ψ.toLinearMap) := by
  ext z'
  simp only [Submodule.mem_map, mem_iterBoundaries, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨z, ⟨u, v, hu, hv, hDv, rfl⟩, rfl⟩
    refine ⟨Ψ u, Ψ v, ⟨D u, hu, hD u⟩, ⟨v, hv, rfl⟩, by rw [← hD, hDv, map_zero], ?_⟩
    rw [map_add, hD, hE v hv]
  · rintro ⟨u', v', ⟨a, ha, hau⟩, ⟨v, hv, rfl⟩, hDv, rfl⟩
    refine ⟨D (Ψ.symm u') + E v, ⟨Ψ.symm u', v, ?_, hv, ?_, rfl⟩, ?_⟩
    · have e : D (Ψ.symm u') = a := by
        apply Ψ.injective
        rw [hD, Ψ.apply_symm_apply, hau]
      rw [e]
      exact ha
    · exact Ψ.injective (by rw [hD, hDv, map_zero])
    · rw [map_add, hD, Ψ.apply_symm_apply, hE v hv]

/-- A linear equivalence that intertwines the two pairs of endomorphisms, the second pair on the
two pieces only, and carries the pieces onto the pieces induces a linear equivalence of the
iterated homologies. -/
theorem nonempty_iterHomology_linearEquiv_of_linearEquiv (D E : V →ₗ[R] V) (D' E' : V' →ₗ[R] V')
    (P₀ P : Submodule R V) (P₀' P' : Submodule R V') (Ψ : V ≃ₗ[R] V')
    (hD : ∀ v, Ψ (D v) = D' (Ψ v)) (hE : ∀ v ∈ P ⊔ P₀, Ψ (E v) = E' (Ψ v))
    (hP₀ : P₀.map Ψ.toLinearMap = P₀') (hP : P.map Ψ.toLinearMap = P') :
    Nonempty (iterHomology D E P₀ P ≃ₗ[R] iterHomology D' E' P₀' P') := by
  subst hP₀ hP
  exact Submodule.nonempty_quotient_submoduleOf_linearEquiv Ψ
    (map_iterCycles_of_linearEquiv D E D' E' P Ψ hD fun v hv => hE v (Submodule.mem_sup_left hv))
    (map_iterBoundaries_of_linearEquiv D E D' E' P₀ P Ψ hD
      fun v hv => hE v (Submodule.mem_sup_right hv))

end Transport

section Smul

variable {K : Type u} [DivisionRing K] {V : Type v} [AddCommGroup V] [Module K V]

/-- If `E'` is `c • E` on the two pieces, for a nonzero scalar `c`, then `E` and `E'` have the
same iterated homologies with `D`: the cycles and the boundaries are the same submodules. -/
theorem nonempty_iterHomology_linearEquiv_of_smul (D E E' : V →ₗ[K] V) (P₀ P : Submodule K V)
    (c : K) (hc : c ≠ 0) (hE : ∀ v ∈ P ⊔ P₀, E' v = c • E v) :
    Nonempty (iterHomology D E P₀ P ≃ₗ[K] iterHomology D E' P₀ P) := by
  have hZ : iterCycles D E P = iterCycles D E' P := by
    ext z
    simp only [mem_iterCycles]
    refine and_congr_right fun hzP => and_congr_right fun _ => ?_
    have e := hE z (Submodule.mem_sup_left hzP)
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨c • y, by rw [map_smul, hy, e]⟩
    · rintro ⟨y, hy⟩
      exact ⟨c⁻¹ • y, by rw [map_smul, hy, e, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  have hB : iterBoundaries D E P₀ P = iterBoundaries D E' P₀ P := by
    ext z
    simp only [mem_iterBoundaries]
    constructor
    · rintro ⟨u, v, hu, hv, hDv, rfl⟩
      refine ⟨u, c⁻¹ • v, hu, P₀.smul_mem _ hv, by rw [map_smul, hDv, smul_zero], ?_⟩
      rw [hE _ (Submodule.mem_sup_right (P₀.smul_mem _ hv)), map_smul, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
    · rintro ⟨u, v, hu, hv, hDv, rfl⟩
      refine ⟨u, c • v, hu, P₀.smul_mem _ hv, by rw [map_smul, hDv, smul_zero], ?_⟩
      rw [hE _ (Submodule.mem_sup_right hv), map_smul]
  exact Submodule.nonempty_quotient_submoduleOf_linearEquiv (LinearEquiv.refl K V)
    (by rw [← hZ]; exact Submodule.map_id _) (by rw [← hB]; exact Submodule.map_id _)

end Smul
