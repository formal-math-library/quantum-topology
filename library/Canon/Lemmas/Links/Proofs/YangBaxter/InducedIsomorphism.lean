/-
Isomorphisms of root subalgebras that are induced by a Belavin–Drinfeld triple.
-/
import Canon.Lemmas.Lie.ClassicalRMatrix.CartanForm
import Canon.Lemmas.Lie.ClassicalRMatrix.Transport
import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Published.BelavinDrinfeld.InducedIsomorphism

/-!
# Isomorphisms induced by a Belavin–Drinfeld triple

`Published.BelavinDrinfeld.IsInducedIsomorphism` asks an isomorphism of the two subalgebras of a
triple to carry the root spaces of `±γ`, for the labels `γ`, and the elements of the Cartan
subalgebra that represent them for the form of the triple along the triple.
`LieAlgebra.BelavinDrinfeldTriple.IsTransport` asks this of all roots in the span of the labels,
which are simple roots, and of the elements that represent them for the Killing form.

* `Published.Links.InducedIsomorphism.isInducedIsomorphism_iff`: the two agree for nonzero
  multiples of the Killing form.
* `Published.Links.InducedIsomorphism.isInducedIsomorphism_iff_of_isSimple`: these are all
  nondegenerate invariant forms of a simple Lie algebra over an algebraically closed field.
* `Published.Links.InducedIsomorphism.isTransport_iff`: for a triple with any other form
  `IsTransport` is `IsInducedIsomorphism` with the Killing form.
-/

open Module LieModule LieAlgebra LieAlgebra.BelavinDrinfeld LieAlgebra.IsKilling
open Published.BelavinDrinfeld

namespace Published.Links.InducedIsomorphism

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra] [IsTriangularizable K H g]
  {base : (rootSystem H).Base} {B : LinearMap.BilinForm K g} {c : K}
  {Φ : LinearMap.BilinForm K (Dual K H)} {T : BelavinDrinfeldTriple Φ (simpleRoot base)}
  {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆ rootSubalgebra (simpleRoot base) T.target}

omit [CharZero K] [IsTriangularizable K H g] in
/-- The elements of the Cartan subalgebra that represent a linear form for a multiple of the
Killing form. -/
theorem forall_eq_iff (hB : ∀ x y, B x y = c * killingForm K g x y) (t : H) (μ : Dual K H) :
    (∀ h : H, B t h = μ h) ↔ c • t = (cartanEquivDual H).symm μ := by
  rw [LinearEquiv.eq_symm_apply, map_smul, LinearMap.ext_iff]
  refine forall_congr' fun h => ?_
  rw [hB]
  rfl

/-- A triple that is induced by an isomorphism keeps the products of the roots for the Killing
form. -/
theorem isIsometric (hθ : T.IsTransport θ) : T.IsIsometric := fun i j => by
  obtain ⟨x, hx, hx0⟩ := i.1.1.1.exists_ne_zero
  obtain ⟨hxS, hxθ⟩ := hθ.map_root i.1.1 _ (T.maps_simple i) x hx
  have ht := T.cartanEquivDual_symm_mem (T.maps_simple j)
  let x' : rootSubalgebra (simpleRoot base) T.source := ⟨x, hxS⟩
  let t' : rootSubalgebra (simpleRoot base) T.source := ⟨_, ht⟩
  have hne : (θ x' : g) ≠ 0 := fun h => hx0 (congrArg Subtype.val
    (θ.toLinearEquiv.map_eq_zero_iff.1 (Subtype.ext h)))
  have h : ⁅t', x'⁆ = simpleRoot base i ((cartanEquivDual H).symm (simpleRoot base j)) • x' :=
    Subtype.ext (lie_eq_smul_of_mem_rootSpace hx _)
  have h1 : ⁅(θ t' : g), (θ x' : g)⁆ =
      simpleRoot base (T.map i) ((cartanEquivDual H).symm (simpleRoot base (T.map j))) •
        (θ x' : g) := by
    rw [hθ.map_cartan _ _ (T.maps_simple j) t' rfl]
    exact lie_eq_smul_of_mem_rootSpace hxθ _
  refine smul_left_injective K hne (h1.symm.trans ?_)
  rw [← LieSubalgebra.coe_bracket, ← LieEquiv.map_lie, h, map_smul, SetLike.val_smul]

/-- For a nonzero multiple `B` of the Killing form an isomorphism has `IsTransport` exactly if the
triple induces it. -/
theorem isInducedIsomorphism_iff (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y)
    {T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot base)}
    {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
      rootSubalgebra (simpleRoot base) T.target} :
    IsInducedIsomorphism T θ ↔ T.IsTransport θ := by
  constructor
  · intro hθ
    refine ⟨?_, BelavinDrinfeldTriple.map_rootSpace (fun γ z hz => ?_) fun γ z hz => ?_⟩
    · rintro μ ν ⟨a, hμ, hν⟩ z hz
      have hmem (γ : T.source) := T.cartanEquivDual_symm_mem (T.maps_simple γ)
      let w (γ : T.source) : rootSubalgebra (simpleRoot base) T.source := ⟨_, hmem γ⟩
      have hw (γ : T.source) :
          (θ (w γ) : g) = (cartanEquivDual H).symm (simpleRoot base (T.map γ)) := by
        obtain ⟨ht, h⟩ := (hθ γ).2.2 (c⁻¹ • _) (c⁻¹ • _)
          ((forall_eq_iff hB _ _).2 (smul_inv_smul₀ hc _))
          ((forall_eq_iff hB _ _).2 (smul_inv_smul₀ hc _))
        have hw' : w γ = c • ⟨_, ht⟩ := Subtype.ext (smul_inv_smul₀ hc _).symm
        rw [hw', map_smul, SetLike.val_smul, h, SetLike.val_smul, smul_inv_smul₀ hc]
      have hz' : z = ∑ γ, a γ • w γ := Subtype.ext (by
        rw [hz, hμ, map_sum, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
        simp only [map_zsmul, AddSubgroupClass.coe_zsmul, w])
      rw [hz', hν, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum,
        AddSubmonoidClass.coe_finsetSum]
      simp only [map_zsmul, AddSubgroupClass.coe_zsmul, hw]
    · exact ⟨T.rootSpace_le_source γ (Or.inl hz), (hθ γ).1 ⟨z, _⟩ hz⟩
    · exact ⟨T.rootSpace_le_source γ (Or.inr hz), (hθ γ).2.1 ⟨z, _⟩ hz⟩
  · intro hθ γ
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun t t' ht ht' => ?_⟩
    · obtain ⟨_, h⟩ := hθ.map_root γ.1.1 _ (T.maps_simple γ) x hx
      exact h
    · let := (rootSystem H).indexNeg
      have hm : T.Maps ((rootSystem H).root (-γ.1.1)) (-simpleRoot base (T.map γ)) := by
        rw [BelavinDrinfeldTriple.root_neg]
        exact T.maps_neg (T.maps_simple γ)
      have hn : ((-γ.1.1 : H.root).1 : H → K) = -simpleRoot base γ :=
        congrArg DFunLike.coe (BelavinDrinfeldTriple.root_neg γ.1.1)
      obtain ⟨_, h⟩ := hθ.map_root _ _ hm x (by rwa [hn])
      exact h
    · rw [forall_eq_iff hB] at ht ht'
      have hmem := T.cartanEquivDual_symm_mem (T.maps_simple γ)
      have hS : (t : g) ∈ rootSubalgebra (simpleRoot base) T.source := by
        rw [← inv_smul_smul₀ hc (t : g), ← SetLike.val_smul, ht]
        exact SMulMemClass.smul_mem _ hmem
      refine ⟨hS, smul_right_injective g hc ?_⟩
      have h := hθ.map_cartan _ _ (T.maps_simple γ) (c • ⟨t, hS⟩) (congrArg Subtype.val ht)
      rw [map_smul, SetLike.val_smul, ← ht'] at h
      exact h

/-- In a simple Lie algebra over an algebraically closed field an isomorphism has `IsTransport`
exactly if the triple, with any nondegenerate invariant form, induces it. -/
theorem isInducedIsomorphism_iff_of_isSimple [IsAlgClosed K] [IsSimple K g] (hB : B.Nondegenerate)
    (hinv : B.lieInvariant g) {T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot base)}
    {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
      rootSubalgebra (simpleRoot base) T.target} :
    IsInducedIsomorphism T θ ↔ T.IsTransport θ := by
  obtain ⟨c, hc, h⟩ := IsSimple.exists_eq_mul_killingForm hB hinv
  exact isInducedIsomorphism_iff hc h

/-- A triple for any form on the dual of the Cartan subalgebra has an isomorphism with `IsTransport`
only if it preserves the one of the Killing form, and then these isomorphisms are those that it
induces. -/
theorem isTransport_iff : T.IsTransport θ ↔ ∃ h : ∀ γ δ : T.source,
    H.dualForm (killingForm K g) (simpleRoot base (T.map γ)) (simpleRoot base (T.map δ)) =
      H.dualForm (killingForm K g) (simpleRoot base γ) (simpleRoot base δ),
    IsInducedIsomorphism (B := killingForm K g) { T with form_map := h } θ := by
  have hB (x y : g) : killingForm K g x y = 1 * killingForm K g x y := (one_mul _).symm
  refine ⟨fun hθ => ⟨fun γ δ => ?_, (isInducedIsomorphism_iff one_ne_zero hB).2
    ⟨hθ.map_cartan, hθ.map_root⟩⟩, fun ⟨_, hθ⟩ => ?_⟩
  · rw [dualForm_eq_mul one_ne_zero hB, dualForm_eq_mul one_ne_zero hB, isIsometric hθ γ δ]
  · obtain ⟨h1, h2⟩ := (isInducedIsomorphism_iff one_ne_zero hB).1 hθ
    exact ⟨h1, h2⟩

end Published.Links.InducedIsomorphism
