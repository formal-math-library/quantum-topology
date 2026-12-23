/-
Isomorphisms of families over a valuation ring changed by central points.
-/
import Canon.Lemmas.AffineGroup.CentralPoint
import Canon.Lemmas.AffineGroup.Torsor.FibreProduct
import Canon.Lemmas.AffineGroup.Torsor.SemiInvariants
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Framed
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.SpecialFibre
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowLattice
import Canon.Lemmas.SatakeTheory.VacuumChart.CentralAutomorphism

/-!
# Isomorphisms changed by central points

Two families of torsors over a valuation ring that are isomorphic over the field of fractions have
an isomorphism for which the line bundles of the characters agree over the valuation ring.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_range_mapRows_subset`
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

section Central

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {E : C.CoordinateFields} (T : TwoChartTorsor H C R) {z : H →ₐ[k] R}
  (hz : ∀ a, z.toLinearMap.rTensor H (Coalgebra.comul (R := k) a) =
    z.toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a)))

/-- The automorphism by a central point keeps all connections. -/
theorem carries_centralAut (A : T.Connection E) : (T.centralAut hz).Carries A A where
  isRestriction₀ a := by
    rw [map_one, one_mul]
    exact T.P₀.apply_centralAut (central_comp hz _) A.isConnection₀.isEquivariant
      (fun a ↦ by simp [A.isConnection₀.apply_algebraMap]) a
  isRestriction₁ a := by
    rw [map_one, one_mul]
    exact T.P₁.apply_centralAut (central_comp hz _) A.isConnection₁.isEquivariant
      (fun a ↦ by simp [A.isConnection₁.apply_algebraMap]) a

end Central

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {C : TwoChartCurve k} {E : C.CoordinateFields} {V K : Type u}
  [CommRing V] [IsDomain V] [ValuationRing V] [Algebra k V] [Field K] [IsAlgClosed K] [Algebra V K]
  [IsFractionRing V K] [Algebra k K] [IsScalarTower k V K] {TV T : TwoChartTorsor H C V}
  {TK : TwoChartTorsor H C K}

/-- **An isomorphism over the field of fractions can be changed by a central one** so that the line
bundles of the characters agree. -/
theorem exists_range_mapRows_subset (hH : HopfAlgebra.IsReductive k H)
    (u : Hom (IsScalarTower.toAlgHom k V K) TV TK) (w : Hom (IsScalarTower.toAlgHom k V K) T TK) :
    ∃ u' : Hom (IsScalarTower.toAlgHom k V K) TV TK,
      (∀ (AV : TV.Connection E) (AK : TK.Connection E), u.Carries AV AK → u'.Carries AV AK) ∧
      ∀ χ, IsGroupLikeElem k χ →
        Set.range (u'.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)) ⊆
          Set.range (w.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)) := by
  obtain ⟨F, _, _, _, _, ψ, hψ⟩ := C.exists_isFunctionField K
  obtain ⟨𝒪, _, _, _, _, _, _, _, F', _, _, _, _, θ, δ, ψ', ρ, δ', h𝒪⟩ :=
    hψ.exists_isSpecialFibre E (V := V)
  let Q := TK.generic ψ
  let g : AffineTorsor.Hom (ψ.restrictScalars k) TK.P Q := TK.genericHom ψ
  obtain ⟨f₀, hf₀, -⟩ := (TV.P.baseChangeHom θ).existsUnique_extend
    (χ := IsScalarTower.toAlgHom k 𝒪 F) (χ' := (IsScalarTower.toAlgHom k 𝒪 F).comp θ)
    (fun _ ↦ rfl) (g.comp u.homOverlap fun b ↦ h𝒪.algebraMap_apply b)
  obtain ⟨f, hf, -⟩ := (T.P.baseChangeHom θ).existsUnique_extend
    (χ := IsScalarTower.toAlgHom k 𝒪 F) (χ' := (IsScalarTower.toAlgHom k 𝒪 F).comp θ)
    (fun _ ↦ rfl) (g.comp w.homOverlap fun b ↦ h𝒪.algebraMap_apply b)
  have := Q.isTorsor.faithfullyFlat
  have : Nontrivial Q.A := (FaithfulSMul.algebraMap_injective F Q.A).nontrivial
  -- the ratio of the bundles of a character at the generic point of the special fibre
  let P₀ := TV.P.baseChange θ
  let P := T.P.baseChange θ
  let R (χ : H) (r : K) : Prop := ∃ e₀ e, IsUnit e₀ ∧ P₀.coaction.coact e₀ = e₀ ⊗ₜ χ ∧
    IsUnit e ∧ P.coaction.coact e = e ⊗ₜ χ ∧
      f₀.toAlgHom e₀ = algebraMap F Q.A (algebraMap K F r) * f.toAlgHom e
  have hR1 (χ : H) (hχ : IsGroupLikeElem k χ) : ∃ r, r ≠ 0 ∧ R χ r := by
    obtain ⟨e₀, he₀, hc₀⟩ := P₀.exists_isUnit_coact_eq hχ
    obtain ⟨e, he, hc⟩ := P.exists_isUnit_coact_eq hχ
    obtain ⟨b, hb⟩ := Q.exists_algebraMap_mul_eq (he.map f.toAlgHom) (f.coact_apply hc)
      (f₀.coact_apply hc₀)
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at hb
      exact (he₀.map f₀.toAlgHom).ne_zero hb.symm
    obtain ⟨r, o, rfl⟩ := h𝒪.exists_eq_mul b hb0
    refine ⟨r, fun h ↦ hb0 (by rw [h, map_zero, zero_mul]), e₀, algebraMap 𝒪 P.A o * e, he₀, hc₀,
      (o.isUnit.map _).mul he, P.coact_algebraMap_mul hc _, ?_⟩
    rw [← hb, map_mul, map_mul, f.map_algebraMap, mul_assoc]
    rfl
  have hR2 {χ χ' : H} {r r' : K} (h : R χ r) (h' : R χ' r') : R (χ * χ') (r * r') := by
    obtain ⟨e₀, e, he₀, hc₀, he, hc, h⟩ := h
    obtain ⟨e₀', e', he₀', hc₀', he', hc', h'⟩ := h'
    refine ⟨e₀ * e₀', e * e', he₀.mul he₀', ?_, he.mul he', ?_, ?_⟩
    · rw [P₀.isAlgebraCoaction.coact_mul, hc₀, hc₀', Algebra.TensorProduct.tmul_mul_tmul]
    · rw [P.isAlgebraCoaction.coact_mul, hc, hc', Algebra.TensorProduct.tmul_mul_tmul]
    · rw [map_mul, h, h', map_mul, map_mul, map_mul]
      ring
  have hR3 {χ : H} {r r' : K} (h : R χ r) (h' : R χ r') (hr' : r' ≠ 0) :
      ∃ s, algebraMap V K s * r' = r := by
    obtain ⟨e₀, e, he₀, hc₀, he, hc, h⟩ := h
    obtain ⟨e₀', e', he₀', hc₀', he', hc', h'⟩ := h'
    obtain ⟨o₀, rfl⟩ := P₀.exists_algebraMap_mul_eq he₀' hc₀' hc₀
    obtain ⟨o, rfl⟩ := P.exists_algebraMap_mul_eq he hc hc'
    rw [map_mul, h', map_mul, f₀.map_algebraMap, f.map_algebraMap, ← mul_assoc, ← mul_assoc] at h
    have h1 : algebraMap 𝒪 F o₀ * algebraMap K F r' * algebraMap 𝒪 F o = algebraMap K F r :=
      FaithfulSMul.algebraMap_injective F Q.A ((he.map f.toAlgHom).mul_right_cancel (by
        rw [map_mul, map_mul]
        exact h))
    obtain ⟨s, hs⟩ := h𝒪.exists_algebraMap_eq (r := r / r') (z := o₀ * o) (by
      rw [map_div₀, ← h1, map_mul]
      field_simp [(map_ne_zero (algebraMap K F)).2 hr'])
    exact ⟨s, by rw [hs, div_mul_cancel₀ _ hr']⟩
  -- a central point with the inverse ratios
  let W := (ValuationRing.valuation V K).valuationSubring
  have hW (x : K) : x ∈ W ↔ ∃ s, algebraMap V K s = x := ValuationRing.mem_integer_iff V K x
  have hle {χ : H} {r r' : K} (h : R χ r) (h' : R χ r') (hr' : r' ≠ 0) :
      W.valuation r ≤ W.valuation r' := by
    obtain ⟨s, rfl⟩ := hR3 h h' hr'
    rw [map_mul]
    exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 ((hW _).2 ⟨s, rfl⟩))
  choose! r hr0 hr using hR1
  obtain ⟨z, hz, hzr⟩ := HopfAlgebra.exists_central_point hH (V := W) (ϖ := fun χ ↦ (r χ)⁻¹)
    (fun χ hχ ↦ inv_ne_zero (hr0 χ hχ)) fun χ χ' hχ hχ' ↦ by
      have h1 := hr _ (hχ.mul hχ')
      have h2 := hR2 (hr _ hχ) (hr _ hχ')
      rw [← mul_inv, map_inv₀, map_inv₀, inv_inj]
      exact le_antisymm (hle h1 h2 (mul_ne_zero (hr0 _ hχ) (hr0 _ hχ')))
        (hle h2 h1 (hr0 _ (hχ.mul hχ')))
  have hzr' (χ : H) (hχ : IsGroupLikeElem k χ) : ∃ s, algebraMap V K s = z χ * r χ := by
    refine (hW _).1 ((W.valuation_le_one_iff _).1 (le_of_eq ?_))
    rw [map_mul, hzr χ hχ, map_inv₀, inv_mul_cancel₀ ((W.valuation.ne_zero_iff).2 (hr0 χ hχ))]
  refine ⟨((TK.centralAut hz).comp u).copy (AlgHom.id_comp _).symm, fun AV AK h ↦
    have h1 := (TK.carries_centralAut hz AK).comp h
    ⟨h1.isRestriction₀, h1.isRestriction₁⟩, fun χ hχ ↦ ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨e₀, e, he₀, hc₀, he, hc, hre⟩ := hr χ hχ
  obtain ⟨s, hs⟩ := hzr' χ hχ
  have ha : TV.P.coaction.coact ((v : Fin 1 → TV.P.A) 0) = (v : Fin 1 → TV.P.A) 0 ⊗ₜ χ := by
    simpa using (TV.P.isAlgebraCoaction.mem_equivariantRows TV.P.isTorsor.isInvariantOver).1 v.2 0
  obtain ⟨o, ho⟩ := P₀.exists_algebraMap_mul_eq he₀ hc₀
    ((TV.P.baseChangeHom θ).coact_apply ha)
  have h1 : g.toAlgHom ((TK.centralAut hz).map (u.map ((v : Fin 1 → TV.P.A) 0))) =
      f.toAlgHom (algebraMap 𝒪 P.A (θ (algebraMap V _ s) * o) * e) := by
    have h2 : (TK.centralAut hz).map (u.map ((v : Fin 1 → TV.P.A) 0)) =
        algebraMap _ TK.P.A (algebraMap K _ (z χ)) * u.map ((v : Fin 1 → TV.P.A) 0) :=
      TK.P.centralAut_apply (central_comp hz _) (u.homOverlap.coact_apply ha)
    have h3 : g.toAlgHom (u.map ((v : Fin 1 → TV.P.A) 0)) =
        algebraMap F Q.A (algebraMap 𝒪 F o * algebraMap K F (r χ)) * f.toAlgHom e := by
      refine (DFunLike.congr_fun hf₀ _).symm.trans ((congrArg f₀.toAlgHom ho.symm).trans ?_)
      rw [map_mul, hre, f₀.map_algebraMap, map_mul, mul_assoc]
      rfl
    have h4 : algebraMap 𝒪 F (θ (algebraMap V _ s)) = algebraMap K F (z χ * r χ) := by
      rw [h𝒪.algebraMap_apply, ← hs, ← ψ.commutes]
      exact congrArg ψ (by simp)
    rw [h2, map_mul, g.map_algebraMap, h3, map_mul f.toAlgHom, f.map_algebraMap, ← mul_assoc,
      ← map_mul]
    refine congrArg (algebraMap F Q.A · * _) ?_
    refine Eq.trans ?_ (map_mul (algebraMap 𝒪 F) _ _).symm
    rw [h4, map_mul]
    refine (congrArg (· * _) (ψ.commutes (z χ))).trans ?_
    ring
  obtain ⟨a', ha', -⟩ := AffineTorsor.exists_apply_eq_and (fun b ↦ (h𝒪.algebraMap_apply b).symm)
    h𝒪.exists_eq w.homOverlap (T.P.baseChangeHom θ) g f (fun a ↦ (DFunLike.congr_fun hf a).symm) h1
  have h5 : T.P.coaction.coact a' = a' ⊗ₜ χ := by
    refine w.homOverlap.coact_eq_of_injective (w.homOverlap.injective
      (Module.Flat.rTensor_preserves_injective_linearMap (M := C.A)
        (IsScalarTower.toAlgHom k V K).toLinearMap (IsFractionRing.injective V K))) ?_
    rw [ha']
    exact (TK.centralAut hz).homOverlap.coact_apply (u.homOverlap.coact_apply ha)
  refine ⟨⟨fun _ ↦ a', (T.P.isAlgebraCoaction.mem_equivariantRows T.P.isTorsor.isInvariantOver).2
    fun i ↦ by simpa using h5⟩, Subtype.ext (funext fun i ↦ ?_)⟩
  exact ha'.trans (by rw [Subsingleton.elim i 0]; rfl)

end ClassicalLanglands.BunG.TwoChartTorsor
