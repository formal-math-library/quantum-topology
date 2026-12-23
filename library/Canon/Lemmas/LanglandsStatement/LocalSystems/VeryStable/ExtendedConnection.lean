/-
Connections on very stable torsors over a valuation ring.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.ExtendedSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.PolarConnection
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.PolarRows

/-!
# Connections on very stable torsors have no poles

A very stable torsor with connection over the field of fractions of a valuation ring is a member of
a family with connection over this ring. Then its connection has no pole.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.HasNoNilpotentHiggs.mapPair_eq_zero_of_pole`
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_carries_of_isVeryStable`
-/

noncomputable section

open IsLocalRing TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- Functions on two torsors that agree up to powers of an element do so over a larger base. -/
theorem HopfAlgebra.AffineTorsor.Hom.exists_map_eq_of_forall {k H B B' A : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    [CommRing A] [Algebra k A] {θ : B →ₐ[k] B'} {P₀ P : AffineTorsor k H B}
    {P₀' P' : AffineTorsor k H B'} (p₀ : Hom θ P₀ P₀') (p : Hom θ P P') {f₀ : P₀'.A →ₐ[k] A}
    {f : P'.A →ₐ[k] A} (hf : ∀ b, f₀ (algebraMap B' P₀'.A b) = f (algebraMap B' P'.A b)) {z : B}
    (h : ∀ a, ∃ m a', f (p.toAlgHom a') = f₀ (p₀.toAlgHom (algebraMap B P₀.A z ^ m * a)))
    (a : P₀'.A) : ∃ m a', f a' = f₀ (algebraMap B' P₀'.A (θ z) ^ m * a) := by
  induction a using p₀.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | add a a' h h' =>
    obtain ⟨m, x, hx⟩ := h
    obtain ⟨m', x', hx'⟩ := h'
    refine ⟨m + m', algebraMap B' P'.A (θ z) ^ m' * x + algebraMap B' P'.A (θ z) ^ m * x', ?_⟩
    simp only [map_add, map_mul, map_pow, hx, hx', ← hf]
    ring
  | mul b x =>
    obtain ⟨m, x', hx'⟩ := h x
    refine ⟨m, algebraMap B' P'.A b * p.toAlgHom x', ?_⟩
    rw [map_mul, ← hf, hx', map_mul p₀.toAlgHom, map_pow, p₀.map_algebraMap, ← map_mul]
    exact congrArg f₀ (mul_left_comm _ _ _)

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : TwoChartCurve k} {E : C.CoordinateFields} {n : ℕ} {V K : Type u}
  [CommRing V] [IsDomain V] [ValuationRing V] [Algebra k V] [Field K] [Algebra V K]
  [IsFractionRing V K] [Algebra k K] [IsScalarTower k V K] {T₀ : TwoChartTorsor H C k}
  {TV T : TwoChartTorsor H C V} {TK : TwoChartTorsor H C K} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)} {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}

/-- **The polar part of a connection is zero** on a special fibre without nilpotent Higgs fields. -/
theorem HasNoNilpotentHiggs.mapPair_eq_zero_of_pole {Tκ : TwoChartTorsor H C (ResidueField V)}
    (hT : Tκ.HasNoNilpotentHiggs E hb) (q : Hom (IsScalarTower.toAlgHom k V (ResidueField V)) TV Tκ)
    {u : Hom (IsScalarTower.toAlgHom k V K) TV TK} {w : Hom (IsScalarTower.toAlgHom k V K) T TK}
    {AV : TV.Connection E} {A : T.Connection E} {A₀ AK : TK.Connection E} (hu : u.Carries AV A₀)
    (hw : w.Carries A AK) {z : V} (hz : residue V z = 0)
    {φ : TV.P₀.rows (fun i l ↦ antipode k (d l i)) × TV.P₁.rows (fun i l ↦ antipode k (d l i))}
    (hφ : TV.scaledCech _ E.g φ = 0) {φK : TK.P₀.rows _ × TK.P₁.rows _}
    (hφK : TK.baseSMul _ (algebraMap V K z) φK = u.mapPair φ)
    (h₁ : AK.conn₁ = A₀.conn₁ + TK.P₁.rowDerivation hb φK.2)
    (hz₀ : ∀ t, ∃ m t', w.map t' =
      u.map (algebraMap _ TV.P.A (algebraMap V (V ⊗[k] C.A) z) ^ m * t))
    (hz₁ : ∀ t', ∃ m t, u.map t =
      w.map (algebraMap _ T.P.A (algebraMap V (V ⊗[k] C.A) z) ^ m * t')) : q.mapPair φ = 0 := by
  obtain ⟨F, _, _, _, _, ψ, hψ⟩ := C.exists_isFunctionField K
  obtain ⟨𝒪, _, _, _, _, _, _, _, F', _, _, _, _, θ, δ, ψ', ρ, δ', h𝒪⟩ :=
    hψ.exists_isSpecialFibre E (V := V)
  let Q := TK.generic ψ
  let g : AffineTorsor.Hom (ψ.restrictScalars k) TK.P Q := TK.genericHom ψ
  let p₀ := TV.P.baseChangeHom θ
  let p := T.P.baseChangeHom θ
  obtain ⟨f₀, hf₀, -⟩ := p₀.existsUnique_extend
    (χ := IsScalarTower.toAlgHom k 𝒪 F) (χ' := (IsScalarTower.toAlgHom k 𝒪 F).comp θ)
    (fun _ ↦ rfl) (g.comp u.homOverlap fun b ↦ h𝒪.algebraMap_apply b)
  obtain ⟨f, hf, -⟩ := p.existsUnique_extend
    (χ := IsScalarTower.toAlgHom k 𝒪 F) (χ' := (IsScalarTower.toAlgHom k 𝒪 F).comp θ)
    (fun _ ↦ rfl) (g.comp w.homOverlap fun b ↦ h𝒪.algebraMap_apply b)
  obtain ⟨s, hs, -⟩ := p₀.existsUnique_extend (χ := ρ) (χ' := ρ.comp θ) (fun _ ↦ rfl)
    ((Tκ.genericHom ψ').comp q.homOverlap fun b ↦ h𝒪.apply_apply b)
  replace hf₀ (a) : f₀.toAlgHom (p₀.toAlgHom a) = g.toAlgHom (u.map a) := DFunLike.congr_fun hf₀ a
  replace hf (a) : f.toAlgHom (p.toAlgHom a) = g.toAlgHom (w.map a) := DFunLike.congr_fun hf a
  replace hs (a) : s.toAlgHom (p₀.toAlgHom a) = (Tκ.genericHom ψ').toAlgHom (q.map a) :=
    DFunLike.congr_fun hs a
  -- the connections at the generic point
  obtain ⟨D₀, hD₀, hD₀', hp₀⟩ := p₀.exists_derivation AV.conn AV.isConnection.isEquivariant
    AV.isConnection.apply_algebraMap δ (e := 1) fun b ↦ by rw [one_mul, h𝒪.derivation_apply]
  obtain ⟨D, hD, hD', hp⟩ := p.exists_derivation A.conn A.isConnection.isEquivariant
    A.isConnection.apply_algebraMap δ (e := 1) fun b ↦ by rw [one_mul, h𝒪.derivation_apply]
  obtain ⟨DQ, hDQ, hDQ', hg⟩ := g.exists_derivation A₀.conn A₀.isConnection.isEquivariant
    A₀.isConnection.apply_algebraMap (δ.fractionRing F) (e := 1) fun b ↦ by
      rw [one_mul]
      exact h𝒪.fractionRing_apply b
  have hAK : AK.conn = A₀.conn + TK.P.rowDerivation hb (TK.ι₁.mapRows φK.2) :=
    TK.ι₁.derivation_ext (fun x ↦ (AK.isRestriction₁ x).trans
      ((h₁ ▸ isRestriction_add₁ hb A₀.isRestriction₁ φK.2 :
        TK.ι₁.IsRestriction _ AK.conn₁ _) x).symm) fun y ↦
      (AK.isConnection.apply_algebraMap y).trans
        ((A₀.isConnection.add_row hb _).apply_algebraMap y).symm
  have hδ (y : 𝒪) : δ.fractionRing F (IsScalarTower.toAlgHom k 𝒪 F y) =
      1 * IsScalarTower.toAlgHom k 𝒪 F (δ y) := by
    rw [one_mul]
    exact Derivation.fractionRing_algebraMap F δ y
  have h₀' : f₀.IsRestriction 1 D₀ DQ :=
    AdjustedConnections.isRestriction_of_square u.homOverlap f₀ p₀ g (fun x ↦ (hf₀ x).symm)
      (map_one _) hδ hu.isRestriction hD₀' hDQ' hp₀ hg
  have h' : f.IsRestriction 1 D (DQ + Q.rowDerivation hb (g.mapRows (TK.ι₁.mapRows φK.2))) :=
    AdjustedConnections.isRestriction_of_square w.homOverlap f p g (fun x ↦ (hf x).symm)
      (map_one _) hδ hw.isRestriction hD'
      ((AffineTorsor.IsConnectionOver.mk hDQ hDQ').add_row hb _).apply_algebraMap hp
      (hAK ▸ AffineTorsor.Hom.IsRestriction.add_rowDerivation hg hb _)
  have hzF : algebraMap 𝒪 F (θ (algebraMap V _ z)) = ψ (algebraMap V K z ⊗ₜ 1) := by
    rw [h𝒪.algebraMap_apply]
    exact congrArg ψ (by simp [Algebra.TensorProduct.algebraMap_apply])
  have hφ' : f₀.mapRows (p₀.mapRows (TV.ι₁.mapRows φ.2)) =
      algebraMap 𝒪 F (θ (algebraMap V _ z)) • g.mapRows (TK.ι₁.mapRows φK.2) := by
    have h2 : f₀.mapRows (p₀.mapRows (TV.ι₁.mapRows φ.2)) =
        (TK.genericHom₁ ψ).mapRows (u.mapPair φ).2 :=
      Subtype.ext (funext fun l ↦ (hf₀ _).trans
        (congrArg g.toAlgHom (DFunLike.congr_fun u.comm₁ _)))
    rw [h2, ← hφK, hzF]
    exact ((TK.genericHom₁ ψ).mapRows_smul _ _).trans (by simp; rfl)
  have key := AffineTorsor.isNilpotentRow_of_pole f₀ f s hb h𝒪.surjective ⟨hD₀, hD₀'⟩ ⟨hD, hD'⟩
    h₀' h' (z := θ (algebraMap V _ z)) (φ := p₀.mapRows (TV.ι₁.mapRows φ.2)) ?_ ?_ (fun a ↦ ?_)
    (fun a ↦ ?_) fun a ↦ ?_
  · refine hT.eq_zero_of_mapRows h𝒪.isFunctionField
      (by rw [q.scaledCech_mapPair, hφ, map_zero]) ?_
    convert key using 1
    exact Subtype.ext (funext fun l ↦ ((hs _).trans
      (congrArg _ (DFunLike.congr_fun q.comm₁ _))).symm)
  · rw [h𝒪.apply_apply]
    simp [Algebra.TensorProduct.algebraMap_apply, hz]
  · rw [h𝒪.derivation_apply]
    simp [Algebra.TensorProduct.algebraMap_apply]
  · rw [hφ', AffineTorsor.rowDerivation_smul, Derivation.add_apply, mul_add]
  · exact p₀.exists_map_eq_of_forall p (fun b ↦ (f₀.map_algebraMap b).trans
      (f.map_algebraMap b).symm) (fun a ↦ by
        obtain ⟨m, a', h⟩ := hz₀ a
        exact ⟨m, a', by rw [hf, h, hf₀]⟩) a
  · exact p.exists_map_eq_of_forall p₀ (fun b ↦ (f.map_algebraMap b).trans
      (f₀.map_algebraMap b).symm) (fun a ↦ by
        obtain ⟨m, a', h⟩ := hz₁ a
        exact ⟨m, a', by rw [hf₀, h, hf]⟩) a

/-- **Connections on very stable torsors have no poles** if a family over the valuation ring has a
connection that agrees with it. -/
theorem exists_carries_of_isVeryStable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    [IsAlgClosed K] (hH : HopfAlgebra.IsReductive k H) (hg : 2 ≤ finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)))
    (hE : E.IsDual) (hT₀ : T₀.IsVeryStable E hb) (i : Hom (Algebra.ofId k V) T₀ TV)
    (u : Hom (IsScalarTower.toAlgHom k V K) TV TK) (w : Hom (IsScalarTower.toAlgHom k V K) T TK)
    (hχ : ∀ χ, IsGroupLikeElem k χ →
      Set.range (u.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)) ⊆
        Set.range (w.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)))
    (A₀ : T₀.Connection E) {A : T.Connection E} {AK : TK.Connection E} (hw : w.Carries A AK) :
    ∃ AV : TV.Connection E, u.Carries AV AK := by
  obtain ⟨AV₀, -⟩ := i.exists_carries A₀
  obtain ⟨A₂, hu⟩ := u.exists_carries AV₀
  obtain ⟨φK, hφK, h₀, h₁⟩ := A₂.exists_eq_add hb AK
  obtain ⟨m, v, hv, hv'⟩ := T₀.exists_basis_scaledCech
    (FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hb).transpose_antipode E.g
  obtain ⟨r, hr, -⟩ := hv' ((u.comp i).copy (Subsingleton.elim (Algebra.ofId k K) _)) hφK
  have hs₀ (s : Fin m → V) :
      TV.scaledCech _ E.g (∑ j, TV.baseSMul _ (s j) (i.mapPair (v j))) = 0 := by
    refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun j _ ↦ ?_)
    refine (map_smul (TV.scaledCech _ E.g) (s j) (i.mapPair (v j))).trans ?_
    rw [i.scaledCech_mapPair, hv, map_zero, smul_zero]
  by_cases hV : ∀ j, ∃ s, algebraMap V K s = r j
  · choose s hs using hV
    obtain ⟨AV, e₀, e₁⟩ := AV₀.exists_add hb (hs₀ s)
    have h2 : u.mapPair (∑ j, TV.baseSMul _ (s j) (i.mapPair (v j))) = φK := by
      rw [← hr]
      refine (Hom.mapPair_sum_baseSMul u rfl s v).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      exact congrArg (TK.baseSMul _ · _) (hs j)
    refine ⟨AV, ?_, ?_⟩
    · rw [e₀, h₀, ← h2]
      exact hu.isRestriction₀.add_rowDerivation hb _
    · rw [e₁, h₁, ← h2]
      exact hu.isRestriction₁.add_rowDerivation hb _
  exfalso
  push Not at hV
  -- the coordinate with the largest pole
  obtain ⟨j₁, hj₁⟩ := hV
  have : Nonempty (Fin m) := ⟨j₁⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j ↦ ValuationRing.valuation V K (r j)
  have hr0 : r j₀ ≠ 0 := fun h ↦ hj₁ 0 (by
    rw [map_zero, eq_comm, ← (ValuationRing.valuation V K).zero_iff, ← le_zero_iff]
    exact (hj₀ j₁).trans (by rw [h, map_zero]))
  have hs (j) : ∃ s, algebraMap V K s * r j₀ = r j := by
    obtain ⟨s, hs⟩ := (ValuationRing.mem_integer_iff V K (r j / r j₀)).1 (by
      rw [Valuation.mem_integer_iff, map_div₀]
      exact div_le_one_of_le₀ (hj₀ j) zero_le)
    exact ⟨s, by rw [hs, div_mul_cancel₀ _ hr0]⟩
  choose s hs using hs
  have hrV (t : V) : algebraMap V K t ≠ r j₀ := fun h ↦ hj₁ (s j₁ * t) (by rw [map_mul, h, hs])
  obtain ⟨z, hz⟩ := (ValuationRing.isInteger_or_isInteger V (r j₀)).resolve_left
    fun ⟨t, ht⟩ ↦ hrV t ht
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hr0 (inv_eq_zero.1 (by rw [← hz, map_zero]))
  have hz' : residue V z = 0 := by
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨y, rfl⟩
    exact hrV (y⁻¹ : Vˣ) (by rw [← inv_inv (r j₀), ← hz, map_units_inv])
  have hφ : TK.baseSMul _ (algebraMap V K z) φK =
      u.mapPair (∑ j, TV.baseSMul _ (s j) (i.mapPair (v j))) := by
    rw [← hr]
    refine Eq.trans ?_ (Hom.mapPair_sum_baseSMul u rfl s v).symm
    refine (Finset.smul_sum (r := algebraMap V K z)).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    refine (smul_smul _ _ _).trans (congrArg (TK.baseSMul _ · _) ?_)
    rw [← hs j, mul_comm, hz]
    exact mul_inv_cancel_right₀ hr0 _
  obtain ⟨hz₀, hz₁⟩ := exists_pow_mul_map_eq hH hg hE hT₀ i u w hχ hu hw hz0 (hs₀ s) hφ h₀ h₁
  obtain ⟨Tκ, ⟨q⟩⟩ := TV.exists_hom (IsScalarTower.toAlgHom k V (ResidueField V))
  let q' := (q.comp i).copy (Subsingleton.elim (Algebra.ofId k _) _)
  have h2 := (hT₀ q').mapPair_eq_zero_of_pole q hu hw hz' (hs₀ s) hφ h₁ hz₀ hz₁
  have h3 := (hv' q' (map_zero _)).unique (y₁ := fun j ↦ residue V (s j)) (y₂ := 0)
    ((Hom.mapPair_sum_baseSMul q rfl s v).symm.trans h2)
    (Finset.sum_eq_zero fun j _ ↦ zero_smul (ResidueField V) (q'.mapPair (v j)))
  have h4 : s j₀ = 1 :=
    IsFractionRing.injective V K (mul_right_cancel₀ hr0 (by rw [hs, map_one, one_mul]))
  exact one_ne_zero ((by rw [h4, map_one] : residue V (s j₀) = 1).symm.trans (congrFun h3 j₀))

end ClassicalLanglands.BunG.TwoChartTorsor
