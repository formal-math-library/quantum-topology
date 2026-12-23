/-
Functions on families of torsors whose connections have a pole.
-/
import Canon.Lemmas.AffineGroup.Torsor.SemiInvariants
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConnectionDifference
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConnectionSpace
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.IntegralConnection
import Canon.Lemmas.RingTheory.Valuation.Away

/-!
# Connections with a pole

A very stable torsor is isomorphic to a member of a family with connection over the field of
fractions of a valuation ring. If its connection has a pole at an element `z` then the functions on
both families agree up to powers of `z`.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_pow_mul_map_eq`
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- Functions on a torsor over a ring in which an element is inverted. -/
theorem HopfAlgebra.AffineTorsor.Hom.exists_pow_mul_eq {k H B B' : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {φ : B →ₐ[k] B'}
    {z : B} (hφ : ∀ y, ∃ m x, φ x = φ z ^ m * y) {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (f : Hom φ P P') (y : P'.A) :
    ∃ m x, f.toAlgHom x = f.toAlgHom (algebraMap B P.A z) ^ m * y := by
  induction y using f.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | add y y' h h' =>
    obtain ⟨m, x, hx⟩ := h
    obtain ⟨m', x', hx'⟩ := h'
    refine ⟨m + m', algebraMap B P.A z ^ m' * x + algebraMap B P.A z ^ m * x', ?_⟩
    rw [map_add, map_mul, map_mul, hx, hx', map_pow, map_pow]
    ring
  | mul y x =>
    obtain ⟨m, t, ht⟩ := hφ y
    refine ⟨m, algebraMap B P.A t * x, ?_⟩
    rw [map_mul, f.map_algebraMap, f.map_algebraMap, ht, map_mul, map_pow, mul_assoc]

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {C : TwoChartCurve k}
  {E : C.CoordinateFields} {n : ℕ} {V K : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
  [Algebra k V] [Field K] [IsAlgClosed K] [Algebra V K] [IsFractionRing V K] [Algebra k K]
  [IsScalarTower k V K] {T₀ : TwoChartTorsor H C k} {TV T : TwoChartTorsor H C V}
  {TK : TwoChartTorsor H C K} {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}

/-- **Functions on two families agree up to powers** of the pole of the connection. -/
theorem exists_pow_mul_map_eq (hH : HopfAlgebra.IsReductive k H) (hg : 2 ≤ finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)))
    (hE : E.IsDual) (hT₀ : T₀.IsVeryStable E hb) (i : Hom (Algebra.ofId k V) T₀ TV)
    (u : Hom (IsScalarTower.toAlgHom k V K) TV TK) (w : Hom (IsScalarTower.toAlgHom k V K) T TK)
    (hχ : ∀ χ, IsGroupLikeElem k χ →
      Set.range (u.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)) ⊆
        Set.range (w.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)))
    {AV : TV.Connection E} {A : T.Connection E} {A₀ AK : TK.Connection E} (hu : u.Carries AV A₀)
    (hw : w.Carries A AK) {z : V} (hz : z ≠ 0)
    {φ : TV.P₀.rows (fun i l ↦ antipode k (d l i)) × TV.P₁.rows (fun i l ↦ antipode k (d l i))}
    (hφ : TV.scaledCech _ E.g φ = 0) {φK : TK.P₀.rows _ × TK.P₁.rows _}
    (hφK : TK.baseSMul _ (algebraMap V K z) φK = u.mapPair φ)
    (h₀ : AK.conn₀ = A₀.conn₀ + TK.P₀.rowDerivation hb φK.1)
    (h₁ : AK.conn₁ = A₀.conn₁ + TK.P₁.rowDerivation hb φK.2) :
    (∀ t, ∃ m t', w.map t' = u.map (algebraMap _ TV.P.A (algebraMap V (V ⊗[k] C.A) z) ^ m * t)) ∧
      ∀ t', ∃ m t, u.map t = w.map (algebraMap _ T.P.A (algebraMap V (V ⊗[k] C.A) z) ^ m * t') := by
  obtain ⟨S, _, _, _, _, _, _, _, j, y, hjy, hj, hS⟩ :=
    ValuationRing.exists_away (k := k) (K := K) hz
  have hjK : IsScalarTower.toAlgHom k V K = (IsScalarTower.toAlgHom k S K).comp j :=
    AlgHom.ext fun v ↦ (hj v).symm
  -- the families with the inverse of `z`
  obtain ⟨US, ⟨a⟩⟩ := TV.exists_hom j
  obtain ⟨TS, ⟨a'⟩⟩ := T.exists_hom j
  obtain ⟨u', hu'⟩ := a.exists_factor hjK u
  obtain ⟨w', hw'⟩ := a'.exists_factor hjK w
  have hum (t) : u'.map (a.map t) = u.map t := DFunLike.congr_fun (congrArg (·.2.2) hu') t
  have hwm (t) : w'.map (a'.map t) = w.map t := DFunLike.congr_fun (congrArg (·.2.2) hw') t
  -- the line bundles of the characters
  have hχ' (χ : H) (h : IsGroupLikeElem k χ) :
      Set.range (u'.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)) ⊆
        Set.range (w'.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)) := by
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ Submodule.span (S ⊗[k] C.A) (Set.range a.homOverlap.mapRows) :=
      a.homOverlap.span_range_mapRows h.isComatrix ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | zero => exact ⟨0, by simp⟩
    | add v v' _ _ hv hv' =>
      obtain ⟨x, hx⟩ := hv
      obtain ⟨x', hx'⟩ := hv'
      exact ⟨x + x', by rw [map_add, map_add, hx, hx']⟩
    | smul r v _ hv =>
      obtain ⟨x, hx⟩ := hv
      exact ⟨r • x, by rw [AffineTorsor.Hom.mapRows_smul, AffineTorsor.Hom.mapRows_smul, hx]⟩
    | mem v hv =>
      obtain ⟨v, rfl⟩ := hv
      obtain ⟨x, hx⟩ := hχ χ h ⟨v, rfl⟩
      exact ⟨a'.homOverlap.mapRows x, Subtype.ext (funext fun l ↦ (hwm _).trans
        ((congrFun (congrArg Subtype.val hx) l).trans (hum _).symm))⟩
  -- the connections
  obtain ⟨B, hB⟩ := a.exists_carries AV
  obtain ⟨A', hA'⟩ := a'.exists_carries A
  have hv : US.scaledCech _ E.g (US.baseSMul _ y (a.mapPair φ)) = 0 :=
    (map_smul (US.scaledCech _ E.g) y (a.mapPair φ)).trans (by
      rw [a.scaledCech_mapPair, hφ, map_zero, smul_zero])
  obtain ⟨B', hB₀, hB₁⟩ := B.exists_add hb hv
  have hu₀ : u'.Carries B A₀ := .of_comp hu' hB hu
  have hφ' : u'.mapPair (US.baseSMul _ y (a.mapPair φ)) = φK := by
    have h1 : algebraMap S K y * algebraMap V K z = 1 := by
      rw [← hj, ← map_mul, mul_comm, hjy, map_one]
    rw [u'.mapPair_baseSMul, ← Hom.mapPair_comp, Hom.mapPair_congr hu', ← hφK]
    exact (smul_smul (algebraMap S K y) (algebraMap V K z) φK).trans (by rw [h1, one_smul])
  have hu₁ : u'.Carries B' AK := by
    refine ⟨?_, ?_⟩
    · rw [hB₀, h₀, ← hφ']
      exact hu₀.isRestriction₀.add_rowDerivation hb _
    · rw [hB₁, h₁, ← hφ']
      exact hu₀.isRestriction₁.add_rowDerivation hb _
  obtain ⟨h, hh⟩ := exists_hom_of_carries hH hg hE hT₀
    ((a.comp i).copy (Subsingleton.elim _ _)) u' w' hχ' hu₁ (.of_comp hw' hA' hw)
  have hhm (t) : w'.map (h.map t) = u'.map t := DFunLike.congr_fun (congrArg (·.2.2) hh) t
  have hS' (x : S ⊗[k] C.A) : ∃ m v, Algebra.TensorProduct.map j (AlgHom.id k C.A) v =
      Algebra.TensorProduct.map j (AlgHom.id k C.A) (algebraMap V _ z) ^ m * x := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | add x x' h h' =>
      obtain ⟨m, v, hv⟩ := h
      obtain ⟨m', v', hv'⟩ := h'
      refine ⟨m + m', algebraMap V _ z ^ m' * v + algebraMap V _ z ^ m * v', ?_⟩
      rw [map_add, map_mul, map_mul, hv, hv', map_pow, map_pow]
      ring
    | tmul s x =>
      obtain ⟨m, v, hv⟩ := hS s
      exact ⟨m, v ⊗ₜ x, by simp [hv, Algebra.TensorProduct.algebraMap_apply]⟩
  have hz' : w.map (algebraMap _ T.P.A (algebraMap V _ z)) =
      u.map (algebraMap _ TV.P.A (algebraMap V _ z)) :=
    (w.map_algebraMap _).trans (u.map_algebraMap _).symm
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨m, t', ht'⟩ := a'.homOverlap.exists_pow_mul_eq hS' (h.map (a.map t))
    refine ⟨m, t', (hwm _).symm.trans ((congrArg w'.map ht').trans ?_)⟩
    rw [map_mul, map_mul, map_pow, map_pow, hhm, hum, ← hz', ← hwm]
    rfl
  · obtain ⟨s, hs⟩ := (h.homOverlap.bijective fun b ↦ by rw [Algebra.TensorProduct.map_id]; rfl).2
      (a'.map t)
    obtain ⟨m, t', ht'⟩ := a.homOverlap.exists_pow_mul_eq hS' s
    refine ⟨m, t', (hum _).symm.trans ((congrArg u'.map ht').trans ?_)⟩
    rw [map_mul, map_mul, map_pow, map_pow, hz', ← hwm t, ← hum]
    exact congrArg (_ * ·) ((hhm s).symm.trans (congrArg w'.map hs))

end ClassicalLanglands.BunG.TwoChartTorsor
