/-
Isomorphisms of torsors with connection over a valuation ring.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.Irreducible.Basic
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Framed
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.AdjointLattices
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.EqualRows
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.GenericFibre
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.OverlapMap
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.SpecialFibre
import Canon.Lemmas.RingTheory.ResidueFieldAlgClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Isomorphisms of torsors with connection over a valuation ring

Take two families of torsors with connection over a valuation ring, and an isomorphism over the
field of fractions. If one of the families is irreducible and the line bundles of the characters
agree, then it is an isomorphism over the valuation ring. Connections on very stable torsors are
irreducible.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.range_mapRows_subset`: inclusions of associated bundles.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_hom_of_isIrreducible`: the isomorphism extends.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_hom_of_carries`: very stable torsors.
-/

noncomputable section

open HopfAlgebra HopfAlgebra.AffineTorsor IsLocalRing Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

attribute [local instance] AffineTorsor.rowsModule

/-- **Inclusions of associated bundles pass to larger bases.** -/
theorem HopfAlgebra.AffineTorsor.Hom.range_mapRows_subset {k H B B' D D' : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    [CommRing D] [Algebra k D] [CommRing D'] [Algebra k D'] {φ : B →ₐ[k] B'} {θ : B →ₐ[k] D}
    {χ : D →ₐ[k] D'} {ψ : B' →ₐ[k] D'} {U T : AffineTorsor k H B} {T' : AffineTorsor k H B'}
    {P₀ P : AffineTorsor k H D} {Q : AffineTorsor k H D'} {u : Hom φ U T'} {w : Hom φ T T'}
    {g₀ : Hom θ U P₀} {g : Hom θ T P} {q : Hom ψ T' Q} {f₀ : Hom χ P₀ Q} {f : Hom χ P Q}
    (h₀ : ∀ a, f₀.toAlgHom (g₀.toAlgHom a) = q.toAlgHom (u.toAlgHom a))
    (h : ∀ a, f.toAlgHom (g.toAlgHom a) = q.toAlgHom (w.toAlgHom a)) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (huw : Set.range (u.mapRows (c := c)) ⊆ Set.range (w.mapRows (c := c))) :
    Set.range (f₀.mapRows (c := c)) ⊆ Set.range (f.mapRows (c := c)) := by
  rintro _ ⟨v, rfl⟩
  induction (g₀.span_range_mapRows hc).ge (Submodule.mem_top (x := v)) using
    Submodule.span_induction with
  | zero => exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' + y', by rw [map_add, map_add, hx, hy]⟩
  | smul z x _ hx =>
    obtain ⟨x', hx⟩ := hx
    exact ⟨z • x', by rw [f.mapRows_smul, f₀.mapRows_smul, hx]⟩
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, hy⟩ := huw ⟨x, rfl⟩
    exact ⟨g.mapRows y, Subtype.ext (funext fun j ↦ (h _).trans ((congrArg q.toAlgHom
      (congrFun (congrArg Subtype.val hy) j)).trans (h₀ _).symm))⟩

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : TwoChartCurve k} {E : C.CoordinateFields} {n : ℕ} {V K : Type u}
  [CommRing V] [IsDomain V] [ValuationRing V] [Algebra k V] [Field K] [IsAlgClosed K] [Algebra V K]
  [IsFractionRing V K] [Algebra k K] [IsScalarTower k V K] {TV T : TwoChartTorsor H C V}
  {TK : TwoChartTorsor H C K} [ConnectedSpace (PrimeSpectrum H)]
  {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}

/-- **An isomorphism of families with connection extends over a valuation ring** if one of them is
irreducible. -/
theorem exists_hom_of_isIrreducible (hH : HopfAlgebra.IsReductive k H) {AV : TV.Connection E}
    (hAV : AV.IsIrreducible hb) {A : T.Connection E} {AK : TK.Connection E}
    (u : Hom (IsScalarTower.toAlgHom k V K) TV TK) (w : Hom (IsScalarTower.toAlgHom k V K) T TK)
    (hχ : ∀ χ, IsGroupLikeElem k χ →
      Set.range (u.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)) ⊆
        Set.range (w.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)))
    (hu : u.Carries AV AK) (hw : w.Carries A AK) :
    ∃ h : Hom (AlgHom.id k V) TV T, (w.comp h).maps = u.maps := by
  have := C.isDomain (K := K)
  let F := FractionRing (K ⊗[k] C.A)
  let ψ : K ⊗[k] C.A →ₐ[K] F := IsScalarTower.toAlgHom _ _ _
  have hψ : TwoChartCurve.IsFunctionField ψ := ⟨IsFractionRing.injective _ _, fun z ↦ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := K ⊗[k] C.A) z
    exact ⟨a, b, rfl⟩⟩
  obtain ⟨𝒪, _, _, _, _, _, _, _, F', _, _, _, _, θ, δ, ψ', ρ, δ', h𝒪⟩ := hψ.exists_isSpecialFibre E
    (V := V)
  let φ : V ⊗[k] C.A →ₐ[k] K ⊗[k] C.A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V K) (AlgHom.id k C.A)
  have hφ : Function.Injective φ := Module.Flat.rTensor_preserves_injective_linearMap (M := C.A)
    (IsScalarTower.toAlgHom k V K).toLinearMap (IsFractionRing.injective V K)
  let g₀ := TV.P.baseChangeHom θ
  let g := T.P.baseChangeHom θ
  let q := TK.genericHom ψ
  obtain ⟨f₀, hf₀, -⟩ := g₀.existsUnique_extend (χ := IsScalarTower.toAlgHom k 𝒪 F)
    (χ' := (ψ.restrictScalars k).comp φ) (fun y ↦ (h𝒪.algebraMap_apply y).symm)
    (q.comp u.homOverlap fun _ ↦ rfl)
  obtain ⟨f, hf, -⟩ := g.existsUnique_extend (χ := IsScalarTower.toAlgHom k 𝒪 F)
    (χ' := (ψ.restrictScalars k).comp φ) (fun y ↦ (h𝒪.algebraMap_apply y).symm)
    (q.comp w.homOverlap fun _ ↦ rfl)
  let Δ := δ.fractionRing F
  obtain ⟨D₀, e₀, d₀, r₀⟩ := g₀.exists_derivation AV.conn AV.isConnection.isEquivariant
    AV.isConnection.apply_algebraMap δ (e := 1) fun y ↦
      (h𝒪.derivation_apply y).trans (one_mul _).symm
  obtain ⟨D, e, d, r⟩ := g.exists_derivation A.conn A.isConnection.isEquivariant
    A.isConnection.apply_algebraMap δ (e := 1) fun y ↦
      (h𝒪.derivation_apply y).trans (one_mul _).symm
  obtain ⟨DQ, eQ, dQ, rQ⟩ := q.exists_derivation AK.conn AK.isConnection.isEquivariant
    AK.isConnection.apply_algebraMap Δ (e := 1) fun y ↦
      (h𝒪.fractionRing_apply y).trans (one_mul _).symm
  obtain ⟨Tκ, ⟨sκ⟩⟩ := TV.exists_hom (IsScalarTower.toAlgHom k V (ResidueField V))
  obtain ⟨Aκ, hAκ⟩ := sκ.exists_carries AV
  obtain ⟨D', e', d', r'⟩ := (Tκ.genericHom ψ').exists_derivation Aκ.conn
    Aκ.isConnection.isEquivariant Aκ.isConnection.apply_algebraMap δ' (e := 1) fun y ↦
      (h𝒪.derivation_apply' y).trans (one_mul _).symm
  obtain ⟨s, hs, -⟩ := g₀.existsUnique_extend (χ := ρ) (χ' := ρ.comp θ) (fun y ↦ rfl)
    ((Tκ.genericHom ψ').comp sκ.homOverlap h𝒪.apply_apply)
  have hΔδ (z : 𝒪) : Δ (IsScalarTower.toAlgHom k 𝒪 F z) = 1 * IsScalarTower.toAlgHom k 𝒪 F (δ z) :=
    (δ.fractionRing_algebraMap F z).trans (one_mul _).symm
  have h₀ : f₀.IsRestriction 1 D₀ DQ := AdjustedConnections.isRestriction_of_square u.homOverlap f₀
    g₀ q (fun x ↦ (DFunLike.congr_fun hf₀ x).symm) (map_one _) hΔδ hu.isRestriction d₀ dQ r₀ rQ
  have h : f.IsRestriction 1 D DQ := AdjustedConnections.isRestriction_of_square w.homOverlap f
    g q (fun x ↦ (DFunLike.congr_fun hf x).symm) (map_one _) hΔδ hw.isRestriction d dQ r rQ
  have h' : s.IsRestriction 1 D₀ D' := AdjustedConnections.isRestriction_of_square sκ.homOverlap s
    g₀ (Tκ.genericHom ψ') (fun x ↦ (DFunLike.congr_fun hs x).symm) (map_one _)
    (fun z ↦ (h𝒪.apply_derivation z).symm.trans (one_mul _).symm) hAκ.isRestriction d₀ d' r₀ r'
  have := isAlgClosed_residueField V K
  have hmem (a) : ∃ a', f.toAlgHom a' = f₀.toAlgHom a := by
    obtain h1 | ⟨N, hN0, hN⟩ := range_mapRows_eq_or_exists_nilpotent f₀ f s hH hb h𝒪.surjective
      h𝒪.exists_associated ⟨e₀, d₀⟩ ⟨e, d⟩ h₀ h ⟨e', d'⟩ h'
    · exact exists_apply_eq_of_mapRows f₀ f hH hb h1 (fun χ h2 ↦ Hom.range_mapRows_subset
        (g₀ := g₀) (g := g) (q := q) (DFunLike.congr_fun hf₀) (DFunLike.congr_fun hf)
        ⟨fun _ _ ↦ by simp [h2.comul_eq_tmul_self], fun i j ↦ by
          simp [h2.counit_eq_one, Subsingleton.elim i j]⟩ (hχ χ h2)) a
    · exact (hN0 (hAV sκ ⟨e', d'⟩ hAκ h𝒪.isFunctionField r' N hN)).elim
  obtain ⟨e, he⟩ := w.homOverlap.exists_factor_of_comp hφ (IsFractionRing.injective 𝒪 F)
    (fun x z hxz ↦ (h𝒪.exists_eq x z hxz).imp fun _ ↦ And.left) u.homOverlap f q
    (fun a ↦ ⟨g.toAlgHom a, DFunLike.congr_fun hf a⟩) fun a ↦
      (hmem (g₀.toAlgHom a)).imp fun _ h ↦ h.trans (DFunLike.congr_fun hf₀ a)
  exact Hom.exists_comp_maps_eq (IsFractionRing.injective V K) u w e he

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **Connections on very stable torsors are irreducible**, in genus at least two. -/
theorem IsVeryStable.isIrreducible {T₀ : TwoChartTorsor H C k} (hT₀ : T₀.IsVeryStable E hb)
    (hg : 2 ≤ finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)))
    (hE : E.IsDual) {R : Type u} [CommRing R] [Algebra k R] {TR : TwoChartTorsor H C R}
    (i : Hom (Algebra.ofId k R) T₀ TR) (A : TR.Connection E) : A.IsIrreducible hb := by
  intro _ _ _ _ _ _ _ _ _ _ _ s _ _ _ _ hD _ hψ h _ hN
  exact (hT₀ ((s.comp i).copy (AlgHom.ext fun _ ↦ by
    simp [Algebra.ofId_apply]))).eq_bot_of_connection hψ hg hE hD h fun v hv ↦
      ⟨(hN v hv).1, (hN v hv).2.1⟩

/-- **An isomorphism with a very stable torsor extends over a valuation ring** if the connection
does. -/
theorem exists_hom_of_carries {T₀ : TwoChartTorsor H C k} (hH : HopfAlgebra.IsReductive k H)
    (hg : 2 ≤ finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)))
    (hE : E.IsDual) (hT₀ : T₀.IsVeryStable E hb) (i : Hom (Algebra.ofId k V) T₀ TV)
    (u : Hom (IsScalarTower.toAlgHom k V K) TV TK) (w : Hom (IsScalarTower.toAlgHom k V K) T TK)
    (hχ : ∀ χ, IsGroupLikeElem k χ →
      Set.range (u.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)) ⊆
        Set.range (w.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)))
    {AV : TV.Connection E} {A : T.Connection E} {AK : TK.Connection E} (hu : u.Carries AV AK)
    (hw : w.Carries A AK) : ∃ h : Hom (AlgHom.id k V) TV T, (w.comp h).maps = u.maps :=
  exists_hom_of_isIrreducible hH (hT₀.isIrreducible hg hE i AV) u w hχ hu hw

end ClassicalLanglands.BunG.TwoChartTorsor
