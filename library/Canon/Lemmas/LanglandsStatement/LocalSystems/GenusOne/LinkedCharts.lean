/-
Bundles with connection whose bundles are linked, joined through the members of smooth charts.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.LinkedBundles
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.GroundField
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.OpenMembers

/-!
# Charts with connection join linked bundles

The stack of bundles is covered by smooth charts. Suppose that every torsor with connection can be
moved, by families over smooth domains, to a member of a smooth chart whose whole family carries a
connection. Two such charts whose members have linked bundles have a common member, so that the
bundles with connection over them lie in one component, since the connections on one torsor are
joined by lines.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.isJoined_of_torsor`: two connections on a
  torsor.
* `ClassicalLanglands.LocalSystemPoint.reflTransGen_isJoined_of_charts`: bundles with connection
  whose bundles are linked.
-/

noncomputable section

open TensorProduct Module CategoryTheory AlgebraicGeometry MonoidalCategory Opposite Polynomial
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (chartFamilies ChartFamily)

universe u

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} {E : C.CoordinateFields} {n : ℕ} {b : Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H} (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hb in
/-- **The connections on a torsor** are joined by a line. -/
theorem Connection.isJoined_of_torsor {T : TwoChartTorsor H C k} (D D' : T.Connection E) :
    D.IsJoined D' := by
  obtain ⟨S, ⟨φ⟩⟩ := T.exists_hom (Algebra.ofId k k[X])
  obtain ⟨DS, hDS⟩ := φ.exists_carries D
  obtain ⟨v, hv, h₀, h₁⟩ := D.exists_eq_add hb D'
  have hw : S.scaledCech (fun i l ↦ antipode k (d l i)) E.g (S.baseSMul _ X (φ.mapPair v)) = 0 := by
    refine (map_smul (S.scaledCech (fun i l ↦ antipode k (d l i)) E.g) (X : k[X]) _).trans ?_
    rw [Hom.scaledCech_mapPair, hv, map_zero, smul_zero]
  obtain ⟨D₁, e₀, e₁⟩ := DS.exists_add hb hw
  have key (c : k) : ∃ (h : Hom (aeval c : k[X] →ₐ[k] k) S T), h.Carries DS D ∧
      h.mapPair (S.baseSMul _ X (φ.mapPair v)) = T.baseSMul _ c v := by
    obtain ⟨h, hh⟩ := φ.exists_factor (χ := (aeval c : k[X] →ₐ[k] k)) (χ' := AlgHom.id k k)
      (Subsingleton.elim _ _) (Hom.id T)
    refine ⟨h, hDS.of_comp hh ⟨fun x ↦ by simp [Hom.hom₀, Hom.id],
      fun x ↦ by simp [Hom.hom₁, Hom.id]⟩, ?_⟩
    have e : h.mapPair (φ.mapPair v) = v := (Hom.mapPair_comp φ h v).symm.trans
      ((Hom.mapPair_congr hh v).trans (Prod.ext (Subtype.ext (funext fun i ↦ rfl))
        (Subtype.ext (funext fun i ↦ rfl))))
    rw [h.mapPair_baseSMul, aeval_X, e]
  obtain ⟨a₀, c₀, m₀⟩ := key 0
  obtain ⟨a₁, c₁, m₁⟩ := key 1
  have z₀ : T.baseSMul (fun i l ↦ antipode k (d l i)) (0 : k) v = 0 := by simp [baseSMul]
  have z₁ : T.baseSMul (fun i l ↦ antipode k (d l i)) (1 : k) v = v := by
    simp [baseSMul, ← Algebra.TensorProduct.one_def]
  refine ⟨k[X], inferInstance, inferInstance, inferInstance, ⟨inferInstance, inferInstance⟩, S, D₁,
    aeval 0, aeval 1, a₀, a₁, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [e₀, ← add_zero D.conn₀, ← map_zero (T.P₀.rowDerivation hb)]
    exact (a₀.hom₀.isRestriction_one_add_row_iff hb D.isConnection₀ c₀.isRestriction₀ _ _).2
      (congrArg Prod.fst (m₀.trans z₀))
  · rw [e₁, ← add_zero D.conn₁, ← map_zero (T.P₁.rowDerivation hb)]
    exact (a₀.hom₁.isRestriction_one_add_row_iff hb D.isConnection₁ c₀.isRestriction₁ _ _).2
      (congrArg Prod.snd (m₀.trans z₀))
  · rw [e₀, h₀]
    exact (a₁.hom₀.isRestriction_one_add_row_iff hb D.isConnection₀ c₁.isRestriction₀ _ _).2
      (congrArg Prod.fst (m₁.trans z₁))
  · rw [e₁, h₁]
    exact (a₁.hom₁.isRestriction_one_add_row_iff hb D.isConnection₁ c₁.isRestriction₁ _ _).2
      (congrArg Prod.snd (m₁.trans z₁))

end ClassicalLanglands.BunG.TwoChartTorsor

namespace ClassicalLanglands

namespace LocalSystemPoint

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Two bundles with connection over fields which are joined. -/
private abbrev Step (σ τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) : Prop :=
  IsField σ.toBunPoint.algebra ∧ IsField τ.toBunPoint.algebra ∧ σ.IsJoined τ

/-- Bundles with connection in one component have linked bundles. -/
private theorem isLinked_of_reflTransGen
    {σ τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (h : Relation.ReflTransGen Step σ τ) :
    IsLinked Bun.toBase (bunOfPoint σ.toBunPoint) (bunOfPoint τ.toBunPoint) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    have := h.2.1.nontrivial
    exact ih.trans h.2.2.isLinked

/-- If the bundles of two bundles with connection are linked, so are those of two others in their
components. -/
private theorem isLinked_of_isLinked
    {σ σ' τ τ' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (h : IsLinked Bun.toBase (bunOfPoint σ.toBunPoint) (bunOfPoint σ'.toBunPoint))
    (hσ : Relation.ReflTransGen Step σ τ) (hσ' : Relation.ReflTransGen Step σ' τ')
    (hn : Nontrivial σ.toBunPoint.algebra) :
    IsLinked Bun.toBase (bunOfPoint τ.toBunPoint) (bunOfPoint τ'.toBunPoint) := by
  have h₁ := (isLinked_of_reflTransGen hσ).symm
    (inferInstanceAs (Nonempty (PrimeSpectrum σ.toBunPoint.algebra)))
  exact (h₁.trans h).trans (isLinked_of_reflTransGen hσ')

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] {C : TwoChartCover X.hom}
  {E : C.toTwoChartCurve.CoordinateFields}

/-- The bundle with connection is joined by a chain to one given by a torsor on two charts. -/
private def Reaches (σ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    {T : TwoChartTorsor H C.toTwoChartCurve k} (D : T.Connection E) : Prop :=
  ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))) (c : P.ConnectionAlongFst),
    IsGivenBy ⟨⟨CommAlgCat.of k k, P⟩, c⟩ D ∧
      Relation.ReflTransGen Step σ ⟨⟨CommAlgCat.of k k, P⟩, c⟩

/-- The bundle with connection reaches every torsor joined to one that it reaches. -/
private theorem Reaches.of_isJoined (hE : E.IsDual)
    {σ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {T T' : TwoChartTorsor H C.toTwoChartCurve k} {D : T.Connection E} {D' : T'.Connection E}
    (h : σ.Reaches D) (hD : D.IsJoined D') : σ.Reaches D' := by
  obtain ⟨P, c, hP, hσ⟩ := h
  obtain ⟨P', c', hP'⟩ := exists_isGivenBy_of_connection hE D'
  exact ⟨P', c', hP', hσ.tail ⟨Field.toIsField k, Field.toIsField k, hP.isJoined hE hP' hD⟩⟩

/-- The bundle with connection reaches every torsor joined by a chain to one that it reaches. -/
private theorem Reaches.of_reflTransGen (hE : E.IsDual)
    {σ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {a b : Σ T : TwoChartTorsor H C.toTwoChartCurve k, T.Connection E}
    (h : Relation.ReflTransGen
      (fun a b : Σ T : TwoChartTorsor H C.toTwoChartCurve k, T.Connection E ↦ a.2.IsJoined b.2) a b)
    (ha : σ.Reaches a.2) : σ.Reaches b.2 := by
  induction h with
  | refl => exact ha
  | tail _ h ih => exact ih.of_isJoined hE h

/-- Bundles with connection that reach torsors which are joined are in one component. -/
private theorem Reaches.reflTransGen (hE : E.IsDual)
    {σ σ' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {T T' : TwoChartTorsor H C.toTwoChartCurve k} {D : T.Connection E} {D' : T'.Connection E}
    (h : σ.Reaches D) (h' : σ'.Reaches D') (hD : D.IsJoined D') :
    Relation.ReflTransGen Step σ σ' := by
  obtain ⟨P, c, hP, hσ⟩ := h
  obtain ⟨P', c', hP', hσ'⟩ := h'
  have : Std.Symm (α := LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) Step :=
    ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  exact (hσ.tail ⟨Field.toIsField k, Field.toIsField k, hP.isJoined hE hP' hD⟩).trans
    (Relation.ReflTransGen.stdSymm.symm _ _ hσ')

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- A smooth chart of the stack of bundles near a member of a family that lifts along thickenings:
its members are members of the family. -/
private theorem exists_chart (hH : HopfAlgebra.IsReductive k H)
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))} {c : P.ConnectionAlongFst}
    {T₁ : TwoChartTorsor H C.toTwoChartCurve k} {D₁ : T₁.Connection E}
    (hP : IsGivenBy ⟨⟨CommAlgCat.of k k, P⟩, c⟩ D₁) {S : Type u} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] {F : TwoChartTorsor H C.toTwoChartCurve S}
    (hF : (chartFamilies H C.toTwoChartCurve).HasInfinitesimalLifting
      (⟨.of k S, F⟩ : ChartFamily H C.toTwoChartCurve)) {z : S →ₐ[k] k}
    (h : TwoChartTorsor.Hom z F T₁) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (T : TwoChartTorsor H C.toTwoChartCurve R) (M : Model T) (s : R), s ≠ 0 ∧
      Bun.toBase.IsSchematicAt @Smooth M.obj ∧
      Nonempty (bunOfPoint (⟨CommAlgCat.of k k, P⟩ : BunPoint X _) ⟶ M.obj) ∧
      ∀ {y : R →ₐ[k] k} {T₂ : TwoChartTorsor H C.toTwoChartCurve k}, y s ≠ 0 →
        TwoChartTorsor.Hom y T T₂ → ∃ w : S →ₐ[k] k, Nonempty (TwoChartTorsor.Hom w F T₂) := by
  let N := HopfAlgebra.adjointComodule k H
  have hb := FDComod.coact_basis N (Module.finBasis k N)
  obtain ⟨q₀, q₁, hQ, -, -⟩ := hP
  obtain ⟨R, _, _, _, _, T, f, φ, ⟨M, hM⟩, -⟩ :=
    exists_domain_chart hH hb ⟨⟨CommAlgCat.of k k, P⟩, c⟩ (Field.toIsField k) hQ
  obtain ⟨s, hs, hF⟩ := TwoChartTorsor.exists_forall_hom_of_hasInfinitesimalLifting hF φ h
  exact ⟨R, _, ‹_›, _, ‹_›, T, M, s, fun e ↦ hs (by rw [e, map_zero]), hM,
    ⟨M.map (⟨_, q₀, q₁, hQ⟩ : Model T₁) φ⟩, hF⟩

/-- Two families that lift along thickenings have a common member if their members have linked
bundles. -/
private theorem exists_common_member_of_charts (hH : HopfAlgebra.IsReductive k H)
    {P P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))} {c : P.ConnectionAlongFst}
    {c' : P'.ConnectionAlongFst} {T₁ T₁' : TwoChartTorsor H C.toTwoChartCurve k}
    {D₁ : T₁.Connection E} {D₁' : T₁'.Connection E}
    (hP : IsGivenBy ⟨⟨CommAlgCat.of k k, P⟩, c⟩ D₁)
    (hP' : IsGivenBy ⟨⟨CommAlgCat.of k k, P'⟩, c'⟩ D₁') {S S' : Type u} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] {F : TwoChartTorsor H C.toTwoChartCurve S} [CommRing S'] [Algebra k S']
    [Algebra.FiniteType k S'] {F' : TwoChartTorsor H C.toTwoChartCurve S'}
    (hF : (chartFamilies H C.toTwoChartCurve).HasInfinitesimalLifting
      (⟨.of k S, F⟩ : ChartFamily H C.toTwoChartCurve))
    (hF' : (chartFamilies H C.toTwoChartCurve).HasInfinitesimalLifting
      (⟨.of k S', F'⟩ : ChartFamily H C.toTwoChartCurve)) {z : S →ₐ[k] k}
    {z' : S' →ₐ[k] k} (h : TwoChartTorsor.Hom z F T₁) (h' : TwoChartTorsor.Hom z' F' T₁')
    (hL : IsLinked Bun.toBase (bunOfPoint (⟨CommAlgCat.of k k, P⟩ : BunPoint X _))
      (bunOfPoint (⟨CommAlgCat.of k k, P'⟩ : BunPoint X _))) :
    ∃ (T₂ : TwoChartTorsor H C.toTwoChartCurve k) (w : S →ₐ[k] k) (w' : S' →ₐ[k] k),
      Nonempty (TwoChartTorsor.Hom w F T₂) ∧ Nonempty (TwoChartTorsor.Hom w' F' T₂) := by
  obtain ⟨R, _, _, _, _, T, M, s, hs, hM, ⟨m⟩, hT⟩ := exists_chart hH hP hF h
  obtain ⟨R', _, _, _, _, T', M', s', hs', hM', ⟨m'⟩, hT'⟩ := exists_chart hH hP' hF' h'
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have hp : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsStackInGroupoids _ :=
    isStackInGroupoids_spec
  have := hp.toIsFiberedInGroupoids
  have : Nonempty (Bun.toBase.obj (bunOfPoint (⟨CommAlgCat.of k k, P⟩ : BunPoint X _))).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum k))
  have : PreirreducibleSpace (Bun.toBase.obj M.obj).left :=
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum R))
  obtain ⟨a, ha, ⟨u⟩, ⟨u'⟩⟩ := exists_common_member_of_isLinked
    (fun (b : Bun X _) (hb : Nonempty b.base.left) ↦ exists_irreducible_bundleChart hH b)
    hM hM' hL m m'
  have : Nonempty a.base.left := ha
  obtain ⟨T₂, y, y', hy, hy', ⟨ψ⟩, ⟨ψ'⟩⟩ := exists_common_torsor hM hM' u u' hs hs'
  obtain ⟨w, hw⟩ := hT hy ψ
  obtain ⟨w', hw'⟩ := hT' hy' ψ'
  exact ⟨T₂, w, w', hw, hw'⟩

/-- **Charts with connection join linked bundles.** If every torsor with connection is joined to a
member of a family with connection that lifts along thickenings, then bundles with connection whose
bundles are linked are in one component. -/
theorem reflTransGen_isJoined_of_charts (hH : HopfAlgebra.IsReductive k H) (hE : E.IsDual)
    (hJ : ∀ {T : TwoChartTorsor H C.toTwoChartCurve k} (D : T.Connection E),
      ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
        (F : TwoChartTorsor H C.toTwoChartCurve S) (DF : F.Connection E) (z : S →ₐ[k] k)
        (T' : TwoChartTorsor H C.toTwoChartCurve k) (h : TwoChartTorsor.Hom z F T')
        (D' : T'.Connection E),
        (chartFamilies H C.toTwoChartCurve).HasInfinitesimalLifting
          (⟨.of k S, F⟩ : ChartFamily H C.toTwoChartCurve) ∧ h.Carries DF D' ∧
        Relation.ReflTransGen
          (fun a b : Σ T : TwoChartTorsor H C.toTwoChartCurve k, T.Connection E ↦
            a.2.IsJoined b.2) ⟨T, D⟩ ⟨T', D'⟩)
    (σ σ' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {F F' : Type u} [Field F]
    [IsAlgClosed F] (e : σ.toBunPoint.algebra ≃+* F) [Field F'] [IsAlgClosed F']
    (e' : σ'.toBunPoint.algebra ≃+* F')
    (h : IsLinked Bun.toBase (bunOfPoint σ.toBunPoint) (bunOfPoint σ'.toBunPoint)) :
    Relation.ReflTransGen (fun a b : LocalSystemPoint X _ ↦ IsField a.toBunPoint.algebra ∧
      IsField b.toBunPoint.algebra ∧ a.IsJoined b) σ σ' := by
  obtain ⟨P₀, c₀, T₀, D₀, hP₀, hσ₀⟩ := σ.exists_isJoined_isGivenBy hH hE e
  obtain ⟨P₀', c₀', T₀', D₀', hP₀', hσ₀'⟩ := σ'.exists_isJoined_isGivenBy hH hE e'
  have r₀ : σ.Reaches D₀ := ⟨P₀, c₀, hP₀,
    .single ⟨e.toMulEquiv.isField (Field.toIsField _), Field.toIsField k, hσ₀⟩⟩
  have r₀' : σ'.Reaches D₀' := ⟨P₀', c₀', hP₀',
    .single ⟨e'.toMulEquiv.isField (Field.toIsField _), Field.toIsField k, hσ₀'⟩⟩
  obtain ⟨S, _, _, _, _, F, DF, z, T₁, h₁, D₁, hF, hD₁, hch⟩ := hJ D₀
  obtain ⟨S', _, _, _, _, F', DF', z', T₁', h₁', D₁', hF', hD₁', hch'⟩ := hJ D₀'
  have r₁ : σ.Reaches D₁ := .of_reflTransGen hE hch r₀
  have r₁' : σ'.Reaches D₁' := .of_reflTransGen hE hch' r₀'
  obtain ⟨P, c, hP, hσ⟩ := id r₁
  obtain ⟨P', c', hP', hσ'⟩ := id r₁'
  have hL := isLinked_of_isLinked h hσ hσ' e.toEquiv.nontrivial
  obtain ⟨T₂, w, w', ⟨g⟩, ⟨g'⟩⟩ := exists_common_member_of_charts hH hP hP' hF hF' h₁ h₁' hL
  obtain ⟨D₂, hD₂⟩ := g.exists_carries DF
  obtain ⟨D₂', hD₂'⟩ := g'.exists_carries DF'
  let N := HopfAlgebra.adjointComodule k H
  exact Reaches.reflTransGen hE
    (r₁.of_isJoined hE ⟨S, _, ‹_›, _, ‹_›, F, DF, z, w, h₁, g, hD₁, hD₂⟩)
    (r₁'.of_isJoined hE ⟨S', _, ‹_›, _, ‹_›, F', DF', z', w', h₁', g', hD₁', hD₂'⟩)
    (TwoChartTorsor.Connection.isJoined_of_torsor (FDComod.coact_basis N (Module.finBasis k N))
      D₂ D₂')

end LocalSystemPoint

end ClassicalLanglands
