import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.Cover
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Displacement
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Residue

/-!
# Families of bundles with connection on two charts

A bundle with connection on a curve over an algebra `R` is a family over `R` of torsors on two
charts with equivariant derivations over the fields dual to coordinates of the charts. A map of
families that carries the derivations is a map of bundles with connection.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.Connection`: connections on a family.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.Carries`: maps that carry one connection to another.
* `ClassicalLanglands.LocalSystemPoint.IsGivenBy`: the family of a bundle with connection.

## Main results

* `ClassicalLanglands.Picard.exists_isDual`: charts with coordinates.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_carries`: base change of connections.
* `ClassicalLanglands.LocalSystemPoint.exists_isGivenBy`,
  `ClassicalLanglands.LocalSystemPoint.exists_isGivenBy_of_connection`: both directions.
* `ClassicalLanglands.LocalSystemPoint.IsGivenBy.exists_hom`: maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite Polynomial
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)
open AlgebraicGeometry.SchemeTorsor (AffineRestriction MapOver ConnectionAlongFst pointAlong)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open HopfAlgebra (AffineTorsor)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open SatakeTheory.CoarseFunctor.Krichever (restriction₀ restriction₁)
open scoped TensorProduct

/-- A smooth projective curve has two charts with fields dual to coordinates. -/
theorem ClassicalLanglands.Picard.exists_isDual {k : Type u} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    ∃ (C : TwoChartCover X.hom) (F : C.toTwoChartCurve.CoordinateFields), F.IsDual := by
  obtain ⟨C, ⟨-, φ₀, h₀⟩, ⟨-, φ₁, h₁⟩, -⟩ := LanglandsStatement.exists_coordinateChartCover (X := X)
  obtain ⟨F, hF₀, hF₁⟩ := C.toTwoChartCurve.exists_coordinateFields φ₀ φ₁ h₀ h₁
  exact ⟨C, F, ⟨φ₀, h₀, hF₀⟩, ⟨φ₁, h₁, hF₁⟩⟩

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k}

/-- A connection on a family of torsors on two charts: equivariant derivations over the fields of
the charts with one restriction to the overlap. -/
structure Connection (F : C.CoordinateFields) (T : TwoChartTorsor H C R) where
  /-- The derivation on the first chart. -/
  conn₀ : Derivation k T.P₀.A T.P₀.A
  /-- The derivation on the second chart. -/
  conn₁ : Derivation k T.P₁.A T.P₁.A
  /-- The derivation on the overlap. -/
  conn : Derivation k T.P.A T.P.A
  isConnection₀ : T.P₀.IsConnectionOver (baseDerivation R F.D₀) conn₀
  isConnection₁ : T.P₁.IsConnectionOver (baseDerivation R F.D₁) conn₁
  isConnection : T.P.IsConnectionOver (baseDerivation R F.D) conn
  isRestriction₀ : T.ι₀.IsRestriction ((1 : R) ⊗ₜ[k] (F.g : C.A)) conn₀ conn
  isRestriction₁ : T.ι₁.IsRestriction 1 conn₁ conn

variable {F : C.CoordinateFields} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- A map of families carries one connection to another. -/
structure Hom.Carries {f : R →ₐ[k] R'} (h : Hom f T T') (D : T.Connection F)
    (D' : T'.Connection F) : Prop where
  isRestriction₀ : h.hom₀.IsRestriction 1 D.conn₀ D'.conn₀
  isRestriction₁ : h.hom₁.IsRestriction 1 D.conn₁ D'.conn₁

/-- **Connections are carried along maps of families.** -/
theorem Hom.exists_carries {f : R →ₐ[k] R'} (h : Hom f T T') (D : T.Connection F) :
    ∃ D' : T'.Connection F, h.Carries D D' := by
  obtain ⟨δ₀, e₀, d₀, f₀⟩ := h.hom₀.exists_derivation D.conn₀ D.isConnection₀.isEquivariant
    D.isConnection₀.apply_algebraMap (baseDerivation R' F.D₀)
    (AdjustedConnections.baseDerivation_map F.D₀ _)
  obtain ⟨δ₁, e₁, d₁, f₁⟩ := h.hom₁.exists_derivation D.conn₁ D.isConnection₁.isEquivariant
    D.isConnection₁.apply_algebraMap (baseDerivation R' F.D₁)
    (AdjustedConnections.baseDerivation_map F.D₁ _)
  obtain ⟨δ, e, d, f⟩ := h.homOverlap.exists_derivation D.conn D.isConnection.isEquivariant
    D.isConnection.apply_algebraMap (baseDerivation R' F.D)
    (AdjustedConnections.baseDerivation_map F.D _)
  exact ⟨⟨δ₀, δ₁, δ, ⟨e₀, d₀⟩, ⟨e₁, d₁⟩, ⟨e, d⟩,
    AdjustedConnections.isRestriction_of_square T.ι₀ T'.ι₀ h.hom₀ h.homOverlap
      (fun x ↦ DFunLike.congr_fun h.comm₀ x) (by simp) (F.baseDerivation_res₀ R')
      D.isRestriction₀ d₀ d f₀ f,
    AdjustedConnections.isRestriction_of_square T.ι₁ T'.ι₁ h.hom₁ h.homOverlap
      (fun x ↦ DFunLike.congr_fun h.comm₁ x) (map_one _) (F.baseDerivation_res₁ R')
      D.isRestriction₁ d₁ d f₁ f⟩, f₀, f₁⟩

/-- A map of families carries one connection to another if it does so after a map to its source. -/
theorem Hom.Carries.of_comp {R'' : Type u} [CommRing R''] [Algebra k R'']
    {T'' : TwoChartTorsor H C R''} {f : R →ₐ[k] R'} {g : R' →ₐ[k] R''} {χ : R →ₐ[k] R''}
    {h : Hom f T T'} {h' : Hom g T' T''} {h'' : Hom χ T T''} (e : (h'.comp h).maps = h''.maps)
    {D : T.Connection F} {D' : T'.Connection F} {D'' : T''.Connection F} (hD : h.Carries D D')
    (hD' : h''.Carries D D'') : h'.Carries D' D'' where
  isRestriction₀ := AdjustedConnections.isRestriction_of_square h''.hom₀ h'.hom₀ h.hom₀
    (Hom.id T'').hom₀ (fun x ↦ (DFunLike.congr_fun (congrArg Prod.fst e) x).symm) (map_one _)
    (AdjustedConnections.baseDerivation_map _ _) hD'.isRestriction₀
    D'.isConnection₀.apply_algebraMap D''.isConnection₀.apply_algebraMap hD.isRestriction₀
    fun a ↦ by simp [Hom.hom₀, Hom.id]
  isRestriction₁ := AdjustedConnections.isRestriction_of_square h''.hom₁ h'.hom₁ h.hom₁
    (Hom.id T'').hom₁ (fun x ↦ (DFunLike.congr_fun (congrArg (·.2.1) e) x).symm) (map_one _)
    (AdjustedConnections.baseDerivation_map _ _) hD'.isRestriction₁
    D'.isConnection₁.apply_algebraMap D''.isConnection₁.apply_algebraMap hD.isRestriction₁
    fun a ↦ by simp [Hom.hom₁, Hom.id]

end ClassicalLanglands.BunG.TwoChartTorsor

namespace ClassicalLanglands.LocalSystemPoint

open BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {F : C.toTwoChartCurve.CoordinateFields}

/-- The point of the restriction to the first chart. -/
theorem restriction₀_point {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T) : (restriction₀ M).point = M.q₀ :=
  SatakeTheory.CoarseFunctor.Krichever.restrictionOfMapOver_point T.P₀ _

/-- The point of the restriction to the second chart. -/
theorem restriction₁_point {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T) : (restriction₁ M).point = M.q₁ :=
  SatakeTheory.CoarseFunctor.Krichever.restrictionOfMapOver_point T.P₁ _

/-- The bundle with connection is given on two charts by a family with connection. -/
def IsGivenBy (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    {T : TwoChartTorsor H C.toTwoChartCurve A.toBunPoint.algebra} (D : T.Connection F) : Prop :=
  ∃ q₀ q₁, ∃ h : IsRealisation A.toBunPoint.torsor T q₀ q₁,
    A.connection.HasDerivation (restriction₀ ⟨_, q₀, q₁, h⟩) D.conn₀ ∧
      A.connection.HasDerivation (restriction₁ ⟨_, q₀, q₁, h⟩) D.conn₁

/-- **Families with connection on two charts are bundles with connection.** -/
theorem exists_isGivenBy_of_connection (hF : F.IsDual) {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C.toTwoChartCurve R} (D : T.Connection F) :
    ∃ (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))))
      (c : E.ConnectionAlongFst), IsGivenBy ⟨⟨CommAlgCat.of k R, E⟩, c⟩ D := by
  obtain ⟨M⟩ := nonempty_model T
  obtain ⟨φ₀, hφ₀, e₀⟩ := hF.exists₀
  obtain ⟨φ₁, hφ₁, e₁⟩ := hF.exists₁
  obtain ⟨c, hc⟩ := SatakeTheory.CoarseFunctor.Krichever.exists_connection_of_model M hφ₀ hφ₁ e₀ e₁
    D.isConnection₀ D.isConnection₁ D.isRestriction₀ D.isRestriction₁
  exact ⟨M.E, c, M.q₀, M.q₁, M.isRealisation, hc⟩

variable {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom] in
/-- The derivations of one connection over two charts, one inside the other, restrict to each
other. -/
theorem isRestriction_of_hasDerivation [IsSeparated X.hom] {R B B' : Type u} [CommRing R]
    [Algebra k R] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {c : P.ConnectionAlongFst}
    {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X} {j' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ X}
    {r : AffineRestriction P (prodChart j R)} {r' : AffineRestriction P (prodChart j' R)}
    {ψ : R ⊗[k] B →ₐ[k] R ⊗[k] B'} {φ : AffineTorsor.Hom ψ r.torsor r'.torsor}
    (hφ : algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point) {D : Derivation k B B}
    {D' : Derivation k B' B'} {e : R ⊗[k] B'}
    (he : ∀ b, baseDerivation R D' (ψ b) = e * ψ (baseDerivation R D b))
    {δ : Derivation k r.torsor.A r.torsor.A} {δ' : Derivation k r'.torsor.A r'.torsor.A}
    (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ)
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation R D') δ')
    (h : c.HasDerivation r δ) (h' : c.HasDerivation r' δ') : φ.IsRestriction e δ δ' := fun a =>
  SchemeTorsor.ConnectionAlongFst.HasDerivation.map_eq (MapOver.idMap P rfl)
    (g := 𝟙 _) (w₂ := by simp) (w₁ := by simp)
    (MapOver.commutes_idMap P rfl rfl _ _ c.iso) φ.toAlgHom
    (by rw [hφ, MapOver.idMap_hom, Category.comp_id]) ψ φ.map_algebraMap hδ.apply_algebraMap
    (fun s => by simp) hδ'.apply_algebraMap e he h h' a

/-- **Bundles with connection are families with connection on two charts.** -/
theorem exists_isGivenBy (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    ∃ (T : TwoChartTorsor H C.toTwoChartCurve A.toBunPoint.algebra) (D : T.Connection F),
      A.IsGivenBy D := by
  obtain ⟨T, q₀, q₁, hreal⟩ := exists_isRealisation_family C A.toBunPoint.torsor
  let M : Model T := ⟨_, q₀, q₁, hreal⟩
  let R := A.toBunPoint.algebra
  have e : algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫ C.chart₀ R =
      prodChart (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) R := by
    rw [show (C.toTwoChartCurve.res₀ R).restrictScalars k =
      Algebra.TensorProduct.map (AlgHom.id k R) C.toTwoChartCurve.i₀ from
        Algebra.TensorProduct.ext' fun _ _ ↦ rfl]
    exact (algHomEquivSpec_map_prodChart _ rfl).trans (by
      rw [algHomEquivSpec_id, MonoidalCategory.whiskerLeft_id, Category.comp_id])
  have hb := T.ι₀.isBaseChange.comp M.isRealisation.isBaseChange₀
  rw [e] at hb
  let r := SatakeTheory.CoarseFunctor.Krichever.restrictionOfMapOver T.P ⟨_, hb.isPullback, hb.act⟩
  have hr : r.point = T.ι₀.specMap ≫ M.q₀ :=
    SatakeTheory.CoarseFunctor.Krichever.restrictionOfMapOver_point T.P _
  obtain ⟨δ₀, ⟨a₀, b₀, c₀⟩, -⟩ := A.connection.existsUnique_chartDerivation (r := restriction₀ M)
    (d := baseDerivation R F.D₀) fun s => by simp
  obtain ⟨δ₁, ⟨a₁, b₁, c₁⟩, -⟩ := A.connection.existsUnique_chartDerivation (r := restriction₁ M)
    (d := baseDerivation R F.D₁) fun s => by simp
  obtain ⟨δ, ⟨a, b, c⟩, -⟩ := A.connection.existsUnique_chartDerivation (r := r)
    (d := baseDerivation R F.D) fun s => by simp
  refine ⟨T, ⟨δ₀, δ₁, δ, ⟨a₀, b₀⟩, ⟨a₁, b₁⟩, ⟨a, b⟩, ?_, ?_⟩, q₀, q₁, hreal, c₀, c₁⟩
  · refine isRestriction_of_hasDerivation (r := restriction₀ M) (r' := r) (φ := T.ι₀) ?_
      (F.baseDerivation_res₀ R) ⟨a₀, b₀⟩ ⟨a, b⟩ c₀ c
    exact (congrArg (_ ≫ ·) (restriction₀_point M)).trans hr.symm
  · refine isRestriction_of_hasDerivation (r := restriction₁ M) (r' := r) (φ := T.ι₁) ?_
      (F.baseDerivation_res₁ R) ⟨a₁, b₁⟩ ⟨a, b⟩ c₁ c
    exact (congrArg (_ ≫ ·) (restriction₁_point M)).trans
      (M.isRealisation.comm.symm.trans hr.symm)

/-- Maps of bundles given on the charts by a map of families that carries the connections commute
with the connections. -/
theorem commutes_of_carries (hF : F.IsDual) {R R' : Type u} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] {T : TwoChartTorsor H C.toTwoChartCurve R}
    {T' : TwoChartTorsor H C.toTwoChartCurve R'} {D : T.Connection F} {D' : T'.Connection F}
    {M : Model T} {M' : Model T'} {c : M.E.ConnectionAlongFst} {c' : M'.E.ConnectionAlongFst}
    (h₀ : c.HasDerivation (restriction₀ M) D.conn₀) (h₁ : c.HasDerivation (restriction₁ M) D.conn₁)
    (h₀' : c'.HasDerivation (restriction₀ M') D'.conn₀)
    (h₁' : c'.HasDerivation (restriction₁ M') D'.conn₁)
    {f : X ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (m : MapOver f M'.E M.E) {g : firstOver X ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (w₂ : g ≫ firstSnd X ▷ _ = firstSnd X ▷ _ ≫ f) (w₁ : g ≫ firstFst X ▷ _ = firstFst X ▷ _ ≫ f)
    {φ : R →ₐ[k] R'} {h : TwoChartTorsor.Hom φ T T'} (hm₀ : h.hom₀.specMap ≫ M.q₀ = M'.q₀ ≫ m.hom)
    (hm₁ : h.hom₁.specMap ≫ M.q₁ = M'.q₁ ≫ m.hom) (hh : h.Carries D D') :
    m.Commutes g w₂ w₁ c'.iso c.iso := by
  obtain ⟨φ₀, hφ₀, e₀⟩ := hF.exists₀
  obtain ⟨φ₁, hφ₁, e₁⟩ := hF.exists₁
  let _ : Algebra k[X] C.toTwoChartCurve.A₀ := φ₀.toRingHom.toAlgebra
  let _ : Algebra k[X] C.toTwoChartCurve.A₁ := φ₁.toRingHom.toAlgebra
  have : IsScalarTower k k[X] C.toTwoChartCurve.A₀ := .of_algebraMap_eq' φ₀.comp_algebraMap.symm
  have : IsScalarTower k k[X] C.toTwoChartCurve.A₁ := .of_algebraMap_eq' φ₁.comp_algebraMap.symm
  have : Algebra.Etale k[X] C.toTwoChartCurve.A₀ := hφ₀
  have : Algebra.Etale k[X] C.toTwoChartCurve.A₁ := hφ₁
  refine LanglandsSpectral.commutes_of_isOpenPair C.isOpenPair_ι e₀ e₁ (r₀ := restriction₀ M)
    (r₁ := restriction₁ M) (r₀' := restriction₀ M') (r₁' := restriction₁ M') D'.isConnection₀
    D'.isConnection₁ h₀ h₁ h₀' h₁' m w₂ w₁ (φ₀ := h.hom₀) (φ₁ := h.hom₁) ?_ ?_
    hh.isRestriction₀ hh.isRestriction₁
  · exact (congrArg (_ ≫ ·) (restriction₀_point M)).trans
      (hm₀.trans (congrArg (· ≫ _) (restriction₀_point M').symm))
  · exact (congrArg (_ ≫ ·) (restriction₁_point M)).trans
      (hm₁.trans (congrArg (· ≫ _) (restriction₁_point M').symm))

/-- **Maps of families that carry the connections are maps of bundles with connection.** -/
theorem IsGivenBy.exists_hom (hF : F.IsDual)
    {T : TwoChartTorsor H C.toTwoChartCurve A.toBunPoint.algebra} {D : T.Connection F}
    {T' : TwoChartTorsor H C.toTwoChartCurve A'.toBunPoint.algebra} {D' : T'.Connection F}
    (hA : A.IsGivenBy D) (hA' : A'.IsGivenBy D')
    {f : A.toBunPoint.algebra →ₐ[k] A'.toBunPoint.algebra} {h : TwoChartTorsor.Hom f T T'}
    (hh : h.Carries D D') : ∃ m : A ⟶ A', m.toBunHom.map.hom = f := by
  obtain ⟨q₀, q₁, hM, hD₀, hD₁⟩ := hA
  obtain ⟨q₀', q₁', hM', hD₀', hD₁'⟩ := hA'
  let M : Model T := ⟨_, q₀, q₁, hM⟩
  let M' : Model T' := ⟨_, q₀', q₁', hM'⟩
  obtain ⟨hb, hm₀, hm₁⟩ := M.map_spec M' h
  have hf : algHomEquivSpec f = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op :=
    Over.OverMorphism.ext rfl
  rw [hf] at hb
  let m : MapOver (X ◁ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op)
      A'.toBunPoint.torsor A.toBunPoint.torsor := ⟨_, hb.isPullback, hb.act⟩
  exact ⟨⟨{ map := CommAlgCat.ofHom f, torsor := m }, commutes_of_carries hF (M := M) (M' := M')
    hD₀ hD₁ hD₀' hD₁' m _ _ hm₀.symm hm₁.symm hh⟩, rfl⟩

end ClassicalLanglands.LocalSystemPoint
