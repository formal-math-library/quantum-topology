/-
Bundles with connection joined by families.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.SmoothStack
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.PointLifting
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.DomainChart
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.SimpleFamily
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.SmoothFamily

/-!
# Bundles with connection in one component

Two bundles with connection on a curve are joined by families of bundles with connection over smooth
domains if their bundles are linked by families of bundles over irreducible bases. On the way the
bundle with connection is moved to one whose bundle has no infinitesimal automorphisms but the
central ones; near such a bundle all bundles have connections, and these lie in smooth families.

## Main definitions

* `ClassicalLanglands.LocalSystemPoint.IsJoined`: two members of one family over a smooth domain.

## Main results

* `ClassicalLanglands.LocalSystemPoint.exists_simple_member`: the move to a simple bundle.
* `ClassicalLanglands.LocalSystemPoint.exists_isJoined_of_isLinked`: **linked bundles give joined
  bundles with connection**.
-/

noncomputable section

open TensorProduct Module CategoryTheory AlgebraicGeometry TrivSqZeroExt MonoidalCategory Opposite
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

universe u

namespace ClassicalLanglands

attribute [local instance] AffineTorsor.rowsModule

/-- Two torsors with connection are members of one family with connection over a smooth domain. -/
def BunG.TwoChartTorsor.Connection.IsJoined {k H K K' : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing K] [Algebra k K] [CommRing K'] [Algebra k K'] {C : TwoChartCurve k}
    {E : C.CoordinateFields} {T₀ : TwoChartTorsor H C K} {T₁ : TwoChartTorsor H C K'}
    (D₀ : T₀.Connection E) (D₁ : T₁.Connection E) : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
    (T : TwoChartTorsor H C S) (D : T.Connection E) (x : S →ₐ[k] K) (y : S →ₐ[k] K')
    (h₀ : TwoChartTorsor.Hom x T T₀) (h₁ : TwoChartTorsor.Hom y T T₁),
    h₀.Carries D D₀ ∧ h₁.Carries D D₁

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

namespace LocalSystemPoint

/-- Two bundles with connection are members of one family with connection over a smooth domain. -/
def IsJoined (σ τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) : Prop :=
  ∃ U : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
    IsDomain U.toBunPoint.algebra ∧ Algebra.Smooth k U.toBunPoint.algebra ∧
      Nonempty (U ⟶ σ) ∧ Nonempty (U ⟶ τ)

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] in
theorem IsJoined.symm {σ τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (h : σ.IsJoined τ) : τ.IsJoined σ := by
  obtain ⟨U, hU, hU', h₀, h₁⟩ := h
  exact ⟨U, hU, hU', h₁, h₀⟩

variable {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}

theorem IsGivenBy.isJoined (hE : E.IsDual)
    {σ τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {T : TwoChartTorsor H C.toTwoChartCurve σ.toBunPoint.algebra} {A : T.Connection E}
    {T' : TwoChartTorsor H C.toTwoChartCurve τ.toBunPoint.algebra} {A' : T'.Connection E}
    (hσ : σ.IsGivenBy A) (hτ : τ.IsGivenBy A') (h : A.IsJoined A') : σ.IsJoined τ := by
  obtain ⟨S, _, hS, _, hS', TS, AS, x, y, h₀, h₁, e₀, e₁⟩ := h
  obtain ⟨P, c, hU⟩ := exists_isGivenBy_of_connection hE AS
  obtain ⟨m₀, -⟩ := hU.exists_hom hE hσ e₀
  obtain ⟨m₁, -⟩ := hU.exists_hom hE hτ e₁
  exact ⟨_, hS, hS', ⟨m₀⟩, ⟨m₁⟩⟩

variable {n : ℕ} {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)} [CharZero k]
  [ConnectedSpace (PrimeSpectrum H)]

/-- A bundle with connection is joined to one with a simple bundle in a smooth chart through it. -/
theorem exists_simple_member (hH : HopfAlgebra.IsReductive k H)
    (hg : 2 ≤ finrank k (C.toTwoChartCurve.A ⧸
      (LinearMap.range C.toTwoChartCurve.i₀.toLinearMap ⊔
        LinearMap.range C.toTwoChartCurve.i₁.toLinearMap))) (hE : E.IsDual)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (σ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {F : Type u} [Field F]
    [IsAlgClosed F] (e : σ.toBunPoint.algebra ≃+* F) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (T : TwoChartTorsor H C.toTwoChartCurve R) (M : Model T) (z : R →ₐ[k] k)
      (T₀ : TwoChartTorsor H C.toTwoChartCurve k) (_ : TwoChartTorsor.Hom z T T₀)
      (A₀ : T₀.Connection E) (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))) (c : P.ConnectionAlongFst),
      Bun.toBase.IsSchematicAt @Smooth M.obj ∧
      Nonempty ((⟨(Spec (.of σ.toBunPoint.algebra)).asOver (Spec (.of k)),
          σ.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M.obj) ∧
      IsGivenBy ⟨⟨CommAlgCat.of k k, P⟩, c⟩ A₀ ∧ σ.IsJoined ⟨⟨CommAlgCat.of k k, P⟩, c⟩ ∧
        finrank k (LinearMap.ker (T₀.cechBase (fun i l ↦ antipode k (d l i)) 0)) ≤
          finrank k (LieAlgebra.center k (PointDerivation k H)) := by
  have hσ : IsField σ.toBunPoint.algebra := e.toMulEquiv.isField (Field.toIsField F)
  obtain ⟨Q, A, hA⟩ := σ.exists_isGivenBy (C := C) (F := E)
  obtain ⟨p₀, p₁, hQ, -, -⟩ := id hA
  obtain ⟨R, _, _, _, _, T, f, φ, ⟨M, hM⟩, hT⟩ := σ.exists_domain_chart hH hb hσ hQ
  obtain ⟨ρ, hρ⟩ := TwoChartCurve.CoordinateFields.exists_isResidue hE
  let := hσ.toField
  have : IsAlgClosed σ.toBunPoint.algebra := .of_ringEquiv F _ e.symm
  obtain ⟨S, _, _, _, _, TS, AS, x, hx, y, T₀, A₀, hy, hAS, hA₀, ⟨z, ⟨hz⟩⟩, hfin⟩ :=
    TwoChartTorsor.exists_smooth_family_of_connection hH hg hb hT hE hρ φ A
  obtain ⟨P, c, hτ⟩ := exists_isGivenBy_of_connection hE A₀
  exact ⟨R, _, ‹_›, _, ‹_›, T, M, z, T₀, hz, A₀, P, c, hM, ⟨M.map (⟨_, p₀, p₁, hQ⟩ : Model Q) φ⟩,
    hτ, hA.isJoined hE hτ ⟨S, _, ‹_›, _, ‹_›, TS, AS, x, y, hx, hy, hAS, hA₀⟩, hfin.le⟩

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Two smooth charts of the stack of bundles over domains that meet have a common member over the
ground field at which given functions do not vanish. -/
theorem exists_common_torsor {R R' : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing R'] [IsDomain R'] [Algebra k R'] [Algebra.FiniteType k R']
    {T : TwoChartTorsor H C.toTwoChartCurve R} {T' : TwoChartTorsor H C.toTwoChartCurve R'}
    {M : Model T} {M' : Model T'} (hM : Bun.toBase.IsSchematicAt @Smooth M.obj)
    (hM' : Bun.toBase.IsSchematicAt @Smooth M'.obj)
    {a : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} [Nonempty a.base.left] (i : a ⟶ M.obj)
    (i' : a ⟶ M'.obj) {s : R} {s' : R'} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    ∃ (T₀ : TwoChartTorsor H C.toTwoChartCurve k) (y : R →ₐ[k] k) (y' : R' →ₐ[k] k),
      y s ≠ 0 ∧ y' s' ≠ 0 ∧ Nonempty (TwoChartTorsor.Hom y T T₀) ∧
        Nonempty (TwoChartTorsor.Hom y' T' T₀) := by
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have hp : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsStackInGroupoids _ :=
    isStackInGroupoids_spec
  have := hp.toIsFiberedInGroupoids
  have irr (A : Type u) [CommRing A] [IsDomain A] : PreirreducibleSpace (Spec (.of A)) :=
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum A))
  have fin (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] :
      LocallyOfFiniteType ((Spec (.of A)).asOver (Spec (.of k))).hom := by
    change LocallyOfFiniteType (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have : PreirreducibleSpace (Bun.toBase.obj M.obj).left := irr R
  have : PreirreducibleSpace (Bun.toBase.obj M'.obj).left := irr R'
  have : LocallyOfFiniteType (Bun.toBase.obj M.obj).hom := fin R
  have : LocallyOfFiniteType (Bun.toBase.obj M'.obj).hom := fin R'
  have : Nonempty (Bun.toBase.obj a).left := ‹_›
  let U (A : Type u) [CommRing A] (s : A) : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen s
  have hU (A : Type u) [CommRing A] [IsDomain A] {s : A} (hs : s ≠ 0) :
      (U A s : Set (Spec (.of A))).Nonempty := ⟨(⊥ : PrimeSpectrum A), hs⟩
  obtain ⟨b, hb, m, m', hm, hm'⟩ := exists_common_point hM hM' i i' (U := U R s) (V := U R' s')
    (hU R hs) (hU R' hs')
  let K := (Spec (.of k)).asOver (Spec (.of k))
  let j : K ⟶ b.base := (Over.homMk K.hom (Category.comp_id _) : K ⟶ pointBase k) ≫ eqToHom hb.symm
  obtain ⟨T₀, M₀, u, hu⟩ := exists_model_hom C b j
  have key {A : Type u} [CommRing A] [Algebra k A] {TA : TwoChartTorsor H C.toTwoChartCurve A}
      {MA : Model TA} (q : b ⟶ MA.obj) {s : A}
      (hq : ∀ x, (Bun.toBase.map q).left x ∈ U A s) :
      ∃ y : A →ₐ[k] k, y s ≠ 0 ∧ Nonempty (TwoChartTorsor.Hom y TA T₀) := by
    obtain ⟨y, φ, hφ⟩ := MA.exists_map M₀ (u ≫ q)
    refine ⟨y, fun h ↦ ?_, ⟨φ⟩⟩
    let x : Spec (.of k) := (⊥ : PrimeSpectrum k)
    have h₁ : (u.base.left ≫ q.base.left) x ∈ U A s := hq (u.base.left x)
    have h₂ : u.base.left ≫ q.base.left = (algHomEquivSpec y).left :=
      (congrArg (fun f : M₀.obj ⟶ MA.obj ↦ f.base.left) hφ).symm
    rw [h₂] at h₁
    exact h₁ (show y s ∈ (⊥ : PrimeSpectrum k).asIdeal by rw [h]; exact zero_mem _)
  obtain ⟨y, hy, hy'⟩ := key m hm
  obtain ⟨y', hy₁, hy₁'⟩ := key m' hm'
  exact ⟨T₀, y, y', hy, hy₁, hy', hy₁'⟩

/-- The stack of bundles of a reductive group has irreducible smooth charts through all bundles. -/
theorem exists_irreducible_bundleChart (hH : HopfAlgebra.IsReductive k H)
    (b : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) [Nonempty b.base.left] :
    ∃ z e : Bun X ((Spec (.of H)).asOver (Spec (.of k))), Bun.toBase.IsSchematicAt @Smooth z ∧
      PreirreducibleSpace z.base.left ∧ Nonempty e.base.left ∧ Nonempty (e ⟶ z) ∧
        Nonempty (e ⟶ b) := by
  obtain ⟨M⟩ := hH.nonempty_matrixModel
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨N, c, σ, hc, hσ, htop⟩ :=
    HopfAlgebra.exists_isSelfPairing_adjoin_eq_top M.isComatrix M.adjoin_eq_top
  let _ : HasDerivedCategory.{u + 1} X.left.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{u + 1} (ModuleCat.{u} (CommRingCat.of k)) :=
    HasDerivedCategory.standard _
  obtain ⟨h, -, -, hs, -⟩ := BunG.isSmooth_algebraicStack_of_universalFrames X hH C hc
    fun m a ↦ BunG.nonempty_universalFrames hσ hc M.isIntegral htop m a
  have := h.toIsFiberedInGroupoids
  have : Nonempty (Bun.toBase.obj b).left := ‹_›
  exact exists_irreducible_chart hs b

/-- **Bundles with connection whose bundles are linked by families over irreducible bases are
joined** by families of bundles with connection over smooth domains, through three members. -/
theorem exists_isJoined_of_isLinked (hH : HopfAlgebra.IsReductive k H)
    (hg : 2 ≤ finrank k (C.toTwoChartCurve.A ⧸
      (LinearMap.range C.toTwoChartCurve.i₀.toLinearMap ⊔
        LinearMap.range C.toTwoChartCurve.i₁.toLinearMap))) (hE : E.IsDual)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (σ σ' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {F F' : Type u} [Field F]
    [IsAlgClosed F] (e : σ.toBunPoint.algebra ≃+* F) [Field F'] [IsAlgClosed F']
    (e' : σ'.toBunPoint.algebra ≃+* F')
    (h : IsLinked Bun.toBase (bunOfPoint σ.toBunPoint) (bunOfPoint σ'.toBunPoint)) :
    ∃ τ₀ τ₁ τ₂ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      (τ₀.toBunPoint.algebra = CommAlgCat.of k k ∧ τ₁.toBunPoint.algebra = CommAlgCat.of k k ∧
        τ₂.toBunPoint.algebra = CommAlgCat.of k k) ∧
      σ.IsJoined τ₀ ∧ τ₀.IsJoined τ₁ ∧ τ₁.IsJoined τ₂ ∧ τ₂.IsJoined σ' := by
  obtain ⟨R, _, _, _, _, T, M, z, T₀, hz, A₀, P, c, hM, ⟨m⟩, hA₀, hσ, hs⟩ :=
    σ.exists_simple_member hH hg hE hb e
  obtain ⟨R', _, _, _, _, T', M', z', T₀', hz', A₀', P', c', hM', ⟨m'⟩, hA₀', hσ', hs'⟩ :=
    σ'.exists_simple_member hH hg hE hb e'
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have hp : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsStackInGroupoids _ :=
    isStackInGroupoids_spec
  have := hp.toIsFiberedInGroupoids
  have := e.toEquiv.nontrivial
  have : Nonempty (Bun.toBase.obj (bunOfPoint σ.toBunPoint)).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum σ.toBunPoint.algebra))
  have : PreirreducibleSpace (Bun.toBase.obj M.obj).left :=
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum R))
  obtain ⟨a, ha, ⟨u⟩, ⟨u'⟩⟩ := exists_common_member_of_isLinked
    (fun (b : Bun X _) (hb : Nonempty b.base.left) ↦ exists_irreducible_bundleChart hH b)
    hM hM' h m m'
  obtain ⟨s, hs, h⟩ := TwoChartTorsor.exists_forall_smooth_family hb hH hE hz A₀ hs
  obtain ⟨s', hs', h'⟩ := TwoChartTorsor.exists_forall_smooth_family hb hH hE hz' A₀' hs'
  have : Nonempty a.base.left := ha
  obtain ⟨T₁, y, y', hy, hy', ⟨φ⟩, ⟨φ'⟩⟩ := exists_common_torsor hM hM' u u'
    (s := s) (s' := s') (fun e ↦ hs (by rw [e, map_zero])) (fun e ↦ hs' (by rw [e, map_zero]))
  obtain ⟨⟨A₁⟩, hA₁⟩ := h hy φ
  obtain ⟨-, hA₁'⟩ := h' hy' φ'
  obtain ⟨P₁, c₁, hτ⟩ := exists_isGivenBy_of_connection hE A₁
  exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, hσ, hA₀.isJoined hE hτ (hA₁ A₁),
    (hA₀'.isJoined hE hτ (hA₁' A₁)).symm, hσ'.symm⟩

end LocalSystemPoint

end ClassicalLanglands
