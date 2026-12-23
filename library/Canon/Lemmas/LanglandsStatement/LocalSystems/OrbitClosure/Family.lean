/-
Hulls of families of local systems with a frame.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Framed

/-!
# Hulls of families of local systems

Let `T` and `U` be framed families of local systems over `R`-algebras `Q` and `S`, with maps to the
same family over `J`, where `S → J` is injective. If `T` is a change of the parameters of a family
over the noetherian ring `R`, then both receive maps from a framed family over the functions on
`Spec Q` that come from `S`.

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_hull`
-/

noncomputable section

open TensorProduct Polynomial
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open LanglandsStatement.ProjectiveLine (baseDerivation)

universe u

namespace LanglandsStatement.OrbitClosure

section Chart

variable {k H R A Q S J : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing R] [IsNoetherianRing R] [Algebra k R]
  [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing Q] [Algebra k Q]
  [Algebra R Q] [IsScalarTower k R Q] [CommRing S] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] [CommRing J] [Algebra k J] [Algebra R J] [IsScalarTower k R J]
  {q : Q →ₐ[R] J} {s : S →ₐ[R] J} {E : AffineTorsor k H (R ⊗[k] A)}
  {T : AffineTorsor k H (Q ⊗[k] A)} {U : AffineTorsor k H (S ⊗[k] A)}
  {V : AffineTorsor k H (J ⊗[k] A)} {a : AffineTorsor.Hom (baseMap A q) T V}
  {b : AffineTorsor.Hom (baseMap A s) U V} {D : Derivation k A A} {δE : Derivation k E.A E.A}
  {δT : Derivation k T.A T.A} {δU : Derivation k U.A U.A} {δV : Derivation k V.A V.A}
  {w : A →ₐ[k] k} {φT : T.A →ₐ[k] Q} {φU : U.A →ₐ[k] S} {φV : V.A →ₐ[k] J}

/-- **The hull of a torsor with connection in another one**, along a curve with a coordinate. -/
theorem exists_hull {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    {φ : k[X] →ₐ[k] A} (hφ : φ.toRingHom.Etale) (hD : D (φ X) = 1) (hs : Function.Injective s)
    (hE : E.IsConnectionOver (baseDerivation R D) δE)
    (hT : T.IsConnectionOver (baseDerivation Q D) δT)
    (hV : V.IsConnectionOver (baseDerivation J D) δV)
    (c : AffineTorsor.Hom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R Q)
      (AlgHom.id k A)) E T) (hc : c.IsRestriction 1 δE δT) (ha : a.IsRestriction 1 δT δV)
    (hb : b.IsRestriction 1 δU δV) (hφT : ∀ x, φT (algebraMap _ T.A x) = valueAt Q w x)
    (hφU : ∀ x, φU (algebraMap _ U.A x) = valueAt S w x)
    (hφV : ∀ x, φV (algebraMap _ V.A x) = valueAt J w x)
    (hφa : ∀ x, φV (a.toAlgHom x) = q (φT x)) (hφb : ∀ x, φV (b.toAlgHom x) = s (φU x)) :
    ∃ (P : AffineTorsor k H (baseHull q s ⊗[k] A))
      (i : AffineTorsor.Hom (baseMap A (baseHull q s).val) P T) (δ : Derivation k P.A P.A),
      Function.Injective i.toAlgHom ∧ (∀ x, x ∈ Set.range i.toAlgHom ↔ x ∈ hull a b) ∧
        P.IsConnectionOver (baseDerivation _ D) δ ∧ i.IsRestriction 1 δ δT := by
  have : IsNoetherianRing (R ⊗[k] A) := Algebra.FiniteType.isNoetherianRing R (R ⊗[k] A)
  obtain ⟨P, i, hi, hi'⟩ := exists_hullTorsor hs hμ (surjective_shear_hull hμ hT hV ha hb
    (D.isSimple_of_etale hφ hD) (D.isEulerAt_of_etale hφ hD w) (isLocallyFinite_of_hom hE hT c hc)
    hφT hφU hφV hφa hφb)
  obtain ⟨δ, hδ, hδ'⟩ := i.exists_isRestriction hi (d := baseDerivation _ D)
    (fun x ↦ (TwoChartTorsor.AdjustedConnections.baseDerivation_map D _ x).trans (one_mul _)) hT
    fun x ↦ (hi' _).2 (deriv_mem_hull ha hb ((hi' _).1 ⟨x, rfl⟩))
  exact ⟨P, i, δ, hi, hi', hδ, hδ'⟩

end Chart

end LanglandsStatement.OrbitClosure

namespace ClassicalLanglands.BunG.TwoChartTorsor

open LanglandsStatement.OrbitClosure

variable {k H R Q S J : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing R] [Algebra k R] [IsNoetherianRing R]
  [CommRing Q] [Algebra k Q] [Algebra R Q] [IsScalarTower k R Q] [CommRing S] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [CommRing J] [Algebra k J] [Algebra R J] [IsScalarTower k R J]
  {C : TwoChartCurve k} {F : C.CoordinateFields} {w : C.A →ₐ[k] k} {q : Q →ₐ[R] J} {s : S →ₐ[R] J}
  {E : TwoChartTorsor H C R} {T : TwoChartTorsor H C Q} {U : TwoChartTorsor H C S}
  {V : TwoChartTorsor H C J} {a : Hom (q.restrictScalars k) T V} {b : Hom (s.restrictScalars k) U V}
  {c : Hom (IsScalarTower.toAlgHom k R Q) E T} {DE : E.Connection F} {DT : T.Connection F}
  {DU : U.Connection F} {DV : V.Connection F} {φT : T.FrameAt w} {φU : U.FrameAt w}
  {φV : V.FrameAt w}

/-- **The hull of a framed local system in another one.** -/
theorem exists_hull (hF : F.IsDual) {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hs : Function.Injective s) (hc : c.Carries DE DT) (ha : a.Carries DT DV)
    (hb : b.Carries DU DV) (hφa : a.CarriesFrame φT φV) (hφb : b.CarriesFrame φU φV) :
    ∃ (P : TwoChartTorsor H C (baseHull q s)) (D : P.Connection F) (φ : P.FrameAt w)
      (i : Hom ((baseHull q s).val.restrictScalars k) P T) (χ : baseHull q s →ₐ[k] S)
      (j : Hom χ P U), (∀ x, s (χ x) = q x) ∧ (b.comp j).maps = (a.comp i).maps ∧ i.Carries D DT ∧
        i.CarriesFrame φ φT ∧ j.Carries D DU ∧ j.CarriesFrame φ φU := by
  have := C.finiteType₀
  have := C.finiteType₁
  have := C.finiteType
  obtain ⟨η₀, hη₀, e₀⟩ := hF.exists₀
  obtain ⟨η₁, hη₁, e₁⟩ := hF.exists₁
  obtain ⟨η, hη, e⟩ := hF.exists_overlap
  obtain ⟨P₀, i₀, δ₀, hi₀, hi₀', hδ₀, hδ₀'⟩ := LanglandsStatement.OrbitClosure.exists_hull hμ hη₀ e₀
    hs DE.isConnection₀ DT.isConnection₀ DV.isConnection₀ c.hom₀ hc.isRestriction₀ ha.isRestriction₀
    hb.isRestriction₀ (φT := φT.toAlgHom.comp T.ι₀.toAlgHom)
    (φU := φU.toAlgHom.comp U.ι₀.toAlgHom) (φV := φV.toAlgHom.comp V.ι₀.toAlgHom) φT.apply_ι₀
    φU.apply_ι₀ φV.apply_ι₀ hφa.apply_map₀ hφb.apply_map₀
  obtain ⟨P₁, i₁, δ₁, hi₁, hi₁', hδ₁, hδ₁'⟩ := LanglandsStatement.OrbitClosure.exists_hull hμ hη₁ e₁
    hs DE.isConnection₁ DT.isConnection₁ DV.isConnection₁ c.hom₁ hc.isRestriction₁ ha.isRestriction₁
    hb.isRestriction₁ (φT := φT.toAlgHom.comp T.ι₁.toAlgHom)
    (φU := φU.toAlgHom.comp U.ι₁.toAlgHom) (φV := φV.toAlgHom.comp V.ι₁.toAlgHom) φT.apply_ι₁
    φU.apply_ι₁ φV.apply_ι₁ hφa.apply_map₁ hφb.apply_map₁
  obtain ⟨P, i, δ, hi, hi', hδ, hδ'⟩ := LanglandsStatement.OrbitClosure.exists_hull hμ hη e hs
    DE.isConnection DT.isConnection DV.isConnection c.homOverlap hc.isRestriction ha.isRestriction
    hb.isRestriction φT.apply_algebraMap φU.apply_algebraMap φV.apply_algebraMap hφa hφb
  have h₀ (x : P₀.A) : T.ι₀.toAlgHom (i₀.toAlgHom x) ∈ i.toAlgHom.range := by
    obtain ⟨u, hu⟩ := (hi₀' _).1 ⟨x, rfl⟩
    refine (hi' _).2 ⟨U.ι₀.toAlgHom u, ?_⟩
    exact (DFunLike.congr_fun b.comm₀ u).trans ((congrArg V.ι₀.toAlgHom hu).trans
      (DFunLike.congr_fun a.comm₀ (i₀.toAlgHom x)).symm)
  have h₁ (x : P₁.A) : T.ι₁.toAlgHom (i₁.toAlgHom x) ∈ i.toAlgHom.range := by
    obtain ⟨u, hu⟩ := (hi₁' _).1 ⟨x, rfl⟩
    refine (hi' _).2 ⟨U.ι₁.toAlgHom u, ?_⟩
    exact (DFunLike.congr_fun b.comm₁ u).trans ((congrArg V.ι₁.toAlgHom hu).trans
      (DFunLike.congr_fun a.comm₁ (i₁.toAlgHom x)).symm)
  let g : baseHull q s →ₐ[k] Q := (baseHull q s).val.restrictScalars k
  obtain ⟨ι₀, e₀'⟩ := i.exists_lift_of_injective hi (χ := (C.res₀ (baseHull q s)).restrictScalars k)
    (fun x ↦ (map_res C.i₀ g x).symm) (T.ι₀.comp i₀ (χ := ((C.res₀ Q).restrictScalars k).comp
      (baseMap C.A₀ (baseHull q s).val)) fun _ ↦ rfl) h₀
  obtain ⟨ι₁, e₁'⟩ := i.exists_lift_of_injective hi (χ := (C.res₁ (baseHull q s)).restrictScalars k)
    (fun x ↦ (map_res C.i₁ g x).symm) (T.ι₁.comp i₁ (χ := ((C.res₁ Q).restrictScalars k).comp
      (baseMap C.A₁ (baseHull q s).val)) fun _ ↦ rfl) h₁
  let W : TwoChartTorsor H C (baseHull q s) := ⟨P₀, P₁, P, ι₀, ι₁⟩
  let j : Hom g W T :=
    ⟨i₀.toAlgHom, i₁.toAlgHom, i.toAlgHom, i₀.map_algebraMap, i₁.map_algebraMap, i.map_algebraMap,
      i₀.isEquivariant, i₁.isEquivariant, i.isEquivariant, AlgHom.ext e₀', AlgHom.ext e₁'⟩
  have hφ (x : P.A) : φT.toAlgHom (i.toAlgHom x) ∈ baseHull q s := by
    obtain ⟨u, hu⟩ := (hi' _).1 ⟨x, rfl⟩
    exact ⟨φU.toAlgHom u, (hφb u).symm.trans ((congrArg φV.toAlgHom hu).trans (hφa _))⟩
  let DW : W.Connection F := ⟨δ₀, δ₁, δ, hδ₀, hδ₁, hδ,
    AffineTorsor.Hom.isRestriction_of_injective hi e₀' (by simpa using DT.isRestriction₀) hδ₀' hδ',
    AffineTorsor.Hom.isRestriction_of_injective hi e₁' (by simpa using DT.isRestriction₁) hδ₁' hδ'⟩
  let φW : W.FrameAt w :=
    ⟨(φT.toAlgHom.comp i.toAlgHom).codRestrict ((baseHull q s).restrictScalars k) hφ, fun x ↦
      Subtype.ext ((congrArg φT.toAlgHom (i.map_algebraMap x)).trans
        ((φT.apply_algebraMap _).trans (valueAt_map w g x)))⟩
  have hj : j.Carries DW DT := ⟨hδ₀', hδ₁'⟩
  have hj' : j.CarriesFrame φW φT := fun x ↦ rfl
  let χ : baseHull q s →ₐ[k] S := (AlgEquiv.ofInjective (s.restrictScalars k) hs).symm.toAlgHom.comp
    (((q.restrictScalars k).comp g).codRestrict (s.restrictScalars k).range fun x ↦ x.2)
  have hχ (x : baseHull q s) : s (χ x) = q x :=
    congrArg Subtype.val ((AlgEquiv.ofInjective (s.restrictScalars k) hs).apply_symm_apply ⟨_, x.2⟩)
  have hχ' : (q.restrictScalars k).comp g = (s.restrictScalars k).comp χ :=
    AlgHom.ext fun x ↦ (hχ x).symm
  obtain ⟨l, hl⟩ := b.exists_lift_of_injective hs hχ' (a.comp j) (fun x ↦ (hi₀' _).1 ⟨x, rfl⟩)
    (fun x ↦ (hi₁' _).1 ⟨x, rfl⟩) fun x ↦ (hi' _).1 ⟨x, rfl⟩
  exact ⟨W, DW, φW, j, χ, l, hχ, hl, hj, hj', hb.of_injective hs hl (ha.comp hj),
    hφb.of_injective hs hχ' hl (hφa.comp hj')⟩

end ClassicalLanglands.BunG.TwoChartTorsor
