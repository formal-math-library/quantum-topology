/-
Isomorphisms of irreducible families of local systems.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Cover
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.IntegralConnection
import Canon.Lemmas.RingTheory.Valuation.IntegralCriterion

/-!
# Isomorphisms of irreducible families of local systems

The isomorphisms between two families of local systems are an affine scheme over both parameters. If
the group has no characters and one of the families is irreducible, then it is integral over the
product of the parameters.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.IsUniversalPair.isIntegral`
-/

noncomputable section

open HopfAlgebra (AffineTorsor PointDerivation adjointCoact)
open Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- The sections of the trivial line bundle are the functions on the base. -/
theorem HopfAlgebra.AffineTorsor.Hom.range_mapRows_one_subset {k H B D : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing D] [Algebra k D]
    {φ : B →ₐ[k] D} {P P' : AffineTorsor k H B} {Q : AffineTorsor k H D} (f : Hom φ P Q)
    (g : Hom φ P' Q) : Set.range (f.mapRows (c := fun _ _ : Fin 1 ↦ 1)) ⊆
      Set.range (g.mapRows (c := fun _ _ : Fin 1 ↦ 1)) := by
  rintro _ ⟨v, rfl⟩
  have hv := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 0
  obtain ⟨b, hb⟩ := P.isTorsor.mem_range_algebraMap (a := v.1 0) (by simpa using hv)
  refine ⟨⟨fun _ ↦ algebraMap B P'.A b,
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun _ ↦ by
      simpa using P'.isTorsor.isInvariantOver b⟩, Subtype.ext (funext fun j ↦ ?_)⟩
  obtain rfl := Subsingleton.elim 0 j
  exact (g.map_algebraMap b).trans ((f.map_algebraMap b).symm.trans (congrArg f.toAlgHom hb))

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R P W : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing R] [Algebra k R]
  [CommRing P] [Algebra k P] [CommRing W] [Algebra k W] {C : TwoChartCurve k}
  {E : C.CoordinateFields} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {T : TwoChartTorsor H C R}
  {U : TwoChartTorsor H C P} {V : TwoChartTorsor H C W} {f : R →ₐ[k] W} {g : P →ₐ[k] W}
  {u : Hom f T V} {v : Hom g U V} {DT : T.Connection E} {DU : U.Connection E} {DV : V.Connection E}

/-- **The isomorphisms of an irreducible family** of local systems with another family are integral
over the product of the parameters, if the group has no characters. -/
theorem IsUniversalPair.isIntegral (hH : HopfAlgebra.IsReductive k H)
    (hχ : ∀ χ : H, IsGroupLikeElem k χ → χ = 1) (h : IsUniversalPair u v DT DU DV)
    (hT : DT.IsIrreducible hb) :
    (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _).toRingHom.IsIntegral := by
  refine RingHom.isIntegral_of_forall_valuationSubring _ fun K _ _ x 𝒱 h𝒱 w ↦ ?_
  have hf (r : R) : x (f r) ∈ 𝒱 := by
    simpa using h𝒱 (r ⊗ₜ 1)
  have hg (p : P) : x (g p) ∈ 𝒱 := by
    simpa using h𝒱 (1 ⊗ₜ p)
  let _ : Algebra k K := (x.comp (algebraMap k W)).toAlgebra
  let x' : W →ₐ[k] K := { x with commutes' := fun _ ↦ rfl }
  let _ : Algebra k 𝒱 := ((algebraMap k K).codRestrict 𝒱.toSubring fun a ↦
    congrArg x (f.commutes a) ▸ hf (algebraMap k R a)).toAlgebra
  have : IsScalarTower k 𝒱 K := .of_algebraMap_eq fun _ ↦ rfl
  let j : 𝒱 →ₐ[k] K := IsScalarTower.toAlgHom k 𝒱 K
  let xR : R →ₐ[k] 𝒱 := { (x'.comp f).toRingHom.codRestrict 𝒱.toSubring hf with
    commutes' := fun a ↦ Subtype.ext ((x'.comp f).commutes a) }
  let xP : P →ₐ[k] 𝒱 := { (x'.comp g).toRingHom.codRestrict 𝒱.toSubring hg with
    commutes' := fun a ↦ Subtype.ext ((x'.comp g).commutes a) }
  -- the families over the valuation ring and its field of fractions
  obtain ⟨TV, ⟨tV⟩⟩ := T.exists_hom xR
  obtain ⟨UV, ⟨uV⟩⟩ := U.exists_hom xP
  obtain ⟨VK, ⟨vK⟩⟩ := V.exists_hom x'
  obtain ⟨DTV, hTV⟩ := tV.exists_carries DT
  obtain ⟨DUV, hUV⟩ := uV.exists_carries DU
  obtain ⟨DVK, hVK⟩ := vK.exists_carries DV
  obtain ⟨a, ha⟩ := tV.exists_factor (χ := j) (χ' := x'.comp f) rfl (vK.comp u)
  obtain ⟨c, hc⟩ := uV.exists_factor (χ := j) (χ' := x'.comp g) rfl (vK.comp v)
  have ha' : a.Carries DTV DVK := hTV.of_comp ha (hVK.comp h.carries_left)
  have hc' : c.Carries DUV DVK := hUV.of_comp hc (hVK.comp h.carries_right)
  obtain ⟨e, he⟩ := exists_hom_of_isIrreducible hH (hT.of_carries hTV) a c (fun χ h2 ↦ by
    obtain rfl := hχ χ h2
    exact a.homOverlap.range_mapRows_one_subset c.homOverlap) ha' hc'
  have he' : e.Carries DTV DUV := .of_injective (IsFractionRing.injective 𝒱 K) he hc' ha'
  obtain ⟨y, ⟨hyf, hyg, r, hr, hr'⟩, -⟩ := h.existsUnique (e.comp tV) uV (he'.comp hTV) hUV
  have key : x' = j.comp y := (h.existsUnique (vK.comp u) (vK.comp v) (hVK.comp h.carries_left)
    (hVK.comp h.carries_right)).unique ⟨rfl, rfl, vK, rfl, rfl⟩ ⟨congrArg j.comp hyf,
      congrArg j.comp hyg, c.comp r, (Hom.maps_comp_congr (e₁ := c) hr rfl).trans
        ((Hom.maps_comp_congr (h₁ := tV) rfl he).trans ha),
      (Hom.maps_comp_congr (e₁ := c) hr' rfl).trans hc⟩
  exact (DFunLike.congr_fun key w).symm ▸ (y w).2

end ClassicalLanglands.BunG.TwoChartTorsor
