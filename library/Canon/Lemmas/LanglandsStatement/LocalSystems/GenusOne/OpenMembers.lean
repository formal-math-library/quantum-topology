/-
The members of a versal family of torsors are open in every other family.
-/
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyPrestack
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bundles
import Canon.Lemmas.RingTheory.OpenOrbit

/-!
# The members of a family that lifts along thickenings are open

Two families of torsors on two charts have a coproduct, the family of their isomorphisms.  If one
of them lifts along thickenings, then the coproduct is smooth over the other one, so its members
form an open part of the latter.

## Main results

* `LanglandsSpectral.ChartFamily.exists_coproduct`: the coproduct.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_forall_hom_of_hasInfinitesimalLifting`: openness.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral.ChartFamily

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k}

/-- **Two families of torsors have a coproduct**, over an algebra of finite type over the tensor
product of their algebras. -/
theorem exists_coproduct (a b : ChartFamily H C) :
    ∃ (c : ChartFamily H C) (m : a ⟶ c) (n : b ⟶ c),
      (∀ (d : ChartFamily H C) (f : a ⟶ d) (g : b ⟶ d), ∃! t : c ⟶ d, m ≫ t = f ∧ n ≫ t = g) ∧
      (Algebra.TensorProduct.productMap m.base.hom n.base.hom).toRingHom.FiniteType := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let P : CommAlgCat.{u} k := CommAlgCat.of k (a.base ⊗[k] b.base)
  let ia : a.base ⟶ P := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let ib : b.base ⟶ P := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  obtain ⟨A, ⟨α⟩⟩ := a.family.exists_hom ia.hom
  obtain ⟨B, ⟨β⟩⟩ := b.family.exists_hom ib.hom
  obtain ⟨W, _, _, ι, U, p, q, hι, hU⟩ := TwoChartTorsor.exists_isom A B
  let c : ChartFamily H C := ⟨.of k W, U⟩
  let p' : (⟨P, A⟩ : ChartFamily H C) ⟶ c := ⟨CommAlgCat.ofHom ι, p⟩
  let q' : (⟨P, B⟩ : ChartFamily H C) ⟶ c := ⟨CommAlgCat.ofHom ι, q⟩
  let α' : a ⟶ (⟨P, A⟩ : ChartFamily H C) := ⟨ia, α⟩
  let β' : b ⟶ (⟨P, B⟩ : ChartFamily H C) := ⟨ib, β⟩
  refine ⟨c, α' ≫ p', β' ≫ q', fun d f g => ?_, ?_⟩
  · refine (chartFamilies H C).exists_coproduct_of_universalPair (A := (⟨P, A⟩ : ChartFamily H C))
      (B := (⟨P, B⟩ : ChartFamily H C)) ia ib
      (fun f' g' => ClassicalPrestack.existsUnique_tensor_desc f' g') (Iso.refl P) (Iso.refl P)
      α' β' (Category.comp_id ia).symm (Category.comp_id ib).symm p' q' rfl (fun {z} f' g' h => ?_)
      f g
    obtain ⟨f₀, f'⟩ := f'
    obtain ⟨g₀, g'⟩ := g'
    obtain rfl : f₀ = g₀ := (Category.id_comp _).symm.trans (h.trans (Category.id_comp _))
    obtain ⟨r, ⟨hr, w, hp, hq⟩, huniq⟩ := hU _ f₀.hom z.family f' g'
    refine ⟨⟨CommAlgCat.ofHom r, w⟩, ⟨hom_ext_of_agrees ⟨hr, hp⟩, hom_ext_of_agrees ⟨hr, hq⟩⟩,
      fun t ⟨h₁, h₂⟩ => ?_⟩
    have key {x y : ChartFamily H C} {f g : x ⟶ y} (h : f = g) : f.map.Agrees g.map :=
      h ▸ Hom.agrees_rfl _
    have h₁' : (t.map.comp p).Agrees f' := key h₁
    have h₂' : (t.map.comp q).Agrees g' := key h₂
    exact hom_ext_of_agrees (p.agrees_of_comp (huniq _ ⟨h₁'.1, t.map, h₁'.2, h₂'.2⟩)
      (h₁'.trans (Hom.Agrees.symm ⟨hr, hp⟩)))
  · have h : Algebra.TensorProduct.productMap (α' ≫ p').base.hom (β' ≫ q').base.hom = ι :=
      Algebra.TensorProduct.ext (Algebra.TensorProduct.productMap_left _ _)
        (Algebra.TensorProduct.productMap_right _ _)
    rwa [h]

end LanglandsSpectral.ChartFamily

namespace ClassicalLanglands.BunG.TwoChartTorsor

open LanglandsSpectral

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : TwoChartCurve k}

/-- **The members of a family that lifts along thickenings are open** in every other family. -/
theorem exists_forall_hom_of_hasInfinitesimalLifting {R S : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    {T : TwoChartTorsor H C R} {F : TwoChartTorsor H C S}
    (hF : (chartFamilies H C).HasInfinitesimalLifting (⟨.of k S, F⟩ : ChartFamily H C))
    {x : R →ₐ[k] k} {z : S →ₐ[k] k} {T₀ : TwoChartTorsor H C k} (h : Hom x T T₀)
    (h' : Hom z F T₀) :
    ∃ s : R, x s ≠ 0 ∧ ∀ {y : R →ₐ[k] k} {T₁ : TwoChartTorsor H C k}, y s ≠ 0 → Hom y T T₁ →
      ∃ w : S →ₐ[k] k, Nonempty (Hom w F T₁) := by
  obtain ⟨c, m, n, huniv, hfin⟩ := ChartFamily.exists_coproduct (⟨.of k S, F⟩ : ChartFamily H C)
    ⟨.of k R, T⟩
  have h1 := ClassicalPrestack.formallySmooth_of_coproduct hF m n huniv
  have : Algebra.FiniteType k c.base := ClassicalLanglands.BunPoint.finiteType_of_productMap hfin
  algebraize [n.base.hom.toRingHom]
  have : IsScalarTower k R c.base := .of_algebraMap_eq fun r => (n.base.hom.commutes r).symm
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : Algebra.FiniteType R c.base := .of_restrictScalars_finiteType k R c.base
  have : Algebra.FinitePresentation R c.base := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  have : Algebra.Smooth R c.base := ⟨h1, inferInstance⟩
  have hopen := (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
    (R := R) (S := c.base)).isOpen_range
  obtain ⟨t, ⟨-, ht⟩, -⟩ := huniv ⟨.of k k, T₀⟩ ⟨CommAlgCat.ofHom z, h'⟩ ⟨CommAlgCat.ofHom x, h⟩
  have hx : (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum R) ∈
      Set.range (PrimeSpectrum.comap (algebraMap R c.base)) := by
    refine ⟨⟨RingHom.ker t.base.hom, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext ?_⟩
    exact congrArg (fun g : (⟨.of k R, T⟩ : ChartFamily H C) ⟶ ⟨.of k k, T₀⟩ =>
      RingHom.ker g.base.hom) ht
  obtain ⟨_, ⟨s, rfl⟩, hs, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hopen
  refine ⟨s, hs, fun {y T₁} hy g => ?_⟩
  obtain ⟨v, hv⟩ := OpenOrbit.exists_eq_comp_of_mem_range_comap n.base.hom y (hsub hy)
  obtain ⟨U, ⟨e⟩⟩ := c.family.exists_hom v
  obtain ⟨e', -⟩ := (e.comp n.map).exists_agrees_factor (χ := AlgHom.id k k) (χ' := y) hv.symm g
  exact ⟨_, ⟨e'.comp (e.comp m.map)⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor
