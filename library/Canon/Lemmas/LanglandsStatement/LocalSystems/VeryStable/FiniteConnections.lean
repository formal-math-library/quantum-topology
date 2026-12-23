/-
The connections on a very stable torsor are finite over all local systems.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Characters
import Canon.Lemmas.LanglandsStatement.LocalSystems.Irreducible.Isomorphisms
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.ExtendedConnection
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.IsomorphismSpace

/-!
# Finiteness of the connections on a very stable torsor

Let `T₀` be a very stable torsor for a semisimple group on a curve of genus at least two. The
isomorphisms of `T₀` with the torsor of a family of local systems are finite over this family, as
they extend over valuation rings.

* `LanglandsSpectral.TwoChartSystem.finite_inr`
-/

noncomputable section

universe u

open CategoryTheory Limits Module TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (PointDerivation adjointCoact)

namespace LanglandsSpectral.TwoChartSystem

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {C : TwoChartCurve k}
  {E : C.CoordinateFields} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {T₀ : TwoChartTorsor H C k}
  {u : StructuredArrow (⟨.of k k, T₀⟩ : ChartFamily H C) (forget H E)} {w : TwoChartSystem H E}
  {c : BinaryCofan u.right w}

/-- **The connections on a very stable torsor** for a semisimple group are finite over all local
systems. -/
theorem finite_inr (hu : IsInitial u) (hc : IsColimit c) (hH : HopfAlgebra.IsReductive k H)
    (hZ : LieAlgebra.center k (PointDerivation k H) = ⊥)
    (hg : 2 ≤ finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)))
    (hE : E.IsDual) (hT₀ : T₀.IsVeryStable E hb) (A₀ : T₀.Connection E) :
    ((algebra H E).map c.inr).hom.toRingHom.Finite := by
  let f := ((algebra H E).map c.inr).hom
  have hf : f.toRingHom.FiniteType := by
    obtain ⟨c', ⟨hc'⟩, h⟩ := exists_binaryCofan hu w
    let e := hc'.coconePointUniqueUpToIso hc
    have he : c'.inr ≫ e.hom = c.inr := hc'.comp_coconePointUniqueUpToIso_hom hc ⟨.right⟩
    have h' : f = ((algebra H E).map e.hom).hom.comp ((algebra H E).map c'.inr).hom :=
      congrArg CommAlgCat.Hom.hom ((congrArg (algebra H E).map he.symm).trans
        ((algebra H E).map_comp _ _))
    rw [h']
    exact h.comp_surjective (ConcreteCategory.bijective_of_isIso ((algebra H E).map e.hom)).2
  refine RingHom.IsIntegral.to_finite (RingHom.isIntegral_of_forall_valuationSubring _
    fun K _ _ x V hV y ↦ ?_) hf
  let _ : Algebra k K := (x.comp (algebraMap k _)).toAlgebra
  let x' : c.pt.toChartFamily.base →ₐ[k] K := { x with commutes' := fun _ ↦ rfl }
  let _ : Algebra k V := ((algebraMap k K).codRestrict V.toSubring fun a ↦
    congrArg x (f.commutes a) ▸ hV (algebraMap k _ a)).toAlgebra
  have : IsScalarTower k V K := .of_algebraMap_eq fun _ ↦ rfl
  let j : V →ₐ[k] K := IsScalarTower.toAlgHom k V K
  let xV : w.toChartFamily.base →ₐ[k] V := { (x'.comp f).toRingHom.codRestrict V.toSubring hV with
    commutes' := fun a ↦ Subtype.ext ((x'.comp f).commutes a) }
  -- the families over the valuation ring and its field of fractions
  obtain ⟨T, ⟨t⟩⟩ := w.toChartFamily.family.exists_hom xV
  obtain ⟨D, hD⟩ := t.exists_carries w.connection
  obtain ⟨TK, ⟨v⟩⟩ := c.pt.toChartFamily.family.exists_hom x'
  obtain ⟨DK, hDK⟩ := v.exists_carries c.pt.connection
  obtain ⟨TV, ⟨i⟩⟩ := T₀.exists_hom (Algebra.ofId k V)
  let S : TwoChartSystem H E := ⟨⟨.of k V, T⟩, D⟩
  let SK : TwoChartSystem H E := ⟨⟨.of k K, TK⟩, DK⟩
  let r : w ⟶ S := ⟨⟨CommAlgCat.ofHom xV, t⟩, hD⟩
  let p : c.pt ⟶ SK := ⟨⟨CommAlgCat.ofHom x', v⟩, hDK⟩
  let pl : u.right ⟶ SK := c.inl ≫ p
  let pr : w ⟶ SK := c.inr ≫ p
  obtain ⟨g, hgt⟩ := t.exists_agrees_factor (χ := j) (χ' := pr.1.base.hom) rfl pr.1.map
  have hgD : g.Carries D DK := hD.of_comp (h' := g) (h'' := pr.1.map)
    (Prod.ext hgt.2.1 (Prod.ext hgt.2.2.1 hgt.2.2.2)) pr.2
  let q : S ⟶ SK := ⟨⟨CommAlgCat.ofHom j, g⟩, hgD⟩
  have hq : r ≫ q = pr := Subtype.ext (ChartFamily.hom_ext_of_agrees hgt)
  let s := u.hom ≫ (forget H E).map pl
  obtain ⟨a, ha⟩ := i.exists_agrees_factor (χ := j) (χ' := s.base.hom) (Subsingleton.elim _ _) s.map
  have hχ (χ) (h : IsGroupLikeElem k χ) :
      Set.range (a.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)) ⊆
        Set.range (g.homOverlap.mapRows (c := fun _ _ : Fin 1 ↦ χ)) := by
    obtain rfl := hH.eq_one_of_isGroupLikeElem hZ h
    exact a.homOverlap.range_mapRows_one_subset g.homOverlap
  -- the isomorphism extends over the valuation ring
  obtain ⟨AV, hAV⟩ := exists_carries_of_isVeryStable hH hg hE hT₀ i a g hχ A₀ hgD
  obtain ⟨h, hh⟩ := exists_hom_of_carries hH hg hE hT₀ i a g hχ hAV hgD
  let s' : (⟨.of k k, T₀⟩ : ChartFamily H C) ⟶ (forget H E).obj S := ⟨CommAlgCat.ofHom _, h.comp i⟩
  have hs : s' ≫ q.1 = s := ChartFamily.hom_ext_of_agrees
    ((Hom.Agrees.comp_right (a := g.comp h) (a' := a) ⟨rfl, congrArg Prod.fst hh,
      congrArg (·.2.1) hh, congrArg (·.2.2) hh⟩ i).trans ha)
  let l : u.right ⟶ S := (hu.to (StructuredArrow.mk s')).right
  have hl : u.hom ≫ (forget H E).map l = s' := StructuredArrow.w (hu.to (StructuredArrow.mk s'))
  have hlq : l ≫ q = pl := congrArg CommaMorphism.right (hu.hom_ext (Y := .mk s)
    (StructuredArrow.homMk (l ≫ q) (by rw [Functor.map_comp, ← Category.assoc, hl]; exact hs))
    (StructuredArrow.homMk pl rfl))
  obtain ⟨m, hml, hmr⟩ := BinaryCofan.IsColimit.desc' hc l r
  have hm : m ≫ q = p := BinaryCofan.IsColimit.hom_ext hc
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hml).trans hlq))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hmr).trans hq))
  exact congrArg (fun z ↦ z.1.base.hom y) hm ▸ (m.1.base.hom y).2

end LanglandsSpectral.TwoChartSystem
