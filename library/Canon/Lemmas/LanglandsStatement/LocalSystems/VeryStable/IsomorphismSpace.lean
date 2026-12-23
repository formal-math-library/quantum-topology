/-
Isomorphisms with a torsor are maps from the coproduct with its universal connection.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Family
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.SystemCategory

/-!
# Isomorphisms with a torsor

Let `u` be the universal connection on a torsor `T₀` on two charts. The isomorphisms of `T₀` with a
family of torsors with connection `w` are represented by an algebra of finite type over the one of
`w`; the family over it is the coproduct of `u` and `w`.

* `LanglandsSpectral.TwoChartSystem.exists_binaryCofan`.
-/

noncomputable section

universe u

open CategoryTheory Limits
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral.TwoChartSystem

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} {E : C.CoordinateFields} {T₀ : TwoChartTorsor H C k}
  {u : StructuredArrow (⟨.of k k, T₀⟩ : ChartFamily H C) (forget H E)}

/-- **Isomorphisms with a torsor** are maps from the coproduct with the universal connection. -/
theorem exists_binaryCofan (hu : IsInitial u) (w : TwoChartSystem H E) :
    ∃ c : BinaryCofan u.right w, Nonempty (IsColimit c) ∧
      ((algebra H E).map c.inr).hom.toRingHom.FiniteType := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨T, ⟨t⟩⟩ := T₀.exists_hom (Algebra.ofId k w.toChartFamily.base)
  obtain ⟨W, _, _, ι, U, p, q, hι, hU⟩ := exists_isom T w.toChartFamily.family
  obtain ⟨D, hD⟩ := q.exists_carries w.connection
  let z : TwoChartSystem H E := ⟨⟨.of k W, U⟩, D⟩
  let r : w ⟶ z := ⟨⟨CommAlgCat.ofHom ι, q⟩, hD⟩
  let s : (⟨.of k k, T₀⟩ : ChartFamily H C) ⟶ (forget H E).obj z :=
    ⟨CommAlgCat.ofHom (ι.comp (Algebra.ofId k w.toChartFamily.base)), p.comp t⟩
  let l : u.right ⟶ z := (hu.to (StructuredArrow.mk s)).right
  have hl : u.hom ≫ (forget H E).map l = s := StructuredArrow.w (hu.to (StructuredArrow.mk s))
  have key {x : TwoChartSystem H E} (f : u.right ⟶ x) (g : w ⟶ x) :
      ∃! m : z ⟶ x, l ≫ m = f ∧ r ≫ m = g := by
    let a : (⟨.of k k, T₀⟩ : ChartFamily H C) ⟶ (forget H E).obj x := u.hom ≫ (forget H E).map f
    obtain ⟨e, he⟩ := t.exists_agrees_factor (χ := g.1.base.hom) (χ' := a.base.hom)
      (Subsingleton.elim _ _) a.map
    obtain ⟨h, ⟨hh, m, hp, hq⟩, huniq⟩ := hU _ g.1.base.hom x.toChartFamily.family e g.1.map
    let M : z ⟶ x := ⟨⟨CommAlgCat.ofHom h, m⟩,
      .of_comp (Prod.ext hq.1 (Prod.ext hq.2.1 hq.2.2)) hD g.2⟩
    refine ⟨M, ⟨?_, Subtype.ext (ChartFamily.hom_ext_of_agrees ⟨hh, hq⟩)⟩, fun m' ⟨h₁, h₂⟩ ↦ ?_⟩
    · have hs : s ≫ M.1 = a := ChartFamily.hom_ext_of_agrees
        ((Hom.Agrees.comp_right (a := m.comp p) (a' := e) ⟨hh, hp⟩ t).trans he)
      exact congrArg CommaMorphism.right (hu.hom_ext (Y := .mk a)
        (StructuredArrow.homMk (l ≫ M) (by rw [Functor.map_comp, ← Category.assoc, hl]; exact hs))
        (StructuredArrow.homMk f rfl))
    · have hs : s ≫ m'.1 = a := (congrArg (· ≫ m'.1) hl.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (fun i ↦ u.hom ≫ (forget H E).map i) h₁))
      have hι' : m'.1.base.hom.comp ι = g.1.base.hom := congrArg (fun i ↦ i.1.base.hom) h₂
      have hg : (m'.1.map.comp q).Agrees g.1.map := h₂ ▸ Hom.agrees_rfl _
      have hs' : ((m'.1.map.comp p).comp t).Agrees a.map := hs ▸ Hom.agrees_rfl _
      have hp' : (m'.1.map.comp p).Agrees e := t.agrees_of_comp hι' (hs'.trans he.symm)
      exact Subtype.ext (ChartFamily.hom_ext_of_agrees (q.agrees_of_comp
        (huniq _ ⟨hι', m'.1.map, hp'.2, hg.2⟩) (hg.trans (Hom.Agrees.symm ⟨hh, hq⟩))))
  refine ⟨.mk l r, ⟨BinaryCofan.IsColimit.mk _ (fun f g ↦ (key f g).choose)
    (fun f g ↦ (key f g).choose_spec.1.1) (fun f g ↦ (key f g).choose_spec.1.2)
    fun f g m h₁ h₂ ↦ (key f g).choose_spec.2 m ⟨h₁, h₂⟩⟩, hι⟩

end LanglandsSpectral.TwoChartSystem
