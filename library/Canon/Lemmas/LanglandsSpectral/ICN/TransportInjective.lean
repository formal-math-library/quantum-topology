import Canon.Lemmas.LanglandsSpectral.LS.Chart.InjectiveAlong
import Canon.Lemmas.LanglandsSpectral.LS.HomotopyTransport

/-!
# Injectivity of transport on components

Transport along a class of edges of the base of a left fibration is injective on components exactly
when restriction to the end of an edge of the class is.  The property is unchanged when the class
is composed with isomorphisms.

## Main definitions and results

* `LanglandsSpectral.InjectiveTransport`: the property.
* `LanglandsSpectral.injectiveTransport_iff_injectiveAlong`: as a restriction.
* `LanglandsSpectral.injectiveTransport_iff_of_commSq`: invariance.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat
open SSet (hoObj edgeClass leftFibrations)

noncomputable section

namespace LanglandsSpectral

variable {B : SSet.{u}} {W : Over B} {u v u' v' : B _⦋0⦌}

/-- Points with transports in one component are in one component. -/
def InjectiveTransport (W : Over B) (a : hoObj u ⟶ hoObj v) : Prop :=
  ∀ (x x' : (pullback W.hom (SSet.const (X := Δ[0]) u)) _⦋0⦌)
    (y : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌),
    Transports a x y → Transports a x' y → SSet.π₀.mk x = SSet.π₀.mk x'

variable [SSet.Quasicategory B] (hW : leftFibrations W.hom)

include hW

/-- A composite with isomorphisms on both sides is injective when the class is. -/
theorem InjectiveTransport.of_commSq {a : hoObj u ⟶ hoObj v} {a' : hoObj u' ⟶ hoObj v'}
    {α : hoObj u ⟶ hoObj u'} {β : hoObj v ⟶ hoObj v'} [IsIso α] (h : a ≫ β = α ≫ a')
    (ha : InjectiveTransport W a') : InjectiveTransport W a := by
  intro x x' y hx hx'
  obtain ⟨z, hz⟩ := Transports.exists_right hW β y
  obtain ⟨w, hw⟩ := Transports.exists_right hW α x
  obtain ⟨w', hw'⟩ := Transports.exists_right hW α x'
  have hww := ha w w' z (hw.div' hW (hx.trans hW hz) h.symm)
    (hw'.div' hW (hx'.trans hW hz) h.symm)
  exact ((hw.inv hW (IsIso.hom_inv_id α)).congr hW hww rfl).π₀_mk_eq hW
    (hw'.inv hW (IsIso.hom_inv_id α))

/-- **Invariance under isomorphisms of classes.** -/
theorem injectiveTransport_iff_of_commSq {a : hoObj u ⟶ hoObj v} {a' : hoObj u' ⟶ hoObj v'}
    {α : hoObj u ⟶ hoObj u'} {β : hoObj v ⟶ hoObj v'} [IsIso α] [IsIso β]
    (h : a ≫ β = α ≫ a') : InjectiveTransport W a ↔ InjectiveTransport W a' :=
  ⟨InjectiveTransport.of_commSq hW (α := inv α) (β := inv β) (by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, h]),
    InjectiveTransport.of_commSq hW h⟩

/-- **Injectivity along an edge is that of restriction to its end.** -/
theorem injectiveTransport_iff_injectiveAlong (e : SSet.Edge u v) :
    InjectiveTransport W (edgeClass e) ↔ InjectiveAlong W
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (SSet.yonedaEquiv.symm e.edge) := by
  let p := SSet.yonedaEquiv.symm e.edge
  let a : SSet.Edge (X := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 0)
      (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 _)) (SSet.stdSimplex.ext _ _ fun c => by fin_cases c; rfl)
      (SSet.stdSimplex.ext _ _ fun c => by fin_cases c; rfl)
  have ha : diagramEdge p a (edge_app_zero e) (edge_app_one e) = e := SSet.Edge.ext (by
    show p.app _ (SSet.yonedaEquiv (𝟙 _)) = e.edge
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply])
  have htr : ∀ z : (mapOver p W.hom) _⦋0⦌, Transports (edgeClass e)
      ((mapOver.evalTo W.hom (edge_app_zero e)).app _ z)
      ((mapOver.evalTo W.hom (edge_app_one e)).app _ z) := fun z => by
    have h := transports_evalTo p a (edge_app_zero e) (edge_app_one e) z
    rwa [ha] at h
  have h₀ := mapOver.isWeakEquivalence_evalTo hW (edge_app_zero e) (leftAnodyne_vertexZero 1)
  have hI := (HigherCat.isWeakEquivalence_of_isIso
    (mapOver.pointIso W.hom v).hom).bijective_mapπ₀
  have key : InjectiveAlong W
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) p ↔
      Function.Injective (SSet.mapπ₀ (mapOver.evalTo W.hom (edge_app_one e))) := by
    have gen : ∀ {Ψ : Δ[0] ⟶ B}
        (h : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ p = Ψ),
        InjectiveAlong W (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) :
          (Δ[0] : SSet.{u}) ⟶ Δ[1]) p ↔
          Function.Injective (SSet.mapπ₀ (mapOver.precomp _ h W.hom)) := by
      rintro _ rfl
      exact Iff.rfl
    rw [gen (mapOver.const_comp_eq (edge_app_one e)), mapOver.evalTo]
    refine ⟨fun hi x y h => hi (hI.1 ?_), fun hi x y h => hi ?_⟩
    · rwa [SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply] at h
    · rw [SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply, h]
  rw [key]
  refine ⟨fun hinj z z' h => ?_, fun hinj x x' y hx hx' => ?_⟩
  · obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
    obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective z'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    refine h₀.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact hinj _ _ _ ((htr z).congr hW rfl h) (htr z')
  · obtain ⟨z, hz⟩ := h₀.bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨z', hz'⟩ := h₀.bijective_mapπ₀.2 (SSet.π₀.mk x')
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
    obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective z'
    rw [SSet.mapπ₀_mk] at hz hz'
    have hy := ((htr z).congr hW hz rfl).π₀_mk_eq hW hx
    have hy' := ((htr z').congr hW hz' rfl).π₀_mk_eq hW hx'
    have hzz : SSet.π₀.mk z = SSet.π₀.mk z' := hinj (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact hy.trans hy'.symm)
    rw [← hz, ← hz', ← SSet.mapπ₀_mk, hzz, SSet.mapπ₀_mk]

end LanglandsSpectral

end
