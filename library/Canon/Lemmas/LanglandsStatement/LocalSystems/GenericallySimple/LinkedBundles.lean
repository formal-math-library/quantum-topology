/-
The bundles of joined bundles with connection are linked.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.JoinedSystems

/-!
# Linked bundles of joined bundles with connection

Bundles with connection that are joined by a family over a smooth domain have linked bundles.

## Main results

* `ClassicalLanglands.IsLinked.symm`: linked members of a stack.
* `ClassicalLanglands.LocalSystemPoint.IsJoined.isLinked`: joined bundles with connection.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands.BunG

universe w u

namespace ClassicalLanglands

/-- Linked members are linked the other way round. -/
theorem IsLinked.symm {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B} {a b : 𝒳}
    (h : IsLinked p a b) (ha : Nonempty (p.obj a).left) : IsLinked p b a := by
  suffices IsLinked p b a ∧ Nonempty (p.obj b).left from this.1
  induction h with
  | refl => exact ⟨.refl, ha⟩
  | tail _ h ih =>
    obtain ⟨hb, t, ht, m, n⟩ := h
    exact ⟨ih.1.head ⟨ih.2, t, ht, n, m⟩, hb⟩

/-- Joined bundles with connection have linked bundles. -/
theorem LocalSystemPoint.IsJoined.isLinked {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {σ τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    [Nontrivial τ.toBunPoint.algebra] (h : σ.IsJoined τ) :
    IsLinked Bun.toBase (bunOfPoint σ.toBunPoint) (bunOfPoint τ.toBunPoint) := by
  obtain ⟨U, hU, -, ⟨m⟩, ⟨n⟩⟩ := h
  exact .single ⟨inferInstanceAs (Nonempty (PrimeSpectrum τ.toBunPoint.algebra)),
    bunOfPoint U.toBunPoint,
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum U.toBunPoint.algebra)),
    ⟨⟨(algSpec (CommRingCat.of k)).map m.toBunHom.map.op, m.toBunHom.torsor⟩⟩,
    ⟨⟨(algSpec (CommRingCat.of k)).map n.toBunHom.map.op, n.toBunHom.torsor⟩⟩⟩

end ClassicalLanglands
