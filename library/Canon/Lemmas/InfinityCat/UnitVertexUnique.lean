import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.TensorUnitTransport
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Units are unique

Any two unit vertices of a symmetric monoidal infinity-category are isomorphic in the homotopy
category of its underlying infinity-category (Lurie, *Higher algebra*, 3.2.1.8).

## Main results

* `InfinityCat.IsUnitVertex.nonempty_iso`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Two unit vertices are isomorphic in the homotopy category. -/
theorem IsUnitVertex.nonempty_iso {V : SSet.{u}} {p : V ⟶ NFin.{u}} (hp : IsSymmetricMonoidal p)
    {x y : (underlying p : SSet.{u}) _⦋0⦌} (hx : IsUnitVertex p x.1) (hy : IsUnitVertex p y.1) :
    Nonempty (hoObj x ≅ hoObj y) := by
  have hq := hp.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (fibre p (NFin.pt.{u} 1) : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨U, z, hU, hUx⟩ := hx.exists_transport hp
  obtain ⟨U', z', hU', hUy⟩ := hy.exists_transport hp
  have : Quasicategory (fibre p (NFin.pt.{u} 0) : SSet.{u}) := quasicategory_fibre _ _
  have hz : AreNaturallyEquivalent (SSet.const (X := Δ[0]) z) (SSet.const z') :=
    hp.areNaturallyEquivalent_of_rho (G := fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      fun i => i.elim0
  have h₁ := hz.comp_right U
  have h₂ := (hU.areNaturallyEquivalent hq rfl hU').comp_left (SSet.const (X := Δ[0]) z')
  rw [const_comp, const_comp] at h₁
  rw [const_comp, const_comp] at h₂
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  obtain ⟨η⟩ := ((hUx Δ[0]).symm.trans (h₁.trans (h₂.trans (hUy Δ[0])))).nonempty_iso_hoFunctor
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have key : ∀ w : (underlying p : SSet.{u}) _⦋0⦌,
      (hoFunctor.map (SSet.const (X := (Δ[0] : SSet.{u})) w)).toFunctor.obj
        (Truncated.HomotopyCategory.mk pt) = hoObj w := fun w =>
    congrArg hoObj (const_app_zero w pt)
  exact ⟨eqToIso (key x).symm ≪≫ η.app (Truncated.HomotopyCategory.mk pt) ≪≫ eqToIso (key y)⟩

end InfinityCat
