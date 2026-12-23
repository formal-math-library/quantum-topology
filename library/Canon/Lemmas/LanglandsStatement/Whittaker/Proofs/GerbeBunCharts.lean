import Canon.ClassicalLanglands.BunDeformation.Proofs
import Canon.Lemmas.LanglandsStatement.Whittaker.BunCharts

/-!
# Smooth affine charts of the gerbe of square roots over the stack of bundles

For a connected reductive group on a smooth projective curve the gerbe of square roots of a line
on the stack of bundles has charts over smooth algebras: every point receives a map from one of
them locally for smooth maps of algebras, and they lift along square-zero thickenings, so their
coproduct with any point is formally smooth over it.

## Main results

* `LanglandsStatement.exists_smooth_gerbeCharts`: the charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **Charts of the gerbe over the stack of bundles.** There are points over smooth algebras that
lift along square-zero thickenings and from which every point receives a map locally for smooth
maps of algebras. -/
theorem exists_smooth_gerbeCharts (hG : HopfAlgebra.IsReductive k (A := H))
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) :
    ∃ (I : Type (u + 1)) (a : I → (squareRootGerbe L).obj),
      (∀ i, Algebra.Smooth k ((squareRootGerbe L).p.obj (a i))) ∧
      (∀ i, (squareRootGerbe L).HasInfinitesimalLifting (a i)) ∧
      ∀ (x : (squareRootGerbe L).obj) (p : PrimeSpectrum ((squareRootGerbe L).p.obj x)),
        ∃ (i : I) (b : (squareRootGerbe L).obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
          ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) := by
  let _ : HasDerivedCategory.{u + 1} C.left.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{u + 1} (ModuleCat.{u} (CommRingCat.of k)) :=
    HasDerivedCategory.standard _
  obtain ⟨-, -, hΔ, hd, -⟩ := bunG_isSmooth_algebraicStack_proved C H hG
  obtain ⟨ι, a, hsm, hlift, ha⟩ := exists_smooth_bunCharts hΔ hd
  obtain ⟨J, b, hb, hblift, hbase⟩ := exists_isLocallyReached_squareRootGerbe L
    (isUnit_iff_ne_zero.2 (two_ne_zero (α := k))) (P := RingHom.Smooth)
    RingHom.Smooth.stableUnderComposition (fun f hf => by
      let := f.toAlgebra
      have : Algebra.Etale _ _ := hf
      exact RingHom.smooth_algebraMap.2 inferInstance) a
  refine ⟨ULift.{u + 1} J, fun j => b j.down, fun j => ?_, fun j => ?_, fun x p => ?_⟩
  · obtain ⟨i, g, -, e, -⟩ := hbase j.down
    have : Algebra.Smooth k (a i).algebra := hsm i
    have : Algebra.Smooth k ((bunStack C
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).p.obj (a i)) := hsm i
    have : Algebra.Smooth k (Localization.Away g) := by
      have := Algebra.Etale.of_isLocalizationAway (A := Localization.Away g) g
      exact Algebra.Smooth.comp k ((bunStack C
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).p.obj (a i)) _
    exact Algebra.Smooth.of_equiv (CommAlgCat.algEquivOfIso e)
  · obtain ⟨i, g, m, e, hm⟩ := hbase j.down
    exact hblift _ ((hlift i).away m g e hm)
  · obtain ⟨c, m, hm, hp, i, hi⟩ := hb x (ha _) p
    exact ⟨⟨i⟩, c, m, hi, hm, hp⟩

end LanglandsStatement

end
