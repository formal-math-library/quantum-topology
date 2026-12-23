/-
Admissible colourings on the two sides of a lune or bubble H-move.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.PillowVertices
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Tracks

/-!
# Colourings across a lune or bubble

Across a lune or bubble H-move a class has admissible colourings on both sides which give the
same value to every kept edge: the crushing separates the ends of the edges between old vertices,
and the value of the potential at the new vertex of a bubble is free.

## Main results

* `SpineCalculus.exists_admissible_of_luneHMove`, `SpineCalculus.exists_admissible_of_bubbleHMove`.
-/

open QuantumHyperbolic (corner edgePath)
open TuraevViro RelativeModular

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {G : Type*} [AddCommGroup G] {X : Set G}
  {L L' : Set M} {H : HTriangulation M L} {H' : HTriangulation M L'}

/-- The common step: a crushing which keeps the corners at one point and whose remaining corners
form a set `W` apart from the kept ones. -/
theorem exists_admissible_of_crushesTo (hX : IsSmallSymmetric X) {keep : H.tri.Tet → H'.tri.Tet}
    (hc : CrushesTo H'.tri H.tri keep) (W : Set M)
    (hW : ∀ t a, corner H'.tri H'.quasiRegular.1 (keep t) a ∉ W)
    (hrest : ∀ t' a, corner H'.tri H'.quasiRegular.1 t' a ∈ W ∨
      ∃ t b, corner H'.tri H'.quasiRegular.1 t' a =
        corner H'.tri H'.quasiRegular.1 (keep t) b)
    (hsame : ∀ t u a b, corner H.tri H.quasiRegular.1 t a =
        corner H.tri H.quasiRegular.1 u b →
      corner H'.tri H'.quasiRegular.1 (keep t) a =
        corner H'.tri H'.quasiRegular.1 (keep u) b)
    (φ : FirstCohomologyClass M G) :
    ∃ ψ ψ' : PathCocycle M G, ψ.toClass = φ ∧ ψ'.toClass = φ ∧
      (cocycleColouring H ψ).IsAdmissible X ∧ (cocycleColouring H' ψ').IsAdmissible X ∧
      ∀ t a b, (cocycleColouring H' ψ').value (keep t) a b =
        (cocycleColouring H ψ).value t a b := by
  obtain ⟨ψ, rfl⟩ := PathCocycle.exists_toClass_eq φ
  obtain ⟨f, hf, hfv, hval⟩ := exists_map_of_crushesTo (G := G) hc
  obtain ⟨c, c', hc', hA, hA'⟩ := exists_gauge_isAdmissible_comap hX f W
    (H := H) (H' := H') (fun t' a b hab ha hb he => by
      obtain ⟨t, x, hx⟩ := (hrest t' a).resolve_left ha
      obtain ⟨u, y, hy⟩ := (hrest t' b).resolve_left hb
      rw [hx, hy, hfv, hfv] at he
      exact hab (cornerPoint_injective H'.quasiRegular t'
        (hx.trans ((hsame _ _ _ _ he).trans hy.symm))))
    ψ
  refine ⟨ψ.gauge c, ((ψ.gauge c).comap f).gauge c', by simp, ?_, hA, hA', fun t a b => ?_⟩
  · rw [PathCocycle.toClass_gauge, PathCocycle.toClass_comap_of_homotopic _ hf,
      PathCocycle.toClass_gauge]
  · rw [cocycleColouring_gauge_value, hc' _ (hW t a), hc' _ (hW t b), hval, sub_zero, add_zero]

/-- A class has admissible colourings on both sides of a lune move with the same values on the
kept edges. -/
theorem exists_admissible_of_luneHMove (hX : IsSmallSymmetric X) (m : LuneHMove H H')
    (φ : FirstCohomologyClass M G) :
    ∃ ψ ψ' : PathCocycle M G, ψ.toClass = φ ∧ ψ'.toClass = φ ∧
      (cocycleColouring H ψ).IsAdmissible X ∧ (cocycleColouring H' ψ').IsAdmissible X ∧
      ∀ t a b, (cocycleColouring H' ψ').value (m.keep t).1 a b =
        (cocycleColouring H ψ).value t a b :=
  exists_admissible_of_crushesTo hX m.crushes ∅ (fun _ _ => Set.notMem_empty _)
    (fun t' a => .inr (exists_corner_eq_of_lune H'.quasiRegular.1 m.toZeroTwoMove t' a))
    (fun _ _ _ _ h =>
      corner_keep_of_lune H.quasiRegular.1 H'.quasiRegular.1 m.toZeroTwoMove h)
    φ

/-- A class has admissible colourings on both sides of a bubble move with the same values on the
kept edges. -/
theorem exists_admissible_of_bubbleHMove (hX : IsSmallSymmetric X) (m : BubbleHMove H H')
    (φ : FirstCohomologyClass M G) :
    ∃ ψ ψ' : PathCocycle M G, ψ.toClass = φ ∧ ψ'.toClass = φ ∧
      (cocycleColouring H ψ).IsAdmissible X ∧ (cocycleColouring H' ψ').IsAdmissible X ∧
      ∀ t a b, (cocycleColouring H' ψ').value (m.keep t).1 a b =
        (cocycleColouring H ψ).value t a b :=
  exists_admissible_of_crushesTo hX m.crushes
    {corner H'.tri H'.quasiRegular.1 (m.pillow 0) (m.label 0 3)}
    (fun t a => corner_keep_ne_of_bubble H'.quasiRegular.1 m.toBubbleMove t a)
    (fun t' a => exists_corner_eq_of_bubble H'.quasiRegular.1 m.toBubbleMove t' a)
    (fun _ _ _ _ h =>
      corner_keep_of_bubble H.quasiRegular.1 H'.quasiRegular.1 m.toBubbleMove h)
    φ

end SpineCalculus
