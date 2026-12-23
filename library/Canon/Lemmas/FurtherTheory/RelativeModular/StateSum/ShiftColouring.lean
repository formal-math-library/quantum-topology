/-
Colourings of an H-triangulation that differ by a coboundary, on its complex.
-/
import Canon.Lemmas.SpineCalculus.PathCocycle
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ToTetComplex

/-!
# Coboundaries on the complex of an H-triangulation

Colourings that differ by the coboundary of a function of the points give colourings of the
complex that differ by the shift by its values at the vertices.

## Main results

* `SpineCalculus.toColouring_eq_shift`
-/

open QuantumHyperbolic (corner edgePath)
open TuraevViro
open scoped Manifold

universe w₁

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {L : Set M} (H : HTriangulation M L)
  {π : H.tri.Tet → Equiv.Perm (Fin 4)} (hπ : H.tri.IsPositiveNumbering o π)
  {G : Type w₁} [AddCommGroup G] {Φ Φ' : H.Colouring G}

/-- A colouring changed by the coboundary of a function of the points changes on the complex by
the shift by its values at the vertices. -/
theorem toColouring_eq_shift (g : M → G)
    (h : ∀ t a b, Φ'.value t a b = Φ.value t a b +
      (g (corner H.tri H.quasiRegular.1 t b) - g (corner H.tri H.quasiRegular.1 t a))) :
    toColouring H Φ' hπ = (toColouring H Φ hπ).shift fun v => g v := by
  classical
  have hvalue : (toColouring H Φ' hπ).value =
      ((toColouring H Φ hπ).shift fun v => g v).value := by
    funext e v
    show (toColouring H Φ' hπ).value e v = (toColouring H Φ hπ).value e v +
      g ((toTetComplex H hπ).otherEnd e v : cornerSet H) - g v
    by_cases hv : v ∈ (toTetComplex H hπ).ends e
    · obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
      have he : (toTetComplex H hπ).ends (edgeOf H.tri t a b) = _ := vertexEnds_edgeOf H hab
      rw [he, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · rw [TetComplex.otherEnd_eq he (TetComplex.ends_ne he), toColouring_value H Φ' hπ t hab,
          toColouring_value H Φ hπ t hab, h, add_sub_assoc]
        rfl
      · rw [TetComplex.otherEnd_eq (he.trans Sym2.eq_swap) (TetComplex.ends_ne he).symm,
          ← edgeOf_swap, toColouring_value H Φ' hπ t hab.symm, toColouring_value H Φ hπ t hab.symm,
          h, add_sub_assoc]
        rfl
    · rw [TetComplex.otherEnd, dif_neg hv, add_sub_cancel_right]
      obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
      have hz : ∀ Ψ : H.Colouring G, (toColouring H Ψ hπ).value (edgeOf H.tri t a b) v = 0 := by
        intro Ψ
        show Quot.lift (degreeAt H Ψ) (fun _ _ => degreeAt_eq H Ψ) (edgeOf H.tri t a b) v = 0
        rw [edgeOf_eq hab]
        refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => if_neg fun hxy => hv ?_
        rw [show (toTetComplex H hπ).ends (edgeOf H.tri t a b) = _ from vertexEnds_edgeOf H hab,
          Sym2.mem_iff]
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Or.inl (Subtype.ext hxy.2.symm)
        · obtain rfl := Finset.mem_singleton.1 hx
          exact Or.inr (Subtype.ext hxy.2.symm)
      rw [hz, hz]
  generalize toColouring H Φ' hπ = A at hvalue ⊢
  generalize (toColouring H Φ hπ).shift (fun v => g v) = B at hvalue ⊢
  cases A; cases B; cases hvalue
  rfl

end SpineCalculus
