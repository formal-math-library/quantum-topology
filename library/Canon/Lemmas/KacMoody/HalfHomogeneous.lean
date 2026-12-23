/-
Homogeneity of the relations of Rouquier's monoidal category of quiver Hecke algebras.
-/
import Canon.KacMoody.Grading
import Canon.Lemmas.KacMoody.Half

/-!
# The relations of the category `B` are homogeneous

* `KacMoody.halfRel_homogeneous`: the quiver Hecke relations of `B` are homogeneous for the
  degrees of a symmetric form for which `Q` is homogeneous.
-/

universe u w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {k : Type w} [CommRing k]

/-- The quiver Hecke relations of `B` are homogeneous for the degrees `KacMoody.halfDeg` of a
symmetric form `c`, when `Q` is homogeneous for `c`. -/
theorem halfRel_homogeneous (c : I → I → ℤ) (hc : ∀ s t, c s t = c t s)
    {Q : I → I → MvPolynomial (Fin 2) k} (hQ : KLRAlgebra.IsHomogeneous c Q) (x y : List I)
    {ρ : PreCell k I (HalfGen I)} (hρ : ρ ∈ halfRel k Q x y) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k (halfDeg c) n := by
  rcases hρ with ⟨s, t, hst, -, -, rfl⟩ | ⟨s, -, -, rfl⟩ | ⟨s, t, -, -, -, rfl⟩ |
    ⟨s, t, -, -, -, rfl⟩ | ⟨s, -, -, rfl⟩ | ⟨s, -, -, rfl⟩ | ⟨s, t, u, -, -, -, rfl⟩ |
    ⟨s, t, hst, -, -, rfl⟩
  · exact ⟨_, sub_mem (mul_mem_homogeneousPart (halfCross_mem_homogeneousPart c [] s t [])
      (halfCross_mem_homogeneousPart c [] t s []))
      (evalTwo_mem_homogeneousPart _ (halfDot_mem_homogeneousPart c [] s [t])
        (halfDot_mem_homogeneousPart c [s] t [])
        (fun m hm => (hQ s t hst m hm).trans (by ring)))⟩
  · exact ⟨_, mul_mem_homogeneousPart (halfCross_mem_homogeneousPart c [] s s [])
      (halfCross_mem_homogeneousPart c [] s s [])⟩
  · exact ⟨_, sub_mem (mul_mem_homogeneousPart (halfDot_mem_homogeneousPart c [] s [t])
      (halfCross_mem_homogeneousPart c [] s t []))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (halfCross_mem_homogeneousPart c [] s t []) (halfDot_mem_homogeneousPart c [t] s []))
        (add_comm _ _))⟩
  · exact ⟨_, sub_mem (mul_mem_homogeneousPart (halfDot_mem_homogeneousPart c [s] t [])
      (halfCross_mem_homogeneousPart c [] s t []))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (halfCross_mem_homogeneousPart c [] s t []) (halfDot_mem_homogeneousPart c [] t [s]))
        (add_comm _ _))⟩
  · exact ⟨0, sub_mem (sub_mem
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (halfDot_mem_homogeneousPart c [] s [s]) (halfCross_mem_homogeneousPart c [] s s []))
        (by ring))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (halfCross_mem_homogeneousPart c [] s s []) (halfDot_mem_homogeneousPart c [s] s []))
        (by ring))) one_mem_homogeneousPart⟩
  · exact ⟨0, add_mem (sub_mem
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (halfDot_mem_homogeneousPart c [s] s []) (halfCross_mem_homogeneousPart c [] s s []))
        (by ring))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (halfCross_mem_homogeneousPart c [] s s []) (halfDot_mem_homogeneousPart c [] s [s]))
        (by ring))) one_mem_homogeneousPart⟩
  · exact ⟨_, sub_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (halfCross_mem_homogeneousPart c [] s t [u]) (halfCross_mem_homogeneousPart c [t] s u []))
      (halfCross_mem_homogeneousPart c [] t u [s]))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (halfCross_mem_homogeneousPart c [s] t u []) (halfCross_mem_homogeneousPart c [] s u [t]))
        (halfCross_mem_homogeneousPart c [u] s t [])) (by ring))⟩
  · exact ⟨_, sub_mem (sub_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (halfCross_mem_homogeneousPart c [] s t [s]) (halfCross_mem_homogeneousPart c [t] s s []))
      (halfCross_mem_homogeneousPart c [] t s [s]))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (halfCross_mem_homogeneousPart c [s] t s []) (halfCross_mem_homogeneousPart c [] s s [t]))
        (halfCross_mem_homogeneousPart c [s] s t [])) (by ring)))
      (mem_homogeneousPart_of_eq (divDiff_mem_homogeneousPart _
        (halfDot_mem_homogeneousPart c [] s [t, s]) (halfDot_mem_homogeneousPart c [s] t [s])
        (halfDot_mem_homogeneousPart c [s, t] s []) (hQ s t hst))
        (by rw [hc t s]; ring))⟩

end KacMoody
