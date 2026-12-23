import Canon.Lemmas.Jacobi.PBW.Telescope
import Canon.Lemmas.Jacobi.SmallDiagrams

/-!
# Deleting the line of a diagram with few external vertices

A diagram on a directed line becomes a Chinese character when the line is deleted. On the
formal combinations of diagrams this is a linear map to the space `B` of Chinese characters; it
respects the AS and IHX relations and the identification of isomorphic diagrams, but not the STU
relations. Among the diagrams with at most one external vertex there are no STU relations, so
there the map vanishes on all the relations between diagrams on a directed line.

## Main definitions

* `Jacobi.deleteLine k m`: deleting the line, on the combinations of the diagrams with at most
  `m` external vertices.

## Main statements

* `Jacobi.deleteLine_one_eq_zero_of_mem_relators`: deleting the line vanishes on the relations
  between diagrams with at most one external vertex on a directed line.
* `Jacobi.of_fuseAt_strut`: the Chinese character of the chord with its two ends merged, a loop
  on a stem, is zero.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Finsupp SmallDiagram

variable (k : Type*) [Field k]

/-- Deleting the line: the linear map that sends a diagram with at most `m` external vertices on
a directed line to the class of its Chinese character in `B`. -/
def deleteLine (m : ℕ) : formalLegsLE k m →ₗ[k] OpenSpace k :=
  (TangleSpace.mk k (fun _ : Unit => SiteKind.asterisk)).domRestrict (formalLegsLE k m)

/-- The value of the map on a diagram is the class of its Chinese character. -/
theorem deleteLine_single {m : ℕ} (D : TangleDiagram Unit)
    (h : single D (1 : k) ∈ formalLegsLE k m) :
    deleteLine k m ⟨single D 1, h⟩ = of k (fun _ : Unit => SiteKind.asterisk) D :=
  rfl

/-- Deleting the line vanishes on the relations between diagrams on a directed line in which no
diagram has more than one external vertex: such a relation is not an STU relation, and the other
relations hold for Chinese characters. -/
theorem deleteLine_one_eq_zero_of_mem_relators (x : TangleDiagram Unit →₀ k)
    (hx : x ∈ formalLegsLE k 1)
    (hr : x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval)) :
    deleteLine k 1 ⟨x, hx⟩ = 0 := by
  change TangleSpace.mk k (fun _ : Unit => SiteKind.asterisk) x = 0
  rcases hr with (((⟨D, E, hDE, rfl⟩ | ⟨D, v, i, j, hij, rfl⟩) | ⟨D, v, w, hg, hvw, rfl⟩) |
    ⟨D, s, l₁, l₂, p, q, hpq, -, hl, rfl⟩) | ⟨D, s, t, ℓ, hs, -⟩
  · obtain ⟨f, g, hfg, hlegs⟩ := hDE
    refine mk_eq_zero_of_mem
      (Or.inl (Or.inl (Or.inl (Or.inl ⟨D, E, ⟨f, g, hfg, fun s => ?_⟩, rfl⟩))))
    have h1 : E.legs s = (D.legs s).map g := hlegs s
    change (E.legs s).Perm ((D.legs s).map g)
    rw [h1]
  · exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inl (Or.inr ⟨D, v, i, j, hij, rfl⟩))))
  · exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inr ⟨D, v, w, hg, hvw, rfl⟩)))
  · exfalso
    cases s
    have h2 : ¬ D.numLegs () ≤ 1 := by
      change ¬ (D.legs ()).length ≤ 1
      rw [hl, List.length_append, List.length_cons, List.length_cons]
      omega
    refine h2 (numLegs_le_of_mem_support hx (Finsupp.mem_support_iff.mpr ?_))
    have hF : D.fuse p q hpq ≠ D := fun e => by
      have h3 := numLegs_fuse_add_one D p q hpq (D.mem_legs_unit q)
      rw [e] at h3
      omega
    have hP : D.permLegs (Equiv.swap p q) ≠ D := fun e => by
      have hh : HEq (D.permLegs (Equiv.swap p q)).legs D.legs := TangleSpace.heq_legs e
      have h3 : (D.legs ()).map (Equiv.swap p q) = D.legs () := congrFun (eq_of_heq hh) ()
      rw [hl] at h3
      have h4 := congrArg (fun l : List D.L => l[l₁.length]?) h3
      simp at h4
      exact hpq h4.symm
    rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_of_ne hF.symm,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hP.symm]
    simp
  · cases hs

/-- The two legs of the strut. -/
theorem zero_ne_one_fin_two : (0 : Fin 2) ≠ 1 := by decide

/-- The chord with its two ends merged is a loop on a stem; exchanging the two half-edges of
the loop at its vertex does not change the diagram. -/
theorem iso_fuse_strut_swapSlots :
    Iso (fun _ : Unit => SiteKind.asterisk)
      (strut.fuse (0 : Fin 2) (1 : Fin 2) zero_ne_one_fin_two)
      ((strut.fuse (0 : Fin 2) (1 : Fin 2) zero_ne_one_fin_two).swapSlots none 1 2) := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · rcases v with _ | v
      · fin_cases i <;> rfl
      · exact v.elim
    · obtain ⟨l, hl⟩ := l
      fin_cases l
      · rfl
      · exact absurd rfl hl
  · exact List.Perm.of_eq (List.map_id _).symm

/-- The Chinese character of the chord with its two ends merged, a loop on a stem, is zero in
`B`: by AS it is its own negative. -/
theorem of_fuseAt_strut [CharZero k] :
    of k (fun _ : Unit => SiteKind.asterisk) (strut.fuseAt 0) = 0 := by
  have e : strut.fuseAt 0 = strut.fuse (0 : Fin 2) (1 : Fin 2) zero_ne_one_fin_two := rfl
  have h1 := of_swapSlots (k := k) (κ := fun _ : Unit => SiteKind.asterisk)
    (strut.fuse (0 : Fin 2) (1 : Fin 2) zero_ne_one_fin_two) none (i := 1) (j := 2) (by decide)
  have h2 := of_iso (k := k) iso_fuse_strut_swapSlots
  rw [h1] at h2
  have h3 : (2 : k) • of k (fun _ : Unit => SiteKind.asterisk)
      (strut.fuse (0 : Fin 2) (1 : Fin 2) zero_ne_one_fin_two) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← neg_neg (of k (fun _ : Unit => SiteKind.asterisk)
      (strut.fuse (0 : Fin 2) (1 : Fin 2) zero_ne_one_fin_two))]
    rw [h2]
    exact neg_add_cancel _
  rw [e]
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- The two permutations of two places. -/
theorem perm_fin_two_eq (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  revert π
  decide

/-- Deleting the line sends the telescoping sum of every word for the chord to zero: the sum
depends only on the permutation that the word presents, the empty word gives zero and the letter
`U_1` gives the loop on a stem. -/
theorem deleteLine_telescope_strut [CharZero k] (w : List (Fin 1)) :
    deleteLine k 1 ⟨telescope k strut (w.map Fin.val), telescope_mem k strut rfl w⟩ = 0 := by
  rcases perm_fin_two_eq (placePerm w) with h | h
  · rw [apply_telescope_eq_of_placePerm_eq (deleteLine k 1)
      (deleteLine_one_eq_zero_of_mem_relators k) strut rfl w [] h]
    exact map_zero _
  · have h' : placePerm w = placePerm [(0 : Fin 1)] := h.trans (mul_one _).symm
    rw [apply_telescope_eq_of_placePerm_eq (deleteLine k 1)
      (deleteLine_one_eq_zero_of_mem_relators k) strut rfl w [0] h']
    have e : (⟨telescope k strut ([(0 : Fin 1)].map Fin.val), telescope_mem k strut rfl [0]⟩ :
        formalLegsLE k 1) = ⟨single (strut.fuseAt 0) 1,
          single_mem_formalLegsLE (numLegs_fuseAt_le (D := strut) rfl 0)⟩ :=
      Subtype.ext (add_zero _)
    rw [e, deleteLine_single]
    exact of_fuseAt_strut k

variable {k} in
/-- A diagram and the diagram with two neighbouring external vertices exchanged have the same
Chinese character. -/
theorem of_swapAt_asterisk (D : TangleDiagram Unit) (i : ℕ) :
    of k (fun _ : Unit => SiteKind.asterisk) (D.swapAt i) =
      of k (fun _ : Unit => SiteKind.asterisk) D := by
  by_cases h : i + 1 < (D.legs ()).length
  · rw [swapAt_of_lt D h, permLegs_eq_setLegs]
    exact of_iso (iso_setLegs_of_asterisk D rfl (D.map_legs_perm _))
  · exact congrArg _ (dif_neg h)

end Jacobi

end
