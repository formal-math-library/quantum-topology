import Canon.Jacobi.Algebra
import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.Wheeling.Pairing
import Canon.Lemmas.NumberTheory.ModifiedBernoulli

/-!
# First values of the wheeling map

The wheeling map `∂_Ω` preserves the degree of diagrams, fixes the empty diagram and fixes the
strut: the terms of the wheels element of positive degree have as many trivalent vertices as
legs, the term of degree one vanishes, and gluing a diagram with two legs into both legs of the
strut leaves no leg.

## Main statements

* `Jacobi.wheelingMap_mem_degreePart`: the wheeling map preserves the degree.
* `Jacobi.wheelingMap_one`: the wheeling map fixes the unit of the algebra of open diagrams.
* `Jacobi.wheelingMap_of_strut`: the wheeling map fixes the strut.
* `Jacobi.symmetrizationAt_of_of_numLegs_le_two`: the symmetrization onto a circle does not
  change a diagram with at most two legs; in particular it carries the unit to the unit and the
  strut to the chord on the circle.
-/

noncomputable section

namespace Jacobi

open TangleDiagram GradedCompletion

namespace TangleDiagram

variable {S : Type} (C : TangleDiagram Unit) (D : TangleDiagram S)
  (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S)

/-- The operator of an open diagram `C` vanishes on a diagram `D` with at most as many legs as
`C`, when one of the two has a trivalent vertex: a gluing would use all legs of `D`, and leave a
component without legs. -/
theorem diffOp_eq_zero_of_card_le [Nonempty (C.V ⊕ D.V)]
    (h : Fintype.card D.L ≤ Fintype.card C.L) : C.diffOp k κ s D = 0 := by
  classical
  unfold diffOp
  refine Finset.sum_eq_zero fun φ _ => dif_neg fun hφ => ?_
  have h1 := card_L_glueInto C D φ hφ.2
  have h0 : Fintype.card (C.glueInto D φ hφ.2).L = 0 := by omega
  obtain ⟨hv, -, hlink⟩ := hφ.2
  obtain ⟨v⟩ := ‹Nonempty (C.V ⊕ D.V)›
  obtain ⟨l, -⟩ := hlink v
  exact (Fintype.card_eq_zero_iff.mp h0).false l

end TangleDiagram

section general

variable (k : Type*) [Field k] [CharZero k] {S : Type} {κ : S → SiteKind} (s : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)

/-- The operator of a combination of diagrams with as many trivalent vertices as legs preserves
the degree. -/
theorem diffOp_apply_mem_degreePart {d n : ℕ} {c : OpenSpace k}
    (hc : c ∈ OpenSpace.balancedPart k d) {x : TangleSpace k κ}
    (hx : x ∈ TangleSpace.degreePart k κ n) :
    diffOp k s hs c x ∈ TangleSpace.degreePart k κ n := by
  have h1 : TangleSpace.degreePart k κ n
      ≤ (TangleSpace.degreePart k κ n).comap (diffOp k s hs c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine OpenSpace.balancedPart_le_comap ((diffOp k s hs).flip (TangleSpace.of k κ D))
      (TangleSpace.degreePart k κ n) d (fun C hV hL => ?_) hc
    rw [LinearMap.flip_apply, diffOp_of_of, ← hD]
    exact TangleDiagram.diffOp_mem_degreePart C D k κ s (hV.trans hL.symm)
  exact h1 hx

/-- The value of the wheeling map on the class of a diagram: the sum of the operators of the
terms of the wheels element of degree at most the number of legs of the diagram at the site. -/
theorem wheelingMap_of (D : TangleDiagram S) :
    wheelingMap k s hs (TangleSpace.of k κ D)
      = ∑ d ∈ Finset.range (D.numLegs s + 1),
          diffOp k s hs (component _ d (wheelsElement k)) (TangleSpace.of k κ D) := by
  rw [wheelingMap, TangleSpace.lift_of, wheelsOperator, LinearMap.sum_apply]

/-- The wheeling map preserves the degree of diagrams. -/
theorem wheelingMap_mem_degreePart {n : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ TangleSpace.degreePart k κ n) :
    wheelingMap k s hs x ∈ TangleSpace.degreePart k κ n := by
  have h1 : TangleSpace.degreePart k κ n
      ≤ (TangleSpace.degreePart k κ n).comap (wheelingMap k s hs) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, wheelingMap_of]
    refine Submodule.sum_mem _ fun d _ => ?_
    exact diffOp_apply_mem_degreePart k s hs (component_wheelsElement_mem_balancedPart k d)
      (hD ▸ TangleSpace.of_mem_degreePart k κ D)
  exact h1 hx

/-- The term of degree zero of the wheels element is the unit. -/
theorem component_zero_wheelsElement : component _ 0 (wheelsElement k) = 1 := by
  obtain ⟨P, hΩ, -, -, -⟩ := exists_wheelsElement_eq_exp k
  rw [hΩ, component_zero_exp]

/-- The term of degree one of the wheels element vanishes. -/
theorem component_one_wheelsElement : component _ 1 (wheelsElement k) = 0 := by
  obtain ⟨P, hΩ, -, -, hP⟩ := exists_wheelsElement_eq_exp k
  rw [hΩ, component_one_exp, hP, modifiedBernoulli_one, map_zero, zero_smul]

end general

section values

variable (k : Type*) [Field k] [CharZero k]

/-- The wheeling map fixes the unit of the algebra of open diagrams, the class of the empty
diagram. -/
theorem wheelingMap_one : wheelingMap k () (Or.inl rfl) (1 : OpenSpace k) = 1 := by
  have h : (TangleDiagram.empty Unit).numLegs () = 0 := rfl
  rw [OpenSpace.one_def, wheelingMap_of, h, Finset.sum_range_one, component_zero_wheelsElement,
    diffOp_one_eq_id, LinearMap.id_apply]

/-- The wheeling map fixes the strut: the term of degree one of the wheels element vanishes,
and the term of degree two, glued into both legs of the strut, leaves no leg. -/
theorem wheelingMap_of_strut :
    wheelingMap k () (Or.inl rfl) (TangleSpace.of k _ SmallDiagram.strut)
      = TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut := by
  have h : SmallDiagram.strut.numLegs () = 2 := rfl
  have h2 : diffOp k () (Or.inl rfl) (component _ 2 (wheelsElement k))
      (TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut) = 0 := by
    have key := OpenSpace.balancedPart_le_comap
      ((diffOp k () (Or.inl rfl)).flip
        (TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut)) ⊥ 2
      (fun C hV hL => by
        rw [LinearMap.flip_apply, diffOp_of_of, Submodule.mem_bot]
        have hne : Nonempty (C.V ⊕ SmallDiagram.strut.V) :=
          ⟨Sum.inl (Fintype.card_pos_iff.mp (by omega)).some⟩
        refine TangleDiagram.diffOp_eq_zero_of_card_le C SmallDiagram.strut k _ () ?_
        rw [hL]
        exact (Fintype.card_fin 2).le)
    exact (Submodule.mem_bot k).mp (key (component_wheelsElement_mem_balancedPart k 2))
  rw [wheelingMap_of, h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    component_zero_wheelsElement, component_one_wheelsElement, diffOp_one_eq_id,
    LinearMap.id_apply, map_zero, LinearMap.zero_apply, h2, add_zero, add_zero]

end values

section symmetrization

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] {s : S}
  {κ κ' : S → SiteKind}

/-- On the class of a diagram with at most two legs at the site, the symmetrization onto a
circle is the class of the same diagram: all orders of at most two legs along a circle give
identified diagrams. -/
theorem symmetrizationAt_of_of_numLegs_le_two
    (hs : (κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (D : TangleDiagram S) (h : D.numLegs s ≤ 2) :
    symmetrizationAt k s κ κ' (Or.inr hs) hκ (TangleSpace.of k κ D) = TangleSpace.of k κ' D := by
  have h1 : symmetrizationAt k s κ κ' (Or.inr hs) hκ (TangleSpace.of k κ D)
      = ((D.numLegs s).factorial : k)⁻¹ •
        ((D.legs s).permutations.map fun l => TangleSpace.of k κ' (D.setLegs s l)).sum :=
    TangleSpace.lift_of _ _ _ _ _ _ D
  have h2 : ((D.legs s).permutations.map fun l => TangleSpace.of k κ' (D.setLegs s l))
      = (D.legs s).permutations.map fun _ => TangleSpace.of k κ' D :=
    List.map_congr_left fun l hl =>
      TangleSpace.of_iso (Iso.setLegs_of_isRotated D hs.2 (List.mem_permutations.mp hl)
        (isRotated_of_perm_of_length_le_two (List.mem_permutations.mp hl) h))
  rw [h1, h2, List.map_const', List.sum_replicate, List.length_permutations,
    ← Nat.cast_smul_eq_nsmul k, smul_smul]
  change ((((D.legs s).length.factorial : k))⁻¹ * ((D.legs s).length.factorial : k)) • _ = _
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]

/-- The symmetrization map from open diagrams to diagrams on a circle carries the unit to the
unit: the empty diagram has no legs to order. -/
theorem symmetrizationAt_one :
    symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (1 : OpenSpace k)
      = (1 : ClosedSpace k) := by
  rw [OpenSpace.one_def, ClosedSpace.one_def]
  exact symmetrizationAt_of_of_numLegs_le_two k ⟨Or.inl rfl, rfl⟩ _ (TangleDiagram.empty Unit)
    (Nat.zero_le 2)

/-- The symmetrization of the strut is the chord on the circle: the two orders of its legs
along the circle give the same diagram. -/
theorem symmetrizationAt_of_strut :
    symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (TangleSpace.of k _ SmallDiagram.strut)
      = TangleSpace.of k (fun _ : Unit => SiteKind.circle) SmallDiagram.strut :=
  symmetrizationAt_of_of_numLegs_le_two k ⟨Or.inl rfl, rfl⟩ _ SmallDiagram.strut le_rfl

end symmetrization

end Jacobi

end
