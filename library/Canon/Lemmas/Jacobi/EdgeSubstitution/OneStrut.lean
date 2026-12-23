/-
A two-legged series put into the strut.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Product
import Canon.Lemmas.Jacobi.StrutPairing

/-!
# A two-legged series put into the strut

The strut has degree one, so it is cut once, and the series takes its place.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram GradedCompletion

variable (k : Type*) [Field k] [CharZero k]

/-- Gluing a diagram with two legs to the second ends of two struts gives the diagram, in two
ways. -/
theorem cutPairing_struts (C : TangleDiagram Unit) (hC : Fintype.card C.L = 2) :
    cutPairing k (fun _ : Unit => SiteKind.asterisk)
        (of k _ (struts (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0) Sum.inl_ne_inr 2))
        (atChord k 0 (of k _ C)) = (2 : k) • of k (fun _ : Unit => SiteKind.asterisk) C := by
  classical
  set κ : Unit ⊕ Colour 1 → SiteKind :=
    cutKinds (fun _ : Unit => SiteKind.asterisk) 1 SiteKind.asterisk with hκ
  obtain ⟨f, hf⟩ : ∃ f : TangleSpace k κ →ₗ[k] TangleSpace k (fun _ : Unit => SiteKind.asterisk),
      ∀ F, f (of k κ F) = F.skeletonClass k κ :=
    ⟨TangleSpace.skeletonPart k κ fun y => (cutKinds_inr _ y).imp_right And.left,
      fun F => skeletonPart_of k κ _ F⟩
  have hone : ∀ x : TangleSpace k κ,
      cutPairing k (fun _ : Unit => SiteKind.asterisk) x 1 = f x := fun x => by
    induction x using TangleSpace.induction_on with
    | h0 => rw [map_zero, LinearMap.zero_apply, map_zero]
    | hadd a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb]
    | hsmul r a ha => rw [map_smul, LinearMap.smul_apply, map_smul, ha]
    | hof F => exact (cutPairing_one k _ F).trans (hf F).symm
  have hfree : ∀ x : TangleSpace k κ, f (legFree κ (Sum.inr 0) (Or.inl rfl) x) = f x := fun x => by
    refine LinearMap.congr_fun (f := f.comp (legFree κ (Sum.inr 0) (Or.inl rfl)))
      (hom_ext fun C => ?_) x
    rw [LinearMap.comp_apply, legFree_of]
    split_ifs with h
    · rfl
    · rw [map_zero, hf, skeletonClass, dif_neg fun h' => h (h' 0)]
      rfl
  rw [← mul_one (atChord k 0 (of k _ C)), ← cutPairing_diffOp]
  refine (hone _).trans ((hfree _).symm.trans ?_)
  rw [legFree_diffOp_struts, if_pos hC.symm, map_list_sum, List.map_map]
  have hterm : ∀ l ∈ (C.legs ()).permutations,
      (f ∘ fun l => of k κ ((C.setLegs () l).placeAt (Sum.inl ()))) l = of k _ C := fun l hl => by
    have hl' : l.Perm (C.legs ()) := List.mem_permutations.mp hl
    have h0 : ∀ z, ((C.setLegs () l).placeAt (Sum.inl () : Unit ⊕ Colour 1)).numLegs
        (Sum.inr z) = 0 := fun z => by
      rw [numLegs, placeAt_legs_of_ne _ _ Sum.inr_ne_inl]
      rfl
    refine (hf _).trans ((dif_pos h0).trans ?_)
    refine of_iso (k := k) (κ := fun _ : Unit => SiteKind.asterisk) (D := C)
      ⟨Equiv.refl _, Equiv.refl _, Diagram.eq_map_sumCongr_refl _, fun u => ?_⟩
    have e : ((C.setLegs () l).placeAt (Sum.inl () : Unit ⊕ Colour 1)).legs (Sum.inl u) = l :=
      (placeAt_legs_self _ _).trans (setLegs_legs_self C hl')
    exact (List.Perm.of_eq e).trans (hl'.trans (List.Perm.of_eq (List.map_id _).symm))
  have hlen : (C.legs ()).length = 2 := C.numLegs_unit.trans hC
  rw [List.map_congr_left hterm, List.map_const', List.sum_replicate, List.length_permutations,
    hlen, Nat.factorial_two, ← Nat.cast_smul_eq_nsmul k, Nat.cast_two]

/-- The strut has one cut. -/
theorem isSpreadByDegree_strut : SmallDiagram.strut.graph.IsSpreadByDegree
    fun _ : Fin 1 => (Sum.inr 0 : HalfEdge Empty (Fin 2)) := by
  intro a
  have h : ∀ b, SmallDiagram.strut.graph.Linked a b := SmallDiagram.connected_strut.2 a
  have e : Nat.card (SmallDiagram.strut.V ⊕ SmallDiagram.strut.L) = 2 :=
    Nat.card_eq_fintype_card (α := Empty ⊕ Fin 2)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => h _),
    Nat.card_congr (Equiv.subtypeUnivEquiv h), e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The strut cut once is two struts. -/
theorem iso_cutDiagram_strut (κ : Unit → SiteKind) :
    TangleDiagram.Iso (cutKinds κ 1 SiteKind.asterisk)
      (struts (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0) Sum.inl_ne_inr 2)
      (SmallDiagram.strut.cutDiagram (fun _ : Fin 1 => (Sum.inr 0 : HalfEdge Empty (Fin 2)))
        (List.nodup_finRange 1)) := by
  let g : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 1 × Fin 2 :=
    Equiv.sumCongr (Equiv.refl _) (Fin.revPerm.trans (Equiv.uniqueProd (Fin 2) (Fin 1)).symm)
  refine Iso.of_pair (Equiv.refl Empty) g ?_ ?_
  · rintro (⟨v, _⟩ | l | l)
    · exact v.elim
    · fin_cases l <;> rfl
    · fin_cases l <;> rfl
  · rintro (u | i)
    · exact SiteKind.SameLegs.of_eq _ rfl
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact List.Perm.swap (Sum.inr (0, 1) : Fin 2 ⊕ Fin 1 × Fin 2) (Sum.inr (0, 0)) []

variable {k} {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}

/-- **The strut is replaced by the series.** -/
theorem edgeInserted_strut (hβ : IsTwoLegged k β) (N : ℕ) :
    edgeInserted k β (fun _ => SiteKind.asterisk) N SmallDiagram.strut = component _ N β := by
  have key : ∀ y ∈ Submodule.span k {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧
      Fintype.card D.L = 2 ∧ D.degree = N ∧ y = of k (fun _ : Unit => SiteKind.asterisk) D},
      cutPairing k (fun _ : Unit => SiteKind.asterisk)
        (of k _ (struts (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0) Sum.inl_ne_inr 2))
        (atChord k 0 y) = (2 : k) • y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, -, hD, -, rfl⟩ := hy
      exact cutPairing_struts k D hD
    | zero => rw [map_zero, map_zero, smul_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, smul_add]
    | smul r a _ ha => rw [map_smul, map_smul, ha, smul_comm]
  rw [edgeInserted_eq k β _ N isSpreadByDegree_strut, seriesAtCuts,
    Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton, List.ofFn_succ, List.ofFn_zero,
    List.prod_singleton, Matrix.cons_val_zero,
    pow_one]
  refine (congrArg _ ((congrArg (fun x => cutPairing k (fun _ : Unit => SiteKind.asterisk) x _)
    (of_iso (iso_cutDiagram_strut fun _ => SiteKind.asterisk))).trans (key _ (hβ N)))).trans ?_
  rw [inv_smul_smul₀ (two_ne_zero' k)]

/-- **The edge substitution puts the series in the place of the strut.** -/
theorem IsEdgeInsertion.map_openStrut
    {Ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hΨ : IsEdgeInsertion k β Ψ) (hβ : IsTwoLegged k β) : Ψ (openStrut k) = β := by
  rw [(isEdgeInsertion_iff hβ).mp hΨ]
  exact GradedCompletion.ext fun N =>
    (component_edgeMap_of hβ SmallDiagram.strut N).trans (edgeInserted_strut hβ N)

/-- **The edge substitution puts the series in the place of each strut.** -/
theorem IsEdgeInsertion.map_openStrut_mul
    {Ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hΨ : IsEdgeInsertion k β Ψ) (hβ : IsTwoLegged k β)
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    Ψ (openStrut k * x) = β * Ψ x := by
  conv_rhs => rw [← hΨ.map_openStrut hβ]
  rw [(isEdgeInsertion_iff hβ).mp hΨ, edgeMap_mul]

end Jacobi

end
