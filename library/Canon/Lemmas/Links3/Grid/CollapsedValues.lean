/-
The collapsed grid homology of knots and of the unknot.
-/
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Links3.Grid.CollapsedGrading

/-!
# Values of the collapsed grid homology

With one chosen `O` nothing is identified, and the collapsed grid homology is the minus grid
homology. For the unknot it is free of rank one over the polynomial ring in one variable.

## Main results

* `Published3.Grid.exists_collapsedHomology_addEquiv_minusHomology`: the case of one `O`.
* `Published3.Grid.unknotTwo_exists_bijective_smul`: the unknot.
-/

namespace Published3

namespace Grid

open MvPolynomial

variable {n : ℕ}

/-- Isomorphic complexes have isomorphic homology. -/
theorem nonempty_endHomology_congr {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {d : V →ₗ[R] V} {d' : W →ₗ[R] W} (e : V ≃ₗ[R] W)
    (he : ∀ v, e (d v) = d' (e v)) :
    Nonempty (Grid.endHomology d ≃ₗ[R] Grid.endHomology d') := by
  have hmap : (LinearMap.ker d).map (e : V →ₗ[R] W) = LinearMap.ker d' := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    simp [← he]
  refine ⟨Submodule.Quotient.equiv _ _
    ((e.submoduleMap (LinearMap.ker d)).trans (LinearEquiv.ofEq _ _ hmap)) ?_⟩
  ext ⟨w, hw⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩
    have h1 : e a = e v := congrArg Subtype.val h
    exact ⟨e b, by rw [← he, hb]; exact h1⟩
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := e.surjective b
    have h1 : d b = v := e.injective ((he b).trans hb)
    have h2 : d v = 0 := e.injective (by rw [he, map_zero]; exact hw)
    exact ⟨⟨v, h2⟩, ⟨b, h1⟩, rfl⟩

/-- **With one chosen `O` the collapsed grid homology is the minus grid homology**, on which the
variable `U` acts as the variable of this `O`. -/
theorem exists_collapsedHomology_addEquiv_minusHomology (G : Grid.Diagram n)
    (marked : Fin 1 → Fin n) :
    ∃ e : collapsedHomology G marked ≃+ G.minusHomology (ZMod 2) fun _ => 1,
      ∀ (p : Polynomial (ZMod 2)) (ξ : collapsedHomology G marked),
        e (p • ξ) = Polynomial.aeval (X (marked 0) : MvPolynomial (Fin n) (ZMod 2)) p • e ξ := by
  obtain ⟨e⟩ := nonempty_endHomology_congr (d := collapsedDifferential G marked)
    (d' := G.minusDifferential (ZMod 2) fun _ => 1)
    (Submodule.quotEquivOfEqBot _ (collapseRelations_one marked)) (fun v => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      rfl)
  exact ⟨e.toAddEquiv, fun p (ξ : Grid.endHomology (collapsedDifferential G marked)) =>
    e.map_smul (Polynomial.aeval (X (marked 0) : MvPolynomial (Fin n) (ZMod 2)) p) ξ⟩

/-- The differential of the unblocked grid complex of the diagram of the unknot of grid number two.
-/
theorem unknotTwo_minusDifferential (c : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    Grid.Diagram.unknotTwo.minusDifferential (ZMod 2) (fun _ => 1) c =
      Finsupp.single (Equiv.swap 0 1) (c 1 * (X 0 + X 1)) := by
  obtain ⟨ε₀, ε₁, h⟩ := Grid.Diagram.unknotTwo_exists_gradedDifferential_eq (ZMod 2) fun _ => 1
  have hε : ∀ ε : ℤˣ, ((ε : ℤ) : MvPolynomial (Fin 2) (ZMod 2)) = 1 := fun ε => by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, CharTwo.neg_eq]
  rw [Grid.Diagram.unknotTwo.minusDifferential_eq (ZMod 2) _
      (Grid.isSignFunction_of_two_eq_zero (by decide) _),
    h, hε, hε, one_mul, one_mul]

/-- **The unknot.** For the grid diagram of the unknot of grid number two the collapsed grid
homology is free of rank one over `𝔽₂[U]`, on an element of bidegree `(0, 0)`. -/
theorem unknotTwo_exists_bijective_smul (i : Fin 2) :
    ∃ ξ ∈ collapsedHomologyPiece Grid.Diagram.unknotTwo ![i] 0 0,
      Function.Bijective fun p : Polynomial (ZMod 2) => p • ξ := by
  have hmk : ∀ v w : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) (ZMod 2),
      (collapseRelations ![i]).mkQ v = (collapseRelations ![i]).mkQ w ↔ v = w := fun v w => by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, collapseRelations_one,
      Submodule.mem_bot, sub_eq_zero]
  have hd : ∀ c, collapsedDifferential Grid.Diagram.unknotTwo ![i]
      ((collapseRelations ![i]).mkQ c) =
      (collapseRelations ![i]).mkQ (Finsupp.single (Equiv.swap 0 1) (c 1 * (X 0 + X 1))) := fun c =>
    congrArg _ (unknotTwo_minusDifferential c)
  have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
  have hz : collapsedDifferential Grid.Diagram.unknotTwo ![i]
      ((collapseRelations ![i]).mkQ (Finsupp.single (Equiv.swap 0 1) 1)) = 0 := by
    rw [hd, Finsupp.single_eq_of_ne hne.symm, zero_mul, Finsupp.single_zero, map_zero]
  have hX0 : (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2)) ≠ 0 := by
    rw [← CharTwo.sub_eq_add]
    exact sub_ne_zero.2 fun h => absurd (X_injective h) (by decide)
  let θ : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] Polynomial (ZMod 2) :=
    MvPolynomial.aeval fun _ => Polynomial.X
  have hθ : ∀ p : Polynomial (ZMod 2),
      θ (Polynomial.aeval (X i : MvPolynomial (Fin 2) (ZMod 2)) p) = p := fun p => by
    rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_X_left_apply]
  have hI : ∀ q : MvPolynomial (Fin 2) (ZMod 2), (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2)) ∣
      Polynomial.aeval (X i : MvPolynomial (Fin 2) (ZMod 2)) (θ q) - q := fun q => by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    have h2 : (Ideal.Quotient.mkₐ (ZMod 2)
        (Ideal.span {(X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 2))})).comp
        ((Polynomial.aeval (X i : MvPolynomial (Fin 2) (ZMod 2))).comp θ) =
          Ideal.Quotient.mkₐ (ZMod 2) _ := by
      refine MvPolynomial.algHom_ext fun j => ?_
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, θ, aeval_X, Polynomial.aeval_X]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      fin_cases i <;> fin_cases j
      · simp
      · simp [CharTwo.sub_eq_add]
      · simp [CharTwo.sub_eq_add, add_comm]
      · simp
    exact AlgHom.congr_fun h2 q
  refine ⟨Submodule.Quotient.mk ⟨_, hz⟩, ?_, ?_, ?_⟩
  · rw [collapsedHomologyPiece_eq]
    refine ⟨⟨_, hz⟩, ⟨Finsupp.single (Equiv.swap 0 1) 1, Submodule.subset_span
      ⟨Equiv.swap 0 1, 0, ?_, ?_, rfl⟩, rfl⟩, rfl⟩
    · simp [Grid.Diagram.unknotTwo_maslov_swap]
    · simp [Grid.Diagram.unknotTwo_alexander_swap]
  · refine fun p q h => sub_eq_zero.1 ?_
    have h1 : (p - q) • (show collapsedHomology Grid.Diagram.unknotTwo ![i] from
        Submodule.Quotient.mk ⟨_, hz⟩) = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.2 h
    rw [collapsedHomology_smul] at h1
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ w
    rw [hd] at hw
    have h2 := DFunLike.congr_fun ((hmk _
      (Polynomial.aeval (X i : MvPolynomial (Fin 2) (ZMod 2)) (p - q) •
        Finsupp.single (Equiv.swap 0 1) 1)).1 hw) (Equiv.swap 0 1)
    rw [Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at h2
    rw [← hθ (p - q), ← h2, map_mul, map_add, aeval_X, aeval_X, CharTwo.add_self_eq_zero, mul_zero]
  · rintro (ξ : Grid.endHomology (collapsedDifferential Grid.Diagram.unknotTwo ![i]))
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ w
    have hc1 : c 1 = 0 := by
      have h1 := hw
      rw [LinearMap.mem_ker, hd, ← map_zero (collapseRelations ![i]).mkQ, hmk,
        Finsupp.single_eq_zero, mul_eq_zero] at h1
      exact h1.resolve_right hX0
    have hc : c = Finsupp.single (Equiv.swap 0 1) (c (Equiv.swap 0 1)) := by
      ext1 x
      rcases Grid.perm_fin_two x with rfl | rfl
      · rw [hc1, Finsupp.single_eq_of_ne hne.symm]
      · rw [Finsupp.single_eq_same]
    obtain ⟨a, ha⟩ := hI (c (Equiv.swap 0 1))
    refine ⟨θ (c (Equiv.swap 0 1)), (collapsedHomology_smul _ _ _ _).trans
      ((Submodule.Quotient.eq _).2 ⟨(collapseRelations ![i]).mkQ (Finsupp.single 1 a), ?_⟩)⟩
    rw [hd, Finsupp.single_eq_same]
    refine ((hmk _
      (Polynomial.aeval (X i : MvPolynomial (Fin 2) (ZMod 2)) (θ (c (Equiv.swap 0 1))) •
        Finsupp.single (Equiv.swap 0 1) 1 - c)).2 ?_).trans (map_sub _ _ _)
    rw [hc, Finsupp.single_eq_same, Finsupp.smul_single, smul_eq_mul, mul_one,
      ← Finsupp.single_sub, ha, mul_comm]

end Grid

end Published3
