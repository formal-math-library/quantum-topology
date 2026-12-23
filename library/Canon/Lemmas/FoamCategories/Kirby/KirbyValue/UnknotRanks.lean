/-
The Kirby colour evaluated by the graded polynomial representation.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Value
import Canon.Lemmas.FoamCategories.Kirby.SymmetricPowers
import Canon.Lemmas.FoamCategories.Kirby.UnknotCabling

/-!
# The Kirby colour on an unknot of framing zero

On the polynomial representation, graded as the homology of cables of the unknot, a stage of
either half of the Kirby colour has nothing in an odd quantum degree and one line in the bidegree
`0`, spanned by the symmetrised top monomial. The maps of the system are isomorphisms on that
line, as they change the signed count by a sign.

## Main results

* `FoamCat.KirbyColour.finrank_colimit_unknot_zero`: each half has rank one in bidegree `(0, 0)`.
* `FoamCat.KirbyColour.subsingleton_colimit_unknot_one`: each half vanishes in bidegree `(0, 1)`.
* `FoamCat.KirbyColour.finrank_kirbyValue_unknot`: the Kirby colour has rank two in `(0, 0)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace FoamCat.KirbyColour

variable {k : Type} [Field k]

/-- A set of strands has at most as many as there are. -/
theorem weight_le {n : ℕ} (x : Fin n → Bool) : Kirby.Pol.weight x ≤ n :=
  (Finset.sum_le_card_nsmul _ _ 1 fun j _ => by split_ifs <;> simp).trans (by simp)

/-- At a shifted tensor power `q^(-n) cⁿ` only the top monomial has degree zero. -/
theorem weight_eq_of_mem_unknotPart {n : ℕ} {F : (DottedTL.pol k).obj (DottedTL.obj k n)}
    (hF : F ∈ unknotPart (ShiftedDottedTL.obj k (-(n : ℤ)) n) (0, 0)) {x : Fin n → Bool}
    (hx : DottedTL.flat n F x ≠ 0) : Kirby.Pol.weight x = n := by
  have h : F ∈ polPart (ShiftedDottedTL.obj k (-(n : ℤ)) n) 0 := by simpa [unknotPart] using hF
  have := mem_polPart_obj.1 h x hx
  simp only [monomialDegree] at this
  omega

variable [CharZero k]

/-- The signed count of the top monomial on a symmetrised part in bidegree `(0, 0)`. -/
def topCount (a i : ℕ) :
    (symmetrizedSystem (unknotFunctor (k := k)) (0, 0) fun _ : Fin 1 => a).obj i →ₗ[k] k :=
  (DottedTL.count (a + 2 * i) (a + 2 * i)) ∘ₗ (Submodule.subtype _) ∘ₗ (Submodule.subtype _)

/-- The top count identifies the symmetrised part with the line. -/
theorem bijective_topCount (a i : ℕ) : Function.Bijective (topCount (k := k) a i) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun c => ?_⟩
  · rintro ⟨⟨g, hg⟩, F, hF⟩ h
    refine Subtype.ext (Subtype.ext ?_)
    have hfix : (DottedTL.pol k).map
        (dottedSymmetrizer k (-((a + 2 * i : ℕ) : ℤ)) (a + 2 * i)).1 g = g := by
      obtain rfl := congrArg Subtype.val hF
      exact symmetrised_idem _ _ F.1
    refine eq_zero_of_count _ hfix fun r hr => ?_
    change r ≤ a + 2 * i at hr
    rcases hr.lt_or_eq with hr | rfl
    · refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · have h0 : DottedTL.flat (a + 2 * i) g x = 0 := by
          by_contra hne
          have := weight_eq_of_mem_unknotPart (n := a + 2 * i) hg hne
          omega
        simp [h0]
      · rfl
    · exact h
  · obtain ⟨F, hF⟩ := (DottedTL.flat_bijective (k := k) (a + 2 * i)).2
      fun x => if Kirby.Pol.weight x = a + 2 * i then c * Kirby.Pol.sign k x else 0
    have hone : ∀ x : Fin (a + 2 * i) → Bool, Kirby.Pol.weight x = a + 2 * i → x = fun _ => true :=
      fun x hx => funext fun j => by
        by_contra hj
        have : Kirby.Pol.weight x < a + 2 * i := by
          refine (Finset.sum_lt_sum (g := fun _ => 1) (fun l _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩).trans_eq
            (by simp)
          · split_ifs <;> simp
          · simp [hj]
        omega
    have hmem : F ∈ unknotPart (ShiftedDottedTL.obj k (-((a + 2 * i : ℕ) : ℤ)) (a + 2 * i))
        (0, 0) := by
      simp only [unknotPart, if_pos]
      refine mem_polPart_obj.2 fun x hx => ?_
      rw [hF] at hx
      simp only at hx
      split_ifs at hx with hw
      · simp only [monomialDegree, hw]; ring
      · exact absurd rfl hx
    refine ⟨⟨_, ⟨F, hmem⟩, rfl⟩, ?_⟩
    change DottedTL.count _ _ ((DottedTL.pol k).map
      (dottedSymmetrizer k (-((a + 2 * i : ℕ) : ℤ)) (a + 2 * i)).1 F) = c
    rw [count_dottedSymmetrizer]
    change Kirby.Pol.signedCount k _ (DottedTL.flat (a + 2 * i) F) = c
    have htop : Kirby.Pol.weight (fun _ : Fin (a + 2 * i) => true) = a + 2 * i := by
      simp [Kirby.Pol.weight]
    rw [hF]
    simp only [Kirby.Pol.signedCount]
    refine (Finset.sum_eq_single (fun _ => true) (fun x _ hx => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_
    · rw [if_neg fun hw => hx (hone x hw)]
    · rw [if_pos htop]
      simp only [if_pos htop]
      simp only [Kirby.Pol.sign]
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
      simp [← mul_pow]

/-- A map of the system changes the top count by a sign. -/
theorem topCount_map (a i : ℕ)
    (x : (symmetrizedSystem (unknotFunctor (k := k)) (0, 0) fun _ : Fin 1 => a).obj i) :
    topCount a (i + 1) (((symmetrizedSystem (unknotFunctor (k := k)) (0, 0)
      fun _ : Fin 1 => a).map (homOfLE (Nat.le_succ i))).hom x) = -topCount a i x := by
  unfold symmetrizedSystem
  rw [Functor.ofSequence_map_homOfLE_succ]
  exact count_transition (a + 2 * i) (a + 2 * i) _ x.1.1

/-- The maps of the system are isomorphisms. -/
theorem isIso_map_unknotSystem (a : ℕ) {i j : ℕ} (f : i ⟶ j) :
    IsIso ((symmetrizedSystem (unknotFunctor (k := k)) (0, 0) fun _ : Fin 1 => a).map f) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  rw [Subsingleton.elim f (homOfLE (Nat.le_add_right i d))]
  induction d with
  | zero =>
    rw [Subsingleton.elim (homOfLE (Nat.le_add_right i 0)) (𝟙 i), CategoryTheory.Functor.map_id]
    infer_instance
  | succ d ih =>
    have := ih (homOfLE (Nat.le_add_right i d))
    rw [← homOfLE_comp (Nat.le_add_right i d) (Nat.le_succ (i + d)), Functor.map_comp]
    have : IsIso ((symmetrizedSystem (unknotFunctor (k := k)) (0, 0) fun _ : Fin 1 => a).map
        (homOfLE (Nat.le_succ (i + d)))) := by
      refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun y => ?_⟩
      · refine (bijective_topCount a (i + d)).1 (neg_injective ?_)
        rw [← topCount_map, ← topCount_map]
        exact congrArg _ h
      · obtain ⟨x, hx⟩ := (bijective_topCount (k := k) a (i + d)).2 (-topCount a (i + d + 1) y)
        refine ⟨x, (bijective_topCount a (i + d + 1)).1 ?_⟩
        rw [show topCount a (i + d + 1) _ = _ from topCount_map a (i + d) x, hx, neg_neg]
    exact IsIso.comp_isIso

/-- **Each half of the Kirby colour has rank one on the unknot in bidegree `(0, 0)`.** -/
theorem finrank_colimit_unknot_zero (a : ℕ) :
    Module.finrank k
      ↑(colimit (symmetrizedSystem (unknotFunctor (k := k)) (0, 0) fun _ : Fin 1 => a)) = 1 := by
  have := fun (i j : ℕ) (f : i ⟶ j) => isIso_map_unknotSystem (k := k) a f
  have := isIso_ι_of_isInitial (IsInitial.ofUniqueHom (fun j : ℕ => homOfLE (Nat.zero_le j))
    fun _ _ => Subsingleton.elim _ _)
    (symmetrizedSystem (unknotFunctor (k := k)) (0, 0) fun _ : Fin 1 => a)
  rw [← (asIso (colimit.ι (symmetrizedSystem (unknotFunctor (k := k)) (0, 0)
    fun _ : Fin 1 => a) 0)).toLinearEquiv.finrank_eq,
    (LinearEquiv.ofBijective _ (bijective_topCount a 0)).finrank_eq, Module.finrank_self]

/-- **Each half vanishes on the unknot in bidegree `(0, 1)`.** -/
theorem subsingleton_colimit_unknot_one (a : ℕ) :
    Subsingleton
      ↑(colimit (symmetrizedSystem (unknotFunctor (k := k)) (0, 1) fun _ : Fin 1 => a)) := by
  have h : ∀ i : ℕ,
      Subsingleton ((symmetrizedSystem (unknotFunctor (k := k)) (0, 1) fun _ : Fin 1 => a).obj i) :=
    fun i => ⟨fun x y => Subtype.ext (Subtype.ext ((DottedTL.flat_bijective (a + 2 * i)).1
      (funext fun s => by
        have hz : ∀ F : unknotPart (ShiftedDottedTL.obj k (-((a + 2 * i : ℕ) : ℤ)) (a + 2 * i))
            ((0 : ℤ), (1 : ℤ)), DottedTL.flat (a + 2 * i) F.1 s = 0 := fun F => by
          by_contra hne
          have hF : F.1 ∈ polPart (ShiftedDottedTL.obj k (-((a + 2 * i : ℕ) : ℤ)) (a + 2 * i))
              1 := by simpa [unknotPart] using F.2
          have := mem_polPart_obj.1 hF s hne
          simp only [monomialDegree] at this
          omega
        exact (hz x.1).trans (hz y.1).symm)))⟩
  have hz : IsZero (colimit (symmetrizedSystem (unknotFunctor (k := k)) (0, 1)
      fun _ : Fin 1 => a)) := by
    rw [IsZero.iff_id_eq_zero]
    refine colimit.hom_ext fun i => ?_
    have := h i
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  exact ModuleCat.subsingleton_of_isZero hz

variable {Ψ : (Fin 1 → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}

/-- **The Kirby colour on the unknot has rank two in bidegree `(0, 0)`**, one for each half, and
vanishes in bidegree `(0, 1)`. -/
theorem finrank_kirbyValue_unknot
    (hΨ : IsColourExtension (unknotFunctor (k := k)).toFunctor Ψ) :
    Module.finrank k (Ψ.obj (fun _ => kirbyColour k) (0, 0)) = 2 ∧
      Module.finrank k (Ψ.obj (fun _ => kirbyColour k) (0, 1)) = 0 ∧
      Module.finrank k (Ψ.obj (fun _ => kirbyColourPart k 0) (0, 0)) = 1 := by
  have hc : ∀ (a : Fin 1 → Fin 2), (fun l => (a l).val) = fun _ : Fin 1 => (a 0).val :=
    fun a => funext fun l => by rw [Subsingleton.elim l 0]
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ a : Fin 1 → Fin 2, FiniteDimensional k
        ↑(colimit (symmetrizedSystem (unknotFunctor (k := k)) (0, 0) fun l => (a l).val)) :=
      fun a => by rw [hc]; exact Module.finite_of_finrank_eq_succ (finrank_colimit_unknot_zero _)
    refine (nonempty_kirbyValue_iso hΨ (0, 0)).some.toLinearEquiv.finrank_eq.trans ?_
    refine (Module.finrank_pi_fintype k).trans ((Finset.sum_congr rfl fun a _ => ?_).trans
      (by simp : (∑ _a : Fin 1 → Fin 2, 1) = 2))
    rw [hc]
    exact finrank_colimit_unknot_zero _
  · have : ∀ a : Fin 1 → Fin 2, Subsingleton
        ↑(colimit (symmetrizedSystem (unknotFunctor (k := k)) (0, 1) fun l => (a l).val)) :=
      fun a => by rw [hc]; exact subsingleton_colimit_unknot_one _
    exact (nonempty_kirbyValue_iso hΨ (0, 1)).some.toLinearEquiv.finrank_eq.trans
      Module.finrank_zero_of_subsingleton
  · exact (nonempty_partsValue_iso hΨ (0, 0) fun _ => 0).some.toLinearEquiv.finrank_eq.trans
      (finrank_colimit_unknot_zero 0)

end FoamCat.KirbyColour

end
