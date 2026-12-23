/-
The finiteness properties of all the graded spaces of 2-morphisms of the 2-category of Khovanov
and Lauda, from those of the 2-morphisms to the identity 1-morphisms.
-/
import Canon.KacMoody.ShiftedLinear
import Canon.Lemmas.Bicategory.GradedAdjunctionFinite
import Canon.Lemmas.KacMoody.Spanning.EndoFD

/-!
# From the 2-morphisms to an identity 1-morphism to all 2-morphisms

In the 2-category `U` of Khovanov and Lauda every letter has a left adjoint with a homogeneous
counit: `F_i` for `E_i`, by the second duality, and `E_i` for `F_i`, by the first one
(`KacMoody.U.exists_adjunction_letter`).  Bending the letters of the target one at a time
identifies the 2-morphisms `f ⟶ g` with 2-morphisms from an endomorphism word to an identity
1-morphism, up to a shift of the degrees and compatibly with the closed diagrams in the
leftmost region.  So the two finiteness properties `KacMoody.U.EndoFD` of the 2-morphisms to
the identity 1-morphisms give the two hypotheses of `KacMoody.U.free_laurent_hom` for all
pairs of 1-morphisms (`KacMoody.U.hbdd_hfin_of_endoFD`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X}
  {h : I → X →+ ℤ}

/-- Every one-letter 1-morphism of `U` has a left adjoint with a homogeneous counit: `F_i` for
the letter `E_i`, by the second duality, and `E_i` for the letter `F_i`, by the first one. -/
theorem U.exists_adjunction_letter [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
    {c : X → I → kˣ}
    [Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    {m b : U k α h Q c} (r : m ⟶ b) (l : Letter I) (hr : r.1 = [l]) :
    ∃ (ll : b ⟶ m) (adj : ll ⊣ r) (d : ℤ),
      adj.counit ∈ (U.grading k α h Q c C hα hQ0 hQ).deg (r ≫ ll) (𝟙 m) d := by
  obtain ⟨rw, hl⟩ := r
  obtain rfl : rw = [l] := hr
  obtain ⟨s, i⟩ := l
  obtain ⟨lam, hlam⟩ := m
  obtain ⟨mu, hmu⟩ := b
  rcases Int.units_eq_one_or s with rfl | rfl
  · have hmu' : mu = lam + α i := by simpa [wordAct] using hl.symm
    subst hmu'
    have hη : gen k α (lam + α i) [] (Gen.lunit i) [] ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) (lam + α i) [] ([(1, i)] ++ [(-1, i)]) :=
      gen_lunit_mem_cells (lam + α i) [] i []
    have hε : gen k α lam [] (Gen.lcounit i) [] ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) lam ([(-1, i)] ++ [(1, i)]) [] :=
      gen_lcounit_mem_cells lam [] i []
    have h1 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (a := lam + α i) (x := [(-1, i)]) (y := [(-1, i)])
      (ρ := gen k α (lam + α i) [(-1, i)] (Gen.lunit i) [] *
        gen k α (lam + α i) [] (Gen.lcounit i) [(-1, i)] - 1)
      (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
      (extendedRel_subset_cells h c _ _ _ (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h2 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (a := lam) (x := [(1, i)]) (y := [(1, i)])
      (ρ := gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1)
      (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
      (extendedRel_subset_cells h c _ _ _ (Or.inl ⟨i, rfl, rfl, rfl⟩))
    refine ⟨homMk [(-1, i)] (by simp [wordAct]),
      adjunctionOfCells _ _ (gen k α (lam + α i) [] (Gen.lunit i) [])
        (gen k α lam [] (Gen.lcounit i) []) hη hε ?_ ?_, ?_⟩
    · simpa [gen, wordAct, homMk] using h1
    · simpa [gen, wordAct, homMk] using h2
    · refine ⟨(C.d i : ℤ) * (1 + h i lam), ?_⟩
      exact (mem_grading_deg_iff (Gen.deg C h (leftDeg C h)) _).2
        ⟨_, hε, gen_lcounit_mem_homogeneousPart lam [] i [], rfl⟩
  · have hlam' : lam = mu + α i := by
      have h0 : lam - α i = mu := by simpa [wordAct] using hl
      rw [← h0, sub_add_cancel]
    subst hlam'
    have hη : gen k α mu [] (Gen.unit i) [] ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) mu [] ([(-1, i)] ++ [(1, i)]) :=
      gen_unit_mem_cells mu [] i []
    have hε : gen k α (mu + α i) [] (Gen.counit i) [] ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) (mu + α i) ([(1, i)] ++ [(-1, i)]) [] :=
      gen_counit_mem_cells (mu + α i) [] i []
    have h1 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (reg := Gen.reg leftReg) (dom := Gen.dom leftDom) (cod := Gen.cod leftCod)
      (a := mu) (x := [(1, i)]) (y := [(1, i)])
      (ρ := gen k α mu [(1, i)] (Gen.unit i) [] * gen k α mu [] (Gen.counit i) [(1, i)] - 1)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))
      (coreRel_subset_cells Q _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))
    have h2 := mem_ideal_of_mem
      (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (reg := Gen.reg leftReg) (dom := Gen.dom leftDom) (cod := Gen.cod leftCod)
      (a := mu + α i) (x := [(-1, i)]) (y := [(-1, i)])
      (ρ := gen k α (mu + α i) [] (Gen.unit i) [(-1, i)] *
        gen k α (mu + α i) [(-1, i)] (Gen.counit i) [] - 1)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨i, rfl, rfl, rfl⟩)))))))))
      (coreRel_subset_cells Q _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨i, rfl, rfl, rfl⟩)))))))))
    refine ⟨homMk [(1, i)] (by simp [wordAct]),
      adjunctionOfCells _ _ (gen k α mu [] (Gen.unit i) [])
        (gen k α (mu + α i) [] (Gen.counit i) []) hη hε ?_ ?_, ?_⟩
    · simpa [gen, wordAct, homMk] using h1
    · simpa [gen, wordAct, homMk] using h2
    · refine ⟨(C.d i : ℤ) * (1 - h i (mu + α i)), ?_⟩
      exact (mem_grading_deg_iff (Gen.deg C h (leftDeg C h)) _).2
        ⟨_, hε, gen_counit_mem_homogeneousPart C h (leftDeg C h) (mu + α i) [] i [], rfl⟩

/-- The two finiteness properties of the 2-morphisms from `f` to a 1-morphism `g` with word `w`
in `U`, given those of the 2-morphisms to the identity 1-morphisms: by induction on `w`, bending
its first letter to the source by the adjunction of `KacMoody.U.exists_adjunction_letter`. -/
theorem U.hbdd_hfin_word_of_endoFD [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
    {c : X → I → kˣ}
    [Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (H : ∀ (a : U k α h Q c) (w : a ⟶ a), U.EndoFD C hα hQ0 hQ w) {a : U k α h Q c}
    (w : List (Letter I)) :
    ∀ (b : U k α h Q c) (f g : a ⟶ b), g.1 = w →
      (∃ N : ℤ, ∀ n < N, (U.grading k α h Q c C hα hQ0 hQ).deg f g n = ⊥) ∧
      ∀ n : ℤ, ∃ S : Finset (f ⟶ g),
        ∀ x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g n,
          ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
            x - y ∈ AddSubgroup.closure {z : f ⟶ g |
              ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g),
                0 < m ∧ π ∈ (U.grading k α h Q c C hα hQ0 hQ).deg (𝟙 a) (𝟙 a) m ∧
                  z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η} := by
  induction w with
  | nil =>
    intro b f g hg
    obtain ⟨gw, hw⟩ := g
    obtain rfl : gw = [] := hg
    obtain rfl : a = b := Subtype.ext hw
    exact H a f
  | cons l w ih =>
    intro b f g hg
    obtain ⟨gw, hw⟩ := g
    obtain rfl : gw = l :: w := hg
    obtain ⟨g', r, hg', hr, e⟩ : ∃ (g' : a ⟶ (mk (wordAct (act α) w a.as) : U k α h Q c))
        (r : (mk (wordAct (act α) w a.as) : U k α h Q c) ⟶ b),
        g'.1 = w ∧ r.1 = [l] ∧ (⟨l :: w, hw⟩ : a ⟶ b) = g' ≫ r :=
      ⟨⟨w, rfl⟩, ⟨[l], hw⟩, rfl, rfl, rfl⟩
    rw [e]
    obtain ⟨ll, adj, d, hd⟩ := U.exists_adjunction_letter C hα hQ0 hQ r l hr
    obtain ⟨h1, h2⟩ := ih _ (f ≫ ll) g' hg'
    let G := U.grading k α h Q c C hα hQ0 hQ
    exact ⟨Grading.exists_deg_eq_bot_of_adjunction adj hd f g' h1, fun n =>
      Grading.exists_finset_of_adjunction k U.smul_whiskerRight adj hd f g' n (h2 (n + d))⟩

/-- **The finiteness properties of the 2-morphisms of `U`**, from those of the 2-morphisms to
the identity 1-morphisms.  If for every 1-morphism `w : a ⟶ a` of `U` the degrees of the
2-morphisms from `w` to the identity 1-morphism of `a` are bounded below and each of their
homogeneous parts is spanned by a finite set modulo the 2-morphisms divisible by an
endomorphism of positive degree of the identity 1-morphism (`KacMoody.U.EndoFD`), then the
same holds for the 2-morphisms between any two 1-morphisms: these are the two hypotheses of
`KacMoody.U.free_laurent_hom`. -/
theorem U.hbdd_hfin_of_endoFD [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
    [Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (H : ∀ (a : U k α h Q c) (w : a ⟶ a), U.EndoFD C hα hQ0 hQ w) :
    (∀ {a b : U k α h Q c} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N,
      (U.grading k α h Q c C hα hQ0 hQ).deg f g n = ⊥) ∧
    (∀ {a b : U k α h Q c} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
      ∀ x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g n,
        ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
          x - y ∈ AddSubgroup.closure {z : f ⟶ g | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g),
            0 < m ∧ π ∈ (U.grading k α h Q c C hα hQ0 hQ).deg (𝟙 a) (𝟙 a) m ∧
              z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η}) :=
  ⟨fun {_ b} f g => (U.hbdd_hfin_word_of_endoFD C hα hQ0 hQ H g.1 b f g rfl).1,
    fun {_ b} f g => (U.hbdd_hfin_word_of_endoFD C hα hQ0 hQ H g.1 b f g rfl).2⟩

end KacMoody
