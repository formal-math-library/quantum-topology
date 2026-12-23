/-
A diagram with one state in the top grading gives an infinite cyclic top group on every diagram.
-/
import Canon.Lemmas.Grid.HomologyCertificate
import Canon.Lemmas.Grid.TileSurface.Nonvanishing

/-!
# An infinite cyclic top group from one state

If a grid diagram of a knot has exactly one state of Alexander grading at least one, that state
has grading one, and no rectangle counted by the hat differential leaves it, then the hat grid
homology over `ℤ` in Alexander grading one is infinite cyclic in one Maslov grading and zero in
the others.  By invariance the direct sum over the Maslov gradings is then infinite cyclic for
every diagram of the knot.

## Main results

* `Grid.Diagram.gridHomology_one_of_single`: the groups of the diagram;
* `Grid.Diagram.nonempty_directSum_one_addEquiv_int_of_single`: those of every diagram of the knot.
-/

open scoped DirectSum Manifold

/-- A direct sum of abelian groups all trivial but one is that one. -/
theorem DirectSum.nonempty_addEquiv_of_forall_subsingleton {ι : Type*} [DecidableEq ι]
    (β : ι → Type*) [∀ i, AddCommGroup (β i)] (i₀ : ι) (h : ∀ i ≠ i₀, Subsingleton (β i)) :
    Nonempty ((⨁ i, β i) ≃+ β i₀) :=
  ⟨{ toFun := fun f => f i₀
     invFun := fun a => DirectSum.of β i₀ a
     left_inv := fun f => DFinsupp.ext fun i => by
       rcases eq_or_ne i i₀ with rfl | hi
       · exact DirectSum.of_eq_same i _
       · have := h i hi
         exact Subsingleton.elim _ _
     right_inv := fun a => DirectSum.of_eq_same i₀ a
     map_add' := fun f g => DirectSum.add_apply f g i₀ }⟩

namespace Grid.Diagram

variable {n : ℕ} {G : Diagram n} {x₀ : Equiv.Perm (Fin n)} {d₀ : ℤ} {i : Fin n}

/-- The generators of Alexander grading one of a diagram with a single top state. -/
theorem generatorDegree_eq_one_iff_of_single (hd : G.maslov x₀ = d₀)
    (hA₀ : ∀ c, G.alexander x₀ c = 1) (hA : ∀ x c, x ≠ x₀ → G.alexander x c < 1)
    (hG : ∀ j k, G.comp j = G.comp k) (i : Fin n) (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (d : ℤ) :
    G.generatorDegree g = (d, fun _ => 1) ↔ g = (x₀, 0) ∧ d = d₀ := by
  constructor
  · intro h
    obtain ⟨x, m⟩ := g
    have hcol : G.columns (G.comp i) = Finset.univ :=
      Finset.eq_univ_of_forall fun j => Finset.mem_filter.2 ⟨Finset.mem_univ j, hG j i⟩
    have h1 := congrFun (congrArg Prod.snd h) (G.comp i)
    have h2 : G.maslov x - 2 * ∑ j, (m j : ℤ) = d := congrArg Prod.fst h
    simp only [generatorDegree, hcol] at h1
    have hnn : (0 : ℚ) ≤ ∑ j, (m j : ℚ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
    have hx : x = x₀ := by
      by_contra hne
      have := hA x (G.comp i) hne
      linarith
    subst hx
    rw [hA₀] at h1
    have hsum : ((∑ j, m j : ℕ) : ℚ) = 0 := by
      push_cast
      linarith
    have hm : m = 0 := funext fun j =>
      Finset.sum_eq_zero_iff.1 (Nat.cast_eq_zero.1 hsum) j (Finset.mem_univ j)
    subst hm
    refine ⟨rfl, ?_⟩
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, mul_zero, sub_zero] at h2
    rw [← h2, hd]
  · rintro ⟨rfl, rfl⟩
    simp [generatorDegree, hd, hA₀]

/-- **The top groups of a diagram with a single top state.** -/
theorem gridHomology_one_of_single (hd : G.maslov x₀ = d₀) (hA₀ : ∀ c, G.alexander x₀ c = 1)
    (hA : ∀ x c, x ≠ x₀ → G.alexander x c < 1) (hG : ∀ j k, G.comp j = G.comp k)
    (h0 : ∀ a c, ¬ G.RectAllowed {i} x₀ a c) (S : SignAssignment n) :
    Nonempty (G.gridHomology ℤ S.sign {i} d₀ (fun _ => 1) ≃+ ℤ) ∧
      ∀ d ≠ d₀, Subsingleton (G.gridHomology ℤ S.sign {i} d fun _ => 1) := by
  have key := generatorDegree_eq_one_iff_of_single hd hA₀ hA hG i
  have hS := S.isSignFunction ℤ
  constructor
  · rw [G.gridHomology_eq ℤ S.sign {i} hS]
    obtain ⟨e⟩ := G.nonempty_blockedHomology_linearEquiv_of_isolated ℤ S.sign {i} d₀ (fun _ => 1)
      (fun _ : Fin 1 => (x₀, 0)) (Function.injective_of_subsingleton _)
      (fun g _ hg => by
        have := ((key g _).1 hg).2
        omega)
      (by
        ext g
        simp only [Set.mem_range, exists_const, Set.mem_ofPred_eq, key, and_true]
        constructor
        · rintro rfl
          exact ⟨fun _ _ => rfl, rfl⟩
        · rintro ⟨-, rfl⟩
          rfl)
      (fun _ => h0)
    exact ⟨(e.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)).toAddEquiv⟩
  · intro d hne
    rw [G.gridHomology_eq ℤ S.sign {i} hS]
    exact G.blockedHomology_subsingleton_of_forall_ne ℤ S.sign {i} d _
      fun g _ hg => hne ((key g d).1 hg).2

/-- **An infinite cyclic top group from one state**, for every diagram of the knot. -/
theorem nonempty_directSum_one_addEquiv_int_of_single
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : G.Presents K) (hd : G.maslov x₀ = d₀) (hA₀ : ∀ c, G.alexander x₀ c = 1)
    (hA : ∀ x c, x ≠ x₀ → G.alexander x c < 1) (h0 : ∀ a c, ¬ G.RectAllowed {i} x₀ a c)
    {m : ℕ} (G' : Diagram m) (hK' : G'.Presents K) (S : SignAssignment m) (i' : Fin m) :
    Nonempty ((⨁ d : ℤ, G'.gridHomology ℤ S.sign {i'} d fun _ => (1 : ℚ)) ≃+ ℤ) := by
  classical
  have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hK.card_eq.le
  have : Subsingleton G'.Component := Fintype.card_le_one_iff_subsingleton.1 hK'.card_eq.le
  have hG : ∀ j k, G.comp j = G.comp k := fun j k => Subsingleton.elim _ _
  have hG' : ∀ j k, G'.comp j = G'.comp k := fun j k => Subsingleton.elim _ _
  obtain ⟨T⟩ := nonempty_signAssignment n
  obtain ⟨⟨eT⟩, hsub⟩ := gridHomology_one_of_single hd hA₀ hA hG h0 T
  have hiso : ∀ d : ℤ, Nonempty (G'.gridHomology ℤ S.sign {i'} d (fun _ => (1 : ℚ)) ≃+
      G.gridHomology ℤ T.sign {i} d fun _ => (1 : ℚ)) := fun d => by
    obtain ⟨e'⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton hG' S i' d 1
    obtain ⟨e⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton hG T i d 1
    obtain ⟨f⟩ := KnotFloer.nonempty_hatHomology_addEquiv_of_presents K G' G hK' hK S T
      ⟨fun _ => i', fun c => Subsingleton.elim _ _⟩ ⟨fun _ => i, fun c => Subsingleton.elim _ _⟩
      (d : ℚ) 1
    rw [Int.cast_one] at e e'
    exact ⟨(e'.symm.trans f).trans e⟩
  obtain ⟨eD⟩ := DirectSum.nonempty_addEquiv_of_forall_subsingleton
    (fun d : ℤ => (G'.gridHomology ℤ S.sign {i'} d fun _ => (1 : ℚ) : Type _)) d₀ fun d hne => by
      have := hsub d hne
      exact (hiso d).some.toEquiv.subsingleton
  exact ⟨eD.trans ((hiso d₀).some.trans eT)⟩

end Grid.Diagram
