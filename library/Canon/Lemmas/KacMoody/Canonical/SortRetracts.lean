/-
The moves of the sorting of words in the shifted 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.DividedPower
import Canon.KacMoody.ShiftedLinear
import Canon.Lemmas.Bicategory.ShiftedAdjunction
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.KacMoody.SameColour
import Canon.Lemmas.KacMoody.Lowest.Bend

/-!
# The moves of the sorting of words

In the bicategory of shifted 1-morphisms of `U` every one-letter 1-morphism has adjoints with
the opposite letter, and the identity of a word with two neighbouring letters `F_j E_i` is a sum
of composites through shifts of the word with `E_i F_j` in their place and, for `i = j`, of the
word without them. A property of 1-morphisms out of a weight that passes to sums of composites
therefore passes to the former word from the latter two.

* `KacMoody.U.exists_shifted_leftAdjoint`, `KacMoody.U.exists_shifted_rightAdjoint`: the
  adjoints of a letter.
* `KacMoody.U.of_swap`: the exchange of two letters.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- A letter `E_{s i}` of `U` is right adjoint to the opposite letter, whose source has the weight
`b`, by a unit of degree `d_i (1 - s ⟨h_i, b⟩)` and a counit of the opposite degree. -/
theorem exists_adjunction_letter_deg_source (s : ℤˣ) (i : I) {m b : U k α h Q c}
    (r : m ⟶ b) (l : b ⟶ m) (hr : r.1 = [(s, i)]) (hl : l.1 = [(-s, i)]) :
    ∃ adj : l ⊣ r, adj.unit ∈ (grading k α h Q c C hα hQ0 hQ).deg (𝟙 b) (l ≫ r)
        ((C.d i : ℤ) * (1 - (s : ℤ) * h i b.as)) ∧
      adj.counit ∈ (grading k α h Q c C hα hQ0 hQ).deg (r ≫ l) (𝟙 m)
        (-((C.d i : ℤ) * (1 - (s : ℤ) * h i b.as))) := by
  obtain ⟨adj, hu, hc⟩ := exists_adjunction_letter_deg C hα hQ0 hQ r (s, i) hr l hl
  have hd : (C.d i : ℤ) * (1 - (s : ℤ) * h i b.as) =
      -((C.d i : ℤ) * (1 + (s : ℤ) * h i m.as)) := by
    have e := r.2
    rw [hr] at e
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [← e]
      simp [wordAct, hα, C.cartan_diag]
      ring
    · rw [← e]
      simp [wordAct, hα, C.cartan_diag]
      ring
  exact ⟨adj, by rwa [hd], by rwa [hd, neg_neg]⟩

/-- A letter of `U` is right adjoint to the opposite letter by a unit and a counit of opposite
degrees. -/
theorem exists_homogeneous_adjunction_letter (s : ℤˣ) (i : I) {m b : U k α h Q c}
    (r : m ⟶ b) (l : b ⟶ m) (hr : r.1 = [(s, i)]) (hl : l.1 = [(-s, i)]) :
    ∃ (adj : l ⊣ r) (n : ℤ), adj.unit ∈ (grading k α h Q c C hα hQ0 hQ).deg (𝟙 b) (l ≫ r) n ∧
      adj.counit ∈ (grading k α h Q c C hα hQ0 hQ).deg (r ≫ l) (𝟙 m) (-n) :=
  let ⟨adj, hu, hc⟩ := exists_adjunction_letter_deg_source C hα hQ0 hQ s i r l hr hl
  ⟨adj, _, hu, hc⟩

/-- A shifted one-letter 1-morphism has a left adjoint with the opposite letter. -/
theorem exists_shifted_leftAdjoint (s : ℤˣ) (i : I) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {m b : Shifted (U k α h Q c)} (r : m ⟶ b), r.1.1 = [(s, i)] →
      ∃ l : b ⟶ m, l.1.1 = [(-s, i)] ∧ Nonempty (l ⊣ r) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  rintro ⟨m⟩ ⟨b⟩ ⟨r, t⟩ hr
  have hl : wordAct (act α) [(-s, i)] b.as = m.as := by
    have e := r.2
    rw [show r.1 = [(s, i)] from hr] at e
    rw [← e]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [wordAct]
  obtain ⟨adj, n, hu, hc⟩ := exists_homogeneous_adjunction_letter C hα hQ0 hQ s i r
    (homMk [(-s, i)] hl) hr rfl
  exact ⟨Shifted.shift (homMk [(-s, i)] hl) (-n - t), rfl,
    ⟨Shifted.adjunction adj hu hc (by ring)⟩⟩

/-- A shifted one-letter 1-morphism has a right adjoint with the opposite letter. -/
theorem exists_shifted_rightAdjoint (s : ℤˣ) (i : I) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {m b : Shifted (U k α h Q c)} (l : m ⟶ b), l.1.1 = [(s, i)] →
      ∃ r : b ⟶ m, r.1.1 = [(-s, i)] ∧ Nonempty (l ⊣ r) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  rintro ⟨m⟩ ⟨b⟩ ⟨l, t⟩ hl
  have hr : wordAct (act α) [(-s, i)] b.as = m.as := by
    have e := l.2
    rw [show l.1 = [(s, i)] from hl] at e
    rw [← e]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [wordAct]
  obtain ⟨adj, n, hu, hc⟩ := exists_homogeneous_adjunction_letter C hα hQ0 hQ (-s) i
    (homMk [(-s, i)] hr) l rfl (by rw [neg_neg]; exact hl)
  exact ⟨Shifted.shift (homMk [(-s, i)] hr) (-n - t), rfl,
    ⟨Shifted.adjunction adj hu hc (by ring)⟩⟩

variable {lam : X} {mu : X}

/-- A property that passes to sums of composites, at all shifts of `x ≫ f ≫ y`, from all shifts
of the `x ≫ g t ≫ y` through which the identity of `f` is a sum of homogeneous composites. -/
theorem of_sum_comp :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ (P : ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu)) → Prop),
      (∀ f (T : Type) [Fintype T] (v : T → _) (p : ∀ t, f ⟶ v t) (q : ∀ t, v t ⟶ f),
        ∑ t, p t ≫ q t = 𝟙 f → (∀ t, P (v t)) → P f) →
      ∀ {m n : U k α h Q c} (x : obj k α h Q c lam ⟶ m) (y : n ⟶ obj k α h Q c mu) {f : m ⟶ n}
        {T : Type} [Fintype T] (g : T → (m ⟶ n)) (d : T → ℤ) (p : ∀ t, f ⟶ g t)
        (q : ∀ t, g t ⟶ f), (∀ t, p t ∈ Grading.deg f (g t) (d t)) →
        (∀ t, q t ∈ Grading.deg (g t) f (-d t)) → ∑ t, p t ≫ q t = 𝟙 f →
        (∀ t e, P (Shifted.shift (x ≫ g t ≫ y) e)) → ∀ e, P (Shifted.shift (x ≫ f ≫ y) e) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro P hretract m n x y f T _ g d p q hp hq hsum hg e
  refine hretract _ T (fun t => Shifted.shift (x ≫ g t ≫ y) (e - d t))
    (fun t => ⟨x ◁ p t ▷ y, Grading.mem_of_eq (show d t = e - (e - d t) by omega)
      (Grading.whiskerLeft_mem x (Grading.whiskerRight_mem y (hp t)))⟩)
    (fun t => ⟨x ◁ q t ▷ y, Grading.mem_of_eq (show -d t = e - d t - e by omega)
      (Grading.whiskerLeft_mem x (Grading.whiskerRight_mem y (hq t)))⟩) ?_ fun t => hg t _
  apply Subtype.ext
  rw [AddSubgroup.val_finsetSum]
  change ∑ t, (x ◁ p t ▷ y) ≫ (x ◁ q t ▷ y) = 𝟙 _
  simp only [← whiskerLeft_comp, ← comp_whiskerRight]
  rw [← Bicategory.whiskerLeft_sum, ← Bicategory.sum_whiskerRight, hsum, id_whiskerRight,
    whiskerLeft_id]

/-- For `i ≠ j` the property passes from the shifts of `x ≫ E_i F_j ≫ y` to those of
`x ≫ F_j E_i ≫ y`, the sideways crossings being inverse to each other. -/
theorem of_swap_of_ne :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ (P : ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu)) → Prop),
      (∀ f (T : Type) [Fintype T] (v : T → _) (p : ∀ t, f ⟶ v t) (q : ∀ t, v t ⟶ f),
        ∑ t, p t ≫ q t = 𝟙 f → (∀ t, P (v t)) → P f) →
      ∀ {i j : I}, i ≠ j → ∀ {nu nu' : X} (x : obj k α h Q c lam ⟶ obj k α h Q c nu)
        (y : obj k α h Q c nu' ⟶ obj k α h Q c mu)
        (h1 : nu + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = nu')
        (h2 : nu + QuantumGroup.Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = nu'),
        (∀ e, P (Shifted.shift (x ≫ word k α h Q c _ nu nu' h1 ≫ y) e)) →
        ∀ e, P (Shifted.shift (x ≫ word k α h Q c _ nu nu' h2 ≫ y) e) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro P hretract i j hij nu nu' x y h1 h2 hEF
  obtain ⟨-, r⟩ := sigma_comp_sigma' k α h Q c i j hij nu nu' h1 h2
  let σ : word k α h Q c _ nu nu' h1 ⟶ word k α h Q c _ nu nu' h2 :=
    cell _ _ (sigma k α nu i j) (sigma_mem_cells_plainWord k α i j nu)
  let σ' : word k α h Q c _ nu nu' h2 ⟶ word k α h Q c _ nu nu' h1 :=
    cell _ _ (sigma' k α nu i j) (sigma'_mem_cells_plainWord k α i j nu)
  have hσ : σ ∈ Grading.deg (word k α h Q c _ nu nu' h1) (word k α h Q c _ nu nu' h2) (-0) :=
    mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq
      (sigma_mem_homogeneousPart (leftDeg C h) hα nu i j) neg_zero.symm)
  have hσ' : σ' ∈ Grading.deg (word k α h Q c _ nu nu' h2) (word k α h Q c _ nu nu' h1) 0 :=
    mk_mem_grading_deg _ _ _ (sigma'_mem_homogeneousPart hα nu i j)
  exact of_sum_comp C hα hQ0 hQ P hretract x y (T := PUnit)
    (fun _ => word k α h Q c _ nu nu' h1) (fun _ => 0) (fun _ => σ') (fun _ => σ)
    (fun _ => hσ') (fun _ => hσ) ((Fintype.sum_unique _).trans r) (fun _ => hEF)

/-- The property at a word with two neighbouring letters `F_j E_i` follows from the property at
the word with `E_i F_j` in their place and, for `i = j`, at the word without them. -/
theorem of_swap :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ (P : ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu)) → Prop),
      (∀ f (T : Type) [Fintype T] (v : T → _) (p : ∀ t, f ⟶ v t) (q : ∀ t, v t ⟶ f),
        ∑ t, p t ≫ q t = 𝟙 f → (∀ t, P (v t)) → P f) →
      ∀ (p q : List (Letter I)) (i j : I),
        (∀ f, f.1.1 = p ++ ((1 : ℤˣ), i) :: (-1, j) :: q → P f) →
        (i = j → ∀ f, f.1.1 = p ++ q → P f) →
        ∀ f, f.1.1 = p ++ ((-1 : ℤˣ), j) :: (1, i) :: q → P f := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro P hretract p q i j hEF hsmall f hf
  obtain ⟨⟨fw, hfw⟩, e⟩ := f
  obtain rfl : fw = p ++ ((-1 : ℤˣ), j) :: (1, i) :: q := hf
  -- the regions on the two sides of the two letters
  set nu : X := wordAct (act α) q lam
  set nu' : X := wordAct (act α) [(-1, j), (1, i)] nu
  have hp : wordAct (act α) p nu' = mu := by
    have h' : wordAct (act α) (p ++ ([(-1, j), (1, i)] ++ q)) lam = mu := hfw
    rwa [wordAct_append, wordAct_append] at h'
  let x : obj k α h Q c lam ⟶ obj k α h Q c nu := homMk q rfl
  let y : obj k α h Q c nu' ⟶ obj k α h Q c mu := homMk p hp
  have h2 : nu + QuantumGroup.Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = nu' := by
    rw [← wordAct_plainWord]
    rfl
  have h1 : nu + QuantumGroup.Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = nu' := by
    rw [← h2]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    abel
  have key : ∀ (ℓ : List (ℤˣ × I × ℕ)) (hℓ : nu + QuantumGroup.Udot.wtDiv α ℓ = nu'),
      (x ≫ word k α h Q c ℓ nu nu' hℓ ≫ y).1 = p ++ plainWord ℓ ++ q := fun ℓ hℓ => rfl
  suffices H : P (Shifted.shift (x ≫ word k α h Q c _ nu nu' h2 ≫ y) e) by
    have e1 : (Shifted.shift (x ≫ word k α h Q c _ nu nu' h2 ≫ y) e :
        (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
          Shifted.mk (obj k α h Q c mu)) = (⟨_, hfw⟩, e) :=
      Prod.ext (Subtype.ext (by simp [key, plainWord])) rfl
    exact e1 ▸ H
  clear_value nu'
  have hEF' : ∀ e, P (Shifted.shift (x ≫ word k α h Q c _ nu nu' h1 ≫ y) e) := fun e =>
    hEF _ (by simp [key, plainWord])
  by_cases hij : i = j
  · subst hij
    obtain rfl : nu = nu' := by
      rw [← h2]
      simp [QuantumGroup.Udot.wtDiv]
    have h0 : nu + QuantumGroup.Udot.wtDiv α [] = nu := by simp [QuantumGroup.Udot.wtDiv]
    have hnil : ∀ e, P (Shifted.shift (x ≫ word k α h Q c [] nu nu h0 ≫ y) e) := fun e =>
      hsmall rfl _ (by simp [key, plainWord])
    obtain ⟨d, hd | hd⟩ := (h i nu).eq_nat_or_neg
    · obtain ⟨σ, ψ, -, -, d1, d2, -, -, -, r2, -⟩ :=
        exists_retracts_E_F k α h c Q C hα hQ0 hQ i nu d hd h1 h2 h0
      exact of_sum_comp C hα hQ0 hQ P hretract x y (fun _ : PUnit => _) (fun _ => 0)
        (fun _ => ψ) (fun _ => σ) (fun _ => d2) (fun _ => Grading.mem_of_eq neg_zero.symm d1)
        (by simpa using r2) (fun _ => hEF') e
    · obtain ⟨σ, ψ, a, b, d1, d2, d3, d4, r1, -⟩ :=
        exists_retracts_F_E k α h c Q C hα hQ0 hQ i nu d hd h1 h2 h0
      refine of_sum_comp C hα hQ0 hQ P hretract x y
        (fun o : Option (Fin d) => o.elim _ fun _ => word k α h Q c [] nu nu h0)
        (fun o => o.elim 0 fun t => -((C.d i : ℤ) * (d - 1 - 2 * ((t : ℕ) : ℤ))))
        (fun o => match o with
          | none => σ
          | some t => a t)
        (fun o => match o with
          | none => ψ
          | some t => b t) ?_ ?_ ?_ ?_ e
      · rintro (_ | t)
        · exact d1
        · exact d3 t
      · rintro (_ | t)
        · exact Grading.mem_of_eq neg_zero.symm d2
        · exact Grading.mem_of_eq (neg_neg _).symm (d4 t)
      · rw [Fintype.sum_option]
        exact r1
      · rintro (_ | t)
        · exact hEF'
        · exact hnil
  · exact of_swap_of_ne C hα hQ0 hQ P hretract hij x y h1 h2 hEF' e

end KacMoody.U
