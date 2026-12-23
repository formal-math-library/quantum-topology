/-
The braid-like third move from the cubes in the ambient diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdAmbient
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdCube
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdPlaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdSmoothing
import Canon.Lemmas.LinkPoly.FoamEvaluation.SmoothFamily

/-!
# The braid-like third move from two cubes in one diagram

The two sides of a braid-like third move are cubes at three of the five local crossings of the
ambient diagram: the lowest three, and the second to the fourth.  When the two diagrams have the
families of these cubes as their local families and the cubes match, the diagrams are homotopy
equivalent.

* `GlFoam.BraidCorner.maskEquiv`: corners are the choices at three crossings.
* `GlFoam.lowerThree`, `GlFoam.upperThree`: the places of the two cubes among five crossings.
* `GlFoam.DrawnDiagram.BigonInsertion.exists_splits`: the three splits of the crossings.
* `GlFoam.DrawnDiagram.SmoothMatch.IsSplit.equivalent_cubeFamily`: a diagram with smoothed
  crossings has the family of the cubes at the others.
* `GlFoam.DrawnDiagram.ThirdMatch.exists_cubes`: both sides of a move as cubes in one diagram.
* `GlFoam.DrawnDiagram.gradedHomotopyEquivalent_of_cubes`: the equivalence.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

/-- Crossings split into three given ones and the others. -/
theorem exists_split {n : ℕ} {c : Fin 3 → Fin n} (hc : Function.Injective c) :
    ∃ e : Fin (n - 3) ⊕ Fin 3 ≃ Fin n, ∀ i, e (.inr i) = c i := by
  classical
  have hcard : Fintype.card {x : Fin n // x ∉ Set.range c} = n - 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective hc,
      Fintype.card_fin]
  refine ⟨(Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.ofInjective c hc)
    (Fintype.equivFinOfCardEq hcard).symm).trans (Equiv.sumCompl (· ∈ Set.range c))), fun i => ?_⟩
  rfl

namespace BigonInsertion

variable {D D' Dp : DrawnDiagram} {c : Fin 3 → Fin D.numCrossings}
  (b : BigonInsertion D Dp (c 2, true) (c 1, true))

/-- **The splits.**  The crossings of the three diagrams split alike into outer crossings and
those of the move. -/
theorem exists_splits (hc : Function.Injective c)
    (f : Fin D.numCrossings ≃ Fin D'.numCrossings) :
    ∃ (p : ℕ) (e : Fin p ⊕ Fin 3 ≃ Fin D.numCrossings)
      (e' : Fin p ⊕ Fin 3 ≃ Fin D'.numCrossings) (g : Fin p ⊕ Fin 5 ≃ Fin Dp.numCrossings),
      (∀ i, e (.inr i) = c i) ∧ (∀ i, e' (.inr i) = f (c i.rev)) ∧
      (∀ j, e' (.inl j) = f (e (.inl j))) ∧ (∀ j, g (.inl j) = b.crossing (e (.inl j))) ∧
      ∀ a, g (.inr a) =
        ![b.crossing (c 0), b.crossing (c 1), b.crossing (c 2), b.near, b.far] a := by
  classical
  obtain ⟨e, he⟩ := exists_split hc
  let w : Fin 5 → Fin Dp.numCrossings :=
    ![b.crossing (c 0), b.crossing (c 1), b.crossing (c 2), b.near, b.far]
  have hg : Function.Bijective (Sum.elim (fun j => b.crossing (e (.inl j))) w) := by
    have hw : Function.Injective w := by
      have h₀₁ := b.crossing.injective.ne (hc.ne (show (0 : Fin 3) ≠ 1 by decide))
      have h₀₂ := b.crossing.injective.ne (hc.ne (show (0 : Fin 3) ≠ 2 by decide))
      have h₁₂ := b.crossing.injective.ne (hc.ne (show (1 : Fin 3) ≠ 2 by decide))
      have hn := fun i => (b.crossing_ne (c i)).1
      have hf := fun i => (b.crossing_ne (c i)).2
      intro x y hxy
      fin_cases x <;> fin_cases y <;>
        simp [w, h₀₁, h₀₁.symm, h₀₂, h₀₂.symm, h₁₂, h₁₂.symm, b.near_ne_far, b.near_ne_far.symm,
          hn, (hn _).symm, hf, (hf _).symm] at hxy ⊢
    have hout : ∀ j i, b.crossing (e (.inl j)) ≠ b.crossing (c i) := fun j i h =>
      Sum.inl_ne_inr (e.injective ((b.crossing.injective h).trans (he i).symm))
    constructor
    · refine (b.crossing.injective.comp (e.injective.comp Sum.inl_injective)).sumElim hw ?_
      intro j a h
      fin_cases a
      exacts [hout j 0 h, hout j 1 h, hout j 2 h, (b.crossing_ne _).1 h, (b.crossing_ne _).2 h]
    · intro d
      rcases b.eq_or d with ⟨x, rfl⟩ | rfl | rfl
      · obtain ⟨j | i, rfl⟩ := e.surjective x
        · exact ⟨.inl j, rfl⟩
        · refine ⟨.inr (Fin.castLE (by decide) i), ?_⟩
          rw [he]
          fin_cases i <;> rfl
      · exact ⟨.inr 3, rfl⟩
      · exact ⟨.inr 4, rfl⟩
  exact ⟨_, e, ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans e).trans f,
    Equiv.ofBijective _ hg, he, fun i => by simp [he], fun j => rfl, fun j => rfl, fun a => rfl⟩

end BigonInsertion

variable {D D' Dp : DrawnDiagram} {p q : ℕ} (hD : ∀ x, D.colour x = 1)
  (hD' : ∀ x, D'.colour x = 1) (hDp : ∀ x, Dp.colour x = 1)
  (e : Fin p ⊕ Fin 3 ≃ Fin D.numCrossings) (e' : Fin p ⊕ Fin 3 ≃ Fin D'.numCrossings)
  (g : Fin p ⊕ Fin q ≃ Fin Dp.numCrossings)
  {ι ι' : Fin 3 ↪ Fin q} {N : ℕ} {k : Type} [CommRing k]
  {hpos : ∀ i, Dp.IsPositive (g (.inr (ι i)))} {hpos' : ∀ i, Dp.IsPositive (g (.inr (ι' i)))}

/-- **The third move from two cubes.**  Two diagrams whose local families are the families of two
matched cubes in a third diagram are homotopy equivalent. -/
theorem gradedHomotopyEquivalent_of_cubes (hord : StrictMono ι) (hord' : StrictMono ι')
    (hsign : ∀ c, D'.IsPositive (e' (.inl c)) ↔ D.IsPositive (e (.inl c)))
    (hK : (localFamily hD e N k).Equivalent (cubeFamily hDp g ι N k))
    (hL : (localFamily hD' e' N k).Equivalent (cubeFamily hDp g ι' N k))
    (S : CubeSplitting N k hpos) (S' : CubeSplitting N k hpos')
    {m : ∀ o, BraidCube.Match (S.cube o) (S'.cube o)}
    (hm : BraidCube.Match.IsNatural (cubeFamily hDp g ι N k) (cubeFamily hDp g ι' N k)
      (cubeStep hDp g ι N k) (cubeStep hDp g ι' N k) m) :
    GradedHomotopyEquivalent N k D D' :=
  gradedHomotopyEquivalent_of_localFamily hD e hD' e' hsign
    (hK.trans ((BraidCube.equivalent (S.isNatural hord) (S'.isNatural hord') hm).trans hL.symm))

/-- The local family of a diagram with three positive local crossings is the family of the cubes
at their places in a diagram of which it is the smoothed part. -/
theorem SmoothMatch.IsSplit.equivalent_cubeFamily {E : DrawnDiagram} (hE : ∀ x, E.colour x = 1)
    {S : Set (Fin E.numCrossings)} {m : SmoothMatch D E S}
    {e₁ : Fin p ⊕ Fin q ≃ Fin E.numCrossings} {j : Fin 3 ↪ Fin q}
    (h : m.IsSplit e e₁ j) (hpos : ∀ i, E.IsPositive (e₁ (.inr (j i)))) (N : ℕ)
    (hS : E.smoothedShift S N = 0) :
    (localFamily hD e N ℤ).Equivalent (cubeFamily hE e₁ j N ℤ) := by
  obtain ⟨φ, hpart, -, hT⟩ := m.exists_familyIso h hD hE N
  have hposD : ∀ i, D.crossingSign (e (.inr i)) = 1 := fun i => by
    have hi := hpos i
    rw [← h.inner, m.positive_iff] at hi
    simp [crossingSign, hi]
  refine StateFamily.equivalent_ofMatrix BraidCorner.maskEquiv
    (fun o x => φ o (BraidCorner.maskEquiv x)) (fun x => ?_) (fun o x i a => ?_)
    (fun o o' x y a => hT o o' _ _ a)
  · show -∑ i, D.crossingSign (e (.inr i)) * ((x.mask i : Fin 2) : ℤ) = x.height
    simp only [hposD, one_mul]
    cases x <;> simp [BraidCorner.mask, BraidCorner.height, Fin.sum_univ_three]
  · show φ o x.mask a ∈ StateSpace.part N ℤ _
        (i - E.stateShift N (splitState hE e₁ (o, Function.extend j x.mask 0))) ↔
      a ∈ StateSpace.part N ℤ _ (i - D.stateShift N (splitState hD e (o, x.mask)))
    rw [h.stateShift_eq hD hE, hS, add_zero]
    exact hpart o x.mask _ a

open BigonInsertion in
/-- **Both sides in one diagram.**  Near the triangle of a move with positive crossings the two
diagrams have the families of the cubes at the lower and at the upper places of five crossings
of the ambient diagram. -/
theorem ThirdMatch.exists_cubes {D D' Dp : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
    (hD' : ∀ x, D'.colour x = 1) (hDp : ∀ x, Dp.colour x = 1) (m : ThirdMatch D D' true)
    (hpos : ∀ i, D.IsPositive (m.corner i))
    (b : BigonInsertion D Dp (m.corner 2, true) (m.corner 1, true)) (N : ℕ) :
    ∃ (p : ℕ) (e : Fin p ⊕ Fin 3 ≃ Fin D.numCrossings)
      (e' : Fin p ⊕ Fin 3 ≃ Fin D'.numCrossings) (g : Fin p ⊕ Fin 5 ≃ Fin Dp.numCrossings),
      (∀ a, g (.inr a) = ![b.crossing (m.corner 0), b.crossing (m.corner 1),
        b.crossing (m.corner 2), b.near, b.far] a) ∧
      (∀ i, Dp.IsPositive (g (.inr (lowerThree i)))) ∧
      (∀ i, Dp.IsPositive (g (.inr (upperThree i)))) ∧
      (∀ c, D'.IsPositive (e' (.inl c)) ↔ D.IsPositive (e (.inl c))) ∧
      (localFamily hD e N ℤ).Equivalent (cubeFamily hDp g lowerThree N ℤ) ∧
      (localFamily hD' e' N ℤ).Equivalent (cubeFamily hDp g upperThree N ℤ) := by
  obtain ⟨p, e, e', g, he, he', hf, hg, hga⟩ :=
    b.exists_splits m.triangle.injective m.crossing
  obtain ⟨a₀, a₁, a₂⟩ := upperCrossing_apply m b
  have hlo : ∀ i, g (.inr (lowerThree i)) = b.crossing (m.corner i) := fun i => by
    rw [hga]; fin_cases i <;> rfl
  have hup : ∀ i, g (.inr (upperThree i)) = upperCrossing m b (m.corner i.rev) := fun i => by
    rw [hga]
    fin_cases i
    exacts [a₂.symm, a₁.symm, a₀.symm]
  have posLo : ∀ i, Dp.IsPositive (g (.inr (lowerThree i))) := fun i => by
    rw [hlo, b.positive_iff]; exact hpos i
  have posUp : ∀ i, Dp.IsPositive (g (.inr (upperThree i))) := fun i => by
    rw [hga]
    fin_cases i
    exacts [(b.positive_iff _).2 (hpos 1), (b.positive_iff _).2 (hpos 2), b.near_positive]
  have hout : ∀ c i, e (.inl c) ≠ m.corner i := fun c i h =>
    Sum.inl_ne_inr (e.injective (h.trans (he i).symm))
  have hLo : b.smoothMatch_lower.IsSplit e g lowerThree :=
    ⟨fun c => (hg c).symm, fun i => by rw [hlo, he]; rfl, strictMono_lowerThree⟩
  have hUp : (smoothMatch_upper m b hpos).IsSplit e' g upperThree := by
    refine ⟨fun c => ?_, fun i => ?_, strictMono_upperThree⟩
    · show upperCrossing m b (m.crossing.symm (e' (.inl c))) = _
      rw [hf, Equiv.symm_apply_apply, upperCrossing_of_ne m b (hout c), hg]
    · show upperCrossing m b (m.crossing.symm (e' (.inr i))) = _
      rw [he', Equiv.symm_apply_apply, hup]
  refine ⟨p, e, e', g, hga, posLo, posUp, fun c => by rw [hf, m.positive_iff], ?_, ?_⟩
  · exact hLo.equivalent_cubeFamily hD e hDp posLo N
      (smoothedShift_pair hDp b.near_positive b.far_negative N)
  · exact hUp.equivalent_cubeFamily hD' e' hDp posUp N
      (smoothedShift_pair hDp ((b.positive_iff _).2 (hpos 0)) b.far_negative N)

end DrawnDiagram

end GlFoam
