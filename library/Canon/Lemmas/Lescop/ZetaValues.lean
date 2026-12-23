import Canon.Lemmas.Braid.ClosureComponents
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.Vogel.BraidForm
import Canon.Lemmas.Diagram.Vogel.Reduction
import Canon.Lemmas.Homfly.DiagramInvariant
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Lescop.ClosurePotential
import Canon.Lemmas.Lescop.PotentialVogel
import Canon.Lemmas.MelvinMorton.ConwayDiagram
import Canon.Lescop.Invariant

/-!
# Lescop's formula on knots and on links with zero linking matrix

Vogel's moves lead from a diagram to a closed braid and keep a potential polynomial, so every
link with a component has a coefficient `ζ`. On a framed knot the formula is
`Δ''(1)/2 - 1/24 - (f² + 1)/24 + |f|/8`, the same from every diagram. On a link with two or more
components and zero linking matrix only the term of the whole link is left: the formula is `ζ`.

## Main results

* `Lescop.exists_isZeta`: every link with a component has a coefficient.
* `Lescop.isFormulaValue_knot_iff`: the value of the formula on a framed knot.
* `Lescop.isLescopInvariant_knot`: the value read from a surgery on a knot.
* `Lescop.exists_isLescopInvariant_knot`: a manifold with this value exists.
* `Lescop.isFormulaValue_iff_isZeta_of_linkingMatrix_eq_zero`.
-/

noncomputable section

open Diagram
open scoped Manifold

namespace Lescop

/-- Every diagram of a link with two components or more has a potential polynomial. -/
theorem exists_isPotentialPolynomial {k : ℕ} (hk : 2 ≤ k) {D : PD} {o : D.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : D.IsDiagramOf o L) : ∃ P, IsPotentialPolynomial D o P := by
  obtain ⟨Y, hXY, hY, -⟩ := PD.exists_vogel_chain ⟨D, o⟩
  have key : ∀ Z, Relation.ReflTransGen PD.IsVogelStep ⟨D, o⟩ Z →
      (∃ M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        Z.1.IsDiagramOf Z.2 M) ∧
      ∀ P, IsPotentialPolynomial Z.1 Z.2 P → ∃ Q, IsPotentialPolynomial D o Q := by
    intro Z hZ
    induction hZ with
    | refl => exact ⟨⟨L, h⟩, fun P hP => ⟨P, hP⟩⟩
    | @tail A C _ hstep ih =>
      obtain ⟨⟨M, hM⟩, hpol⟩ := ih
      obtain ⟨k', M', hM'⟩ := C.1.exists_isDiagramOf C.2
      obtain rfl : k' = k := by
        rw [← hM'.numComponents_eq, ← hstep.numComponents_eq, hM.numComponents_eq]
      refine ⟨⟨M', hM'⟩, fun P hP => ?_⟩
      obtain ⟨Q, hQ, -⟩ := exists_isPotentialPolynomial_of_isVogelStep hstep hP
      exact hpol Q hQ
  obtain ⟨⟨M, hM⟩, hpol⟩ := key Y hXY
  obtain ⟨w, hw⟩ := PD.exists_isoCarrying_closureDiagram_of_not_hasDefect hY
  have hcard := (hM.of_isoCarrying hw).toSphere.card_component
  obtain ⟨N, hN⟩ : ∃ N, Y.1.numCircles (Y.1.seifertResolution Y.2) = N + 1 := by
    obtain ⟨B, f, -⟩ := _root_.Braid.ClosedBraid.exists_isClosedBraid_of_card w hcard
    exact Nat.exists_eq_succ_of_ne_zero (f ⟨0, by omega⟩).pos.ne'
  revert w
  rw [hN]
  intro w hw hcard
  obtain ⟨P, lab, hP, -⟩ := exists_closurePotential w (by omega)
  obtain ⟨Q, hQ, -⟩ := exists_isPotentialPolynomial_of_isoCarrying hw hP
  exact hpol Q hQ

variable {n : ℕ}

/-- Every link of the 3-sphere with a component has a coefficient `ζ`. -/
theorem exists_isZeta (hn : 0 < n)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ z, IsZeta L z := by
  obtain ⟨L₀, hL⟩ := L.exists_isotopic_toSphere
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L₀
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · exact ⟨_, D, o, ⟨L₀, hL, hD⟩, Or.inl ⟨by omega, rfl⟩⟩
  · obtain ⟨P, hP⟩ := exists_isPotentialPolynomial h2 hD
    exact ⟨_, D, o, ⟨L₀, hL, hD⟩, Or.inr ⟨h2, P, hP, rfl⟩⟩

/-- All diagrams of a knot of the 3-sphere give the same `ζ`. -/
theorem isZeta_knot_iff {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : PD} {o : D.Orientation} (h : D.IsDiagramOfSphere o K) (z : ℚ) :
    IsZeta K z ↔ z = secondDerivative (LinkPoly.symmetrizedAlexander D o) / 2 - 1 / 24 := by
  refine ⟨?_, fun hz => ⟨D, o, h, Or.inl ⟨rfl, hz⟩⟩⟩
  rintro ⟨D', o', h', ⟨-, rfl⟩ | ⟨h2, -⟩⟩
  · obtain ⟨K₀, hK, hD⟩ := h
    obtain ⟨K₁, hK', hD'⟩ := h'
    rw [LinkPoly.symmetrizedAlexander, LinkPoly.symmetrizedAlexander,
      LinkPoly.conway_eq_of_isDiagramOf hD'
        (hD.of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere (hK.symm.trans hK')))]
  · omega

/-- A sublink with all the components in their order is the link. -/
theorem isZeta_sublink_orderEmb_iff
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {m : ℕ} (e : Fin m ↪o Fin n) (hm : m = n) (z : ℚ) :
    IsZeta (L.sublink e.toEmbedding) z ↔ IsZeta L z := by
  subst hm
  have he : e.toEmbedding = Function.Embedding.refl _ :=
    Function.Embedding.ext fun j => congrFun e.strictMono.eq_id j
  rw [he]
  rfl

/-- A knot is its only sublink with a component. -/
theorem filter_nonempty_fin_one :
    ((Finset.univ : Finset (Finset (Fin 1))).filter (·.Nonempty)) = {Finset.univ} := by
  decide

/-- **The formula on a framed knot** is `Δ''(1)/2 - 1/24 - (f² + 1)/24 + |f|/8`. -/
theorem isFormulaValue_knot_iff
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {D : PD} {o : D.Orientation} (h : D.IsDiagramOfSphere o L.toLink) (x : ℚ) :
    IsFormulaValue L x ↔ x = secondDerivative (LinkPoly.symmetrizedAlexander D o) / 2 - 1 / 24 -
      ((L.framing 0 : ℚ) ^ 2 + 1) / 24 + |(L.framing 0 : ℚ)| / 8 := by
  set E := L.toLink.linkingMatrix L.framing with hE
  have hE0 : ∀ i j, E i j = L.framing 0 := fun i j => by
    rw [hE, Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Knot.Link.linkingMatrix]
  have hF : ∀ (m : ℕ) (e : Fin m ↪o Fin 1), m = 1 →
      figureEightLinking (E.submatrix e e) = L.framing 0 ^ 2 + 1 := by
    rintro m e rfl
    simp [figureEightLinking, cycleWeight, hE0, sq]
  have hval : ∀ ζ : Finset (Fin 1) → ℚ,
      (∑ J ∈ (Finset.univ : Finset (Finset (Fin 1))).filter (·.Nonempty),
          ((E.submatrix (Subtype.val : {i // i ∉ J} → Fin 1) Subtype.val).det : ℚ) *
            (ζ J + (-1) ^ J.card *
              (figureEightLinking (E.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) : ℚ) /
                24)) + (E.det : ℚ) * ((E.map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8 =
        ζ Finset.univ - ((L.framing 0 : ℚ) ^ 2 + 1) / 24 + |(L.framing 0 : ℚ)| / 8 := fun ζ => by
    have : IsEmpty {i : Fin 1 // i ∉ (Finset.univ : Finset (Fin 1))} :=
      ⟨fun i => i.2 (Finset.mem_univ _)⟩
    rw [filter_nonempty_fin_one, Finset.sum_singleton, Matrix.det_isEmpty, hF _ _ (by simp),
      Matrix.signature_map_intCast_of_subsingleton _ 0, Matrix.det_fin_one, hE0, ← Int.cast_mul,
      Int.mul_sign_self, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [hval, (isZeta_knot_iff h _).1 ((isZeta_sublink_orderEmb_iff _ _ (by simp) _).1
      (hζ Finset.univ Finset.univ_nonempty))]
  · rintro rfl
    refine ⟨fun _ => secondDerivative (LinkPoly.symmetrizedAlexander D o) / 2 - 1 / 24,
      fun J hJ => ?_, (hval fun _ => secondDerivative (LinkPoly.symmetrizedAlexander D o) / 2 -
        1 / 24).symm⟩
    have hJ1 : J.card = 1 := le_antisymm (by simpa using J.card_le_univ) (Finset.card_pos.2 hJ)
    exact (isZeta_sublink_orderEmb_iff _ _ hJ1 _).2 ((isZeta_knot_iff h _).2 rfl)

/-- The sign read from a framed knot is `-1` exactly for a negative framing. -/
theorem ofFormulaValue_knot
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ℚ) :
    IsLescopInvariant.ofFormulaValue L x = if L.framing 0 < 0 then -x else x := by
  have hm : (L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (L.framing 0 : ℝ) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Knot.Link.linkingMatrix]
  rw [IsLescopInvariant.ofFormulaValue, hm, Matrix.negInertia_diagonal, Fintype.card_subtype]
  by_cases hf : L.framing 0 < 0
  · have h' : (L.framing 0 : ℝ) < 0 := by exact_mod_cast hf
    simp [hf, h']
  · have h' : ¬(L.framing 0 : ℝ) < 0 := by exact_mod_cast hf
    simp [hf, h']

/-- **The value read from surgery on a knot with framing `ε = ±1`** is `ε Δ''(1)/2`. -/
theorem isLescopInvariant_knot (M : BordismB.ClosedOrientedManifold 3)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {D : PD} {o : D.Orientation} (h : D.IsDiagramOfSphere o L.toLink)
    (hf : L.framing 0 = 1 ∨ L.framing 0 = -1)
    (hM : Kirby.IsSurgery L M.carrier M.orientation) :
    IsLescopInvariant M
      (L.framing 0 * secondDerivative (LinkPoly.symmetrizedAlexander D o) / 2) := by
  refine ⟨1, L, _, hM, (isFormulaValue_knot_iff L h _).2 rfl, ?_⟩
  rw [ofFormulaValue_knot]
  rcases hf with hf | hf <;> rw [hf] <;> norm_num <;> ring

/-- Surgery with framing `ε = ±1` on the knot of a diagram gives a manifold with the invariant
`ε Δ''(1)/2`: `ε` for a trefoil. -/
theorem exists_isLescopInvariant_knot
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : PD} {o : D.Orientation} (h : D.IsDiagramOfSphere o K) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery ⟨K, fun _ => ε⟩ M.carrier M.orientation ∧
        IsLescopInvariant M
          (ε * secondDerivative (LinkPoly.symmetrizedAlexander D o) / 2) := by
  let L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    ⟨K, fun _ => ε⟩
  obtain ⟨M, _, _, _, o', hT2, hS⟩ := Kirby.exists_isSurgery_of_intFramedLink L
  have := hT2
  have := hS.compactSpace
  exact ⟨⟨M, o'⟩, hS, isLescopInvariant_knot ⟨M, o'⟩ L h hε hS⟩

/-- With zero linking matrix and two components or more the terms of the proper sublinks, the
figure-eight linkings and the signature vanish: **the formula is `ζ`**. -/
theorem isFormulaValue_iff_isZeta_of_linkingMatrix_eq_zero (hn : 2 ≤ n)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hE : L.toLink.linkingMatrix L.framing = 0) (x : ℚ) :
    IsFormulaValue L x ↔ IsZeta L.toLink x := by
  classical
  have hfe : ∀ (m : ℕ) (e : Fin m ↪o Fin n), 2 ≤ m →
      figureEightLinking ((0 : Matrix (Fin n) (Fin n) ℤ).submatrix e e) = 0 := by
    intro m e hm
    rw [figureEightLinking, if_neg (by omega), add_zero]
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left ?_ _
    refine List.prod_eq_zero (List.mem_iff_getElem.2 ⟨0, ?_, ?_⟩) <;>
      simp [List.length_rotate]
  have hval : ∀ ζ : Finset (Fin n) → ℚ,
      (∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (·.Nonempty),
          (((0 : Matrix (Fin n) (Fin n) ℤ).submatrix
              (Subtype.val : {i // i ∉ J} → Fin n) Subtype.val).det : ℚ) *
            (ζ J + (-1) ^ J.card *
              (figureEightLinking ((0 : Matrix (Fin n) (Fin n) ℤ).submatrix
                (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) : ℚ) / 24)) +
      ((0 : Matrix (Fin n) (Fin n) ℤ).det : ℚ) *
        (((0 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8 =
      ζ Finset.univ := fun ζ => by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [Finset.sum_eq_single Finset.univ]
    · have : IsEmpty {i : Fin n // i ∉ (Finset.univ : Finset (Fin n))} :=
        ⟨fun i => i.2 (Finset.mem_univ _)⟩
      rw [Matrix.det_isEmpty, Matrix.det_zero, hfe _ _ (by simpa using hn)]
      simp
    · intro J _ hJ
      obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by simpa [Finset.eq_univ_iff_forall] using hJ
      have : Nonempty {i // i ∉ J} := ⟨⟨i, hi⟩⟩
      rw [show (0 : Matrix (Fin n) (Fin n) ℤ).submatrix (Subtype.val : {i // i ∉ J} → Fin n)
        Subtype.val = 0 from rfl, Matrix.det_zero]
      simp
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.univ_nonempty⟩) h
  unfold IsFormulaValue
  rw [hE]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [hval]
    exact (isZeta_sublink_orderEmb_iff _ _ (by simp) _).1
      (hζ Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  · intro hx
    choose z hz using fun J : {J : Finset (Fin n) // J.Nonempty} =>
      exists_isZeta (Finset.card_pos.2 J.2) (L.toLink.sublink (J.1.orderEmbOfFin rfl).toEmbedding)
    refine ⟨fun J => if hJ : J = Finset.univ then x else if h : J.Nonempty then z ⟨J, h⟩ else 0,
      fun J hJ => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · subst h
        exact (isZeta_sublink_orderEmb_iff _ _ (by simp) _).2 hx
      · exact hz ⟨J, hJ⟩
    · rw [hval, dif_pos rfl]

end Lescop
