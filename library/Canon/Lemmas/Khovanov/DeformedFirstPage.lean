/-
The first page of a deformation of the Khovanov complex.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Homology.FirstPage
import Canon.Lemmas.Khovanov.DeformedDegree
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.PlanarLeeGrading

/-!
# The first page of a deformation of the Khovanov complex

On a planar diagram with `m` components every quantum degree is congruent to `m` modulo two.  So
for a perturbation of Khovanov's differential that raises the steps `q - m ≤ -2p`, the term `E_1^p`
is the Khovanov homology of quantum degree `m - 2p`.

## Main results

* `KhovanovB.even_quantumDegree_sub_card`: the parity.
* `KhovanovB.nonempty_page_one_equiv_homology`: the term `E_1^p`.
* `KhovanovB.nonempty_directSum_page_one_equiv_homology`: all terms of the first page together.
-/

open scoped DirectSum

namespace KhovanovB

open Diagram FilteredComplex

variable {R : Type*} [CommRing R] {D : PD}

/-- Every quantum degree of a planar diagram is congruent to the number of components modulo
two. -/
theorem even_quantumDegree_sub_card (hD : D.IsPlanar) (o : D.Orientation) (x : EnhancedState D) :
    Even (x.quantumDegree o - (Fintype.card D.Component : ℤ)) := by
  have h := CubeDegree.qDegree_add_emod_two hD o (EnhancedState.equivSigma D x)
  rw [quantumDegree_eq_qDegree, D.card_component, Int.even_sub, Int.even_iff, Int.even_iff, h]

/-- The chains of one quantum degree are those supported on the generators of that degree. -/
theorem mem_quantumGrading_iff_forall (o : D.Orientation) {j : ℤ} {f : EnhancedState D → R} :
    f ∈ quantumGrading R D o j ↔ ∀ x, f x ≠ 0 → x.quantumDegree o = j := by
  rw [quantumGrading, mem_span_basisFun_iff]
  rfl

/-- The chains of one homological degree are those supported on the generators of that degree. -/
theorem mem_homologicalGrading_iff_forall (o : D.Orientation) {i : ℤ} {f : EnhancedState D → R} :
    f ∈ homologicalGrading R D o i ↔ ∀ x, f x ≠ 0 → x.homologicalDegree o = i := by
  rw [homologicalGrading, mem_span_basisFun_iff]
  rfl

/-- A non-zero value of Khovanov's differential comes from a generator of homological degree one
less and of the same quantum degree. -/
theorem exists_of_differential_ne_zero (hD : D.IsPlanar) (o : D.Orientation) {f : EnhancedState D → R}
    {y : EnhancedState D} (hy : differential R D f y ≠ 0) :
    ∃ x, f x ≠ 0 ∧ y.homologicalDegree o = x.homologicalDegree o + 1 ∧
      y.quantumDegree o = x.quantumDegree o := by
  rw [differential_apply] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨h1, h2⟩ := incidence_ne_zero hD (x := x) (y := y)
    fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
  refine ⟨x, left_ne_zero_of_mul hx, ?_, ?_⟩
  · rw [homologicalDegree_eq_height, homologicalDegree_eq_height, ← height_eq_cube,
      ← height_eq_cube, h1]
    ring
  · rw [quantumDegree_eq_qDegree, quantumDegree_eq_qDegree, ← qDegree_eq_cube,
      ← qDegree_eq_cube, h2]

/-- Khovanov's differential raises the homological degree by one and keeps the quantum degree. -/
theorem differential_mem_gradings (hD : D.IsPlanar) (o : D.Orientation) :
    (∀ i, ∀ f ∈ homologicalGrading R D o i,
        differential R D f ∈ homologicalGrading R D o (i + 1)) ∧
      ∀ j, ∀ f ∈ quantumGrading R D o j, differential R D f ∈ quantumGrading R D o j := by
  constructor
  · intro i f hf
    rw [mem_homologicalGrading_iff_forall] at hf ⊢
    intro y hy
    obtain ⟨x, hx, hh, -⟩ := exists_of_differential_ne_zero hD o hy
    rw [hh, hf x hx]
  · intro j f hf
    rw [mem_quantumGrading_iff_forall] at hf ⊢
    intro y hy
    obtain ⟨x, hx, -, hq⟩ := exists_of_differential_ne_zero hD o hy
    rw [hq, hf x hx]

/-- Khovanov homology is the homology of the differential on the chains of one bidegree. -/
theorem nonempty_bidegree_equiv_homology (o : D.Orientation) (i j : ℤ) :
    Nonempty ((↥(LinearMap.ker (differential R D) ⊓
        (homologicalGrading R D o i ⊓ quantumGrading R D o j)) ⧸
      ((homologicalGrading R D o (i - 1) ⊓ quantumGrading R D o j).map (differential R D)).comap
        (LinearMap.ker (differential R D) ⊓
          (homologicalGrading R D o i ⊓ quantumGrading R D o j)).subtype) ≃ₗ[R]
      homology R D o i j) := by
  have h : ∀ i' k, k = i' + ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) →
      homologicalGrading R D o i' ⊓ quantumGrading R D o j = bracketPiece R D k
        (j - ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) +
          2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)) := by
    intro i' k hk
    ext f
    rw [Submodule.mem_inf, mem_homologicalGrading_iff_forall, mem_quantumGrading_iff_forall,
      ← forall_and]
    refine forall_congr' fun x => ?_
    rw [homologicalDegree_eq_height, quantumDegree_eq_qDegree, ← height_eq_cube,
      ← qDegree_eq_cube]
    constructor
    · rintro ⟨h1, h2⟩ hx
      have := h1 hx
      have := h2 hx
      omega
    · intro H
      constructor <;> intro hx <;> · have := H hx
                                     omega
  exact ⟨DegreeTotal.subquotientCongr (differential R D) (h i _ rfl)
    (h (i - 1) _ (sub_add_eq_add_sub i 1 _).symm)⟩

variable {d₁ : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R)}

/-- **The first page.**  For a perturbation `d₁` of Khovanov's differential that raises the steps
of the quantum filtration, the term `E_1^p` is Khovanov homology in the quantum degree `m - 2p`,
where `m` is the number of components. -/
theorem nonempty_page_one_equiv_homology (hD : D.IsPlanar) (o : D.Orientation)
    {G : ℤ → Submodule R (EnhancedState D → R)}
    (hG : ∀ p f, f ∈ G p ↔
      ∀ x, f x ≠ 0 → x.quantumDegree o - (Fintype.card D.Component : ℤ) ≤ -2 * p)
    (hd₁ : ∀ p, ∀ f ∈ G p, d₁ f ∈ G (p + 1)) (p : ℤ) :
    Nonempty (page (differential R D + d₁) (differential R D + d₁) G G G 1 p ≃ₗ[R]
      ⨁ i : ℤ, homology R D o i ((Fintype.card D.Component : ℤ) - 2 * p)) := by
  obtain ⟨e⟩ := nonempty_page_one_equiv_bidegrees
    (fun _ _ => mem_homologicalGrading_iff_forall o) (fun _ _ => mem_quantumGrading_iff_forall o)
    hG (even_quantumDegree_sub_card hD o) (differential_mem_gradings hD o).1
    (differential_mem_gradings hD o).2 hd₁ p
  exact ⟨e.trans (DFinsupp.mapRange.linearEquiv fun i =>
    (nonempty_bidegree_equiv_homology o i _).some)⟩

/-- **The whole first page** is Khovanov homology in all bidegrees. -/
theorem nonempty_directSum_page_one_equiv_homology (hD : D.IsPlanar) (o : D.Orientation)
    {G : ℤ → Submodule R (EnhancedState D → R)}
    (hG : ∀ p f, f ∈ G p ↔
      ∀ x, f x ≠ 0 → x.quantumDegree o - (Fintype.card D.Component : ℤ) ≤ -2 * p)
    (hd₁ : ∀ p, ∀ f ∈ G p, d₁ f ∈ G (p + 1)) :
    Nonempty ((⨁ p : ℤ, page (differential R D + d₁) (differential R D + d₁) G G G 1 p) ≃ₗ[R]
      ⨁ b : ℤ × ℤ, homology R D o b.1 b.2) := by
  obtain ⟨e⟩ := nonempty_directSum_page_one_equiv
    (fun _ _ => mem_homologicalGrading_iff_forall o) (fun _ _ => mem_quantumGrading_iff_forall o)
    hG (even_quantumDegree_sub_card hD o) (differential_mem_gradings hD o).1
    (differential_mem_gradings hD o).2 hd₁
  exact ⟨e.trans (DFinsupp.mapRange.linearEquiv fun b =>
    (nonempty_bidegree_equiv_homology o b.1 b.2).some)⟩

end KhovanovB
