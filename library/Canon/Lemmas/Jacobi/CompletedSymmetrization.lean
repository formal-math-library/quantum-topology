import Canon.Jacobi.ChordSpace
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.Wheeling.Bijective
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The symmetrization map is a bijection of the graded completions

The relations between Jacobi diagrams are homogeneous, so a space of diagrams has a projection
onto each of its parts of given degree. A linear map between two such spaces that keeps the
degree and is injective therefore reflects the degree, and if it is bijective it induces a
bijection of the graded completions. This applies to the symmetrization map from open diagrams
onto diagrams on a circle.

## Main results

* `Jacobi.TangleSpace.degreeComponent`: the projection onto the part of degree `n`.
* `Jacobi.TangleSpace.mem_degreePart_of_map_mem`: an injective linear map that keeps the degree
  reflects it.
* `Jacobi.completedSymmetrization_bijective`: the symmetrization map on the graded completions
  is bijective.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- Identified diagrams have the same number of vertices and of legs, hence the same degree. -/
theorem degree_eq_of_iso {κ : S → SiteKind} {D E : TangleDiagram S} (h : Iso κ D E) :
    E.degree = D.degree := by
  obtain ⟨f, g, -, -⟩ := h
  unfold degree
  rw [Fintype.card_congr f, Fintype.card_congr g]

/-- Merging two legs at a new trivalent vertex keeps the degree: one leg is lost and one vertex
is gained. -/
theorem degree_fuse (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) :
    (D.fuse p q hpq).degree = D.degree := by
  have h1 : Fintype.card {l : D.L // l ≠ q} = Fintype.card D.L - 1 := by
    rw [Fintype.card_subtype_compl (· = q), Fintype.card_subtype_eq]
  have h2 : 0 < Fintype.card D.L := Fintype.card_pos_iff.mpr ⟨q⟩
  change (Fintype.card (Option D.V) + Fintype.card {l : D.L // l ≠ q}) / 2
    = (Fintype.card D.V + Fintype.card D.L) / 2
  rw [Fintype.card_option, h1]
  congr 1
  omega

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The projection of a space of diagrams onto its part of degree `n`: the class of a diagram of
degree `n` is kept, and the class of a diagram of another degree goes to zero. It is well defined
because each relation is between diagrams of one degree. -/
def degreeComponent (n : ℕ) : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun D => if D.degree = n then of k κ D else 0)
    (fun D E h => by
      rw [degree_eq_of_iso h]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      change (if D.degree = n then of k κ (D.swapSlots v i j) else 0)
        = -(if D.degree = n then of k κ D else 0)
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      change (if D.degree = n then of k κ D else 0)
        = (if D.degree = n then of k κ (D.ihxSwap v w 1 hD (by decide)) else 0)
          + (if D.degree = n then of k κ (D.ihxSwap v w 2 hD (by decide)) else 0)
      split_ifs
      · exact of_ihx D hD hvw
      · exact (add_zero 0).symm)
    (fun D s l₁ l₂ p q hpq hs hl => by
      rw [degree_fuse]
      change (if D.degree = n then of k κ (D.fuse p q hpq) else 0)
        = (if D.degree = n then of k κ D else 0)
          - (if D.degree = n then of k κ (D.permLegs (Equiv.swap p q)) else 0)
      split_ifs
      · exact of_stu D hpq hs hl
      · exact (sub_zero 0).symm)
    (fun D s ℓ hs hℓ => by
      simp only [degree_fuse]
      by_cases h : D.degree = n
      · simp only [if_pos h]
        exact of_link D hs hℓ
      · simp only [if_neg h, ite_self, Finset.sum_const_zero])

/-- The projection onto the part of degree `n` sends the class of a diagram of degree `n` to itself
and the class of a diagram of any other degree to `0`. -/
theorem degreeComponent_of (n : ℕ) (D : TangleDiagram S) :
    degreeComponent k κ n (of k κ D) = if D.degree = n then of k κ D else 0 :=
  lift_of _ _ _ _ _ _ D

/-- The projection onto the part of degree `n` fixes the part of degree `n`. -/
theorem degreeComponent_of_mem {n : ℕ} {y : TangleSpace k κ} (hy : y ∈ degreePart k κ n) :
    degreeComponent k κ n y = y := by
  refine Submodule.span_induction ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb])
    (fun r a _ ha => by rw [map_smul, ha]) hy
  rintro _ ⟨D, hD, rfl⟩
  rw [degreeComponent_of, if_pos hD]

/-- The projection onto the part of degree `n` kills the parts of the other degrees. -/
theorem degreeComponent_of_mem_of_ne {n j : ℕ} (hj : j ≠ n) {y : TangleSpace k κ}
    (hy : y ∈ degreePart k κ j) : degreeComponent k κ n y = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha => by rw [map_smul, ha, smul_zero]) hy
  rintro _ ⟨D, hD, rfl⟩
  rw [degreeComponent_of, if_neg (hD ▸ hj)]

/-- The projection onto the part of degree `n` has its values in that part. -/
theorem degreeComponent_mem (n : ℕ) (y : TangleSpace k κ) :
    degreeComponent k κ n y ∈ degreePart k κ n := by
  induction y using TangleSpace.induction_on with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | hof D =>
    rw [degreeComponent_of]
    split_ifs with h
    · exact h ▸ of_mem_degreePart k κ D
    · exact Submodule.zero_mem _
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul r x hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

variable {k κ}

/-- A linear map between spaces of diagrams that keeps the degree commutes with the projections
onto the parts of given degree. -/
theorem map_degreeComponent {κ' : S → SiteKind}
    (f : TangleSpace k κ →ₗ[k] TangleSpace k κ')
    (hf : ∀ n, ∀ x ∈ degreePart k κ n, f x ∈ degreePart k κ' n) (d : ℕ)
    (x : TangleSpace k κ) :
    f (degreeComponent k κ d x) = degreeComponent k κ' d (f x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hof D =>
    rw [degreeComponent_of]
    split_ifs with hD
    · exact (degreeComponent_of_mem k κ'
        (hf d _ (hD ▸ of_mem_degreePart k κ D))).symm
    · rw [map_zero]
      exact (degreeComponent_of_mem_of_ne k κ' hD
        (hf _ _ (of_mem_degreePart k κ D))).symm
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- An injective linear map between spaces of diagrams that keeps the degree reflects it: an
element whose image is homogeneous of degree `d` is homogeneous of degree `d`. -/
theorem mem_degreePart_of_map_mem {κ' : S → SiteKind}
    (f : TangleSpace k κ →ₗ[k] TangleSpace k κ')
    (hf : ∀ n, ∀ x ∈ degreePart k κ n, f x ∈ degreePart k κ' n)
    (hinj : Function.Injective f) {d : ℕ} {a : TangleSpace k κ}
    (h : f a ∈ degreePart k κ' d) : a ∈ degreePart k κ d := by
  have h1 := map_degreeComponent f hf d a
  rw [degreeComponent_of_mem k κ' h] at h1
  exact hinj h1 ▸ degreeComponent_mem k κ d a

end TangleSpace

open TangleSpace GradedCompletion

/-- The symmetrization map on the graded completions, from the series of open Jacobi diagrams to
the series of diagrams on a circle, is a bijection: in each degree it is the bijection of the
symmetrization map of the spaces of diagrams, which keeps the degree and so reflects it. -/
theorem completedSymmetrization_bijective (k : Type*) [Field k] [CharZero k] :
    Function.Bijective (completedSymmetrization k) := by
  have hbij := symmetrizationAt_bijective_of_circle (k := k) (s := ())
    (κ := fun _ => SiteKind.asterisk) (κ' := fun _ => SiteKind.circle) ⟨Or.inl rfl, rfl⟩
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · ext d
    have h1 := congrArg (component _ d) h
    rw [completedSymmetrization, component_mapL, component_mapL] at h1
    exact hbij.1 h1
  · choose a ha using fun d => hbij.2 (component _ d y)
    have hmem : ∀ d, a d ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d := fun d =>
      mem_degreePart_of_map_mem _
        (fun n x hx => symmetrizationAt_mem_degreePart_of_mem _ _ n x hx) hbij.1
        (by rw [ha d]; exact component_mem d y)
    refine ⟨GradedCompletion.mk _ fun d => ⟨a d, hmem d⟩, ?_⟩
    ext d
    rw [completedSymmetrization, component_mapL, component_mk, ha]

end Jacobi

end
