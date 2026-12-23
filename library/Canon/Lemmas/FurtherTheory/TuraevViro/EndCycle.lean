import Canon.Lemmas.FurtherTheory.TuraevViro.Subtriangulation
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# The boundary of the chain of a triangulated bordism

The signed sum of the top simplices of a triangulated bordism has as its boundary that of the
target minus that of the source.

* `FurtherTheory.incidence`: the coefficient of a simplex in the boundary.
* `FurtherTheory.incidence_out`, `FurtherTheory.incidence_in`,
  `FurtherTheory.incidence_eq_zero`: its values at the simplices of the two ends and at the others.
* `FurtherTheory.singularChainBoundary_signedChain_bordism`: the boundary.
-/

open AlgebraicTopology DefectTQFT
open scoped Manifold

noncomputable section

namespace FurtherTheory

variable {d : ℕ} {X Y : BordismB.ClosedOrientedManifold (d + 1)}

/-- In a fundamental cycle made of the top simplices of a triangulation, every simplex has its
sign as coefficient. -/
theorem eq_sign_of_isFundamentalCycle (τ : OrderedTriangulation X)
    {c : τ.toTriangulation.Simplex (d + 1) → ℤ}
    (hc : Manifold.IsFundamentalCycle X.orientation (∑ r, Finsupp.single r.toSSet (c r)))
    (r : τ.toTriangulation.Simplex (d + 1)) : c r = τ.sign r := by
  classical
  let b : stdSimplex ℝ (Fin (d + 1 + 1)) := stdSimplex.barycenter
  have hb : ∀ i, b i ≠ 0 := fun i => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hx : (𝓡 (d + 1)).IsInteriorPoint (r.toSingular b) := BoundarylessManifold.isInteriorPoint
  have hloc := τ.isOfClass.isLocalCycleAt_single_of_isFundamentalCycle τ.isFundamentalCycle r hb
  have h1 : HomologousRel {r.toSingular b}ᶜ (Finsupp.single r.toSSet (c r))
      (∑ r, Finsupp.single r.toSSet (c r)) := by
    refine .of_sub (.of_mem ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), add_sub_cancel_left]
    refine Submodule.sum_mem _ fun t ht => single_mem_singularChainsIn_of_forall_mem _
      (fun y hy => ?_) _
    rw [TriangulationB.Simplex.toMap_toSSet] at hy
    exact (Finset.mem_erase.1 ht).1 (TriangulationB.Simplex.eq_of_toSingular_eq hb hy)
  have h2 := (Manifold.IsLocalCycleAt.homologousRel hc.1 hx hloc (hc.2.2 _ hx)).trans h1.symm
  by_contra hne
  refine hloc.zsmul_not_homologousRel_zero hc.1 hx (N := c r * τ.sign r - 1)
    (fun h => hne ?_) ?_
  · have h3 := congrArg (· * (τ.sign r : ℤ)) (sub_eq_zero.1 h)
    simpa [mul_assoc, ← Units.val_mul] using h3
  · rw [Finsupp.smul_single, smul_eq_mul, sub_mul, mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, mul_one, one_mul, Finsupp.single_sub]
    exact h2.sub_zero

/-- The coefficient of a simplex of codimension one in the boundary of the chain of signs on the top
simplices. -/
def incidence {Z : Type} [TopologicalSpace Z] {T : TriangulationB Z} (ε : T.Simplex (d + 1) → ℤˣ)
    (t : T.Simplex d) : ℤ :=
  ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
    if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0

variable {W : BordismB X Y} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  (t : BordismTriangulation W τ₁ τ₂)

/-- The two ends of a bordism are disjoint. -/
theorem inEnd_ne_outEnd (W : BordismB X Y) (x : X.carrier) (y : Y.carrier) :
    W.inEnd x ≠ W.outEnd y := fun h =>
  Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩

/-- The two ends of a bordism have no singular simplex in common. -/
theorem singularChainPush_apply_eq_zero {S S' Z : Type} [TopologicalSpace S] [TopologicalSpace S']
    [TopologicalSpace Z] {j : C(S, Z)} {j' : C(S', Z)} (h : ∀ x y, j x ≠ j' y) {n : ℕ}
    (y : singularChain S' n) (σ) :
    singularChainPush n j' y (singularSimplexMap n j σ) = 0 := by
  classical
  by_contra hne
  obtain ⟨σ', -, hσ'⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
    (Finsupp.mem_support_iff.2 hne))
  exact h _ _ (congrArg (fun σ => SingularSimplex.toMap σ stdSimplex.barycenter) hσ').symm

/-- Where the boundary of the chain of a triangulated bordism is a chain of the target minus one of
the source, these consist of the simplices of the ends with their coefficients. -/
theorem eq_sum_incidence {y : singularChain X.carrier (d + 1)}
    {y' : singularChain Y.carrier (d + 1)}
    (h : singularChainBoundary W.carrier (d + 2) (t.toTriangulation.signedChain t.sign) =
      singularChainPush (d + 1) W.outEnd y' - singularChainPush (d + 1) W.inEnd y) :
    y' = ∑ r, Finsupp.single r.toSSet
        (incidence t.sign ((isSubtriangulation_out t).simplex r)) ∧
      y = ∑ r, Finsupp.single r.toSSet
        (-incidence t.sign ((isSubtriangulation_in t).simplex r)) := by
  have h' := (TriangulationB.singularChainBoundary_signedChain t.sign).symm.trans h
  constructor
  · refine (isSubtriangulation_out t).eq_sum_single (z := -singularChainPush (d + 1) W.inEnd y)
      (fun σ => ?_) (h'.trans (sub_eq_add_neg _ _))
    rw [Finsupp.neg_apply, singularChainPush_apply_eq_zero
      fun x y => (inEnd_ne_outEnd W y x).symm, neg_zero]
  · simp only [Finsupp.single_neg, Finset.sum_neg_distrib]
    exact neg_eq_iff_eq_neg.1 ((isSubtriangulation_in t).eq_sum_single (y := -y)
      (fun σ => singularChainPush_apply_eq_zero (inEnd_ne_outEnd W) y' σ)
      (h'.trans (by rw [map_neg]; abel)))

/-- At a simplex of the target the boundary of the chain of a triangulated bordism has its sign as
coefficient. -/
theorem incidence_out (r : τ₂.toTriangulation.Simplex (d + 1)) :
    incidence t.sign ((isSubtriangulation_out t).simplex r) = τ₂.sign r := by
  obtain ⟨y, y', -, hy', hb⟩ := W.exists_isFundamentalCycle_ends t.isFundamentalCycle
  exact eq_sign_of_isFundamentalCycle τ₂ ((eq_sum_incidence t hb).1 ▸ hy') r

/-- At a simplex of the source the boundary of the chain of a triangulated bordism has the opposite
of its sign as coefficient. -/
theorem incidence_in (r : τ₁.toTriangulation.Simplex (d + 1)) :
    incidence t.sign ((isSubtriangulation_in t).simplex r) = -τ₁.sign r := by
  obtain ⟨y, y', hy, -, hb⟩ := W.exists_isFundamentalCycle_ends t.isFundamentalCycle
  exact neg_eq_iff_eq_neg.1 (eq_sign_of_isFundamentalCycle τ₁ ((eq_sum_incidence t hb).2 ▸ hy) r)

/-- A simplex with a coefficient in the boundary of the chain of a triangulated bordism is one of
the source or of the target. -/
theorem incidence_eq_zero (s : t.toTriangulation.Simplex (d + 1))
    (h₁ : ∀ r, (isSubtriangulation_in t).simplex r ≠ s)
    (h₂ : ∀ r, (isSubtriangulation_out t).simplex r ≠ s) : incidence t.sign s = 0 := by
  classical
  by_contra hne
  have hb := t.isFundamentalCycle.2.1
  have hs :
      singularChainBoundary W.carrier (d + 2) (t.toTriangulation.signedChain t.sign) s.toSSet =
      incidence t.sign s := by
    rw [TriangulationB.singularChainBoundary_signedChain, Finsupp.finsetSum_apply,
      Finset.sum_eq_single s (fun u _ hu => by
        rw [Finsupp.single_apply, if_neg fun e => hu (TriangulationB.Simplex.injective_toSSet e)])
        (fun hu => absurd (Finset.mem_univ s) hu), Finsupp.single_eq_same]
    rfl
  have h := (mem_singularChainsIn_iff _).1 hb s.toSSet
    (Finsupp.mem_support_iff.2 (hs.trans_ne hne)) stdSimplex.barycenter
  rw [TriangulationB.Simplex.toMap_toSSet, W.boundary_eq, W.image_inCollar_zero,
    W.image_outCollar_zero] at h
  rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
  · obtain ⟨r, hr⟩ := (isSubtriangulation_in t).exists_simplex_eq s hx
    exact h₁ r hr
  · obtain ⟨r, hr⟩ := (isSubtriangulation_out t).exists_simplex_eq s hx
    exact h₂ r hr

/-- **The boundary of the chain of a triangulated bordism** is that of the target minus that of the
source. -/
theorem singularChainBoundary_signedChain_bordism :
    singularChainBoundary W.carrier (d + 2) (t.toTriangulation.signedChain t.sign) =
      singularChainPush (d + 1) W.outEnd (τ₂.toTriangulation.signedChain τ₂.sign) -
        singularChainPush (d + 1) W.inEnd (τ₁.toTriangulation.signedChain τ₁.sign) := by
  obtain ⟨y, y', -, -, hb⟩ := W.exists_isFundamentalCycle_ends t.isFundamentalCycle
  obtain ⟨e₂, e₁⟩ := eq_sum_incidence t hb
  simp only [incidence_out, incidence_in, neg_neg] at e₁ e₂
  rw [hb, e₁, e₂]
  rfl

end FurtherTheory

end
