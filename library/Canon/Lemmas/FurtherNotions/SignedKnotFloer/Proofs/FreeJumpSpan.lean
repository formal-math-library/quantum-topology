/-
Lemmas only: two families with free jumps at a common generator span the same windings.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.LevelPassage
import Canon.Lemmas.FloerAnalysis.CLS.DegreeRelation
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.MINUS.Spanned

/-!
# Free jumps keep the span

The domain of a class of discs from a generator of two families to itself has one jump along each
circle, and these jumps are the coefficients of a relation between the windings of the maps to the
circle along the circles.  So if such classes take all jumps along either family, the windings along
each circle of one family are combinations of those along the other, and with a third family either
spans the windings of all loops as soon as the other does.

## Main results

* `FurtherNotions.SignedKnotFloer.sum_jump_mul_degree_eq_zero_of_class`: the relation.
* `FurtherNotions.SignedKnotFloer.isSpanned_iff_of_hasFreeJumps`: the spans.
-/

open Set Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open HeegaardFloer.CurveFamily FloerAnalysis.Surgery FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

/-- The domain of a class from a generator to itself has one jump along each circle of the first
family and one along each of the second. -/
theorem exists_constant_jumps {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} {x : SymmetricProductSpace S d}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {f : S → ℤ}
    (hf : FloerAnalysis.IsDomain (range ∘ a) (range ∘ b) φ f) :
    ∃ m n : Fin d → ℤ,
      (∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump f (a k) t (m k)) ∧
        ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump f (b k) t (n k) := by
  have key : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → ∀ {s t : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = x →
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = x →
      ∃ m : Fin d → ℤ, ∀ k u, crossCount u (s k) (t k) = m k := by
    intro c hc s t hs ht
    have h : (fun k => Circle.exp (t k)) = fun k => Circle.exp (s k) :=
      (isClosedEmbedding_mk_curves hc).injective (ht.trans hs.symm)
    choose m hm using fun k => Circle.exp_eq_exp.1 (congrFun h k)
    exact ⟨m, fun k u => by rw [hm k, DomainDetermines.crossCount_add_int_mul]⟩
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hj, hj'⟩ := exists_boundary_jumps ha hb hf
  obtain ⟨m, hm⟩ := key ha hs ht
  obtain ⟨n, hn⟩ := key hb hs' ht'
  exact ⟨m, n, fun k u hu => hm k u ▸ hj k u hu, fun k u hu => hn k u ▸ hj' k u hu⟩

/-- **The relation of a loop.**  The jumps of the domain of a class from a generator to itself are
the coefficients of a relation between the windings along the circles. -/
theorem sum_jump_mul_degree_eq_zero_of_class {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [Nonempty S] {d : ℕ} {b c : Fin d → Circle → S}
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hbc : Crosses b c)
    {x : SymmetricProductSpace S d} {φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) x x}
    {f : S → ℤ} (hf : FloerAnalysis.IsDomain (range ∘ b) (range ∘ c) φ f) {m n : Fin d → ℤ}
    (hm : ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump f (b k) t (m k))
    (hn : ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump f (c k) t (n k))
    (u : C(S, Circle)) :
    ∑ k, m k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) +
      ∑ k, n k * Circle.degree (u.comp ⟨c k, hc.continuous k⟩) = 0 := by
  set C : Fin 2 → Fin d → Circle → S := ![b, c] with hC
  have hCf : ∀ i, IsCurveFamily (C i) := fun i => by fin_cases i <;> assumption
  choose H hH using fun i k => exists_isCircleLift u ((hCf i).continuous k)
  have hfin : ∀ k l, (range (b k) ∩ range (c l)).Finite := fun k l =>
    ((finite_crossings hb hc hbc k l).image fun p => b k p.1).subset <| by
      rintro _ ⟨⟨s, rfl⟩, t, ht⟩
      exact ⟨(s, t), ht.symm, rfl⟩
  have key := sum_jump_mul_degree_eq_zero hCf (f := f) (A := ![m, n]) (u := u) (H := H) ?_ ?_ ?_ hH
    (n := fun i k => Circle.degree (u.comp ⟨C i k, (hCf i).continuous k⟩))
    (fun i k θ => Circle.lift_add_two_pi (f := u.comp ⟨C i k, (hCf i).continuous k⟩) (hH i k).1
      (hH i k).2 θ)
  · simpa [hC, Fin.sum_univ_two] using key
  · intro i j hij k l
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hfin k l
      | (rw [inter_comm]; exact hfin l k)
  · intro p hp
    refine hf.eventually_eq hb hc ?_
    simpa [hC, offCurves, curveUnion, Fin.forall_fin_two] using hp
  · intro i k θ h
    fin_cases i
    · exact hm k θ fun j hj => h (mem_iUnion₂.2 ⟨1, by simp, mem_iUnion.2 ⟨j, hj⟩⟩)
    · exact hn k θ fun j hj => h (mem_iUnion₂.2 ⟨0, by simp, mem_iUnion.2 ⟨j, hj⟩⟩)

/-- **Circles whose windings are combinations** of those along the circles of `b` span, with any
further circles, no more than the circles of `b`. -/
theorem windingSpan_union_le {S : Type*} [TopologicalSpace S] {d : ℕ} {b c : Fin d → C(Circle, S)}
    (hb : ∀ k, Topology.IsEmbedding (b k)) (hc : ∀ k, Topology.IsEmbedding (c k))
    (h : ∀ k, ∃ m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp (c k)) = ∑ j, m j * Circle.degree (u.comp (b j))) (𝒜 : Set (Set S)) :
    windingSpan (𝒜 ∪ range fun k => range (c k)) ≤
      windingSpan (𝒜 ∪ range fun k => range (b k)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, hγ, hr | ⟨k, hk⟩, rfl⟩
  · exact degree_mem_windingSpan hγ (Or.inl hr)
  · obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (hc k) hk.symm
    obtain ⟨m, hm⟩ := h k
    have he : Bruschlinsky.degree (c k) = ∑ j, m j • Bruschlinsky.degree (b j) := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective x
      simpa [Bruschlinsky.degree_cls] using hm u
    rw [SetLike.mem_coe, hε, he]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (degree_mem_windingSpan (hb j) (Or.inr ⟨j, rfl⟩)))

/-- **Free jumps keep the span.**  Through a generator of `(b, c)` with free jumps the circles of
`(a, b)` and those of `(a, c)` span the windings of all loops or neither do. -/
theorem isSpanned_iff_of_hasFreeJumps {D : PointedDiagram} {z : Finset D.Surface}
    {a b c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b)
    (hc : IsDiagramFamily D c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {θ : SymmetricProductSpace D.Surface D.d} (hθ : HasFreeJumps D z b c θ) :
    (withCircles ha hc hac).IsSpanned ↔ (withCircles ha hb hab).IsSpanned := by
  have hB : IsCurveFamily b := (withCircles ha hb hab).isCurveFamily_upper
  have hC : IsCurveFamily c := (withCircles ha hc hac).isCurveFamily_upper
  have hbe := fun k => (hb.isSmoothEmbedding k).isEmbedding
  have hce := fun k => (hc.isSmoothEmbedding k).isEmbedding
  have : Nonempty D.Surface := ⟨a ⟨0, D.d_pos⟩ 1⟩
  constructor <;> refine fun h γ => ?_
  · refine windingSpan_union_le (b := fun k => ⟨b k, hB.continuous k⟩)
      (c := fun k => ⟨c k, hC.continuous k⟩) hbe hce (fun k => ?_) _ (h γ)
    obtain ⟨-, φ, f, hf, -, -, hn⟩ := hθ (Pi.single k 1)
    obtain ⟨m, -, hm, -⟩ := exists_constant_jumps hB hC hf
    refine ⟨-m, fun u => ?_⟩
    have := sum_jump_mul_degree_eq_zero_of_class hB hC hbc hf hm hn u
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    linarith
  · refine windingSpan_union_le (b := fun k => ⟨c k, hC.continuous k⟩)
      (c := fun k => ⟨b k, hB.continuous k⟩) hce hbe (fun k => ?_) _ (h γ)
    obtain ⟨⟨φ, f, hf, -, -, hm⟩, -⟩ := hθ (Pi.single k 1)
    obtain ⟨-, n, -, hn⟩ := exists_constant_jumps hB hC hf
    refine ⟨-n, fun u => ?_⟩
    have := sum_jump_mul_degree_eq_zero_of_class hB hC hbc hf hm hn u
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    linarith

end FurtherNotions.SignedKnotFloer

end
