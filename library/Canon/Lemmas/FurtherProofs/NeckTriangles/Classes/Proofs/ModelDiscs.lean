/-
The classes of discs of a stabilised triple from those of the torus.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ModelTriangles

/-!
# The parts of a class of discs

The domain of a class of discs of the model of a stabilised triple is, on the two sides of the neck
and up to constants, that of a class of discs of the triple and that of one of the torus, and the
index is the sum of the indices.  So what is known about the classes of the torus holds for the
model.

## Main results

* `FurtherProofs.NeckTriangles.exists_isDomain_add`: the class of a domain.
* `FurtherProofs.NeckTriangles.MarkedCircles.hasOldDiscs`: the classes of the models.
-/

open Set Metric Filter Topology Manifold3 FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Surgery
  FloerTheory.AbsoluteGrading HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.NeckTriangles

/-- A constant does not change the ends of the edges. -/
theorem hasEdgeEnds_add_const {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {f : S → ℤ} {a : Fin d → Circle → S} {C : Set S} {x y : SymmetricProductSpace S d}
    {s t : Fin d → ℝ} (h : HasEdgeEnds f a C x y s t) (κ : ℤ) :
    HasEdgeEnds (fun p => f p + κ) a C x y s t :=
  ⟨h.start, h.finish, fun k θ hk => by
    have hj := (h.jump k θ hk).add (hasJump_const κ)
    rwa [add_zero] at hj⟩

/-- **The class of a domain.**  On a closed surface whose genus is the number of the curves of two
families, a function that jumps by the passages between angles of two tuples is, up to a constant,
the domain of a class of discs. -/
theorem exists_isDomain_add {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (hS : Surface.IsOfType S d 0 0) (hd : 0 < d) {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {x y : SymmetricProductSpace S d} {s t s' t' : Fin d → ℝ} {f : S → ℤ}
    (hf : ∀ p ∉ circleSet a ∪ circleSet b, ∀ᶠ q in 𝓝 p, f q = f p)
    (hA : HasEdgeEnds f a (circleSet b) x y s t) (hB : HasEdgeEnds f b (circleSet a) y x s' t') :
    ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) (κ : ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ fun p => f p + κ := by
  have := hS.compactSpace
  have := hS.connectedSpace
  have hf' : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ q in 𝓝 p, f q = f p := fun p hp =>
    hf p fun hm => hp hm
  have hj : ∀ {g g' : Fin d → Circle → S} {k θ}, (∀ j, g k (Circle.exp θ) ∉ range (g' j)) →
      g k (Circle.exp θ) ∉ circleSet g' := fun h hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact h j hj
  rcases Nat.lt_or_ge 1 d with h | h
  · obtain ⟨φ, hφ⟩ := exists_isDomain_of_jumps ha hb hab h hA.start hA.finish hB.start hB.finish hf'
      (fun k θ h => hA.jump k θ (hj h)) fun k θ h => hB.jump k θ (hj h)
    exact ⟨φ, 0, by simpa using hφ⟩
  · obtain rfl : d = 1 := by omega
    exact exists_isDomain_add_of_smallGenus hS le_rfl ha hb hab hA.start hA.finish hB.start
      hB.finish hf' (fun k θ h => hA.jump k θ (hj h)) fun k θ h => hB.jump k θ (hj h)

/-- **The classes of discs of the models** come from those of the torus. -/
theorem MarkedCircles.hasOldDiscs {T : MarkedCircles} {b : ℕ → ℕ}
    (hT : ∀ {i j : Fin 3} (_ : i < j) {x y : T.diagram.Generator i j} {e e' : AngleTorus}
      (_ : x.1 = SymmetricProductSpace.mk fun _ => e)
      (_ : y.1 = SymmetricProductSpace.mk fun _ => e') (φ : T.diagram.DiscClass x y)
      {f : AngleTorus → ℤ}
      (_ : IsDomain (range ∘ T.diagram.curve i) (range ∘ T.diagram.curve j) φ f) {μ : ℤ}
      (_ : IsMaslovIndex (range ∘ T.diagram.curve i) (range ∘ T.diagram.curve j) φ μ),
      μ = 2 * f (torusCoordinates.point 0) + T.discIndex i j e e' ∧
        ∀ K : ℕ, (∀ a, -(K : ℤ) ≤
          f (AngleTorus.proj (T.mark a)) - f (torusCoordinates.point 0)) →
          ∀ a, f (AngleTorus.proj (T.mark a)) - f (torusCoordinates.point 0) ≤ b K) :
    T.HasOldDiscs b := by
  intro D hk c hc hdis i j hij x y e e'
  have hδ := T.isTorusSystem
  set M := modelMultiDiagram D c hc hdis hδ
  intro x' y' hx' hy' φ' g hg μ' hμ'
  set m : Fin D.k := ⟨0, by omega⟩
  obtain ⟨I, J, I', hI⟩ := exists_isSumData hc hdis hδ hk m
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjb⟩ := exists_boundary_jumps
    (M.isCurveFamily_curve i) (M.isCurveFamily_curve j) hg
  have hA : HasEdgeEnds (S := M.Surface) g (M.curve i)
      (circleSet (M.curve j) ∪ circleSet (M.curve j)) x'.1 y'.1 s t :=
    ⟨hs, ht, fun k θ h => hja k θ fun l hl => h (Or.inl (mem_iUnion.2 ⟨l, hl⟩))⟩
  have hB : HasEdgeEnds (S := M.Surface) g (M.curve j)
      (circleSet (M.curve i) ∪ circleSet (M.curve i)) y'.1 x'.1 s' t' :=
    ⟨hs', ht', fun k θ h => hjb k θ fun l hl => h (Or.inl (mem_iUnion.2 ⟨l, hl⟩))⟩
  -- the parts of the domain and of its edges
  obtain ⟨f, f₂, hfc, hf₂c, hf, hf₂, hfA, hf₂B⟩ := exists_domainParts hc hdis hδ i j j fun q hq =>
    hg.eventually_eq (M.isCurveFamily_curve i) (M.isCurveFamily_curve j) fun hm => hq (Or.inl hm)
  obtain ⟨oA, nA⟩ := hasEdgeEnds_parts hc hdis hδ j j hf hf₂ x.2.1 y.2.1 (hx' ▸ hy' ▸ hA)
  obtain ⟨oB, nB⟩ := hasEdgeEnds_parts hc hdis hδ i i hf hf₂ y.2.2 x.2.2 (hy' ▸ hx' ▸ hB)
  rw [union_self] at oA nA oB nB
  rw [union_assoc, union_self] at hfA hf₂B
  -- the classes with these domains
  have hd : D.d = D.genus := by have := D.d_add_one; omega
  obtain ⟨φ, κ, hφ⟩ := exists_isDomain_add (hd ▸ D.isOfType) D.d_pos (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij.ne) hfA oA oB
  obtain ⟨φ₂, κ₂, hφ₂⟩ := exists_isDomain_add T.diagram.isOfType one_pos
    (T.diagram.isCurveFamily_curve i) (T.diagram.isCurveFamily_curve j)
    (T.diagram.transverse i j hij.ne) hf₂B nA nB
  -- their indices
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij.ne) φ
  obtain ⟨μ₂, hμ₂, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (T.diagram.isCurveFamily_curve i) (T.diagram.isCurveFamily_curve j)
    (T.diagram.transverse i j hij.ne) φ₂
  have hxW := mem_crossingPoints m hij.ne x.2
  have hyW := mem_crossingPoints m hij.ne y.2
  have hxN := mem_crossingPoints (D := T.diagram) 0 hij.ne (T.mem_torus hx')
  have hyN := mem_crossingPoints (D := T.diagram) 0 hij.ne (T.mem_torus hy')
  have E := four_mul_maslovIndex hφ (hasEdgeEnds_add_const oA κ) (hasEdgeEnds_add_const oB κ)
    hI.old.index (hI.old.system i) (hI.old.system j) (D.transverse i j hij.ne) hxW hyW hμ
  have E₂ := four_mul_maslovIndex hφ₂ (hasEdgeEnds_add_const nA κ₂) (hasEdgeEnds_add_const nB κ₂)
    hI.torus.index (hI.torus.system i) (hI.torus.system j) (T.diagram.transverse i j hij.ne) hxN hyN
    hμ₂
  rw [union_self] at hA hB
  have E' := four_mul_maslovIndex hg hA hB hI.sum.index (hI.sum.system i) (hI.sum.system j)
    (M.transverse i j hij.ne) (mem_crossingPoints (D := M) m hij.ne x'.2)
    (mem_crossingPoints (D := M) m hij.ne y'.2) hμ'
  set O : TriangleAngles M.d := ⟨s, t, s', s', s', t'⟩
  rw [← snoc_init (d := D.d) O] at E'
  have hcor : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {f : S → ℤ}
      {a b : Fin d → Circle → S} {C C' W : Set S} {x y : SymmetricProductSpace S d}
      {s t s' t' : Fin d → ℝ}, HasEdgeEnds f a C x y s t → HasEdgeEnds f b C' y x s' t' →
      (∀ p ∈ SymmetricProductSpace.points x, p ∈ W) →
      (∀ p ∈ SymmetricProductSpace.points y, p ∈ W) →
      HasCornersIn W a b b ⟨s, t, s', s', s', t'⟩ := fun hA hB hx hy k =>
    have h := mem_of_hasEdgeEnds hB hy hx k
    ⟨mem_of_hasEdgeEnds hA hx hy k, h, h.1, h.1⟩
  have key := hI.index_eq (κ := -κ) (κ₂ := -κ₂) (hcor oA oB hxW hyW) (hcor nA nB hxN hyN)
    (fun p hp => by rw [hfc p hp]) (fun p hp _ => by rw [hf p hp]; ring)
    (fun y hy _ => by rw [hf₂ y hy]; ring) E E₂ E'
  obtain ⟨hT₁, hT₂⟩ := hT hij (x := ⟨_, T.mem_torus hx'⟩) (y := ⟨_, T.mem_torus hy'⟩) rfl rfl φ₂ hφ₂
    hμ₂
  refine ⟨φ, fun p => f p + κ, μ, -κ,
    fun a => f₂ (AngleTorus.proj (T.mark a)) - f₂ (torusCoordinates.point 0), hφ, hμ, ?_,
    fun p hp _ => ?_, fun a => ?_, fun K hK => ?_⟩
  · rw [key, hT₁, hf₂c]
    ring
  · rw [hf p hp]
    ring
  · rw [hf₂ _ (T.mark_mem hc a).2, hf₂c]
    ring
  · simpa only [add_sub_add_right_eq_sub] using hT₂ K
      (by simpa only [add_sub_add_right_eq_sub] using hK)

end FurtherProofs.NeckTriangles

end
