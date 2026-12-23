/-
The doubling of the components of open diagrams.
-/
import Canon.Lemmas.Jacobi.OneLoop.Structure
import Canon.Lemmas.Jacobi.SplitMap
import Canon.Lemmas.Jacobi.SplitSumUnion
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Series of connected open diagrams

Splitting the components of an open diagram in two and multiplying the parts gives back the
diagram as often as it has such splittings.  This is an endomorphism of the algebra of open
diagrams, and an element that it doubles is a combination of connected diagrams.  So the
logarithm of a series that it squares is a series of connected diagrams.

## Main results

* `Jacobi.OpenSpace.mem_connectedSpan_of_doubling`: the doubled elements are connected.
* `Jacobi.OpenSpace.component_log_mem_connectedSpan`: the logarithm of a squared series.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

variable {k : Type*} [Field k] [CharZero k]


namespace TangleDiagram

open Classical in
/-- The number of the ways of sending the components of a diagram to two sides. -/
def colourCount {S : Type} (D : TangleDiagram S) : ℕ :=
  (Finset.univ.filter fun c : D.V ⊕ D.L → Fin 2 => D.IsNodeColoring c).card

/-- A diagram with exactly two such ways is connected. -/
theorem connected_of_colourCount {S : Type} (D : TangleDiagram S) (h : D.colourCount = 2) :
    D.graph.Connected := by
  classical
  have hsub : ∀ c : D.V ⊕ D.L → Fin 2, D.IsNodeColoring c →
      c ∈ Finset.univ.filter fun c => D.IsNodeColoring c := fun c hc => by simpa using hc
  rcases isEmpty_or_nonempty (D.V ⊕ D.L) with he | ⟨⟨a₀⟩⟩
  · have : D.colourCount ≤ 1 := Finset.card_le_one_of_subsingleton _
    omega
  refine ⟨⟨a₀⟩, fun a b => ?_⟩
  by_contra hab
  set c : D.V ⊕ D.L → Fin 2 := fun z => if D.graph.Linked a z then 0 else 1 with hc
  have hcn : D.IsNodeColoring c := fun x => by
    have e : D.graph.Linked a (Diagram.vertexOf x) ↔
        D.graph.Linked a (Diagram.vertexOf (D.graph.pair x)) :=
      ⟨fun h => h.trans (Diagram.linked_pair _ x),
        fun h => h.trans (Diagram.linked_pair _ x).symm⟩
    simp [c, e]
  have h3 : ({fun _ => 0, fun _ => 1, c} : Finset (D.V ⊕ D.L → Fin 2)) ⊆
      Finset.univ.filter fun c => D.IsNodeColoring c := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact hsub _ fun _ => rfl
    · exact hsub _ fun _ => rfl
    · exact hsub _ hcn
  have ha : c a = 0 := if_pos (Diagram.Linked.refl _ _)
  have hb : c b = 1 := if_neg hab
  have h01 : (fun _ : D.V ⊕ D.L => (0 : Fin 2)) ≠ fun _ => 1 := fun e =>
    absurd (congrFun e a₀) (by decide)
  have h0c : (fun _ : D.V ⊕ D.L => (0 : Fin 2)) ≠ c := fun e =>
    absurd ((congrFun e b).trans hb) (by decide)
  have h1c : (fun _ : D.V ⊕ D.L => (1 : Fin 2)) ≠ c := fun e =>
    absurd ((congrFun e a).trans ha) (by decide)
  have hcard : 3 ≤ D.colourCount := by
    refine le_trans ?_ (Finset.card_le_card h3)
    simp [h01, h0c, h1c]
  omega

end TangleDiagram

namespace OpenSpace

/-- The two parts of a splitting of an open diagram multiply to the diagram. -/
theorem of_part_mul_of_part (D : TangleDiagram Unit) {c : D.V ⊕ D.L → Fin 2}
    (hc : D.IsNodeColoring c) :
    (of k (fun _ : Unit => SiteKind.asterisk) (D.part c hc 0) * of k (fun _ : Unit => SiteKind.asterisk) (D.part c hc 1) : OpenSpace k) =
      of k (fun _ : Unit => SiteKind.asterisk) D := by
  rw [OpenSpace.of_mul_of]
  let join : ∀ (α : Type) (d : α → Fin 2), {a // d a = 0} ⊕ {a // d a = 1} ≃ α := fun α d =>
    Equiv.ofBijective (Sum.elim Subtype.val Subtype.val)
      ⟨fun x y h => by
        rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases y with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
          obtain rfl : a = b := h <;>
          first | rfl | exact absurd (ha.symm.trans hb) (by decide),
      fun a => by
        rcases (by omega : d a = 0 ∨ d a = 1) with h | h
        · exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
        · exact ⟨Sum.inr ⟨a, h⟩, rfl⟩⟩
  refine (of_iso (D := unionAt () (D.part c hc 0) (D.part c hc 1)) (E := D)
    (Iso.of_pair (join D.V fun v => c (Sum.inl v)) (join D.L fun l => c (Sum.inr l))
      (fun x => ?_) fun _ => ?_)).symm
  · obtain ⟨z | z, rfl⟩ := (Diagram.sumEquiv (D.part c hc 0).V (D.part c hc 1).V
      (D.part c hc 0).L (D.part c hc 1).L).surjective x
    · have key : ∀ y : HalfEdge (D.part c hc 0).V (D.part c hc 0).L,
          halfEdgeEquiv (join D.V fun v => c (Sum.inl v)) (join D.L fun l => c (Sum.inr l))
            (Diagram.sumEquiv _ (D.part c hc 1).V _ (D.part c hc 1).L (Sum.inl y)) =
            D.partIncl (fun a => c a = 0) y := by
        rintro (⟨v, i⟩ | l) <;> rfl
      exact (congrArg D.graph.pair (key z)).trans
        ((D.partIncl_restrictGraph_pair _ (hc.isPart 0) z).symm.trans ((key _).symm.trans
          (congrArg _ (unionAt_pair_inl () (D.part c hc 0) (D.part c hc 1) z).symm)))
    · have key : ∀ y : HalfEdge (D.part c hc 1).V (D.part c hc 1).L,
          halfEdgeEquiv (join D.V fun v => c (Sum.inl v)) (join D.L fun l => c (Sum.inr l))
            (Diagram.sumEquiv (D.part c hc 0).V _ (D.part c hc 0).L _ (Sum.inr y)) =
            D.partIncl (fun a => c a = 1) y := by
        rintro (⟨v, i⟩ | l) <;> rfl
      exact (congrArg D.graph.pair (key z)).trans
        ((D.partIncl_restrictGraph_pair _ (hc.isPart 1) z).symm.trans ((key _).symm.trans
          (congrArg _ (unionAt_pair_inr () (D.part c hc 0) (D.part c hc 1) z).symm)))
  · exact perm_of_forall_mem (D.legs_nodup ())
      (((unionAt () (D.part c hc 0) (D.part c hc 1)).legs_nodup ()).map
        (join D.L fun l => c (Sum.inr l)).injective)
      (fun l => D.mem_legs_unit l) fun l => List.mem_map.mpr
        ⟨(join D.L fun l => c (Sum.inr l)).symm l,
          (unionAt () (D.part c hc 0) (D.part c hc 1)).mem_legs_unit _,
          Equiv.apply_symm_apply _ l⟩

variable [Invertible (2 : k)]

/-- The product of the parts, summed over the splittings. -/
def doubling : OpenSpace k →ₗ[k] OpenSpace k :=
  splitMap (fun _ h => nomatch h) (union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl))

/-- The value on a diagram. -/
theorem doubling_of (D : TangleDiagram Unit) :
    doubling (of k (fun _ : Unit => SiteKind.asterisk) D) = (D.colourCount : k) • of k (fun _ : Unit => SiteKind.asterisk) D := by
  classical
  rw [doubling, splitMap_of, splitSum, colourCount, Nat.cast_smul_eq_nsmul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : D.IsNodeColoring c
  · rw [dif_pos hc, if_pos hc]
    exact of_part_mul_of_part D hc
  · rw [dif_neg hc, if_neg hc]

omit [CharZero k] in
/-- The doubling respects products. -/
theorem doubling_mul (x y : OpenSpace k) : doubling (x * y) = doubling x * doubling y := by
  classical
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hof E =>
      rw [OpenSpace.of_mul_of, doubling, splitMap_of, splitMap_of, splitMap_of, splitSum_unionAt]
      unfold splitSum
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hc : D.IsNodeColoring c
      · by_cases he : E.IsNodeColoring e
        · rw [dif_pos ⟨hc, he⟩, dif_pos hc, dif_pos he]
          simp only [← OpenSpace.of_mul_of, ← OpenSpace.mul_def]
          exact mul_mul_mul_comm _ _ _ _
        · rw [dif_neg fun h => he h.2, dif_neg he, mul_zero]
      · rw [dif_neg fun h => hc h.1, dif_neg hc, zero_mul]
    | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
    | hsmul r a ha => rw [mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]
  | hadd a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]

omit [CharZero k] in
/-- The doubling of the empty diagram. -/
theorem doubling_one : doubling (1 : OpenSpace k) = 1 := by
  rw [OpenSpace.one_def, doubling, splitMap_of, splitSum_empty]
  exact mul_one (1 : OpenSpace k)

/-- The doubling as an endomorphism of the algebra. -/
def doublingHom : OpenSpace k →ₐ[k] OpenSpace k :=
  AlgHom.ofLinearMap doubling doubling_one doubling_mul

/-- The doubling keeps the degree. -/
theorem doubling_mem_degreePart (d : ℕ) (x : OpenSpace k) (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    doubling x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [doubling_of]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hD, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

variable (k) in
/-- The span of the connected diagrams of a degree. -/
def connectedSpan (d : ℕ) : Submodule k (OpenSpace k) :=
  Submodule.span k {x | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = d ∧
    x = of k (fun _ : Unit => SiteKind.asterisk) D}

/-- An element that is doubled is a combination of connected diagrams. -/
theorem mem_connectedSpan_of_doubling {d : ℕ} {x : OpenSpace k}
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) (h : doubling x = (2 : k) • x) :
    x ∈ connectedSpan k d := by
  classical
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.mp hx
  choose D hD hg using fun i => (g i).2
  let s : Finset ℕ := (Finset.univ.image fun i => (D i).colourCount).erase 2
  let T : Polynomial k := ∏ j ∈ s, (Polynomial.X - Polynomial.C (j : k))
  have hT : T.eval 2 ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    intro e
    have e' : ((2 : ℕ) : k) = (j : k) := by exact_mod_cast e
    exact (Finset.mem_erase.mp hj).1 (Nat.cast_injective e').symm
  have heig : ∀ (y : OpenSpace k) (μ : k), doubling y = μ • y →
      Polynomial.aeval doubling T y = T.eval μ • y := by
    intro y μ hy
    induction T using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
    | monomial m a =>
      have hpow : ((doubling (k := k)) ^ m) y = μ ^ m • y := by
        induction m with
        | zero => rw [pow_zero, pow_zero, one_smul]; rfl
        | succ m ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_smul, hy, smul_smul, pow_succ]
      rw [Polynomial.aeval_monomial, Module.End.mul_apply, hpow, Module.algebraMap_end_apply,
        Polynomial.eval_monomial, smul_smul]
  have h2 := heig x 2 h
  have hD2 : ∀ i, c i • Polynomial.aeval doubling T (g i : OpenSpace k) ∈ connectedSpan k d := by
    intro i
    rw [hg i, heig _ _ (doubling_of (D i))]
    by_cases h' : (D i).colourCount = 2
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨D i, connected_of_colourCount _ h', hD i, rfl⟩))
    · have h0 : T.eval ((D i).colourCount : k) = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h', Finset.mem_image.mpr
          ⟨i, Finset.mem_univ _, rfl⟩⟩) ?_
        simp
      rw [h0, zero_smul, smul_zero]
      exact Submodule.zero_mem _
  have hmem : Polynomial.aeval doubling T x ∈ connectedSpan k d := by
    rw [← hsum, map_sum]
    simp only [map_smul]
    exact Submodule.sum_mem _ fun i _ => hD2 i
  rw [h2] at hmem
  exact (Submodule.smul_mem_iff _ hT).mp hmem

/-- **The logarithm of a series that the doubling squares is a series of connected diagrams.** -/
theorem component_log_mem_connectedSpan {g : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hg0 : GradedCompletion.component _ 0 g = 1)
    (hg : ∀ d, doubling (GradedCompletion.component _ d g) =
      ∑ p ∈ Finset.antidiagonal d,
        GradedCompletion.component _ p.1 g * GradedCompletion.component _ p.2 g) (d : ℕ) :
    GradedCompletion.component _ d (GradedCompletion.log g) ∈ connectedSpan k d := by
  have hdeg : ∀ d, ∀ x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d, doublingHom (k := k) x ∈
      degreePart k (fun _ : Unit => SiteKind.asterisk) d := fun d x hx => doubling_mem_degreePart d x hx
  let Δ := GradedCompletion.map (doublingHom (k := k)) hdeg
  have hsq : Δ g = g * g := GradedCompletion.ext fun d => by
    simp only [Δ]
    rw [GradedCompletion.component_map, GradedCompletion.component_mul]
    exact hg d
  have hlog : Δ (GradedCompletion.log g) = GradedCompletion.log g + GradedCompletion.log g := by
    simp only [Δ] at hsq ⊢
    rw [GradedCompletion.map_log _ _ _, hsq, GradedCompletion.log_mul hg0 hg0 (Commute.refl g)]
  refine mem_connectedSpan_of_doubling (GradedCompletion.component_mem d _) ?_
  have := congrArg (GradedCompletion.component _ d) hlog
  simp only [Δ] at this
  rw [GradedCompletion.component_map, map_add, ← two_smul k] at this
  exact this

end OpenSpace

end Jacobi

end
