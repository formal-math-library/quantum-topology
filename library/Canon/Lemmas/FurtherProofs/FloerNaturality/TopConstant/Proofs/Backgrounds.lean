/-
Background families for finitely many families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.ReferenceFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.UnitalFamilies

/-!
# Background families

A chain of moves runs through finitely many families of circles, and one further family is to be in
general position to all of them, with tips outside everything that moves.  Such families exist after
the chain has been chosen, so they form a filter: a property holds for background families when it
holds for all families that are joined to a given one, cross finitely many families, miss finitely
many points and have tips outside a closed set.

## Main definitions

* `FurtherProofs.FloerNaturality.IsBackground`: the families.
* `FurtherProofs.FloerNaturality.backgrounds`: the filter.

## Main results

* `FurtherProofs.FloerNaturality.neBot_backgrounds`: background families exist.
* `FurtherProofs.FloerNaturality.AreFamilies.eventually_isBlock_cons`: they join a block.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  Manifold3
open FloerAnalysis.Isotopy (IsDiagramFamily crosses_swap)
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {e : Fin E.d → Circle → E.Surface}

/-- The family `t` is joined to `e`, crosses the families of `F`, misses the points of `X` and has
tips in the complement of `C`. -/
structure IsBackground (E : PointedDiagram) (e : Fin E.d → Circle → E.Surface) (C X : Set E.Surface)
    (F : Set (Fin E.d → Circle → E.Surface)) (t : Fin E.d → Circle → E.Surface) : Prop where
  /-- The family can serve in a diagram. -/
  isDiagramFamily : IsDiagramFamily E t
  /-- It is joined to the given one. -/
  joined : MOV.SystemsJoined (range E.w) e t
  /-- It crosses the families. -/
  crosses : ∀ c ∈ F, CurveFamily.Crosses c t
  /-- It misses the points. -/
  disjoint : Disjoint X (circleSet t)
  /-- It has tips. -/
  hasTips : HasTips (range E.w) C t

/-- Fewer conditions. -/
theorem IsBackground.mono {C C' X X' : Set E.Surface} {F F' : Set (Fin E.d → Circle → E.Surface)}
    {t : Fin E.d → Circle → E.Surface} (h : IsBackground E e C X F t) (hC : C' ⊆ C) (hX : X' ⊆ X)
    (hF : F' ⊆ F) : IsBackground E e C' X' F' t :=
  ⟨h.isDiagramFamily, h.joined, fun c hc => h.crosses c (hF hc), h.disjoint.mono_left hX,
    h.hasTips.mono hC⟩

/-- The *background families* joined to `e`: a property holds for them when it holds for all those
that cross finitely many given families, miss finitely many given points and have tips in the
complement of a given closed set without basepoints. -/
def backgrounds (E : PointedDiagram) (e : Fin E.d → Circle → E.Surface) :
    Filter (Fin E.d → Circle → E.Surface) where
  sets := {T | ∃ C X F, IsClosed C ∧ Disjoint (range E.w) C ∧ X.Finite ∧ F.Finite ∧
    (∀ c ∈ F, IsDiagramFamily E c) ∧ ∀ t, IsBackground E e C X F t → t ∈ T}
  univ_sets := ⟨∅, ∅, ∅, isClosed_empty, disjoint_empty _, finite_empty, finite_empty,
    fun _ h => absurd h (notMem_empty _), fun _ _ => mem_univ _⟩
  sets_of_superset := fun ⟨C, X, F, hC, hCw, hX, hF, hFc, h⟩ hT =>
    ⟨C, X, F, hC, hCw, hX, hF, hFc, fun t ht => hT (h t ht)⟩
  inter_sets := fun ⟨C, X, F, hC, hCw, hX, hF, hFc, h⟩
    ⟨C', X', F', hC', hCw', hX', hF', hFc', h'⟩ =>
    ⟨C ∪ C', X ∪ X', F ∪ F', hC.union hC', disjoint_union_right.2 ⟨hCw, hCw'⟩, hX.union hX',
      hF.union hF', fun c hc => hc.elim (hFc c) (hFc' c), fun t ht =>
        ⟨h t (ht.mono subset_union_left subset_union_left subset_union_left),
          h' t (ht.mono subset_union_right subset_union_right subset_union_right)⟩⟩

/-- Background families satisfy finitely many conditions. -/
theorem eventually_isBackground {C X : Set E.Surface} {F : Set (Fin E.d → Circle → E.Surface)}
    (hC : IsClosed C) (hCw : Disjoint (range E.w) C) (hX : X.Finite) (hF : F.Finite)
    (hFc : ∀ c ∈ F, IsDiagramFamily E c) : ∀ᶠ t in backgrounds E e, IsBackground E e C X F t :=
  ⟨C, X, F, hC, hCw, hX, hF, hFc, fun _ h => h⟩

/-- Joined families have the same background families. -/
theorem backgrounds_eq {e' : Fin E.d → Circle → E.Surface}
    (h : MOV.SystemsJoined (range E.w) e e') : backgrounds E e = backgrounds E e' := by
  have key : ∀ {a b : Fin E.d → Circle → E.Surface}, MOV.SystemsJoined (range E.w) a b →
      backgrounds E a ≤ backgrounds E b := fun {a b} h T ⟨C, X, F, hC, hCw, hX, hF, hFc, hT⟩ =>
    ⟨C, X, F, hC, hCw, hX, hF, hFc, fun t ht => hT t
      ⟨ht.isDiagramFamily, h.symm.trans ht.joined, ht.crosses, ht.disjoint, ht.hasTips⟩⟩
  exact (key h).antisymm (key h.symm)

/-- **Background families exist.** -/
theorem neBot_backgrounds (hk : E.k = 1) (he : IsDiagramFamily E e) : (backgrounds E e).NeBot := by
  refine ⟨fun h => ?_⟩
  obtain ⟨C, X, F, hC, hCw, hX, hF, hFc, h⟩ := empty_mem_iff_bot.2 h
  have : Finite F := hF
  obtain ⟨t, ht, hiso, hcr, hXt, htips⟩ := exists_tipped_family (c := fun c : F => c.1)
    (fun c => hFc c.1 c.2) he (finite_range E.w) subset_rfl (disjoint_left.2 (by
      rintro _ ⟨m, rfl⟩ hm
      exact he.w_notMem m hm)) hC hCw hX
  exact h t ⟨ht, .single ⟨(isDiagramFamily_iff_isSystem hk).1 he,
    (isDiagramFamily_iff_isSystem hk).1 ht, .inl hiso⟩, fun c hc => hcr ⟨c, hc⟩, hXt, htips⟩

variable {n : ℕ} {c : Fin n → Fin E.d → Circle → E.Surface}

/-- **Background families join a block.** -/
theorem AreFamilies.eventually_isBlock_cons (h : AreFamilies E c) (hB : IsBlock h.multi)
    (hj : ∀ i, MOV.SystemsJoined (range E.w) e (c i)) :
    ∀ᶠ t in backgrounds E e, ∃ h' : AreFamilies E (Fin.cons t c : Fin (n + 1) → _),
      IsBlock h'.multi := by
  let M := h.multi
  have hcl : ∀ i, IsClosed (circleSet (c i)) := fun i => isClosed_iUnion_of_finite fun m =>
    (isCompact_range ((h.isDiagramFamily i).isSmoothEmbedding m).isEmbedding.continuous).isClosed
  have hX : (⋃ i, ⋃ j, ⋃ (_ : i ≠ j), circleSet (c i) ∩ circleSet (c j)).Finite :=
    finite_iUnion fun i => finite_iUnion fun j => finite_iUnion fun hij => finite_curves_inter
      (M.isCurveFamily_curve i) (M.isCurveFamily_curve j) (h.crosses i j hij)
  filter_upwards [eventually_isBackground (e := e) (C := ⋃ i, circleSet (c i)) (F := range c)
    (isClosed_iUnion_of_finite hcl) (disjoint_iUnion_right.2 fun i => disjoint_left.2 (by
      rintro _ ⟨m, rfl⟩ hm
      exact (h.isDiagramFamily i).w_notMem m hm)) hX (finite_range c)
    (forall_mem_range.2 h.isDiagramFamily)] with t ht
  have hXt : ∀ i j, i ≠ j → Disjoint (circleSet (c i) ∩ circleSet (c j)) (circleSet t) :=
    fun i j hij => ht.disjoint.mono_left fun x hx => by
      simp only [mem_iUnion]
      exact ⟨i, j, hij, hx⟩
  have hf : M.IsFurtherFamily t :=
    ⟨ht.isDiagramFamily.isSmoothEmbedding, ht.isDiagramFamily.disjoint, ht.isDiagramFamily.w_notMem,
      ht.isDiagramFamily.component, fun i => ht.crosses _ (mem_range_self i), fun i j hij =>
        (hXt i j hij).inter_eq⟩
  have he : Injective (Fin.cons (Fin.last n) Fin.castSucc : Fin (n + 1) → Fin (n + 1)) :=
    Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi, Fin.castSucc_injective n⟩
  let N := (M.addFamily hf).face _ he (h.two_le.trans n.le_succ)
  have hc : N.curve = (Fin.cons t c : Fin (n + 1) → _) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [N]
    | succ i => simp [N, M]
  have hjoin : ∀ i, MOV.SystemsJoined (range E.w) e (N.curve i) := fun i => by
    rw [hc]
    cases i using Fin.cases with
    | zero => exact ht.joined
    | succ i => exact hj i
  have hN : ∃ h' : AreFamilies E N.curve, IsBlock h'.multi :=
    ⟨⟨N.two_le, fun i => ⟨N.curve_isSmoothEmbedding i, N.curve_disjoint i, fun m => N.w_notMem m i,
      N.component i⟩, N.transverse, fun _ _ _ => circleSet_inter_eq_empty N⟩, hB.k_eq,
      isAdmissible_face (ht.hasTips.isAdmissible (h := hf) hB.isAdmissible) he
        (h.two_le.trans n.le_succ), fun i j => (hjoin i).symm.trans (hjoin j)⟩
  rwa [hc] at hN

end FurtherProofs.FloerNaturality
