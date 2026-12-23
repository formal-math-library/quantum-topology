/-
The state sum of the basic data does not depend on the order of the vertices.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ColourChange
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ComplexContraction
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedFaces

/-!
# Rank freeness of the category symbols

With a tail chosen on every edge, a state is a representative on every edge of the degree seen
from the tail, and its term is its weight times the contraction of the symbols of the labelled
graphs. The ranked sum is this sum for the higher ends as tails. Turning an edge round replaces
its colour by the representative of the dual and changes no term, so the sum depends neither on
the tails nor on the representatives.

## Main definitions

* `SpineCalculus.TetComplex.tailSum`: the state sum with a tail on every edge.

## Main results

* `SpineCalculus.TetComplex.rankedSum_eq_tailSum`: the ranked sum is one of these.
* `SpineCalculus.TetComplex.tailSum_eq`: it depends neither on tails nor on representatives.
* `SpineCalculus.isRankFree_symbolSystem`: the symbols of basic data are rank free.
-/

open CategoryTheory MonoidalCategory StringDiagram TuraevViro
open scoped Classical

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB RelativeModular TensorCat TetrahedralLabelling

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d b : C → k}

section Colours

omit [Preadditive C] [Linear k C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- Isomorphic colours are isomorphic in both directions. -/
theorem nonempty_directedColour_iso (r : Bool) {x y : C} (e : x ≅ y) :
    Nonempty (directedColour r x ≅ directedColour r y) := by
  cases r
  · exact ⟨e⟩
  · exact nonempty_rightDual_iso e

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A direction turned round twice keeps the colour. -/
theorem nonempty_directedColour_twice (r : Bool) (x : C) :
    Nonempty (x ≅ directedColour r (directedColour r x)) := by
  cases r
  · exact ⟨Iso.refl x⟩
  · exact ⟨pivotalIso x⟩

end Colours

namespace TetComplex

variable (K : TetComplex) (hC : IsAmbidextrousSpherical k 𝒞 X d) (Φ : K.Colouring G)
  (A A' : RepresentativeSystem k 𝒞 X) (tail tail' : K.Edge → K.Vertex)

/-- The states with a tail on every edge: a representative of the degree seen from the tail. -/
noncomputable def tailStates : Finset (K.Edge → C) :=
  Fintype.piFinset fun e => degreeLabels A (Φ.value e (tail e))

/-- The colours of a state are generic simple. -/
theorem isGenericSimple_tailStates {c : K.Edge → C} (hc : c ∈ K.tailStates Φ A tail) (e : K.Edge) :
    IsGenericSimple k 𝒞 X (c e) :=
  isGenericSimple_of_mem (Fintype.mem_piFinset.1 hc e)

variable (b) in
/-- The state sum with a tail on every edge. -/
noncomputable def tailSum (ht : ∀ e, tail e ∈ K.ends e) : k :=
  ∑ c ∈ (K.tailStates Φ A tail).attach,
    (∏ e, if e ∈ K.link then b (c.1 e) else d (c.1 e)) *
      labelledContraction hC (L := K.labelling tail ht c.1)
        (fun _ _ _ _ => K.isGenericSimple_tailStates Φ A tail c.2 _)
        (K.isCoherent_labelling tail ht c.1)

/-- The ranked sum is the sum with the higher ends as tails. -/
theorem rankedSum_eq_tailSum [DecidableEq C] (hb : IsStateSumWeight k 𝒞 X b)
    (hΦ : Φ.IsAdmissible X) (rk : K.Vertex ↪ ℕ) :
    K.rankedSum rk (symbolSystem hC hb A) Φ =
      K.tailSum b hC Φ A (K.topEnd rk) (K.topEnd_mem rk) := by
  rw [rankedSum, tailSum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨c, hc⟩ := c
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => ?_) ?_
  · unfold labelWeight
    split_ifs <;> rfl
  have hdual : IsDualSystem K.side
      (sidePairing hC (L := K.labelling (K.topEnd rk) (K.topEnd_mem rk) c)
        (fun _ _ _ _ => K.isGenericSimple_label rk hC c hc _)
        (K.isCoherent_labelling (K.topEnd rk) (K.topEnd_mem rk) c))
      (K.faceMult rk (symbolSystem hC hb A) c)
      fun t a i => K.rankedVertexFamily rk hC c t (fun _ => i) (frame a) := by
    refine ⟨fun f i hi j hj => ?_, fun t a v => ?_⟩
    · exact (sidePairing_eq_vertexPairing hC _ _ f
        (K.isSymmetrized_rankedVertexFamily rk hC c _ fun _ => i)
        (K.isSymmetrized_rankedVertexFamily rk hC c _ fun _ => j) _ (frame_apply_zero _)).trans
          (K.vertexPairing_rankedVertexFamily rk hC c hΦ hc f (fun _ => i) (fun _ => j) hi hj _
            (frame_apply_zero _))
    · obtain ⟨z, hz, rfl⟩ := exists_symmetrized k _ (frame a) v
      obtain ⟨x, hx⟩ := K.exists_eq_sum_rankedVertexFamily rk hC c hΦ hc t a hz
      refine ⟨x, (hx _ (frame_apply_zero a)).trans ?_⟩
      rw [sideMult_eq_faceMult]
      rfl
  refine Eq.trans ?_ (labelledContraction_eq_sum hC _ _
    (x := fun t _ i => K.rankedVertexFamily rk hC c t fun _ => i) hdual).symm
  exact Finset.sum_congr rfl fun r _ => Finset.prod_congr rfl fun t _ =>
    (K.modifiedSixJ_rankedVertexFamily rk hC c hc r t).symm

variable {tail tail'}

omit [AddCommGroup G] in
/-- An end is the new tail exactly when it is the old one, unless the edge is turned round. -/
theorem decide_eq_changedTail (ht : ∀ e, tail e ∈ K.ends e) (ht' : ∀ e, tail' e ∈ K.ends e)
    (t : K.Tet) {x y : Fin 4} (h : x ≠ y) :
    directedSide (decide (tail' (K.edge t x y) ≠ tail (K.edge t x y)))
        (decide (K.vertex t x = tail (K.edge t x y))) =
      decide (K.vertex t x = tail' (K.edge t x y)) := by
  have h₁ := ht (K.edge t x y)
  have h₂ := ht' (K.edge t x y)
  rw [K.ends_edge t x y h, Sym2.mem_iff] at h₁ h₂
  have hne := (K.vertex_injective t).ne h
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂, hne, hne.symm]

omit [AddCommGroup G] [Category.{v} C] in
/-- The ends of the labelled graph after a change of tails. -/
theorem edgeEnd_changedTail (ht : ∀ e, tail e ∈ K.ends e) (ht' : ∀ e, tail' e ∈ K.ends e)
    (c' : K.Edge → C) (t : K.Tet) (a b : Fin 4) (h : a ≠ b) :
    (c' (K.edge t (oppositeEdge a b).1 (oppositeEdge a b).2),
      directedSide (decide (tail' (K.edge t (oppositeEdge a b).1 (oppositeEdge a b).2) ≠
          tail (K.edge t (oppositeEdge a b).1 (oppositeEdge a b).2)))
        (decide (K.vertex t (oppositeEdge a b).1 =
          tail (K.edge t (oppositeEdge a b).1 (oppositeEdge a b).2)))) =
      (K.labelling tail' ht' c' t).edgeEnd a b h :=
  Prod.ext rfl (K.decide_eq_changedTail ht ht' t (oppositeEdge_ne a b h).2.2)

variable {A A'}

/-- States that correspond under a change of tails and representatives have equal terms. -/
theorem labelledContraction_changedTail (ht : ∀ e, tail e ∈ K.ends e)
    (ht' : ∀ e, tail' e ∈ K.ends e) {c c' : K.Edge → C} (hc : ∀ e, IsGenericSimple k 𝒞 X (c e))
    (hc' : ∀ e, IsGenericSimple k 𝒞 X (c' e))
    (w : ∀ e, directedColour (decide (tail' e ≠ tail e)) (c e) ≅ c' e) :
    labelledContraction hC (L := K.labelling tail' ht' c') (fun _ _ _ _ => hc' _)
        (K.isCoherent_labelling tail' ht' c') =
      labelledContraction hC (L := K.labelling tail ht c) (fun _ _ _ _ => hc _)
        (K.isCoherent_labelling tail ht c) := by
  have hswap : ∀ a b : Fin 4, a ≠ b →
      oppositeEdge b a = ((oppositeEdge a b).2, (oppositeEdge a b).1) := by decide
  refine labelledContraction_congr hC _ _ _ _
    (fun t a b h => directedEndIso (decide (tail' (K.edge t (oppositeEdge a b).1
        (oppositeEdge a b).2) ≠ tail (K.edge t (oppositeEdge a b).1 (oppositeEdge a b).2)))
      (w _) _ ≪≫ eqToIso (congrArg (signedEnd id)
        (K.edgeEnd_changedTail ht ht' c' t a b h)))
    (fun t a b h => ?_) fun f b h => ?_
  · refine changedEndIso_comp_evaluation w ?_ ?_ (K.edgeEnd_changedTail ht ht' c' t a b h)
      (K.edgeEnd_changedTail ht ht' c' t b a h.symm)
      ((K.labelling tail ht c t).edgeEnd_symm b a h.symm)
      ((K.labelling tail' ht' c' t).edgeEnd_symm b a h.symm)
    · rw [hswap a b h]
      exact K.edge_symm t _ _
    · simp only [hswap a b h]
      rw [K.edge_symm t (oppositeEdge a b).1 (oppositeEdge a b).2,
        K.decide_eq_tail_swap tail ht (oppositeEdge_ne a b h).2.2]
  · have hopp := oppositeEdge_of_odd _ (K.sign_perm f) _ b h
    obtain ⟨hx, hy, hxy⟩ := oppositeEdge_ne _ b h
    refine changedEndIso_eq w ?_ ?_ (K.edgeEnd_changedTail ht ht' c' _ b _ h.symm)
      (K.edgeEnd_changedTail ht ht' c' _ _ _ ((K.perm f).injective.ne h))
      (edgeEnd_glued ((K.isCoherent_labelling tail ht c) f) b h)
      (edgeEnd_glued ((K.isCoherent_labelling tail' ht' c') f) b h).symm
    · rw [hopp, hswap _ b h]
      exact K.edge_perm f _ _ hxy.symm hy hx
    · simp only [hopp, hswap _ b h]
      rw [K.edge_perm f _ _ hxy.symm hy hx, K.vertex_perm f _ hy]

include hC in
/-- The sum depends neither on the tails nor on the representatives. -/
theorem tailSum_eq (hb : IsStateSumWeight k 𝒞 X b) (hΦ : Φ.IsAdmissible X)
    (ht : ∀ e, tail e ∈ K.ends e) (ht' : ∀ e, tail' e ∈ K.ends e) :
    K.tailSum b hC Φ A tail ht = K.tailSum b hC Φ A' tail' ht' := by
  let r : K.Edge → Bool := fun e => decide (tail' e ≠ tail e)
  have hval : ∀ e (x : C), 𝒞 (Φ.value e (tail e)) x →
      𝒞 (Φ.value e (tail' e)) (directedColour (r e) x) := by
    intro e x hx
    by_cases h : tail' e = tail e
    · simpa [r, h, directedColour] using hx
    · have he := (Sym2.mem_and_mem_iff (Ne.symm h)).1 ⟨ht e, ht' e⟩
      rw [Φ.value_neg e _ _ he]
      simpa [r, h, directedColour] using hC.grading.rightDual_mem hx
  have hval' : ∀ e (y : C), 𝒞 (Φ.value e (tail' e)) y →
      𝒞 (Φ.value e (tail e)) (directedColour (r e) y) := by
    intro e y hy
    by_cases h : tail' e = tail e
    · simpa [r, h, directedColour] using hy
    · have he := (Sym2.mem_and_mem_iff h).1 ⟨ht' e, ht e⟩
      rw [Φ.value_neg e _ _ he]
      simpa [r, h, directedColour] using hC.grading.rightDual_mem hy
  have hsimple : ∀ e (x : C), ModifiedTrace.IsSimple k x →
      ModifiedTrace.IsSimple k (directedColour (r e) x) := fun e x hx => by
    cases r e
    · exact hx
    · exact isSimple_rightDual_of_isSimple hx
  have hex : ∀ (c : ↥(K.tailStates Φ A tail)) (e : K.Edge),
      ∃ y ∈ degreeLabels A' (Φ.value e (tail' e)), Nonempty (directedColour (r e) (c.1 e) ≅ y) :=
    fun c e => by
    have hm := Fintype.mem_piFinset.1 c.2 e
    exact exists_label_iso A' (hΦ e _ (ht' e)) (hval e _ (degree_of_mem hm))
      (hsimple e _ (isGenericSimple_of_mem hm).1)
  choose j hj hiso using hex
  refine Finset.sum_bij (fun c _ => ⟨j c, Fintype.mem_piFinset.2 (hj c)⟩)
    (fun c _ => Finset.mem_attach _ _) (fun c₁ _ c₂ _ h => ?_) (fun c' _ => ?_) fun c _ => ?_
  · refine Subtype.ext (funext fun e => ?_)
    obtain ⟨e₁⟩ := hiso c₁ e
    obtain ⟨e₂⟩ := hiso c₂ e
    obtain ⟨e₃⟩ := nonempty_directedColour_iso (r e)
      (e₁ ≪≫ eqToIso (congrFun (congrArg Subtype.val h) e) ≪≫ e₂.symm)
    obtain ⟨p₁⟩ := nonempty_directedColour_twice (r e) (c₁.1 e)
    obtain ⟨p₂⟩ := nonempty_directedColour_twice (r e) (c₂.1 e)
    exact eq_of_iso_label (Fintype.mem_piFinset.1 c₁.2 e) (Fintype.mem_piFinset.1 c₂.2 e)
      (p₁ ≪≫ e₃ ≪≫ p₂.symm)
  · have hback : ∀ e, ∃ x ∈ degreeLabels A (Φ.value e (tail e)),
        Nonempty (directedColour (r e) (c'.1 e) ≅ x) := fun e => by
      have hm := Fintype.mem_piFinset.1 c'.2 e
      exact exists_label_iso A (hΦ e _ (ht e)) (hval' e _ (degree_of_mem hm))
        (hsimple e _ (isGenericSimple_of_mem hm).1)
    choose x hx hxi using hback
    refine ⟨⟨x, Fintype.mem_piFinset.2 hx⟩, Finset.mem_attach _ _,
      Subtype.ext (funext fun e => ?_)⟩
    obtain ⟨e₁⟩ := hiso ⟨x, Fintype.mem_piFinset.2 hx⟩ e
    obtain ⟨e₂⟩ := hxi e
    obtain ⟨e₃⟩ := nonempty_directedColour_iso (r e) e₂
    obtain ⟨p⟩ := nonempty_directedColour_twice (r e) (c'.1 e)
    exact eq_of_iso_label (hj _ e) (Fintype.mem_piFinset.1 c'.2 e)
      (e₁.symm ≪≫ e₃.symm ≪≫ p.symm)
  · have hg := fun e => isGenericSimple_of_mem (Fintype.mem_piFinset.1 c.2 e)
    have hg' := fun e => isGenericSimple_of_mem (hj c e)
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => ?_) ?_
    · obtain ⟨i⟩ := hiso c e
      dsimp only
      have hbd : b (c.1 e) = b (j c e) ∧ d (c.1 e) = d (j c e) := by
        cases hr : r e
        · rw [hr] at i
          exact ⟨hb.eq_of_iso _ _ (hg e) i, hC.dim_eq_of_iso _ _ (hg e) (hg' e) i⟩
        · rw [hr] at i
          have hgd := hC.isGenericSimple_rightDual (hg e)
          exact ⟨(hb.rightDual _ (hg e)).symm.trans (hb.eq_of_iso _ _ hgd i),
            (hC.dim_rightDual _ (hg e)).symm.trans (hC.dim_eq_of_iso _ _ hgd (hg' e) i)⟩
      rw [hbd.1, hbd.2]
    · exact (K.labelledContraction_changedTail hC ht ht' hg hg'
        fun e => (hiso c e).some).symm

end TetComplex

/-- The state sum of the symbols of basic data does not depend on the representatives and the
order of the vertices. -/
theorem rankedSum_symbolSystem_eq [DecidableEq C] (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hb : IsStateSumWeight k 𝒞 X b) (A A' : RepresentativeSystem k 𝒞 X) (K : TetComplex)
    {Φ : K.Colouring G} (hΦ : Φ.IsAdmissible X) (rk rk' : K.Vertex ↪ ℕ) :
    K.rankedSum rk (symbolSystem hC hb A) Φ = K.rankedSum rk' (symbolSystem hC hb A') Φ := by
  rw [K.rankedSum_eq_tailSum hC Φ A hb hΦ, K.rankedSum_eq_tailSum hC Φ A' hb hΦ]
  exact K.tailSum_eq hC Φ hb hΦ _ _

/-- The symbols of basic data are rank free. -/
theorem isRankFree_symbolSystem [DecidableEq C] (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hb : IsStateSumWeight k 𝒞 X b) (A : RepresentativeSystem k 𝒞 X) :
    (symbolSystem hC hb A).IsRankFree :=
  fun K _ hΦ rk rk' => rankedSum_symbolSystem_eq hC hb A A K hΦ rk rk'

end SpineCalculus
