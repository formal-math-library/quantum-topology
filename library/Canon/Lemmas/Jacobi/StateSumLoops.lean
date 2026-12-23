/-
The state sum of a glued graph with circles.
-/
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueLoops
import Canon.Lemmas.Jacobi.StateSum

/-!
# The state sum of a glued graph with circles

Gluing legs of a graph in pairs may close circles without vertices.  A colouring of the edges of the
graph in which glued legs have one colour is a colouring of the glued graph and a colour for every
circle.  So the state sum of the glued graph, times the number of colours for every circle, is the
sum of the state sums of the graph over the colours of the legs that agree on glued legs.

## Main results

* `Jacobi.Diagram.exists_equiv_isColoring`: the colourings.
* `Jacobi.Diagram.card_pow_mul_stateSum_glue`: the state sums.
-/

open FiniteTypeFoundations

noncomputable section

namespace Jacobi.Diagram

variable {V L ι : Type*} {D : Diagram V L} {m : L → L}

/-- Half-edges joined by a chain of edges and glued legs have one colour. -/
theorem IsColoring.eq_of_reach {col : HalfEdge V L → ι} (hc : D.IsColoring col)
    (hl : ∀ l, col (Sum.inr (m l)) = col (Sum.inr l)) {x y : HalfEdge V L} (h : D.Reach m x y) :
    col y = col x := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    refine Eq.trans ?_ ih
    rcases hbc with rfl | rfl
    · exact hc b
    · rcases b with a | l
      · rfl
      · exact hl l

variable [DecidableEq V] [DecidableEq L] [Fintype L]

/-- A colouring of the glued graph is constant along the chains of glued edges. -/
theorem IsColoring.eq_of_reach_glue [Finite V] (hm : ∀ l, m (m l) = l) {h : D.GlueValid m}
    {col : HalfEdge V {l : L // m l = l} → ι} (hc : (D.glue m h).IsColoring col)
    {x y : HalfEdge V {l : L // m l = l}} (hr : D.Reach m (glueIncl m x) (glueIncl m y)) :
    col y = col x := by
  by_cases hxy : x = y
  · rw [hxy]
  · have h1 : (D.glue m h).pair x = y := glueIncl_injective m ((glueIncl_glue_pair D h x).trans
      (D.glueEnd_eq_of_reach hm (legMap_glueIncl m x) (legMap_glueIncl m y)
        (fun e => hxy (glueIncl_injective m e).symm) hr))
    rw [← h1]
    exact hc x

/-- **The colourings in which glued legs have one colour** are the colourings of the glued graph and
of every circle. -/
theorem exists_equiv_isColoring [Finite V] (D : Diagram V L) (hm : ∀ l, m (m l) = l)
    (h : D.GlueValid m) :
    ∃ e : {col : HalfEdge V L → ι //
          D.IsColoring col ∧ ∀ l, col (Sum.inr (m l)) = col (Sum.inr l)} ≃
        {col // (D.glue m h).IsColoring col} × (loopClasses D m → ι),
      ∀ col, (e col).1.1 = col.1 ∘ glueIncl m := by
  classical
  have hend : ∀ z : HalfEdge V L, ¬ OnCircle D m z → ∃ x, D.Reach m z (glueIncl m x) := by
    intro z hz
    simp only [OnCircle, not_forall, not_not] at hz
    obtain ⟨y, hy, hy'⟩ := hz
    exact ⟨glueRestrict m y hy', (glueIncl_glueRestrict m y hy').symm ▸ hy⟩
  have hv : ∀ x, ¬ OnCircle D m (glueIncl m x) := fun x h =>
    h _ (Reach.refl D m _) (legMap_glueIncl m x)
  choose y hy using hend
  have hmem : ∀ C : loopClasses D m, ∃ z, z ∈ C.1 := by
    rintro ⟨_, z, -, rfl⟩
    exact ⟨z, mem_joinClass_self z⟩
  choose r hr using hmem
  have hreach : ∀ C : loopClasses D m, ∀ z ∈ C.1, D.Reach m (r C) z := by
    rintro ⟨_, z₀, h₀, rfl⟩ z hz
    exact (Reach.symm hm (hr ⟨_, z₀, h₀, rfl⟩)).trans hz
  -- the colour of a half-edge
  let ext : {col // (D.glue m h).IsColoring col} × (loopClasses D m → ι) → HalfEdge V L → ι :=
    fun p z => if h : OnCircle D m z then p.2 ⟨joinClass D m z, z, h, rfl⟩ else p.1.1 (y z h)
  have hext : ∀ p {x z}, D.Reach m x z → ext p z = ext p x := by
    intro p x z h
    by_cases hx : OnCircle D m x
    · have hz := hx.of_reach h
      simp only [ext, dif_pos hx, dif_pos hz]
      exact congrArg p.2 (Subtype.ext (joinClass_eq_of_reach hm h))
    · have hz : ¬ OnCircle D m z := fun hz => hx (hz.of_reach (h.symm hm))
      simp only [ext, dif_neg hx, dif_neg hz]
      exact p.1.2.eq_of_reach_glue hm (((hy x hx).symm hm).trans (h.trans (hy z hz)))
  refine ⟨⟨fun col => (⟨col.1 ∘ glueIncl m, fun x => ?_⟩, fun C => col.1 (r C)),
    fun p => ⟨ext p, fun x => hext p (reach_pair D m x), fun l => hext p (reach_legMap D m _)⟩,
    fun col => ?_, fun p => ?_⟩, fun col => rfl⟩
  · refine col.2.1.eq_of_reach col.2.2 ?_
    rw [glueIncl_glue_pair]
    exact reach_glueEnd D m _
  · refine Subtype.ext (funext fun z => ?_)
    by_cases h : OnCircle D m z
    · simp only [ext, dif_pos h]
      exact col.2.1.eq_of_reach col.2.2
        ((hreach ⟨_, z, h, rfl⟩ z (mem_joinClass_self z)).symm hm)
    · simp only [ext, dif_neg h]
      exact col.2.1.eq_of_reach col.2.2 (hy z h)
  · refine Prod.ext (Subtype.ext (funext fun x => ?_)) (funext fun C => ?_)
    · change ext p (glueIncl m x) = p.1.1 x
      simp only [ext, dif_neg (hv x)]
      exact p.1.2.eq_of_reach_glue hm (hy _ (hv x))
    · change ext p (r C) = p.2 C
      obtain ⟨C, z, hz, rfl⟩ := C
      have h : OnCircle D m (r ⟨_, z, hz, rfl⟩) := hz.of_reach (hr ⟨_, z, hz, rfl⟩)
      simp only [ext, dif_pos h]
      exact congrArg p.2 (Subtype.ext (joinClass_eq_of_reach hm (hr ⟨_, z, hz, rfl⟩)))

variable [Fintype V] [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- A sum of state sums over some colours of the legs is a sum over colourings. -/
theorem sum_ite_stateSum (f : ι → ι → ι → R) (D : Diagram V L) (P : (L → ι) → Prop)
    [DecidablePred P] : (∑ a, if P a then stateSum f D a else 0) =
      ∑ col : HalfEdge V L → ι,
        if D.IsColoring col ∧ P (fun l => col (Sum.inr l)) then vertexProd f col else 0 := by
  have h : ∀ a, (if P a then stateSum f D a else 0) = ∑ col : HalfEdge V L → ι,
      if (fun l => col (Sum.inr l)) = a then
        if D.IsColoring col ∧ P (fun l => col (Sum.inr l)) then vertexProd f col else 0
      else 0 := fun a => by
    by_cases ha : P a
    · rw [if_pos ha]
      refine Finset.sum_congr rfl fun col _ => ?_
      by_cases h : (fun l => col (Sum.inr l)) = a
      · subst h
        simp [ha]
      · rw [if_neg fun h' => h (funext h'.2), if_neg h]
    · rw [if_neg ha]
      refine (Finset.sum_eq_zero fun col _ => ?_).symm
      split_ifs with h h'
      · exact absurd (h ▸ h'.2) ha
      · rfl
      · rfl
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_comm]
  exact Finset.sum_congr rfl fun col _ => Fintype.sum_ite_eq _ _

/-- **The state sum of a glued graph**, times the number of colours for every circle without
vertices, is the sum of the state sums of the graph over the colours of the legs that agree on glued
legs and are prescribed on the others. -/
theorem card_pow_mul_stateSum_glue (D : Diagram V L) (hm : ∀ l, m (m l) = l) (h : D.GlueValid m)
    (f : ι → ι → ι → R) (c : {l : L // m l = l} → ι) :
    (Fintype.card ι : R) ^ D.glueLoops m * stateSum f (D.glue m h) c =
      ∑ a : L → ι, if (∀ l, a (m l) = a l) ∧ (∀ l, a l.1 = c l) then stateSum f D a else 0 := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_isColoring (ι := ι) D hm h
  have hfin := Fintype.ofFinite (loopClasses D m)
  let w : (HalfEdge V {l : L // m l = l} → ι) → R := fun col =>
    if ∀ l, col (Sum.inr l) = c l then vertexProd f col else 0
  have h1 : stateSum f (D.glue m h) c = ∑ col : {col // (D.glue m h).IsColoring col}, w col.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (D.glue m h).IsColoring) (fun _ => by simp) w,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun col _ => ite_and _ _ _ _
  have h2 := Finset.sum_subtype (F := inferInstance) (p := fun col : HalfEdge V L → ι =>
    D.IsColoring col ∧ ∀ l, col (Sum.inr (m l)) = col (Sum.inr l))
    (Finset.univ.filter fun col => D.IsColoring col ∧ ∀ l, col (Sum.inr (m l)) = col (Sum.inr l))
    (fun _ => by simp) fun col => w (col ∘ glueIncl m)
  rw [sum_ite_stateSum f D fun a => (∀ l, a (m l) = a l) ∧ ∀ l : {l : L // m l = l}, a l.1 = c l]
  refine Eq.trans ?_ (h2.symm.trans ?_)
  · rw [Fintype.sum_equiv e _ (fun p => w p.1.1) fun col => by rw [he], Fintype.sum_prod_type, h1,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun col _ => Eq.trans ?_ (Finset.sum_const (w col.1)).symm
    rw [Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow,
      glueLoops_eq_ncard_loopClasses hm,
      ← Nat.card_eq_fintype_card (α := loopClasses D m), Nat.card_coe_set_eq]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun col _ => ?_
    simp only [w, ← ite_and]
    exact if_congr ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩ rfl rfl

end Jacobi.Diagram

end
