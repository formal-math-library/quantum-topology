import Canon.Lemmas.Jacobi.GaussianParts.SumGlue
import Canon.Lemmas.Jacobi.WheelsPairing.SelfGlue

/-!
# Sums over the pairings of all legs

The sum, over the pairings of all legs of a graph, of the glued graphs weighted by the products of
the weights of the pairs is computed in stages: pairs of one kind are made first. When the legs
of a part of the graph can only be paired with legs of a second part, the first stage is the sum
over the injections of the legs of the first part into the legs of the second.

## Main definitions and results

* `Jacobi.GaussianParts.pairSum w`: the sum over all pairings.
* `Jacobi.GaussianParts.pairSum_two_stage`: two stages.
* `Jacobi.GaussianParts.pairSum_cross`: the stage of the injections.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleDiagram

variable {k : Type*} [CommRing k] {L : Type} [Fintype L] [DecidableEq L]

/-- The sum over the pairings of all legs of the glued graph, weighted by the product of the
weights of the pairs. -/
def pairSum (w : Sym2 L → k) : Space k L →ₗ[k] Space k Empty :=
  ∑ m : LegPairs L, pairWeight w m.1 • closeUp m

/-- The value of the sum over the pairings. -/
theorem pairSum_apply (w : Sym2 L → k) (x : Space k L) :
    pairSum w x = ∑ m : LegPairs L, pairWeight w m.1 • closeUp m x := by
  simp [pairSum, LinearMap.sum_apply]

/-- Gluing along a pairing without free legs does not depend on the names of the legs. -/
theorem closeUp_relabelLegs {M : Type} [Fintype M] [DecidableEq M] (g : L ≃ M) (m : LegPairs L)
    (m' : LegPairs M) (h : ∀ l, m'.1 (g l) = g (m.1 l)) (x : Space k L) :
    closeUp m' (Space.relabelLegs k g x) = closeUp m x := by
  by_cases hne : ∀ l, m.1 l ≠ l
  swap
  · obtain ⟨l, hl⟩ := not_forall_not.mp hne
    rw [closeUp_of_fixed m hl, closeUp_of_fixed m' (l := g l) (by rw [h, hl])]
    rfl
  have : IsEmpty {l // m.1 l = l} := ⟨fun l => hne l.1 l.2⟩
  have : IsEmpty {l // m'.1 l = l} := ⟨fun ⟨y, hy⟩ => by
    obtain ⟨l, rfl⟩ := g.surjective y
    exact hne l (g.injective ((h l).symm.trans hy))⟩
  rw [closeUp_of_ne, closeUp_of_ne, Space.contract_relabelLegs k 0 g m.2 m'.2 h,
    Space.relabelLegs_relabelLegs]
  exact LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _

/-- The sum over the pairings does not depend on the names of the legs. -/
theorem pairSum_relabelLegs {M : Type} [Fintype M] [DecidableEq M] (g : L ≃ M) (w : Sym2 L → k)
    (w' : Sym2 M → k) (hw : ∀ z, w' (Sym2.map g z) = w z) (x : Space k L) :
    pairSum w' (Space.relabelLegs k g x) = pairSum w x := by
  rw [pairSum_apply, pairSum_apply]
  let e : LegPairs L ≃ LegPairs M := (g.arrowCongr g).subtypeEquiv fun m => by
    refine ⟨fun h l => by simp [h], fun h l => ?_⟩
    simpa using h (g l)
  refine (Fintype.sum_equiv e _ _ fun m => ?_).symm
  have hm : ∀ l, (e m).1 (g l) = g (m.1 l) := fun l => by simp [e]
  rw [pairWeight_congr g w w' hw m (e m) hm, closeUp_relabelLegs g m (e m) hm]

/-- Gluing through struts is the sum over the pairings. -/
theorem pairSum_symEntry {K : Type*} [Field K] [CharZero K] {p : ℕ}
    (A : Matrix (Colour p) (Colour p) K) (col : L → Colour p) :
    pairSum (symEntry (-A) col) = glueThroughStruts A col :=
  LinearMap.ext fun x => by rw [pairSum_apply, glueThroughStruts_eq_sum]

variable {V : Type} [Fintype V] [DecidableEq V] {G : Diagram V L}

/-- **Two stages**: the pairs of the weight `w₁` are made first. -/
theorem pairSum_two_stage (hG : G.LegsOnVertices) (w₁ w₂ : Sym2 L → k) :
    pairSum (fun z => w₁ z + w₂ z) (G.cls k) =
      ∑ m : LegPairs L, pairWeight w₁ m.1 •
        pairSum (fun z => w₂ (Sym2.map Subtype.val z))
          ((G.glue m.1 (G.glueValid_of_involutive m.2)).cls k) := by
  rw [pairSum_apply, ← sum_joinPairs w₁ w₂ fun u => closeUp u (G.cls k)]
  simp only [pairSum_apply, closeUp_joinPairs hG,
    fun m : LegPairs L => Space.contract_cls_of_legsOnVertices (R := k) hG m.2]

/-- A pairing that has a pair of weight zero has weight zero. -/
theorem pairWeight_eq_zero (w : Sym2 L → k) (m : LegPairs L) {l : L} (hl : m.1 l ≠ l)
    (h : w s(l, m.1 l) = 0) : pairWeight w m.1 = 0 :=
  Finset.prod_eq_zero (mk_mem_movedPairs hl) h

/-- A leg whose pairs all have weight zero makes the sum zero. -/
theorem pairSum_eq_zero (w : Sym2 L → k) (l : L) (h : ∀ x, w s(l, x) = 0) : pairSum w = 0 :=
  Finset.sum_eq_zero fun m _ => by
    by_cases hl : m.1 l = l
    · rw [closeUp_of_fixed m hl, smul_zero]
    · rw [pairWeight_eq_zero w m hl (h _), zero_smul]

/-- The pairing without pairs. -/
def noPairs (L : Type*) : LegPairs L :=
  ⟨id, fun _ => rfl⟩

/-- All legs are left free by the pairing without pairs. -/
def noPairsFree (L : Type*) [DecidableEq L] : L ≃ {l : L // (noPairs L).1 l = l} :=
  (Equiv.subtypeUnivEquiv fun _ => rfl).symm

omit [Fintype V] [DecidableEq V] in
/-- Gluing along the pairing without pairs changes nothing. -/
theorem glue_noPairs [Finite V] [DecidableEq V] (G : Diagram V L) :
    G.glue (noPairs L).1 (G.glueValid_of_involutive (noPairs L).2) =
      G.map (halfEdgeEquiv (Equiv.refl V) (noPairsFree L)) := by
  refine G.glue_eq_map_of_reach (noPairs L).2 _ _ _ fun a => ?_
  have h : ∀ b : HalfEdge V L,
      glueIncl (noPairs L).1 (halfEdgeEquiv (Equiv.refl V) (noPairsFree L) b) = b := by
    rintro (b | b) <;> rfl
  rw [h, h]
  exact reach_pair _ _ _

section cross

variable {F M N : Type} [Fintype F] [DecidableEq F] [Fintype M] [DecidableEq M] [Fintype N]
  [DecidableEq N] {U W X : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X]

/-- The pairing of the legs `f` of a first part with the legs `φ f` of a second one. -/
def embPairs (φ : F ↪ M) (N : Type) [DecidableEq N] : LegPairs (F ⊕ (M ⊕ N)) :=
  ⟨matching (φ.trans Function.Embedding.inl), matching_matching _⟩

omit [Fintype M] [Fintype N] in
/-- The pairs of an injection of the legs of the first part into those of the second. -/
theorem movedPairs_embPairs [Fintype M] [Fintype N] (φ : F ↪ M) :
    movedPairs (embPairs φ N).1 =
      Finset.univ.image fun f : F => s(Sum.inl f, Sum.inr (Sum.inl (φ f))) := by
  ext z
  induction z using Sym2.ind with
  | _ a b =>
    rw [mk_mem_movedPairs_iff, Finset.mem_image]
    constructor
    · rintro ⟨hab, hne⟩
      rcases a with f | y
      · subst hab
        exact ⟨f, Finset.mem_univ f, rfl⟩
      · by_cases hy : ∃ f, (φ.trans (Function.Embedding.inl (β := N))) f = y
        · obtain ⟨f, rfl⟩ := hy
          refine ⟨f, Finset.mem_univ f, ?_⟩
          rw [← hab]
          exact Sym2.eq_swap.trans (congrArg (fun b => s(_, b)) (matching_inr_apply _ f).symm)
        · exact absurd ((matching_inr_of_not_exists _ hy).symm.trans hab) hne
    · rintro ⟨f, -, hf⟩
      rcases Sym2.eq_iff.mp hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, Sum.inl_ne_inr⟩
      · exact ⟨matching_inr_apply (φ.trans Function.Embedding.inl) f, Sum.inr_ne_inl⟩

/-- **The stage of the injections.** If the legs of a first graph `D` can only be paired, with
the weight `c`, with those of a second graph `E`, the sum over the pairings of the disjoint union
of `D`, `E` and `G` is `c` to the number of legs of `D` times the sum, over the injections `φ`, of
the sum over the pairings of the gluing of `D` to `E` along `φ` beside `G`. -/
theorem pairSum_cross (w : Sym2 (F ⊕ (M ⊕ N)) → k) (c : k)
    (hFF : ∀ f f', w s(Sum.inl f, Sum.inl f') = 0)
    (hFM : ∀ f e, w s(Sum.inl f, Sum.inr (Sum.inl e)) = c)
    (hFN : ∀ f n, w s(Sum.inl f, Sum.inr (Sum.inr n)) = 0)
    {D : Diagram U F} {E : Diagram W M} {G : Diagram X N} (hD : D.LegsOnVertices)
    (hE : E.LegsOnVertices) (hG : G.LegsOnVertices) :
    pairSum w ((D.sum (E.sum G)).cls k) = c ^ Fintype.card F •
      ∑ φ : F ↪ M, pairSum
        (fun z => w (Sym2.map (Sum.inr ∘ Sum.map (freeLeg φ) id) z))
        ((((D.sum E).glue (matching φ) (glueValid_of_involutive _ (matching_matching φ))).sum
          G).cls k) := by
  classical
  let w₁ : Sym2 (F ⊕ (M ⊕ N)) → k := fun z => if ∃ f, Sum.inl f ∈ z then w z else 0
  let w₂ : Sym2 (F ⊕ (M ⊕ N)) → k := fun z => if ∃ f, Sum.inl f ∈ z then 0 else w z
  have hw : w = fun z => w₁ z + w₂ z := funext fun z => by
    by_cases h : ∃ f, Sum.inl f ∈ z <;> simp [w₁, w₂, h]
  conv_lhs => rw [hw]
  rw [pairSum_two_stage (hD.sum (hE.sum hG)) w₁ w₂, Finset.smul_sum]
  refine (Fintype.sum_of_injective (fun φ => embPairs φ N) (fun φ ψ h => Function.Embedding.ext
    fun f => Sum.inl_injective (Sum.inr_injective (congrFun (congrArg Subtype.val h) (Sum.inl f))))
    _ _ (fun m hm => ?_) fun φ => ?_).symm
  · by_cases hfix : ∃ f, m.1 (Sum.inl f) = Sum.inl f
    · obtain ⟨f, hf⟩ := hfix
      rw [pairSum_eq_zero _ (⟨Sum.inl f, hf⟩ : {l // m.1 l = l}) fun x => ?_, LinearMap.zero_apply,
        smul_zero]
      exact if_pos ⟨f, Sym2.mem_mk_left _ _⟩
    · suffices h : pairWeight w₁ m.1 = 0 by rw [h, zero_smul]
      by_contra hne
      apply hm
      have hf : ∀ f, ∃ e, m.1 (Sum.inl f) = Sum.inr (Sum.inl e) := fun f => by
        rcases hx : m.1 (Sum.inl f) with f' | e | n
        · refine absurd (pairWeight_eq_zero w₁ m (fun h => hfix ⟨f, h⟩) ?_) hne
          rw [hx]
          exact (if_pos ⟨f, Sym2.mem_mk_left _ _⟩).trans (hFF f f')
        · exact ⟨e, rfl⟩
        · refine absurd (pairWeight_eq_zero w₁ m (fun h => hfix ⟨f, h⟩) ?_) hne
          rw [hx]
          exact (if_pos ⟨f, Sym2.mem_mk_left _ _⟩).trans (hFN f n)
      choose φ hφ using hf
      have hinj : Function.Injective φ := fun a b h => Sum.inl_injective
        (((m.2 _).symm.trans (congrArg m.1 ((hφ a).trans ((congrArg (Sum.inr ∘ Sum.inl) h).trans
          (hφ b).symm)))).trans (m.2 _))
      refine ⟨⟨φ, hinj⟩, Subtype.ext (funext fun l => ?_)⟩
      rcases l with f | y
      · exact (hφ f).symm
      · by_cases hy : ∃ f, ((⟨φ, hinj⟩ : F ↪ M).trans (Function.Embedding.inl (β := N))) f = y
        · obtain ⟨f, rfl⟩ := hy
          refine (matching_inr_apply _ f).trans ?_
          exact ((congrArg m.1 (hφ f)).symm.trans (m.2 _)).symm
        · refine (matching_inr_of_not_exists _ hy).trans (by_contra fun hne' => ?_)
          refine absurd (pairWeight_eq_zero w₁ m (fun h => hne' h.symm) (if_neg ?_)) hne
          rintro ⟨f, hf⟩
          rcases Sym2.mem_iff.mp hf with h | h
          · exact Sum.inl_ne_inr h
          · have h' : m.1 (Sum.inl f) = Sum.inr y := by rw [h, m.2]
            exact hy ⟨f, Sum.inr_injective ((hφ f).symm.trans h')⟩
  · have hpw : pairWeight w₁ (embPairs φ N).1 = c ^ Fintype.card F := by
      rw [pairWeight, movedPairs_embPairs, Finset.prod_image fun a _ b _ h => ?_]
      · rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun f _ =>
          (if_pos ⟨f, Sym2.mem_mk_left _ _⟩).trans (hFM f _)
      · rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
        · exact Sum.inl_injective h
        · exact absurd h Sum.inl_ne_inr
    rw [hpw]
    congr 1
    have hglue := glue_sum_left φ D E G (glueValid_of_involutive _ (matching_matching φ))
      (glueValid_of_involutive _ (matching_matching (φ.trans Function.Embedding.inl)))
    change _ = pairSum _ (Diagram.cls k ((D.sum (E.sum G)).glue
      (matching (φ.trans Function.Embedding.inl)) _))
    rw [hglue]
    set H := ((D.sum E).glue (matching φ) (glueValid_of_involutive _ (matching_matching φ))).sum G
    have hcls : (H.map (halfEdgeEquiv (Equiv.sumAssoc U W X) (leftLegEquiv φ N))).cls k =
        Space.relabelLegs k (leftLegEquiv φ N) (H.cls k) := by
      rw [Space.relabelLegs_cls,
        ← Diagram.cls_relabel (H.relabelLegs (leftLegEquiv φ N)) (Equiv.sumAssoc U W X)]
      congr 1
      unfold Diagram.relabel Diagram.relabelLegs
      rw [Diagram.map_map]
      congr 1
      ext (⟨v, i⟩ | l) <;> rfl
    rw [hcls]
    have hv : ∀ y, ((leftLegEquiv φ N) y).1 = Sum.inr (Sum.map (freeLeg φ) id y) := fun y => by
      rcases y with x | n
      · change Sum.map id Sum.inl x.1 = _
        rw [← inr_freeLeg φ x]
        rfl
      · rfl
    symm
    refine pairSum_relabelLegs (leftLegEquiv φ N) _ _ (fun z => ?_) _
    induction z using Sym2.ind with
    | _ a b =>
      change (if ∃ f, Sum.inl f ∈ s(((leftLegEquiv φ N) a).1, ((leftLegEquiv φ N) b).1) then 0
        else w s(((leftLegEquiv φ N) a).1, ((leftLegEquiv φ N) b).1)) = _
      rw [hv, hv]
      refine if_neg ?_
      rintro ⟨f, hf⟩
      rcases Sym2.mem_iff.mp hf with h | h <;> exact Sum.inl_ne_inr h

end cross

end GaussianParts

end Jacobi

end
