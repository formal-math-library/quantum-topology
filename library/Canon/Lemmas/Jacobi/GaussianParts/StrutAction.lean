import Canon.Lemmas.Jacobi.GaussianParts.ColouredDiffOp
import Canon.Lemmas.Jacobi.GaussianParts.ItemSums

/-!
# The operator of a diagram on a product with struts

The operator of a diagram, applied to a diagram times a power of a quadratic in struts, is a sum
over the pairings of the first stage: every hit strut gives a pair inside the operator, or a free
leg, and the other struts remain.

## Main definitions and results

* `Jacobi.GaussianParts.stageOpen`: the term of a pairing in the first stage.
* `Jacobi.GaussianParts.degreeTerm`: the part of one degree.
* `Jacobi.GaussianParts.colouredDiffOp_mul_quadraticExp`: the identity.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

section operator

variable {k : Type*} [CommRing k] {p : ℕ}

open Classical in
/-- The operator of a diagram with legs on vertices on the class of a coloured graph. -/
theorem colouredDiffOp_openClass (C : TangleDiagram (Colour p)) (hC : C.graph.LegsOnVertices)
    {W M : Type} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] (G : Diagram W M)
    (col : M → Colour p) (hG : AllLinked G) :
    colouredDiffOp k (of k _ C) (openClass k col (G.cls k)) =
      ∑ φ : C.L ↪ M, (∏ l, (1 : Matrix (Colour p) (Colour p) k) (C.site l) (col (φ l))) •
        openClass k
          (fun x : {x : C.L ⊕ M // matching φ x = x} => Sum.elim C.site col x.1)
          (((C.graph.sum G).glue (matching φ)
            (glueValid_of_involutive _ (matching_matching φ))).cls k) := by
  rw [openClass_cls, openValue_of_linked col hG, colouredDiffOp_of_of, glueSum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hleg : (∀ l, φ l ∈ (colouredTangle G col hG).legs (C.site l)) ↔
      ∀ l, C.site l = col (φ l) :=
    forall_congr' fun l => (mem_colouredTangle_legs G col hG _ _).trans eq_comm
  have hprod : (∏ l, (1 : Matrix (Colour p) (Colour p) k) (C.site l) (col (φ l))) =
      if ∀ l, C.site l = col (φ l) then 1 else 0 := by
    split_ifs with h
    · exact Finset.prod_eq_one fun l _ => by rw [h l, Matrix.one_apply_eq]
    · obtain ⟨l, hl⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ l) (Matrix.one_apply_ne hl)
  refine Eq.trans ?_ (congrArg (fun c : k => c • _) hprod).symm
  by_cases h : ∀ l, C.site l = col (φ l)
  swap
  · rw [if_neg h, zero_smul, dif_neg fun h' => h (hleg.mp h'.1)]
  rw [if_pos h, one_smul, openClass_cls]
  have hproper : (C.graph.sum G).GlueProper (matching φ) := by
    refine ((C.graph.sum G).glueProper_iff_reach (matching_matching φ)).mpr fun x => ?_
    by_cases hx : matching φ x = x
    · exact ⟨Sum.inr x, congrArg Sum.inr hx, Reach.refl _ _ _⟩
    obtain ⟨l, hl⟩ : ∃ l, x = Sum.inl l ∨ matching φ x = Sum.inl l := by
      rcases x with l | e
      · exact ⟨l, Or.inl rfl⟩
      · by_cases he : ∃ l, φ l = e
        · obtain ⟨l, rfl⟩ := he
          exact ⟨l, Or.inr (matching_inr_apply φ l)⟩
        · exact absurd (matching_inr_of_not_exists φ he) hx
    obtain ⟨⟨v, i⟩, hv⟩ := hC l
    refine ⟨Sum.inl (Sum.inl v, i), rfl, ?_⟩
    have h1 : (C.graph.sum G).Reach (matching φ) (Sum.inr (Sum.inl l))
        (Sum.inl (Sum.inl v, i)) := by
      have := reach_pair (C.graph.sum G) (matching φ)
        (sumEquiv C.V W C.L M (Sum.inl (Sum.inr l)))
      rwa [sum_pair_inl, hv] at this
    rcases hl with rfl | hl
    · exact h1
    · refine (reach_legMap _ _ _).trans ?_
      have e : legMap (V := C.V ⊕ W) (matching φ) (Sum.inr x) = Sum.inr (Sum.inl l) :=
        congrArg Sum.inr hl
      exact e ▸ h1
  by_cases hlink : AllLinked ((C.graph.sum G).glue (matching φ)
      (glueValid_of_involutive _ (matching_matching φ)))
  · have hadm : C.forgetColours.GlueAdmissible (colouredTangle G col hG) φ :=
      ⟨_, hproper, hlink⟩
    rw [dif_pos ⟨hleg.mpr h, hadm⟩, openValue_of_linked _ hlink]
    refine of_iso (colouredOpenAlgebra.iso_of_equiv
      (D := colouredTangle _ _ hlink)
      (E := C.forgetColours.glueInto (colouredTangle G col hG) φ hadm) (Equiv.refl _)
      (Equiv.refl _) (fun z => ?_) fun s x => ?_)
    · have e : ∀ z : HalfEdge (C.V ⊕ W) {x : C.L ⊕ M // matching φ x = x},
          halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) z = z := by
        rintro (⟨v, i⟩ | l) <;> rfl
      exact (congrArg ((C.graph.sum G).glue (matching φ) _).pair (e z)).trans (e _).symm
    · obtain ⟨x, hx⟩ := x
      obtain ⟨y, rfl, hy⟩ := (matching_eq_self_iff φ x).mp hx
      refine Iff.trans ?_ (mem_colouredTangle_legs _ _ hlink s _).symm
      refine (mem_legs_glueInto_iff hadm s _).trans ?_
      exact mem_colouredTangle_legs G col hG s y
  · rw [openValue_of_not_linked _ hlink, dif_neg fun h' => ?_]
    obtain ⟨_, _, h3⟩ := h'.2
    exact hlink h3

end operator

variable {k : Type*} [Field k] [CharZero k] {p : ℕ} (Λ : Matrix (Colour p) (Colour p) k)

/-- The part of degree `n` of a combination of coloured open diagrams. -/
def degreeTerm (n : ℕ) :
    TangleSpace k (colourKinds p) →ₗ[k] TangleSpace k (colourKinds p) :=
  TangleSpace.lift (fun D => if D.degree = n then of k _ D else 0)
    (fun D E h => by
      have hd : E.degree = D.degree := by
        obtain ⟨f, g, -, -⟩ := id h
        change (Fintype.card E.V + Fintype.card E.L) / 2 =
          (Fintype.card D.V + Fintype.card D.L) / 2
        rw [Fintype.card_congr f, Fintype.card_congr g]
      rw [hd, of_iso h])
    (fun D v i j hij => by
      change (if D.degree = n then _ else _) = -_
      split_ifs
      · exact TangleSpace.of_swapSlots D v hij
      · simp)
    (fun D v w hD hvw => by
      change _ = (if D.degree = n then _ else _) + (if D.degree = n then _ else _)
      split_ifs
      · exact TangleSpace.of_ihx D hD hvw
      · simp)
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp [colourKinds]))
    (fun _ _ _ hs _ => absurd hs (by simp [colourKinds]))

omit [CharZero k] in
/-- A combination of diagrams of degree `d` is its part of degree `d` and has no other part. -/
theorem degreeTerm_of_mem {d : ℕ} {x : TangleSpace k (colourKinds p)}
    (hx : x ∈ degreePart k (colourKinds p) d) (n : ℕ) :
    degreeTerm n x = if d = n then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    rw [degreeTerm, TangleSpace.lift_of, show D.degree = d from hD]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz]; split_ifs <;> simp
  | smul c y _ hy => rw [map_smul, hy]; split_ifs <;> simp

section stage

variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] {V W : Type}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (G₁ : Diagram V L) (G₂ : Diagram W M)
  (colL : L → Colour p) (colM : M → Colour p)

/-- The term of a pairing in the first stage on two graphs. -/
def stageOpen (m : LegPairs (L ⊕ M)) : TangleSpace k (colourKinds p) :=
  pairWeight (firstWeight Λ (stageColour colL colM)) m.1 •
    ∑ b : {x : L ⊕ M // m.1 x = x} → Colour p,
      (∏ x, substMatrix Λ (stageColour colL colM x.1) (b x)) •
        openClass k b (((G₁.sum G₂).glue m.1 (glueValid_of_involutive _ m.2)).cls k)

/-- A pairing with a pair inside the second graph has no term. -/
theorem stageOpen_eq_zero (hΛ : Λ.IsSymm) {m : LegPairs (L ⊕ M)} (hm : ¬ CrossValid m) :
    stageOpen Λ G₁ G₂ colL colM m = 0 := by
  simp only [CrossValid, not_forall] at hm
  obtain ⟨e, e', he, hne⟩ := hm
  have hmem : s(Sum.inr e, Sum.inr e') ∈ movedPairs m.1 :=
    (mk_mem_movedPairs_iff m _ _).mpr ⟨he, fun h => hne (Sum.inr_injective h).symm⟩
  rw [stageOpen, pairWeight, Finset.prod_eq_zero hmem, zero_smul]
  rw [firstWeight, symEntry_mk (isSymm_firstMatrix hΛ).neg]
  change -firstMatrix Λ (Fin.natAdd p (colM e)) (Fin.natAdd p (colM e')) = 0
  rw [firstMatrix_natAdd_natAdd, neg_zero]

omit [CharZero k] in
/-- A term of the first stage has half of the number of vertices and free legs as degree. -/
theorem stageOpen_mem_degreePart (m : LegPairs (L ⊕ M)) :
    stageOpen Λ G₁ G₂ colL colM m ∈ degreePart k (colourKinds p)
      ((Fintype.card (V ⊕ W) + Fintype.card {x : L ⊕ M // m.1 x = x}) / 2) :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (openClass_mem_degreePart _ _))

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Summed over the colours of the struts, the term of an attachment is the term of its pairing
times the struts that are not hit. -/
theorem sum_strutColours_attach (hΛ : Λ.IsSymm) {m : LegPairs (L ⊕ M)} (hm : CrossValid m)
    (ι : Items m ↪ J) (o : Items m → Bool) :
    ∑ ξ : J → Colour p × Colour p, (∏ j, Λ (ξ j).1 (ξ j).2) •
        ((∏ l, (1 : Matrix (Colour p) (Colour p) k) (colL l)
            (Sum.elim colM (endColour ξ) (attach m ι o l))) •
          openClass k
            (fun x : {x : L ⊕ (M ⊕ J × Bool) // matching (attach m ι o) x = x} =>
              Sum.elim colL (Sum.elim colM (endColour ξ)) x.1)
            (((G₁.sum (G₂.sum (strutsGraph J))).glue (matching (attach m ι o))
              (glueValid_of_involutive _ (matching_matching _))).cls k)) =
      stageOpen Λ G₁ G₂ colL colM m * strutsSum Λ (Untouched m ι) := by
  classical
  let split : Items m ⊕ Untouched m ι ≃ J := Equiv.ofBijective (Sum.elim ι Subtype.val) (by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (ι.injective h)
      · exact absurd h (b.2 a)
      · exact absurd h.symm (a.2 b)
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro j
      by_cases h : ∃ i, ι i = j
      · obtain ⟨i, rfl⟩ := h
        exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨j, fun i hi => h ⟨i, hi⟩⟩, rfl⟩)
  let turn : (Items m → Colour p × Colour p) ≃ (Items m → Colour p × Colour p) :=
    Equiv.piCongrRight fun i => cond (o i) (Equiv.prodComm _ _) (Equiv.refl _)
  let colours : (Items m → Colour p × Colour p) × (Untouched m ι → Colour p × Colour p) ≃
      (J → Colour p × Colour p) :=
    ((turn.prodCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
      (split.arrowCongr (Equiv.refl _))
  have hι : ∀ η ζ i, colours (η, ζ) (ι i) = turn η i := fun η ζ i => by
    have h : split.symm (ι i) = Sum.inl i := split.symm_apply_eq.mpr rfl
    simp [colours, h]
  have hu : ∀ η ζ (u : Untouched m ι), colours (η, ζ) u.1 = ζ u := fun η ζ u => by
    have h : split.symm u.1 = Sum.inr u := split.symm_apply_eq.mpr rfl
    simp [colours, h]
  have hend : ∀ η ζ i c,
      endColour (colours (η, ζ)) (ι i, xor (o i) c) = endColour η (i, c) := fun η ζ i c => by
    simp only [endColour, hι, turn, Equiv.piCongrRight_apply, Pi.map_apply]
    cases o i <;> cases c <;> rfl
  have hweight : ∀ η ζ, (∏ j, Λ (colours (η, ζ) j).1 (colours (η, ζ) j).2) =
      (∏ i, Λ (η i).1 (η i).2) * ∏ u, Λ (ζ u).1 (ζ u).2 := fun η ζ => by
    rw [← split.prod_comp, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
      (Finset.prod_congr rfl fun u _ => ?_)
    · change Λ (colours (η, ζ) (ι i)).1 (colours (η, ζ) (ι i)).2 = _
      simp only [hι, turn, Equiv.piCongrRight_apply, Pi.map_apply]
      cases o i
      · rfl
      · exact hΛ.apply _ _
    · change Λ (colours (η, ζ) u.1).1 (colours (η, ζ) u.1).2 = _
      rw [hu]
  have hattach : ∀ η ζ l, Sum.elim colM (endColour (colours (η, ζ))) (attach m ι o l) =
      Sum.elim colM (endColour η) (baseAttach m l) := fun η ζ l => by
    rw [attach_apply, attachEnd_eq_map]
    rcases baseAttach m l with e | ⟨i, c⟩
    · rfl
    · exact hend η ζ i c
  have hcond : ∀ η ζ, (∏ l, (1 : Matrix (Colour p) (Colour p) k) (colL l)
      (Sum.elim colM (endColour (colours (η, ζ))) (attach m ι o l))) =
        ∏ l, (1 : Matrix (Colour p) (Colour p) k) (colL l)
          (Sum.elim colM (endColour η) (baseAttach m l)) := fun η ζ =>
    Finset.prod_congr rfl fun l _ => congrArg _ (hattach η ζ l)
  have hfree : ∀ η ζ x, Sum.elim colL (Sum.elim colM (endColour (colours (η, ζ))))
      (freeEnd m ι o (Sum.inl x)) = Sum.elim colM (endColour η) (baseFree m x) := fun η ζ x => by
    rcases x with ⟨l | e, hx⟩
    · change endColour (colours (η, ζ)) (ι _, !o _) = endColour η (_, true)
      rw [← hend η ζ _ true, Bool.xor_true]
    · rfl
  have huntouched : ∀ η ζ, (fun x => Sum.elim colL (Sum.elim colM (endColour (colours (η, ζ))))
      (freeEnd m ι o (Sum.inr x))) = endColour ζ := fun η ζ => funext fun ⟨u, c⟩ => by
    simp [freeEnd, endColour, hu]
  rw [← colours.sum_comp, Fintype.sum_prod_type, stageOpen,
    ← sum_itemColours m Λ colL colM hΛ hm
      (fun b => openClass k b (((G₁.sum G₂).glue m.1 (glueValid_of_involutive _ m.2)).cls k)),
    strutsSum, Finset.sum_mul]
  simp only [openClass_glue_attach m ι o G₁ G₂ hm (glueValid_of_involutive _ m.2),
    hweight, hcond, hfree, huntouched, Finset.mul_sum]
  refine (Fintype.sum_of_injective
    (fun (η : Items m → Colour p) (i : Items m) => (colL i.1, η i))
    (fun a b h => funext fun i => congrArg Prod.snd (congrFun h i)) _ _ (fun η hη => ?_)
    fun η => ?_).symm
  · obtain ⟨i, hi⟩ : ∃ i, (η i).1 ≠ colL i.1 := by
      by_contra h
      push Not at h
      exact hη ⟨fun i => (η i).2, funext fun i => Prod.ext (h i).symm rfl⟩
    refine Finset.sum_eq_zero fun ζ _ => ?_
    have h : (1 : Matrix (Colour p) (Colour p) k) (colL i.1)
        (Sum.elim colM (endColour η) (baseAttach m i.1)) = 0 := by
      rw [baseAttach, attach_apply, attachEnd_item m _ _ i.2]
      exact Matrix.one_apply_ne (Ne.symm hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i.1) h, zero_smul, smul_zero]
  · refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [smul_mul_smul_comm, smul_smul, mul_assoc, mul_comm _ (∏ u, Λ (ζ u).1 (ζ u).2),
      ← mul_assoc]
    rfl

end stage

variable (hΛ : Λ.IsSymm) (C E : TangleDiagram (Colour p)) (hC : C.graph.LegsOnVertices)

include hΛ hC in
open Classical in
/-- The operator on a diagram times numbered struts. -/
theorem colouredDiffOp_mul_strutsSum (J : Type) [Fintype J] [DecidableEq J] :
    colouredDiffOp k (of k _ C) (of k _ E * strutsSum Λ J) =
      ∑ m : LegPairs (C.L ⊕ E.L),
        (((Fintype.card J).descFactorial (Fintype.card (Items m)) *
            2 ^ Fintype.card (Items m) : ℕ) : k) •
          (stageOpen Λ C.graph E.graph C.site E.site m *
            (∑ x, ∑ y, Λ x y • colouredStrut k x y) ^
              (Fintype.card J - Fintype.card (Items m))) := by
  have hlink : AllLinked (E.graph.sum (strutsGraph J)) :=
    (forall_exists_linked_sum_iff _ _).mpr ⟨E.linked_leg, allLinked_strutsGraph J⟩
  have hcls : ∀ ξ : J → Colour p × Colour p,
      of k _ E * openClass k (endColour ξ) ((strutsGraph J).cls k) =
        openClass k (Sum.elim E.site (endColour ξ)) ((E.graph.sum (strutsGraph J)).cls k) :=
    fun ξ => by rw [← Space.union_cls_cls, openClass_union, ← of_eq_openClass]
  simp only [strutsSum, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hcls,
    colouredDiffOp_openClass C hC _ _ hlink, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_fiberwise Finset.univ hitPairs]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : CrossValid m
  swap
  · rw [stageOpen_eq_zero Λ _ _ _ _ hΛ hm, zero_mul, smul_zero]
    exact Finset.sum_eq_zero fun φ hφ =>
      absurd ((Finset.mem_filter.mp hφ).2 ▸ crossValid_hitPairs φ) hm
  rw [sum_filter_hitPairs m hm]
  have h : ∀ x : (Items m ↪ J) × (Items m → Bool),
      Fintype.card (Untouched m x.1) = Fintype.card J - Fintype.card (Items m) := fun x => by
    rw [← Set.card_range_of_injective x.1.injective, ← Fintype.card_subtype_compl]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun j =>
      ⟨fun h ⟨i, hi⟩ => h i hi, fun h i hi => h ⟨i, hi⟩⟩)
  refine (Finset.sum_congr rfl fun x _ =>
    (sum_strutColours_attach Λ C.graph E.graph C.site E.site hΛ hm x.1 x.2).trans
      (congrArg _ (by rw [strutsSum_eq_pow, h x]))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, card_attach, Nat.cast_smul_eq_nsmul]

include hΛ hC in
open Classical in
/-- The operator on a diagram times a term of the exponential of the quadratic. -/
theorem colouredDiffOp_mul_component (J : ℕ) :
    colouredDiffOp k (of k _ C) (of k _ E * GradedCompletion.component _ J (quadraticExp Λ)) =
      ∑ m : LegPairs (C.L ⊕ E.L), if Fintype.card (Items m) ≤ J then
        stageOpen Λ C.graph E.graph C.site E.site m *
          GradedCompletion.component _ (J - Fintype.card (Items m)) (quadraticExp Λ) else 0 := by
  have h := colouredDiffOp_mul_strutsSum Λ hΛ C E hC (Fin J)
  rw [strutsSum_eq_pow, Fintype.card_fin] at h
  rw [component_quadraticExp, mul_smul_comm, map_smul, h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hu
  · obtain ⟨r, rfl⟩ := Nat.le.dest hu
    rw [Nat.add_sub_cancel_left, component_quadraticExp, mul_smul_comm, smul_smul]
    refine congrArg (fun c : k => c • _) ?_
    have hd := Nat.factorial_mul_descFactorial (Nat.le_add_right (Fintype.card (Items m)) r)
    rw [Nat.add_sub_cancel_left] at hd
    rw [← hd, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, pow_add, inv_pow, inv_pow]
    have h1 : (r.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have h2 : ((Fintype.card (Items m) + r).descFactorial (Fintype.card (Items m)) : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr fun e => by
        rw [Nat.descFactorial_eq_zero_iff_lt] at e
        omega
    field_simp
    simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), zero_mul, Nat.cast_zero, zero_smul,
      smul_zero]

omit [CharZero k] in
include hC in
open Classical in
/-- The first stage of a product is the sum of the terms of the pairings. -/
theorem firstStageMap_mul (hE : E.graph.LegsOnVertices) :
    firstStageMap Λ (recolourHom (Fin.castAdd p) (of k _ C) *
        recolourHom (Fin.natAdd p) (of k _ E)) =
      ∑ m : LegPairs (C.L ⊕ E.L), stageOpen Λ C.graph E.graph C.site E.site m := by
  have hlink : AllLinked (C.graph.sum E.graph) :=
    (forall_exists_linked_sum_iff _ _).mpr ⟨C.linked_leg, E.linked_leg⟩
  rw [recolourHom, AlgHom.ofLinearMap_apply, recolourHom, AlgHom.ofLinearMap_apply, recolour_of,
    recolour_of, ← openClass_union, Space.union_cls_cls, openClass_cls,
    openValue_of_linked _ hlink, firstStageMap_of]
  have hsite : (colouredTangle (C.graph.sum E.graph)
      (Sum.elim (fun l => Fin.castAdd p (C.site l)) fun l => Fin.natAdd p (E.site l)) hlink).site =
      stageColour C.site E.site :=
    funext fun l => (colouredTangle _ _ hlink).site_eq_of_mem
      ((mem_colouredTangle_legs _ _ hlink _ l).mpr rfl)
  rw [hsite]
  change firstStage Λ _ ((C.graph.sum E.graph).cls k) = _
  simp only [firstStage, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
  rw [Space.contract_cls_of_legsOnVertices (hC.sum hE) m.2]

include hΛ hC in
open Classical in
/-- **The operator of a balanced diagram on a diagram times the exponential of the quadratic.** -/
theorem colouredDiffOp_mul_quadraticExp {d : ℕ} (hbal : Fintype.card C.V = Fintype.card C.L)
    (hE : E.graph.LegsOnVertices) (hd : E.degree = d) (J : ℕ) :
    colouredDiffOp k (of k _ C) (of k _ E * GradedCompletion.component _ J (quadraticExp Λ)) =
      ∑ u ∈ Finset.range (J + 1),
        degreeTerm (d + u) (firstStageMap Λ (recolourHom (Fin.castAdd p) (of k _ C) *
            recolourHom (Fin.natAdd p) (of k _ E))) *
          GradedCompletion.component _ (J - u) (quadraticExp Λ) := by
  rw [colouredDiffOp_mul_component Λ hΛ C E hC, firstStageMap_mul Λ C E hC hE]
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : CrossValid m
  swap
  · simp [stageOpen_eq_zero Λ _ _ _ _ hΛ hm]
  have hdeg : (Fintype.card (C.V ⊕ E.V) + Fintype.card {x : C.L ⊕ E.L // m.1 x = x}) / 2 =
      d + Fintype.card (Items m) := by
    have h := card_add_card_fixed m hm
    have h2 := E.two_dvd_card
    have h3 : (Fintype.card E.V + Fintype.card E.L) / 2 = d := hd
    rw [Fintype.card_sum]
    omega
  simp only [degreeTerm_of_mem (stageOpen_mem_degreePart Λ C.graph E.graph C.site E.site m),
    hdeg, add_right_inj, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

end GaussianParts

end Jacobi

end
