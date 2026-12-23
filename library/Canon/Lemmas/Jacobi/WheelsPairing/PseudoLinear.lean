import Canon.Lemmas.Jacobi.FullWheels
import Canon.Lemmas.Jacobi.Wheeling.WheelsCabling
import Canon.Lemmas.Jacobi.Wheeling.WheelsLinear
import Canon.Lemmas.Jacobi.WheelsPairing.SplitGlue

/-!
# Pseudo-linearity of the logarithm of the wheels element

Among all open diagrams, where the components without legs are kept, the operator `∂_c` of a
combination `c` of graphs with `l` legs sends the term of degree `d` of the wheels element `Ω` to
its value on the term of degree `l`, a combination of graphs without legs, times the term of
degree `d - l`: this is `∂_c Ω = ⟨c, Ω⟩ Ω`.

## Main results

* `Jacobi.FullOpenSpace.diffOp_ofSpace_component_wheels`: `∂_c Ω = ⟨c, Ω⟩ Ω`, term by term.
-/

noncomputable section

namespace Jacobi

open Diagram TangleDiagram

namespace FullOpenSpace

variable {k : Type*} [CommRing k] {L : Type} [Fintype L] [DecidableEq L]

/-- The operator of a combination of graphs with named legs is the sum of the gluings along the
injections of the legs. -/
theorem diffOp_ofSpace_cls (c : Space k L) {W M : Type*} [Fintype W] [DecidableEq W] [Fintype M]
    [DecidableEq M] (D : Diagram W M) :
    diffOp k (ofSpace k L c) (cls k D) = ∑ φ : L ↪ M, glueAlong c φ (D.cls k) := by
  induction c using Space.induction_on with
  | h0 => simp [glueAlong]
  | hadd a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun φ _ => by rw [glueAlong_add, LinearMap.add_apply]
  | hsmul r a ha =>
    rw [map_smul, map_smul, LinearMap.smul_apply, ha, Finset.smul_sum]
    exact Finset.sum_congr rfl fun φ _ => by rw [glueAlong_smul, LinearMap.smul_apply]
  | hof n C =>
    rw [← Diagram.cls_fin, ofSpace_cls, diffOp_cls_cls]
    exact Finset.sum_congr rfl fun φ _ => (glueAlong_cls_cls C φ D).symm

/-- Gluing into the second part of a disjoint union leaves the first part. -/
theorem glueAlong_trans_inr {W U M N : Type*} [Fintype W] [DecidableEq W] [Fintype U]
    [DecidableEq U] [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] (c : Space k L)
    (K : Diagram U N) (H : Diagram W M) (φ : L ↪ M) :
    glueAlong c (φ.trans Function.Embedding.inr) ((K.sum H).cls k) =
      cls k K * glueAlong c φ (H.cls k) := by
  induction c using Space.induction_on with
  | h0 => simp [glueAlong]
  | hadd a b ha hb =>
    rw [glueAlong_add, glueAlong_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, mul_add]
  | hsmul r a ha =>
    rw [glueAlong_smul, glueAlong_smul, LinearMap.smul_apply, LinearMap.smul_apply, ha,
      mul_smul_comm]
  | hof n C =>
    rw [← Diagram.cls_fin, glueAlong_cls_cls, glueAlong_cls_cls,
      glue_sum_right φ C H K ((C.sum H).glueValid_of_involutive (matching_matching φ)), cls_map,
      cls_mul_cls]

end FullOpenSpace

namespace TangleSpace

open FullOpenSpace

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  {κ : S → SiteKind} [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  {L : Type} [Fintype L] [DecidableEq L] (c : Space k L) {x y : S}
  (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)

omit [Invertible (2 : k)] [DecidableEq S] in
/-- On the disjoint union of a diagram at `x` and a diagram at `y` the map is the product of the
first and the gluing of `c` to all legs of the second, zero unless they are as many. -/
theorem splitGlue_of_stack (hxy : x ≠ y) (D E : TangleDiagram S) (hD : ∀ l, l ∈ D.legs x)
    (hE : ∀ l, l ∈ E.legs y) :
    splitGlue c x y hx hy (of k κ (D.stack E)) =
      if Fintype.card E.L = Fintype.card L then
        FullOpenSpace.cls k D.graph *
          FullOpenSpace.diffOp k (ofSpace k L c) (FullOpenSpace.cls k E.graph)
      else 0 := by
  classical
  rw [splitGlue_of]
  unfold splitValue
  have hl : ∀ l, (l : D.L ⊕ E.L) ∈ (D.stack E).legs x ↔ l.isLeft := by
    rintro (l | l)
    · exact iff_of_true (List.mem_append_left _ (List.mem_map_of_mem (hD l))) rfl
    · exact iff_of_false (fun h => E.legs_disjoint x y hxy
        ((inr_mem_stack_legs_iff D E x l).mp h) (hE l)) (by simp)
  have hr : ∀ l, (l : D.L ⊕ E.L) ∈ (D.stack E).legs y ↔ l.isRight := by
    rintro (l | l)
    · refine iff_of_false (fun h => ?_) (by simp)
      rcases List.mem_append.mp h with h | h
      · exact D.legs_disjoint x y hxy (hD l)
          ((List.mem_map_of_injective Sum.inl_injective).mp h)
      · simp at h
    · exact iff_of_true ((inr_mem_stack_legs_iff D E y l).mpr (hE l)) rfl
  have hsplit : ∀ φ : L ↪ D.L ⊕ E.L, IsSplit x y (D.stack E) φ ↔
      Set.range φ = Set.range Sum.inr := fun φ => by
    constructor
    · intro h
      ext (l | l)
      · exact iff_of_false (fun hm => by simpa using (hr _).mp ((h (Sum.inl l)).1 hm)) (by simp)
      · exact iff_of_true (by_contra fun hm => by simpa using (hl _).mp ((h (Sum.inr l)).2 hm))
          ⟨l, rfl⟩
    · intro h
      rintro (l | l)
      · exact ⟨fun hm => absurd (h.le hm) (by simp), fun _ => (hl _).mpr rfl⟩
      · exact ⟨fun _ => (hr _).mpr rfl, fun hm => absurd (h.ge ⟨l, rfl⟩) hm⟩
  by_cases hcard : Fintype.card E.L = Fintype.card L
  · rw [if_pos hcard, diffOp_ofSpace_cls, Finset.mul_sum]
    refine (Fintype.sum_of_injective (fun ψ : L ↪ E.L => ψ.trans Function.Embedding.inr)
      (fun a b e => Function.Embedding.ext fun l => Sum.inr_injective (DFunLike.congr_fun e l))
      _ _ (fun φ hφ => if_neg fun h => hφ ?_) fun ψ => ?_).symm
    · have hmem : ∀ a, ∃ b, φ a = Sum.inr b := fun a => by
        have := ((hsplit φ).mp h).le ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := this
        exact ⟨b, hb.symm⟩
      choose f hf using hmem
      exact ⟨⟨f, fun a b e => φ.injective ((hf a).trans ((congrArg Sum.inr e).trans (hf b).symm))⟩,
        Function.Embedding.ext fun a => (hf a).symm⟩
    · have hs : Function.Surjective ψ :=
        ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨ψ.injective, hcard.symm⟩).2
      rw [if_pos ((hsplit _).mpr (Set.ext fun l =>
        ⟨fun ⟨a, ha⟩ => ⟨ψ a, ha⟩, fun ⟨b, hb⟩ =>
          ⟨(hs b).choose, (congrArg Sum.inr (hs b).choose_spec).trans hb⟩⟩))]
      exact (glueAlong_trans_inr c D.graph E.graph ψ).symm
  · rw [if_neg hcard]
    refine Finset.sum_eq_zero fun φ _ => if_neg fun h => hcard ?_
    have h' := (Set.ncard_range_of_injective φ.injective).symm.trans
      ((congrArg Set.ncard ((hsplit φ).mp h)).trans
        (Set.ncard_range_of_injective Sum.inr_injective))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h'
    exact h'.symm

omit [Invertible (2 : k)] in
/-- On the doubling of a diagram at `x` the map is the operator of `c`. -/
theorem splitGlue_doubling_of (hxy : x ≠ y) (D : TangleDiagram S) (hD : ∀ l, l ∈ D.legs x) :
    splitGlue c x y hx hy (doubling κ x y hx hy (of k κ D)) =
      FullOpenSpace.diffOp k (ofSpace k L c) (FullOpenSpace.cls k D.graph) := by
  classical
  rw [doubling_of, map_sum, diffOp_ofSpace_cls]
  simp only [splitGlue_of]
  unfold splitValue
  suffices key : ∀ φ : L ↪ D.L, ∑ T ∈ (D.legs x).toFinset.powerset,
      (if IsSplit x y (D.recolour x y T) φ then glueAlong c φ (D.graph.cls k) else 0) =
        glueAlong c φ (D.graph.cls k) by
    exact Finset.sum_comm.trans
      (Finset.sum_congr (s₁ := (Finset.univ : Finset (L ↪ D.L))) rfl fun φ _ => key φ)
  intro φ
  have hsplit : ∀ T : Finset D.L, IsSplit x y (D.recolour x y T) φ ↔
      T = Finset.univ.map φ := fun T => by
    have hmy : ∀ l, l ∈ (D.recolour x y T).legs y ↔ l ∈ T := fun l =>
      (mem_recolourLegs D x y T y l).trans
        ⟨fun h => h.elim (fun h => absurd h.1 (D.legs_disjoint x y hxy (hD l))) fun h => h.2.2,
          fun h => Or.inr ⟨rfl, hD l, h⟩⟩
    have hmx : ∀ l, l ∈ (D.recolour x y T).legs x ↔ l ∉ T := fun l =>
      (mem_recolourLegs D x y T x l).trans
        ⟨fun h => h.elim (fun h hT => h.2 ⟨rfl, hT⟩) fun h => absurd h.1 hxy,
          fun h => Or.inl ⟨hD l, fun h' => h h'.2⟩⟩
    constructor
    · intro h
      ext l
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun hT => by_contra fun hm => (hmx l).mp ((h l).2 hm) hT,
        fun hm => (hmy l).mp ((h l).1 hm)⟩
    · rintro rfl l
      rw [hmx, hmy]
      refine ⟨fun ⟨a, ha⟩ => Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩, fun hm hT => hm ?_⟩
      obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hT
      exact ⟨a, ha⟩
  rw [Finset.sum_eq_single (Finset.univ.map φ) (fun T _ hT => if_neg (mt (hsplit T).mp hT))
    fun h => absurd (Finset.mem_powerset.mpr fun l _ => List.mem_toFinset.mpr (hD l)) h]
  exact if_pos ((hsplit _).mpr rfl)

omit [Invertible (2 : k)] [DecidableEq S] hκ in
/-- The graph of an open diagram placed next to the empty diagram has the class of the graph. -/
theorem cls_graph_unionAt_empty [DecidableEq S] (A : TangleDiagram Unit) :
    FullOpenSpace.cls k (unionAt x A (empty S)).graph = FullOpenSpace.cls k A.graph := by
  refine (cls_mul_cls A.graph (empty S).graph).symm.trans ?_
  have hV : IsEmpty (empty S).V := inferInstanceAs (IsEmpty Empty)
  have hL : IsEmpty (empty S).L := inferInstanceAs (IsEmpty Empty)
  rw [cls_eq_of (empty S).graph (Equiv.equivOfIsEmpty _ (Fin 0)) (Equiv.equivOfIsEmpty _ (Fin 0)),
    of_zero_zero, mul_one]

/-- On a product of open diagrams at the two colours. -/
theorem splitGlue_colourHom_mul (hxy : x ≠ y) (a b : OpenSpace k) {j : ℕ}
    (hb : b ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => n () = j) :
    splitGlue c x y hx hy (colourHom k κ x hx a * colourHom k κ y hy b) =
      if j = Fintype.card L then
        ofOpen k a * FullOpenSpace.diffOp k (ofSpace k L c) (ofOpen k b)
      else 0 := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨B, hB, rfl⟩ := hb
    induction a using induction_on with
    | h0 => simp
    | hof A =>
      rw [colourHom_apply, colourHom_apply, stack_one_def, union_of_of, union_of_of, of_mul_of,
        splitGlue_of_stack c hx hy hxy _ _ (mem_unionAt_empty_legs x A)
          (mem_unionAt_empty_legs y B), cls_graph_unionAt_empty, cls_graph_unionAt_empty,
        ofOpen_of, ofOpen_of]
      refine if_congr ?_ rfl rfl
      have hcard : Fintype.card (unionAt y B (empty S)).L = Fintype.card B.L := by
        change Fintype.card (B.L ⊕ Empty) = _
        simp
      rw [hcard, ← numLegs_unit, show B.numLegs () = j from hB]
    | hadd a a' ha ha' =>
      rw [map_add, add_mul, map_add, ha, ha', map_add, add_mul]
      split_ifs <;> simp
    | hsmul r a ha =>
      rw [map_smul, smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]
      split_ifs <;> simp
  | zero => simp
  | add b b' _ _ hb hb' =>
    rw [map_add, mul_add, map_add, hb, hb', map_add, map_add]
    split_ifs <;> simp [mul_add]
  | smul r b _ hb =>
    rw [map_smul, mul_smul_comm, map_smul, hb, map_smul, map_smul]
    split_ifs <;> simp

/-- On the doubling of an open diagram at the first colour. -/
theorem splitGlue_doubling_colourHom (hxy : x ≠ y) (a : OpenSpace k) :
    splitGlue c x y hx hy (doubling κ x y hx hy (colourHom k κ x hx a)) =
      FullOpenSpace.diffOp k (ofSpace k L c) (ofOpen k a) := by
  induction a using induction_on with
  | h0 => simp
  | hof A =>
    rw [colourHom_apply, stack_one_def, union_of_of,
      splitGlue_doubling_of c hx hy hxy _ (mem_unionAt_empty_legs x A), cls_graph_unionAt_empty,
      ofOpen_of]
  | hadd a a' ha ha' => simp only [map_add, ha, ha']
  | hsmul r a ha => simp only [map_smul, ha]

end TangleSpace

namespace FullOpenSpace

open GradedCompletion

variable {k : Type*} [Field k] [CharZero k]

/-- The image of a term of the wheels element of the diagrams with a leg on every component. -/
theorem ofOpen_component_wheelsElement (d : ℕ) :
    ofOpen k (component _ d (wheelsElement k)) = component (degreePart k) d (wheels k) := by
  rw [← map_ofOpenAlgHom_wheelsElement, component_map, ofOpenAlgHom_apply]

/-- **Pseudo-linearity of the logarithm of the wheels element** among all open diagrams: the
operator of a combination `c` of graphs with `l` legs sends the term of degree `d` of `Ω` to its
value on the term of degree `l` times the term of degree `d - l`, and to zero for `d < l`. -/
theorem diffOp_ofSpace_component_wheels {L : Type} [Fintype L] [DecidableEq L] (c : Space k L)
    (d : ℕ) :
    diffOp k (ofSpace k L c) (component (degreePart k) d (wheels k)) =
      if Fintype.card L ≤ d then
        component (degreePart k) (d - Fintype.card L) (wheels k) *
          diffOp k (ofSpace k L c) (component (degreePart k) (Fintype.card L) (wheels k))
      else 0 := by
  have : Fact (∀ s, wheelKinds s = SiteKind.interval ∨ wheelKinds s = SiteKind.asterisk) :=
    ⟨wheelKinds_eq_interval_or_asterisk⟩
  set x := (![1, 2] : Fin 2 → Fin 6) 0
  set y := (![1, 2] : Fin 2 → Fin 6) 1
  have hx := wheelKinds_variable 0
  have hy := wheelKinds_variable 1
  have hxy : x ≠ y := fun h => absurd (injective_wheelVariable h) (by decide)
  have h := TangleSpace.splitGlue_eq_zero_of_mem c hx hy hxy
    (TangleSpace.component_wheelsAt_mul_wheelsAt_sub_mem wheelKinds_variable
      injective_wheelVariable wheelKinds_zero
      (TangleSpace.isWheelMap_whPoly_of_nodup (k := k) (e := 3) (ρ := 4) (t := 5)
        wheelKinds_variable wheelKinds_three wheelKinds_four wheelKinds_five nodup_wheelColours) d)
  rw [map_sub, component_mul, map_sum, sub_eq_zero, TangleSpace.component_doublingSeries,
    TangleSpace.component_wheelsAt, TangleSpace.splitGlue_doubling_colourHom c hx hy hxy,
    ofOpen_component_wheelsElement] at h
  rw [← h]
  have hterm : ∀ p : ℕ × ℕ, TangleSpace.splitGlue c x y hx hy
      (component _ p.1 (TangleSpace.wheelsAt k wheelKinds x hx) *
        component _ p.2 (TangleSpace.wheelsAt k wheelKinds y hy)) =
      if p.2 = Fintype.card L then component (degreePart k) p.1 (wheels k) *
        diffOp k (ofSpace k L c) (component (degreePart k) p.2 (wheels k)) else 0 := fun p => by
    rw [TangleSpace.component_wheelsAt, TangleSpace.component_wheelsAt,
      TangleSpace.splitGlue_colourHom_mul c hx hy hxy _ _
        (component_wheelsElement_mem_legSpan p.2),
      ofOpen_component_wheelsElement, ofOpen_component_wheelsElement]
  rw [Finset.sum_congr rfl fun p _ => hterm p]
  split_ifs with hl
  · rw [Finset.sum_eq_single (d - Fintype.card L, Fintype.card L)]
    · rw [if_pos rfl]
    · intro p hp hne
      refine if_neg fun e => hne (Prod.ext ?_ e)
      have := Finset.mem_antidiagonal.mp hp
      omega
    · exact fun h => absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  · refine Finset.sum_eq_zero fun p hp => if_neg fun e => hl ?_
    have := Finset.mem_antidiagonal.mp hp
    omega

end FullOpenSpace

end Jacobi

end
