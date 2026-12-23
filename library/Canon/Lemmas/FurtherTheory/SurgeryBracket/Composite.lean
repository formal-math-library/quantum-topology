/-
Disjoint Y-graphs in two cobordisms are disjoint Y-graphs in their composite.
-/
import Canon.FiniteTypeFoundations.FiniteType.Filtration
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.OneGraphFamily
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Replace

/-!
# Y-graphs in composites

Y-graphs in an upper and in a lower cobordism lie side by side in the composite, and the surgeries
along them are the composites of the surgeries on the factors.  So the classes of Y-equivalence are
composed, composites of surgery brackets are surgery brackets, and the Y-filtration is
multiplicative.

## Main definitions

* `FurtherTheory.SurgeryBracket.memberComp`: the composition of combinations of members.

## Main results

* `FurtherTheory.SurgeryBracket.exists_composite`: the family in the composite.
* `FurtherTheory.SurgeryBracket.comp_mem_yGraphClass`: composites of members.
* `FurtherTheory.SurgeryBracket.memberComp_mem_yFiltration`: the filtration is multiplicative.
* `FurtherTheory.SurgeryBracket.exists_yGraded_comp`: the composition of the graded pieces.
-/

open Set Metric Clasper FiniteTypeFoundations Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SurgeryBracket

variable {g h f : ℕ} {M : Cobordism g h} {N : Cobordism h f} {P : M.InteriorPiece}
  {Q : N.InteriorPiece} {ι ι' : Type}
  {G : ι → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
  {U : ι → Set P.space.carrier} {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
  {G' : ι' → GraphClasper Q.space.orientation (∅ : Set Q.space.carrier)}
  {U' : ι' → Set Q.space.carrier}
  {κ' : ∀ i, Fin (G' i).numEdges × Bool → ℝ × ℂ → Q.space.carrier}

/-- **Y-graphs in two cobordisms are Y-graphs in their composite**, and surgeries on the factors
are a surgery on the composite. -/
theorem exists_composite (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hG' : ∀ i, (G' i).IsYGraph ∧ (G' i).IsSurgeryTube (U' i) (κ' i))
    (hd' : Pairwise fun i j => Disjoint (U' i) (U' j)) {X : Cobordism g f}
    (hX : Cobordism.IsComposite M N X) :
    ∃ (T : X.InteriorPiece)
      (S : ι ⊕ ι' → GraphClasper T.space.orientation (∅ : Set T.space.carrier))
      (V : ι ⊕ ι' → Set T.space.carrier)
      (θ : ∀ y, Fin (S y).numEdges × Bool → ℝ × ℂ → T.space.carrier),
      (∀ y, (S y).IsYGraph ∧ (S y).IsSurgeryTube (V y) (θ y)) ∧
      Pairwise (fun y z => Disjoint (V y) (V z)) ∧
      ∀ (r : Finset (ι ⊕ ι')) {R : Cobordism g h} {R' : Cobordism h f} {X' : Cobordism g f},
        Cobordism.IsComposite R R' X' →
        M.IsSurgeryAlong P (fun x : (Σ i : r.toLeft, Fin (G i).numEdges × Bool) => κ x.1 x.2) R →
        N.IsSurgeryAlong Q
          (fun x : (Σ i : r.toRight, Fin (G' i).numEdges × Bool) => κ' x.1 x.2) R' →
        X.IsSurgeryAlong T (fun x : (Σ y : r, Fin (S y).numEdges × Bool) => θ x.1 x.2) X' := by
  obtain ⟨i, j, hi, hj, hcov, hm, ht, hbo, hu, hdn⟩ := id hX
  obtain ⟨hiO, hio⟩ := Cobordism.preservesOn_upper hi hcov hm ht
  obtain ⟨hjO, hjo⟩ := Cobordism.preservesOn_lower hj hcov hm hdn
  let A := P.comp hiO hio
  let B := Q.comp hjO hjo
  have hAB : Disjoint (range A.map) (range B.map) := disjoint_left.2 <| by
    rintro _ ⟨a, rfl⟩ ⟨b, e⟩
    obtain ⟨y, ha, -⟩ := (hm _ _).1 e.symm
    exact P.map_notMem_range a ⟨_, ha.symm⟩
  let T := A.sum B hAB
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 Q.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 T.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hint : ∀ x : T.space.carrier, x ∈ (𝓡 3).interior T.space.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]; trivial
  let S : ι ⊕ ι' → GraphClasper T.space.orientation (∅ : Set T.space.carrier) := Sum.elim
    (fun a => (G a).map T.space.orientation ∅ Sum.inl ContMDiff.inl Sum.inl_injective
      (Manifold.Orientation.preserves_inl _ _) (fun _ => hint _) fun _ => Iff.rfl)
    fun b => (G' b).map T.space.orientation ∅ Sum.inr ContMDiff.inr Sum.inr_injective
      (Manifold.Orientation.preserves_inr _ _) (fun _ => hint _) fun _ => Iff.rfl
  let V : ι ⊕ ι' → Set T.space.carrier :=
    Sum.elim (fun a => Sum.inl '' U a) fun b => Sum.inr '' U' b
  let θ : ∀ y, Fin (S y).numEdges × Bool → ℝ × ℂ → T.space.carrier
    | .inl a => fun x => Sum.inl ∘ κ a x
    | .inr b => fun x => Sum.inr ∘ κ' b x
  refine ⟨T, S, V, θ, ?_, ?_, fun r {R R' X'} hX' hR hR' => ?_⟩
  · rintro (a | b)
    · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hG a
      refine ⟨⟨h1, h2, h3, ?_⟩, GraphClasper.IsSurgeryTube.map ContMDiff.inl Sum.inl_injective
        (Manifold.Orientation.preserves_inl _ _) (fun _ => hint _) (fun _ => Iff.rfl) h5⟩
      exact (GraphClasper.carrier_map (G a) (o' := T.space.orientation) (γ' := ∅) ContMDiff.inl
        Sum.inl_injective (Manifold.Orientation.preserves_inl _ _) (fun _ => hint _)
        fun _ => Iff.rfl) ▸ h4.image _ continuous_inl.continuousOn
    · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hG' b
      refine ⟨⟨h1, h2, h3, ?_⟩, GraphClasper.IsSurgeryTube.map ContMDiff.inr Sum.inr_injective
        (Manifold.Orientation.preserves_inr _ _) (fun _ => hint _) (fun _ => Iff.rfl) h5⟩
      exact (GraphClasper.carrier_map (G' b) (o' := T.space.orientation) (γ' := ∅) ContMDiff.inr
        Sum.inr_injective (Manifold.Orientation.preserves_inr _ _) (fun _ => hint _)
        fun _ => Iff.rfl) ▸ h4.image _ continuous_inr.continuousOn
  · rintro (a | b) (a' | b') hne
    · exact (disjoint_image_iff Sum.inl_injective).2 (hd fun e => hne (congrArg _ e))
    · exact disjoint_image_inl_image_inr
    · exact disjoint_image_inl_image_inr.symm
    · exact (disjoint_image_iff Sum.inr_injective).2 (hd' fun e => hne (congrArg _ e))
  have hs := Cobordism.isSurgeryRelBoundary_composite hi hj hcov hm ht hbo hu hdn hX' hR hR'
    (fun x q _ => P.map_notMem_range _) fun y q _ => Q.map_notMem_range _
  let e : (Σ i : r.toLeft, Fin (G i).numEdges × Bool) ⊕
      (Σ i : r.toRight, Fin (G' i).numEdges × Bool) → Σ y : r, Fin (S y).numEdges × Bool :=
    Sum.elim (fun x => ⟨⟨.inl x.1, Finset.mem_toLeft.1 x.1.2⟩, x.2⟩)
      fun x => ⟨⟨.inr x.1, Finset.mem_toRight.1 x.1.2⟩, x.2⟩
  refine (isSurgeryAlong_iff_of_bijective (e := e) ⟨?_, ?_⟩
    (κ' := Sum.elim (fun x => Sum.inl ∘ κ x.1 x.2) fun x => Sum.inr ∘ κ' x.1 x.2) ?_).1 ?_
  · rintro (⟨⟨a, ha⟩, x⟩ | ⟨⟨a, ha⟩, x⟩) (⟨⟨b, hb⟩, y⟩ | ⟨⟨b, hb⟩, y⟩) hxy <;>
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hxy
    · obtain rfl := Sum.inl_injective (Subtype.mk.inj h1)
      exact congrArg Sum.inl (congrArg (Sigma.mk (⟨a, ha⟩ : r.toLeft)) (eq_of_heq h2))
    · exact absurd (Subtype.mk.inj h1) Sum.inl_ne_inr
    · exact absurd (Subtype.mk.inj h1) Sum.inr_ne_inl
    · obtain rfl := Sum.inr_injective (Subtype.mk.inj h1)
      exact congrArg Sum.inr (congrArg (Sigma.mk (⟨a, ha⟩ : r.toRight)) (eq_of_heq h2))
  · rintro ⟨⟨a | b, hy⟩, x⟩
    exacts [⟨.inl ⟨⟨a, Finset.mem_toLeft.2 hy⟩, x⟩, rfl⟩,
      ⟨.inr ⟨⟨b, Finset.mem_toRight.2 hy⟩, x⟩, rfl⟩]
  · rintro (x | x) <;> rfl
  · show IsSurgeryRelBoundary _ _ _
    convert hs using 2 with x
    rcases x with x | x <;> rfl

/-- Any cobordism has an interior piece. -/
theorem nonempty_interiorPiece (M : Cobordism g f) : Nonempty M.InteriorPiece := by
  obtain ⟨j, hj, hor⟩ := M.exists_box
  exact ⟨{ space := { carrier := openBox, orientation := boxOrientation }
           map := j
           isOrientedPiece := ⟨hj, hor⟩ }⟩

/-- Surgery along a family with one member is surgery along this Y-graph. -/
theorem isYGraphSurgery_of_unique {M R : Cobordism g f} {P : M.InteriorPiece} {ι : Type}
    [Fintype ι] [Unique ι] {G : ι → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : ι → Set P.space.carrier} {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hR : M.IsSurgeryAlong P (fun x : (Σ i : (Finset.univ : Finset ι), Fin (G i).numEdges × Bool) =>
      κ x.1 x.2) R) : M.IsYGraphSurgery R := by
  refine ⟨P, G default, (hG default).1, U default, κ default, (hG default).2,
    (isSurgeryAlong_iff_of_bijective (e := fun x => (⟨⟨default, Finset.mem_univ _⟩, x⟩ :
      Σ i : (Finset.univ : Finset ι), Fin (G i).numEdges × Bool)) ⟨fun x y e => ?_, ?_⟩
      fun _ => rfl).2 hR⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.1 e).2
  · rintro ⟨⟨i, hi⟩, x⟩
    obtain rfl := Unique.eq_default i
    exact ⟨x, rfl⟩

/-- A surgery along a Y-graph in the upper factor is one on the composite. -/
theorem isYGraphSurgery_comp_left {M M' : Cobordism g h} {N : Cobordism h f}
    (hs : M.IsYGraphSurgery M') {X X' : Cobordism g f} (hX : Cobordism.IsComposite M N X)
    (hX' : Cobordism.IsComposite M' N X') : X.IsYGraphSurgery X' := by
  obtain ⟨P, G, U, κ, hG, hU, hR⟩ := hs.exists_family
  obtain ⟨Q⟩ := nonempty_interiorPiece N
  obtain ⟨T, S, V, θ, hS, -, hall⟩ := exists_composite (Q := Q) (ι' := PEmpty)
    (G' := fun i => i.elim) (U' := fun i => i.elim) (κ' := fun i => i.elim) hG hU (fun i => i.elim)
    (fun i => i.elim) hX
  have : Unique (Fin 1 ⊕ PEmpty.{1}) := (Equiv.sumEmpty (Fin 1) PEmpty).unique
  refine isYGraphSurgery_of_unique hS (hall Finset.univ hX' ?_ ?_)
  · have h := hR (Finset.univ : Finset (Fin 1 ⊕ PEmpty)).toLeft
    rwa [if_neg (Finset.nonempty_iff_ne_empty.1 ⟨0, by simp⟩)] at h
  · exact isSurgeryRelBoundary_self_of_isEmpty _ _

/-- A surgery along a Y-graph in the lower factor is one on the composite. -/
theorem isYGraphSurgery_comp_right {M : Cobordism g h} {N N' : Cobordism h f}
    (hs : N.IsYGraphSurgery N') {X X' : Cobordism g f} (hX : Cobordism.IsComposite M N X)
    (hX' : Cobordism.IsComposite M N' X') : X.IsYGraphSurgery X' := by
  obtain ⟨Q, G, U, κ, hG, hU, hR⟩ := hs.exists_family
  obtain ⟨P⟩ := nonempty_interiorPiece M
  obtain ⟨T, S, V, θ, hS, -, hall⟩ := exists_composite (P := P) (ι := PEmpty) (G := fun i => i.elim)
    (U := fun i => i.elim) (κ := fun i => i.elim) (fun i => i.elim) (fun i => i.elim) hG hU hX
  have : Unique (PEmpty.{1} ⊕ Fin 1) := (Equiv.emptySum PEmpty (Fin 1)).unique
  refine isYGraphSurgery_of_unique hS (hall Finset.univ hX' ?_ ?_)
  · exact isSurgeryRelBoundary_self_of_isEmpty _ _
  · have h := hR (Finset.univ : Finset (PEmpty ⊕ Fin 1)).toRight
    rwa [if_neg (Finset.nonempty_iff_ne_empty.1 ⟨0, by simp⟩)] at h

/-- A map which carries steps to steps carries equivalent elements to equivalent elements. -/
theorem eqvGen_map {A B : Type*} {r : A → A → Prop} {s : B → B → Prop} {F : A → B}
    (hF : ∀ a b, r a b → s (F a) (F b)) {a b : A} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen s (F a) (F b) := by
  induction hab with
  | rel a b hab => exact .rel _ _ (hF a b hab)
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Composites of members** of two Y-equivalence classes are members of the class of the
composite. -/
theorem comp_mem_yGraphClass {M₀ c : LagrangianClass g h} {N₀ d : LagrangianClass h f}
    (hc : c ∈ yGraphClass M₀) (hd : d ∈ yGraphClass N₀) :
    LagrangianClass.comp c d ∈ yGraphClass (LagrangianClass.comp M₀ N₀) := by
  refine .trans _ (CobordismClass.comp c.1 N₀.1) _
    (eqvGen_map (F := fun a => CobordismClass.comp a N₀.1) ?_ hc)
    (eqvGen_map (F := fun b => CobordismClass.comp c.1 b) ?_ hd)
  · rintro _ _ ⟨A, B, rfl, rfl, hs⟩
    obtain ⟨N, hN⟩ := N₀.1.exists_rep
    obtain ⟨X, hX⟩ := Cobordism.exists_isComposite A N
    obtain ⟨X', hX'⟩ := Cobordism.exists_isComposite B N
    exact ⟨X, X', hN ▸ (CobordismClass.comp_mk hX).symm, hN ▸ (CobordismClass.comp_mk hX').symm,
      isYGraphSurgery_comp_left hs hX hX'⟩
  · rintro _ _ ⟨A, B, rfl, rfl, hs⟩
    obtain ⟨M, hM⟩ := c.1.exists_rep
    obtain ⟨X, hX⟩ := Cobordism.exists_isComposite M A
    obtain ⟨X', hX'⟩ := Cobordism.exists_isComposite M B
    exact ⟨X, X', hM ▸ (CobordismClass.comp_mk hX).symm, hM ▸ (CobordismClass.comp_mk hX').symm,
      isYGraphSurgery_comp_right hs hX hX'⟩

/-- Every step of the filtration is spanned by surgery brackets. -/
theorem yFiltration_eq_span (M₀ : LagrangianClass g f) (k : ℕ) :
    yFiltration M₀ k = Submodule.span ℚ (surgeryBrackets M₀ k) := by
  cases k with
  | succ k => rfl
  | zero =>
    refine (eq_top_iff.2 fun x _ => ?_).symm
    rw [← Finsupp.sum_single x]
    refine Submodule.finsuppSum_mem _ _ _ _ fun c _ => ?_
    rw [← mul_one (x c), ← smul_eq_mul, ← Finsupp.smul_single]
    obtain ⟨M, hM⟩ := c.1.1.exists_rep
    obtain ⟨P⟩ := nonempty_interiorPiece M
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, M, hM, P, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun _ => M, fun _ => c, fun i => i.elim0,
      fun i => i.elim0, fun _ => ⟨hM, isSurgeryRelBoundary_self_of_isEmpty _ _⟩, ?_⟩)
    simp [Finset.univ_unique, Finset.eq_empty_of_isEmpty]

/-- The composition of members, extended bilinearly, with values in the class of `K₀`, to which the
composites belong. -/
def memberComp {M₀ : LagrangianClass g h} {N₀ : LagrangianClass h f} {K₀ : LagrangianClass g f}
    (hK : LagrangianClass.comp M₀ N₀ ∈ yGraphClass K₀) :
    (yGraphClass M₀ →₀ ℚ) →ₗ[ℚ] (yGraphClass N₀ →₀ ℚ) →ₗ[ℚ] yGraphClass K₀ →₀ ℚ :=
  Finsupp.linearCombination ℚ fun c => Finsupp.linearCombination ℚ fun d =>
    Finsupp.single ⟨LagrangianClass.comp c.1 d.1, .trans _ _ _ hK (comp_mem_yGraphClass c.2 d.2)⟩ 1

variable {M₀ : LagrangianClass g h} {N₀ : LagrangianClass h f} {K₀ : LagrangianClass g f}
  (hK : LagrangianClass.comp M₀ N₀ ∈ yGraphClass K₀)

/-- **Composites of surgery brackets are surgery brackets.** -/
theorem memberComp_mem_surgeryBrackets {k l : ℕ} {x : yGraphClass M₀ →₀ ℚ}
    (hx : x ∈ surgeryBrackets M₀ k) {y : yGraphClass N₀ →₀ ℚ} (hy : y ∈ surgeryBrackets N₀ l) :
    memberComp hK x y ∈ surgeryBrackets K₀ (k + l) := by
  obtain ⟨c, M, hM, P, G, U, κ, R, W, hG, hU, hR, rfl⟩ := hx
  obtain ⟨d, N, hN, Q, G', U', κ', R', W', hG', hU', hR', rfl⟩ := hy
  obtain ⟨X, hX⟩ := Cobordism.exists_isComposite M N
  obtain ⟨T, S, V, θ, hS, hV, hall⟩ := exists_composite hG hU hG' hU' hX
  let e : Fin (k + l) ≃ Fin k ⊕ Fin l := finSumFinEquiv.symm
  let L : Finset (Fin (k + l)) → Finset (Fin k) := fun p => (p.map e.toEmbedding).toLeft
  let L' : Finset (Fin (k + l)) → Finset (Fin l) := fun p => (p.map e.toEmbedding).toRight
  choose Y hY using fun p => Cobordism.exists_isComposite (R (L p)) (R' (L' p))
  refine ⟨⟨_, .trans _ _ _ hK (comp_mem_yGraphClass c.2 d.2)⟩, X, ?_, T, fun j => S (e j),
    fun j => V (e j), fun j => θ (e j), Y,
    fun p => ⟨_, .trans _ _ _ hK (comp_mem_yGraphClass (W (L p)).2 (W' (L' p)).2)⟩,
    fun j => hS (e j), fun i j hij => hV (e.injective.ne hij), fun p => ⟨?_, ?_⟩, ?_⟩
  · show _ = CobordismClass.comp c.1.1 d.1.1
    rw [← hM, ← hN]
    exact (CobordismClass.comp_mk hX).symm
  · show _ = CobordismClass.comp (W (L p)).1.1 (W' (L' p)).1.1
    rw [← (hR _).1, ← (hR' _).1]
    exact (CobordismClass.comp_mk (hY p)).symm
  · exact (isSurgeryAlong_map_iff e θ p).2 (hall _ (hY p) (hR _).2 (hR' _).2)
  · rw [← (e.finsetCongr.trans Finset.sumEquiv.toEquiv).symm.sum_comp, Fintype.sum_prod_type]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    set r := (e.finsetCongr.trans Finset.sumEquiv.toEquiv).symm (p, q)
    have hr : r.map e.toEmbedding = p.disjSum q := e.finsetCongr.apply_symm_apply (p.disjSum q)
    have hc : r.card = q.card + p.card := by
      rw [← Finset.card_map e.toEmbedding, hr, Finset.card_disjSum, add_comm]
    have hp : L r = p := (congrArg Finset.toLeft hr).trans Finset.toLeft_disjSum
    have hq : L' r = q := (congrArg Finset.toRight hr).trans Finset.toRight_disjSum
    simp only [hp, hq, hc, pow_add, mul_smul, memberComp, Finsupp.linearCombination_single,
      one_smul]

/-- **The filtration is multiplicative** under composition. -/
theorem memberComp_mem_yFiltration {k l : ℕ} {x : yGraphClass M₀ →₀ ℚ} (hx : x ∈ yFiltration M₀ k)
    {y : yGraphClass N₀ →₀ ℚ} (hy : y ∈ yFiltration N₀ l) :
    memberComp hK x y ∈ yFiltration K₀ (k + l) := by
  have h := Submodule.apply_mem_map₂ (memberComp hK) hx hy
  rw [yFiltration_eq_span, yFiltration_eq_span, Submodule.map₂_span_span] at h
  rw [yFiltration_eq_span]
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact memberComp_mem_surgeryBrackets hK ha hb

/-- **The composition of the graded pieces.** -/
theorem exists_yGraded_comp (i j : ℕ) :
    ∃ μ : YGraded M₀ i →ₗ[ℚ] YGraded N₀ j →ₗ[ℚ] YGraded K₀ (i + j),
      ∀ (x : yFiltration M₀ i) (y : yFiltration N₀ j),
        μ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
          Submodule.Quotient.mk ⟨memberComp hK x.1 y.1, memberComp_mem_yFiltration hK x.2 y.2⟩ := by
  let β : yFiltration M₀ i →ₗ[ℚ] yFiltration N₀ j →ₗ[ℚ] YGraded K₀ (i + j) :=
    LinearMap.mk₂ ℚ (fun x y => Submodule.Quotient.mk
        ⟨memberComp hK x.1 y.1, memberComp_mem_yFiltration hK x.2 y.2⟩)
      (fun x x' y => congrArg _ (Subtype.ext (LinearMap.map_add₂ (memberComp hK) x.1 x'.1 y.1)))
      (fun r x y => congrArg _ (Subtype.ext (LinearMap.map_smul₂ (memberComp hK) r x.1 y.1)))
      (fun x y y' => congrArg _ (Subtype.ext (map_add (memberComp hK x.1) y.1 y'.1)))
      fun r x y => congrArg _ (Subtype.ext (map_smul (memberComp hK x.1) r y.1))
  have hβ : ∀ x y, x.1 ∈ yFiltration M₀ (i + 1) ∨ y.1 ∈ yFiltration N₀ (j + 1) → β x y = 0 := by
    intro x y h
    refine (Submodule.Quotient.mk_eq_zero _).2 (h.elim (fun hx => ?_) fun hy => ?_)
    · exact add_right_comm i 1 j ▸ memberComp_mem_yFiltration hK hx y.2
    · exact memberComp_mem_yFiltration hK x.2 hy
  let γ := ((yFiltration M₀ (i + 1)).submoduleOf (yFiltration M₀ i)).liftQ β
    fun x hx => LinearMap.ext fun y => hβ x y (.inl hx)
  exact ⟨(((yFiltration N₀ (j + 1)).submoduleOf (yFiltration N₀ j)).liftQ γ.flip
    fun y hy => LinearMap.ext fun q => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact hβ x y (.inr hy)).flip, fun x y => rfl⟩

end FurtherTheory.SurgeryBracket

end
