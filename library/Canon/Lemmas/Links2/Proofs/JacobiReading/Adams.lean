/-
The Adams operations on the Jacobi diagrams on a circle in the two parts of the library.
-/
import Canon.Lemmas.SharedLemmasB.JacobiReading.TangleSpaces
import Canon.Lemmas.Jacobi.SupportConnSumLaws
import Canon.Lemmas.Links2.Proofs.JacobiReading.Reversal
import Canon.Published2.Adams

/-!
# The Adams operations

The proofs define the Adams operation `ψ^q` on linear combinations of Jacobi diagrams whose points
on the circle have numbers: a lift to the covering of the circle moves the points.  The official
operation acts on the space of Jacobi diagrams on a circle.  The first one induces the second one.

## Main result

* `Published2.Links.JacobiReading.mk_adamsOperation`: the two operations agree.
-/

noncomputable section

open Function Jacobi SharedLemmasB.JacobiReading
open JacobiDiagram (HalfEdge IsDiagramMap transportDiagram)
open Published2.ChordCabling (sheetWord sheetWord_map_mk)

namespace Published2.Links.JacobiReading

variable {V L : Type}

/-- The half-edges of a diagram on the circle, for given numbers of the trivalent vertices and of
the points on the circle. -/
def halfEdge (n : V → ℕ) (t : L → ℕ) : Jacobi.HalfEdge V L → HalfEdge circle Empty :=
  Sum.elim (fun p => .inner (n p.1) p.2) fun a => .foot loop (t a)

/-- The diagram `D` has the graph `G` and the legs `l` in this order, if its trivalent vertices have
the numbers `n` and its points on the circle the numbers `t`. -/
structure IsNumbered (D : JacobiDiagram circle Empty) (G : Diagram V L) (l : List L) (n : V → ℕ)
    (t : L → ℕ) : Prop where
  injective : Injective n
  mem : ∀ a, a ∈ l
  pairwise : (l.map t).Pairwise (· < ·)
  mem_ends : ∀ e, e ∈ D.ends ↔ ∃ h, halfEdge n t h = e
  pair : ∀ h, D.pair (halfEdge n t h) = halfEdge n t (G.pair h)

variable {D : JacobiDiagram circle Empty} {G : Diagram V L} {l : List L} {n : V → ℕ} {t : L → ℕ}

/-- Numbers that increase along a list of everything are different. -/
theorem injective_of_pairwise (hl : ∀ a, a ∈ l) (h : (l.map t).Pairwise (· < ·)) : Injective t :=
  fun a b hab => List.inj_on_of_nodup_map (h.imp ne_of_lt) (hl a) (hl b) hab

theorem halfEdge_injective (hn : Injective n) (ht : Injective t) : Injective (halfEdge n t) := by
  rintro (⟨v, i⟩ | a) (⟨w, j⟩ | b) h
  · obtain ⟨h1, h2⟩ := HalfEdge.inner.inj h
    exact congrArg Sum.inl (Prod.ext (hn h1) h2)
  · cases h
  · cases h
  · exact congrArg Sum.inr (ht (HalfEdge.foot.inj h).2)

/-- The official diagram on the circle, as a diagram on the skeleton. -/
abbrev onSkeleton (T : TangleDiagram Unit) : ListedDiagram (Site circle Empty) :=
  (T.embedSites (isPartialInv circleSite)).toSupport.based Empty

/-- A numbered diagram is a reading. -/
theorem IsNumbered.reads {T : TangleDiagram Unit} {n : T.V → ℕ} {t : T.L → ℕ}
    (h : IsNumbered D T.graph (T.legs ()) n t) : Reads D (onSkeleton T) := by
  refine ⟨halfEdge n t, IsStraight.isPlacement ⟨halfEdge_injective h.injective
    (injective_of_pairwise h.mem h.pairwise), fun v => ⟨n v, fun i => rfl⟩, fun s => ?_⟩,
    h.mem_ends, h.pair⟩
  obtain rfl := site_eq s
  exact ⟨t, fun a _ => rfl, h.pairwise⟩

/-- Every diagram on the circle in which each component has a point on the circle is numbered. -/
theorem exists_isNumbered (hD : D.IsBoundaryConnected) :
    ∃ (T : TangleDiagram Unit) (n : T.V → ℕ) (t : T.L → ℕ),
      IsNumbered D T.graph (T.legs ()) n t := by
  obtain ⟨E, f, hf, h⟩ := exists_isReading D
  have hE := (isBoundaryConnected_iff ⟨f, hf.isPlacement, h⟩).1 hD
  have hl : ∀ a, a ∈ E.legs (.inl loop) := fun a => by
    obtain ⟨s, ha⟩ := E.legs_cover a
    obtain rfl := site_eq s
    exact ha
  choose n hn using hf.vertex
  obtain ⟨t, ht, hp⟩ := hf.leg (.inl loop)
  have e : halfEdge n t = f := by
    funext x
    rcases x with ⟨v, i⟩ | a
    · exact (hn v i).symm
    · exact (ht a (hl a)).symm
  refine ⟨⟨E.V, E.L, E.graph, fun _ => E.legs (.inl loop), fun _ => E.legs_nodup _,
    fun _ _ h => (h rfl).elim, fun a => ⟨(), hl a⟩, hE⟩, n, t, fun v w hvw => ?_, hl, hp, ?_, ?_⟩
  · have := hf.injective ((hn v 0).trans ((congrArg (HalfEdge.inner · 0) hvw).trans (hn w 0).symm))
    exact congrArg Prod.fst (Sum.inl.inj this)
  · rw [e]
    exact h.mem_ends
  · rw [e]
    exact h.pair

variable (R : Type*) [CommRing R]

/-- Moving the points on the circle gives a numbered diagram with the new numbers. -/
theorem IsNumbered.exists_transport (h : IsNumbered D G l n t)
    {g : HalfEdge circle Empty → HalfEdge circle Empty} {l' : List L} {t' : L → ℕ}
    (hl' : ∀ a, a ∈ l') (ht' : (l'.map t').Pairwise (· < ·))
    (hv : ∀ v k, g (.inner v k) = .inner v k)
    (hg : ∀ a, g (.foot loop (t a)) = .foot loop (t' a)) :
    ∃ D', JacobiDiagram.transport R g D = .single D' 1 ∧ IsNumbered D' G l' n t' := by
  have e : ∀ x, g (halfEdge n t x) = halfEdge n t' x := by
    rintro (⟨v, i⟩ | a)
    · exact hv _ _
    · exact hg a
  have hmem : ∀ x, halfEdge n t x ∈ D.ends := fun x => (h.mem_ends _).2 ⟨x, rfl⟩
  have hD : IsDiagramMap g D := by
    refine ⟨fun x hx y hy hxy => ?_, fun v => ⟨v, 0, fun k => by rw [hv, add_zero]⟩,
      fun x hx hx' => ?_⟩
    · obtain ⟨x, rfl⟩ := (h.mem_ends _).1 hx
      obtain ⟨y, rfl⟩ := (h.mem_ends _).1 hy
      rw [e, e] at hxy
      rw [halfEdge_injective h.injective (injective_of_pairwise hl' ht') hxy]
    · obtain ⟨x, rfl⟩ := (h.mem_ends _).1 hx
      rw [e]
      rcases x with ⟨v, i⟩ | a
      · cases hx'
      · rfl
  refine ⟨_, JacobiDiagram.transport_eq_single R g D hD, h.injective, hl', ht', fun x => ?_,
    fun x => ?_⟩
  · rw [JacobiDiagram.transportDiagram_ends, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨y, rfl⟩ := (h.mem_ends _).1 hy
      exact ⟨y, (e y).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, hmem y, e y⟩
  · rw [← e, JacobiDiagram.transportDiagram_pair _ (hmem x), h.pair, e]

/-- On a covering of the circle the points are met in the order of their numbers. -/
theorem pairwise_sheetWord {N p : ℕ} (h : (l.map t).Pairwise (· < ·)) (hN : ∀ a, t a < N)
    (s : L → Fin p) :
    ((sheetWord (l.map fun a => (a, s a))).map fun a => s a * N + t a).Pairwise (· < ·) := by
  rw [sheetWord_map_mk, List.pairwise_map, List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, List.pairwise_lt_range.imp fun {i j} hij a ha b hb => ?_⟩
  · refine ((List.pairwise_map.1 h).filter _).imp_of_mem fun {a b} ha hb hab => ?_
    have ha := (List.mem_filter.1 ha).2
    have hb := (List.mem_filter.1 hb).2
    simp only [decide_eq_true_eq] at ha hb
    rw [ha, hb]
    exact Nat.add_lt_add_left hab _
  · have ha := (List.mem_filter.1 ha).2
    have hb := (List.mem_filter.1 hb).2
    simp only [decide_eq_true_eq] at ha hb
    rw [ha, hb]
    have := hN a
    nlinarith

/-- The sum of the lifts to a connected covering of the circle. -/
theorem IsNumbered.map_pullback [Fintype L] [DecidableEq L] (h : IsNumbered D G l n t)
    {φ : SkeletonCover circle circle} (hφ : φ.base loop = loop) {p : ℕ} (hp : φ.sheets loop = p)
    {M : Type*} [AddCommGroup M] [Module R M] (Ψ : (JacobiDiagram circle Empty →₀ R) →ₗ[R] M)
    {c : (L → Fin p) → M}
    (hc : ∀ s D', IsNumbered D' G (sheetWord (l.map fun a => (a, s a))) n
      (fun a => s a * D.indexBound + t a) → Ψ (.single D' 1) = c s) :
    Ψ (φ.pullback R (.single D 1)) = ∑ s, c s := by
  classical
  subst hp
  have hmem : ∀ a, HalfEdge.foot loop (t a) ∈ D.ends.filter fun e => ∃ j t, e = .foot j t :=
    fun a => Finset.mem_filter.2 ⟨(h.mem_ends _).2 ⟨.inr a, rfl⟩, _, _, rfl⟩
  rw [SkeletonCover.pullback, Finsupp.linearCombination_single, one_smul, map_sum]
  let _ : DecidableEq Empty := fun a b => Classical.propDecidable (a = b)
  have ht := injective_of_pairwise h.mem h.pairwise
  have hj : ∀ j : Fin circle.circles ⊕ Fin circle.arcs, j = loop := fun j =>
    Sum.inl_injective (site_eq (.inl j))
  have hF : ∀ e ∈ D.ends.filter (fun e => ∃ j t, e = .foot j t), ∃ a, e = .foot loop (t a) := by
    intro e he
    obtain ⟨he, j, x, rfl⟩ := Finset.mem_filter.1 he
    obtain ⟨⟨v, i⟩ | a, ha⟩ := (h.mem_ends _).1 he
    · cases ha
    · exact ⟨a, ha.symm⟩
  refine Finset.sum_bij' (fun f hf a => ⟨(f _ (hmem a)).2, ?_⟩) (fun s _ e _ => match e with
    | .foot _ x => (loop, extend t (fun a => (s a : ℕ)) 0 x)
    | _ => (loop, 0)) ?_ (fun s _ => Finset.mem_pi.2 fun e he => ?_) (fun f hf => ?_)
    (fun s _ => funext fun a => Fin.ext (ht.extend_apply (fun a => (s a : ℕ)) 0 a)) fun f hf => ?_
  · have := (Finset.mem_filter.1 (Finset.mem_pi.1 hf _ (hmem a))).2.2
    rwa [hj (f _ _).1] at this
  · exact fun _ _ => Finset.mem_univ _
  · obtain ⟨a, rfl⟩ := hF e he
    have hs : extend t (fun a => (s a : ℕ)) 0 (t a) < φ.sheets loop := by
      rw [ht.extend_apply]
      exact (s a).2
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
      (hs.trans_le (Finset.le_sup (Finset.mem_univ loop)))⟩, hφ, hs⟩
  · funext e he
    obtain ⟨a, rfl⟩ := hF e he
    exact Prod.ext (hj _).symm (ht.extend_apply (fun a => (f _ (hmem a)).2) 0 a)
  · refine (?_ : ∃ D', _ ∧ IsNumbered D' G (sheetWord (l.map fun a => (a, _))) n
      (fun a => _ * D.indexBound + t a)).elim fun D' hD' =>
        (congrArg Ψ hD'.1).trans (hc _ D' hD'.2)
    refine h.exists_transport R (fun a => ?_) (pairwise_sheetWord h.pairwise (fun a =>
      lt_indexBound ((h.mem_ends _).2 ⟨.inr a, rfl⟩)) _) (fun _ _ => rfl) fun a => ?_
    · refine (ChordCabling.perm_sheetWord _).mem_iff.2 ?_
      rw [List.map_map]
      exact List.mem_map.2 ⟨a, h.mem a, rfl⟩
    · refine (dif_pos (hmem a)).trans ?_
      exact congrArg (HalfEdge.foot · _) (hj _)

/-- The number of the points on the circle. -/
theorem IsNumbered.card_filter [Fintype L] (h : IsNumbered D G l n t) :
    (D.ends.filter fun e => e.isInner = false).card = Fintype.card L := by
  classical
  have ht := injective_of_pairwise h.mem h.pairwise
  refine (congrArg Finset.card (Finset.ext fun e => ?_)).trans
    (Finset.card_image_of_injective Finset.univ (f := fun a => HalfEdge.foot loop (t a))
      fun a b hab => ht (HalfEdge.foot.inj hab).2)
  rw [Finset.mem_filter, h.mem_ends, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨v, i⟩ | a, rfl⟩, he⟩
    · cases he
    · exact ⟨a, Finset.mem_univ _, rfl⟩
  · rintro ⟨a, -, rfl⟩
    exact ⟨⟨.inr a, rfl⟩, rfl⟩

/-- The class of a diagram in the official space is the class of its readings. -/
theorem inclusion_closedEquiv_of {T : TangleDiagram Unit} (h : Reads D (onSkeleton T)) :
    inclusion circle R (closedEquiv R (TangleSpace.of R _ T)) =
      Submodule.Quotient.mk (.single D 1) := by
  rw [closedEquiv_of R (D := ⟨D, Reads.isBoundaryConnected h⟩) h]
  refine (Submodule.mapQ_apply _ _ _ _).trans ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The connected covering has the given number of sheets. -/
theorem sheets_connected {p : ℕ} (hp : 0 < p) :
    (SkeletonCover.connected circle ⟨0, Nat.one_pos⟩ p hp).sheets loop = p := by
  simp [SkeletonCover.connected]

variable {T : TangleDiagram Unit} {n : T.V → ℕ} {t : T.L → ℕ}

/-- The class of a numbered diagram whose legs have the order of a lifting. -/
theorem IsNumbered.mk_eq_lift {q : ℤ} {s : T.L → Fin q.natAbs}
    (h : IsNumbered D T.graph (Adams.liftedLegs T q s) n t) :
    (Submodule.Quotient.mk (.single D 1) : JacobiSpace R circle Empty) =
      inclusion circle R (closedEquiv R (TangleSpace.of R _ (Adams.lift T q s))) :=
  (inclusion_closedEquiv_of R (IsNumbered.reads (T := Adams.lift T q s) h)).symm

/-- The operation of the proofs on a numbered diagram, in terms of the official one. -/
theorem IsNumbered.mk_adamsOperation (h : IsNumbered D T.graph (T.legs ()) n t) (q : ℤ) :
    (Submodule.Quotient.mk (JacobiDiagram.adamsOperation R q (.single D 1)) :
      JacobiSpace R circle Empty) =
      inclusion circle R (closedEquiv R (Adams.operation R q (TangleSpace.of R _ T))) := by
  have hq : Adams.operation R q (TangleSpace.of R _ T) = _ := TangleSpace.lift_of _ _ _ _ _ _ T
  rw [hq, map_smul, map_smul, map_sum, map_sum]
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have hs : ((q.sign : ℤ) : R) ^ Fintype.card T.V = (-1) ^ Fintype.card T.L := by
      rw [Int.sign_eq_neg_one_of_neg hq, Int.cast_neg, Int.cast_one]
      exact neg_one_pow_congr (Nat.even_add.1 T.toSupport.even_card_add_card)
    rw [JacobiDiagram.adamsOperation, dif_neg hq.ne, if_neg hq.not_gt, LinearMap.comp_apply,
      hs, Finset.smul_sum]
    refine h.map_pullback R rfl (sheets_connected _) (Submodule.mkQ (Submodule.span R
      {r | JacobiDiagram.Relator R true r}) ∘ₗ Finsupp.linearCombination R
        (JacobiDiagram.reverseLoop R)) fun s D' h' => ?_
    obtain ⟨D'', hD, h''⟩ := h'.exists_transport R (g := flip D'.indexBound)
      (l' := Adams.liftedLegs T q s) (fun a => (Adams.perm_liftedLegs T q s).mem_iff.2 (h.mem a))
      (by
        rw [Adams.liftedLegs, if_pos hq]
        exact pairwise_reverse h'.pairwise fun a _ =>
          lt_indexBound ((h'.mem_ends _).2 ⟨.inr a, rfl⟩))
      (fun _ _ => rfl) fun _ => rfl
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      ← IsNumbered.mk_eq_lift R h'', ← h'.card_filter]
    exact congrArg (fun y => Submodule.Quotient.mk ((-1 : R) ^ _ • y)) hD
  · rw [JacobiDiagram.adamsOperation, dif_pos rfl, LinearMap.comp_apply, Finsupp.lapply_apply]
    rcases isEmpty_or_nonempty T.L with hL | ⟨⟨a⟩⟩
    · have hV : IsEmpty T.V := ⟨fun v => hL.elim (T.linked_leg v).choose⟩
      have hD : D.ends = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        obtain ⟨⟨v, -⟩ | a, -⟩ := (h.mem_ends e).1 he
        exacts [hV.elim v, hL.elim a]
      obtain rfl : D = .empty circle Empty := JacobiDiagram.eq_of_ends_eq_of_pair_eq hD
        fun e he => absurd (hD ▸ he) (Finset.notMem_empty e)
      rw [Finsupp.single_eq_same, Fintype.card_eq_zero, pow_zero, one_smul, Fintype.sum_unique]
      refine IsNumbered.mk_eq_lift R (n := n) (t := t) ?_
      have hl : ∀ l : List T.L, l = [] := fun l => List.eq_nil_iff_forall_not_mem.2 hL.elim
      rwa [hl (Adams.liftedLegs _ _ _), ← hl (T.legs ())]
    · have : IsEmpty (T.L → Fin (0 : ℤ).natAbs) := ⟨fun s => (s a).elim0⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, Finsupp.single_eq_of_ne]
      · exact (congrArg Submodule.Quotient.mk (Finsupp.single_zero _)).trans
          (Submodule.Quotient.mk_zero _)
      · rintro rfl
        exact Finset.notMem_empty _ ((h.mem_ends _).2 ⟨.inr a, rfl⟩)
  · rw [JacobiDiagram.adamsOperation, dif_neg hq.ne', if_pos hq, LinearMap.id_comp,
      Int.sign_eq_one_of_pos hq, Int.cast_one, one_pow, one_smul]
    refine h.map_pullback R rfl (sheets_connected _) (Submodule.mkQ (Submodule.span R
      {r | JacobiDiagram.Relator R true r})) fun s D' h' => ?_
    refine IsNumbered.mk_eq_lift R (n := n) (t := fun a => s a * D.indexBound + t a) ?_
    rwa [Adams.liftedLegs, if_neg hq.not_gt]

/-- **The Adams operations agree.**  Let `x` be a linear combination of Jacobi diagrams on a circle
in which every component has a point on the circle.  The operation `ψ^q` of the proofs sends `x` to
a representative of the official `ψ^q` of the class of `x`. -/
theorem mk_adamsOperation (q : ℤ) (x : NamedChineseCharacterDiagram →₀ R) :
    (Submodule.Quotient.mk (JacobiDiagram.adamsOperation R q (x.mapDomain Subtype.val)) :
      JacobiSpace R circle Empty) =
      inclusion circle R (closedEquiv R
        (Adams.operation R q ((closedEquiv R).symm (Submodule.Quotient.mk x)))) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapDomain_add, map_add, Submodule.Quotient.mk_add, hx, hy,
      Submodule.Quotient.mk_add, map_add, map_add, map_add, map_add]
  | single D c =>
    obtain ⟨T, n, t, h⟩ := exists_isNumbered D.2
    have hT := closedEquiv_of R (D := D) h.reads
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_single, map_smul, Submodule.Quotient.mk_smul, h.mk_adamsOperation R q,
      Submodule.Quotient.mk_smul, ← hT, map_smul, LinearEquiv.symm_apply_apply, map_smul, map_smul,
      map_smul]

end Published2.Links.JacobiReading
