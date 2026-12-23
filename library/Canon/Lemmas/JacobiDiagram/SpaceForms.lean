import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

/-!
# Two linear forms on the space of Jacobi diagrams

* The signed tripod form.  On Jacobi diagrams without skeleton whose legs are coloured by
  `Fin 3`, the diagrams with exactly one trivalent vertex whose three edges end on legs of the
  three different colours carry a sign: the sign of the cyclic order in which the colours
  `0, 1, 2` sit at the vertex.  This sign is constant on isomorphism classes, changes under the
  antisymmetry relation and vanishes on every diagram of an IHX triple, so it is a linear form
  on `JacobiSpace R (.twist 0) (Fin 3)`.  It shows that the tripod with three differently
  coloured legs is not zero there and differs from its mirror image when `2 ≠ 0`.
* The strut forms.  On any skeleton, the indicator of the diagrams without trivalent vertices
  and with exactly `m` univalent ends is constant on isomorphism classes, vanishes on all
  diagrams of an AS or IHX relation and on the first diagram of an STU relation, and takes the
  same value on the other two.  It is a linear form on `JacobiSpace R X Y` that separates the
  diagrams without trivalent vertices by their number of ends.
-/

open JacobiDiagram JacobiDiagram.HalfEdge

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- The colour of a leg half-edge, `none` on the other half-edges. -/
def HalfEdge.colour? : HalfEdge X Y → Option Y
  | .leg y _ => some y
  | _ => none

/-- The sign of the cyclic order of three colours: `1` on the rotations of `(0, 1, 2)`, `-1` on
the rotations of `(0, 2, 1)` and `0` on every other triple. -/
def cyclicSign : Option (Fin 3) → Option (Fin 3) → Option (Fin 3) → ℤ
  | some 0, some 1, some 2 => 1
  | some 1, some 2, some 0 => 1
  | some 2, some 0, some 1 => 1
  | some 0, some 2, some 1 => -1
  | some 2, some 1, some 0 => -1
  | some 1, some 0, some 2 => -1
  | _, _, _ => 0

/-- The cyclic sign of three colours does not change when the three colours are rotated. -/
theorem cyclicSign_rotate : ∀ a b c, cyclicSign c a b = cyclicSign a b c := by decide

/-- The cyclic sign of three colours changes its sign when the last two colours are exchanged. -/
theorem cyclicSign_swap : ∀ a b c, cyclicSign a c b = -cyclicSign a b c := by decide

/-- The values of a transposition, for any decision procedure of equality (the relations of
Jacobi diagrams use the classical one). -/
theorem swap_spec {α : Type*} (inst : DecidableEq α) (a b : α) :
    @Equiv.swap α inst a b a = b ∧ @Equiv.swap α inst a b b = a ∧
      ∀ e, e ≠ a → e ≠ b → @Equiv.swap α inst a b e = e :=
  ⟨Equiv.swap_apply_left a b, Equiv.swap_apply_right a b,
    fun _ => Equiv.swap_apply_of_ne_of_ne⟩

/-- `D` has exactly one trivalent vertex, the vertex `v`. -/
def HasOnlyVertex (D : JacobiDiagram X Y) (v : ℕ) : Prop :=
  ∀ w k, HalfEdge.inner w k ∈ D.ends ↔ w = v

/-- A diagram has at most one only vertex: if `v` and `w` are both the only trivalent vertex of `D`,
then `v = w`. -/
theorem HasOnlyVertex.unique {D : JacobiDiagram X Y} {v w : ℕ} (hv : D.HasOnlyVertex v)
    (hw : D.HasOnlyVertex w) : v = w :=
  (hw v 0).1 ((hv v 0).2 rfl)

/-- The sign of the cyclic order of the colours of the legs at the vertex `v`. -/
def vertexSign (D : JacobiDiagram X (Fin 3)) (v : ℕ) : ℤ :=
  cyclicSign (D.pair (.inner v 0)).colour? (D.pair (.inner v 1)).colour?
    (D.pair (.inner v 2)).colour?

open Classical in
/-- The signed tripod indicator: the vertex sign of a diagram with exactly one trivalent vertex,
and `0` on the other diagrams. -/
noncomputable def tripodSign (D : JacobiDiagram X (Fin 3)) : ℤ :=
  if h : ∃ v, D.HasOnlyVertex v then D.vertexSign h.choose else 0

/-- The tripod sign of a diagram whose only trivalent vertex is `v` is the vertex sign at `v`. -/
theorem tripodSign_of_hasOnlyVertex {D : JacobiDiagram X (Fin 3)} {v : ℕ}
    (hv : D.HasOnlyVertex v) : D.tripodSign = D.vertexSign v := by
  have h : ∃ v, D.HasOnlyVertex v := ⟨v, hv⟩
  rw [tripodSign, dif_pos h, h.choose_spec.unique hv]

/-- The tripod sign of a diagram that does not have exactly one trivalent vertex is `0`. -/
theorem tripodSign_of_not {D : JacobiDiagram X (Fin 3)} (h : ¬ ∃ v, D.HasOnlyVertex v) :
    D.tripodSign = 0 := by
  rw [tripodSign, dif_neg h]

/-- If `D'` is the relabelling of `D` by `σ`, then `σ e` is a half-edge of `D'` exactly when `e` is
a half-edge of `D`. -/
theorem IsRelabel.mem_ends_iff {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (e : HalfEdge X Y) : σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- Two different half-edges that the pairing of a diagram joins are both half-edges of the diagram.
-/
theorem mem_ends_of_pair_eq {D : JacobiDiagram X Y} {e e' : HalfEdge X Y} (h : D.pair e = e')
    (hne : e ≠ e') : e ∈ D.ends ∧ e' ∈ D.ends := by
  refine ⟨not_not.1 fun he => hne (((D.pair_eq_self e).2 he).symm.trans h), ?_⟩
  refine not_not.1 fun he => hne ?_
  calc e = D.pair (D.pair e) := (D.pair_pair e).symm
    _ = D.pair e' := by rw [h]
    _ = e' := (D.pair_eq_self e').2 he

/-- A diagram with an edge between two different trivalent vertices is not a tripod. -/
theorem tripodSign_of_edge {D : JacobiDiagram X (Fin 3)} {u w : ℕ} (huw : u ≠ w) (k k' : Fin 3)
    (h : D.pair (.inner u k) = .inner w k') : D.tripodSign = 0 := by
  refine tripodSign_of_not fun ⟨v, hv⟩ => huw ?_
  obtain ⟨h₁, h₂⟩ := mem_ends_of_pair_eq h (by simp [huw])
  rw [(hv u k).1 h₁, (hv w k').1 h₂]

/-- Isomorphic diagrams have the same tripod sign, one way round. -/
theorem tripodSign_le_of_isIso {D D' : JacobiDiagram X (Fin 3)} (h : IsIso D D') {v : ℕ}
    (hv : D.HasOnlyVertex v) : ∃ w, D'.HasOnlyVertex w ∧ D'.vertexSign w = D.vertexSign v := by
  obtain ⟨σ, hσ, hin, hleg, φ, hfoot, -, -⟩ := h
  obtain ⟨w, r, hw⟩ := hin v
  have hcol : ∀ e, (σ e).colour? = e.colour? := by
    rintro (⟨u, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
    · obtain ⟨w', r', hw'⟩ := hin u
      rw [hw']; rfl
    · obtain ⟨m, hm⟩ := hleg y n
      rw [hm]; rfl
    · rw [hfoot]; rfl
  have hpair : ∀ k, (D'.pair (.inner w (k + r))).colour? = (D.pair (.inner v k)).colour? :=
    fun k => by rw [← hw, hσ, hcol]
  refine ⟨w, fun w' k' => ?_, ?_⟩
  · have key : ∀ e, σ e = inner w' k' → (e ∈ D.ends ↔ w' = w) := by
      rintro (⟨u, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) he
      · obtain ⟨w'', r'', hw''⟩ := hin u
        rw [hw''] at he
        obtain ⟨rfl, -⟩ := HalfEdge.inner.inj he
        rw [hv u k]
        constructor
        · rintro rfl
          exact (HalfEdge.inner.inj ((hw'' 0).symm.trans (hw 0))).1
        · rintro rfl
          by_contra hu
          have h1 : σ (inner v (k' - r)) = σ (inner u (k' - r'')) := by
            rw [hw, hw'']; simp
          exact hu (HalfEdge.inner.inj (σ.injective h1)).1.symm
      · obtain ⟨m, hm⟩ := hleg y n
        rw [hm] at he; exact absurd he (by simp)
      · rw [hfoot] at he; exact absurd he (by simp)
    rw [← σ.apply_symm_apply (inner w' k'), hσ.mem_ends_iff]
    exact key _ (σ.apply_symm_apply _)
  · have h0 := hpair 0
    have h1 := hpair 1
    have h2 := hpair 2
    rw [vertexSign, vertexSign, ← h0, ← h1, ← h2]
    fin_cases r
    · simp
    · simpa using cyclicSign_rotate _ _ _
    · simpa using (cyclicSign_rotate _ _ _).symm

/-- Isomorphic diagrams have the same tripod sign. -/
theorem tripodSign_eq_of_isIso {D D' : JacobiDiagram X (Fin 3)} (h : IsIso D D') :
    D.tripodSign = D'.tripodSign := by
  by_cases hD : ∃ v, D.HasOnlyVertex v
  · obtain ⟨v, hv⟩ := hD
    obtain ⟨w, hw, hs⟩ := tripodSign_le_of_isIso h hv
    rw [tripodSign_of_hasOnlyVertex hv, tripodSign_of_hasOnlyVertex hw, hs]
  · rw [tripodSign_of_not hD, tripodSign_of_not]
    rintro ⟨w, hw⟩
    obtain ⟨v, hv, -⟩ := tripodSign_le_of_isIso ((isoSetoid X (Fin 3)).symm h) hw
    exact hD ⟨v, hv⟩

/-- A relabelling by the transposition of two half-edges of the only vertex turns the tripod
sign into its opposite. -/
theorem tripodSign_add_of_isRelabel {D D' : JacobiDiagram X (Fin 3)}
    {σ : Equiv.Perm (HalfEdge X (Fin 3))} {v : ℕ} (hv : inner v 0 ∈ D.ends)
    (hσ : IsRelabel σ D D') (σ1 : σ (inner v 1) = inner v 2) (σ2 : σ (inner v 2) = inner v 1)
    (σfix : ∀ e, e ≠ inner v 1 → e ≠ inner v 2 → σ e = e) :
    D.tripodSign + D'.tripodSign = 0 := by
  have h1 : inner v 1 ∈ D.ends := D.inner_mem v 0 1 hv
  have h2 : inner v 2 ∈ D.ends := D.inner_mem v 0 2 hv
  have hends : ∀ e, e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
    by_cases e1 : e = inner v 1
    · subst e1; exact ⟨fun _ => h1, fun _ => by rw [← σ2, hσ.mem_ends_iff]; exact h2⟩
    by_cases e2 : e = inner v 2
    · subst e2; exact ⟨fun _ => h2, fun _ => by rw [← σ1, hσ.mem_ends_iff]; exact h1⟩
    rw [← hσ.mem_ends_iff, σfix e e1 e2]
  have hcol : ∀ e : HalfEdge X (Fin 3), (σ e).colour? = e.colour? := fun e => by
    by_cases e1 : e = inner v 1
    · subst e1; rw [σ1]; rfl
    by_cases e2 : e = inner v 2
    · subst e2; rw [σ2]; rfl
    rw [σfix e e1 e2]
  by_cases hD : ∃ u, D.HasOnlyVertex u
  · obtain ⟨u, hu⟩ := hD
    obtain rfl : v = u := (hu v 0).1 hv
    have hu' : D'.HasOnlyVertex v := fun w k => by rw [hends]; exact hu w k
    have p0 : (D'.pair (inner v 0)).colour? = (D.pair (inner v 0)).colour? := by
      have := hσ (inner v 0)
      rw [σfix _ (by simp) (by simp)] at this
      rw [this, hcol]
    have p1 : (D'.pair (inner v 1)).colour? = (D.pair (inner v 2)).colour? := by
      have := hσ (inner v 2)
      rw [σ2] at this
      rw [this, hcol]
    have p2 : (D'.pair (inner v 2)).colour? = (D.pair (inner v 1)).colour? := by
      have := hσ (inner v 1)
      rw [σ1] at this
      rw [this, hcol]
    rw [tripodSign_of_hasOnlyVertex hu, tripodSign_of_hasOnlyVertex hu', vertexSign, vertexSign,
      p0, p1, p2, cyclicSign_swap, neg_add_cancel]
  · have hD' : ¬ ∃ u, D'.HasOnlyVertex u := fun ⟨u, hu⟩ =>
      hD ⟨u, fun w k => by rw [← hends]; exact hu w k⟩
    rw [tripodSign_of_not hD, tripodSign_of_not hD', add_zero]

/-- The tripod signs of two diagrams that differ by the orientation of one trivalent vertex add up
to `0`. -/
theorem tripodSign_add_of_isAS {D D' : JacobiDiagram X (Fin 3)} (h : IsAS D D') :
    D.tripodSign + D'.tripodSign = 0 := by
  obtain ⟨v, hv, hσ⟩ := h
  exact tripodSign_add_of_isRelabel hv hσ (swap_spec _ _ _).1 (swap_spec _ _ _).2.1
    (swap_spec _ _ _).2.2

/-- The three diagrams of an IHX relation have tripod sign `0`: each of them has an edge between two
different trivalent vertices. -/
theorem tripodSign_of_isIHX {D₁ D₂ D₃ : JacobiDiagram X (Fin 3)} (h : IsIHX D₁ D₂ D₃) :
    D₁.tripodSign = 0 ∧ D₂.tripodSign = 0 ∧ D₃.tripodSign = 0 := by
  obtain ⟨u, w, huw, h₁, h₁₂, h₂₃⟩ := h
  have key : ∀ τ : Equiv.Perm (HalfEdge X (Fin 3)), (∀ x : ℕ, τ (inner x 0) = inner x 0) →
      IsRelabel τ D₁ D₂ → IsRelabel τ D₂ D₃ →
      D₂.pair (inner u 0) = inner w 0 ∧ D₃.pair (inner u 0) = inner w 0 := by
    intro τ hfix h₁₂ h₂₃
    have h₂ : D₂.pair (inner u 0) = inner w 0 := by
      have := h₁₂ (inner u 0)
      rwa [hfix, h₁, hfix] at this
    refine ⟨h₂, ?_⟩
    have := h₂₃ (inner u 0)
    rwa [hfix, h₂, hfix] at this
  obtain ⟨h₂, h₃⟩ := key _ (fun x => by
    rw [Equiv.Perm.mul_apply,
      (swap_spec _ (inner u 2) (inner w 1)).2.2 (inner x 0) (by simp) (by simp),
      (swap_spec _ (inner u 1) (inner u 2)).2.2 (inner x 0) (by simp) (by simp)]) h₁₂ h₂₃
  exact ⟨tripodSign_of_edge huw 0 0 h₁, tripodSign_of_edge huw 0 0 h₂,
    tripodSign_of_edge huw 0 0 h₃⟩

/-- The linear extension of the tripod sign vanishes on every relator of the space of Jacobi
diagrams without skeleton whose legs are coloured by `Fin 3`. -/
theorem tripodSign_relator (R : Type*) [CommRing R] {r : JacobiDiagram (.twist 0) (Fin 3) →₀ R}
    (hr : Relator R true r) :
    Finsupp.linearCombination R (fun D : JacobiDiagram (.twist 0) (Fin 3) => (D.tripodSign : R))
      r = 0 := by
  induction hr with
  | iso h =>
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      tripodSign_eq_of_isIso h, sub_self]
  | as _ h =>
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul, ← Int.cast_add, tripodSign_add_of_isAS h, Int.cast_zero]
  | ihx _ h =>
    obtain ⟨h₁, h₂, h₃⟩ := tripodSign_of_isIHX h
    simp only [map_add, Finsupp.linearCombination_single, h₁, h₂, h₃, Int.cast_zero, smul_zero,
      add_zero]
  | stu h =>
    obtain ⟨v, j, -⟩ := h
    rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
    · change j < 0 at hj; omega
    · change j < 0 at hj; omega

/-- A relabelling of a diagram has as many half-edges as the diagram. -/
theorem IsRelabel.card_ends {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') : D'.ends.card = D.ends.card := by
  refine (Finset.card_bij (fun e _ => σ e) (fun e he => (h.mem_ends_iff e).2 he)
    (fun _ _ _ _ hab => σ.injective hab) fun e he => ⟨σ.symm e, ?_, σ.apply_symm_apply e⟩).symm
  rw [← h.mem_ends_iff, σ.apply_symm_apply]
  exact he

/-- `D` has no trivalent vertex and exactly `m` univalent ends. -/
def IsStruts (D : JacobiDiagram X Y) (m : ℕ) : Prop :=
  (∀ e ∈ D.ends, e.isInner = false) ∧ D.ends.card = m

/-- A diagram without trivalent vertices contains no half-edge of a trivalent vertex. -/
theorem IsStruts.not_mem {D : JacobiDiagram X Y} {m : ℕ} (h : D.IsStruts m) (v : ℕ) (k : Fin 3) :
    HalfEdge.inner v k ∉ D.ends := fun hv => Bool.noConfusion (h.1 _ hv)

/-- A relabelling by a permutation that keeps the kind of every half-edge has no trivalent vertex
and exactly `m` ends if and only if the diagram it comes from does. -/
theorem IsRelabel.isStruts_iff {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (hi : ∀ e, (σ e).isInner = e.isInner) (m : ℕ) :
    D'.IsStruts m ↔ D.IsStruts m := by
  rw [IsStruts, IsStruts, h.card_ends]
  refine and_congr_left fun _ => ⟨fun hD' e he => ?_, fun hD e he => ?_⟩
  · rw [← hi]
    exact hD' _ ((h.mem_ends_iff e).2 he)
  · obtain ⟨x, rfl⟩ := σ.surjective e
    rw [hi]
    exact hD _ ((h.mem_ends_iff x).1 he)

/-- For isomorphic diagrams, one has no trivalent vertex and exactly `m` ends if and only if the
other does. -/
theorem isStruts_iff_of_isIso {D D' : JacobiDiagram X Y} (h : IsIso D D') (m : ℕ) :
    D'.IsStruts m ↔ D.IsStruts m := by
  obtain ⟨σ, hσ, hin, hleg, φ, hfoot, -, -⟩ := h
  refine hσ.isStruts_iff ?_ m
  rintro (⟨u, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
  · obtain ⟨w, r, hw⟩ := hin u
    rw [hw]; rfl
  · obtain ⟨n', hn'⟩ := hleg y n
    rw [hn']; rfl
  · rw [hfoot]; rfl

open Classical in
/-- The indicator of the diagrams without trivalent vertices and with exactly `m` ends. -/
noncomputable def strutWeight (m : ℕ) (D : JacobiDiagram X Y) : ℤ :=
  if D.IsStruts m then 1 else 0

/-- The strut weight of order `m` is `1` on a diagram without trivalent vertices and with exactly
`m` ends. -/
theorem strutWeight_of_isStruts {D : JacobiDiagram X Y} {m : ℕ} (h : D.IsStruts m) :
    strutWeight m D = 1 := by
  rw [strutWeight, if_pos h]

/-- The strut weight is `0` on a diagram that contains a half-edge of a trivalent vertex. -/
theorem strutWeight_of_mem {D : JacobiDiagram X Y} {v : ℕ} {k : Fin 3}
    (h : HalfEdge.inner v k ∈ D.ends) (m : ℕ) : strutWeight m D = 0 := by
  rw [strutWeight, if_neg fun hD => hD.not_mem v k h]

/-- The strut weight of order `m` is `0` on a diagram whose number of half-edges is not `m`. -/
theorem strutWeight_of_card_ne {D : JacobiDiagram X Y} {m : ℕ} (h : D.ends.card ≠ m) :
    strutWeight m D = 0 := by
  rw [strutWeight, if_neg fun hD => h hD.2]

/-- Two diagrams of which one has no trivalent vertex and exactly `m` ends if and only if the other
does have the same strut weight of order `m`. -/
theorem strutWeight_congr {D D' : JacobiDiagram X Y} {m : ℕ}
    (h : D'.IsStruts m ↔ D.IsStruts m) : strutWeight m D' = strutWeight m D := by
  by_cases hD : D.IsStruts m
  · rw [strutWeight_of_isStruts hD, strutWeight_of_isStruts (h.2 hD)]
  · rw [strutWeight, strutWeight, if_neg hD, if_neg fun hD' => hD (h.1 hD')]

/-- A half-edge of a diagram that the permutation `σ` fixes is a half-edge of the relabelling of the
diagram by `σ`. -/
theorem IsRelabel.mem_of_fixed {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') {e : HalfEdge X Y} (hfix : σ e = e) (he : e ∈ D.ends) :
    e ∈ D'.ends := by
  rw [← hfix]
  exact (h.mem_ends_iff e).2 he

/-- A transposition of two feet keeps the kind of every half-edge. -/
theorem isInner_swap_foot (inst : DecidableEq (HalfEdge X Y)) (j : Fin X.circles ⊕ Fin X.arcs)
    (t t' : ℕ) (e : HalfEdge X Y) :
    (@Equiv.swap _ inst (.foot j t) (.foot j t') e).isInner = e.isInner := by
  by_cases e1 : e = foot j t
  · subst e1; rw [(swap_spec inst _ _).1]; rfl
  by_cases e2 : e = foot j t'
  · subst e2; rw [(swap_spec inst _ _).2.1]; rfl
  rw [(swap_spec inst _ _).2.2 e e1 e2]

/-- The linear extension of the strut weight of order `m` vanishes on every relator of the space of
Jacobi diagrams. -/
theorem strutWeight_relator (R : Type*) [CommRing R] (m : ℕ) {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R true r) :
    Finsupp.linearCombination R (fun D : JacobiDiagram X Y => (strutWeight m D : R)) r = 0 := by
  induction hr with
  | iso h =>
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      strutWeight_congr (isStruts_iff_of_isIso h m), sub_self]
  | as _ h =>
    obtain ⟨v, hv, hσ⟩ := h
    have hv' := hσ.mem_of_fixed ((swap_spec _ _ _).2.2 _ (by simp) (by simp)) hv
    simp only [map_add, Finsupp.linearCombination_single, strutWeight_of_mem hv,
      strutWeight_of_mem hv', Int.cast_zero, smul_zero, add_zero]
  | ihx _ h =>
    obtain ⟨u, w, huw, h₁, h₁₂, h₂₃⟩ := h
    have hv₁ := (mem_ends_of_pair_eq h₁ (by simp [huw])).1
    have hv₂ := h₁₂.mem_of_fixed (by
      rw [Equiv.Perm.mul_apply,
        (swap_spec _ (inner u 2) (inner w 1)).2.2 (inner u 0) (by simp) (by simp),
        (swap_spec _ (inner u 1) (inner u 2)).2.2 (inner u 0) (by simp) (by simp)]) hv₁
    have hv₃ := h₂₃.mem_of_fixed (by
      rw [Equiv.Perm.mul_apply,
        (swap_spec _ (inner u 2) (inner w 1)).2.2 (inner u 0) (by simp) (by simp),
        (swap_spec _ (inner u 1) (inner u 2)).2.2 (inner u 0) (by simp) (by simp)]) hv₂
    simp only [map_add, Finsupp.linearCombination_single, strutWeight_of_mem hv₁,
      strutWeight_of_mem hv₂, strutWeight_of_mem hv₃, Int.cast_zero, smul_zero, add_zero]
  | stu h =>
    obtain ⟨v, j, t, t', -, hS, -, hTU, -⟩ := h
    have hvS := (mem_ends_of_pair_eq hS (by simp)).1
    rw [map_add, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, strutWeight_of_mem hvS,
      strutWeight_congr (hTU.isStruts_iff (isInner_swap_foot _ j t t') m)]
    simp

end JacobiDiagram

namespace JacobiSpace

variable (R : Type*) [CommRing R]

/-- The signed tripod functional on the space of Jacobi diagrams without skeleton whose legs are
coloured by `Fin 3`: the class of a diagram goes to its tripod sign. -/
noncomputable def tripodFunctional : JacobiSpace R (.twist 0) (Fin 3) →ₗ[R] R :=
  Submodule.liftQ _
    (Finsupp.linearCombination R fun D : JacobiDiagram (.twist 0) (Fin 3) => (D.tripodSign : R))
    (Submodule.span_le.2 fun _ hr => JacobiDiagram.tripodSign_relator R hr)

/-- The tripod functional sends the class of a diagram to the tripod sign of the diagram. -/
theorem tripodFunctional_mk (D : JacobiDiagram (.twist 0) (Fin 3)) :
    tripodFunctional R (Submodule.Quotient.mk (Finsupp.single D 1)) = (D.tripodSign : R) := by
  rw [tripodFunctional, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

variable (X : TangleSkeleton) (Y : Type*)

/-- The strut form of order `m` on the space of Jacobi diagrams: the class of a diagram goes to
`1` if the diagram has no trivalent vertex and exactly `m` ends, and to `0` otherwise. -/
noncomputable def strutFunctional (m : ℕ) : JacobiSpace R X Y →ₗ[R] R :=
  Submodule.liftQ _
    (Finsupp.linearCombination R fun D : JacobiDiagram X Y => (JacobiDiagram.strutWeight m D : R))
    (Submodule.span_le.2 fun _ hr => JacobiDiagram.strutWeight_relator R m hr)

/-- The strut form of order `m` sends the class of a diagram to the strut weight of order `m` of the
diagram. -/
theorem strutFunctional_mk (m : ℕ) (D : JacobiDiagram X Y) :
    strutFunctional R X Y m (Submodule.Quotient.mk (Finsupp.single D 1)) =
      (JacobiDiagram.strutWeight m D : R) := by
  rw [strutFunctional, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

end JacobiSpace
