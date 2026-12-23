import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Lemmas.FusionTheory.FusionTensor
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig

/-!
# The plaquette operator in coordinates

The Levin–Wen plaquette operator of this library is built from corner moves at the vertices of the
branching. In a theory without fusion multiplicities whose fusion tensor is unitary and has
tetrahedral symmetry, its matrix entries are the products of the tensor around the plaquette, as
Levin and Wen define it. The boundary of the plaquette passes every vertex at most once.

## Main results

* `FusionTheory.loopOp_single_apply`: the entries of the operator with one loop label.
* `FusionTheory.plaquetteOp_single_apply`: the entries of the plaquette operator.

## See more

* R. Koenig, G. Kuperberg, B. W. Reichardt, *Quantum computation with Turaev–Viro codes*, (88)
-/

noncomputable section

namespace CombinatorialMapB

variable {D V E F : Type*} [Fintype D] (Γ : CombinatorialMapB D V E F)

/-- The boundary of the face `p` passes every vertex at most once. -/
def HasSimpleBoundary (p : F) : Prop :=
  ∀ d d', Γ.face d = p → Γ.face d' = p → Γ.vert d = Γ.vert d' → d = d'

variable {Γ}

/-- Of the three darts at a corner of a face with simple boundary one has the face on its left. -/
theorem HasSimpleBoundary.face_eq (hΓ : Γ.IsTrivalent) {p : F} (hp : Γ.HasSimpleBoundary p) {d : D}
    (hd : Γ.face d = p) : Γ.face (Γ.rot d) ≠ p ∧ Γ.face (Γ.rot (Γ.rot d)) ≠ p ∧
      Γ.face (Γ.flip (Γ.rot d)) = p ∧ Γ.face (Γ.flip (Γ.rot (Γ.rot d))) ≠ p ∧
        Γ.face (Γ.flip d) ≠ p := by
  have h1 : Γ.face (Γ.rot d) ≠ p := fun h => hΓ.rot_ne d (hp _ _ h hd (Γ.vert_rot_apply d))
  have h2 : Γ.face (Γ.rot (Γ.rot d)) ≠ p := fun h =>
    hΓ.rot_rot_ne d (hp _ _ h hd ((Γ.vert_rot_apply _).trans (Γ.vert_rot_apply d)))
  refine ⟨h1, h2, (face_flip_rot Γ d).trans hd, ?_, ?_⟩
  · rwa [face_flip_rot]
  · rwa [← face_flip_rot, hΓ.rot_rot_rot] at h2

end CombinatorialMapB

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {dir : E → D}

/-- The labels of the state at a root are those of the three edges, read along the branching. -/
theorem stateLabels_eq (hb : Γ.IsBranching dir) (c : (x : E ⊕ V) → T.SiteBasis Γ x) {r : D}
    (hr : Γ.IsRoot dir r) : T.stateLabels Γ dir c r =
      (T.dartLabel Γ c (dir (Γ.edge (Γ.firstLeg dir r))),
        T.dartLabel Γ c (dir (Γ.edge (Γ.secondLeg dir r))), T.dartLabel Γ c (dir (Γ.edge r))) := by
  by_cases h : dir (Γ.edge r) = r
  · rw [stateLabels, if_pos ⟨hr, h⟩, firstLeg, secondLeg, if_pos h, if_pos h,
      hb.dir_edge_eq_flip (hr.1.1 h), hb.dir_edge_eq_flip (hr.2.1 h), h, dartLabel_flip,
      dartLabel_flip]
  · have h1 : dir (Γ.edge (Γ.rot r)) = Γ.rot r := by_contra fun h' => h (hr.1.2 h')
    have h2 : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := by_contra fun h' => h (hr.2.2 h')
    rw [stateLabels, if_neg fun h' => h h'.2, firstLeg, secondLeg, if_neg h, if_neg h, h1, h2,
      hb.dir_edge_eq_flip h, dartLabel_flip]

/-- Without multiplicities a sum over the states at a root is a sum over one splitting space. -/
theorem sum_isStateAt [DecidableEq E] (hT : ∀ a b c, Subsingleton (T.V a b c))
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) {r : D} {a b d : M}
    (h : T.stateLabels Γ dir c r = (a, b, d)) (f : (Σ a b c, T.V a b c) → ℂ) :
    (∑ x, if T.IsStateAt Γ dir c r x then f x else 0) = ∑ x : T.V a b d, f ⟨a, b, d, x⟩ := by
  have hc : (c (Sum.inr (Γ.vert r)) :
      Option {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)}) = none :=
    Option.eq_none_iff_forall_ne_some.2 fun y _ =>
      absurd y.2 (not_lt.2 (Fintype.card_le_one_iff_subsingleton.2 (hT ..)))
  have hx : ∀ x, T.IsStateAt Γ dir c r x ↔ (x.1, x.2.1, x.2.2.1) = (a, b, d) := fun x => by
    unfold IsStateAt
    rw [h, hc]
    have := hT x.1 x.2.1 x.2.2.1
    exact and_iff_left (Fintype.card_eq_one_iff.2 ⟨x.2.2.2, fun y => Subsingleton.elim _ _⟩)
  simp only [hx]
  rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem a (Finset.mem_univ _),
    Fintype.sum_sigma, Finset.sum_eq_single_of_mem b (Finset.mem_univ _),
    Fintype.sum_sigma, Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · exact Finset.sum_congr rfl fun x _ => if_pos rfl
  · exact fun y _ hy => Finset.sum_eq_zero fun x _ => if_neg fun h => hy (congrArg (·.2.2) h)
  · exact fun y _ hy => Finset.sum_eq_zero fun x _ => if_neg fun h => hy (congrArg (·.2.1) h)
  · exact fun y _ hy => Finset.sum_eq_zero fun x _ => if_neg fun h => hy (congrArg (·.1) h)

/-- The fusions of a loop into an edge with the plaquette on at most one side: `q` is the pair of
fusions on the left and on the right, `l` and `l'` are the labels before and after. -/
theorem fusions_iff {s l l' : M} {P Q : Prop} (hPQ : ¬(P ∧ Q))
    (q : Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')) :
    (q.1.isSome ↔ P) ∧ (q.2.isSome ↔ Q) ∧ T.FusesTo s q.1 q.2 l l' ↔
      (P ∧ ∃ ψ : T.V s l l', q = (some ⟨l, l', ψ⟩, none)) ∨
        (Q ∧ ∃ χ : T.V l (T.dual s) l', q = (none, some ⟨l, l', χ⟩)) ∨
          (¬P ∧ ¬Q ∧ l = l' ∧ q = (none, none)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨_ | ⟨x, x', ψ⟩, _ | ⟨y, y', χ⟩⟩ := q
    · exact .inr (.inr ⟨fun h => by simpa using h1.2 h, fun h => by simpa using h2.2 h, h3, rfl⟩)
    · obtain ⟨rfl, rfl⟩ : y = l ∧ y' = l' := h3
      exact .inr (.inl ⟨h2.1 rfl, χ, rfl⟩)
    · obtain ⟨rfl, rfl⟩ : x = l ∧ x' = l' := h3
      exact .inl ⟨h1.1 rfl, ψ, rfl⟩
    · exact absurd ⟨h1.1 rfl, h2.1 rfl⟩ hPQ
  · rintro (⟨hP, ψ, rfl⟩ | ⟨hQ, χ, rfl⟩ | ⟨hP, hQ, rfl, rfl⟩)
    · exact ⟨iff_of_true rfl hP, iff_of_false Bool.false_ne_true fun h => hPQ ⟨hP, h⟩, rfl, rfl⟩
    · exact ⟨iff_of_false Bool.false_ne_true fun h => hPQ ⟨h, hQ⟩, iff_of_true rfl hQ, rfl, rfl⟩
    · exact ⟨iff_of_false Bool.false_ne_true hP, iff_of_false Bool.false_ne_true hQ, rfl⟩

variable (Γ) in
/-- The factor of a loop `s` and configurations `c` and `c'` at the corner of a face where its side
`d` starts. -/
def cornerFactor (s : M) (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) : ℂ :=
  T.cornerEntry s (T.dartLabel Γ c (Γ.flip (Γ.rot (Γ.rot d)))) (T.dartLabel Γ c (Γ.flip (Γ.rot d)))
    (T.dartLabel Γ c' (Γ.flip (Γ.rot d))) (T.dartLabel Γ c d) (T.dartLabel Γ c' d)

/-- The product of the three corner moves at a vertex, summed over the states with given labels. -/
def moveSum {s : M} (q₁ q₂ q₀ : Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'))
    (a b c a' b' c' : M) : ℂ :=
  ∑ x' : T.V a' b' c', ∑ x : T.V a b c, (T.moveR s q₂.2 q₀.2 * T.moveMid s q₁.2 q₂.1 *
    T.moveL s q₁.1 q₀.1) ⟨a', b', c', x'⟩ ⟨a, b, c, x⟩

section Core

variable (hF : T.HasTetrahedralSymmetry) (hT : ∀ a b c, Subsingleton (T.V a b c)) {s : M}
  {q₁ q₂ q₀ : Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')}
  {a b c a' b' c' : M}
include hF hT

theorem moveSum_left (h₁ : ∃ ψ : T.V s a a', q₁ = (some ⟨a, a', ψ⟩, none))
    (h₂ : b = b' ∧ q₂ = (none, none)) (h₀ : ∃ ψ : T.V s c c', q₀ = (some ⟨c, c', ψ⟩, none)) :
    moveSum q₁ q₂ q₀ a b c a' b' c' = T.cornerEntry s (T.dual b) c c' a a' := by
  obtain ⟨ψ, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  obtain ⟨χ, rfl⟩ := h₀
  rw [← hF.sum_moveL hT ψ χ]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
  change (1 * 1 * T.moveL s _ _ : Matrix (Σ a b c, T.V a b c) _ ℂ) _ _ = _
  rw [one_mul, one_mul]

theorem moveSum_mid (h₁ : ∃ ψ : T.V a (T.dual s) a', q₁ = (none, some ⟨a, a', ψ⟩))
    (h₂ : ∃ ψ : T.V s b b', q₂ = (some ⟨b, b', ψ⟩, none)) (h₀ : c = c' ∧ q₀ = (none, none)) :
    moveSum q₁ q₂ q₀ a b c a' b' c' = T.cornerEntry s c (T.dual a) (T.dual a') b b' := by
  obtain ⟨ψ, rfl⟩ := h₁
  obtain ⟨χ, rfl⟩ := h₂
  obtain ⟨rfl, rfl⟩ := h₀
  rw [← hF.sum_moveMid hT ψ χ]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
  change (1 * T.moveMid s _ _ * 1 : Matrix (Σ a b c, T.V a b c) _ ℂ) _ _ = _
  rw [one_mul, mul_one]

theorem moveSum_right (h₁ : a = a' ∧ q₁ = (none, none))
    (h₂ : ∃ ψ : T.V b (T.dual s) b', q₂ = (none, some ⟨b, b', ψ⟩))
    (h₀ : ∃ ψ : T.V c (T.dual s) c', q₀ = (none, some ⟨c, c', ψ⟩)) :
    moveSum q₁ q₂ q₀ a b c a' b' c' =
      T.cornerEntry s (T.dual a) (T.dual b) (T.dual b') (T.dual c) (T.dual c') := by
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨ψ, rfl⟩ := h₂
  obtain ⟨χ, rfl⟩ := h₀
  rw [← hF.sum_moveR hT ψ χ]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
  change (T.moveR s _ _ * 1 * 1 : Matrix (Σ a b c, T.V a b c) _ ℂ) _ _ = _
  rw [mul_one, mul_one]

end Core

/-- The move at a vertex of a plaquette is the factor of the corner there. -/
theorem sum_vertexMove [DecidableEq E] (hF : T.HasTetrahedralSymmetry)
    (hT : ∀ a b c, Subsingleton (T.V a b c)) (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir) {p : F}
    (hp : Γ.HasSimpleBoundary p) {s : M} {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    {Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')}
    (hΨ : ∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
      ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
        T.FusesTo s (Ψ e).1 (Ψ e).2 (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e)))
    {d r : D} (hd : Γ.face d = p) (hr : Γ.IsRoot dir r) (hv : Γ.vert r = Γ.vert d) :
    (∑ x' : Σ a b c, T.V a b c, ∑ x : Σ a b c, T.V a b c,
      if T.IsStateAt Γ dir c' r x' ∧ T.IsStateAt Γ dir c r x then
        T.vertexMove s Γ dir Ψ r x' x else 0) = cornerFactor Γ s c c' d := by
  have hS : (∑ x' : Σ a b c, T.V a b c, ∑ x : Σ a b c, T.V a b c,
      if T.IsStateAt Γ dir c' r x' ∧ T.IsStateAt Γ dir c r x then
        T.vertexMove s Γ dir Ψ r x' x else 0) =
      ∑ x', if T.IsStateAt Γ dir c' r x' then ∑ x, if T.IsStateAt Γ dir c r x then
        T.vertexMove s Γ dir Ψ r x' x else 0 else 0 :=
    Finset.sum_congr rfl fun x' _ => by
      simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hS]
  simp only [sum_isStateAt hT c (stateLabels_eq hb c hr)]
  rw [sum_isStateAt hT c' (stateLabels_eq hb c' hr)]
  have hPQ : ∀ e, ¬(Γ.face (dir e) = p ∧ Γ.face (Γ.flip (dir e)) = p) := fun e h =>
    (hp.face_eq hΓ h.1).2.2.2.2 h.2
  have left := fun e (he : Γ.face (dir e) = p) =>
    ((fusions_iff (hPQ e) (Ψ e)).1 (hΨ e)).elim And.right fun h => h.elim
      (fun h => absurd ⟨he, h.1⟩ (hPQ e)) fun h => absurd he h.1
  have right := fun e (he : Γ.face (Γ.flip (dir e)) = p) =>
    ((fusions_iff (hPQ e) (Ψ e)).1 (hΨ e)).elim (fun h => absurd ⟨h.1, he⟩ (hPQ e)) fun h => h.elim
      And.right fun h => absurd he h.2.1
  have off := fun e (he : Γ.face (dir e) ≠ p) (he' : Γ.face (Γ.flip (dir e)) ≠ p) =>
    ((fusions_iff (hPQ e) (Ψ e)).1 (hΨ e)).elim (fun h => absurd h.1 he) fun h => h.elim
      (fun h => absurd h.1 he') fun h => h.2.2
  have h3 := hΓ.rot_rot_rot
  have a0 : Γ.face (Γ.flip r) = Γ.face (Γ.rot (Γ.rot r)) := by
    rw [← face_flip_rot Γ (Γ.rot (Γ.rot r)), h3]
  have a1 := face_flip_rot Γ r
  have a2 := face_flip_rot Γ (Γ.rot r)
  obtain ⟨f1, f2, -⟩ := hp.face_eq hΓ hd
  by_cases h : dir (Γ.edge r) = r
  · have e1 : Γ.firstLeg dir r = Γ.rot r := if_pos h
    have e2 : Γ.secondLeg dir r = Γ.rot (Γ.rot r) := if_pos h
    have h1 : dir (Γ.edge (Γ.firstLeg dir r)) = Γ.flip (Γ.rot r) := by
      rw [e1, hb.dir_edge_eq_flip (hr.1.1 h)]
    have h2 : dir (Γ.edge (Γ.secondLeg dir r)) = Γ.flip (Γ.rot (Γ.rot r)) := by
      rw [e2, hb.dir_edge_eq_flip (hr.2.1 h)]
    trans star (moveSum (Ψ (Γ.edge (Γ.firstLeg dir r))) (Ψ (Γ.edge (Γ.secondLeg dir r)))
      (Ψ (Γ.edge r)) (T.dartLabel Γ c (dir (Γ.edge (Γ.firstLeg dir r))))
      (T.dartLabel Γ c (dir (Γ.edge (Γ.secondLeg dir r)))) (T.dartLabel Γ c (dir (Γ.edge r)))
      (T.dartLabel Γ c' (dir (Γ.edge (Γ.firstLeg dir r))))
      (T.dartLabel Γ c' (dir (Γ.edge (Γ.secondLeg dir r)))) (T.dartLabel Γ c' (dir (Γ.edge r))))
    · unfold vertexMove moveSum
      rw [if_pos h]
      simp only [Matrix.map_apply, star_sum]
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv.symm with rfl | rfl | rfl
    · rw [moveSum_left hF hT (left _ (by rw [h1, a1, hd])) (off _ (by rwa [h2, a2])
        (by rwa [h2, Γ.flip_flip])) (left _ (by rw [h, hd])), hF.star_cornerEntry]
      simp only [cornerFactor, h, h1, h2, T.dual_dual]
    · rw [h3] at f2
      rw [moveSum_mid hF hT (right _ (by rw [h1, Γ.flip_flip, hd])) (left _ (by rw [h2, a2, hd]))
        (off _ (by rwa [h]) (by rwa [h, a0])), hF.star_cornerEntry]
      simp only [cornerFactor, h, h1, h2, h3, dartLabel_flip, T.dual_dual]
    · rw [h3] at f1 f2
      rw [moveSum_right hF hT (off _ (by rwa [h1, a1]) (by rwa [h1, Γ.flip_flip]))
        (right _ (by rw [h2, Γ.flip_flip, hd])) (right _ (by rw [h, a0, hd])), hF.star_cornerEntry]
      simp only [cornerFactor, h, h1, h2, h3, dartLabel_flip, T.dual_dual]
  · have e1 : Γ.firstLeg dir r = Γ.rot (Γ.rot r) := if_neg h
    have e2 : Γ.secondLeg dir r = Γ.rot r := if_neg h
    have h0 := hb.dir_edge_eq_flip h
    have h1 : dir (Γ.edge (Γ.firstLeg dir r)) = Γ.rot (Γ.rot r) := by
      rw [e1]
      exact by_contra fun h' => h (hr.2.2 h')
    have h2 : dir (Γ.edge (Γ.secondLeg dir r)) = Γ.rot r := by
      rw [e2]
      exact by_contra fun h' => h (hr.1.2 h')
    trans moveSum (Ψ (Γ.edge (Γ.firstLeg dir r))) (Ψ (Γ.edge (Γ.secondLeg dir r)))
      (Ψ (Γ.edge r)) (T.dartLabel Γ c (dir (Γ.edge (Γ.firstLeg dir r))))
      (T.dartLabel Γ c (dir (Γ.edge (Γ.secondLeg dir r)))) (T.dartLabel Γ c (dir (Γ.edge r)))
      (T.dartLabel Γ c' (dir (Γ.edge (Γ.firstLeg dir r))))
      (T.dartLabel Γ c' (dir (Γ.edge (Γ.secondLeg dir r)))) (T.dartLabel Γ c' (dir (Γ.edge r)))
    · unfold vertexMove moveSum
      rw [if_neg h]
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv.symm with rfl | rfl | rfl
    · rw [moveSum_right hF hT (off _ (by rwa [h1]) (by rwa [h1, a2]))
        (right _ (by rw [h2, a1, hd])) (right _ (by rw [h0, Γ.flip_flip, hd]))]
      simp only [cornerFactor, h0, h1, h2, dartLabel_flip, T.dual_dual]
    · rw [h3] at f2
      rw [moveSum_mid hF hT (right _ (by rw [h1, a2, hd])) (left _ (by rw [h2, hd]))
        (off _ (by rwa [h0, a0]) (by rwa [h0, Γ.flip_flip]))]
      simp only [cornerFactor, h0, h1, h2, h3, dartLabel_flip]
    · rw [h3] at f1 f2
      rw [moveSum_left hF hT (left _ (by rw [h1, hd])) (off _ (by rwa [h2]) (by rwa [h2, a1]))
        (left _ (by rw [h0, a0, hd]))]
      simp only [cornerFactor, h0, h1, h2, h3, dartLabel_flip]

theorem cornerEntry_eq_zero (hF : T.HasTetrahedralSymmetry) {s m h h' k k' : M}
    (hk : IsEmpty (T.V s k k') ∨ IsEmpty (T.V (T.dual k) (T.dual s) (T.dual k'))) :
    T.cornerEntry s m h h' k k' = 0 := by
  rw [cornerEntry]
  rcases hk with hk | hk
  · rw [hF.tilt, hF.turn, hF.swap, hF.tilt, fusionTensor_eq_zero, zero_mul, zero_mul, mul_zero]
    left
    rwa [T.dual_dual, T.dual_dual, T.dual_dual]
  · rw [fusionTensor_eq_zero (.inr (.inr (.inr hk))), mul_zero]

omit [DecidableEq D] in
theorem dartLabel_eq_iff (hb : Γ.IsBranching dir) (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) :
    T.dartLabel Γ c' d = T.dartLabel Γ c d ↔
      T.dartLabel Γ c' (dir (Γ.edge d)) = T.dartLabel Γ c (dir (Γ.edge d)) := by
  by_cases h : dir (Γ.edge d) = d
  · rw [h]
  · rw [hb.dir_edge_eq_flip h, dartLabel_flip, dartLabel_flip]
    exact ⟨congrArg T.dual, fun h => by simpa only [T.dual_dual] using congrArg T.dual h⟩

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F]

/-- The operator of a plaquette `p` with loop label `s` has as entries the products of the factors
of the corners of `p`. -/
theorem loopOp_single_apply (hF : T.HasTetrahedralSymmetry)
    (hT : ∀ a b c, Subsingleton (T.V a b c)) (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir) {p : F}
    (hp : Γ.HasSimpleBoundary p) (s : M) (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (T.loopOp Γ dir p s (EuclideanSpace.single c 1)).ofLp c' =
      if ∀ d, Γ.face d ≠ p → Γ.face (Γ.flip d) ≠ p → T.dartLabel Γ c' d = T.dartLabel Γ c d then
        ∏ d with Γ.face d = p, cornerFactor Γ s c c' d
      else 0 := by
  have hPQ : ∀ e, ¬(Γ.face (dir e) = p ∧ Γ.face (Γ.flip (dir e)) = p) := fun e h =>
    (hp.face_eq hΓ h.1).2.2.2.2 h.2
  rw [loopOp, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.of_apply]
  by_cases hex : ∃ Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
    ∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧ ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
      T.FusesTo s (Ψ e).1 (Ψ e).2 (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e))
  · obtain ⟨Ψ, hΨ⟩ := hex
    have hag (d) (h1 : Γ.face d ≠ p) (h2 : Γ.face (Γ.flip d) ≠ p) :
        T.dartLabel Γ c' d = T.dartLabel Γ c d := by
      rw [dartLabel_eq_iff hb]
      have h3 : dir (Γ.edge d) = d ∨ dir (Γ.edge d) = Γ.flip d :=
        or_iff_not_imp_left.2 hb.dir_edge_eq_flip
      rcases (fusions_iff (hPQ _) _).1 (hΨ (Γ.edge d)) with h | h | h
      · rcases h3 with h3 | h3
        · exact absurd (h3 ▸ h.1) h1
        · exact absurd (h3 ▸ h.1) h2
      · rcases h3 with h3 | h3
        · exact absurd (h3 ▸ h.1) h2
        · exact absurd (Γ.flip_flip d ▸ h3 ▸ h.1) h1
      · exact h.2.2.1.symm
    have hu (Ψ') (h : ∀ e, ((Ψ' e).1.isSome ↔ Γ.face (dir e) = p) ∧
        ((Ψ' e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧ T.FusesTo s (Ψ' e).1 (Ψ' e).2
          (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e))) : Ψ' = Ψ := by
      funext e
      rcases (fusions_iff (hPQ e) _).1 (h e) with ⟨h1, ψ, h'⟩ | ⟨h1, ψ, h'⟩ | ⟨h1, h2, -, h'⟩ <;>
        rcases (fusions_iff (hPQ e) _).1 (hΨ e) with ⟨k1, χ, k'⟩ | ⟨k1, χ, k'⟩ | ⟨k1, k2, -, k'⟩ <;>
          rw [h', k']
      · rw [(hT _ _ _).elim ψ χ]
      · exact absurd ⟨h1, k1⟩ (hPQ e)
      · exact absurd h1 k1
      · exact absurd ⟨k1, h1⟩ (hPQ e)
      · rw [(hT _ _ _).elim ψ χ]
      · exact absurd h1 k2
      · exact absurd k1 h1
      · exact absurd k1 h2
    have hroot := fun d => (hb.existsUnique_isRoot hΓ (Γ.vert d)).exists
    choose ρ hρ using hroot
    rw [if_pos hag, Finset.sum_eq_single_of_mem Ψ (Finset.mem_univ _)
      fun Ψ' _ hne => if_neg fun h => hne (hu Ψ' h), if_pos hΨ]
    split_ifs with hg
    · refine (Finset.prod_subset (s₁ := (Finset.univ.filter fun d => Γ.face d = p).image ρ)
        ?_ fun r hr hn => ?_).symm.trans ?_
      · exact Finset.image_subset_iff.2 fun d _ =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (hρ d).2⟩
      · have : IsEmpty {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)} :=
          ⟨fun y => absurd y.2 (not_lt.2 (Fintype.card_le_one_iff_subsingleton.2 (hT ..)))⟩
        have hsub : Subsingleton (T.SiteBasis Γ (Sum.inr (Γ.vert r))) :=
          inferInstanceAs (Subsingleton (Option
            {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)}))
        rw [if_neg, if_pos (hsub.elim _ _)]
        rintro ⟨d, hd, hv⟩
        refine hn (Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩, ?_⟩)
        exact hb.isRoot_unique hΓ ((hρ d).1.trans hv) (hρ d).2 (Finset.mem_filter.1 hr).2
      · rw [Finset.prod_image fun d hd d' hd' h => hp d d' (Finset.mem_filter.1 hd).2
          (Finset.mem_filter.1 hd').2 (by rw [← (hρ d).1, ← (hρ d').1, h])]
        refine Finset.prod_congr rfl fun d hd => ?_
        rw [if_pos ⟨d, (Finset.mem_filter.1 hd).2, (hρ d).1.symm⟩]
        exact sum_vertexMove hF hT hΓ hb hp hΨ (Finset.mem_filter.1 hd).2 (hρ d).2 (hρ d).1
    · obtain ⟨d, hd⟩ := not_forall.1 hg
      obtain ⟨hd, hn⟩ := Classical.not_imp.1 hd
      refine (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩) ?_).symm
      rw [← sum_vertexMove hF hT hΓ hb hp hΨ hd (hρ d).2 (hρ d).1]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun x _ => if_neg fun h => hn ?_
      rw [isAdmissibleAt_iff_exists_stateConfig hb hΓ, ← (hρ d).1]
      exact ⟨x, (isStateAt_iff_localConfig_eq hb hΓ (hρ d).2 c x).1 h.2⟩
  · rw [Finset.sum_eq_zero fun Ψ _ => if_neg fun h => hex ⟨Ψ, h⟩, ite_self]
    symm
    refine ite_eq_right_iff.2 fun hag => ?_
    obtain ⟨e, he⟩ : ∃ e, ∀ q : Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
        ¬((q.1.isSome ↔ Γ.face (dir e) = p) ∧ (q.2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
          T.FusesTo s q.1 q.2 (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e))) := by
      by_contra h
      simp only [not_exists, not_forall, not_not] at h
      choose Ψ hΨ using h
      exact hex ⟨Ψ, hΨ⟩
    simp only [fusions_iff (hPQ e)] at he
    by_cases h1 : Γ.face (dir e) = p
    · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
        (cornerEntry_eq_zero hF (.inl ⟨fun ψ => he _ (.inl ⟨h1, ψ, rfl⟩)⟩))
    by_cases h2 : Γ.face (Γ.flip (dir e)) = p
    · refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
        (cornerEntry_eq_zero hF (.inr ?_))
      rw [dartLabel_flip, dartLabel_flip, T.dual_dual, T.dual_dual]
      exact ⟨fun χ => he _ (.inr (.inl ⟨h2, χ, rfl⟩))⟩
    · exact absurd (.inr (.inr ⟨h1, h2, (hag _ h1 h2).symm, rfl⟩)) (he _)

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Around a plaquette the dimensions in the factors cancel. -/
theorem prod_cornerFactor (p : F) (s : M) (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    ∏ d with Γ.face d = p, cornerFactor Γ s c c' d = ∏ d with Γ.face d = p,
      T.fusionTensor (T.dartLabel Γ c (Γ.flip (Γ.rot (Γ.rot d)))) (T.dual (T.dartLabel Γ c d))
        (T.dartLabel Γ c (Γ.flip (Γ.rot d))) (T.dual s) (T.dartLabel Γ c' (Γ.flip (Γ.rot d)))
        (T.dual (T.dartLabel Γ c' d)) := by
  have h (a : M) : T.dimRoot a ≠ 0 := (dimRoot_pos a).ne'
  let f (d : D) := T.dimRoot (T.dartLabel Γ c d) / T.dimRoot (T.dartLabel Γ c' d)
  have hf : ∏ d with Γ.face d = p, f (Γ.flip (Γ.rot d)) = ∏ d with Γ.face d = p, f d :=
    Finset.prod_equiv (Γ.rot.trans Γ.flip) (fun d => by
      simp [face_flip_rot]) fun d _ => rfl
  have hr : ∏ d with Γ.face d = p, (T.dimRoot (T.dartLabel Γ c d) *
      T.dimRoot (T.dartLabel Γ c' (Γ.flip (Γ.rot d))) /
        (T.dimRoot (T.dartLabel Γ c (Γ.flip (Γ.rot d))) * T.dimRoot (T.dartLabel Γ c' d))) = 1 := by
    trans ∏ d with Γ.face d = p, f d / f (Γ.flip (Γ.rot d))
    · exact Finset.prod_congr rfl fun d _ => by rw [div_div_div_eq, mul_comm (T.dimRoot _)
        (T.dimRoot (T.dartLabel Γ c' d))]
    · rw [Finset.prod_div_distrib, hf,
        div_self (Finset.prod_ne_zero_iff.2 fun d _ => div_ne_zero (h _) (h _))]
  simp only [cornerFactor, cornerEntry, Finset.prod_mul_distrib]
  rw [← Complex.ofReal_prod, hr, Complex.ofReal_one, one_mul]

/-- **The plaquette operator in coordinates**, (88) of Koenig, Kuperberg and Reichardt. Its entry
from `c` to `c'` is `D⁻² ∑ᵢ dᵢ ∏ F^{m k* h}_{i h' k'*}`, with a factor for every corner of `p`, if
the two configurations agree away from the boundary of `p`, and zero if they do not. At a corner
between two sides with labels `h` and `k` in `c`, and `h'` and `k'` in `c'`, the third edge has the
label `m`, read towards the corner. -/
theorem plaquetteOp_single_apply (hF : T.HasTetrahedralSymmetry)
    (hT : ∀ a b c, Subsingleton (T.V a b c)) (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) {p : F} (hp : Γ.HasSimpleBoundary p)
    (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (T.plaquetteOp Γ b p (EuclideanSpace.single c 1)).ofLp c' =
      if ∀ d, Γ.face d ≠ p → Γ.face (Γ.flip d) ≠ p → T.dartLabel Γ c' d = T.dartLabel Γ c d then
        ((∑ i, T.qdim i * T.qdim i : ℝ) : ℂ)⁻¹ * ∑ i, (T.qdim i : ℂ) * ∏ d with Γ.face d = p,
          T.fusionTensor (T.dartLabel Γ c (Γ.flip (Γ.rot (Γ.rot d)))) (T.dual (T.dartLabel Γ c d))
            (T.dartLabel Γ c (Γ.flip (Γ.rot d))) i (T.dartLabel Γ c' (Γ.flip (Γ.rot d)))
            (T.dual (T.dartLabel Γ c' d))
      else 0 := by
  have hs : (T.plaquetteOp Γ b p (EuclideanSpace.single c 1)).ofLp c' =
      ((∑ i, T.qdim i * T.qdim i : ℝ) : ℂ)⁻¹ *
        ∑ s, (T.qdim s : ℂ) * (T.loopOp Γ b.1 p s (EuclideanSpace.single c 1)).ofLp c' := by
    simp [plaquetteOp]
  rw [hs]
  simp only [loopOp_single_apply hF hT hΓ b.2 hp, prod_cornerFactor]
  split_ifs
  · have hd : Function.Involutive T.dual := T.dual_dual
    congr 1
    refine Fintype.sum_equiv hd.toPerm _ _ fun s => ?_
    rw [hd.coe_toPerm, T.qdim_dual]
  · simp

end FusionTheory
