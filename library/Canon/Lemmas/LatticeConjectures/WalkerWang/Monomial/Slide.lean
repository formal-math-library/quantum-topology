import Canon.Lemmas.CombinatorialMap.Trivalent
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Lift

/-!
# The slide of a string end in lifted labels

For a pointed braided fusion theory with lifted data the matrix of a slide sends the state of a
vertex and a junction to one state and junction, whose lifted labels are those after moving the
string by one corner, with the ratio of the new weights to the old ones as entry.

## Main results

* `LatticeConjectures.PointedLift.slideMatrix_apply_state`: the column of a slide.
* `LatticeConjectures.PointedLift.isBalancedAt_slideLabels`: a slide keeps the balance of labels.
-/

namespace LatticeConjectures

open FusionTheory CombinatorialMapB

universe u

/-- A column of a sum of elementary matrices, when only one of them reaches that column. -/
theorem sum_five_single_apply {M : Type*} [Fintype M] {n : Type*}
    [DecidableEq n] {L R : M → M → M → Type*} [∀ a b c, Fintype (L a b c)]
    [∀ a b c, Fintype (R a b c)] (f g : ∀ a b c, L a b c → R a b c → n)
    (k : ∀ a b c, L a b c → R a b c → ℂ) {X : n} (a₀ b₀ c₀ : M) (l₀ : L a₀ b₀ c₀)
    (r₀ : R a₀ b₀ c₀) (hg : g a₀ b₀ c₀ l₀ r₀ = X)
    (hu : ∀ a b c l r, g a b c l r = X → a = a₀ ∧ b = b₀ ∧ c = c₀)
    (hu' : ∀ l r, g a₀ b₀ c₀ l r = X → l = l₀ ∧ r = r₀) (Z : n) :
    (∑ a, ∑ b, ∑ c, ∑ l, ∑ r, Matrix.single (f a b c l r) (g a b c l r) (k a b c l r)) Z X =
      if Z = f a₀ b₀ c₀ l₀ r₀ then k a₀ b₀ c₀ l₀ r₀ else 0 := by
  classical
  simp only [Matrix.sum_apply]
  have h0 : ∀ a b c l r, ¬ g a b c l r = X →
      Matrix.single (f a b c l r) (g a b c l r) (k a b c l r) Z X = 0 := fun a b c l r h => by
    rw [Matrix.single_apply, if_neg fun h' => h h'.2]
  rw [Fintype.sum_eq_single a₀, Fintype.sum_eq_single b₀, Fintype.sum_eq_single c₀,
    Fintype.sum_eq_single l₀, Fintype.sum_eq_single r₀]
  · rw [Matrix.single_apply, hg]
    simp only [and_true, eq_comm]
  · exact fun r hr => h0 _ _ _ _ _ fun h => hr (hu' _ _ h).2
  · exact fun l hl => Finset.sum_eq_zero fun r _ =>
      h0 _ _ _ _ _ fun h => hl (hu' _ _ h).1
  · exact fun c hc => Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ =>
      h0 _ _ _ _ _ fun h => hc (hu _ _ _ _ _ h).2.2
  · exact fun b hb => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun l _ =>
      Finset.sum_eq_zero fun r _ => h0 _ _ _ _ _ fun h => hb (hu _ _ _ _ _ h).2.1
  · exact fun a ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ =>
        h0 _ _ _ _ _ fun h => ha (hu _ _ _ _ _ h).1

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A]

namespace PointedLift

variable (K : PointedLift B A)

include K in
/-- The labels of a fusion determine the right summand. -/
theorem eq_proj_sub_left {x w : A} {m : M}
    (h : Nonempty (T.V (K.proj x) m (K.proj w))) : m = K.proj (w - x) := by
  obtain ⟨y, rfl⟩ := K.proj_surjective m
  have h1 : K.proj w = K.proj (x + y) := K.eq_proj_add x y _ h
  have h2 := K.nonempty_V (-x) w
  rw [h1] at h2
  have h3 := K.eq_proj_add (-x) (x + y) _ h2
  rw [neg_add_cancel_left, ← sub_eq_neg_add] at h3
  exact h3.symm

/-- The splitting of a label that is the sum of two others. -/
noncomputable def vec {x y w : A} (h : x + y = w) : T.V (K.proj x) (K.proj y) (K.proj w) :=
  (h ▸ K.nonempty_V x y).some

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  (Γ : CombinatorialMapB D V E F) (b : {dir : E → D // Γ.IsBranching dir})

/-- The column of a slide from the root of a fusion vertex. -/
theorem slideMatrix_root_out {d : D} (hd : Γ.IsRoot b.1 d) (ho : b.1 (Γ.edge d) = d) (s x y : A)
    (Z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    T.slideMatrix Γ b (K.proj s) d Z (K.state x y, K.state s (x + y - s)) =
      if Z = (K.state (x - s) y, K.state s (x - s)) then
        ((K.μ x y * K.μ s (x - s) / (K.μ (x - s) y * K.μ s (x + y - s)) : Circle) : ℂ)
      else 0 := by
  have := K.subsingleton_V
  rw [slideMatrix, if_pos hd, if_pos ho]
  refine (sum_five_single_apply _ _ _ (K.proj (x - s)) (K.proj y) (K.proj (x + y))
    ⟨K.proj x, K.vec (add_sub_cancel s x), K.vec rfl⟩
    ⟨K.proj (x + y - s), K.vec (add_sub_cancel s (x + y)), K.vec (sub_add_eq_add_sub x s y)⟩
    ?_ ?_ ?_ Z).trans ?_
  · exact Prod.ext (K.state_ext rfl rfl rfl)
      (K.state_ext rfl rfl (congrArg K.proj (add_sub_cancel s (x + y)).symm))
  · intro a b c l r h
    have h1 := congrArg (fun z => (z.1.1, z.1.2.1, z.1.2.2.1)) h
    simp only [state, Prod.mk.injEq] at h1
    obtain ⟨la, l1, l2⟩ := l
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact ⟨K.eq_proj_sub_left ⟨l1⟩, rfl, rfl⟩
  · intro l r h
    exact ⟨Sigma.fst_injective (congrArg (fun z => z.1.1) h),
      Sigma.fst_injective (congrArg (fun z => z.2.2.1) h)⟩
  · refine if_congr ?_ ?_ rfl
    · rw [K.eq_state_of_labels (X := ⟨K.proj (x - s), _⟩) rfl rfl,
        K.eq_state_of_labels (X := ⟨K.proj s, _⟩) rfl rfl]
    · rw [K.F_eq, K.qdim_eq_one, K.qdim_eq_one, K.qdim_eq_one, K.qdim_eq_one, star_coe, inv_div,
        show x - s + y = x + y - s from sub_add_eq_add_sub x s y, add_sub_cancel s x]
      norm_num

/-- The column of a slide from the root of a splitting vertex. -/
theorem slideMatrix_root_in {d : D} (hd : Γ.IsRoot b.1 d) (ho : b.1 (Γ.edge d) ≠ d) (s x y : A)
    (Z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    T.slideMatrix Γ b (K.proj s) d Z (K.state x y, K.state (x + y) s) =
      if Z = (K.state x (y + s), K.state y s) then
        ((K.μ y s * K.μ x (y + s) / (K.μ (x + y) s * K.μ x y) : Circle) : ℂ)
      else 0 := by
  have := K.subsingleton_V
  rw [slideMatrix, if_pos hd, if_neg ho]
  refine (sum_five_single_apply _ _ _ (K.proj x) (K.proj y) (K.proj (x + y + s))
    ⟨K.proj (x + y), K.vec rfl, K.vec rfl⟩
    ⟨K.proj (y + s), K.vec (add_assoc x y s).symm, K.vec rfl⟩
    ?_ ?_ ?_ Z).trans ?_
  · exact Prod.ext (K.state_ext rfl rfl rfl) (K.state_ext rfl rfl rfl)
  · intro a b c l r h
    have h1 := congrArg (fun z => (z.1.1, z.1.2.1, z.2.2.2.1)) h
    simp only [state, Prod.mk.injEq] at h1
    exact h1
  · intro l r h
    refine ⟨Sigma.fst_injective (congrArg (fun z => z.1.2.2.1) h), Sigma.fst_injective ?_⟩
    obtain ⟨rb, r1, r2⟩ := r
    exact K.eq_proj_add y s _ ⟨r2⟩
  · refine if_congr ?_ ?_ rfl
    · rw [K.eq_state_of_labels (X := ⟨K.proj x, _⟩) rfl rfl,
        K.eq_state_of_labels (X := ⟨K.proj y, _⟩) rfl rfl]
    · rw [K.F_eq]

/-- The column of a slide from the first leg of a splitting vertex to its root. -/
theorem slideMatrix_next_root_out {d : D} (hd : ¬ Γ.IsRoot b.1 d) (hr : Γ.IsRoot b.1 (Γ.rot d))
    (ho : b.1 (Γ.edge d) = d) (s x y : A)
    (Z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    T.slideMatrix Γ b (K.proj s) d Z (K.state x y, K.state s (x - s)) =
      if Z = (K.state (x - s) y, K.state s (x + y - s)) then
        ((K.μ (x - s) y * K.μ s (x + y - s) / (K.μ x y * K.μ s (x - s)) : Circle) : ℂ)
      else 0 := by
  have := K.subsingleton_V
  rw [slideMatrix, if_neg hd, if_pos hr, if_pos ho]
  refine (sum_five_single_apply _ _ _ (K.proj (x - s)) (K.proj y) (K.proj (x + y))
    ⟨K.proj x, K.vec (add_sub_cancel s x), K.vec rfl⟩
    ⟨K.proj (x + y - s), K.vec (add_sub_cancel s (x + y)), K.vec (sub_add_eq_add_sub x s y)⟩
    ?_ ?_ ?_ Z).trans ?_
  · exact Prod.ext (K.state_ext rfl rfl rfl)
      (K.state_ext rfl rfl (congrArg K.proj (add_sub_cancel s x).symm))
  · intro a b c l r h
    have h1 := congrArg (fun z => (z.2.2.1, z.1.2.1, z.1.2.2.1)) h
    simp only [state, Prod.mk.injEq] at h1
    exact h1
  · intro l r h
    refine ⟨Sigma.fst_injective (congrArg (fun z => z.1.1) h), Sigma.fst_injective ?_⟩
    obtain ⟨rc, r1, r2⟩ := r
    exact K.eq_proj_add (x - s) y _ ⟨r2⟩ |>.trans (congrArg K.proj (sub_add_eq_add_sub x s y))
  · refine if_congr ?_ ?_ rfl
    · rw [K.eq_state_of_labels (X := ⟨K.proj (x - s), _⟩) rfl rfl,
        K.eq_state_of_labels (X := ⟨K.proj s, _⟩) rfl rfl]
    · rw [K.F_eq, show x - s + y = x + y - s from sub_add_eq_add_sub x s y, add_sub_cancel s x]

/-- The column of a slide from the second leg of a fusion vertex to its root. -/
theorem slideMatrix_next_root_in {d : D} (hd : ¬ Γ.IsRoot b.1 d) (hr : Γ.IsRoot b.1 (Γ.rot d))
    (ho : b.1 (Γ.edge d) ≠ d) (s x y : A)
    (Z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    T.slideMatrix Γ b (K.proj s) d Z (K.state x y, K.state y s) =
      if Z = (K.state x (y + s), K.state (x + y) s) then
        ((K.μ (x + y) s * K.μ x y / (K.μ y s * K.μ x (y + s)) : Circle) : ℂ)
      else 0 := by
  have := K.subsingleton_V
  rw [slideMatrix, if_neg hd, if_pos hr, if_neg ho]
  refine (sum_five_single_apply _ _ _ (K.proj x) (K.proj y) (K.proj (x + y + s))
    ⟨K.proj (x + y), K.vec rfl, K.vec rfl⟩
    ⟨K.proj (y + s), K.vec (add_assoc x y s).symm, K.vec rfl⟩
    ?_ ?_ ?_ Z).trans ?_
  · exact Prod.ext (K.state_ext rfl rfl rfl) (K.state_ext rfl rfl rfl)
  · intro a b c l r h
    have h1 := congrArg (fun z => (z.1.1, z.1.2.1)) h
    have h2 := congrArg (fun z => (z.1.2.2.1, z.2.2.2.1)) h
    simp only [state, Prod.mk.injEq] at h1 h2
    obtain ⟨la, l1, l2⟩ := l
    obtain ⟨rb, r1, r2⟩ := r
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨rfl, rfl, K.eq_proj_add (x + y) s _ ⟨l2⟩⟩
  · intro l r h
    exact ⟨Sigma.fst_injective (congrArg (fun z => z.1.2.2.1) h),
      Sigma.fst_injective (congrArg (fun z => z.2.2.2.1) h)⟩
  · refine if_congr ?_ ?_ rfl
    · rw [K.eq_state_of_labels (X := ⟨K.proj x, _⟩) rfl rfl,
        K.eq_state_of_labels (X := ⟨K.proj (x + y), _⟩) rfl rfl]
    · rw [K.F_eq, K.qdim_eq_one, K.qdim_eq_one, K.qdim_eq_one, K.qdim_eq_one, star_coe, inv_div]
      norm_num

/-- The column of a slide between the legs of a splitting vertex. -/
theorem slideMatrix_legs_out {d : D} (hd : ¬ Γ.IsRoot b.1 d) (hr : ¬ Γ.IsRoot b.1 (Γ.rot d))
    (ho : b.1 (Γ.edge d) = d) (s x y : A)
    (Z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    T.slideMatrix Γ b (K.proj s) d Z (K.state x y, K.state s (y - s)) =
      if Z = (K.state (x + s) (y - s), K.state x s) then
        ((K.μ (x + s) (y - s) * K.μ x s / (K.μ s (y - s) * K.μ x y) : Circle) : ℂ)
      else 0 := by
  have := K.subsingleton_V
  rw [slideMatrix, if_neg hd, if_neg hr, if_pos ho]
  refine (sum_five_single_apply _ _ _ (K.proj x) (K.proj (y - s)) (K.proj (x + y))
    ⟨K.proj (x + s), K.vec rfl, K.vec (add_add_sub_cancel x y s)⟩
    ⟨K.proj y, K.vec rfl, K.vec (add_sub_cancel s y)⟩
    ?_ ?_ ?_ Z).trans ?_
  · exact Prod.ext (K.state_ext rfl rfl rfl)
      (K.state_ext rfl rfl (congrArg K.proj (add_sub_cancel s y).symm))
  · intro a b c l r h
    have h1 := congrArg (fun z => (z.1.1, z.2.2.1, z.1.2.2.1)) h
    simp only [state, Prod.mk.injEq] at h1
    exact h1
  · intro l r h
    refine ⟨Sigma.fst_injective ?_, Sigma.fst_injective (congrArg (fun z => z.1.2.1) h)⟩
    obtain ⟨la, l1, l2⟩ := l
    exact K.eq_proj_add x s _ ⟨l1⟩
  · refine if_congr ?_ ?_ rfl
    · rw [K.eq_state_of_labels (X := ⟨K.proj (x + s), _⟩) rfl rfl,
        K.eq_state_of_labels (X := ⟨K.proj x, _⟩) rfl rfl]
    · rw [K.F_eq, star_coe, inv_div, add_sub_cancel s y]

/-- The column of a slide between the legs of a fusion vertex. -/
theorem slideMatrix_legs_in {d : D} (hd : ¬ Γ.IsRoot b.1 d) (hr : ¬ Γ.IsRoot b.1 (Γ.rot d))
    (ho : b.1 (Γ.edge d) ≠ d) (s x y : A)
    (Z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    T.slideMatrix Γ b (K.proj s) d Z (K.state x y, K.state x s) =
      if Z = (K.state (x + s) (y - s), K.state s (y - s)) then
        ((K.μ s (y - s) * K.μ x y / (K.μ (x + s) (y - s) * K.μ x s) : Circle) : ℂ)
      else 0 := by
  have := K.subsingleton_V
  rw [slideMatrix, if_neg hd, if_neg hr, if_neg ho]
  refine (sum_five_single_apply _ _ _ (K.proj x) (K.proj (y - s)) (K.proj (x + y))
    ⟨K.proj (x + s), K.vec rfl, K.vec (add_add_sub_cancel x y s)⟩
    ⟨K.proj y, K.vec rfl, K.vec (add_sub_cancel s y)⟩
    ?_ ?_ ?_ Z).trans ?_
  · exact Prod.ext (K.state_ext rfl rfl rfl) (K.state_ext rfl rfl rfl)
  · intro a b c l r h
    have h1 := congrArg (fun z => (z.1.1, z.1.2.1, z.1.2.2.1)) h
    simp only [state, Prod.mk.injEq] at h1
    obtain ⟨rb, r1, r2⟩ := r
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact ⟨rfl, K.eq_proj_sub_left ⟨r2⟩, rfl⟩
  · intro l r h
    exact ⟨Sigma.fst_injective (congrArg (fun z => z.2.2.2.1) h),
      Sigma.fst_injective (congrArg (fun z => z.1.2.1) h)⟩
  · refine if_congr ?_ ?_ rfl
    · rw [K.eq_state_of_labels (X := ⟨K.proj (x + s), _⟩) rfl rfl,
        K.eq_state_of_labels (X := ⟨K.proj s, _⟩) rfl rfl]
    · rw [K.F_eq, K.qdim_eq_one, K.qdim_eq_one, K.qdim_eq_one, K.qdim_eq_one, add_sub_cancel s y]
      norm_num

/-- The label of the start of a slide after it. -/
theorem slideLabels_self (hΓ : Γ.IsTrivalent) {dir : E → D} (s : A) (d : D) (ℓ : D → A) :
    slideLabels Γ dir s d ℓ d = ℓ d - flow Γ dir d s := by
  simp [slideLabels, (hΓ.rot_ne d).symm]

/-- The label of the target of a slide after it. -/
theorem slideLabels_rot (hΓ : Γ.IsTrivalent) {dir : E → D} (s : A) (d : D) (ℓ : D → A) :
    slideLabels Γ dir s d ℓ (Γ.rot d) = ℓ (Γ.rot d) + flow Γ dir (Γ.rot d) s := by
  simp [slideLabels, hΓ.rot_ne d]

/-- A slide keeps the labels of the other darts. -/
theorem slideLabels_of_ne {dir : E → D} (s : A) {d d' : D} (ℓ : D → A) (h : d' ≠ d)
    (h' : d' ≠ Γ.rot d) : slideLabels Γ dir s d ℓ d' = ℓ d' := by
  simp [slideLabels, h, h']

/-- A slide keeps the balance at the vertex where it takes place. -/
theorem isBalancedAt_slideLabels (hΓ : Γ.IsTrivalent) {r d : D} (hr : Γ.IsRoot b.1 r)
    (hv : Γ.vert r = Γ.vert d) (s : A) {ℓ : D → A} (hℓ : IsBalancedAt Γ b.1 ℓ r) :
    IsBalancedAt Γ b.1 (slideLabels Γ b.1 s d ℓ) r := by
  have h3 := hΓ.rot_rot_rot d
  have e1 := slideLabels_self Γ hΓ (dir := b.1) s d ℓ
  have e2 := slideLabels_rot Γ hΓ (dir := b.1) s d ℓ
  have e3 := slideLabels_of_ne Γ (dir := b.1) s ℓ (hΓ.rot_rot_ne d) (hΓ.rot_rot_ne_rot d)
  obtain ⟨hA, hB⟩ := hr
  rw [IsBalancedAt, CombinatorialMapB.firstLeg, CombinatorialMapB.secondLeg] at hℓ ⊢
  by_cases o0 : b.1 (Γ.edge d) = d <;>
    by_cases o1 : b.1 (Γ.edge (Γ.rot d)) = Γ.rot d <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with rfl | rfl | rfl <;>
    simp_all [flow] <;> abel

/-- The column of a slide in lifted labels: the state of the vertex and the junction at the
counterclockwise side of `d` go to those of the slid labels, the junction now at the clockwise
side of `rot d`, with the ratio of the new weights to the old ones. -/
theorem slideMatrix_apply_state (hΓ : Γ.IsTrivalent) {r d : D} (hr : Γ.IsRoot b.1 r)
    (hv : Γ.vert r = Γ.vert d) (s : A) {ℓ : D → A} (hℓ : IsBalancedAt Γ b.1 ℓ r)
    (Z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    T.slideMatrix Γ b (K.proj s) d Z
        (K.vertexState Γ b.1 ℓ r, K.junctionState Γ b.1 d true s (ℓ d)) =
      if Z = (K.vertexState Γ b.1 (slideLabels Γ b.1 s d ℓ) r,
          K.junctionState Γ b.1 (Γ.rot d) false s (slideLabels Γ b.1 s d ℓ (Γ.rot d))) then
        ((K.vertexWeight Γ b.1 (slideLabels Γ b.1 s d ℓ) r *
            K.junctionWeight Γ b.1 (Γ.rot d) false s (slideLabels Γ b.1 s d ℓ (Γ.rot d)) /
          (K.vertexWeight Γ b.1 ℓ r * K.junctionWeight Γ b.1 d true s (ℓ d)) : Circle) : ℂ)
      else 0 := by
  have h3 := hΓ.rot_rot_rot d
  have e1 := slideLabels_self Γ hΓ (dir := b.1) s d ℓ
  have e2 := slideLabels_rot Γ hΓ (dir := b.1) s d ℓ
  have e3 := slideLabels_of_ne Γ (dir := b.1) s ℓ (hΓ.rot_rot_ne d) (hΓ.rot_rot_ne_rot d)
  have hne : ∀ r', Γ.vert r' = Γ.vert d → r' ≠ r → ¬ Γ.IsRoot b.1 r' := fun r' h1 h2 h =>
    h2 (b.2.isRoot_unique hΓ (h1.trans hv.symm) h hr)
  obtain ⟨hA, hB⟩ := hr
  unfold PointedLift.vertexState PointedLift.junctionState PointedLift.vertexWeight
    PointedLift.junctionWeight junctionArms CombinatorialMapB.firstLeg CombinatorialMapB.secondLeg
  rw [IsBalancedAt, CombinatorialMapB.firstLeg, CombinatorialMapB.secondLeg] at hℓ
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with rfl | rfl | rfl
  · have o2 : b.1 (Γ.edge (Γ.rot r)) = Γ.rot r ↔ ¬ b.1 (Γ.edge r) = r := by tauto
    by_cases ho : b.1 (Γ.edge r) = r
    · have ho1 : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := fun h => o2.1 h ho
      simp only [ho, ho1, if_true, if_false, cond, flow, e2, e3, ← sub_eq_add_neg] at hℓ ⊢
      rw [hℓ, K.slideMatrix_root_out Γ b ⟨hA, hB⟩ ho]
      congr 2
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ac_rfl
    · have ho1 : b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := o2.2 ho
      simp only [ho, ho1, if_true, if_false, cond, flow, e2, e3, add_sub_cancel_right]
        at hℓ ⊢
      rw [hℓ, K.slideMatrix_root_in Γ b ⟨hA, hB⟩ ho]
      congr 2
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
  · have hd : ¬ Γ.IsRoot b.1 d := hne d rfl (hΓ.rot_ne d).symm
    have o0 : b.1 (Γ.edge d) = d ↔ ¬ b.1 (Γ.edge (Γ.rot d)) = Γ.rot d := by
      rw [h3] at hB; tauto
    by_cases ho : b.1 (Γ.edge d) = d
    · have ho1 : ¬ b.1 (Γ.edge (Γ.rot d)) = Γ.rot d := o0.1 ho
      simp only [ho, ho1, h3, if_true, if_false, cond, flow, e1, e2, e3, ← sub_eq_add_neg]
        at hℓ ⊢
      rw [hℓ, K.slideMatrix_next_root_out Γ b hd ⟨hA, hB⟩ ho]
    · have ho1 : b.1 (Γ.edge (Γ.rot d)) = Γ.rot d := by tauto
      simp only [ho, ho1, h3, if_true, if_false, cond, flow, e1, e2, e3, sub_neg_eq_add,
        add_sub_cancel_right] at hℓ ⊢
      rw [hℓ, K.slideMatrix_next_root_in Γ b hd ⟨hA, hB⟩ ho]
      congr 2
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ac_rfl
  · have hd : ¬ Γ.IsRoot b.1 d := hne d rfl (hΓ.rot_rot_ne d).symm
    have hd1 : ¬ Γ.IsRoot b.1 (Γ.rot d) :=
      hne _ (Γ.vert_rot_apply d) (hΓ.rot_rot_ne_rot d).symm
    rw [h3] at hA
    rw [h3] at hB
    by_cases ho : b.1 (Γ.edge d) = d
    · have ho2 : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d) := fun h => hA.1 h ho
      have ho1 : b.1 (Γ.edge (Γ.rot d)) = Γ.rot d := by tauto
      simp only [ho, ho1, ho2, h3, if_true, if_false, cond, flow, e1, e2,
        add_sub_cancel_right] at hℓ ⊢
      rw [K.slideMatrix_legs_out Γ b hd hd1 ho]
      congr 2
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    · have ho2 : b.1 (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d) := hA.2 ho
      have ho1 : ¬ b.1 (Γ.edge (Γ.rot d)) = Γ.rot d := by tauto
      simp only [ho, ho1, ho2, h3, if_true, if_false, cond, flow, e1, e2,
        sub_neg_eq_add, ← sub_eq_add_neg] at hℓ ⊢
      rw [K.slideMatrix_legs_in Γ b hd hd1 ho]
      congr 2
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ac_rfl

end PointedLift

end LatticeConjectures
