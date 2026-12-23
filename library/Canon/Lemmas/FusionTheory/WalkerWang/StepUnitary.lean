/-
The steps of the end of a string are isometries on the pairs that fit.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.FusionWalk

/-!
# The steps of an end are unitary

The matrix of a slide or a swing is a sum of blocks, one for each choice of the labels outside the
end. At a splitting vertex each block is an F-matrix or an exchange, so it is unitary. At a fusion
vertex the block of a slide carries ratios of quantum dimensions; bent to the dual string it is
the matrix of a step at a splitting vertex, so it is unitary as well.

## Main results

* `FusionTheory.conjTranspose_mul_localStep_inr_apply`,
  `FusionTheory.conjTranspose_mul_slideMatrix_apply`: the columns at pairs that fit are
  orthonormal.
-/

namespace FusionTheory

open CombinatorialMapB Matrix SplittingVertex

universe u

section SumSingle

variable {X ι : Type*} [DecidableEq X] [Fintype ι] {A C : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, Fintype (C i)] (f : ∀ i, A i → X) (g : ∀ i, C i → X) (c : ∀ i, C i → A i → ℂ)
  {N : Matrix X X ℂ} (hN : N = ∑ i, ∑ r, ∑ l, Matrix.single (f i l) (g i r) (c i r l))
include hN

/-- An entry of a sum of blocks, at a column of a block. -/
theorem apply_eq_sum_of_eq_sum_single (hg : Function.Injective fun t : Σ i, C i => g t.1 t.2)
    (i : ι) (r : C i) (y : X) : N y (g i r) = ∑ l, if f i l = y then c i r l else 0 := by
  simp only [hN, Matrix.sum_apply, Matrix.single_apply]
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single r]
  · exact Finset.sum_congr rfl fun l _ => if_congr (and_iff_left rfl) rfl rfl
  · exact fun r' hr' => Finset.sum_eq_zero fun l _ => if_neg fun h' =>
      hr' (eq_of_heq (Sigma.mk.inj (hg (a₁ := ⟨i, r'⟩) (a₂ := ⟨i, r⟩) h'.2)).2)
  · exact fun i' hi' => Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun l _ =>
      if_neg fun h' => hi' (congrArg Sigma.fst (hg (a₁ := ⟨i', r'⟩) (a₂ := ⟨i, r⟩) h'.2))

/-- An entry of a sum of blocks, at a row and a column of one block. -/
theorem apply_of_eq_sum_single (hf : Function.Injective fun t : Σ i, A i => f t.1 t.2)
    (hg : Function.Injective fun t : Σ i, C i => g t.1 t.2) (i : ι) (r : C i) (l : A i) :
    N (f i l) (g i r) = c i r l := by
  rw [apply_eq_sum_of_eq_sum_single f g c hN hg, Fintype.sum_eq_single l, if_pos rfl]
  exact fun l' hl' => if_neg fun h' =>
    hl' (eq_of_heq (Sigma.mk.inj (hf (a₁ := ⟨i, l'⟩) (a₂ := ⟨i, l⟩) h')).2)

end SumSingle

/-- A matrix that is a sum of blocks, with columns `g` and rows `f`, has orthonormal columns at
`g` when every block has. -/
theorem conjTranspose_mul_apply_of_eq_sum_single {X ι : Type*} [Fintype X] [DecidableEq X]
    [Fintype ι] {A C : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (f : ∀ i, A i → X) (g : ∀ i, C i → X)
    (hf : Function.Injective fun t : Σ i, A i => f t.1 t.2)
    (hg : Function.Injective fun t : Σ i, C i => g t.1 t.2) (c : ∀ i, C i → A i → ℂ)
    {N : Matrix X X ℂ} (hN : N = ∑ i, ∑ r, ∑ l, Matrix.single (f i l) (g i r) (c i r l))
    (h : ∀ i r r', ∑ l, star (c i r l) * c i r' l = if r = r' then 1 else 0) (i : ι) (r : C i)
    (x : X) : (Nᴴ * N) (g i r) x = if g i r = x then 1 else 0 := by
  classical
  have hcol := apply_eq_sum_of_eq_sum_single f g c hN hg i r
  have hrow : ∀ l, N (f i l) x = ∑ r', if g i r' = x then c i r' l else 0 := fun l => by
    simp only [hN, Matrix.sum_apply, Matrix.single_apply]
    rw [Fintype.sum_eq_single i]
    · refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Fintype.sum_eq_single l]
      · exact if_congr (and_iff_right rfl) rfl rfl
      · exact fun l' hl' => if_neg fun h' =>
          hl' (eq_of_heq (Sigma.mk.inj (hf (a₁ := ⟨i, l'⟩) (a₂ := ⟨i, l⟩) h'.1)).2)
    · exact fun i' hi' => Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun l' _ =>
        if_neg fun h' => hi' (congrArg Sigma.fst (hf (a₁ := ⟨i', l'⟩) (a₂ := ⟨i, l⟩) h'.1))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hcol, star_sum, Finset.sum_mul,
    apply_ite star, star_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, hrow, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  calc ∑ r', ∑ l, (if g i r' = x then star (c i r l) * c i r' l else 0)
      = ∑ r', if g i r' = x then if r = r' then (1 : ℂ) else 0 else 0 := by
        refine Finset.sum_congr rfl fun r' _ => ?_
        by_cases hx : g i r' = x <;> simp only [hx, if_true, if_false, Finset.sum_const_zero, h]
    _ = _ := by
        rw [Fintype.sum_eq_single r fun r' hr' => by simp [Ne.symm hr'], if_pos rfl]

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {s : M}

/-- The exchanges of a swing have orthonormal columns at the junctions of the string. -/
theorem conjTranspose_mul_crossMatrix_apply (d : D) (top back : Bool) (j j₀ : Σ a b c, T.V a b c)
    (hj : T.stringLabel Γ b (d, false) j = s) :
    ((T.crossMatrix B Γ b s d top back)ᴴ * T.crossMatrix B Γ b s d top back) j j₀ =
      if j = j₀ then 1 else 0 := by
  obtain ⟨j₁, j₂, j₃, ψ⟩ := j
  by_cases ho : b.1 (Γ.edge d) = d
  · obtain rfl : j₂ = s := by simpa [stringLabel, ho] using hj
    refine conjTranspose_mul_apply_of_eq_sum_single (ι := M × M)
      (N := T.crossMatrix B Γ b j₂ d top back)
      (A := fun i => T.V j₂ i.1 i.2) (C := fun i => T.V i.1 j₂ i.2)
      (fun i ψ' => ⟨j₂, i.1, i.2, ψ'⟩) (fun i ψ => ⟨i.1, j₂, i.2, ψ⟩) ?_ ?_
      (fun i ψ ψ' => if top then star (B.R j₂ i.1 i.2 ψ' ψ) else B.R i.1 j₂ i.2 ψ ψ')
      (by simp only [crossMatrix, if_pos ho, Fintype.sum_prod_type]) (fun i φ φ' => ?_) (j₁, j₃)
      ψ j₀
    · rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h
      cases h
      rfl
    · rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h
      cases h
      rfl
    · cases top
      · have := congrFun (congrFun (B.R_mul_conjTranspose i.1 j₂ i.2) φ') φ
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
        simpa [mul_comm, eq_comm] using this
      · have := congrFun (congrFun (B.conjTranspose_mul_R j₂ i.1 i.2) φ') φ
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
        simpa [mul_comm, eq_comm] using this
  · obtain rfl : j₁ = s := by simpa [stringLabel, ho] using hj
    refine conjTranspose_mul_apply_of_eq_sum_single (ι := M × M)
      (N := T.crossMatrix B Γ b j₁ d top back)
      (A := fun i => T.V i.1 j₁ i.2) (C := fun i => T.V j₁ i.1 i.2)
      (fun i ψ' => ⟨i.1, j₁, i.2, ψ'⟩) (fun i ψ => ⟨j₁, i.1, i.2, ψ⟩) ?_ ?_
      (fun i ψ ψ' => (if top then B.R j₁ i.1 i.2 ψ ψ' else star (B.R i.1 j₁ i.2 ψ' ψ)) *
        (if back then if top then T.topologicalSpin B j₁ else star (T.topologicalSpin B j₁)
          else 1))
      (by simp only [crossMatrix, if_neg ho, Fintype.sum_prod_type]) (fun i φ φ' => ?_) (j₂, j₃)
      ψ j₀
    · rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h
      cases h
      rfl
    · rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h
      cases h
      rfl
    · set θ : ℂ := if back then if top then T.topologicalSpin B j₁
        else star (T.topologicalSpin B j₁) else 1 with hθ
      have hu : star θ * θ = 1 := by
        cases back <;> cases top <;> simp only [hθ, if_true, if_false, star_star, star_one,
          one_mul, Bool.false_eq_true]
        · rw [mul_comm]
          exact B.star_topologicalSpin_mul j₁
        · exact B.star_topologicalSpin_mul j₁
      simp only [star_mul', mul_mul_mul_comm _ (star θ) _ θ, hu, mul_one]
      cases top
      · have := congrFun (congrFun (B.conjTranspose_mul_R i.1 j₁ i.2) φ') φ
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
        simpa [mul_comm, eq_comm] using this
      · have := congrFun (congrFun (B.R_mul_conjTranspose j₁ i.1 i.2) φ') φ
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
        simpa [mul_comm, eq_comm] using this

/-- The columns of a swing at pairs that fit are orthonormal. -/
theorem conjTranspose_mul_localStep_inr_apply {d : D} (top back : Bool)
    {x : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)} (hx : T.Fits Γ b s (d, false) x)
    (x₀ : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    ((T.localStep B Γ b s (Sum.inr (d, top, back)))ᴴ *
        T.localStep B Γ b s (Sum.inr (d, top, back))) x x₀ = if x = x₀ then 1 else 0 := by
  obtain ⟨y, j⟩ := x
  obtain ⟨y₀, j₀⟩ := x₀
  have h := conjTranspose_mul_crossMatrix_apply (B := B) d top back j j₀ hx.1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h ⊢
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single y fun y' hy' => by simp [localStep, hy']]
  by_cases hy : y = y₀
  · subst hy
    simpa [localStep] using h
  · simp [localStep, hy]

namespace FusionVertex

variable (hΓ : Γ.IsTrivalent) {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r)

/-- The translation is unitary, on the columns. -/
theorem conjTranspose_mul_bendTree {s' : M} (q : T.V s' s T.one) :
    ∀ (P : Pos) (u a c : M), (bendTree q P u a c)ᴴ * bendTree q P u a c = 1
  | (.root, true), u, _, _ => ((congrArg (· * _) (conjTranspose_onJunction _)).trans
      ((onJunction_mul_onJunction _ _).trans ((congrArg onJunction (funext fun d =>
        T.conjTranspose_mul_junctionLeft q u d)).trans onJunction_one))).trans (by congr!)
  | (.root, false), u, _, _ => ((congrArg (· * _) (conjTranspose_onJunction _)).trans
      ((onJunction_mul_onJunction _ _).trans ((congrArg onJunction (funext fun d =>
        T.conjTranspose_mul_junctionRight q u d)).trans onJunction_one))).trans (by congr!)
  | (.fst, true), _, a, _ => ((congrArg (· * _) (conjTranspose_onJunction _)).trans
      ((onJunction_mul_onJunction _ _).trans ((congrArg onJunction (funext fun d =>
        T.conjTranspose_mul_junctionLeft q d a)).trans onJunction_one))).trans (by congr!)
  | (.fst, false), _, a, _ => ((congrArg (· * _) (conjTranspose_onJunction _)).trans
      ((onJunction_mul_onJunction _ _).trans ((congrArg onJunction (funext fun d =>
        T.conjTranspose_mul_junctionRight q d a)).trans onJunction_one))).trans (by congr!)
  | (.snd, true), _, _, c => ((congrArg (· * _) (conjTranspose_onJunction _)).trans
      ((onJunction_mul_onJunction _ _).trans ((congrArg onJunction (funext fun d =>
        T.conjTranspose_mul_junctionLeft q d c)).trans onJunction_one))).trans (by congr!)
  | (.snd, false), _, _, c => ((congrArg (· * _) (conjTranspose_onJunction _)).trans
      ((onJunction_mul_onJunction _ _).trans ((congrArg onJunction (funext fun d =>
        T.conjTranspose_mul_junctionRight q d c)).trans onJunction_one))).trans (by congr!)

omit [Fintype D] [DecidableEq D] in
/-- Trees with the same state and junction are equal. -/
theorem place_injective : ∀ {P : Pos} {u a c : M},
    Function.Injective (place T s : Tree T s P u a c → _)
  | (.root, true), _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h => by cases h; rfl
  | (.root, false), _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h => by cases h; rfl
  | (.fst, true), _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h => by cases h; rfl
  | (.fst, false), _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h => by cases h; rfl
  | (.snd, true), _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h => by cases h; rfl
  | (.snd, false), _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, h => by cases h; rfl

include hΓ hr ho

/-- The columns of a slide at a fusion vertex are orthonormal at pairs that fit. -/
theorem conjTranspose_mul_slide_apply (B : T.Braiding) {d : D} (l : Leg)
    (hl : mirrorStep Γ r (.slide l) = Sum.inl d)
    (ht : seenPos Γ r (Step.slide l).tgt = (d, true))
    (hs : seenPos Γ r (Step.slide l).src = (Γ.rot d, false))
    {x : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)} (hx : T.Fits Γ b s (d, true) x)
    (x₀ : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    ((T.slideMatrix Γ b s d)ᴴ * T.slideMatrix Γ b s d) x x₀ = if x = x₀ then 1 else 0 := by
  have hvd : Γ.vert d = Γ.vert r := by
    cases l <;> obtain rfl := Sum.inl.inj hl <;>
      simp only [Γ.vert_rot_apply]
  obtain ⟨u, hu⟩ : ∃ u, T.frameLabel Γ b (d, true) x r = u := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, T.frameLabel Γ b (d, true) x (Γ.rot r) = a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, T.frameLabel Γ b (d, true) x (Γ.rot (Γ.rot r)) = c := ⟨_, rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t : Tree T s (Step.slide l).tgt u a c, place T s t = x :=
    exists_place_eq hΓ hr ho (ht.symm ▸ hx) (u, a, c) (ht.symm ▸ hu) (ht.symm ▸ ha) (ht.symm ▸ hc)
  set N := ((T.slideMatrix Γ b s d).submatrix (place T s) (place T s) :
    Matrix (Tree T s (Step.slide l).src u a c) (Tree T s (Step.slide l).tgt u a c) ℂ) with hN
  have key : N * bendTree (T.cupRev s) (Step.slide l).tgt u a c =
      bendTree (T.cupRev s) (Step.slide l).src u a c *
        (Step.slide l).coeff B (T.dual s) u a c := by
    have h := localStep_mul_bendTree B hΓ hr ho (T.cupRev s) u a c (.slide l)
    rw [hl] at h
    exact h.trans ((congrArg (· • _) (show stepScalar B s (.slide l) = 1 by cases l <;> rfl)).trans
      (one_smul ℂ _))
  have hu' : Nᴴ * N = 1 := by
    have hN' : N = bendTree (T.cupRev s) (Step.slide l).src u a c *
        (Step.slide l).coeff B (T.dual s) u a c *
          (bendTree (T.cupRev s) (Step.slide l).tgt u a c)ᴴ := by
      rw [← key, Matrix.mul_assoc, bendTree_mul_conjTranspose, Matrix.mul_one]
    have hcoeff : ((Step.slide l).coeff B (T.dual s) u a c)ᴴ *
        (Step.slide l).coeff B (T.dual s) u a c = 1 := by
      simpa [Walk.coeff] using
        (Walk.cons (.slide l) (.nil _)).conjTranspose_mul_coeff B (s := T.dual s) (u := u) (a := a)
          (b := c)
    rw [hN', conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (bendTree (T.cupRev s) (Step.slide l).src u a c)ᴴ,
      conjTranspose_mul_bendTree, Matrix.one_mul, ← Matrix.mul_assoc _ᴴ, hcoeff, Matrix.one_mul,
      bendTree_mul_conjTranspose]
  have hsupp : ∀ y, T.slideMatrix Γ b s d y (place T s t) ≠ 0 →
      ∃ t' : Tree T s (Step.slide l).src u a c, place T s t' = y := by
    intro y hy
    obtain ⟨-, hfy, hfr⟩ := fits_of_slideMatrix_ne_zero hΓ hy
    refine exists_place_eq hΓ hr ho (hs.symm ▸ hfy) (u, a, c) ?_ ?_ ?_ <;> rw [hs]
    · rw [hfr r hvd.symm, hu]
    · rw [hfr _ (by rw [Γ.vert_rot_apply, hvd]), ha]
    · rw [hfr _ (by rw [Γ.vert_rot_apply, Γ.vert_rot_apply, hvd]), hc]
  rw [Matrix.mul_apply, ← Fintype.sum_of_injective (place T s) place_injective
    (fun t' : Tree T s (Step.slide l).src u a c =>
      (T.slideMatrix Γ b s d)ᴴ (place T s t) (place T s t') *
        T.slideMatrix Γ b s d (place T s t') x₀) _ (fun y hy => ?_) fun _ => rfl]
  · by_cases hx₀ : ∃ t₀ : Tree T s (Step.slide l).tgt u a c, place T s t₀ = x₀
    · obtain ⟨t₀, rfl⟩ := hx₀
      have h := congrFun (congrFun hu' t) t₀
      simpa [hN, Matrix.mul_apply, Matrix.one_apply, place_injective.eq_iff] using h
    · rw [if_neg fun h => hx₀ ⟨t, h⟩]
      refine Finset.sum_eq_zero fun t' _ => ?_
      by_contra hne
      obtain ⟨hfx, -, hfr⟩ := fits_of_slideMatrix_ne_zero hΓ (right_ne_zero_of_mul hne)
      obtain ⟨-, gu, ga, gc⟩ := fits_place hΓ hr ho t'
      rw [hs] at gu ga gc
      refine hx₀ (exists_place_eq hΓ hr ho (ht.symm ▸ hfx) (u, a, c) ?_ ?_ ?_) <;> rw [ht]
      · rw [← hfr r hvd.symm, gu]
      · rw [← hfr _ (by rw [Γ.vert_rot_apply, hvd]), ga]
      · rw [← hfr _ (by rw [Γ.vert_rot_apply, Γ.vert_rot_apply, hvd]), gc]
  · by_contra hne
    refine hy (hsupp y fun h0 => hne ?_)
    rw [Matrix.conjTranspose_apply, h0, star_zero, zero_mul]

end FusionVertex

variable (hΓ : Γ.IsTrivalent) {d : D} {x : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
  (hx : T.Fits Γ b s (d, true) x) (x₀ : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
include hx

/-- The columns of a slide from a root that comes in are orthonormal at pairs that fit. -/
theorem conjTranspose_mul_slideMatrix_apply_root (hr : Γ.IsRoot b.1 d)
    (ho : ¬ b.1 (Γ.edge d) = d) :
    ((T.slideMatrix Γ b s d)ᴴ * T.slideMatrix Γ b s d) x x₀ = if x = x₀ then 1 else 0 := by
  obtain ⟨⟨y₁, y₂, y₃, φ⟩, ⟨j₁, j₂, j₃, ψ⟩⟩ := x
  obtain ⟨hjs, hjy⟩ := hx
  simp [stringLabel, innerLabel, stateLabel, hr, ho] at hjs hjy
  obtain ⟨rfl, rfl⟩ : j₂ = s ∧ j₁ = y₃ := ⟨hjs, hjy⟩
  refine conjTranspose_mul_apply_of_eq_sum_single (ι := M × M × M)
    (N := T.slideMatrix Γ b j₂ d)
    (A := fun i => Σ b₁, T.V i.1 b₁ i.2.2 × T.V i.2.1 j₂ b₁)
    (C := fun i => Σ c₁, T.V i.1 i.2.1 c₁ × T.V c₁ j₂ i.2.2)
    (fun i r => (⟨i.1, r.1, i.2.2, r.2.1⟩, ⟨i.2.1, j₂, r.1, r.2.2⟩))
    (fun i l => (⟨i.1, i.2.1, l.1, l.2.1⟩, ⟨l.1, j₂, i.2.2, l.2.2⟩)) ?_ ?_
    (fun i l r => T.F i.1 i.2.1 j₂ i.2.2 l r)
    (by simp only [slideMatrix, if_pos hr, if_neg ho, Fintype.sum_prod_type])
    (fun i l l' => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
      ((T.F_mul_star i.1 i.2.1 j₂ i.2.2 l' l).trans (if_congr eq_comm rfl rfl)))
    (y₁, y₂, j₃) ⟨j₁, φ, ψ⟩ x₀
  · rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h
    cases h
    rfl
  · rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h
    cases h
    rfl

include hΓ

/-- The columns of a slide to a root that comes in are orthonormal at pairs that fit. -/
theorem conjTranspose_mul_slideMatrix_apply_rot (hr : Γ.IsRoot b.1 (Γ.rot d))
    (ho : ¬ b.1 (Γ.edge (Γ.rot d)) = Γ.rot d) :
    ((T.slideMatrix Γ b s d)ᴴ * T.slideMatrix Γ b s d) x x₀ = if x = x₀ then 1 else 0 := by
  have r0 : ¬ Γ.IsRoot b.1 d := fun h =>
    hΓ.rot_ne d (b.2.isRoot_unique hΓ (Γ.vert_rot_apply d) hr h)
  have od : b.1 (Γ.edge d) = d := by
    have hB := hr.2
    rw [hΓ.rot_rot_rot] at hB
    exact not_not.1 fun h => ho (hB.2 h)
  obtain ⟨⟨y₁, y₂, y₃, φ⟩, ⟨j₁, j₂, j₃, ψ⟩⟩ := x
  obtain ⟨hjs, hjy⟩ := hx
  simp [stringLabel, innerLabel, stateLabel, r0, hr, od] at hjs hjy
  obtain ⟨rfl, rfl⟩ : j₁ = s ∧ j₃ = y₁ := ⟨hjs, hjy⟩
  refine conjTranspose_mul_apply_of_eq_sum_single (ι := M × M × M)
    (N := T.slideMatrix Γ b j₁ d)
    (A := fun i => Σ c₁, T.V j₁ c₁ i.2.2 × T.V i.1 i.2.1 c₁)
    (C := fun i => Σ a₁, T.V j₁ i.1 a₁ × T.V a₁ i.2.1 i.2.2)
    (fun i r => (⟨i.1, i.2.1, r.1, r.2.2⟩, ⟨j₁, r.1, i.2.2, r.2.1⟩))
    (fun i l => (⟨l.1, i.2.1, i.2.2, l.2.2⟩, ⟨j₁, i.1, l.1, l.2.1⟩)) ?_ ?_
    (fun i l r => T.F j₁ i.1 i.2.1 i.2.2 l r)
    (by simp only [slideMatrix, if_neg r0, if_pos hr, if_pos od, Fintype.sum_prod_type])
    (fun i l l' => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
      ((T.F_mul_star j₁ i.1 i.2.1 i.2.2 l' l).trans (if_congr eq_comm rfl rfl)))
    (j₂, y₂, y₃) ⟨j₃, ψ, φ⟩ x₀
  · rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h
    cases h
    rfl
  · rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h
    cases h
    rfl

/-- The columns of a slide between the legs under a root that comes in are orthonormal at pairs
that fit. -/
theorem conjTranspose_mul_slideMatrix_apply_legs (hr : Γ.IsRoot b.1 (Γ.rot (Γ.rot d)))
    (ho : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d)) :
    ((T.slideMatrix Γ b s d)ᴴ * T.slideMatrix Γ b s d) x x₀ = if x = x₀ then 1 else 0 := by
  have r0 : ¬ Γ.IsRoot b.1 d := fun h => hΓ.rot_rot_ne d
    (b.2.isRoot_unique hΓ ((Γ.vert_rot_apply _).trans (Γ.vert_rot_apply d)) hr h)
  have r1 : ¬ Γ.IsRoot b.1 (Γ.rot d) := fun h => hΓ.rot_rot_ne_rot d
    (b.2.isRoot_unique hΓ (Γ.vert_rot_apply _) hr h)
  have od : b.1 (Γ.edge d) = d := by
    have hA := hr.1
    rw [hΓ.rot_rot_rot] at hA
    exact not_not.1 fun h => ho (hA.2 h)
  obtain ⟨⟨y₁, y₂, y₃, φ⟩, ⟨j₁, j₂, j₃, ψ⟩⟩ := x
  obtain ⟨hjs, hjy⟩ := hx
  simp [stringLabel, innerLabel, stateLabel, r0, r1, od] at hjs hjy
  obtain ⟨rfl, rfl⟩ : j₁ = s ∧ j₃ = y₂ := ⟨hjs, hjy⟩
  refine conjTranspose_mul_apply_of_eq_sum_single (ι := M × M × M)
    (N := T.slideMatrix Γ b j₁ d)
    (A := fun i => Σ a₁, T.V i.1 j₁ a₁ × T.V a₁ i.2.1 i.2.2)
    (C := fun i => Σ b₁, T.V i.1 b₁ i.2.2 × T.V j₁ i.2.1 b₁)
    (fun i l => (⟨l.1, i.2.1, i.2.2, l.2.2⟩, ⟨i.1, j₁, l.1, l.2.1⟩))
    (fun i r => (⟨i.1, r.1, i.2.2, r.2.1⟩, ⟨j₁, i.2.1, r.1, r.2.2⟩)) ?_ ?_
    (fun i r l => star (T.F i.1 j₁ i.2.1 i.2.2 l r))
    (by simp only [slideMatrix, if_neg r0, if_neg r1, if_pos od, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    (fun i r r' => (Finset.sum_congr rfl fun _ _ => by rw [star_star]; exact mul_comm _ _).trans
      ((T.star_F_mul i.1 j₁ i.2.1 i.2.2 r' r).trans (if_congr eq_comm rfl rfl)))
    (y₁, j₂, y₃) ⟨j₃, φ, ψ⟩ x₀
  · rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h
    cases h
    rfl
  · rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h
    cases h
    rfl

/-- The columns of a slide at pairs that fit are orthonormal. -/
theorem conjTranspose_mul_slideMatrix_apply (B : T.Braiding) :
    ((T.slideMatrix Γ b s d)ᴴ * T.slideMatrix Γ b s d) x x₀ = if x = x₀ then 1 else 0 := by
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert d)
  have h3 := hΓ.rot_rot_rot d
  by_cases ho : b.1 (Γ.edge r) = r
  · rcases hΓ.eq_or_eq_or_eq_of_vert_eq hrv with rfl | rfl | rfl
    · exact FusionVertex.conjTranspose_mul_slide_apply hΓ hr ho B .fst rfl rfl rfl hx x₀
    · refine FusionVertex.conjTranspose_mul_slide_apply hΓ hr ho B .root ?_ ?_ ?_ hx x₀ <;>
        simp [FusionVertex.mirrorStep, Step.src, Step.tgt, FusionVertex.seenPos,
          FusionVertex.dart, h3]
    · refine FusionVertex.conjTranspose_mul_slide_apply hΓ hr ho B .snd ?_ ?_ ?_ hx x₀ <;>
        simp [FusionVertex.mirrorStep, Step.src, Step.tgt, FusionVertex.seenPos,
          FusionVertex.dart, h3]
  · rcases hΓ.eq_or_eq_or_eq_of_vert_eq hrv with rfl | rfl | rfl
    · exact conjTranspose_mul_slideMatrix_apply_root hx x₀ hr ho
    · exact conjTranspose_mul_slideMatrix_apply_rot hΓ hx x₀ hr ho
    · exact conjTranspose_mul_slideMatrix_apply_legs hΓ hx x₀ hr ho

end FusionTheory
