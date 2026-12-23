import Canon.Lemmas.GarsideBaxter.NonCrossing.Compatible
import Mathlib.Data.Fintype.Powerset

/-!
# Intersections of non-crossing subspaces

A subspace is saturated when the compatible set of every non-negative combination of its positive
roots lies in it. The span of a triangular simple system is saturated, an intersection of
saturated subspaces is saturated, and the roots in a saturated subspace have a triangular basis.
Hence two non-crossing subspaces have a greatest common one, which is the meet in the lattice of
non-crossing partitions.

* `GarsideBaxter.NonCrossing.IsSaturated`: saturated subspaces.
* `GarsideBaxter.NonCrossing.IsPositiveSystem.isSaturated_span`: spans of simple systems.
* `GarsideBaxter.NonCrossing.IsPositiveSystem.exists_triangular_spanning`: the triangular basis.
-/

namespace GarsideBaxter.NonCrossing

open Matrix

variable {B : Type*} [Fintype B] [DecidableEq B] {A : Matrix B B ℝ} {R : Set (B → ℝ)}
  {l : List B} {x y : B → ℝ}

omit [Fintype B] [DecidableEq B] in
/-- The Euler form is additive on the left. -/
theorem wordForm_add_left (x x' y : B → ℝ) :
    ∀ l : List B, wordForm A l (x + x') y = wordForm A l x y + wordForm A l x' y
  | [] => by simp [wordForm]
  | s :: t => by simp [wordForm, wordForm_add_left x x' y t]; ring

omit [Fintype B] [DecidableEq B] in
/-- The Euler form is homogeneous on the left. -/
theorem wordForm_smul_left (c : ℝ) (x y : B → ℝ) :
    ∀ l : List B, wordForm A l (c • x) y = c * wordForm A l x y
  | [] => by simp [wordForm]
  | s :: t => by simp [wordForm, wordForm_smul_left c x y t]; ring

omit [Fintype B] [DecidableEq B] in
/-- The Euler form is additive on the right. -/
theorem wordForm_add_right (x y y' : B → ℝ) :
    ∀ l : List B, wordForm A l x (y + y') = wordForm A l x y + wordForm A l x y'
  | [] => by simp [wordForm]
  | s :: t => by
    simp [wordForm, wordForm_add_right x y y' t, mul_add, List.sum_map_add]
    ring

omit [Fintype B] [DecidableEq B] in
/-- The Euler form is homogeneous on the right. -/
theorem wordForm_smul_right (c : ℝ) (x y : B → ℝ) :
    ∀ l : List B, wordForm A l x (c • y) = c * wordForm A l x y
  | [] => by simp [wordForm]
  | s :: t => by
    simp [wordForm, wordForm_smul_right c x y t, mul_left_comm (A s _) c, List.sum_map_mul_left]
    ring

/-- The Euler form of a word as a bilinear map. -/
noncomputable def wordBilin (A : Matrix B B ℝ) (l : List B) :
    (B → ℝ) →ₗ[ℝ] (B → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (wordForm A l) (fun x x' y => wordForm_add_left x x' y l)
    (fun c x y => wordForm_smul_left c x y l) (fun x y y' => wordForm_add_right x y y' l)
    (fun c x y => wordForm_smul_right c x y l)

/-- The Euler form of distinct letters symmetrises to the bilinear form on vectors supported in
the word. -/
theorem IsPositiveSystem.wordForm_add_flip (h : IsPositiveSystem A R) :
    ∀ (l : List B), l.Nodup → ∀ {x y : B → ℝ}, IsSupported l x → IsSupported l y →
      wordForm A l x y + wordForm A l y x = x ⬝ᵥ A *ᵥ y
  | [], _, x, y, hx, _ => by
    simp [wordForm, show x = 0 from funext fun k => hx k (by simp)]
  | s :: t, hl, x, y, hx, hy => by
    obtain ⟨hst, ht⟩ := List.nodup_cons.1 hl
    set e : B → ℝ := Pi.single s 1
    have hsupp : ∀ z : B → ℝ, IsSupported (s :: t) z → IsSupported t (z - z s • e) :=
      fun z hz k hk => by
        by_cases hks : k = s
        · subst hks; simp [e]
        · simp [e, hks, hz k (by simp [hks, hk])]
    have hcongr : wordForm A t (x - x s • e) (y - y s • e) = wordForm A t x y ∧
        wordForm A t (y - y s • e) (x - x s • e) = wordForm A t y x := by
      have hne : ∀ k ∈ t, k ≠ s := fun k hk e' => hst (e' ▸ hk)
      constructor <;>
        exact wordForm_congr t (fun k hk => by simp [e, hne k hk])
          (fun k hk => by simp [e, hne k hk])
    have hrec := h.wordForm_add_flip t ht (hsupp x hx) (hsupp y hy)
    rw [hcongr.1, hcongr.2] at hrec
    have hc : x ⬝ᵥ A *ᵥ e = (A *ᵥ x) s := by
      simp [e, Matrix.mulVec, dotProduct, Pi.single_apply, h.symm _ s, mul_comm]
    have hee : (A *ᵥ e) s = 2 := by
      simp [e, Matrix.mulVec, dotProduct, Pi.single_apply, h.diag]
    simp only [sub_dotProduct, mulVec_sub, mulVec_smul, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at hrec
    rw [hc] at hrec
    simp only [show ∀ v : B → ℝ, e ⬝ᵥ v = v s from fun v => by simp [e], hee] at hrec
    simp only [wordForm]
    rw [h.row_eq hl hx, h.row_eq hl hy]
    linarith

/-- A root pairs to one with itself. -/
theorem IsPositiveSystem.wordForm_self (h : IsPositiveSystem A R) (hl : l.Nodup) {b : B → ℝ}
    (hb : b ∈ R) (hs : IsSupported l b) : wordForm A l b b = 1 := by
  linarith [h.wordForm_add_flip l hl hs hs, h.norm b hb]

/-- A subspace is saturated when it contains the compatible set of every non-negative combination
of its positive roots. -/
def IsSaturated (A : Matrix B B ℝ) (R : Set (B → ℝ)) (l : List B)
    (U : Submodule ℝ (B → ℝ)) : Prop :=
  ∀ (T : Finset (B → ℝ)) (g : (B → ℝ) → ℝ),
    (∀ b ∈ T, b ∈ R ∧ b ∈ U ∧ IsSupported l b ∧ 0 ≤ g b) →
      ∀ S f, IsDecomposition A R l (∑ b ∈ T, g b • b) S f → ∀ b ∈ S, b ∈ U

omit [Fintype B] [DecidableEq B] in
/-- An intersection of saturated subspaces is saturated. -/
theorem IsSaturated.inf {U U' : Submodule ℝ (B → ℝ)} (hU : IsSaturated A R l U)
    (hU' : IsSaturated A R l U') : IsSaturated A R l (U ⊓ U') := fun T g hT S f hd b hb =>
  ⟨hU T g (fun a ha => let ⟨h1, h2, h3⟩ := hT a ha; ⟨h1, h2.1, h3⟩) S f hd b hb,
    hU' T g (fun a ha => let ⟨h1, h2, h3⟩ := hT a ha; ⟨h1, h2.2, h3⟩) S f hd b hb⟩

/-- The roots in a saturated subspace have a spanning set that is triangular for the Euler
form. -/
theorem IsPositiveSystem.exists_triangular_spanning (h : IsPositiveSystem A R) (hl : l.Nodup)
    (hR : R.Finite) {U : Submodule ℝ (B → ℝ)} (hU : IsSaturated A R l U) :
    ∃ L : List (B → ℝ), L.Nodup ∧ (∀ b ∈ L, b ∈ R ∧ b ∈ U ∧ IsSupported l b) ∧
      L.Pairwise (fun a b => wordForm A l a b = 0) ∧
      ∀ b ∈ R, b ∈ U → IsSupported l b → b ∈ Submodule.span ℝ {a | a ∈ L} := by
  have key : ∀ (m : List (B → ℝ)), (∀ b ∈ m, b ∈ R ∧ b ∈ U ∧ IsSupported l b) →
      ∀ (T : Finset (B → ℝ)) (g : (B → ℝ) → ℝ),
        (∀ b ∈ T, b ∈ R ∧ b ∈ U ∧ IsSupported l b ∧ 0 ≤ g b) →
        ∃ (S : Finset (B → ℝ)) (f : (B → ℝ) → ℝ) (y : B → ℝ),
          IsDecomposition A R l y S f ∧ (∀ b ∈ S, b ∈ U) ∧
          ∑ b ∈ T, g b • b ∈ Submodule.span ℝ (S : Set (B → ℝ)) ∧
          ∀ b ∈ m, b ∈ Submodule.span ℝ (S : Set (B → ℝ)) := by
    intro m
    induction m with
    | nil =>
      intro _ T g hT
      obtain ⟨L, -, -, ⟨f, hd⟩, -⟩ := h.hasUniqueDecomposition hl
        (x := ∑ b ∈ T, g b • b) (fun k hk => by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun b hb => by rw [(hT b hb).2.2.1 k hk, mul_zero])
        (Finset.sum_nonneg fun b hb => smul_nonneg (hT b hb).2.2.2 (h.nonneg b (hT b hb).1))
      exact ⟨L.toFinset, f, _, hd, hU T g hT _ f hd, hd.sum_eq ▸ Submodule.sum_mem _ fun b hb =>
        Submodule.smul_mem _ _ (Submodule.subset_span hb), by simp⟩
    | cons v m ih =>
      intro hm T g hT
      obtain ⟨hv, hm⟩ := List.forall_mem_cons.1 hm
      let g' : ℕ → (B → ℝ) → ℝ := fun n b =>
        (if b ∈ T then g b else 0) + if b = v then (n : ℝ) else 0
      have hT' : ∀ n, ∀ b ∈ insert v T, b ∈ R ∧ b ∈ U ∧ IsSupported l b ∧ 0 ≤ g' n b :=
        fun n b hb => by
          have h0 : 0 ≤ g' n b := add_nonneg
            (by split_ifs with hbT; exacts [(hT b hbT).2.2.2, le_rfl]) (by split_ifs <;> simp)
          rcases Finset.mem_insert.1 hb with rfl | hb
          · exact ⟨hv.1, hv.2.1, hv.2.2, h0⟩
          · exact ⟨(hT b hb).1, (hT b hb).2.1, (hT b hb).2.2.1, h0⟩
      have hsum : ∀ n, ∑ b ∈ insert v T, g' n b • b = ∑ b ∈ T, g b • b + (n : ℝ) • v :=
        fun n => by
          simp only [g', add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_insert v T),
            Finset.sum_ite_eq', if_pos (Finset.mem_insert_self v T)]
      choose S f y hd hSU hx hmem using fun n => ih hm (insert v T) (g' n) (hT' n)
      obtain ⟨n, n', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun n =>
        (⟨S n, Finset.mem_powerset.2 fun b hb => hR.mem_toFinset.2 ((hd n).mem b hb)⟩ :
          hR.toFinset.powerset)
      replace heq : S n = S n' := congrArg Subtype.val heq
      have h1 := hx n
      have h2 := hx n'
      rw [hsum] at h1 h2
      rw [← heq] at h2
      have hv' : v ∈ Submodule.span ℝ (S n : Set (B → ℝ)) := by
        have h3 : ((n : ℝ) - n') • v ∈ Submodule.span ℝ (S n : Set (B → ℝ)) := by
          have := Submodule.sub_mem _ h1 h2
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        exact (Submodule.smul_mem_iff _ (sub_ne_zero.2 (by exact_mod_cast hne))).1 h3
      refine ⟨S n, f n, y n, hd n, hSU n, ?_, List.forall_mem_cons.2 ⟨hv', hmem n⟩⟩
      simpa using Submodule.sub_mem _ h1 (Submodule.smul_mem _ (n : ℝ) hv')
  classical
  let Q := hR.toFinset.filter fun b => b ∈ U ∧ IsSupported l b
  obtain ⟨S, f, y, hd, hSU, -, hspan⟩ := key Q.toList
    (fun b hb => by simpa [Q] using hb) ∅ (fun _ => 0) (by simp)
  obtain ⟨L, hLn, hLp, -, huniq⟩ := h.hasUniqueDecomposition hl (x := y) (fun k hk => by
      rw [← hd.sum_eq, Finset.sum_apply]
      exact Finset.sum_eq_zero fun b hb => by simp [hd.supported b hb k hk])
    (hd.sum_eq ▸ Finset.sum_nonneg fun b hb =>
      smul_nonneg (hd.pos b hb).le (h.nonneg b (hd.mem b hb)))
  have hS := huniq S f hd
  refine ⟨L, hLn, fun b hb => ?_, hLp, fun b hb hbU hbs => ?_⟩
  · have hbS : b ∈ S := hS ▸ List.mem_toFinset.2 hb
    exact ⟨hd.mem b hbS, hSU b hbS, hd.supported b hbS⟩
  · have := hspan b (by simp [Q, hb, hbU, hbs])
    rw [hS] at this
    simpa [List.coe_toFinset] using this

section SimpleSystem

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (g : ι → B → ℝ)

/-- The matrix of the bilinear form on a family. -/
noncomputable def gramMatrix (A : Matrix B B ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => g i ⬝ᵥ A *ᵥ g j

/-- The vectors of non-negative coefficients whose combinations of a family are roots. -/
def familyRoots (R : Set (B → ℝ)) : Set (ι → ℝ) :=
  {v | 0 ≤ v ∧ Fintype.linearCombination ℝ g v ∈ R}

omit [DecidableEq B] [LinearOrder ι] in
/-- The bilinear form in the coordinates of a family. -/
theorem dotProduct_gramMatrix (v w : ι → ℝ) :
    v ⬝ᵥ gramMatrix g A *ᵥ w =
      Fintype.linearCombination ℝ g v ⬝ᵥ A *ᵥ Fintype.linearCombination ℝ g w := by
  simp only [Fintype.linearCombination_apply, sum_dotProduct, mulVec_sum, dotProduct_sum,
    smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [dotProduct]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => w i * _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gramMatrix, Matrix.of_apply]
  ring

variable {g}

/-- A family of roots triangular for the Euler form is linearly independent. -/
theorem IsPositiveSystem.injective_linearCombination (h : IsPositiveSystem A R) (hl : l.Nodup)
    (hg : ∀ i, g i ∈ R) (hgs : ∀ i, IsSupported l (g i))
    (htri : ∀ i j, i < j → wordForm A l (g j) (g i) = 0) :
    Function.Injective (Fintype.linearCombination ℝ g) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := not_forall.1 fun h' => hne (funext h')
  obtain ⟨j, hj, hjmin⟩ := (Finset.univ.filter fun j => v j ≠ 0).exists_min_image id
    ⟨i₀, by simp [hi₀]⟩
  have h1 := congrArg (fun z => wordBilin A l z (g j)) hv
  simp only [Fintype.linearCombination_apply, map_sum, map_smul, map_zero, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at h1
  rw [Finset.sum_eq_single j (fun b _ hbj => ?_) (by simp)] at h1
  · simp [wordBilin, h.wordForm_self hl (hg j) (hgs j)] at h1
    exact (Finset.mem_filter.1 hj).2 h1
  · rcases lt_or_gt_of_ne hbj with hlt | hgt
    · have : v b = 0 := by
        by_contra hvb
        exact absurd (hjmin b (by simp [hvb])) (not_le.2 hlt)
      simp [this]
    · simp [wordBilin, htri j b hgt]

/-- The coordinates of a triangular simple system carry a positive system. -/
theorem IsPositiveSystem.familyRoots (h : IsPositiveSystem A R) (hl : l.Nodup)
    (hg : ∀ i, g i ∈ R) (hgs : ∀ i, IsSupported l (g i))
    (htri : ∀ i j, i < j → wordForm A l (g j) (g i) = 0)
    (hclosed : ∀ a ∈ R, ∀ b ∈ R,
      b - (a ⬝ᵥ A *ᵥ b) • a ∈ R ∨ -(b - (a ⬝ᵥ A *ᵥ b) • a) ∈ R)
    (hsimple : ∀ b ∈ R, b ∈ Submodule.span ℝ (Set.range g) →
      ∃ v, 0 ≤ v ∧ Fintype.linearCombination ℝ g v = b) :
    IsPositiveSystem (gramMatrix g A) (NonCrossing.familyRoots g R) := by
  have hinj := h.injective_linearCombination hl hg hgs htri
  refine ⟨?_, fun v hv => hv.1, fun v hv => ?_, fun j => ⟨?_, ?_⟩, ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j => ?_) fun v hv => ?_
    · simp only [Matrix.conjTranspose_apply, star_trivial, gramMatrix, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [h.symm b a]; ring
    · rw [star_trivial, dotProduct_gramMatrix]
      exact h.posDef.dotProduct_mulVec_pos fun h0 => hv (hinj (h0.trans (map_zero _).symm))
  · rw [dotProduct_gramMatrix]
    exact h.norm _ hv.2
  · exact Pi.single_nonneg.2 zero_le_one
  · simpa using hg j
  · rintro j v ⟨hv0, hvR⟩ hne
    set φ := Fintype.linearCombination ℝ g
    have hrow : (gramMatrix g A *ᵥ v) j = g j ⬝ᵥ A *ᵥ φ v := by
      simpa [φ] using dotProduct_gramMatrix g (A := A) (Pi.single j 1) v
    have hφ : φ (refl (gramMatrix g A) j v) = φ v - (g j ⬝ᵥ A *ᵥ φ v) • g j := by
      rw [← hrow]
      simp [refl, φ, map_sub]
    have hspan : ∀ w, φ w ∈ Submodule.span ℝ (Set.range g) := fun w => by
      rw [← Fintype.range_linearCombination ℝ g]
      exact LinearMap.mem_range_self _ _
    rcases hclosed _ (hg j) _ hvR with hpos | hneg
    · rw [← hφ] at hpos
      obtain ⟨w, hw0, hw⟩ := hsimple _ hpos (hspan _)
      exact ⟨hinj hw ▸ hw0, hpos⟩
    · rw [← hφ, ← map_neg] at hneg
      obtain ⟨w, hw0, hw⟩ := hsimple _ hneg (hspan _)
      rw [hinj hw] at hw0
      have hz : ∀ i, i ≠ j → v i = 0 := fun i hi => by
        have h1 := hw0 i
        rw [Pi.neg_apply, refl_apply_of_ne hi, Pi.zero_apply] at h1
        exact le_antisymm (neg_nonneg.1 h1) (hv0 i)
      have hv : v = v j • Pi.single j 1 := funext fun i => by
        by_cases hi : i = j
        · subst hi; simp
        · simp [hz i hi, hi]
      have hn := h.norm _ hvR
      have hgj := h.norm _ (hg j)
      rw [hv, map_smul] at hn
      simp only [Fintype.linearCombination_apply_single, one_smul, smul_dotProduct, mulVec_smul,
        dotProduct_smul, smul_eq_mul, φ] at hn
      rw [hgj] at hn
      have h1 : v j = 1 := by
        nlinarith [show 0 ≤ v j from hv0 j]
      exact absurd (by rw [hv, h1, one_smul]) hne

omit [Fintype ι] in
/-- In the coordinates of a triangular family the Euler form is that of the increasing word. -/
theorem IsPositiveSystem.wordForm_gramMatrix (h : IsPositiveSystem A R) (hl : l.Nodup)
    (hg : ∀ i, g i ∈ R) (hgs : ∀ i, IsSupported l (g i))
    (htri : ∀ i j, i < j → wordForm A l (g j) (g i) = 0) (v w : ι → ℝ) :
    ∀ t : List ι, t.Pairwise (· < ·) → wordForm (gramMatrix g A) t v w =
      wordBilin A l (t.map fun i => v i • g i).sum (t.map fun i => w i • g i).sum
  | [], _ => by simp [wordForm]
  | s :: t, ht => by
    obtain ⟨hst, ht⟩ := List.pairwise_cons.1 ht
    have hA : ∀ j ∈ t, gramMatrix g A s j = wordBilin A l (g s) (g j) := fun j hj => by
      have := h.wordForm_add_flip l hl (hgs s) (hgs j)
      rw [htri s j (hst j hj), add_zero] at this
      exact this.symm
    have hz : wordBilin A l (t.map fun i => v i • g i).sum (g s) = 0 := by
      rw [← LinearMap.flip_apply, map_list_sum, List.map_map]
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      simp [wordBilin, htri s j (hst j hj)]
    rw [wordForm, h.wordForm_gramMatrix hl hg hgs htri v w t ht,
      List.map_congr_left (g := fun j => wordBilin A l (g s) (w j • g j)) fun j hj => by
        rw [hA j hj, map_smul, smul_eq_mul, mul_comm]]
    simp only [List.map_cons, List.sum_cons, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hz]
    rw [show wordBilin A l (g s) (g s) = 1 from h.wordForm_self hl (hg s) (hgs s)]
    simp only [map_list_sum, List.map_map, Function.comp_def, map_smul, smul_eq_mul]
    ring

/-- **Saturation.** The span of a triangular simple system is saturated. -/
theorem IsPositiveSystem.isSaturated_span (h : IsPositiveSystem A R) (hl : l.Nodup)
    (hg : ∀ i, g i ∈ R) (hgs : ∀ i, IsSupported l (g i))
    (htri : ∀ i j, i < j → wordForm A l (g j) (g i) = 0)
    (hclosed : ∀ a ∈ R, ∀ b ∈ R,
      b - (a ⬝ᵥ A *ᵥ b) • a ∈ R ∨ -(b - (a ⬝ᵥ A *ᵥ b) • a) ∈ R)
    (hsimple : ∀ b ∈ R, b ∈ Submodule.span ℝ (Set.range g) →
      ∃ v, 0 ≤ v ∧ Fintype.linearCombination ℝ g v = b) :
    IsSaturated A R l (Submodule.span ℝ (Set.range g)) := by
  classical
  intro T c hT S f hd b hb
  set φ := Fintype.linearCombination ℝ g
  have hinj : Function.Injective φ := h.injective_linearCombination hl hg hgs htri
  have h' := h.familyRoots hl hg hgs htri hclosed hsimple
  choose! u hu0 hu using hsimple
  set v := ∑ a ∈ T, c a • u a
  have hv : φ v = ∑ a ∈ T, c a • a := by
    simp only [v, map_sum, map_smul]
    exact Finset.sum_congr rfl fun a ha => by rw [hu a (hT a ha).1 (hT a ha).2.1]
  let word := (Finset.univ : Finset ι).sort (· ≤ ·)
  have hword : word.Nodup := Finset.sort_nodup _ _
  have hsup : ∀ w : ι → ℝ, IsSupported word w := fun w k hk => absurd (by simp [word]) hk
  obtain ⟨L, -, -, ⟨f', hd'⟩, -⟩ := h'.hasUniqueDecomposition hword (hsup v)
    (Finset.sum_nonneg fun a ha =>
      smul_nonneg (hT a ha).2.2.2 (hu0 a (hT a ha).1 (hT a ha).2.1))
  have hφsupp : ∀ w, IsSupported l (φ w) := fun w k hk => by
    simp [φ, Fintype.linearCombination_apply, Finset.sum_apply, hgs _ k hk]
  have hdd : IsDecomposition A R l (∑ a ∈ T, c a • a) (L.toFinset.image φ)
      (fun a => f' (Function.invFun φ a)) :=
    { mem := Finset.forall_mem_image.2 fun a ha => (hd'.mem a ha).2
      supported := Finset.forall_mem_image.2 fun a _ => hφsupp a
      compatible := by
        simp only [Finset.forall_mem_image]
        intro a ha a' ha'
        have hE := h.wordForm_gramMatrix hl hg hgs htri a a' word
          (Finset.sortedLT_sort _).pairwise
        have hsum : ∀ w : ι → ℝ, (word.map fun i => w i • g i).sum = φ w := fun w => by
          rw [← List.sum_toFinset _ hword]
          simp [word, φ, Fintype.linearCombination_apply]
        rw [hsum, hsum] at hE
        exact (hd'.compatible a ha a' ha').trans_eq hE
      pos := Finset.forall_mem_image.2 fun a ha => by
        simpa [Function.leftInverse_invFun hinj a] using hd'.pos a ha
      sum_eq := by
        rw [Finset.sum_image hinj.injOn, ← hv, ← hd'.sum_eq, map_sum]
        simp [Function.leftInverse_invFun hinj _] }
  obtain ⟨L₀, -, -, -, huniq⟩ := h.hasUniqueDecomposition hl
    (x := ∑ a ∈ T, c a • a) (hv ▸ hφsupp v)
    (Finset.sum_nonneg fun a ha => smul_nonneg (hT a ha).2.2.2 (h.nonneg a (hT a ha).1))
  rw [huniq S f hd, ← huniq _ _ hdd] at hb
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
  rw [← Fintype.range_linearCombination ℝ g]
  exact LinearMap.mem_range_self _ _

end SimpleSystem

end GarsideBaxter.NonCrossing
