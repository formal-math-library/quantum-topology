/-
Foams in space between webs that are sums of shifts of other ones.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.OpenLadders
import Canon.Lemmas.FoamCategories.Sl2.Webs.FoamMatrices
import Canon.Lemmas.FoamCategories.Sl2.Webs.FrameFoams
import Canon.Lemmas.FoamCategories.Sl2.Webs.Pieces
import Canon.Lemmas.FoamCategories.Sl2.Webs.SumsOfMovies

/-!
# Foams between sums of webs

A foam between two webs is a combination of membranes and dots if its matrix is that of such a
combination.  If two webs are sums of shifts of two other ones, and all foams between these are
combinations of membranes and dots, then so are all foams between the two webs.

* `FoamCat.Sl2.frameMatrices`: the matrices of combinations of membranes and dots in a frame.
* `FoamCat.Sl2.familyMatrix_mem_of_isMatrixSum`: **foams between sums of webs.**
* `FoamCat.Sl2.exists_familyMatrix_mem`: foams between ladders.
-/

open PresentedBicategory GlFoam GlFoam.Brick FoamBetween FloerLinks FloerLinks.TangleMaps
open Finsupp (single)
open MvPolynomial (X)
open scoped Polynomial

noncomputable section

namespace FoamCat.Sl2

variable {m L a : ℕ} {K : Type} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K}
  {H₀ H H' G G' : ℤ × ℤ →₀ ℤ} {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2}
  {R : Set (ℤ × ℤ)} {U : Set (ℝ × ℝ)} {d d' : ℤ}

/-- The matrices of combinations of membranes and dots in a frame. -/
def frameMatrices (φ : MvPolynomial (Fin 2) ℤ →+* K) (m L : ℕ) (H₀ H : ℤ × ℤ →₀ ℤ) :
    Submodule ℤ (Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K) where
  carrier := {M | ∃ F ∈ frameFoams m L H₀ H, HasMatrix φ F M}
  add_mem' := fun ⟨F, hF, h⟩ ⟨F', hF', h'⟩ => ⟨F + F', add_mem hF hF', h.add h'⟩
  zero_mem' := ⟨0, zero_mem _, HasMatrix.zero⟩
  smul_mem' a _ := fun ⟨F, hF, h⟩ => ⟨a • F, Submodule.smul_mem _ a hF, h.zsmul a⟩

/-- Products. -/
theorem mul_mem_frameMatrices {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    {M' : Matrix (HeightFamily H 2) (HeightFamily H' 2) K} (h : M ∈ frameMatrices φ m L H₀ H)
    (h' : M' ∈ frameMatrices φ m L H H') : M * M' ∈ frameMatrices φ m L H₀ H' := by
  obtain ⟨F, hF, h⟩ := h
  obtain ⟨F', hF', h'⟩ := h'
  exact ⟨F * F', mul_mem_frameFoams hF hF', h.mul h'⟩

/-- Multiples by values of closed foams. -/
theorem smul_mem_frameMatrices {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
    (h : M ∈ frameMatrices φ m L H₀ H) {s : SymPoly 2 ℤ} {k : ℕ} (hs : s.1.IsHomogeneous k) :
    φ s.1 • M ∈ frameMatrices φ m L H₀ H := by
  have h₁ : φ s.1 • (1 : Matrix (HeightFamily H₀ 2) (HeightFamily H₀ 2) K) ∈
      frameMatrices φ m L H₀ H₀ :=
    ⟨s • 1, ⟨_, Submodule.subset_span ⟨[], _, 0, s, k, .nil, fun p c hp => by simp at hp, hs, rfl⟩,
      by simp⟩, HasMatrix.smul (fun v b => by simp [Matrix.one_apply]) s⟩
  simpa using mul_mem_frameMatrices h₁ h

/-- The matrix of a movie at inner bricks is zero or that of a composite. -/
theorem IsMovie.exists_isComposite (hR : ∀ p ∈ R, 0 < p.1 ∧ p.1 < m ∧ 0 < p.2 ∧ p.2 < L)
    {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K} (h : IsMovie φ R M d) :
    M = 0 ∨ ∃ (l : List Move) (T : Continuation H₀ H) (e : ℤ),
      IsComposite (ladderBricks m L) l T e ∧ IsInner m L l ∧
        HasMatrix φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod M := by
  have hR' : R ⊆ ladderBricks m L := fun p hp => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hR p hp
    exact ⟨h₁.le, h₂.le, h₃.le, h₄.le⟩
  have membrane : ∀ {H H' : ℤ × ℤ →₀ ℤ} {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K}
      {p : ℤ × ℤ} {c : ℤ}, (M = 0 ∨ ∃ (l : List Move) (T : Continuation H₀ H) (e : ℤ),
        IsComposite (ladderBricks m L) l T e ∧ IsInner m L l ∧
          HasMatrix φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod M) → p ∈ R → |c| = 1 ∨ |c| = 2 →
      H' = H + single p c → M * stepMatrix φ p c.sign H H' = 0 ∨
        ∃ (l : List Move) (T : Continuation H₀ H') (e : ℤ), IsComposite (ladderBricks m L) l T e ∧
          IsInner m L l ∧ HasMatrix φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod
            (M * stepMatrix φ p c.sign H H') := by
    rintro H H' M p c (rfl | ⟨l, T, e, hT, hl, hM⟩) hp hc hH'
    · exact .inl (Matrix.zero_mul _)
    have hc₀ : c ≠ 0 := by
      rintro rfl
      simp at hc
    subst hH'
    obtain ⟨S, hS⟩ := exists_membrane H p hc₀
    refine .inr ⟨_, _, _, hT.membrane (hR' hp) hc rfl hS, fun q d hq => ?_, ?_⟩
    · rcases List.mem_append.1 hq with hq | hq
      · exact hl q d hq
      · obtain ⟨rfl, -⟩ := Move.membrane.inj (List.mem_singleton.1 hq)
        exact hR _ hp
    · rw [List.map_append, List.prod_append]
      refine hM.mul fun v b => ?_
      simpa [moveHom_ι] using moveOp_membrane_apply hc₀ rfl v b
  have h₂ : Int.sign 2 = 1 := rfl
  induction h with
  | one => exact .inr ⟨[], _, 0, .nil, fun p c hp => by simp at hp,
      fun v b => by simp [Matrix.one_apply]⟩
  | @thick H H' M d ε p _ hp hε hH' ih =>
    have := membrane ih hp (c := ε * 2) (by rcases hε with rfl | rfl <;> simp) hH'
    rcases hε with rfl | rfl <;> simpa [h₂] using this
  | @thin H H' M d ε p _ hp hε hH' ih =>
    have := membrane ih hp (c := ε) (by rcases hε with rfl | rfl <;> simp) hH'
    rcases hε with rfl | rfl <;> simpa using this
  | @dot H M d s _ hl hr ih =>
    rcases ih with rfl | ⟨l, T, e, hT, hin, hM⟩
    · exact .inl (Matrix.zero_mul _)
    by_cases hs : jump H s = 0
    · left
      have h0 : dotMatrix φ s H = 0 := by
        refine Matrix.diagonal_eq_zero.2 (funext fun b => Finset.sum_eq_zero fun x _ => if_pos ?_)
        have := b.2.2 x s
        rwa [hs, Int.sign_zero, or_self] at this
      rw [h0, Matrix.mul_zero]
    · obtain ⟨i, rfl⟩ := exists_segmentOf_eq hs
      refine .inr ⟨_, _, _, hT.dot i (hR' hl) (hR' hr), fun q d hq => hin q d (by simpa using hq),
        ?_⟩
      rw [List.map_append, List.prod_append]
      refine hM.mul fun v b => ?_
      simpa [moveHom_ι, dotMatrix, Matrix.diagonal_apply] using moveOp_dot_apply _ v b.1

/-- Combinations of movies at inner bricks are combinations of membranes and dots in the frame. -/
theorem mem_frameMatrices_of_mem_movieHom (hR : ∀ p ∈ R, 0 < p.1 ∧ p.1 < m ∧ 0 < p.2 ∧ p.2 < L)
    {M : Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K} (h : M ∈ movieHom φ R H₀ H d) :
    M ∈ frameMatrices φ m L H₀ H := by
  induction h using Submodule.span_induction with
  | mem M h =>
    obtain ⟨M, e, s, k, hM, hs, -, rfl⟩ := h
    refine smul_mem_frameMatrices ?_ hs
    rcases hM.exists_isComposite hR with rfl | ⟨l, T, e, hT, hl, hM⟩
    · exact zero_mem _
    · exact ⟨_, ⟨_, Submodule.subset_span ⟨l, T, e, 1, 0, hT, hl,
        MvPolynomial.isHomogeneous_one _ _, rfl⟩, one_smul _ _⟩, hM⟩
  | zero => exact zero_mem _
  | add M M' _ _ h h' => exact add_mem h h'
  | smul c M _ h => exact Submodule.smul_mem _ c h

/-- The foam of a composite in a frame is a piece in a disc round it. -/
theorem IsComposite.exists_isRealizedBy (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (hU : IsLadderDisc m L a U) (h₀ : IsStraight m L a H₀) {l : List Move} {T : Continuation H₀ H}
    {e : ℤ} (hT : IsComposite (ladderBricks m L) l T e) (hl : IsInner m L l) :
    AgreeOutside m L H₀ H ∧ ∃ (Q : LocalTerm 2) (D : FoamBetween (web H₀) (web H)),
      HasInnerDots Q ∧ Q.IsRealizedBy U D ∧
        HasMatrix φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod (familyMatrix φ g D) := by
  obtain ⟨ha, Q, hQ, hcopy⟩ := hT.exists_copy hU subset_rfl h₀ hl
  obtain ⟨G, T', hT', hD⟩ := hcopy H₀ ⟨h₀, h₀, fun _ _ _ _ _ _ => rfl⟩
  obtain rfl : G = H := add_right_cancel (hT'.heights.trans (add_comm _ _))
  obtain ⟨D, hQD, hA⟩ := hT'.exists_foam
  exact ⟨ha, Q, D, hQ, hQD, hD.hasMatrix hφ hg hA⟩

/-- Foams between two webs in combinations of movies between two other ones. -/
theorem mul_familyMatrix_mul_mem (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (hU : IsLadderDisc m L a U) (hR : ∀ p ∈ R, 0 < p.1 ∧ p.1 < m ∧ 0 < p.2 ∧ p.2 < L)
    (hG : IsStraight m L a G) (hH : AgreeOutside m L H H')
    (hall : ∀ (P : LocalTerm 2) (V : FoamBetween (web G) (web G')),
      P.IsRealizedBy U V → familyMatrix φ g V ∈ frameMatrices φ m L G G')
    {P : LocalTerm 2} {V : FoamBetween (web H) (web H')} (hV : P.IsRealizedBy U V)
    {M : Matrix (HeightFamily G 2) (HeightFamily H 2) K} (hM : M ∈ movieHom φ R G H d)
    {M' : Matrix (HeightFamily H' 2) (HeightFamily G' 2) K} (hM' : M' ∈ movieHom φ R H' G' d') :
    M * familyMatrix φ g V * M' ∈ frameMatrices φ m L G G' := by
  induction hM, hM' using Submodule.span_induction₂ with
  | mem_mem M M' h h' =>
    obtain ⟨M, e, s, k, hM, hs, -, rfl⟩ := h
    obtain ⟨M', e', s', k', hM', hs', -, rfl⟩ := h'
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    refine smul_mem_frameMatrices (smul_mem_frameMatrices ?_ hs') hs
    rcases hM.exists_isComposite hR with rfl | ⟨l, T, e, hT, hl, hM⟩
    · rw [Matrix.zero_mul, Matrix.zero_mul]
      exact zero_mem _
    rcases hM'.exists_isComposite hR with rfl | ⟨l', T', e', hT', hl', hM'⟩
    · rw [Matrix.mul_zero]
      exact zero_mem _
    obtain ⟨ha, Q, D, hQ, hD, hm⟩ := hT.exists_isRealizedBy hφ hg hU hG hl
    have hHs := hG.congr ha
    obtain ⟨ha', Q', D', hQ', hD', hm'⟩ := hT'.exists_isRealizedBy hφ hg hU (hHs.congr hH) hl'
    rw [hM.unique hm, hM'.unique hm', ← familyMatrix_stack hφ hg, ← familyMatrix_stack hφ hg]
    have supp : ∀ {H H' : ℤ × ℤ →₀ ℤ}, AgreeOutside m L H H' →
        webSupport (web H') \ interior U ⊆ webSupport (web H) \ interior U ∧
          webSupport (web H) \ U ⊆ webSupport (web H') := fun h => by
      have e := webSupport_sdiff_eq hU h
      refine ⟨e.le, fun x hx => ?_⟩
      exact ((Set.ext_iff.1 e x).2 ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩).1
    have hH' : AgreeOutside m L G H' := fun i j hij => (hH i j hij).trans (ha i j hij)
    have hP := isRealizedBy_innerTerm hU.strictConvex hV
    have hP' := hasInnerDots_innerTerm U P
    exact hall _ _ (isRealizedBy_stack (isRealizedBy_stack hD hP hQ hP' (supp ha).1 (supp ha).2) hD'
      (hQ.stackTerm hP') hQ' (supp hH').1 (supp hH').2)
  | zero_left => rw [Matrix.zero_mul, Matrix.zero_mul]; exact zero_mem _
  | zero_right => rw [Matrix.mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [Matrix.add_mul, Matrix.add_mul]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [Matrix.mul_add]; exact add_mem h h'
  | smul_left c _ _ _ _ h =>
    rw [Matrix.smul_mul, Matrix.smul_mul]; exact Submodule.smul_mem _ c h
  | smul_right c _ _ _ _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c h

/-- **Sums of other webs**: if two webs are sums of shifts of two other ones, and the matrices of
the foams between these are those of combinations of membranes and dots, then so are those of the
foams between the two webs. -/
theorem familyMatrix_mem_of_isMatrixSum (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (hU : IsLadderDisc m L a U) (hR : ∀ p ∈ R, 0 < p.1 ∧ p.1 < m ∧ 0 < p.2 ∧ p.2 < L)
    (hG : IsStraight m L a G) (hH : AgreeOutside m L H H')
    (hall : ∀ (P : LocalTerm 2) (V : FoamBetween (web G) (web G')),
      P.IsRealizedBy U V → familyMatrix φ g V ∈ frameMatrices φ m L G G')
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {t : ι → ℤ} {t' : κ → ℤ}
    (h : IsMatrixSum φ R H G t) (h' : IsMatrixSum φ R H' G' t') {P : LocalTerm 2}
    {V : FoamBetween (web H) (web H')} (hV : P.IsRealizedBy U V) :
    familyMatrix φ g V ∈ frameMatrices φ m L H H' := by
  obtain ⟨A, B, hA, hB, h₁, -⟩ := h
  obtain ⟨A', B', hA', hB', h₁', -⟩ := h'
  have e : familyMatrix φ g V =
      ∑ i, ∑ j, A i * (B i * familyMatrix φ g V * A' j) * B' j := by
    calc familyMatrix φ g V = (∑ i, A i * B i) * familyMatrix φ g V * ∑ j, A' j * B' j := by
          rw [h₁, h₁', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by
          simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
          exact Finset.sum_comm
  rw [e]
  exact sum_mem fun i _ => sum_mem fun j _ => mul_mem_frameMatrices (mul_mem_frameMatrices
    (mem_frameMatrices_of_mem_movieHom hR (hA i))
    (mul_familyMatrix_mul_mem hφ hg hU hR hG hH hall hV (hB i) (hA' j)))
    (mem_frameMatrices_of_mem_movieHom hR (hB' j))

/-- Foams between ladders have the matrices of combinations of membranes and dots, given enough
rows. -/
theorem exists_familyMatrix_mem {θ : ℤ[X] →+* K}
    (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (ℓ : Labels m) (u v : List (Rung m)) : ∃ N : ℕ, ∀ (p q : Rows m) (a : ℕ) (U : Set (ℝ × ℝ)),
      p.reduceOption = u → q.reduceOption = v → p.length = q.length → N ≤ p.length →
        IsLadderDisc m p.length a U → ∀ H₀ H : ℤ × ℤ →₀ ℤ, IsSurrounding ℓ p q a H₀ H →
          ∀ (P : LocalTerm 2) (V : FoamBetween (web H₀) (web H)), P.IsRealizedBy U V →
            familyMatrix φ g V ∈ frameMatrices φ m p.length H₀ H := by
  obtain ⟨N, hN⟩ := exists_mem_surfaceValues_of_isRealizedBy ℓ u v
  refine ⟨N, fun p q a U hp hq hpq hl hU H₀ H hH P V hV => ?_⟩
  obtain ⟨c, hc⟩ := hN p q a U P hp hq hpq hl hU
  obtain ⟨F, hF⟩ := exists_mem_frameValues (hc H₀ H V hH hV)
  exact ⟨F, ⟨_, hF, rfl⟩,
    hasMatrix_of_value_eq hφθ hφ hg (frameValues_le hF) fun _ _ _ _ => rfl⟩

end FoamCat.Sl2
