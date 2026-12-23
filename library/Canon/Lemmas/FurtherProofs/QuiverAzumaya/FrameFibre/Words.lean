/-
The words between the ends of two new arrows in the fibre over all frames.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentEquation
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameFibre.Grading
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameGrading
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.PathGeneration
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.PathSpan

/-!
# Words between new arrows

We consider the words in the arrows of the framed quiver from the start of the arrow into `v₀` to
the end of another new arrow.  In the fibre over all frames of a stable point they have degree one
in both arrows, they commute with the moment matrices at the old vertices, and they generate all
high degrees.

* `FurtherProofs.QuiverAzumaya.framePath`: the images of the words.
* `FurtherProofs.QuiverAzumaya.IsFrameFibre.framePath_mem`: their degrees.
* `FurtherProofs.QuiverAzumaya.commute_framePath`: they commute with the moment matrices.
* `FurtherProofs.QuiverAzumaya.IsFrameFibre.le_iSup_range`: they generate the high degrees.
-/

noncomputable section

open Matrix QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius FurtherTheory.QuiverAzumaya
open MvPolynomial (X C constantCoeff constantCoeff_C)

namespace FurtherProofs.QuiverAzumaya

section Words

variable {P : SourceTargetQuiver.{0, 0}} [DecidableEq P.I₀] [Fintype P.I₀] [LinearOrder P.I₁]
  {d : P.I₀ → ℕ}

/-- If every arrow has the difference of the degrees of its ends, then so have the words. -/
theorem map_wordEntry_mem {q : ℂˣ} {Γ B : Type*} [AddCommGroup Γ] [DecidableEq Γ] [Ring B]
    [Algebra ℂ B] {𝒜 : Γ → Submodule ℂ B} [GradedAlgebra 𝒜]
    {j : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B} {δ : P.I₀ → Γ}
    (h : ∀ a i k, j (DetLocalizedQuantumQuiverAlgebra.gen q P d a i k) ∈
      𝒜 (δ (P.doubledTarget a) - δ (P.doubledSource a))) (x y : Σ v, Fin (d v))
    (p : List (P.I₁ ⊕ P.I₁)) : j (wordEntry q x y p) ∈ 𝒜 (δ y.1 - δ x.1) := by
  induction p generalizing x with
  | nil =>
    rw [wordEntry, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs with e
    · rw [e, sub_self, map_one]
      exact SetLike.GradedOne.one_mem
    · rw [map_zero]
      exact zero_mem _
  | cons a p ih =>
    rw [wordEntry, List.map_cons, List.prod_cons, Matrix.mul_apply, map_sum]
    refine sum_mem fun z _ => ?_
    have e : j (block (DetLocalizedQuantumQuiverAlgebra.gen q P d a) x z) ∈ 𝒜 (δ z.1 - δ x.1) := by
      simp only [block, Matrix.of_apply]
      split_ifs with e
      · rw [congrArg δ e.1, congrArg δ e.2]
        exact h a _ _
      · rw [map_zero]
        exact zero_mem _
    rw [map_mul, ← sub_add_sub_cancel' (δ z.1)]
    exact SetLike.mul_mem_graded e (ih z)

variable [Fintype P.I₁] {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]
  {G : P.MatrixFamily d B} {Gs : ∀ e, Matrix (Fin (d (P.s e))) (Fin (d (P.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (P.t e))) (Fin (d (P.t e))) B}

/-- The moment matrix of a vertex crosses the words in the arrows. -/
theorem crosses_word (h : IsLocalizedFamily q G Gs Gt) (v r c : P.I₀) (p : List (P.I₁ ⊕ P.I₁)) :
    Crosses q (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v) (Matrix.of fun (i : Fin (d r))
      (k : Fin (d c)) => (p.map fun a => block (G a)).prod ⟨r, i⟩ ⟨c, k⟩) := by
  have hzero : ∀ r : P.I₀, Crosses q (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v)
      (0 : Matrix (Fin (d r)) (Fin (d c)) B) := fun r => by
    have e : ∀ n, legOne (0 : Matrix (Fin (d r)) (Fin (d c)) B) n = 0 := fun n =>
      Matrix.zero_kronecker _
    simp only [Crosses, Braiding.conj, e, Matrix.mul_zero, Matrix.zero_mul]
  induction p generalizing r with
  | nil =>
    by_cases h : r = c
    · subst h
      convert crosses_one (q := q) (φ := momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v) r
      ext i k
      simp [Matrix.one_apply]
    · convert hzero r
      ext i k
      simp [h]
  | cons a p ih =>
    by_cases e : r = P.doubledSource a
    · subst e
      convert (crosses_momentProduct h v a).mul (ih (P.doubledTarget a)) using 1
      ext i k
      exact block_mul_apply _ _ i _
    · convert hzero r using 1
      ext i k
      rw [Matrix.of_apply, List.map_cons, List.prod_cons, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun z _ => by simp [block, e]

/-- The moment matrix of a vertex commutes with the words between other vertices. -/
theorem commute_word (h : IsLocalizedFamily q G Gs Gt) {v : P.I₀} {x y : Σ v, Fin (d v)}
    (hx : v ≠ x.1) (hy : v ≠ y.1) (p : List (P.I₁ ⊕ P.I₁)) (i l : Fin (d v)) :
    Commute (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v i l)
      ((p.map fun a => block (G a)).prod x y) := by
  have h := crosses_word h v x.1 y.1 p
  simp only [Crosses, Braiding.conj, Braiding.symm, stdBraiding_hom_ne q hx,
    stdBraiding_inv_ne q hx, stdBraiding_hom_ne q (Ne.symm hy), stdBraiding_inv_ne q (Ne.symm hy),
    ← legTwo_eq_flip] at h
  have e := congrFun (congrFun h (i, x.2)) (l, y.2)
  rwa [legOne_mul_legTwo_apply, legTwo_mul_legOne_apply] at e

end Words

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀}

section Place

variable [DecidableEq (Frame d)]

variable (v₀) in
/-- The degrees of the vertices of the framed quiver. -/
def placeDegree : (frameQuiver d v₀).I₀ → Frame d → ℤ :=
  Sum.elim 0 fun c => c.elim (-Pi.single none 1) fun i => Pi.single (some i) 1

/-- The degree of an arrow is the difference of the degrees of its ends. -/
theorem letterDegree_eq_sub (a : (frameQuiver d v₀).I₁ ⊕ (frameQuiver d v₀).I₁) :
    letterDegree (frame d v₀) a = placeDegree v₀ ((frameQuiver d v₀).doubledTarget a) -
      placeDegree v₀ ((frameQuiver d v₀).doubledSource a) := by
  have h : ∀ e, letterDegree (frame d v₀) (.inl e) = placeDegree v₀ ((frameQuiver d v₀).t e) -
      placeDegree v₀ ((frameQuiver d v₀).s e) := fun e => by
    obtain ⟨e, rfl⟩ : ∃ e' : Q.I₁ ⊕ Frame d, toLex e' = e := ⟨ofLex e, rfl⟩
    rcases e with e | _ | i
    · refine (letterDegree_eq_zero (f := frame d v₀) fun c h => ?_).trans
        (sub_self (0 : Frame d → ℤ)).symm
      exact Sum.inl_ne_inr (toLex.injective h)
    · exact (letterDegree_frame frame_injective none).trans
        ((sub_neg_eq_add _ _).trans (zero_add _)).symm
    · exact (letterDegree_frame frame_injective (some i)).trans (sub_zero _).symm
  rcases a with e | e
  · exact h e
  · rw [← neg_eq_of_add_eq_zero_right (letterDegree_add e), h, neg_sub]
    rfl

end Place

section Old

variable [DecidableEq Q.I₀] [Fintype Q.I₀]

variable (v₀) in
/-- The old arrows as arrows of the framed quiver. -/
def oldArrow : Q.I₁ ⊕ Q.I₁ → (frameQuiver d v₀).I₁ ⊕ (frameQuiver d v₀).I₁ :=
  Sum.map (fun e => toLex (.inl e)) fun e => toLex (.inl e)

/-- The words in the old arrows, between old vertices. -/
theorem prod_block_oldArrow (Y : (frameQuiver d v₀).MatrixFamily (frameDim d v₀) ℂ)
    (p : List (Q.I₁ ⊕ Q.I₁)) (x y : Σ v, Fin (d v)) :
    ((p.map (oldArrow v₀)).map fun s => block (Y s)).prod ⟨.inl x.1, x.2⟩ ⟨.inl y.1, y.2⟩ =
      (p.map fun s => block (oldFamily Y s)).prod x y := by
  induction p generalizing x with
  | nil =>
    have h : Function.Injective fun x : Σ v, Fin (d v) =>
        (⟨.inl x.1, x.2⟩ : Σ v, Fin (frameDim d v₀ v)) := fun x y h => by
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
      exact Sigma.ext (Sum.inl_injective h₁) h₂
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, h.eq_iff]
  | cons a p ih =>
    obtain ⟨v, i⟩ := x
    simp only [List.map_cons, List.prod_cons]
    by_cases e : v = Q.doubledSource a
    · subst e
      refine Eq.trans ?_ (block_mul_apply _ _ i y).symm
      rcases a with a | a
      · refine (block_mul_apply (d := frameDim d v₀) (r := .inl (Q.s a)) (c := .inl (Q.t a))
          (Y (.inl (toLex (.inl a)))) _ i _).trans ?_
        exact Finset.sum_congr rfl fun k _ => congrArg _ (ih ⟨_, k⟩)
      · refine (block_mul_apply (d := frameDim d v₀) (r := .inl (Q.t a)) (c := .inl (Q.s a))
          (Y (.inr (toLex (.inl a)))) _ i _).trans ?_
        exact Finset.sum_congr rfl fun k _ => congrArg _ (ih ⟨_, k⟩)
    · have h : ∀ z, block (oldFamily Y a) ⟨v, i⟩ z = 0 := fun z => by simp [block, e]
      have h' : ∀ z, block (Y (oldArrow v₀ a)) ⟨.inl v, i⟩ z = 0 := fun z => by
        rcases a with a | a <;> exact dif_neg fun h => e (Sum.inl_injective h.1)
      exact (Finset.sum_eq_zero fun z _ => (congrArg (· * _) (h' z)).trans (zero_mul _)).trans
        (Finset.sum_eq_zero fun z _ => (congrArg (· * _) (h z)).trans (zero_mul _)).symm

variable [Fintype Q.I₁]

/-- The words in the old arrows of a simple representation span all matrices. -/
theorem single_mem_span_oldArrow {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    (hs : FramedCoordinateRing.IsStablePoint 0 x)
    {Y : (frameQuiver d v₀).MatrixFamily (frameDim d v₀) ℂ}
    (hY : ∀ a, oldFamily Y a = (FramedCoordinateRing.gen ℂ Q d a).map x) {v w : Q.I₀}
    (i : Fin (d v)) (k : Fin (d w)) :
    Matrix.single i k (1 : ℂ) ∈ Submodule.span ℂ
      {M | ∃ p : List ((frameQuiver d v₀).I₁ ⊕ (frameQuiver d v₀).I₁),
        (∀ s ∈ p, s ∈ Set.range (oldArrow v₀)) ∧
        M = Matrix.of fun i k => (p.map fun s => block (Y s)).prod ⟨.inl v, i⟩ ⟨.inl w, k⟩} := by
  obtain ⟨M, hM⟩ : ∃ M, M = Matrix.single (⟨v, i⟩ : Σ v, Fin (d v)) (⟨w, k⟩ : Σ v, Fin (d v))
    (1 : ℂ) := ⟨_, rfl⟩
  have e : Matrix.single i k (1 : ℂ) = M.submatrix (Sigma.mk v) (Sigma.mk w) := by
    ext i' k'
    simp [hM, Matrix.single_apply]
  have h := single_mem_span_prod hs ⟨v, i⟩ ⟨w, k⟩
  rw [← hM] at h
  rw [e]
  clear e hM
  induction h using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨p, rfl⟩ := hM
    refine Submodule.subset_span ⟨p.map (oldArrow v₀), fun s hs => ?_, ?_⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
      exact ⟨a, rfl⟩
    · ext i k
      simp only [← hY]
      exact (prod_block_oldArrow Y p ⟨v, i⟩ ⟨w, k⟩).symm
  | zero => exact zero_mem _
  | add M N _ _ hM hN => exact add_mem hM hN
  | smul c M _ hM => exact Submodule.smul_mem _ c hM

end Old

variable [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ}
  {hq : IsPrimitiveRoot (q : ℂ) ℓ} {B : Type} [Ring B] [Algebra ℂ B]
  {j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B}

variable (q j) in
/-- The images of the words from the start of the arrow into `v₀` to the end of the new arrow at a
basis vector. -/
def framePath (i : Σ v, Fin (d v))
    (p : List ((frameQuiver d v₀).I₁ ⊕ (frameQuiver d v₀).I₁)) : B :=
  j (wordEntry q ⟨.inr none, (0 : Fin 1)⟩ ⟨.inr (some i), (0 : Fin 1)⟩ p)

/-- The words commute with the moment matrices at the old vertices. -/
theorem commute_framePath (i : Σ v, Fin (d v))
    (p : List ((frameQuiver d v₀).I₁ ⊕ (frameQuiver d v₀).I₁)) (v : Q.I₀) (l k : Fin (d v)) :
    Commute (j (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀)
      (Sum.inl v) l k)) (framePath q j i p) := by
  have hG := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q)
    (Q := frameQuiver d v₀) (d := frameDim d v₀)
  rw [DetLocalizedQuantumQuiverAlgebra.momentMap_eq]
  exact (commute_word hG (v := .inl v) (x := ⟨.inr none, (0 : Fin 1)⟩)
    (y := ⟨.inr (some i), (0 : Fin 1)⟩) Sum.inl_ne_inr Sum.inl_ne_inr p l k).map j

variable [Algebra (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B]
  {𝒜 : (Frame d → ℤ) → Submodule ℂ B} [GradedAlgebra 𝒜]
  {y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ]
      MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ}
  {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} (h : IsFrameFibre hℓ hℓ1 hq x 𝒜 y j)

include h

/-- The words have degree one in both new arrows. -/
theorem IsFrameFibre.framePath_mem (i : Σ v, Fin (d v))
    (p : List ((frameQuiver d v₀).I₁ ⊕ (frameQuiver d v₀).I₁)) :
    framePath q j i p ∈ 𝒜 (Pi.single (some i) 1 + Pi.single none 1) := by
  have e := map_wordEntry_mem (j := j) (δ := placeDegree v₀) (fun a i k => by
    rw [← letterDegree_eq_sub]
    exact h.gen_mem a i k) ⟨.inr none, (0 : Fin 1)⟩ ⟨.inr (some i), (0 : Fin 1)⟩ p
  rwa [show placeDegree v₀ (.inr (some i)) - placeDegree v₀ (.inr none) = _ from
    sub_neg_eq_add (Pi.single (some i) 1 : Frame d → ℤ) (Pi.single none 1)] at e

/-- **The words generate the high degrees.** -/
theorem IsFrameFibre.le_iSup_range (hs : FramedCoordinateRing.IsStablePoint 0 x)
    (i : Σ v, Fin (d v)) {g : Frame d → ℤ} (h₀ : frameSize d v₀ none * (ℓ - 1 : ℕ) < g none)
    (h₁ : frameSize d v₀ (some i) * (ℓ - 1 : ℕ) < g (some i)) :
    𝒜 g ≤ ⨆ p, LinearMap.range (LinearMap.mulLeft ℂ (framePath q j i p)) := by
  refine (h.isFibre.le_span h.gen_mem h.X_mem g).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨γ, m, rfl, hg⟩
  have hγ : ∀ c, frameSize d v₀ c * (ℓ - 1 : ℕ) < g c → ∃ a, γ ⟨c, a⟩ ≠ 0 := fun c hc => by
    by_contra! h'
    have := (abs_le.1 (abs_sum_smul_letterDegree_le (f := frame d v₀) m c)).2
    rw [← Nat.cast_mul, frameDim_mul_frameDim] at this
    refine absurd hc (not_lt.2 (le_trans ?_ this))
    rw [hg, Pi.add_apply, add_le_iff_nonpos_left, Finset.sum_apply]
    refine (Finset.sum_eq_zero fun u _ => ?_).le
    by_cases hu : u.1 = c
    · subst hu
      rw [h' u.2, zero_smul]
      rfl
    · rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hu), smul_zero]
  -- the element is a multiple of a coordinate of each of the two arrows
  obtain ⟨⟨a₁, a₂⟩, ha⟩ := hγ none h₀
  obtain ⟨⟨b₁, b₂⟩, hb⟩ := hγ (some i) h₁
  obtain rfl : a₁ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : b₂ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨γ', rfl⟩ : ∃ γ', γ = Finsupp.single ⟨none, (0 : Fin 1), a₂⟩ 1 +
      Finsupp.single ⟨some i, b₁, (0 : Fin 1)⟩ 1 + γ' := exists_add_of_le fun u => by
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h h' h'
    · exact absurd (congrArg Sigma.fst (h.trans h'.symm)) (Option.some_ne_none i).symm
    · exact h ▸ Nat.one_le_iff_ne_zero.2 ha
    · exact h' ▸ (Nat.zero_add 1).trans_le (Nat.one_le_iff_ne_zero.2 hb)
    · exact Nat.zero_le _
  let Y : (frameQuiver d v₀).MatrixFamily (frameDim d v₀) ℂ := fun s =>
    (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) (frameDim d v₀) s).map fun z =>
      constantCoeff (y z)
  have hold : ∀ a i k, oldFamily Y a i k = x (FramedCoordinateRing.gen ℂ Q d a i k) :=
    fun a i k => by
      have := congrArg constantCoeff (h.old a i k)
      rw [constantCoeff_C] at this
      rcases a with a | a <;> exact this
  have key := range_frobenius_le hℓ hℓ1 hq ((Algebra.lmul ℂ B).comp j)
    (a := .inl (frame d v₀ none)) (b := .inl (frame d v₀ (some i))) (i₀ := (0 : Fin 1))
    (j₀ := (0 : Fin 1)) rfl rfl (S := Set.range (oldArrow v₀)) (X := Y) (by
      have hX : ∀ {s i k r}, y (FramedCoordinateRing.gen ℂ _ _ s i k) = C r →
          ((Algebra.lmul ℂ B).comp j) (frobeniusEmbedding (frameQuiver d v₀) (frameDim d v₀) hℓ hℓ1
            hq (FramedCoordinateRing.gen ℂ _ _ s i k)) = Y s i k • 1 := fun {s i k r} hr => by
        have e : Y s i k = r := (congrArg constantCoeff hr).trans (constantCoeff_C _ r)
        rw [e, AlgHom.comp_apply, h.isFibre.frobenius, hr, ← MvPolynomial.algebraMap_eq,
          h.isFibre.algebraMap_algebraMap, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      rintro _ ⟨a | a, rfl⟩ i k
      · exact hX (h.old (.inl a) i k)
      · exact hX (h.old (.inr a) i k)) a₂ b₁
    (single_mem_span_oldArrow hs (fun a => Matrix.ext (hold a)) a₂ b₁)
  refine key ⟨algebraMap (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B
    (MvPolynomial.monomial γ' 1) * j (monomial (DetLocalizedQuantumQuiverAlgebra.gen q _ _)
      fun e => (m e : ℕ)), ?_⟩
  have e := (map_mul y _ _).trans (congrArg₂ (· * ·) (h.isFramePoint.up none (0 : Fin 1) a₂)
    (h.isFramePoint.up (some i) b₁ (0 : Fin 1)))
  rw [AlgHom.comp_apply, h.isFibre.frobenius]
  refine (congrArg (fun r => algebraMap _ B r * _) e).trans ?_
  rw [← mul_assoc, ← map_mul, X, X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul,
    one_mul]

end FurtherProofs.QuiverAzumaya

end
