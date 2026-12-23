/-
Points of the classical locus of the framed quiver over a point of that of the quiver.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentMap
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CoordinateRing
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameQuiver
import Canon.Lemmas.ShortProofs.QuiverFinite.OverFrobenius

/-!
# Points of the framed quiver

A point of the classical locus of a quiver and matrices of the new arrows give a point of the locus
of the framed quiver at which the reverses of the new arrows are zero.  The moment matrices at the
old vertices are those of the given point, the ones at the new vertices are one.

* `FurtherProofs.QuiverAzumaya.exists_extendPoint`
-/

noncomputable section

open Matrix QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius FurtherTheory.QuiverAzumaya
  ShortProofs.QuiverFinite

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} {T : Type} [CommRing T]
  [Algebra ℂ T]

/-- The family with the matrices `G` at the old arrows, `u` at the new ones and zero at the reverses
of the new ones. -/
def extendFamily (G : Q.MatrixFamily d T) (u : FramePlace (frameDim d v₀) (frame d v₀) → T) :
    (frameQuiver d v₀).MatrixFamily (frameDim d v₀) T
  | .inl (.inl e) => G (.inl e)
  | .inr (.inl e) => G (.inr e)
  | .inl (.inr c) => Matrix.of fun i k => u ⟨c, (i, k)⟩
  | .inr (.inr _) => 0

theorem source_frame_ne (c : Frame d) :
    (frameQuiver d v₀).s (frame d v₀ c) ≠ (frameQuiver d v₀).t (frame d v₀ c) := by
  cases c <;> exact nofun

section Moment

variable [DecidableEq Q.I₀] {G : Q.MatrixFamily d T}
  {u : FramePlace (frameDim d v₀) (frame d v₀) → T}

theorem sourceFactor_extendFamily_old (e : Q.I₁) :
    sourceFactor (1 : ℂ) (extendFamily G u) (toLex (.inl e)) = sourceFactor (1 : ℂ) G e := by
  unfold sourceFactor
  by_cases h : Q.s e = Q.t e
  · rw [dif_pos h]
    exact dif_pos (congrArg Sum.inl h)
  · rw [dif_neg h]
    exact dif_neg fun h' => h (Sum.inl.inj h')

theorem targetFactor_extendFamily_old (e : Q.I₁) :
    targetFactor (1 : ℂ) (extendFamily G u) (toLex (.inl e)) = targetFactor (1 : ℂ) G e := by
  unfold targetFactor
  by_cases h : Q.s e = Q.t e
  · rw [dif_pos h]
    exact dif_pos (congrArg Sum.inl h)
  · rw [dif_neg h]
    exact dif_neg fun h' => h (Sum.inl.inj h')

theorem sourceFactor_extendFamily_new (c : Frame d) :
    sourceFactor (1 : ℂ) (extendFamily G u) (frame d v₀ c) = 1 := by
  unfold sourceFactor
  rw [dif_neg (source_frame_ne c)]
  exact (congrArg (1 + (1 : ℂ) • ·) (Matrix.mul_zero _)).trans
    ((congrArg (1 + ·) (smul_zero _)).trans (add_zero _))

theorem targetFactor_extendFamily_new (c : Frame d) :
    targetFactor (1 : ℂ) (extendFamily G u) (frame d v₀ c) = 1 := by
  unfold targetFactor
  rw [dif_neg (source_frame_ne c)]
  exact (congrArg (1 + (1 : ℂ) • ·) (Matrix.zero_mul _)).trans
    ((congrArg (1 + ·) (smul_zero _)).trans (add_zero _))

/-- The moment matrix of a new arrow is one. -/
theorem arrowMoment_extendFamily_new (v : (frameQuiver d v₀).I₀) (c : Frame d) :
    arrowMoment (1 : ℂ) (extendFamily G u) (fun e => (sourceFactor (1 : ℂ) (extendFamily G u) e)⁻¹)
      (fun e => (targetFactor (1 : ℂ) (extendFamily G u) e)⁻¹) v (frame d v₀ c) = 1 := by
  have h1 : ∀ {x : (frameQuiver d v₀).I₀} (h : x = v),
      atVertexMatrix h (1 : Matrix (Fin (frameDim d v₀ x)) (Fin (frameDim d v₀ x)) T) = 1 := by
    rintro x rfl
    rfl
  unfold arrowMoment
  simp only [sourceFactor_extendFamily_new, targetFactor_extendFamily_new, inv_one]
  split_ifs <;> simp only [h1, mul_one]

/-- The moment matrix of an old arrow at an old vertex. -/
theorem arrowMoment_extendFamily_old (v : Q.I₀) (e : Q.I₁) :
    arrowMoment (1 : ℂ) (extendFamily G u) (fun e => (sourceFactor (1 : ℂ) (extendFamily G u) e)⁻¹)
      (fun e => (targetFactor (1 : ℂ) (extendFamily G u) e)⁻¹) (Sum.inl v) (toLex (.inl e)) =
    arrowMoment (1 : ℂ) G (fun e => (sourceFactor (1 : ℂ) G e)⁻¹)
      (fun e => (targetFactor (1 : ℂ) G e)⁻¹) v e := by
  unfold arrowMoment
  beta_reduce
  rw [← sourceFactor_extendFamily_old (u := u) e, ← targetFactor_extendFamily_old (u := u) e]
  by_cases hs : Q.s e = v
  · by_cases ht : Q.t e = v
    · rw [dif_pos hs, dif_pos ht]
      exact (dif_pos (congrArg Sum.inl hs)).trans (dif_pos (congrArg Sum.inl ht))
    · rw [dif_pos hs, dif_neg ht]
      exact (dif_pos (congrArg Sum.inl hs)).trans (dif_neg fun h => ht (Sum.inl.inj h))
  · rw [dif_neg hs]
    refine (dif_neg fun h => hs (Sum.inl.inj h)).trans ?_
    by_cases ht : Q.t e = v
    · rw [dif_pos ht]
      exact dif_pos (congrArg Sum.inl ht)
    · rw [dif_neg ht]
      exact dif_neg fun h => ht (Sum.inl.inj h)

/-- The moment matrix of an old arrow at a new vertex is one. -/
theorem arrowMoment_extendFamily_inr (c : Frame d) (e : Q.I₁) :
    arrowMoment (1 : ℂ) (extendFamily G u) (fun e => (sourceFactor (1 : ℂ) (extendFamily G u) e)⁻¹)
      (fun e => (targetFactor (1 : ℂ) (extendFamily G u) e)⁻¹) (Sum.inr c) (toLex (.inl e)) =
    1 := by
  unfold arrowMoment
  exact (dif_neg nofun).trans (dif_neg nofun)

end Moment

/-- The descending list of a sum of two ordered sets, the second one greater. -/
theorem sort_reverse_sumLex {α β : Type} [LinearOrder α] [LinearOrder β] [Fintype α] [Fintype β] :
    (Finset.univ : Finset (α ⊕ₗ β)).sort.reverse =
      (Finset.univ : Finset β).sort.reverse.map (fun b => toLex (Sum.inr b)) ++
        (Finset.univ : Finset α).sort.reverse.map fun a => toLex (Sum.inl a) := by
  have h : ∀ {γ : Type} [LinearOrder γ] [Fintype γ],
      (Finset.univ : Finset γ).sort.reverse.Pairwise (· > ·) := fun {γ} _ _ =>
    List.pairwise_reverse.2 (Finset.sortedLT_sort (Finset.univ : Finset γ)).pairwise
  refine List.Pairwise.eq_of_mem_iff h (List.pairwise_append.2 ⟨List.pairwise_map.2
    (h.imp fun hab => Sum.Lex.inr_lt_inr_iff.2 hab), List.pairwise_map.2
    (h.imp fun hab => Sum.Lex.inl_lt_inl_iff.2 hab), ?_⟩) fun a => ?_
  · simp only [List.mem_map]
    rintro _ ⟨b, -, rfl⟩ _ ⟨a, -, rfl⟩
    exact Sum.Lex.inl_lt_inr a b
  · induction a using Lex.rec with
    | _ a => cases a <;> simp

/-- A homomorphism carries the inverse of an invertible matrix to that of the image. -/
theorem map_inv_of_isUnit {R : Type} [CommRing R] [Algebra ℂ R] (f : R →ₐ[ℂ] T) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A) : A⁻¹.map f = (A.map f)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← Matrix.map_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).1 hA), map_one_matrix])).symm

/-- The moment matrices at a point. -/
theorem map_momentMap_framed {P : SourceTargetQuiver.{0, 0}} [DecidableEq P.I₀] [Fintype P.I₁]
    [LinearOrder P.I₁] {δ : P.I₀ → ℕ} (y : FramedCoordinateRing ℂ P δ →ₐ[ℂ] T)
    {G : P.MatrixFamily δ T} (hG : ∀ a, (FramedCoordinateRing.gen ℂ P δ a).map y = G a) (v : P.I₀) :
    (FramedCoordinateRing.momentMap ℂ P δ v).map y = momentProduct (1 : ℂ) G
      (fun e => (sourceFactor (1 : ℂ) G e)⁻¹) (fun e => (targetFactor (1 : ℂ) G e)⁻¹) v := by
  obtain rfl : (fun a => (FramedCoordinateRing.gen ℂ P δ a).map y) = G := funext hG
  rw [FramedCoordinateRing.momentMap, map_momentProduct]
  congr 1 <;> funext e
  · rw [map_inv_of_isUnit y (isUnit_framedFactors e).1, map_sourceFactor]
  · rw [map_inv_of_isUnit y (isUnit_framedFactors e).2, map_targetFactor]

section Product

variable [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)]
  {G : Q.MatrixFamily d T} {u : FramePlace (frameDim d v₀) (frame d v₀) → T}

/-- The moment matrices are the products over the old arrows. -/
theorem momentProduct_extendFamily (v : (frameQuiver d v₀).I₀) :
    momentProduct (1 : ℂ) (extendFamily G u)
        (fun e => (sourceFactor (1 : ℂ) (extendFamily G u) e)⁻¹)
        (fun e => (targetFactor (1 : ℂ) (extendFamily G u) e)⁻¹) v =
      ((Finset.univ : Finset Q.I₁).sort.reverse.map fun e => arrowMoment (1 : ℂ) (extendFamily G u)
        (fun e => (sourceFactor (1 : ℂ) (extendFamily G u) e)⁻¹)
        (fun e => (targetFactor (1 : ℂ) (extendFamily G u) e)⁻¹) v (toLex (.inl e))).prod := by
  rw [momentProduct, sort_reverse_sumLex, List.map_append, List.prod_append, List.map_map,
    List.map_map, List.prod_eq_one, one_mul]
  · rfl
  · intro M hM
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hM
    exact arrowMoment_extendFamily_new v c

theorem momentProduct_extendFamily_inl (v : Q.I₀) :
    momentProduct (1 : ℂ) (extendFamily G u)
        (fun e => (sourceFactor (1 : ℂ) (extendFamily G u) e)⁻¹)
        (fun e => (targetFactor (1 : ℂ) (extendFamily G u) e)⁻¹) (Sum.inl v) =
      momentProduct (1 : ℂ) G (fun e => (sourceFactor (1 : ℂ) G e)⁻¹)
        (fun e => (targetFactor (1 : ℂ) G e)⁻¹) v :=
  (momentProduct_extendFamily _).trans
    (congrArg List.prod (List.map_congr_left fun e _ => arrowMoment_extendFamily_old v e))

theorem momentProduct_extendFamily_inr (c : Frame d) :
    momentProduct (1 : ℂ) (extendFamily G u)
        (fun e => (sourceFactor (1 : ℂ) (extendFamily G u) e)⁻¹)
        (fun e => (targetFactor (1 : ℂ) (extendFamily G u) e)⁻¹) (Sum.inr c) = 1 := by
  refine (momentProduct_extendFamily _).trans (List.prod_eq_one fun M hM => ?_)
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hM
  exact arrowMoment_extendFamily_inr c e

end Product

/-- The factors of the extended family are invertible. -/
theorem isUnit_extendFamily [DecidableEq Q.I₀] {G : Q.MatrixFamily d T}
    (hG : ∀ e, IsUnit (sourceFactor (1 : ℂ) G e) ∧ IsUnit (targetFactor (1 : ℂ) G e))
    (u : FramePlace (frameDim d v₀) (frame d v₀) → T) (e : (frameQuiver d v₀).I₁) :
    IsUnit (sourceFactor (1 : ℂ) (extendFamily G u) e) ∧
      IsUnit (targetFactor (1 : ℂ) (extendFamily G u) e) := by
  induction e using Lex.rec with
  | _ e =>
    cases e with
    | inl e =>
      rw [sourceFactor_extendFamily_old, targetFactor_extendFamily_old]
      exact hG e
    | inr c =>
      rw [sourceFactor_extendFamily_new, targetFactor_extendFamily_new]
      exact ⟨isUnit_one, isUnit_one⟩

/-- **A point of the old locus, and values at the new arrows, give a point of the new one** that is
zero at the reverses of the new arrows. -/
theorem exists_extendPoint [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
    [LinearOrder (Frame d)] (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] T)
    (u : FramePlace (frameDim d v₀) (frame d v₀) → T) :
    ∃ y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] T,
      (∀ a i k, y (oldFamily (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _) a i k) =
        x (FramedCoordinateRing.gen ℂ Q d a i k)) ∧
      (∀ c i k, y (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _ (.inl (frame d v₀ c)) i k) =
        u ⟨c, (i, k)⟩) ∧
      (∀ c i k, y (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _ (.inr (frame d v₀ c)) i k) = 0) ∧
      (∀ v i k, y (FramedCoordinateRing.momentMap ℂ (frameQuiver d v₀) _ (Sum.inl v) i k) =
        x (FramedCoordinateRing.momentMap ℂ Q d v i k)) ∧
      ∀ c i k, y (FramedCoordinateRing.momentMap ℂ (frameQuiver d v₀) _ (Sum.inr c) i k) = 1 := by
  let G : Q.MatrixFamily d T := fun a => (FramedCoordinateRing.gen ℂ Q d a).map x
  have hG : ∀ e, IsUnit (sourceFactor (1 : ℂ) G e) ∧ IsUnit (targetFactor (1 : ℂ) G e) := by
    intro e
    rw [← map_sourceFactor, ← map_targetFactor]
    exact ⟨(isUnit_framedFactors e).1.map x.mapMatrix, (isUnit_framedFactors e).2.map x.mapMatrix⟩
  let y := framedHom (extendFamily G u) (fun e => (isUnit_extendFamily hG u e).1)
    fun e => (isUnit_extendFamily hG u e).2
  have h : ∀ a i k, y (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) _ a i k) =
    extendFamily G u a i k := framedHom_gen _ _ _
  have hy := map_momentMap_framed y (G := extendFamily G u) fun a => Matrix.ext (h a)
  refine ⟨y, ?_, fun c => h (.inl (frame d v₀ c)), fun c => h (.inr (frame d v₀ c)),
    fun v i k => ?_, fun c i k => ?_⟩
  · rintro (a | a)
    · exact h (.inl (toLex (.inl a)))
    · exact h (.inr (toLex (.inl a)))
  · exact (congrFun (congrFun (((hy (Sum.inl v)).trans (momentProduct_extendFamily_inl v)).trans
      (map_momentMap_framed x (fun _ => rfl) v).symm) i) k)
  · refine (congrFun (congrFun ((hy (Sum.inr c)).trans (momentProduct_extendFamily_inr c)) i)
      k).trans ?_
    obtain rfl := Subsingleton.elim (α := Fin 1) i k
    exact Matrix.one_apply_eq i

end FurtherProofs.QuiverAzumaya

end
