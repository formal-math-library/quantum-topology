/-
Integral surgery on a link as a knot surgery after the surgery on the other components.
-/
import Canon.Lemmas.FloerTheory.SlopeFillings.Coefficients
import Canon.Lemmas.GukovManolescu.PushedKnot
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.RationalSurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryCoreTube
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapSnoc
import Canon.Manifold3.RationalHomologySphere

/-!
# Integral surgery, one component at a time

An integral surgery on a link of a closed oriented 3-manifold is the surgery with the same
coefficient on the image of any one component in the surgery on the others.  Two integral
surgeries on one knot whose coefficients differ by one are integral surgeries on a knot of one
another.  An integral surgery on a link of the 3-sphere is a rational homology sphere exactly
when the determinant of its linking matrix is not zero.

## Main results

* `FloerTheory.SurgeryChain.exists_knot_surgery`
* `FloerTheory.SurgeryChain.exists_integral_surgery_of_succ`
* `FloerTheory.SurgeryChain.isRationalHomologySphere_iff_det_ne_zero`
-/

open scoped Manifold ContDiff
open Set Metric Manifold3

noncomputable section

namespace FloerTheory.SurgeryChain

section Relabel

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- Surgery does not depend on the order of the components. -/
theorem isOrientedDehnSurgery_sublink_perm (hs : IsOrientedDehnSurgery oY T p q oM)
    (σ : Equiv.Perm (Fin n)) :
    IsOrientedDehnSurgery oY (T.sublink σ.toEmbedding) (p ∘ σ) (q ∘ σ) oM := by
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap oY T p q oM).1 hs
  have hsame : ∀ y, y ∈ (L.sublink σ.toEmbedding).complement ↔ y ∈ L.complement := by
    intro y
    rw [Knot.Link.mem_complement, Knot.Link.mem_complement]
    exact ⟨fun h i t => by simpa using h (σ.symm i) t, fun h i t => h (σ i) t⟩
  obtain ⟨hemb, hgs, hor⟩ := isOpenEmbedding_of_preservesAt (oY := oY) (oM := oM)
    (U := (L.sublink σ.toEmbedding).complement) (f := g)
    (fun x hx => (hg.contMDiffAt_preservesAt ((hsame x).1 hx)).1)
    (fun x hx => (hg.contMDiffAt_preservesAt ((hsame x).1 hx)).2)
    (fun x hx y hy h => hg.injOn ((hsame x).1 hx) ((hsame y).1 hy) h)
  obtain ⟨hM, hT, h, r, s, -, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := hg
  refine ⟨hM, fun i => hT (σ i), fun y => g y, h ∘ σ, r ∘ σ, s ∘ σ, hemb, hgs, hor,
    fun i => hhs (σ i), fun i => hho (σ i), eq_univ_of_forall fun x => ?_, fun i => hdet (σ i),
    fun i y t u θ hy => hglue (σ i) ⟨y, (hsame y).1 y.2⟩ t u θ hy⟩
  rcases (hcov ▸ mem_univ x : x ∈ _ ∪ _) with ⟨y, hy⟩ | hx
  · exact Or.inl ⟨⟨y, (hsame y).2 y.2⟩, hy⟩
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
    exact Or.inr (mem_iUnion.2 ⟨σ.symm i, z, by simp⟩)

end Relabel

/-- A permutation which puts a given index last and keeps the order of the others. -/
theorem exists_perm_last {n : ℕ} (i : Fin (n + 1)) : ∃ σ : Equiv.Perm (Fin (n + 1)),
    σ (Fin.last n) = i ∧ ∀ j : Fin n, σ j.castSucc = i.succAbove j :=
  ⟨(finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' i).symm, by simp, fun j => by
    rw [← Fin.succAbove_last, Equiv.trans_apply, finSuccEquiv'_succAbove,
      finSuccEquiv'_symm_some]⟩

/-- **One component at a time.**  The surgeries on a link whose coefficients differ only in the
component `i` are, up to diffeomorphism, the surgeries on one knot in the surgery on the other
components. -/
theorem exists_knot_surgery (Y : BordismB.ClosedOrientedManifold 3) {n : ℕ}
    {L : Knot.Link (𝓡 3) Y.carrier (n + 1)} (T : Knot.Tube L)
    (hT : T.PreservesOrientation Y.orientation) (f : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    ∃ (e : Fin n ↪ Fin (n + 1)) (M : BordismB.ClosedOrientedManifold 3)
      (K : Knot.Link (𝓡 3) M.carrier 1) (U : Knot.Tube K),
      (∀ j, e j = i.succAbove j) ∧
      IsOrientedDehnSurgery Y.orientation (T.sublink e) (f ∘ e) (fun _ => 1) M.orientation ∧
      ∀ (a : ℤ) (N : BordismB.ClosedOrientedManifold 3),
        IsOrientedDehnSurgery Y.orientation T (Function.update f i a) (fun _ => 1) N.orientation →
        ∃ W : BordismB.ClosedOrientedManifold 3,
          IsOrientedDehnSurgery M.orientation U (fun _ => a) (fun _ => 1) W.orientation ∧
          ∃ φ : W.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, W.orientation.Preserves N.orientation φ := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_perm_last i
  set T' := T.sublink σ.toEmbedding
  have hT' : T'.PreservesOrientation Y.orientation := fun j => hT (σ j)
  obtain ⟨M, hM⟩ := exists_closed_isOrientedDehnSurgery Y
    (T'.sublink Fin.castSuccEmb) (fun j => hT' j.castSucc) (p := fun j => f (σ j.castSucc))
    (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hM
  obtain ⟨K, U, hU, hUg⟩ := hg.exists_pushedTube (T := T') (b := Fin.last n) hT'
    Fin.castSucc_ne_last
  refine ⟨Fin.castSuccEmb.trans σ.toEmbedding, M, K, U, hσ', hM, fun a N hN => ?_⟩
  obtain ⟨W, hW⟩ := exists_closed_isOrientedDehnSurgery M U hU (p := fun _ => a)
    (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨g₂, hg₂⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hW
  have h₁ := (hg.snoc (T := T') hT' (fun _ _ => rfl) (hUg 0) hg₂).isOrientedDehnSurgery
  have h₂ := isOrientedDehnSurgery_sublink_perm hN σ
  have hp : Function.update f i a ∘ σ = Fin.snoc (fun j => f (σ j.castSucc)) a := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [hσ]
    · simp [hσ', Fin.succAbove_ne]
  have hq : ((fun _ => 1) ∘ σ : Fin (n + 1) → ℤ) = Fin.snoc (fun _ => 1) 1 := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  rw [hp, hq] at h₂
  exact ⟨W, hW, h₁.exists_diffeomorph h₂⟩

/-- **Adjacent integral surgeries.**  Two integral surgeries on one knot whose coefficients differ
by one are integral surgeries on a knot of one another. -/
theorem exists_integral_surgery_of_succ {M N N' : BordismB.ClosedOrientedManifold 3}
    {K : Knot.Link (𝓡 3) M.carrier 1} {U : Knot.Tube K} {a δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (hN : IsOrientedDehnSurgery M.orientation U (fun _ => a) (fun _ => 1) N.orientation)
    (hN' : IsOrientedDehnSurgery M.orientation U (fun _ => a + δ) (fun _ => 1) N'.orientation) :
    ∃ (K' : Knot.Link (𝓡 3) N.carrier 1) (U' : Knot.Tube K') (b : ℤ),
      IsOrientedDehnSurgery N.orientation U' (fun _ => b) (fun _ => 1) N'.orientation := by
  obtain ⟨K', U', r, s, -, hdet, -, -, hiff⟩ := hN.exists_coreTube
  have h0 := hdet 0
  have h := (hiff (fun _ => 1 + s 0 * δ) (fun _ => -δ) N'.orientation).2 <| by
    convert hN' using 1 <;> funext i <;> obtain rfl := Subsingleton.elim i 0
    · linear_combination δ * h0
    · ring
  refine ⟨K', U', -δ - s 0, ?_⟩
  rcases hδ with rfl | rfl
  · exact SlopeFillings.isOrientedDehnSurgery_of_neg h (fun _ => by ring) fun _ => by ring
  · convert h using 2 <;> ring

section Sphere

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube L)

/-- The relation matrix of an integral surgery, with the coefficients apart. -/
theorem surgeryRelationMatrix_eq_add_diagonal (f : Fin n → ℤ) :
    surgeryRelationMatrix T f (fun _ => 1) =
      surgeryRelationMatrix T (fun _ => 0) (fun _ => 1) + Matrix.diagonal f := by
  ext a b
  simp [surgeryRelationMatrix_apply, Matrix.diagonal_apply, add_comm]

/-- The relation matrix of a sublink is a principal submatrix. -/
theorem surgeryRelationMatrix_sublink {m : ℕ} (e : Fin m ↪ Fin n) (f : Fin n → ℤ) :
    surgeryRelationMatrix (T.sublink e) (f ∘ e) (fun _ => 1) =
      (surgeryRelationMatrix T f (fun _ => 1)).submatrix e e := by
  ext a b
  rw [Matrix.submatrix_apply, surgeryRelationMatrix_apply, surgeryRelationMatrix_apply]
  rcases eq_or_ne a b with rfl | h
  · simp [Knot.Tube.corePair_sublink]
  · rw [if_neg h, if_neg (e.injective.ne h), Knot.Link.linkingMatrix_apply_of_ne _ _ h,
      Knot.Link.linkingMatrix_apply_of_ne _ _ (e.injective.ne h),
      Knot.Link.sphereLinkingNumber_sublink]

variable {T}

/-- An integral surgery on a link of the 3-sphere is a rational homology sphere exactly when the
determinant of its relation matrix is not zero. -/
theorem isRationalHomologySphere_iff_det_ne_zero {M : BordismB.ClosedOrientedManifold 3}
    {p q : Fin n → ℤ}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q M.orientation) :
    IsRationalHomologySphere (𝓡 3) M.carrier ↔ (surgeryRelationMatrix T p q).det ≠ 0 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hs.pathConnectedSpace
  rw [← Int.natAbs_ne_zero, ← hs.firstHomologyOrder_eq_natAbs_det]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.2.2.2.2.2
    exact Nat.card_pos.ne'
  · exact ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance, inferInstance,
      Nat.finite_of_card_ne_zero h⟩

end Sphere

end FloerTheory.SurgeryChain
