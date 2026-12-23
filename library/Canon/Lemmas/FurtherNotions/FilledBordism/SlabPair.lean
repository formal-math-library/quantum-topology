import Canon.Lemmas.FurtherNotions.FilledBordism.Slab

/-!
# Two slabs side by side

Two compact oriented manifolds with boundary, each times an interval, have places among the bordisms
with coloured boundary that do not meet.

## Main results

* `FurtherNotions.exists_isSlab_pair`: the pair of disjoint bordisms.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Existence

variable {m : ℕ} {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup (m + 1 + 1)) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1 + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1 + 1))) E] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle (m + 1 + 1) E).TotalSpace}
  {W W' : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
  [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W'] [IsManifold (𝓡∂ (m + 1)) ∞ W']
  {K : Fin (m + 1 + 1) → SimplexCategory}

/-- The statement below for the dimension `m + 1`. -/
private theorem exists_isSlab_pair_succ
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion (m + 1 + 1) :
      Matrix.rotationGroup (m + 1 + 1) →* Matrix.orthogonalGroup (Fin (m + 1 + 1)) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ (m + 1)) W) (o' : Manifold.Orientation (𝓡∂ (m + 1)) W')
    (I : ∀ i, IntSimplex (K i).len 0)
    (hI : ∀ i : Fin (m + 1), (I i.castSucc).a 0 (ExtSimplex.vertex 0) < 0 ∧
      0 < (I i.castSucc).b (Fin.last _) (ExtSimplex.vertex 0))
    (hcut : ∀ (i : Fin (m + 1)) t, (I i.castSucc).a t (ExtSimplex.vertex 0) ≤ 0 →
      ¬0 ≤ (I i.castSucc).b t (ExtSimplex.vertex 0))
    (ha : ∀ s, (I (Fin.last (m + 1))).a 0 s = 0)
    (hb : ∀ s, (I (Fin.last (m + 1))).b (Fin.last _) s = 1) :
    ∃ (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (m + 1 + 1))) E (m + 1 + 1)
        (m + 1 + 1)).obj (2 : ℕ)).obj (op K)) _⦋0⦌) (r : ℕ) (u : W → Fin r → ℝ)
      (u' : W' → Fin r → ℝ),
      p.1.1 = I ∧ IsSlab φ (p.1.2 0) o u 0 1 ∧ IsSlab φ (p.1.2 1) o' u' 0 1 := by
  obtain ⟨N, i, h, hi, hii, hio, hh, hri, hbd, hdh⟩ := Checks.BoundedManifold.exists_closed_half o
  obtain ⟨N', i', h', hi', hii', hio', hh', hri', hbd', hdh'⟩ :=
    Checks.BoundedManifold.exists_closed_half o'
  obtain ⟨r, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ (m + 1))
    (M := N.carrier ⊕ N'.carrier)
  have hd : ∀ x, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (e ∘ Sum.inl) x =
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) e (Sum.inl x) := fun x => by
    rw [mfderiv_comp x (he.mdifferentiableAt (by simp))
      ((ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp)), mfderiv_sumInl (p := Sum.inl x)]
    rfl
  have hd' : ∀ x, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (e ∘ Sum.inr) x =
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) e (Sum.inr x) := fun x => by
    rw [mfderiv_comp x (he.mdifferentiableAt (by simp))
      ((ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp)), mfderiv_sumInr]
    rfl
  obtain ⟨σ, u, hσ, htr, hx, hu⟩ := exists_strSimplex_isSlab hφ hi hii hio hh hri hbd hdh
    (he.comp ContMDiff.inl) (hemb.injective.comp Sum.inl_injective)
    (fun x => (hd x).symm ▸ hde (Sum.inl x)) I hI hcut ha hb
  obtain ⟨σ', u', hσ', htr', hx', hu'⟩ := exists_strSimplex_isSlab hφ hi' hii' hio' hh' hri' hbd'
    hdh' (he.comp ContMDiff.inr) (hemb.injective.comp Sum.inr_injective)
    (fun x => (hd' x).symm ▸ hde (Sum.inr x)) I hI hcut ha hb
  have hdisj : Disjoint (GraphInf.support (EuclideanSpace ℝ (Fin (m + 1 + 1))) E σ.graphInf)
      (GraphInf.support (EuclideanSpace ℝ (Fin (m + 1 + 1))) E σ'.graphInf) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
    obtain ⟨x, hx⟩ := hx z hz
    obtain ⟨x', hx'⟩ := hx' z' hz'
    refine Sum.inl_ne_inr (hemb.injective (a₁ := Sum.inl x) (a₂ := Sum.inr x') ?_)
    ext k
    exact (hx k).symm.trans ((congrArg (fun t : TotalInf (m + 1 + 1) 0 => t.1 (k + 1))
      hzz').symm.trans (hx' k))
  let q : StableStrTuple (EuclideanSpace ℝ (Fin (m + 1 + 1))) E (m + 1 + 1) (m + 1 + 1) 2
      (fun i => (K i).len) 0 :=
    ⟨(I, ![σ.graphInf, σ'.graphInf]),
      ⟨r + 1, Fin.forall_fin_two.2 ⟨⟨σ, hσ, rfl⟩, ⟨σ', hσ', rfl⟩⟩⟩, fun β β' hβ => by
        fin_cases β <;> fin_cases β'
        exacts [absurd rfl hβ, hdisj, hdisj.symm, absurd rfl hβ]⟩
  exact ⟨⟨(I, fun β => ![σ.graphInf, σ'.graphInf] β ∩ GraphInf.halfSpace _ E (m + 1 + 1) 0), q, rfl,
    Fin.forall_fin_two.2 ⟨htr, htr'⟩, fun _ => rfl⟩, r + 1, u, u', rfl, hu, hu'⟩

end Existence

variable {n : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup (n + 1)) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1))) E] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle (n + 1) E).TotalSpace}
  {W W' : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]
  [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
  [ChartedSpace (EuclideanHalfSpace n) W'] [IsManifold (𝓡∂ n) ∞ W']
  {K : Fin (n + 1) → SimplexCategory}

/-- **Two compact oriented manifolds with boundary, each times an interval, are a pair of disjoint
bordisms with coloured boundary**, for every choice of intervals in the last direction that reach
from `0` to `1` and of intervals around `0` in the other directions. -/
theorem exists_isSlab_pair
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion (n + 1) :
      Matrix.rotationGroup (n + 1) →* Matrix.orthogonalGroup (Fin (n + 1)) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ n) W) (o' : Manifold.Orientation (𝓡∂ n) W')
    (I : ∀ i, IntSimplex (K i).len 0)
    (hI : ∀ i : Fin n, (I i.castSucc).a 0 (ExtSimplex.vertex 0) < 0 ∧
      0 < (I i.castSucc).b (Fin.last _) (ExtSimplex.vertex 0))
    (hcut : ∀ (i : Fin n) t, (I i.castSucc).a t (ExtSimplex.vertex 0) ≤ 0 →
      ¬0 ≤ (I i.castSucc).b t (ExtSimplex.vertex 0))
    (ha : ∀ s, (I (Fin.last n)).a 0 s = 0)
    (hb : ∀ s, (I (Fin.last n)).b (Fin.last _) s = 1) :
    ∃ (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj
        (2 : ℕ)).obj (op K)) _⦋0⦌) (r : ℕ) (u : W → Fin r → ℝ) (u' : W' → Fin r → ℝ),
      p.1.1 = I ∧ IsSlab φ (p.1.2 0) o u 0 1 ∧ IsSlab φ (p.1.2 1) o' u' 0 1 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact exists_isSlab_pair_succ hφ o o' I hI hcut ha hb

end FurtherNotions
