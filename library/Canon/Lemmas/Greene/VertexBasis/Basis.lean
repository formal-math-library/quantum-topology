/-
Vertex bases of changemaker lattices and the Berge list.
-/
import Canon.Lemmas.Greene.BergeList
import Canon.Lemmas.Greene.ChangemakerBasis
import Canon.Lemmas.Greene.Gerstein
import Canon.Lemmas.Greene.HomologyClass
import Canon.Lemmas.Greene.VertexBasis.Chain
import Canon.Lemmas.Greene.VertexBasis.Segment
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Vertex bases of changemaker lattices

A chain of vectors orthogonal to a changemaker `σ` that spans its standard basis is a vertex
basis.  The numerator of its norms is the norm of `σ`, its weight `k` satisfies `q k² ≡ -1`
modulo `p`, and by Gerstein's theorem it then serves every string of the same linear lattice.

## Main definitions

* `Greene.IsVertexBasis`, `Greene.HasBergeBasis`.

## Main statements

* `Greene.HasBergeBasis.exists_isBergeParameter`: Greene's Theorem 1.7 from a vertex basis.
-/

namespace Greene

open Finset Matrix

variable {n : ℕ}

/-- A chain of vectors orthogonal to `σ`, of norms at least two, spanning the standard vectors. -/
structure IsVertexBasis (σ : Fin (n + 1) → ℤ) (xs : List (Fin (n + 1) → ℤ)) : Prop where
  /-- The vectors form a chain. -/
  chain : IsChainList xs
  /-- The vectors are orthogonal to `σ`. -/
  orth : ∀ x ∈ xs, x ⬝ᵥ σ = 0
  /-- The norms are at least two. -/
  two_le : ∀ a ∈ norms xs, 2 ≤ a
  /-- The standard vectors are combinations of them. -/
  span : ∀ j : Fin (n + 1), j ≠ 0 → standardVector σ j ∈ Submodule.span ℤ {x | x ∈ xs}

/-- The norms of vectors with their entries at `0`. -/
def decoration (xs : List (Fin (n + 1) → ℤ)) : List (ℤ × ℤ) :=
  xs.map fun x => (x ⬝ᵥ x, x ⬝ᵥ unit 0)

/-- The decoration of a concatenation. -/
@[simp] theorem decoration_append (l m : List (Fin (n + 1) → ℤ)) :
    decoration (l ++ m) = decoration l ++ decoration m :=
  List.map_append ..

/-- The decoration by the first vector. -/
@[simp] theorem decoration_cons (x : Fin (n + 1) → ℤ) (l : List (Fin (n + 1) → ℤ)) :
    decoration (x :: l) = (x ⬝ᵥ x, x ⬝ᵥ unit 0) :: decoration l := rfl

/-- The decoration of nothing. -/
@[simp] theorem decoration_nil : decoration ([] : List (Fin (n + 1) → ℤ)) = [] := rfl

/-- The norms are the first components of the decoration. -/
@[simp] theorem map_fst_decoration (l : List (Fin (n + 1) → ℤ)) :
    (decoration l).map Prod.fst = norms l := by
  simp [decoration, norms, Function.comp_def]

/-- Vectors that vanish at `0` weigh nothing. -/
theorem weightSum_decoration_eq_zero {pre : List ℤ} {l : List (Fin (n + 1) → ℤ)}
    (h : ∀ x ∈ l, x ⬝ᵥ unit 0 = 0) : weightSum pre (decoration l) = 0 :=
  weightSum_eq_zero fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h x hx

/-- A changemaker with a vertex basis whose parameters are on the Berge list. -/
def HasBergeBasis (σ : Fin (n + 1) → ℤ) : Prop :=
  ∃ xs, IsVertexBasis σ xs ∧
    (IsBergeParameter (num (norms xs)) (weightSum [] (decoration xs)) ∨
      IsBergeParameter (num (norms xs)) (-weightSum [] (decoration xs)))

/-- The weight as a sum over the indices. -/
theorem weightSum_eq_sum : ∀ (pre : List ℤ) (d : List (ℤ × ℤ)),
    weightSum pre d = ∑ i : Fin d.length, num (pre ++ (d.map Prod.fst).take i) * d[i].2
  | pre, [] => by simp
  | pre, (a, c) :: d => by
    rw [weightSum_cons, weightSum_eq_sum (pre ++ [a]) d]
    simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons]
    simp [mul_comm c]

namespace IsVertexBasis

variable {σ : Fin (n + 1) → ℤ} {xs : List (Fin (n + 1) → ℤ)}

/-- The vectors in the lattice. -/
def vec (hb : IsVertexBasis σ xs) (i : Fin (norms xs).length) : perp σ :=
  ⟨xs[(i : ℕ)]'(by simpa [norms] using i.isLt), hb.orth _ (List.getElem_mem _)⟩

/-- They have the chain matrix as Gram matrix. -/
theorem perpForm_vec (hb : IsVertexBasis σ xs) (i j : Fin (norms xs).length) :
    perpForm σ (hb.vec i) (hb.vec j) = chainMatrix (norms xs) i j := by
  rw [perpForm_apply, vec, vec, hb.chain.dotProduct_get]
  simp [chainMatrix, Fin.ext_iff]

/-- They span the lattice. -/
theorem span_vec (hb : IsVertexBasis σ xs) (h : IsChangemaker σ) :
    Submodule.span ℤ (Set.range hb.vec) = ⊤ := by
  rw [eq_top_iff, ← h.standardBasis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hset : {x | x ∈ xs} = (perp σ).subtype '' Set.range hb.vec := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨_, ⟨⟨i, by simpa [norms] using hi⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact List.getElem_mem _
  have := hb.span i.succ (Fin.succ_ne_zero i)
  rw [hset, Submodule.span_image] at this
  obtain ⟨y, hy, hyv⟩ := this
  rw [h.standardBasis_apply, show h.standard (Fin.succ_ne_zero i) = y from Subtype.ext hyv.symm]
  exact hy

/-- **The numerator of the norms is the norm of the changemaker.** -/
theorem num_norms (hb : IsVertexBasis σ xs) (h : IsChangemaker σ) :
    num (norms xs) = σ ⬝ᵥ σ := by
  obtain ⟨e, -, hev⟩ :=
    LinearLatticeData.exists_isometry_of_chain hb.two_le hb.vec (hb.span_vec h) hb.perpForm_vec
  let c := (LinearLatticeData.vertexBasis (norms xs)).map e.symm
  have hc : ∀ i, c i = hb.vec i := fun i => by
    rw [Module.Basis.map_apply, LinearLatticeData.vertexBasis_apply, ← hev i,
      e.symm_apply_apply]
  let b := h.standardBasis.reindex (h.standardBasis.indexEquiv c)
  have hG : (LinearMap.BilinForm.toMatrix b (perpForm σ)).det = σ ⬝ᵥ σ := by
    rw [← h.det_gram_standardBasis,
      ← Matrix.det_submatrix_equiv_self (h.standardBasis.indexEquiv c).symm]
    congr 1
    ext i j
    simp [b, LinearMap.BilinForm.toMatrix_apply]
  have hT : LinearMap.BilinForm.toMatrix c (perpForm σ) = chainMatrix (norms xs) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, hc, hc, hb.perpForm_vec]
  have hconv := congrArg Matrix.det
    (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c (perpForm σ))
  rw [hT, det_chainMatrix, det_mul, det_mul, det_transpose, hG] at hconv
  have hu : IsUnit (b.toMatrix c).det :=
    IsUnit.of_mul_eq_one _ (by
      rw [← det_mul, b.toMatrix_mul_toMatrix_flip c, det_one])
  rcases Int.isUnit_iff.1 hu with e' | e' <;> rw [e'] at hconv <;> linarith

/-- **The weight is a class with `q k² ≡ -1`.** -/
theorem dvd_den_mul_weightSum_sq_add_one (hb : IsVertexBasis σ xs) (h : IsChangemaker σ) :
    num (norms xs) ∣ den (norms xs) * weightSum [] (decoration xs) ^ 2 + 1 := by
  rcases xs with _ | ⟨x₀, t⟩
  · simp
  generalize hxs : x₀ :: t = xs at hb ⊢
  have hlen : xs.length = t.length + 1 := by rw [← hxs]; rfl
  let x : Fin (t.length + 1) → Fin (n + 1) → ℤ := fun i => xs[(i : ℕ)]'(i.isLt.trans_eq hlen.symm)
  let ν : Fin (t.length + 1) → ℤ := fun i => x i ⬝ᵥ x i
  have hν : List.ofFn ν = norms xs := List.ext_getElem (by simp [norms, hlen]) fun i h1 h2 => by
    rw [List.getElem_ofFn]
    simp [ν, x, norms]
  have hg : ∀ i j, x i ⬝ᵥ x j =
      if i = j then ν i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := fun i j => by
    rw [hb.chain.dotProduct_get]
    simp [ν, x, Fin.ext_iff, norms]
  have hsp : ∀ w : Fin (n + 1) → ℤ, w ⬝ᵥ σ = 0 →
      ∃ c : Fin (t.length + 1) → ℤ, w = ∑ i, c i • x i := fun w hw => by
    have hmem : (⟨w, hw⟩ : perp σ) ∈ Submodule.span ℤ (Set.range hb.vec) := by
      rw [hb.span_vec h]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
    have hl : (norms xs).length = t.length + 1 := by simp [norms, hlen]
    refine ⟨c ∘ Fin.cast hl.symm, ?_⟩
    have := congrArg Subtype.val hc
    rw [Submodule.coe_sum] at this
    change _ = w at this
    rw [← this, ← Equiv.sum_comp (finCongr hl.symm)]
    exact Finset.sum_congr rfl fun i _ => rfl
  have key := dvd_den_mul_homologyClass_sq_add_one σ 0 h.zero_eq ν x hg
    (fun i => hb.orth _ (List.getElem_mem _)) hsp (by rw [hν, hb.num_norms h])
    (by rw [hν]; exact num_pos _ hb.two_le)
  have hd : (decoration xs).length = t.length + 1 := by simp [decoration, hlen]
  have hk : homologyClass ν x 0 = weightSum [] (decoration xs) := by
    rw [weightSum_eq_sum, homologyClass, weightedVertexSum, Finset.sum_apply,
      ← Equiv.sum_comp (finCongr hd)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, hν, map_fst_decoration, List.nil_append, x,
      finCongr_apply, Fin.val_cast, Fin.getElem_fin]
    congr 1
    simp only [decoration, List.getElem_map]
    rw [dotProduct_unit _ (Nat.zero_le n)]
    rfl
  rwa [hν, hk] at key

/-- The isometry with the lattice of the norms. -/
theorem exists_isometry (hb : IsVertexBasis σ xs) (h : IsChangemaker σ) :
    ∃ e : perp σ ≃ₗ[ℤ] (LinearLatticeData.ofString (norms xs)).lattice,
      ∀ x y, (LinearLatticeData.ofString (norms xs)).form (e x) (e y) = perpForm σ x y := by
  obtain ⟨e, he, -⟩ :=
    LinearLatticeData.exists_isometry_of_chain hb.two_le hb.vec (hb.span_vec h) hb.perpForm_vec
  exact ⟨e, he⟩

end IsVertexBasis

/-- **Greene, Theorem 1.7 from a vertex basis.** If a changemaker lattice with a Berge vertex
basis is isometric to the linear lattice of a string with numerator `p` and denominator `q`, some
pair `(p, k)` is on the Berge list with `q k² ≡ -1` or `q' k² ≡ -1` modulo `p`, where `q'` is the
denominator of the reversed string. -/
theorem HasBergeBasis.exists_isBergeParameter {σ : Fin (n + 1) → ℤ} (hσ : HasBergeBasis σ)
    (h : IsChangemaker σ) {l : List ℤ} (hl : ∀ a ∈ l, (2 : ℤ) ≤ a)
    (f : perp σ ≃ₗ[ℤ] (LinearLatticeData.ofString l).lattice)
    (hf : ∀ x y, (LinearLatticeData.ofString l).form (f x) (f y) = perpForm σ x y) :
    ∃ k, IsBergeParameter (num l) k ∧
      (num l ∣ den l * k ^ 2 + 1 ∨ num l ∣ den l.reverse * k ^ 2 + 1) := by
  obtain ⟨xs, hb, hk⟩ := hσ
  obtain ⟨e, he⟩ := hb.exists_isometry h
  have hdvd := hb.dvd_den_mul_weightSum_sq_add_one h
  obtain ⟨k, hkp, hksq⟩ : ∃ k, IsBergeParameter (num (norms xs)) k ∧
      k ^ 2 = weightSum [] (decoration xs) ^ 2 :=
    hk.elim (fun hk => ⟨_, hk, rfl⟩) fun hk => ⟨_, hk, neg_sq _⟩
  rw [← hksq] at hdvd
  rcases LinearLatticeData.eq_or_eq_reverse_of_isometry hl hb.two_le (f.symm.trans e)
    (fun x y => by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he, ← hf, f.apply_symm_apply,
        f.apply_symm_apply]) with e' | e'
  all_goals refine ⟨k, ?_, ?_⟩
  · rwa [e'] at hkp
  · exact Or.inl (by rwa [e'] at hdvd)
  · rwa [e', num_reverse] at hkp
  · exact Or.inr (by rw [e', num_reverse] at hdvd; exact hdvd)

end Greene
