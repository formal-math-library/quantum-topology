import Canon.Lemmas.GeometricCanonicalBasis.SplitRepresentation
import Canon.Lemmas.GeometricCanonicalBasis.SplitAdapted

/-!
# The decomposition of the bundle at a vertex by lines

The lines at one vertex of a representation with a decomposition into lines, together with the
complement of their sum, are a decomposition of the whole bundle at this vertex.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Rank

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-- Over a field the image of a line has dimension one. -/
theorem IsLine.rank_eq_one {f : Matrix J J K} (hf : IsLine f) : f.rank = 1 := by
  have h₀ : f ≠ 0 := by
    rintro rfl
    simpa using hf.2
  obtain ⟨a, b, hab⟩ : ∃ a b, f a b ≠ 0 := by
    by_contra! h
    exact h₀ (Matrix.ext h)
  have e : f = Matrix.vecMulVec (fun p => f p b) fun q => f a q / f a b := by
    ext p q
    rw [Matrix.vecMulVec_apply, ← mul_div_assoc, eq_div_iff hab]
    exact hf.1 p a q b
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h => h₀ ?_)
  · rw [e]
    exact Matrix.rank_vecMulVec_le _ _
  · exact (LinearEquiv.map_eq_zero_iff Matrix.toLin').1
      (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h))

/-- The ranks of the summands of a vector space add up to its dimension. -/
theorem sum_rank_of_complete {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → Matrix J J K}
    (he : CompleteOrthogonalIdempotents e) : ∑ s, (e s).rank = Fintype.card J := by
  let φ : (J → K) ≃ₗ[K] ∀ s, LinearMap.range (e s).mulVecLin := {
    toFun v s := ⟨(e s).mulVec v, v, rfl⟩
    map_add' v w := funext fun s => Subtype.ext (Matrix.mulVec_add _ _ _)
    map_smul' c v := funext fun s => Subtype.ext (Matrix.mulVec_smul _ _ _)
    invFun v := ∑ s, (v s : J → K)
    left_inv v := by
      change ∑ s, (e s).mulVec v = v
      rw [← Matrix.sum_mulVec, he.complete, Matrix.one_mulVec]
    right_inv v := by
      funext s
      refine Subtype.ext ?_
      change (e s).mulVec (∑ r, (v r : J → K)) = v s
      have key (r) : (e s).mulVec (v r : J → K) = if r = s then (v r : J → K) else 0 := by
        obtain ⟨v', hv'⟩ := (v r).2
        rw [← hv', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
        split_ifs with h
        · rw [h, (he.idem s).eq]
        · rw [he.ortho (Ne.symm h), Matrix.zero_mulVec]
      rw [Matrix.mulVec_sum]
      simp [key] }
  have := φ.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype] at this
  exact this.symm

end Rank

section Summands

variable {I Ω : Type u} {out inn : Ω → I} {n N : ℕ} {R S : Type*} [CommRing R] [CommRing S]
  {w : Fin n → I} {ρ : Ω → Fin n → Fin n → Prop} {x : Ω → Matrix (Fin N) (Fin N) R}
  {f : Fin n → Matrix (Fin N) (Fin N) R}

open Classical in
/-- The complement of the sum of the lines at the vertex `i`, followed by the lines, where the lines
at other vertices are replaced by zero. -/
noncomputable def vertexSummands (w : Fin n → I) (f : Fin n → Matrix (Fin N) (Fin N) R) (i : I) :
    Fin (n + 1) → Matrix (Fin N) (Fin N) R :=
  Fin.cons (1 - ∑ q with w q = i, f q) fun q => if w q = i then f q else 0

/-- At the vertex of the line `r` the summand after the complement with this number is the line. -/
theorem vertexSummands_succ (r : Fin n) : vertexSummands w f (w r) r.succ = f r := by
  simp [vertexSummands]

/-- The summands at a vertex commute with ring homomorphisms. -/
theorem map_vertexSummands (φ : R →+* S) (i : I) (s : Fin (n + 1)) :
    (vertexSummands w f i s).map φ = vertexSummands w (fun q => (f q).map φ) i s := by
  refine Fin.cases ?_ (fun q => ?_) s
  · exact (map_sub (φ.mapMatrix (m := Fin N)) _ _).trans (by rw [map_one, map_sum]; rfl)
  · simp only [vertexSummands, Fin.cons_succ]
    split_ifs
    · rfl
    · exact Matrix.map_zero _ (map_zero φ)

/-- The lines at a vertex and their complement are a decomposition of the whole space. -/
theorem IsLineSplitting.complete (h : IsLineSplitting out inn w ρ x f) (i : I) :
    CompleteOrthogonalIdempotents (vertexSummands w f i) := by
  classical
  have ho : OrthogonalIdempotents fun q => if w q = i then f q else 0 := {
    idem q := by
      split_ifs
      · exact (h.isLine q).mul_self
      · exact mul_zero _
    ortho q r hqr := by
      dsimp only
      split_ifs with hq hr
      · exact h.mul_eq_zero q r hqr (hq.trans hr.symm)
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _ }
  have e : vertexSummands w f i = (Option.elim · (1 - ∑ q, if w q = i then f q else 0) fun q =>
      if w q = i then f q else 0) ∘ finSuccEquiv n := by
    funext s
    refine Fin.cases ?_ (fun q => ?_) s
    · simp [vertexSummands, Finset.sum_filter]
    · simp [vertexSummands]
  rw [e, CompleteOrthogonalIdempotents.equiv]
  exact .option ho

/-- A decomposition is determined by its lines. -/
theorem vertexSummands_eq {F : Fin (n + 1) → Matrix (Fin N) (Fin N) R} (hF : ∑ s, F s = 1) {i : I}
    (h₀ : ∀ q, w q ≠ i → F q.succ = 0) (hf : ∀ q, w q = i → f q = F q.succ) :
    vertexSummands w f i = F := by
  classical
  have hq (q : Fin n) : (if w q = i then f q else 0) = F q.succ := by
    split_ifs with h
    · exact hf q h
    · exact (h₀ q h).symm
  funext s
  refine Fin.cases ?_ (fun q => ?_) s
  · simp only [vertexSummands, Fin.cons_zero]
    rw [Finset.sum_filter, ← hF, Fin.sum_univ_succ, Finset.sum_congr rfl fun q _ => hq q,
      add_sub_cancel_right]
  · simp only [vertexSummands, Fin.cons_succ]
    exact hq q

open Classical in
/-- The sum of the summands from a line on is the sum of the lines at the vertex from it on. -/
theorem sum_vertexSummands (i : I) (q : Fin n) :
    ∑ s with q.succ ≤ s, vertexSummands w f i s = ∑ s with w s = i ∧ q ≤ s, f s := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, if_neg (by simp), zero_add, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [vertexSummands, Fin.cons_succ, Fin.succ_le_succ_iff, ite_and]
  split_ifs <;> rfl

/-- Each arrow maps a summand into the sum of the summands from the same number on. -/
theorem IsLineSplitting.stable_vertexSummands
    (h : IsLineSplitting out inn w (fun _ r s => r ≤ s) x f) (a : Ω) (r : Fin (n + 1)) :
    (∑ s with r ≤ s, vertexSummands w f (inn a) s) * x a * vertexSummands w f (out a) r =
      x a * vertexSummands w f (out a) r := by
  classical
  refine Fin.cases ?_ (fun q => ?_) r
  · simp [(h.complete (inn a)).complete]
  · rw [sum_vertexSummands]
    simp only [vertexSummands, Fin.cons_succ]
    split_ifs with hq
    · convert h.stable a q hq
    · simp

/-- A decomposition at every vertex whose members at other vertices vanish gives a decomposition
into lines. -/
theorem isSplitting_of_complete {F : I → Fin (n + 1) → Matrix (Fin N) (Fin N) R}
    (hF : ∀ i, CompleteOrthogonalIdempotents (F i)) (h₀ : ∀ q i, w q ≠ i → F i q.succ = 0)
    (h₁ : ∀ q, IsLine (F (w q) q.succ)) (hst : ∀ a r, (∑ s with r ≤ s, F (inn a) s) * x a *
      F (out a) r = x a * F (out a) r) :
    IsLineSplitting out inn w (fun _ r s => r ≤ s) x fun q => F (w q) q.succ where
  isLine := h₁
  mul_eq_zero r s hrs hw := by
    rw [hw]
    exact (hF (w s)).ortho fun h => hrs (Fin.succ_injective _ h)
  stable a r hr := by
    have e := sum_vertexSummands (w := w) (f := fun q => F (w q) q.succ) (inn a) r
    rw [vertexSummands_eq (hF _).complete (fun q => h₀ q _) fun q hq => hq ▸ rfl] at e
    have := hst a r.succ
    rw [e, ← hr] at this
    convert this

end Summands

section Scheme

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {N n : ℕ}
  {w : Fin n → I} {ν : Fin (n + 1) → I → ℕ}

/-- A representation with a decomposition into lines has a stable flag. -/
theorem exists_hom_flagScheme_of_isSplitting (hν : ∀ i, ∑ r, ν r i = N)
    (h₁ : ∀ r, ν r.succ (w r) = 1) (h₀ : ∀ r i, w r ≠ i → ν r.succ i = 0) {T : Scheme.{u}}
    {x : T ⟶ repSpace out inn k fun _ => N} {f : Fin n → Matrix (Fin N) (Fin N) Γ(T, ⊤)}
    (h : IsLineSplitting (N := N) out inn w (fun _ r s => r ≤ s) (pointMatrix x) f) :
    ∃ y : T ⟶ flagScheme out inn k (fun _ => N) ν, y ≫ flagMap out inn k (fun _ => N) ν = x ∧
      ∀ i, (flagPoint y i).IsSplitBy (vertexSummands w f i) := by
  refine exists_hom_flagScheme_of_idempotents hν x (vertexSummands w f)
    (fun i => (h.complete i).toOrthogonalIdempotents) (fun i t => ?_) h.stable_vertexSummands
  let φ := (T.evaluation ⊤ t trivial).hom
  have hφ := h.map φ
  have hs (q : Fin n) : ((vertexSummands w f i q.succ).map φ).rank = ν q.succ i := by
    rw [map_vertexSummands]
    simp only [vertexSummands, Fin.cons_succ]
    split_ifs with hq
    · rw [(hφ.isLine q).rank_eq_one, ← hq, h₁]
    · rw [Matrix.rank_zero, h₀ q i hq]
  have hsum := sum_rank_of_complete (hφ.complete i)
  simp only [← map_vertexSummands] at hsum
  have hνi := hν i
  rw [Fin.sum_univ_succ] at hsum hνi
  rw [Finset.sum_congr rfl fun q _ => hs q, Fintype.card_fin] at hsum
  exact Fin.cases (add_right_cancel (hsum.trans hνi.symm)) hs

end Scheme

end ComparisonTheorems.GeometricCanonicalBasis
