import Canon.Lemmas.GeometricCanonicalBasis.SequencePoints
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Exact sequences of trivial vector bundles

Let `A` and `B` be matrices of functions on a scheme `S` that are the maps of a short exact sequence
of trivial vector bundles: `B A = 0`, and at every point `A` is injective, `B` is surjective and the
kernel of `B` is the image of `A`. Such a sequence splits near every point of `S`, and so on all
stalks.

## Main definitions

* `IsSplitting A B L C`: the matrices `A` and `B` are the maps of a short exact sequence with the
  retraction `L` and the section `C`.
* `germMap A s`: the map on vectors of germs at `s`.

## Main results

* `IsExactPair.exists_opens_isSplitting`, `IsExactPair.exists_isSplitting`: splittings near a point
  and on the stalk.
* `IsSplitting.exists_basis`, `IsSplitting.exists_basis_ends`: bases of the two ends give a basis of
  the middle term, and conversely.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

section Matrices

variable {R R' t w n : Type*} [CommRing R] [CommRing R'] [Fintype t] [Fintype w] [Fintype n]
  [DecidableEq t] [DecidableEq w] [DecidableEq n]

/-- The matrices `A` and `B` are the maps of a short exact sequence of free modules that is split by
the retraction `L` of `A` and the section `C` of `B`. -/
structure IsSplitting (A : Matrix n w R) (B : Matrix t n R) (L : Matrix w n R) (C : Matrix n t R) :
    Prop where
  retraction_mul : L * A = 1
  mul_section : B * C = 1
  add : A * L + C * B = 1

variable {A : Matrix n w R} {B : Matrix t n R} {L : Matrix w n R} {C : Matrix n t R}

/-- If `L A = 1`, `B C = 1`, `B A = 0` and `L C = 0` and the numbers of rows and columns fit, then
the sequence of `A` and `B` is split exact. -/
theorem isSplitting_of_mul_eq (hn : Fintype.card n = Fintype.card t + Fintype.card w)
    (hL : L * A = 1) (hC : B * C = 1) (hBA : B * A = 0) (hLC : L * C = 0) :
    IsSplitting A B L C := by
  refine ⟨hL, hC, ?_⟩
  obtain ⟨e⟩ := Fintype.card_eq.1 (hn.trans (by rw [Fintype.card_sum, add_comm]) :
    Fintype.card n = Fintype.card (w ⊕ t))
  rw [← Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows_eq_one_comm e,
    Matrix.fromRows_mul_fromCols, hL, hBA, hC, hLC, Matrix.fromBlocks_one]

/-- If `B A = 0`, the matrix `A` has a left inverse, `B` has a right inverse and the numbers of rows
and columns fit, then `A` and `B` are the maps of a split exact sequence. -/
theorem exists_isSplitting (hn : Fintype.card n = Fintype.card t + Fintype.card w)
    (hBA : B * A = 0) (hL : L * A = 1) (hC : B * C = 1) : ∃ L, IsSplitting A B L C := by
  refine ⟨L - L * C * B, isSplitting_of_mul_eq hn ?_ hC hBA ?_⟩
  · rw [Matrix.sub_mul, hL, Matrix.mul_assoc, hBA, Matrix.mul_zero, sub_zero]
  · rw [Matrix.sub_mul, Matrix.mul_assoc (L * C), hC, Matrix.mul_one, sub_self]

namespace IsSplitting

variable (h : IsSplitting A B L C)
include h

/-- A ring homomorphism maps split exact sequences to split exact sequences. -/
theorem map (φ : R →+* R') : IsSplitting (A.map φ) (B.map φ) (L.map φ) (C.map φ) where
  retraction_mul := by
    rw [← Matrix.map_mul, h.retraction_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  mul_section := by
    rw [← Matrix.map_mul, h.mul_section, Matrix.map_one _ (map_zero _) (map_one _)]
  add := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), h.add,
      Matrix.map_one _ (map_zero _) (map_one _)]

/-- The composite of the two maps of a split exact sequence vanishes. -/
theorem mul_eq_zero : B * A = 0 := by
  have := congrArg (B * · * A) h.add
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, h.retraction_mul, Matrix.mul_one]
    at this
  rwa [← Matrix.mul_assoc B C, h.mul_section, Matrix.one_mul, add_eq_left] at this

/-- The retraction vanishes on the section. -/
theorem retraction_mul_section : L * C = 0 := by
  have := congrArg (L * · * C) h.add
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, h.mul_section, Matrix.mul_one]
    at this
  rwa [← Matrix.mul_assoc L A, h.retraction_mul, Matrix.one_mul, add_eq_left] at this

/-- Invertible matrices act on split exact sequences. -/
theorem mul {g g' : Matrix w w R} {p p' : Matrix t t R}
    (hg : g * g' = 1) (hp : p' * p = 1) : IsSplitting (A * g) (p * B) (g' * L) (C * p') where
  retraction_mul := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, h.retraction_mul, Matrix.one_mul,
      mul_eq_one_comm.1 hg]
  mul_section := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, h.mul_section, Matrix.one_mul,
      mul_eq_one_comm.1 hp]
  add := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc g, hg, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc p', hp, Matrix.one_mul, h.add]

/-- Every vector of the middle term is the sum of its two components. -/
theorem add_mulVec (v : n → R) : A.mulVec (L.mulVec v) + C.mulVec (B.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, h.add, Matrix.one_mulVec]

/-- The second map of a split exact sequence is surjective. -/
theorem surjective : Function.Surjective B.mulVecLin := fun v =>
  ⟨C.mulVec v, by
    change B.mulVec (C.mulVec v) = v
    rw [Matrix.mulVec_mulVec, h.mul_section, Matrix.one_mulVec]⟩

/-- The first map of a split exact sequence is injective. -/
theorem injective : Function.Injective A.mulVecLin :=
  Function.LeftInverse.injective (g := L.mulVec) fun v => by
    change L.mulVec (A.mulVec v) = v
    rw [Matrix.mulVec_mulVec, h.retraction_mul, Matrix.one_mulVec]

/-- The preimage in the middle term of a submodule of the quotient. -/
theorem comap_mulVecLin (P : Submodule R (t → R)) :
    P.comap B.mulVecLin = P.map C.mulVecLin ⊔ LinearMap.range A.mulVecLin := by
  refine le_antisymm (fun v hv => ?_) (sup_le ?_ ?_)
  · rw [← h.add_mulVec v, add_comm]
    exact Submodule.add_mem_sup ⟨_, hv, rfl⟩ ⟨_, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    change B.mulVec (C.mulVec v) ∈ P
    rwa [Matrix.mulVec_mulVec, h.mul_section, Matrix.one_mulVec]
  · rintro _ ⟨v, rfl⟩
    change B.mulVec (A.mulVec v) ∈ P
    rw [Matrix.mulVec_mulVec, h.mul_eq_zero, Matrix.zero_mulVec]
    exact zero_mem P

/-- The sequence is exact in the middle. -/
theorem ker_eq_range : LinearMap.ker B.mulVecLin = LinearMap.range A.mulVecLin := by
  rw [← Submodule.comap_bot, h.comap_mulVecLin, Submodule.map_bot, bot_sup_eq]

/-- The sequence is exact. -/
theorem exact : Function.Injective A.mulVecLin ∧ Function.Surjective B.mulVecLin ∧
    LinearMap.ker B.mulVecLin = LinearMap.range A.mulVecLin :=
  ⟨h.injective, h.surjective, h.ker_eq_range⟩

/-- Bases of the two ends of a split exact sequence give a basis of the middle term. -/
theorem exists_basis {J J' : Type*} (b : Module.Basis J R (t → R))
    (b' : Module.Basis J' R (w → R)) : ∃ c : Module.Basis (J ⊕ J') R (n → R),
      (∀ j, c (.inl j) = C.mulVec (b j)) ∧ ∀ j, c (.inr j) = A.mulVec (b' j) := by
  let e : ((t → R) × (w → R)) ≃ₗ[R] (n → R) := .ofLinearMap (C.mulVecLin.coprod A.mulVecLin)
    (B.mulVecLin.prod L.mulVecLin)
    (LinearMap.ext fun v => (add_comm _ _).trans (h.add_mulVec v))
    (LinearMap.ext fun v => Prod.ext
      (by
        change B.mulVec (C.mulVec v.1 + A.mulVec v.2) = v.1
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.mul_section,
          h.mul_eq_zero, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero])
      (by
        change L.mulVec (C.mulVec v.1 + A.mulVec v.2) = v.2
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.retraction_mul,
          h.retraction_mul_section, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]))
  exact ⟨(b.prod b').map e, fun j => by simp [e], fun j => by simp [e]⟩

/-- A basis of the middle term of a split exact sequence whose second part spans the submodule gives
bases of the two ends. -/
theorem exists_basis_ends {J J' : Type*} (c : Module.Basis (J ⊕ J') R (n → R))
    (hc : LinearMap.range A.mulVecLin = Submodule.span R (Set.range (c ∘ .inr))) :
    ∃ (b : Module.Basis J R (t → R)) (b' : Module.Basis J' R (w → R)),
      (∀ j, b j = B.mulVec (c (.inl j))) ∧ ∀ j, A.mulVec (b' j) = c (.inr j) := by
  have hk := h.ker_eq_range.trans hc
  have hr : A.mulVecLin ∘ L.mulVecLin ∘ c ∘ .inr = c ∘ .inr := by
    ext j : 1
    have hj : c (.inr j) ∈ LinearMap.ker B.mulVecLin :=
      hk.symm ▸ Submodule.subset_span (Set.mem_range_self j)
    have hj : B.mulVec (c (.inr j)) = 0 := hj
    have := h.add_mulVec (c (.inr j))
    rwa [hj, Matrix.mulVec_zero, add_zero] at this
  obtain ⟨h₁, h₂, h₃⟩ := linearIndependent_sum.1 c.linearIndependent
  refine ⟨.mk (v := B.mulVecLin ∘ c ∘ .inl) (h₁.map (hk ▸ h₃)) (top_le_iff.2 ?_),
    .mk (v := L.mulVecLin ∘ c ∘ .inr) (.of_comp A.mulVecLin (by rw [hr]; exact h₂))
      (top_le_iff.2 ?_), fun j => by simp, fun j => by simpa using congrFun hr j⟩
  · have := congrArg (Submodule.map B.mulVecLin) c.span_eq
    rwa [show Set.range c = _ from (congrArg Set.range (Sum.elim_comp_inl_inr c).symm).trans
      (Set.Sum.elim_range _ _), Submodule.span_union, ← hk, Submodule.map_sup, Submodule.map_span,
      ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.2 h.surjective,
      LinearMap.le_ker_iff_map.1 le_rfl, sup_bot_eq] at this
  · refine Submodule.map_injective_of_injective h.injective ?_
    rw [Submodule.map_span, ← Set.range_comp, hr, Submodule.map_top, hc]

end IsSplitting

end Matrices

variable {S S' : Scheme.{u}}

/-- The matrices `A` and `B` of functions on a scheme are the maps of a complex of trivial vector
bundles that is a short exact sequence at every point. -/
structure IsExactPair {t w n : Type*} [Fintype w] [Fintype n] (A : Matrix n w Γ(S, ⊤))
    (B : Matrix t n Γ(S, ⊤)) : Prop where
  mul_eq_zero : B * A = 0
  injective (s : S) : Function.Injective (A.map (S.evaluation ⊤ s trivial)).mulVec
  surjective (s : S) : Function.Surjective (B.map (S.evaluation ⊤ s trivial)).mulVec
  ker_le_range (s : S) : LinearMap.ker (B.map (S.evaluation ⊤ s trivial)).mulVecLin ≤
    LinearMap.range (A.map (S.evaluation ⊤ s trivial)).mulVecLin

/-- The map on vectors of germs at a point that is given by a matrix of functions. -/
noncomputable abbrev germMap {p q : Type*} [Fintype q] (A : Matrix p q Γ(S, ⊤)) (s : S) :
    (q → S.presheaf.stalk s) →ₗ[S.presheaf.stalk s] (p → S.presheaf.stalk s) :=
  (A.map (S.presheaf.germ ⊤ s trivial)).mulVecLin

section

variable {p q : Type*} [Fintype q] {U : S.Opens} (s : S) (hs : s ∈ U)

/-- Germs of a matrix times a vector are computed in the stalk. -/
theorem germ_comp_mulVec (M : Matrix p q Γ(S, U)) (v : q → Γ(S, U)) :
    S.presheaf.germ U s hs ∘ M.mulVec v =
      (M.map (S.presheaf.germ U s hs)).mulVec (S.presheaf.germ U s hs ∘ v) :=
  funext fun i => RingHom.map_mulVec (S.presheaf.germ U s hs).hom M v i

/-- The same for the restriction to an open set of a matrix of global functions. -/
theorem germ_comp_restrictMatrix_mulVec (M : Matrix p q Γ(S, ⊤)) (v : q → Γ(S, U)) :
    S.presheaf.germ U s hs ∘ (restrictMatrix M U).mulVec v =
      germMap M s (S.presheaf.germ U s hs ∘ v) := by
  rw [germ_comp_mulVec, restrictMatrix_germ]
  rfl

end

/-- The map of stalks that belongs to a product of matrices is the composite. -/
theorem germMap_mul {p q r : Type*} [Fintype q] [Fintype r] (M : Matrix p q Γ(S, ⊤))
    (N : Matrix q r Γ(S, ⊤)) (s : S) (v : r → S.presheaf.stalk s) :
    germMap (M * N) s v = germMap M s (germMap N s v) := by
  change ((M * N).map (S.presheaf.germ ⊤ s trivial).hom).mulVec v = _
  rw [Matrix.map_mul]
  exact (Matrix.mulVec_mulVec _ _ _).symm

/-- The maps of stalks that belong to a matrix are compatible with pullback. -/
theorem germMap_stalkMap {p q : Type*} [Fintype q] (M : Matrix p q Γ(S, ⊤)) (f : S' ⟶ S) (s : S')
    (v : q → S.presheaf.stalk (f s)) :
    germMap (M.map f.appTop) s (f.stalkMap s ∘ v) = f.stalkMap s ∘ germMap M (f s) v := by
  have h : (M.map f.appTop).map (S'.presheaf.germ ⊤ s trivial) =
      (M.map (S.presheaf.germ ⊤ (f s) trivial)).map (f.stalkMap s) :=
    Matrix.ext fun a b => (Scheme.Hom.germ_stalkMap_apply f ⊤ s trivial (M a b)).symm
  change ((M.map f.appTop).map _).mulVec _ = _
  rw [h]
  exact funext fun i => (RingHom.map_mulVec (f.stalkMap s).hom _ v i).symm

namespace IsExactPair

variable {t w n : Type*} [Fintype t] [Fintype w] [Fintype n] [DecidableEq t] [DecidableEq w]
  [DecidableEq n] {A : Matrix n w Γ(S, ⊤)} {B : Matrix t n Γ(S, ⊤)} (h : IsExactPair A B)
  (hn : Fintype.card n = Fintype.card t + Fintype.card w) (s : S)
include h hn

/-- An exact sequence of trivial bundles splits near every point. -/
theorem exists_opens_isSplitting : ∃ U : S.Opens, s ∈ U ∧ ∀ V ≤ U,
    ∃ (L : Matrix w n Γ(S, V)) (C : Matrix n t Γ(S, V)),
      IsSplitting (restrictMatrix A V) (restrictMatrix B V) L C := by
  obtain ⟨U, hU, L, hL⟩ := exists_opens_left_inverse A s (h.injective s)
  obtain ⟨U', hU', C, hC⟩ := exists_opens_right_inverse B s (h.surjective s)
  refine ⟨U ⊓ U', ⟨hU, hU'⟩, fun V hV => ?_⟩
  have h₁ := congrArg (fun M : Matrix _ _ _ =>
    M.map (S.presheaf.map (homOfLE (hV.trans inf_le_left)).op)) hL
  have h₂ := congrArg (fun M : Matrix _ _ _ =>
    M.map (S.presheaf.map (homOfLE (hV.trans inf_le_right)).op)) hC
  have h₀ := congrArg (fun M : Matrix _ _ _ => restrictMatrix M V) h.mul_eq_zero
  rw [Matrix.map_mul, restrictMatrix_map, Matrix.map_one _ (map_zero _) (map_one _)] at h₁ h₂
  rw [restrictMatrix, Matrix.map_mul, restrictMatrix, Matrix.map_zero _ (map_zero _)] at h₀
  obtain ⟨L', hL'⟩ := exists_isSplitting hn h₀ h₁ h₂
  exact ⟨L', _, hL'⟩

/-- An exact sequence of trivial bundles splits on the stalks. -/
theorem exists_isSplitting : ∃ L C, IsSplitting (A.map (S.presheaf.germ ⊤ s trivial))
    (B.map (S.presheaf.germ ⊤ s trivial)) L C := by
  obtain ⟨U, hU, h⟩ := h.exists_opens_isSplitting hn s
  obtain ⟨L, C, h⟩ := h U le_rfl
  rw [← restrictMatrix_germ A s hU, ← restrictMatrix_germ B s hU]
  exact ⟨_, _, h.map (S.presheaf.germ _ s hU).hom⟩

end IsExactPair

/-- At every vertex a sequence of representations is a short exact sequence of free modules. -/
theorem RepSequence.isExactPair {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k]
    {t w : I → ℕ} (q : RepSequence out inn k t w S) (i : I) : IsExactPair (q.inc i) (q.proj i) := by
  refine ⟨q.proj_mul_inc i, q.injective i, q.surjective i, fun s => ?_⟩
  have h := LinearMap.finrank_range_add_finrank_ker
    ((q.proj i).map (S.evaluation ⊤ s trivial)).mulVecLin
  rw [LinearMap.range_eq_top.2 (q.surjective i s), finrank_top] at h
  refine (Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_ker_iff.2 ?_) ?_).ge
  · rw [← Matrix.mulVecLin_mul, ← Matrix.map_mul, q.proj_mul_inc,
      Matrix.map_zero _ (map_zero _), Matrix.mulVecLin_zero]
  · rw [LinearMap.finrank_range_of_inj (q.injective i s)]
    simpa using h.symm

end ComparisonTheorems.GeometricCanonicalBasis
