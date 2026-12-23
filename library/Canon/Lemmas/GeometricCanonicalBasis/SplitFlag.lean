import Canon.Lemmas.GeometricCanonicalBasis.FlagMorphisms
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Idempotents

/-!
# Flags from decompositions

A decomposition of the trivial bundle of rank `n` into subbundles is a family of orthogonal
idempotent matrices with sum one. Adding up the summands from a number on we get a partial flag.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Span

variable {R : Type*} [CommRing R] {m n : ℕ} {μ : Fin m → ℕ} {G : Fin m → Matrix (Fin n) (Fin n) R}

/-- Ring homomorphisms take orthogonal idempotent matrices to such matrices. -/
theorem OrthogonalIdempotents.matrixMap {S : Type*} [CommRing S] {ι : Type*}
    {G : ι → Matrix (Fin n) (Fin n) R} (hG : OrthogonalIdempotents G) (φ : R →+* S) :
    OrthogonalIdempotents fun i => (G i).map φ :=
  OrthogonalIdempotents.map (RingHom.mapMatrix (m := Fin n) φ) hG

/-- The span of the columns of the matrices `G s` with `r ≤ s`. -/
def summandStep (G : Fin m → Matrix (Fin n) (Fin n) R) (r : ℕ) : Submodule R (Fin n → R) :=
  Submodule.span R ((fun p : Fin m × Fin n => (G p.1).col p.2) '' {p | r ≤ p.1.1})

/-- In a basis that consists of columns of the single matrices, a step of the flag is the span of a
part of the basis. -/
theorem summandStep_eq (hG : OrthogonalIdempotents G)
    (b : Module.Basis (Σ r : Fin m, Fin (μ r)) R (Fin n → R))
    (hb : ∀ j, (G j.1).mulVec (b j) = b j) (r : ℕ) :
    summandStep G r = Submodule.span R (b '' {j | r ≤ j.1.1}) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨s, a⟩, hs, rfl⟩
    have h₁ : (G s).mulVec ((G s).col a) = (G s).col a := by
      conv_rhs => rw [← (hG.idem s).eq]
      rfl
    have h₂ (j : Σ r : Fin m, Fin (μ r)) : (G s).mulVec (b j) = if j.1 = s then b j else 0 := by
      split_ifs with h
      · rw [← h, hb]
      · rw [← hb, Matrix.mulVec_mulVec, hG.ortho (Ne.symm h), Matrix.zero_mulVec]
    have h₃ : (G s).col a = ∑ j, if j.1 = s then b.repr ((G s).col a) j • b j else 0 := by
      conv_lhs => rw [← h₁, ← b.sum_repr ((G s).col a), Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, h₂, smul_ite, smul_zero]
    simp only [SetLike.mem_coe]
    rw [h₃]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs with h
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by subst h; exact hs, rfl⟩)
    · exact zero_mem _
  · rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe]
    rw [← hb, ← (Pi.basisFun R (Fin n)).sum_repr (b j), Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [Matrix.mulVec_smul, Pi.basisFun_apply, Matrix.mulVec_single_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j.1, a), hj, rfl⟩)

end Span

section Scheme

variable {T T' : Scheme.{u}} {m n : ℕ} {μ : Fin m → ℕ}

/-- Vectors of functions that are independent at a point form a basis near this point. -/
theorem exists_basis_of_linearIndependent {J : Type*} [Fintype J] {U : T.Opens} {t : T}
    (ht : t ∈ U) (hJ : Fintype.card J = n) (b : J → Fin n → Γ(T, U))
    (hb : LinearIndependent (T.residueField t) fun j => T.evaluation U t ht ∘ b j) :
    ∃ (V : T.Opens) (_ : t ∈ V) (hV : V ≤ U) (b' : Module.Basis J Γ(T, V) (Fin n → Γ(T, V))),
      ∀ j, b' j = T.presheaf.map (homOfLE hV).op ∘ b j := by
  classical
  let e : Fin n ≃ J := (Fintype.equivFinOfCardEq hJ).symm
  let B : Matrix (Fin n) (Fin n) Γ(T, U) := .of fun i a => b (e i) a
  have hB : IsUnit (B.map (T.evaluation U t ht)) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 (hb.comp e e.injective)
  have hV : T.basicOpen B.det ≤ U := T.basicOpen_le _
  let φ : Γ(T, U) →+* Γ(T, T.basicOpen B.det) := (T.presheaf.map (homOfLE hV).op).hom
  have hφ : IsUnit (B.map φ).transpose := by
    rw [Matrix.isUnit_transpose, Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact RingedSpace.isUnit_res_basicOpen T.toRingedSpace B.det
  have hφ' := (Matrix.isUnit_iff_isUnit_det _).1 hφ
  refine ⟨T.basicOpen B.det, ?_, hV, (Module.Basis.ofEquivFun (Matrix.toLin'OfInv
    (Matrix.mul_nonsing_inv _ hφ') (Matrix.nonsing_inv_mul _ hφ'))).reindex e, fun j => ?_⟩
  · rw [← T.evaluation_ne_zero_iff_mem_basicOpen t ht, RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hB).ne_zero
  · rw [Module.Basis.reindex_apply, Module.Basis.coe_ofEquivFun]
    ext a
    simp [Matrix.toLin'OfInv, B, φ]

/-- Finitely many elements of the residue field at a point are values of functions near it. -/
theorem exists_evaluation_eq {ι : Type*} [Finite ι] (t : T) (f : ι → T.residueField t) :
    ∃ (U : T.Opens) (ht : t ∈ U) (g : ι → Γ(T, U)), ∀ i, T.evaluation U t ht (g i) = f i := by
  have (i : ι) : ∃ (U : T.Opens) (ht : t ∈ U) (g : Γ(T, U)), T.evaluation U t ht g = f i := by
    obtain ⟨x, hx⟩ := T.residue_surjective t (f i)
    obtain ⟨U, ht, g, rfl⟩ := T.presheaf.exists_germ_eq x
    exact ⟨U, ht, g, hx⟩
  choose U hU g hg using this
  have := Fintype.ofFinite ι
  have hle (i : ι) : Finset.univ.inf U ≤ U i := Finset.inf_le (Finset.mem_univ i)
  refine ⟨Finset.univ.inf U, ?_, fun i => T.presheaf.map (homOfLE (hle i)).op (g i), fun i => ?_⟩
  · rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf, Finset.inf_set_eq_iInter]
    exact Set.mem_iInter₂.2 fun i _ => hU i
  · rw [← hg]
    exact congrArg (T.residue t) (TopCat.Presheaf.germ_res_apply T.presheaf _ t _ (g i))

variable {G : Fin m → Matrix (Fin n) (Fin n) Γ(T, ⊤)}

/-- Complete orthogonal idempotent matrices of constant ranks have, locally, a basis of columns of
the single matrices. -/
theorem exists_basis_of_orthogonalIdempotents (hG : OrthogonalIdempotents G)
    (hμ : ∀ t r, ((G r).map (T.evaluation ⊤ t trivial)).rank = μ r) (hn : ∑ r, μ r = n) (t : T) :
    ∃ (V : T.Opens) (_ : t ∈ V)
      (b : Module.Basis (Σ r : Fin m, Fin (μ r)) Γ(T, V) (Fin n → Γ(T, V))),
      ∀ j, ((G j.1).map (T.presheaf.map (homOfLE le_top).op)).mulVec (b j) = b j := by
  let E (r : Fin m) := (G r).map (T.evaluation ⊤ t trivial)
  have hE : OrthogonalIdempotents E :=
    OrthogonalIdempotents.matrixMap hG (T.evaluation ⊤ t trivial).hom
  let w (r : Fin m) : Module.Basis (Fin (μ r)) (T.residueField t)
      (LinearMap.range (E r).mulVecLin) := Module.finBasisOfFinrankEq _ _ (hμ t r)
  have hw (r : Fin m) (i : Fin (μ r)) : (E r).mulVec (w r i) = w r i := by
    obtain ⟨v, hv⟩ := (w r i).2
    rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (hE.idem r).eq]
  have hli : LinearIndependent (T.residueField t)
      fun j : Σ r : Fin m, Fin (μ r) => (w j.1 j.2 : Fin n → T.residueField t) := by
    rw [Fintype.linearIndependent_iff]
    rintro c hc ⟨r, i⟩
    have h := congrArg (E r).mulVec hc
    rw [Matrix.mulVec_zero, Matrix.mulVec_sum, Fintype.sum_sigma, Finset.sum_eq_single r] at h
    · simp only [Matrix.mulVec_smul, hw] at h
      have := Fintype.linearIndependent_iff.1 ((w r).linearIndependent.map' (Submodule.subtype _)
        (Submodule.ker_subtype _)) (fun i => c ⟨r, i⟩) h
      exact this i
    · intro q _ hq
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.mulVec_smul, ← hw, Matrix.mulVec_mulVec, hE.ortho hq.symm, Matrix.zero_mulVec,
        smul_zero]
    · exact fun h => absurd (Finset.mem_univ r) h
  obtain ⟨U, hU, g, hg⟩ := exists_evaluation_eq t
    fun p : (Σ r : Fin m, Fin (μ r)) × Fin n => (w p.1.1 p.1.2 : Fin n → T.residueField t) p.2
  obtain ⟨V, hV, hVU, b, hb⟩ := exists_basis_of_linearIndependent hU (by simp [hn])
    (fun j => ((G j.1).map (T.presheaf.map (homOfLE le_top).op)).mulVec fun a => g (j, a)) (by
      convert hli using 2 with j
      rw [← hw]
      refine (funext (RingHom.map_mulVec (T.evaluation U t hU).hom _ _)).trans ?_
      congr 1
      · ext a c
        exact congrArg (T.residue t) (TopCat.Presheaf.germ_res_apply T.presheaf _ t _ _)
      · exact funext fun a => hg (j, a))
  have h (j : Σ r : Fin m, Fin (μ r)) :
      b j = ((G j.1).map (T.presheaf.map (homOfLE le_top).op).hom).mulVec
        fun a => T.presheaf.map (homOfLE hVU).op (g (j, a)) := by
    rw [hb]
    refine (funext (RingHom.map_mulVec (T.presheaf.map (homOfLE hVU).op).hom _ _)).trans ?_
    congr 1
    ext a c
    exact (ConcreteCategory.congr_hom (T.presheaf.map_comp _ _) _).symm
  refine ⟨V, hV, b, fun j => ?_⟩
  rw [h]
  exact (Matrix.mulVec_mulVec _ _ _).trans (congrArg (Matrix.mulVec · _)
    ((OrthogonalIdempotents.matrixMap hG _).idem j.1).eq)

/-- The partial flag whose steps are the sums of the summands from a number on, for a decomposition
of the trivial bundle of rank `n` into summands of the ranks `μ r`. -/
noncomputable def splitFlag (hG : OrthogonalIdempotents G)
    (hμ : ∀ t r, ((G r).map (T.evaluation ⊤ t trivial)).rank = μ r) (hn : ∑ r, μ r = n) :
    BundleFlag n μ T where
  sub t r := summandStep (fun s => (G s).map (T.presheaf.germ ⊤ t trivial)) r
  exists_basis t := by
    obtain ⟨V, hV, b, hb⟩ := exists_basis_of_orthogonalIdempotents hG hμ hn t
    refine ⟨V, hV, b, fun s hs r => ?_⟩
    obtain ⟨b', hb'⟩ := exists_basis_comp (T.presheaf.germ V s hs).hom b
    rw [summandStep_eq (OrthogonalIdempotents.matrixMap hG (T.presheaf.germ ⊤ s trivial).hom) b'
      fun j => ?_]
    · rw [show (b' : _ → _) = fun j => _ ∘ b j from funext hb']
    · conv_rhs => rw [hb', ← hb]
      rw [hb']
      refine Eq.trans ?_ (funext (RingHom.map_mulVec (T.presheaf.germ V s hs).hom _ _)).symm
      congr 1
      ext a c
      exact (TopCat.Presheaf.germ_res_apply T.presheaf _ s hs _).symm

end Scheme

end ComparisonTheorems.GeometricCanonicalBasis
