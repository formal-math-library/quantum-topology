import Canon.Lemmas.FreeFermion.RealBundlePhases

/-!
# Isomorphisms of the bundles of symmetric fields

The isomorphisms of the Real bundles of two symmetric fields of projections are the isomorphisms of
the fields, which are pairs of families of matrices.

## Main results

* `FreeFermion.RealPhases.exists_iso_of_isomorphic`: isomorphic bundles come from isomorphic fields.
-/

namespace FreeFermion.RealPhases

open Matrix Bundle KTheory

variable {X : RealSpace} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {R : Rep (timeSymm 1) n} {S : Rep (timeSymm 1) m} {P : X.carrier → Matrix n n ℂ}
  {Q : X.carrier → Matrix m m ℂ}

/-- A homomorphism of the bundles of two fields is a continuous symmetric family of matrices. -/
theorem exists_matrix_of_hom (h : ProjField R (act X) P) (h' : ProjField S (act X) Q)
    {f : ∀ x, (fieldBundle h).bundle.E x →ₗ[ℂ] (fieldBundle h').bundle.E x}
    (hf : Continuous fun p : TotalSpace ℂ (fieldBundle h).bundle.E =>
      (⟨p.proj, f p.proj p.snd⟩ : TotalSpace ℂ (fieldBundle h').bundle.E))
    (hc : ∀ {x y : X.carrier} (e : y = X.conj x) v,
      f y ((fieldBundle h).conjMap e v) = (fieldBundle h').conjMap e (f x v)) :
    ∃ a : X.carrier → Matrix m n ℂ, Continuous a ∧
      (∀ x v, a x *ᵥ v = (f x ⟨P x *ᵥ v, v, rfl⟩).1) ∧
      ∀ i x, S.U i * cj ((timeSymm 1).anti i) (a x) = a (act X i x) * R.U i := by
  let a (x : X.carrier) : Matrix m n ℂ := LinearMap.toMatrix'
    ((Submodule.subtype _).comp ((f x).comp (P x).mulVecLin.rangeRestrict))
  have ha x v : a x *ᵥ v = (f x ⟨P x *ᵥ v, v, rfl⟩).1 := by
    rw [← toLin'_apply, toLin'_toMatrix']
    rfl
  refine ⟨a, continuous_matrix fun i j => ?_, ha, fun i x => ?_⟩
  · have hs : Continuous fun x => (⟨x, P x *ᵥ Pi.single j 1, Pi.single j 1, rfl⟩ :
        TotalSpace ℂ (fieldBundle h).bundle.E) :=
      (rangeBundle_isInducing (hc := h.continuous) (hP := h.idem)).continuous_iff.2
        (continuous_id.prodMk (h.continuous.matrix_mulVec continuous_const))
    refine ((continuous_apply i).comp (continuous_snd.comp ((rangeBundle_isInducing
      (hc := h'.continuous) (hP := h'.idem)).continuous.comp (hf.comp hs)))).congr fun x => ?_
    exact (congrFun (ha x (Pi.single j 1)) i).symm.trans (by simp)
  · refine toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := star_involutive.surjective v
    have hs {k l : Type} [Fintype l] (A : Matrix k l ℂ) (w : l → ℂ) :
        cj true A *ᵥ star w = star (A *ᵥ w) := by
      simpa [cjVec] using cj_mulVec true A w
    have hP : P (X.conj x) *ᵥ (R.U () *ᵥ star w) = R.U () *ᵥ star (P x *ᵥ w) := by
      have he : R.U () * cj true (P x) = P (X.conj x) * R.U () := h.equiv () x
      rw [mulVec_mulVec, ← he, ← mulVec_mulVec, hs]
    simp only [toLin'_apply, ← mulVec_mulVec]
    change S.U () *ᵥ (cj true (a x) *ᵥ star w) = a (X.conj x) *ᵥ (R.U () *ᵥ star w)
    rw [hs, ha, ha]
    refine (congrArg Subtype.val (hc (x := x) rfl ⟨P x *ᵥ w, w, rfl⟩)).symm.trans ?_
    congr 2
    exact Subtype.ext hP.symm

omit [DecidableEq m] in
/-- The matrices of an equivalence of the ranges of two idempotents and of its inverse. -/
theorem mul_eq_of_rangeEquiv {p : Matrix n n ℂ} {q : Matrix m m ℂ} (hp : p * p = p) (hq : q * q = q)
    {e : LinearMap.range p.mulVecLin ≃ₗ[ℂ] LinearMap.range q.mulVecLin} {a : Matrix m n ℂ}
    {b : Matrix n m ℂ} (ha : ∀ v, a *ᵥ v = (e ⟨p *ᵥ v, v, rfl⟩).1)
    (hb : ∀ v, b *ᵥ v = (e.symm ⟨q *ᵥ v, v, rfl⟩).1) :
    (q * a = a ∧ a * p = a) ∧ b * a = p := by
  have hqa v : q *ᵥ (a *ᵥ v) = a *ᵥ v := by
    rw [ha]
    exact (mem_range_mulVecLin_iff hq).1 (e _).2
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> refine toLin'.injective (LinearMap.ext fun v => ?_) <;>
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec]
  · exact hqa v
  · rw [ha, ha]
    congr 2
    exact Subtype.ext ((mulVec_mulVec v p p).trans (by rw [hp]))
  · rw [hb]
    exact congrArg Subtype.val ((LinearEquiv.symm_apply_eq e).2
      (Subtype.ext ((hqa v).trans (ha v))) : e.symm _ = ⟨p *ᵥ v, v, rfl⟩)

/-- **Isomorphic bundles come from isomorphic fields.** -/
theorem exists_iso_of_isomorphic (h : ProjField R (act X) P) (h' : ProjField S (act X) Q)
    (hi : (fieldBundle h).Isomorphic (fieldBundle h')) :
    ∃ a b, ProjField.Iso R S (act X) P Q a b := by
  obtain ⟨g, hg, hg', hgc⟩ := hi
  obtain ⟨a, ha, hav, hae⟩ := exists_matrix_of_hom h h' (f := fun x => (g x).toLinearMap) hg hgc
  obtain ⟨b, hb, hbv, hbe⟩ := exists_matrix_of_hom h' h (f := fun x => (g x).symm.toLinearMap) hg'
    fun {x y} e v => (g y).symm_apply_eq.2 (by
      rw [hgc e]
      exact congrArg _ ((g x).apply_symm_apply v).symm)
  have hab x := mul_eq_of_rangeEquiv (h.idem x) (h'.idem x) (e := g x) (hav x) (hbv x)
  have hba x := mul_eq_of_rangeEquiv (h'.idem x) (h.idem x) (e := (g x).symm) (hbv x) (hav x)
  exact ⟨a, b, ha, hb, fun x => (hab x).1, fun x => (hba x).1, fun x => (hab x).2,
    fun x => (hba x).2, hae, hbe⟩

end FreeFermion.RealPhases
