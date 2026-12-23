import Canon.Lemmas.KhovanovRozansky.Rasmussen.RouquierModelCube
import Canon.Lemmas.FurtherTheorems.TriplyGraded.DifferenceReduction
import Canon.Lemmas.Soergel.Rasmussen.Components

/-!
# The cube of the Rouquier complex over the differences

The model `diffModel ℚ m w` of the Rouquier complex of a braid word over the polynomials in the
differences of the variables is a quotient of the product, over the resolutions `ε` of the closed
braid, of copies of the polynomial ring on the marks: the quotient by the ideals of the
resolutions and by the sum of the marks of level `0`.

## Main results

* `FurtherTheorems.TriplyGraded.exists_diffCube`.
-/

open MvPolynomial Soergel Soergel.BimoduleComplex KhovanovRozansky KhovanovRozansky.Rasmussen

noncomputable section

namespace FurtherTheorems.TriplyGraded

section Graded

variable {k : Type} [Field k] {n : ℕ} {M : BimoduleComplex k n} {N : BimoduleComplex k (n - 1)}
  {π : M.carrier →ₗ[k] N.carrier}

/-- A reduction commutes with the projections onto the bigraded parts. -/
theorem IsReduction.pieceProj (h : IsReduction k M N π) (a b : ℤ) (u : M.carrier) :
    π (M.pieceProj a b u) = N.pieceProj a b (π u) := by
  have key : π ∘ₗ M.pieceProj a b = N.pieceProj a b ∘ₗ π := by
    refine Internal.ext_of_isInternal (fun x : ℤ × ℤ => M.piece x.1 x.2) M.isInternal ?_
    rintro ⟨a', b'⟩ v hv
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hab : (a, b) = (a', b')
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      subst h1 h2
      rw [M.pieceProj_of_mem hv, N.pieceProj_of_mem (h.mem _ _ _ hv)]
    · rw [M.pieceProj_of_mem_ne hab hv, N.pieceProj_of_mem_ne hab (h.mem _ _ _ hv), map_zero]
  exact LinearMap.congr_fun key u

/-- Every element of a bigraded part is the image of an element of the part of the same degrees. -/
theorem IsReduction.exists_mem_piece (h : IsReduction k M N π) {a b : ℤ} {v : N.carrier}
    (hv : v ∈ N.piece a b) : ∃ u ∈ M.piece a b, π u = v := by
  obtain ⟨u, rfl⟩ := h.surjective v
  exact ⟨M.pieceProj a b u, M.pieceProj_mem a b u, by rw [h.pieceProj, N.pieceProj_of_mem hv]⟩

end Graded

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- A family of polynomials, one for every resolution of the closed braid of `w`, has internal
degree `a` and homological degree `b` when it vanishes at the resolutions of another homological
degree and its members have the degree that the internal degree prescribes. -/
def IsCubeHomogeneous (a b : ℤ) (p : (Fin w.length → Bool) → MvPolynomial (Mark w) ℚ) : Prop :=
  ∀ ε, (cubeDegree w ε + writhe w ≠ b → p ε = 0) ∧
    MatrixFactorization.HasDegree (p ε) (a + writhe w + 2 * ((Finset.univ.filter
      fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ))

/-- The differential of the cube of resolutions on the families of polynomials. -/
def resolutionDiff (p : (Fin w.length → Bool) → MvPolynomial (Mark w) ℚ) (ε : Fin w.length → Bool) :
    MvPolynomial (Mark w) ℚ :=
  ∑ j : Fin w.length, if ε j = !(w.get j).2 then
    (-1) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card *
      ((if (w.get j).2 then 1 else chiFactor w X j) * p (Function.update ε j (w.get j).2))
  else 0

/-- The model of the Rouquier complex over the differences is a quotient of the cube of
polynomials on the marks. -/
theorem exists_diffCube (n : ℕ) :
    ∃ q : ((Fin w.length → Bool) → MvPolynomial (Mark w) ℚ) →ₗ[ℚ] (diffModel ℚ m w).carrier,
      (∀ s p, q (fun ε => X (outerMark w s) * p ε) =
        ∑ r, diffCoeff ℚ s r • (diffModel ℚ m w).xl r (q p)) ∧
      (∀ s p, q (fun ε => X (lastMark w s) * p ε) =
        ∑ r, diffCoeff ℚ s r • (diffModel ℚ m w).xr r (q p)) ∧
      (∀ p, (diffModel ℚ m w).d (q p) = q (resolutionDiff w p)) ∧
      (∀ p, q p = 0 ↔ ∀ ε, p ε ∈ innerIdeal n w ε ⊔ Ideal.span {∑ s, X (outerMark w s)}) ∧
      (∀ a b p, IsCubeHomogeneous w a b p → q p ∈ (diffModel ℚ m w).piece a b) ∧
      ∀ a b u, u ∈ (diffModel ℚ m w).piece a b → ∃ p, IsCubeHomogeneous w a b p ∧ q p = u := by
  obtain ⟨θ, hl, hr, hd, hp⟩ := exists_linearEquiv_rouquierModel n w
  obtain ⟨π, hπ⟩ := exists_isReduction_rouquierModel ℚ (n := m) w
  let Q : ((Fin w.length → Bool) → MvPolynomial (Mark w) ℚ) →ₗ[ℚ]
      (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε) :=
    LinearMap.pi fun ε => (Ideal.Quotient.mkₐ ℚ (innerIdeal n w ε)).toLinearMap ∘ₗ
      LinearMap.proj ε
  have hQ : ∀ p ε, Q p ε = Ideal.Quotient.mk (innerIdeal n w ε) (p ε) := fun p ε => rfl
  have hθQ : ∀ p ε, θ (θ.symm (Q p)) ε = Ideal.Quotient.mk (innerIdeal n w ε) (p ε) := fun p ε => by
    rw [LinearEquiv.apply_symm_apply, hQ]
  refine ⟨π ∘ₗ θ.symm.toLinearMap ∘ₗ Q, fun s p => ?_, fun s p => ?_, fun p => ?_, fun p => ?_,
    fun a b p hab => ?_, fun a b u hu => ?_⟩
  · have h : θ.symm (Q fun ε => X (outerMark w s) * p ε) =
        (rouquierModel ℚ m w).xl s (θ.symm (Q p)) := by
      refine θ.injective (funext fun ε => ?_)
      rw [hl, hθQ, hθQ]
      rfl
    exact (congrArg π h).trans (hπ.xl _ _)
  · have h : θ.symm (Q fun ε => X (lastMark w s) * p ε) =
        (rouquierModel ℚ m w).xr s (θ.symm (Q p)) := by
      refine θ.injective (funext fun ε => ?_)
      rw [hr, hθQ, hθQ]
      rfl
    exact (congrArg π h).trans (hπ.xr _ _)
  · have h : (rouquierModel ℚ m w).d (θ.symm (Q p)) = θ.symm (Q (resolutionDiff w p)) := by
      refine θ.injective (funext fun ε => ?_)
      rw [hd, hθQ, resolutionDiff, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : ε j = !(w.get j).2
      · rw [if_pos hj, if_pos hj, hθQ, edgeMap_mk]
        rfl
      · rw [if_neg hj, if_neg hj, map_zero]
    exact (hπ.d _).symm.trans (congrArg π h)
  · have hsum : ∀ r : (Fin w.length → Bool) → MvPolynomial (Mark w) ℚ, ∀ ε,
        θ (∑ s, (rouquierModel ℚ m w).xl s (θ.symm (Q r))) ε =
          Ideal.Quotient.mk (innerIdeal n w ε) ((∑ s, X (outerMark w s)) * r ε) := by
      intro r ε
      rw [map_sum, Finset.sum_apply, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hl, hθQ]
      rfl
    constructor
    · intro h ε
      obtain ⟨v, hv⟩ := hπ.ker _ h
      obtain ⟨r, hr⟩ : ∃ r, θ.symm (Q r) = v := by
        choose r hr using fun ε => Ideal.Quotient.mk_surjective (θ v ε)
        exact ⟨r, θ.injective (funext fun ε => by rw [hθQ, hr])⟩
      have h1 : θ (θ.symm (Q p)) ε = θ (∑ s, (rouquierModel ℚ m w).xl s v) ε :=
        congrFun (congrArg θ hv) ε
      rw [← hr, hsum, hθQ, Ideal.Quotient.eq] at h1
      rw [← sub_add_cancel (p ε) ((∑ s, X (outerMark w s)) * r ε)]
      exact add_mem (Ideal.mem_sup_left h1)
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
    · intro h
      have h1 : ∀ ε, ∃ r, p ε - (∑ s, X (outerMark w s)) * r ∈ innerIdeal n w ε := by
        intro ε
        obtain ⟨i, hi, c, hc, hic⟩ := Submodule.mem_sup.1 (h ε)
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hc
        exact ⟨r, by rwa [← hic, mul_comm r, add_sub_cancel_right]⟩
      choose r hr using h1
      have h2 : θ.symm (Q p) = ∑ s, (rouquierModel ℚ m w).xl s (θ.symm (Q r)) :=
        θ.injective (funext fun ε => by rw [hθQ, hsum, Ideal.Quotient.eq]; exact hr ε)
      exact (congrArg π h2).trans (hπ.sum_xl _)
  · refine hπ.mem _ _ _ ((hp a b _).2 fun ε => ⟨fun hb => ?_, p ε, (hab ε).2, hθQ p ε⟩)
    exact (hθQ p ε).trans (by rw [(hab ε).1 hb, map_zero])
  · obtain ⟨v, hv, rfl⟩ := hπ.exists_mem_piece hu
    have h1 := (hp a b v).1 hv
    have h2 : ∀ ε, ∃ r, ((cubeDegree w ε + writhe w ≠ b → r = 0) ∧
        MatrixFactorization.HasDegree r (a + writhe w + 2 * ((Finset.univ.filter
          fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ))) ∧
        θ v ε = Ideal.Quotient.mk (innerIdeal n w ε) r := by
      intro ε
      by_cases hb : cubeDegree w ε + writhe w = b
      · obtain ⟨r, hr, hr'⟩ := (h1 ε).2
        exact ⟨r, ⟨fun h => absurd hb h, hr⟩, hr'⟩
      · exact ⟨0, ⟨fun _ => rfl, isWeightedHomogeneous_zero ℚ _ _⟩, by rw [(h1 ε).1 hb, map_zero]⟩
    choose r hr hr' using h2
    refine ⟨r, hr, congrArg π (θ.injective (funext fun ε => ?_))⟩
    exact (hθQ r ε).trans (hr' ε).symm

end FurtherTheorems.TriplyGraded
