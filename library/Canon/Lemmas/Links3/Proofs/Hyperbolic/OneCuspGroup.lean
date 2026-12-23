/-
Groups with one cusp, normalised so that the cusp is at infinity and begins at height one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspDataConj
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspPeripheralPair
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Completion

/-!
# The normal form of a group with one cusp

A group of Poincaré extensions of matrices with one cusp at infinity, whose horoball above some
height is disjoint from its other translates, becomes a group whose horoball above height one is
disjoint from its other translates when hyperbolic 3-space is scaled.

## Main results

* `isOneCuspGroup_map_scaling`: the conjugate by the scaling has one cusp, at infinity, in the sense
  of `Canon.IsOneCuspGroup`.
-/

open Set Topology
open Canon Canon.UpperHalfSpace3
open scoped MatrixGroups

noncomputable section

namespace Published3.Links.DeformedVolume

/-- The scaling of hyperbolic space by a positive factor. -/
def scaling (c : ℝ) (hc : 0 < c) : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  toIsometryEquiv (dilationMatrix (Units.mk0 ((√c : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc).ne')))

/-- The scaling multiplies heights by its factor. -/
theorem height_scaling (c : ℝ) (hc : 0 < c) (p : UpperHalfSpace3) :
    (scaling c hc p).height = c * p.height := by
  rw [scaling, toIsometryEquiv_apply, dilationMatrix_smul_height, Units.val_mk0,
    Complex.normSq_ofReal, Real.mul_self_sqrt hc.le]

/-- The scaling multiplies horizontal coordinates by its factor. -/
theorem base_scaling (c : ℝ) (hc : 0 < c) (p : UpperHalfSpace3) :
    (scaling c hc p).base = c * p.base := by
  rw [scaling, toIsometryEquiv_apply, dilationMatrix_smul_base, Units.val_mk0,
    ← Complex.ofReal_pow, Real.sq_sqrt hc.le]

/-- The scaling turns a translation into the scaled translation. -/
theorem scaling_translationMatrix_smul (c : ℝ) (hc : 0 < c) (w : ℂ) (p : UpperHalfSpace3) :
    scaling c hc (translationMatrix w • p) = translationMatrix (c * w) • scaling c hc p := by
  refine UpperHalfSpace3.ext ?_ ?_
  · rw [base_scaling, translationMatrix_smul_base, translationMatrix_smul_base, base_scaling,
      mul_add]
  · rw [height_scaling, translationMatrix_smul_height, translationMatrix_smul_height,
      height_scaling]

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {h : ℝ} {m l : Γ} {s : ℂ}

/-- An element of a group with one cusp keeps all heights, or it sends points above the height of
the horoball below it. -/
theorem height_smul_eq_or_mul_le
    (hD : IsCuspData Γ (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => h) (fun _ => m) (fun _ => l)
      fun _ => s) (γ : Γ) (hγ : ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) :
    (∀ q : UpperHalfSpace3, (γ • q).height = q.height) ∨
      ∀ q : UpperHalfSpace3, (γ • q).height * q.height ≤ h ^ 2 := by
  obtain ⟨A, hA⟩ := hγ
  have hh : 0 < h := hD.height_pos ()
  have hγA : ∀ q : UpperHalfSpace3, (γ • q).height = q.height / q.heightFactor A := fun q => by
    rw [show γ • q = A • q from DFunLike.congr_fun hA.symm q]
    rfl
  -- two high points in an orbit differ by a translation
  have htrans : ∀ q : UpperHalfSpace3, h ≤ q.height → h ≤ (γ • q).height →
      ∀ q' : UpperHalfSpace3, (γ • q').height = q'.height := fun q hq hq' q' => by
    obtain ⟨-, a, b, rfl⟩ := hD.eq_of_height_le () () γ q (by simpa using hq) (by simpa using hq')
    have := hD.height_lattice_smul () a b q'
    simpa using this
  by_cases hc : A 1 0 = 0
  · left
    have hd : 0 < Complex.normSq (A 1 1) := by
      have := UpperHalfSpace3.heightFactor_pos (default : UpperHalfSpace3) A
      simpa [heightFactor, hc] using this
    set t := h * max 1 (Complex.normSq (A 1 1)) with ht
    have ht0 : 0 < t := by positivity
    refine htrans ⟨0, t, ht0⟩ ?_ ?_
    · exact le_mul_of_one_le_right hh.le (le_max_left _ _)
    · rw [hγA]
      simp only [heightFactor, hc, Complex.normSq_zero, zero_mul, zero_add, add_zero]
      rw [le_div_iff₀ hd]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le
  · right
    have hc0 : 0 < Complex.normSq (A 1 0) := Complex.normSq_pos.2 hc
    have hcx : ∀ t : ℝ, (ht : 0 < t) →
        (γ • (⟨-A 1 1 / A 1 0, t, ht⟩ : UpperHalfSpace3)).height =
          (Complex.normSq (A 1 0) * t)⁻¹ := fun t ht => by
      rw [hγA]
      simp only [heightFactor, mul_div_cancel₀ _ hc, neg_add_cancel, Complex.normSq_zero, zero_add]
      field_simp
    have hle : 1 ≤ Complex.normSq (A 1 0) * h ^ 2 := by
      by_contra! hlt
      have h1 := htrans ⟨-A 1 1 / A 1 0, h, hh⟩ le_rfl (by
        rw [hcx h hh, le_inv_comm₀ hh (by positivity)]
        rw [← one_div, le_div_iff₀ hh]
        nlinarith)
      have h2 := h1 ⟨-A 1 1 / A 1 0, h, hh⟩
      rw [hcx h hh] at h2
      have h3 : (Complex.normSq (A 1 0) * h)⁻¹ * (Complex.normSq (A 1 0) * h) = 1 :=
        inv_mul_cancel₀ (by positivity)
      rw [h2] at h3
      simp only at h3
      nlinarith
    intro q
    have hq := q.height_pos
    have hf := q.heightFactor_pos A
    rw [hγA, div_mul_eq_mul_div, div_le_iff₀ hf]
    have hn := Complex.normSq_nonneg (A 1 0 * q.base + A 1 1)
    rw [heightFactor]
    nlinarith [mul_nonneg hn (sq_nonneg h), mul_le_mul_of_nonneg_right hle (sq_nonneg q.height)]

/-- The conjugate of an element of a group by an isometry. -/
def conjElement (Q : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (γ : Γ) :
    Γ.map (MulAut.conj Q).toMonoidHom :=
  ⟨MulAut.conj Q γ.1, γ.1, γ.2, rfl⟩

/-- Every element of the conjugate group is a conjugate. -/
theorem conjElement_surjective (Q : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    Function.Surjective (conjElement (Γ := Γ) Q) := fun ⟨_, γ, hγ, hγ'⟩ =>
  ⟨⟨γ, hγ⟩, Subtype.ext hγ'⟩

/-- The conjugate of an element acts on the image of a point as the element on the point. -/
theorem conjElement_smul (Q : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (γ : Γ) (p : UpperHalfSpace3) :
    conjElement Q γ • Q p = Q (γ • p) := by
  show (Q * γ.1 * Q⁻¹) (Q p) = Q (γ.1 p)
  simp [IsometryEquiv.mul_apply]

variable (hD : IsCuspData Γ (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => h) (fun _ => m)
  (fun _ => l) fun _ => s)

include hD

/-- An element that keeps a point high is, after the scaling, a translation by an element of the
lattice. -/
theorem exists_conjElement_smul_eq {γ : Γ} {q : UpperHalfSpace3} (hq : h ≤ q.height)
    (hq' : h ≤ (γ • q).height) (c : ℝ) (hc : 0 < c) : ∃ a b : ℤ, ∀ p : UpperHalfSpace3,
      conjElement (scaling c hc) γ • p = translationMatrix (c * (b * s + a * 1)) • p := by
  obtain ⟨-, a, b, hab⟩ := hD.eq_of_height_le () () γ q (by simpa using hq) (by simpa using hq')
  refine ⟨a, b, fun p => ?_⟩
  obtain ⟨q, rfl⟩ := (scaling c hc).surjective p
  have h1 := hD.lattice_smul () a b q
  simp only [inv_one, one_smul] at h1
  rw [conjElement_smul, hab, h1, scaling_translationMatrix_smul]

/-- **The normal form of a group with one cusp**: scaled so that the horoball of the cusp begins at
height one, it has one cusp, at infinity. -/
theorem isOneCuspGroup_map_scaling (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) :
    IsOneCuspGroup
      (Γ.map (MulAut.conj (scaling h⁻¹ (inv_pos.2 (hD.height_pos ())))).toMonoidHom) := by
  have hh : 0 < h := hD.height_pos ()
  set Q := scaling h⁻¹ (inv_pos.2 hh) with hQ
  have hheight : ∀ p, (Q p).height = h⁻¹ * p.height := height_scaling _ _
  have hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨hD.properlyDiscontinuous, hD.eq_one_of_smul_eq, ⟨Homeomorph.refl _⟩⟩
  refine ⟨(hΓ.map_conj Q).1, fun γ' p hp hp' => ?_, fun γ' p => ?_, fun H => ?_⟩
  · obtain ⟨γ, rfl⟩ := conjElement_surjective Q γ'
    obtain ⟨q, rfl⟩ := Q.surjective p
    rw [conjElement_smul] at hp'
    rw [hheight, lt_inv_mul_iff₀ hh, mul_one] at hp hp'
    obtain ⟨a, b, hab⟩ := exists_conjElement_smul_eq hD hp.le hp'.le h⁻¹ (inv_pos.2 hh)
    exact ⟨_, hab⟩
  · obtain ⟨γ, rfl⟩ := conjElement_surjective Q γ'
    obtain ⟨q, rfl⟩ := Q.surjective p
    rw [conjElement_smul, hheight, hheight]
    rcases height_smul_eq_or_mul_le hD γ (hlift _) with h1 | h1
    · rw [h1]
      exact le_max_left _ _
    · refine le_max_of_le_right ?_
      rw [mul_inv, inv_inv, inv_mul_le_iff₀ hh, ← mul_assoc, ← sq, ← div_eq_mul_inv,
        le_div_iff₀ q.height_pos]
      exact h1 q
  · obtain ⟨K, hK, hcov⟩ :=
      DeformedEnd.IsDevelopedEnds.exists_isCompact_cover (H := fun _ => H * h) hD
    refine ⟨Q '' K, hK.image Q.continuous, fun p => ?_⟩
    obtain ⟨q, rfl⟩ := Q.surjective p
    obtain ⟨δ, hδ⟩ := hcov q
    refine ⟨conjElement Q δ, ?_⟩
    rw [conjElement_smul, hheight]
    refine hδ.imp (fun h1 => mem_image_of_mem Q h1) fun ⟨_, h1⟩ => ?_
    rw [lt_inv_mul_iff₀ hh]
    simp only [DeformedEnd.endLevel, inv_one, one_smul] at h1
    have h2 := le_max_left h (H * h)
    have h3 := le_max_right h (H * h)
    nlinarith

end Published3.Links.DeformedVolume
