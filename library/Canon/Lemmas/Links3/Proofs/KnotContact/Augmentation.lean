import Canon.Lemmas.KnotContact.AddStrand
import Canon.Lemmas.KnotContact.AugmentationSet
import Canon.Published3.KnotContact.Augmentation

/-!
# Augmentations of a twist and of the knot DGA

The proofs on augmentations work with characters of the cord algebra that satisfy three equations.
This file links them, and the matrices that they use, to the official notions.

## Main results

* `Published3.Links.KnotAugmentation.augments_iff_isAugmentation`: a character of the cord algebra
  augments a twist exactly when the map of algebras that extends it by `0` is an augmentation of the
  differential algebra of the twist.
* `Published3.Links.KnotAugmentation.augmentable_iff_hasAugmentation`: a twist is augmentable
  exactly when its differential algebra has an augmentation.
* `Published3.Links.KnotAugmentation.mA_augWeight` and
  `Published3.Links.KnotAugmentation.mH_augWeight`: the two matrices of the weight `augWeight` are
  `A` and `Â`.
* `Published3.Links.KnotAugmentation.cordEmb_eq_cordInclusion`: the two inclusions of cords agree.
* `Published3.Links.KnotAugmentation.diagonal_longitudeScale`: the scaling of the strands by the
  longitude is the diagonal matrix `Λ`.
-/

namespace Published3.Links.KnotAugmentation

open NgDGA _root_.KnotContact Published3.KnotContact

variable {R : Type*} [CommRing R]

section Semifree

variable {X : Type*} {deg : X → ℕ} {ε : FreeAlgebra R X →ₐ[R] R}

/-- A map of algebras that vanishes on the generators of nonzero degree vanishes in all nonzero
degrees. -/
theorem map_of_mem_homog (h : ∀ x, deg x ≠ 0 → ε (FreeAlgebra.ι R x) = 0) {k : ℕ} (hk : k ≠ 0)
    {p : FreeAlgebra R X} (hp : p ∈ homog R deg k) : ε p = 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, rfl, rfl⟩ := hp
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ l, deg x ≠ 0 := by
      simpa [List.sum_eq_zero_iff] using hk
    rw [map_list_prod]
    exact List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_map_of_mem hx, h x hx0⟩)
  | zero => exact map_zero ε
  | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
  | smul r p _ hp => rw [map_smul, hp, smul_zero]

/-- For a free algebra on graded generators both conditions of an augmentation may be tested on the
generators. -/
theorem isAugmentation_signedDer_iff {d : X → FreeAlgebra R X} :
    IsAugmentation (homog R deg) (signedDer deg d) ε ↔
      (∀ x, deg x ≠ 0 → ε (FreeAlgebra.ι R x) = 0) ∧ ∀ x, ε (d x) = 0 := by
  refine ⟨fun h => ⟨fun x hx => h.map_of_ne_zero _ hx _ (ι_mem_homog deg x), fun x => ?_⟩,
    fun h => ⟨fun k hk p hp => map_of_mem_homog h.1 hk hp, fun p => ?_⟩⟩
  · simpa using h.map_differential (FreeAlgebra.ι R x)
  · induction p using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 x => simp [h.2]
    | mul p q hp hq => simp [signedDer_mul, hp, hq]
    | add p q hp hq => simp [hp, hq]

end Semifree

section Twist

variable {ι : Type*}

/-- The map of algebras on all generators of a twist that extends a character of the cord algebra by
`0`. -/
noncomputable def extend (ε : CordAlg R ι →ₐ[R] R) : Alg R ι →ₐ[R] R :=
  FreeAlgebra.lift R fun
    | .a p => ε (FreeAlgebra.ι R p)
    | _ => 0

/-- The extension restricts to the character. -/
theorem extend_comp_incl (ε : CordAlg R ι →ₐ[R] R) : (extend ε).comp incl = ε := by
  ext p
  simp [extend]

/-- The extension vanishes on the generators of nonzero degree. -/
theorem extend_ι_of_ne_zero (ε : CordAlg R ι →ₐ[R] R) {g : Gen ι} (hg : g.deg ≠ 0) :
    extend ε (FreeAlgebra.ι R g) = 0 := by
  cases g <;> simp_all [extend, Gen.deg]

variable [Fintype ι] [DecidableEq ι] {w : Weight R ι} {t : Twist R ι}

/-- A map of algebras that vanishes on the generators of nonzero degree is an augmentation of the
differential algebra of a twist exactly when its restriction to the cords augments the twist. -/
theorem isAugmentation_diff_iff (ε : Alg R ι →ₐ[R] R) :
    IsAugmentation (homog R Gen.deg) (t.diff w) ε ↔
      (∀ g : Gen ι, g.deg ≠ 0 → ε (FreeAlgebra.ι R g) = 0) ∧ Augments w t (ε.comp incl) := by
  rw [Twist.diff, isAugmentation_signedDer_iff]
  refine and_congr_right fun h0 => ?_
  have hmap (M : Matrix ι ι (CordAlg R ι)) : (M.map incl).map ε = M.map (ε.comp incl) := by
    rw [Matrix.map_map]
    rfl
  have hc (i j : ι) : ε (t.dGen w (.c i j)) = (w.mH.map (ε.comp incl) -
      t.L.map (ε.comp incl) * w.mA.map (ε.comp incl)) i j := by
    rw [← hmap, ← hmap, ← hmap, ← Matrix.map_mul]
    exact map_sub ε _ _
  have hd (i j : ι) : ε (t.dGen w (.d i j)) = (w.mA.map (ε.comp incl) -
      w.mH.map (ε.comp incl) * t.R'.map (ε.comp incl)) i j := by
    rw [← hmap, ← hmap, ← hmap, ← Matrix.map_mul]
    exact map_sub ε _ _
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext p
      have := h (.b p)
      simp only [Twist.dGen, map_sub, sub_eq_zero] at this
      exact this.symm
    · refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
      rw [← hc, h, Matrix.zero_apply]
    · refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
      rw [← hd, h, Matrix.zero_apply]
  · rintro ⟨hφ, hL, hR⟩ g
    by_cases hg : g.deg - 1 = 0
    · cases g with
      | a p => simp [Twist.dGen]
      | b p =>
        simp only [Twist.dGen, map_sub, sub_eq_zero]
        exact (DFunLike.congr_fun hφ _).symm
      | c i j => rw [hc, sub_eq_zero.2 hL, Matrix.zero_apply]
      | d i j => rw [hd, sub_eq_zero.2 hR, Matrix.zero_apply]
      | e i j => simp [Gen.deg] at hg
      | f i j => simp [Gen.deg] at hg
    · exact map_of_mem_homog h0 hg (t.dGen_mem_homog g)

/-- **Characters that augment a twist are augmentations.** A character of the cord algebra augments
the twist exactly when its extension by `0` is an augmentation of the differential algebra. -/
theorem augments_iff_isAugmentation (ε : CordAlg R ι →ₐ[R] R) :
    Augments w t ε ↔ IsAugmentation (homog R Gen.deg) (t.diff w) (extend ε) := by
  rw [isAugmentation_diff_iff, extend_comp_incl]
  exact (and_iff_right fun _ => extend_ι_of_ne_zero ε).symm

/-- **Augmentable twists.** A twist is augmentable exactly when its differential algebra has an
augmentation. -/
theorem augmentable_iff_hasAugmentation :
    Augmentable w t ↔ HasAugmentation (homog R Gen.deg) (t.diff w) :=
  ⟨fun ⟨ε, h⟩ => ⟨_, (augments_iff_isAugmentation ε).1 h⟩,
    fun ⟨ε, h⟩ => ⟨_, ((isAugmentation_diff_iff ε).1 h).2⟩⟩

end Twist

/-- **The matrix `A`.** -/
theorem mA_augWeight (μ U V : R) (n : ℕ) : (augWeight μ U V n).mA = cordMatrix n μ V :=
  rfl

/-- **The matrix `Â`.** -/
theorem mH_augWeight (μ U V : R) (n : ℕ) : (augWeight μ U V n).mH = hatCordMatrix n μ U :=
  rfl

/-- **The inclusion of the cords on one strand less.** -/
theorem cordEmb_eq_cordInclusion (n : ℕ) : cordEmb = cordInclusion R n := by
  ext p
  simp [cordInclusion, cord, p.2]

/-- **The matrix `Λ`.** The scaling of the strands of a braid by the longitude is the diagonal of
the matrix `Λ` of a word for it. -/
theorem diagonal_longitudeScale (n : ℕ) (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    (Matrix.diagonal fun i =>
      (longitudeScale lam μ U V (Braid.BraidGroup.mk n (FreeGroup.mk w)) i : R)) =
        longitudeMatrix n lam μ U V w :=
  rfl

end Published3.Links.KnotAugmentation
