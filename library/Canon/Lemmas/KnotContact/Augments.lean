import Canon.Lemmas.NgDGA.BraidTwist

/-!
# Characters that augment a twist

A character `ε` of the cord algebra augments the twist `(φ, L, R)` for a weight when `ε ∘ φ = ε`,
`ε(Â) = ε(L) ε(A)` and `ε(A) = ε(Â) ε(R)`: these are the equations of an augmentation of the
differential algebra of the twist. Such characters are carried along conjugations, so whether one
exists is unchanged by conjugation of the braid and, for a braid whose permutation is one cycle,
depends only on the product of the scalings.
-/

noncomputable section

namespace KnotContact

open NgDGA

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A character augments a twist for a weight: it is fixed by the endomorphism and satisfies the
two matrix equations. -/
structure Augments (w : Weight R ι) (t : Twist R ι) (ε : CordAlg R ι →ₐ[R] R) : Prop where
  /-- The character is fixed by the endomorphism. -/
  fix : ε.comp t.φ = ε
  /-- The equation of the left matrix. -/
  left : w.mH.map ε = t.L.map ε * w.mA.map ε
  /-- The equation of the right matrix. -/
  right : w.mA.map ε = w.mH.map ε * t.R'.map ε

/-- A twist is augmentable when some character augments it. -/
def Augmentable (w : Weight R ι) (t : Twist R ι) : Prop :=
  ∃ ε, Augments w t ε

/-- Characters that augment are carried along a conjugation by a valid twist. -/
theorem Augments.conj {w : Weight R ι} {t t' u : Twist R ι} {ε : CordAlg R ι →ₐ[R] R}
    (h : Augments w t ε) (hu : u.IsValid w) (e : t * u = u * t') :
    Augments w t' (ε.comp u.φ) := by
  have hfix : ∀ x, ε (t.φ x) = ε x := fun x => by
    rw [← AlgHom.comp_apply, h.fix]
  have hmap : ∀ M : Matrix ι ι (CordAlg R ι), (M.map t.φ).map ε = M.map ε := fun M => by
    ext i j
    simp [hfix]
  have hcomp : ∀ M : Matrix ι ι (CordAlg R ι), M.map (ε.comp u.φ) = (M.map u.φ).map ε := fun M => by
    ext i j
    simp
  refine ⟨?_, ?_, ?_⟩
  · refine AlgHom.ext fun x => ?_
    have := congrArg (fun s : Twist R ι => ε (s.φ x)) e
    simp only [Twist.mul_φ, AlgHom.comp_apply, hfix] at this
    simp [this]
  · have hL := congrArg (fun s : Twist R ι => s.L.map ε) e
    simp only [Twist.mul_L, Matrix.map_mul, hmap] at hL
    rw [hcomp, hcomp, hcomp, hu.mapH, hu.mapA, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, h.left, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL]
    simp only [Matrix.mul_assoc]
  · have hR := congrArg (fun s : Twist R ι => s.R'.map ε) e
    simp only [Twist.mul_R', Matrix.map_mul, hmap] at hR
    rw [hcomp, hcomp, hcomp, hu.mapH, hu.mapA, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, h.right, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, hR]

/-- Augmentability passes along a conjugation by a valid twist. -/
theorem Augmentable.conj {w : Weight R ι} {t t' u : Twist R ι} (h : Augmentable w t)
    (hu : u.IsValid w) (e : t * u = u * t') : Augmentable w t' :=
  let ⟨_, hε⟩ := h
  ⟨_, hε.conj hu e⟩

/-- The weights of the matrices of the knot algebra with the variables `μ`, `U`, `V`: above the
diagonal `1` and `U`, below it `-V μ` and `-μ`, on it `1 - V μ` and `U - μ`. -/
def augWeight (μ U V : R) (n : ℕ) : Weight R (Fin n) :=
  ⟨fun i j => if i < j then 1 else -(V * μ), fun i j => if i < j then U else -μ, 1 - V * μ, U - μ⟩

/-- Braids are valid for the weights of the knot algebra. -/
theorem braidTwist_isValid_augWeight (μ U V : R) {n : ℕ} (β : Braid.BraidGroup n) :
    (braidTwist R n β : Twist R (Fin n)).IsValid (augWeight μ U V n) := by
  have h := braidTwist_isValid (1 : R) (-(V * μ)) U (-μ) β
  simpa [braidWeight, augWeight, sub_eq_add_neg] using h

/-- For a braid whose permutation is one cycle, augmentability depends only on the product of the
scaling. -/
theorem Augmentable.of_prod_eq {μ U V : R} {n : ℕ} {β : Braid.BraidGroup n}
    (hβ : ∀ x y, (Braid.BraidGroup.toPerm n β).SameCycle x y) {l l' : Fin n → Rˣ}
    (h : ∏ i, l i = ∏ i, l' i)
    (ha : Augmentable (augWeight μ U V n) ((braidTwist R n β : Twist R (Fin n)) * scaleTwist l)) :
    Augmentable (augWeight μ U V n) ((braidTwist R n β : Twist R (Fin n)) * scaleTwist l') := by
  obtain ⟨v, hv⟩ := exists_coboundary _ hβ (fun i => l i / l' i)
    (by rw [Finset.prod_div_distrib, h, div_self'])
  refine ha.conj (scaleTwist_isValid _ v) ?_
  rw [← mul_assoc, scaleTwist_mul_braidTwist, mul_assoc, mul_assoc, scaleTwist_mul,
    scaleTwist_mul]
  congr 2
  ext i
  simp only [Pi.mul_apply, Function.comp_apply, hv, mul_comm (l i)]
  rw [mul_assoc, div_mul_cancel]

/-- Augmentability passes to a conjugate braid with the scalings permuted. -/
theorem Augmentable.conj_braid {μ U V : R} {n : ℕ} {β : Braid.BraidGroup n} {l : Fin n → Rˣ}
    (ha : Augmentable (augWeight μ U V n) ((braidTwist R n β : Twist R (Fin n)) * scaleTwist l))
    (α : Braid.BraidGroup n) :
    Augmentable (augWeight μ U V n) ((braidTwist R n (α⁻¹ * β * α) : Twist R (Fin n)) *
      scaleTwist (l ∘ Braid.BraidGroup.toPerm n α)) := by
  refine ha.conj (braidTwist_isValid_augWeight μ U V α) ?_
  rw [mul_assoc, scaleTwist_mul_braidTwist, ← mul_assoc, ← mul_assoc, ← Units.val_mul,
    ← Units.val_mul, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]

end KnotContact
