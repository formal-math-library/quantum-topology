import Canon.Lemmas.NgDGA.KnotDifferential
import Canon.Lemmas.NgDGA.StableTame

/-!
# Ng's knot algebra and the algebras of the invariance proof

The proof that knot contact homology is an invariant works with the free algebra on the generators
`NgDGA.Gen`, the differential `NgDGA.knotGen` of a braid with four units `x`, `y`, `x'`, `y'` and a
factor `C` for the first strand, the differential `NgDGA.Twist.diff` of any twist of the cords, and
the stabilised differential `NgDGA.stabGen`.  This file compares them with the official generators,
knot differential and stabilisation.

* `Published2.Links.KnotContact.genEquiv_spec`: the generators agree, family by family, with their
  degrees.
* `Published2.Links.KnotContact.algEquiv`: the free algebras on them are isomorphic; `c`, `d`, `e`,
  `f` may be rescaled by a unit.
* `Published2.Links.KnotContact.differential_algEquiv`: for every braid word and all parameters the
  isomorphism carries `NgDGA.knotGen` to the official differential.
* `Published2.Links.KnotContact.differential_rename`: at `x = 1` no rescaling is needed, and every
  official differential arises.
* `Published2.Links.KnotContact.differential_eq_twist_diff`: the official differential is the
  differential of one twist, that of the braid followed by the scaling of the longitude.
* `Published2.Links.KnotContact.stabilisation_ι`: the official stabilisation has the values
  `NgDGA.stabGen`; `Published2.Links.KnotContact.stabilisation_rename` compares the two algebras.
-/

noncomputable section

open NgDGA KnotContact

namespace Published2.Links.KnotContact

variable {R : Type*} [CommRing R]

section Generators

variable {ι : Type*}

/-- The bijection of the generators keeps their degrees. -/
theorem degree_genEquiv (g : Gen ι) : (genEquiv ι g).degree = g.deg := by
  cases g <;> rfl

/-- **The generators agree**: the bijection sends each of the six families of generators of the
proofs to the official family of the same name, with the same indices, and keeps degrees. -/
theorem genEquiv_spec :
    (∀ p, genEquiv ι (.a p) = .a p) ∧ (∀ p, genEquiv ι (.b p) = .b p) ∧
      (∀ i j, genEquiv ι (.c i j) = .c i j) ∧ (∀ i j, genEquiv ι (.d i j) = .d i j) ∧
      (∀ i j, genEquiv ι (.e i j) = .e i j) ∧ (∀ i j, genEquiv ι (.f i j) = .f i j) ∧
      ∀ g, (genEquiv ι g).degree = g.deg :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    degree_genEquiv⟩

/-- The factor of a generator: `1` for `a` and `b`, and `x` for `c`, `d`, `e` and `f`. -/
def factor (x : Rˣ) : Gen ι → Rˣ
  | .a _ | .b _ => 1
  | .c _ _ | .d _ _ | .e _ _ | .f _ _ => x

variable (ι) in
/-- The isomorphism of the free algebras on the two sets of generators that sends `a` and `b` to
`a` and `b` and the generators `c`, `d`, `e`, `f` to `x` times `c`, `d`, `e`, `f`. -/
def algEquiv (x : Rˣ) : Alg R ι ≃ₐ[R] FreeAlgebra R (Generator ι) :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift R fun g => (factor x g : R) • FreeAlgebra.ι R (genEquiv ι g))
    (FreeAlgebra.lift R fun g =>
      ((factor x ((genEquiv ι).symm g))⁻¹ : Rˣ) • FreeAlgebra.ι R ((genEquiv ι).symm g))
    (by ext g; simp [Units.smul_def, smul_smul])
    (by ext g; simp [Units.smul_def, smul_smul])

/-- The isomorphism on a generator. -/
@[simp]
theorem algEquiv_ι (x : Rˣ) (g : Gen ι) :
    algEquiv ι x (FreeAlgebra.ι R g) = (factor x g : R) • FreeAlgebra.ι R (genEquiv ι g) := by
  simp [algEquiv]

/-- The isomorphism keeps degrees. -/
theorem algEquiv_mem_homog (x : Rˣ) {k : ℕ} {p : Alg R ι} (hp : p ∈ homog R Gen.deg k) :
    algEquiv ι x p ∈ homog R Generator.degree k :=
  map_mem_homog (F := (algEquiv ι x).toAlgHom) (fun g => by
    change algEquiv ι x (FreeAlgebra.ι R g) ∈ _
    rw [algEquiv_ι, ← degree_genEquiv]
    exact Submodule.smul_mem _ _ (ι_mem_homog _ _)) hp

/-- With the factor `1` the isomorphism renames the generators. -/
theorem algEquiv_one (p : Alg R ι) : algEquiv ι 1 p = rename R (genEquiv ι) p := by
  have : (algEquiv ι (1 : Rˣ)).toAlgHom = rename R (genEquiv ι) := by
    ext g
    change algEquiv ι 1 (FreeAlgebra.ι R g) = _
    cases g <;> simp [factor]
  exact DFunLike.congr_fun this p

/-- On cords the isomorphism is the inclusion of the official algebra of cords. -/
theorem algEquiv_incl (x : Rˣ) (p : CordAlg R ι) : algEquiv ι x (incl p) = ofCord p := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp [ofCord, genEquiv, factor]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

end Generators

section Differential

variable {n : ℕ}

/-- A multiple of a matrix with weights above and below the diagonal. -/
theorem smul_triangleMatrix {S : Type*} [Ring S] [Algebra R S] (x above below diag : R)
    (v : OffDiag (Fin n) → S) :
    x • triangleMatrix above below diag v =
      weighted (fun i j => if i < j then x * above else x * below) (x * diag) v := by
  ext i j
  by_cases h : i = j
  · simp [triangleMatrix, weighted, h, Algebra.smul_def]
  · by_cases h' : i < j <;> simp [triangleMatrix, weighted, h, h', smul_smul]

/-- The braid of a word. -/
abbrev wordBraid (w : List (Fin (n - 1) × Bool)) : Braid.BraidGroup n :=
  Braid.BraidGroup.mk n (FreeGroup.mk w)

/-- The exponent sum of a word. -/
abbrev exponent (w : List (Fin (n - 1) × Bool)) : ℤ :=
  Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (wordBraid w))

/-- The differential of the proofs at the generators, for corresponding parameters. -/
theorem algEquiv_knotGen (x y x' y' : Rˣ) (C : ℕ → ℤ → Rˣ) (w : List (Fin (n - 1) × Bool))
    (lam μ U V : Rˣ) (hμ : y' = -(x * μ)) (hU : x' = x * U) (hV : y = -(x * (V * μ)))
    (hlam : C n (exponent w) = longitudeUnit lam μ U V n (exponent w)) (g : Gen (Fin n)) :
    algEquiv (Fin n) x (knotGen x y x' y' C (wordBraid w) g) =
      (factor x g : R) • differentialGen n lam μ U V w (genEquiv (Fin n) g) := by
  subst hμ hU hV
  rw [knotGen, braidGen, braidTwist_mk]
  have hscale : firstScale (n := n) (C n (exponent w)) = longitudeDiagonal n lam μ U V w := by
    rw [hlam]; rfl
  rw [hscale]
  set c := longitudeDiagonal n lam μ U V w with hc
  set G : Alg R (Fin n) →ₐ[R] FreeAlgebra R (Generator (Fin n)) :=
    (algEquiv (Fin n) x).toAlgHom with hG
  set wt := braidWeight (x : R) (-(x * (V * μ)) : Rˣ) (x * U : Rˣ) (-(x * μ) : Rˣ) n with hwt
  set t : Twist R (Fin n) :=
    ⟨braidAction R n w, leftMatrix R n w, rightMatrix R n w⟩ * scaleTwist c with ht
  have hincl : ∀ p, G (incl p) = ofCord p := algEquiv_incl x
  have hGι : ∀ g, G (FreeAlgebra.ι R g) = (factor x g : R) • FreeAlgebra.ι R (genEquiv _ g) :=
    algEquiv_ι x
  have hL : (t.L.map incl).map G =
      Matrix.diagonal (fun i => algebraMap R _ (c i : R)) * (leftMatrix R n w).map ofCord := by
    have e : (t.L.map incl).map G = t.L.map ofCord := by
      ext i j; simp [hincl]
    rw [e, ht, Twist.mul_L, Matrix.map_mul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [scaleTwist, hij]
  have hR : (t.R'.map incl).map G =
      (rightMatrix R n w).map ofCord *
        Matrix.diagonal (fun i => algebraMap R _ ((c i)⁻¹ : Rˣ)) := by
    have e : (t.R'.map incl).map G = t.R'.map ofCord := by
      ext i j; simp [hincl]
    rw [e, ht, Twist.mul_R', Matrix.map_mul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [scaleTwist, hij]
  have hA : wt.gA.map G = (x : R) • triangleMatrix (1 : R) (-((V : R) * μ)) (1 - (V : R) * μ)
      fun p => FreeAlgebra.ι R (Generator.a p) := by
    rw [smul_triangleMatrix, Weight.gA, Weight.mA, weighted_map, weighted_map]
    congr 1
    · funext i j; simp [hwt, braidWeight]
    · simp [hwt, braidWeight]; ring
    · funext p; simp [hGι, genEquiv, factor]
  have hH : wt.gH.map G = (x : R) • triangleMatrix (U : R) (-(μ : R)) ((U : R) - μ)
      fun p => FreeAlgebra.ι R (Generator.a p) := by
    rw [smul_triangleMatrix, Weight.gH, Weight.mH, weighted_map, weighted_map]
    congr 1
    · funext i j; simp [hwt, braidWeight]
    · simp [hwt, braidWeight]; ring
    · funext p; simp [hGι, genEquiv, factor]
  have hB : wt.gB.map G = (x : R) • triangleMatrix (1 : R) (-((V : R) * μ)) 0
      fun p => FreeAlgebra.ι R (Generator.b p) := by
    rw [smul_triangleMatrix, Weight.gB, weighted_map]
    congr 1
    · funext i j; simp [hwt, braidWeight]
    · simp
    · funext p; simp [hGι, genEquiv, factor]
  have hBH : wt.gBH.map G = (x : R) • triangleMatrix (U : R) (-(μ : R)) 0
      fun p => FreeAlgebra.ι R (Generator.b p) := by
    rw [smul_triangleMatrix, Weight.gBH, weighted_map]
    congr 1
    · funext i j; simp [hwt, braidWeight]
    · simp
    · funext p; simp [hGι, genEquiv, factor]
  have hC : (gC : Matrix (Fin n) (Fin n) (Alg R (Fin n))).map G =
      (x : R) • Matrix.of fun i j => FreeAlgebra.ι R (Generator.c i j) := by
    ext i j; simp [gC, hGι, genEquiv, factor]
  have hD : (gD : Matrix (Fin n) (Fin n) (Alg R (Fin n))).map G =
      (x : R) • Matrix.of fun i j => FreeAlgebra.ι R (Generator.d i j) := by
    ext i j; simp [gD, hGι, genEquiv, factor]
  cases g with
  | a p => simp [differentialGen, genEquiv, Twist.dGen]
  | b p =>
    change G (incl (_ - _)) = _
    rw [hincl]
    simp [differentialGen, genEquiv, ht, hc, scaleTwist, factor, ofCord]
  | c i j =>
    change ((wt.gH - t.L.map incl * wt.gA).map G) i j = _
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hL, hA, hH, Matrix.mul_smul, ← smul_sub]
    rfl
  | d i j =>
    change ((wt.gA - wt.gH * t.R'.map incl).map G) i j = _
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hR, hA, hH, Matrix.smul_mul, ← smul_sub]
    rfl
  | e i j =>
    change ((wt.gBH - gC - t.L.map incl * gD).map G) i j = _
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, hL, hBH, hC,
      hD, Matrix.mul_smul, ← smul_sub, ← smul_sub]
    rfl
  | f i j =>
    change ((wt.gB - gD - gC * t.R'.map incl).map G) i j = _
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, hR, hB, hC,
      hD, Matrix.smul_mul, ← smul_sub, ← smul_sub]
    rfl

/-- The isomorphism carries the differential of the proofs to the official one when the parameters
correspond. -/
theorem differential_algEquiv_of_eq (x y x' y' : Rˣ) (C : ℕ → ℤ → Rˣ)
    (w : List (Fin (n - 1) × Bool)) (lam μ U V : Rˣ) (hμ : y' = -(x * μ)) (hU : x' = x * U)
    (hV : y = -(x * (V * μ))) (hlam : C n (exponent w) = longitudeUnit lam μ U V n (exponent w))
    (p : Alg R (Fin n)) :
    differential n lam μ U V w (algEquiv (Fin n) x p) =
      algEquiv (Fin n) x (signedDer Gen.deg (knotGen x y x' y' C (wordBraid w)) p) := by
  refine intertwine (F := (algEquiv (Fin n) x).toAlgHom)
    (fun g => algEquiv_mem_homog x (ι_mem_homog _ g)) (fun g => ?_) p
  change signedDer _ _ (algEquiv (Fin n) x (FreeAlgebra.ι R g)) = algEquiv (Fin n) x _
  rw [algEquiv_knotGen x y x' y' C w lam μ U V hμ hU hV hlam, algEquiv_ι, map_smul, signedDer_ι]

/-- **The differential of the proofs agrees with the official knot differential, for all
parameters**: for every braid word `w`, all units `x`, `y`, `x'`, `y'` and every factor `C`, the
isomorphism of the free algebras that rescales `c`, `d`, `e`, `f` by `x` carries the differential
`NgDGA.knotGen` of the braid of `w` to the official differential of `w` with `μ = -y'/x`,
`U = x'/x`, `V = y/y'` and the `λ` that makes the first entry of the longitude the value of `C`. -/
theorem differential_algEquiv (x y x' y' : Rˣ) (C : ℕ → ℤ → Rˣ) (w : List (Fin (n - 1) × Bool))
    (p : Alg R (Fin n)) :
    differential n (C n (exponent w) / longitudeUnit 1 (-(y' / x)) (x' / x) (y / y') n (exponent w))
        (-(y' / x)) (x' / x) (y / y') w (algEquiv (Fin n) x p) =
      algEquiv (Fin n) x (signedDer Gen.deg (knotGen x y x' y' C (wordBraid w)) p) := by
  refine differential_algEquiv_of_eq x y x' y' C w _ _ _ _ ?_ ?_ ?_ ?_ p
  · rw [mul_neg, neg_neg, mul_div_cancel]
  · rw [mul_div_cancel]
  · rw [mul_neg, mul_neg, neg_neg, div_mul_div_cancel, mul_div_cancel]
  · simp [longitudeUnit, mul_assoc]

/-- **Every official knot differential is one of the proofs**: renaming the generators carries
`NgDGA.knotGen` at the units `1`, `-Vμ`, `U`, `-μ` and the longitude factor to the official
differential with `λ`, `μ`, `U`, `V`. -/
theorem differential_rename (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool))
    (p : Alg R (Fin n)) :
    differential n lam μ U V w (rename R (genEquiv (Fin n)) p) =
      rename R (genEquiv (Fin n)) (signedDer Gen.deg
        (knotGen 1 (-(V * μ)) U (-μ) (longitudeUnit lam μ U V) (wordBraid w)) p) := by
  rw [← algEquiv_one, ← algEquiv_one]
  exact differential_algEquiv_of_eq 1 _ U _ _ w lam μ U V (by simp) (by simp) (by simp) rfl p

/-- **The official knot differential is the differential of a twist**: it is `NgDGA.Twist.diff` at
the twist of the braid of `w` followed by the scaling by the longitude, for the weights `1` above
and `-Vμ` below the diagonal of `A`, and `U` and `-μ` for `Â`.  So `NgDGA.Twist.diff` is more
general: the official notion is its case of these twists and weights. -/
theorem differential_eq_twist_diff (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool))
    (p : Alg R (Fin n)) :
    differential n lam μ U V w (rename R (genEquiv (Fin n)) p) =
      rename R (genEquiv (Fin n)) (((braidTwist R n (wordBraid w) : Twist R (Fin n)) *
        scaleTwist (longitudeDiagonal n lam μ U V w)).diff
          (braidWeight (1 : R) (-(V * μ)) U (-μ) n) p) := by
  rw [differential_rename, knotGen, braidGen, Twist.diff, Units.val_one, Units.val_neg,
    Units.val_neg, Units.val_mul]
  rfl

end Differential

section Stabilisation

variable {X P : Type*}

/-- **The stabilised differential agrees**: the official stabilisation by any pairs takes on every
generator the value `NgDGA.stabGen`. -/
theorem stabilisation_ι (deg : X → ℕ) (d : X → FreeAlgebra R X) {m : ℕ} (k : Fin m → ℤ)
    (z : X ⊕ (Fin m ⊕ Fin m)) :
    stabilisation deg d k (FreeAlgebra.ι R z) = stabGen d z := by
  rw [stabilisation, signedDer_ι]
  rcases z with x | i | i <;> rfl

/-- **The stabilised algebra agrees**: for pairs indexed by any finite type, numbered by `e`, and
added in the degrees `k`, the numbering carries the signed derivation with the values
`NgDGA.stabGen` to the official stabilisation. -/
theorem stabilisation_rename (deg : X → ℕ) (d : X → FreeAlgebra R X) {m : ℕ} (e : P ≃ Fin m)
    (k : P → ℕ) (p : FreeAlgebra R (X ⊕ (P ⊕ P))) :
    stabilisation deg d (fun i => (k (e.symm i) : ℤ)) (rename R (Sum.map id (Sum.map e e)) p) =
      rename R (Sum.map id (Sum.map e e)) (signedDer (stabDeg deg k) (stabGen d) p) := by
  rw [stabilisation_intCast (deg := deg) d fun i => k (e.symm i)]
  have hd : ∀ z, stabDeg deg (fun i => k (e.symm i)) (Sum.map id (Sum.map e e) z) =
      stabDeg deg k z := by
    rintro (x | i | i) <;> simp [stabDeg]
  have hi : ∀ q, rename R (Sum.map id (Sum.map e e)) (stabIncl R X P q) =
      stabIncl R X (Fin m) q := by
    intro q
    induction q using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 z => simp [stabIncl]
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  refine intertwine (fun z => ?_) (fun z => ?_) p
  · rw [rename_ι, ← hd]
    exact ι_mem_homog _ _
  · rcases z with x | i | i
    · simpa [stabGen] using (hi (d x)).symm
    all_goals simp [stabGen]

end Stabilisation

end Published2.Links.KnotContact
