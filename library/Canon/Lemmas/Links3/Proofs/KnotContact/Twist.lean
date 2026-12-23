/-
The differential algebra of a twist is the knot DGA on the twist of a braid word, tame equivalence
of twists is tame isomorphism of their algebras, and the augmentable points are those of the
augmentation set.
-/
import Canon.Lemmas.NgDGA.KnotDifferential
import Canon.Lemmas.NgDGA.StableTame

/-!
# Twists and the knot DGA

The proofs on knot contact homology work with twists of the cord algebra: `NgDGA.Twist.dGen` is the
differential of a twist, `NgDGA.braidGen` that of a braid with a scaling of its strands, and
`NgDGA.TameEquiv` compares two twists.  This file links them to the official notions.

* `Published3.Links.KnotContact.differential_ι_dGen` on the generators, and
  `Published3.Links.KnotContact.differential_rename` on the whole algebra: for a braid word, with
  the weights of Ng's matrices and the scaling by `Λ`, the differential of the twist is
  `KnotContact.differential`.
* `Published3.Links.KnotContact.tameEquiv_iff`: tame equivalence of twists is the existence of a
  `KnotContact.IsTameIsomorphism` between their algebras.
* `Published3.Links.KnotContact.mem_augmentationSet_iff_isAugmentablePoint`: a point with invertible
  coordinates is in the official `KnotContact.augmentationSet` of a word that closes to a knot
  exactly when it is augmentable for the braid of the word.
-/

namespace Published3.Links.KnotContact

open NgDGA _root_.KnotContact

variable {R : Type*} [CommRing R]

/-- **The differential of the knot DGA is that of a twist.**  The generators of the two algebras
correspond under `genEquiv`; on them the official differential of the braid word `w` is the
differential of the twist of its braid followed by the scaling by `Λ`, for the weights `1`, `-V μ`
of the matrix `A` and `U`, `-μ` of the matrix `Â`. -/
theorem differential_ι_genEquiv (n : ℕ) (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool))
    (g : Gen (Fin n)) :
    differential n lam μ U V w (FreeAlgebra.ι R (genEquiv _ g)) =
      rename R (genEquiv _) (braidGen 1 (-(V * μ)) U (-μ)
        (Braid.BraidGroup.mk n (FreeGroup.mk w)) (longitudeDiagonal n lam μ U V w) g) := by
  rw [differential, signedDer_ι, braidGen, braidTwist_mk]
  set c := longitudeDiagonal n lam μ U V w with hc
  set G : Alg R (Fin n) →ₐ[R] FreeAlgebra R (Generator (Fin n)) := rename R (genEquiv _) with hG
  have hincl : G.comp incl = ofCord := by
    ext p
    simp [hG, ofCord, genEquiv]
  have hcord : ∀ M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n)),
      (M.map incl).map G = M.map ofCord := fun M => by
    rw [← hincl]
    rfl
  have hdiag : ∀ f : Fin n → R, ((Matrix.diagonal fun i =>
      algebraMap R (CordAlg R (Fin n)) (f i)).map (braidAction R n w)).map ofCord =
        Matrix.diagonal fun i => algebraMap R (FreeAlgebra R (Generator (Fin n))) (f i) :=
    fun f => by
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
      simp
  have hsub : ∀ M N : Matrix (Fin n) (Fin n) (Alg R (Fin n)), (M - N).map G = M.map G - N.map G :=
    fun M N => Matrix.map_sub _ (map_sub _) M N
  have htri : ∀ (a b d : R) (v : OffDiag (Fin n) → FreeAlgebra R (Generator (Fin n))),
      triangleMatrix a b d v = weighted (fun i j => if i < j then a else b) d v :=
    fun _ _ _ _ => rfl
  have hA : ∀ a b d : R, (weighted (fun i j : Fin n => if i < j then a else b) d
      (FreeAlgebra.ι R)).map ofCord =
        triangleMatrix a b d fun p => FreeAlgebra.ι R (.a p) := fun a b d => by
    rw [weighted_map, htri]
    congr 1
    ext p
    simp [ofCord]
  have hB : ∀ a b : R, (weighted (fun i j : Fin n => if i < j then a else b) 0
      fun p => FreeAlgebra.ι R (Gen.b p)).map G =
        triangleMatrix a b 0 fun p => FreeAlgebra.ι R (.b p) := fun a b => by
    rw [weighted_map, htri]
    congr 1
    ext p
    simp [hG, genEquiv]
  have hC : (gC : Matrix (Fin n) (Fin n) (Alg R (Fin n))).map G =
      fun i j => FreeAlgebra.ι R (.c i j) := by
    ext i j
    simp [gC, hG, genEquiv]
  have hD : (gD : Matrix (Fin n) (Fin n) (Alg R (Fin n))).map G =
      fun i j => FreeAlgebra.ι R (.d i j) := by
    ext i j
    simp [gD, hG, genEquiv]
  cases g with
  | a p => simp [differentialGen, genEquiv, Twist.dGen]
  | b p =>
    have h := fun x => DFunLike.congr_fun hincl x
    simp only [AlgHom.comp_apply] at h
    simp only [Twist.dGen, map_sub, h]
    simp [differentialGen, genEquiv, scaleTwist, ofCord, hc]
  | c i j =>
    simp only [Twist.dGen, ← Matrix.map_apply (f := G), hsub, Matrix.map_mul, hcord, Twist.mul_L,
      scaleTwist, hdiag, Weight.gA, Weight.gH, Weight.mA, Weight.mH, braidWeight, hA]
    simp [differentialGen, genEquiv, hc, sub_eq_add_neg]
  | d i j =>
    simp only [Twist.dGen, ← Matrix.map_apply (f := G), hsub, Matrix.map_mul, hcord, Twist.mul_R',
      scaleTwist, hdiag, Weight.gA, Weight.gH, Weight.mA, Weight.mH, braidWeight, hA]
    simp [differentialGen, genEquiv, hc, sub_eq_add_neg]
  | e i j =>
    simp only [Twist.dGen, ← Matrix.map_apply (f := G), hsub, Matrix.map_mul, hcord, Twist.mul_L,
      scaleTwist, hdiag, Weight.gBH, braidWeight, hB, hC, hD]
    simp [differentialGen, genEquiv, hc, sub_eq_add_neg]
  | f i j =>
    simp only [Twist.dGen, ← Matrix.map_apply (f := G), hsub, Matrix.map_mul, hcord, Twist.mul_R',
      scaleTwist, hdiag, Weight.gB, braidWeight, hB, hC, hD]
    simp [differentialGen, genEquiv, hc, sub_eq_add_neg]

/-- The same for the differential `NgDGA.Twist.dGen` of a twist: on the generators the official
differential of the braid word `w` is that of the twist of its braid followed by the scaling. -/
theorem differential_ι_dGen (n : ℕ) (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool))
    (g : Gen (Fin n)) :
    differential n lam μ U V w (FreeAlgebra.ι R (genEquiv _ g)) =
      rename R (genEquiv _) (((braidTwist R n (Braid.BraidGroup.mk n (FreeGroup.mk w)) :
        Twist R (Fin n)) * scaleTwist (longitudeDiagonal n lam μ U V w)).dGen
          (braidWeight ((1 : Rˣ) : R) (-(V * μ) : Rˣ) U (-μ : Rˣ) n) g) :=
  differential_ι_genEquiv n lam μ U V w g

/-- The official differential of the braid word `w` on the whole algebra: under the renaming of the
generators it is the differential of the twist of the braid followed by the scaling by `Λ`. -/
theorem differential_rename (n : ℕ) (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool))
    (x : Alg R (Fin n)) :
    differential n lam μ U V w (rename R (genEquiv _) x) =
      rename R (genEquiv _) (((braidTwist R n (Braid.BraidGroup.mk n (FreeGroup.mk w)) :
        Twist R (Fin n)) * scaleTwist (longitudeDiagonal n lam μ U V w)).diff
          (braidWeight ((1 : Rˣ) : R) (-(V * μ) : Rˣ) U (-μ : Rˣ) n) x) := by
  refine intertwine (fun g => ?_) (fun g => ?_) x
  · have h : Generator.degree (genEquiv _ g) = g.deg := by cases g <;> rfl
    rw [rename_ι, ← h]
    exact ι_mem_homog _ _
  · rw [rename_ι]
    exact differential_ι_dGen n lam μ U V w g

section Tame

variable {X : Type*} {deg : X → ℕ} {D D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}

/-- A chain map which is a product of elementary maps is an elementary composite. -/
theorem isElementaryComposite_prod {l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X)}
    (hl : ∀ E ∈ l, IsElem deg E) (h : ∀ p, l.prod (D p) = D' (l.prod p)) :
    IsElementaryComposite deg D D' l.prod := by
  have h' := NgDGA.isElementaryComposite_prod l hl h
  unfold IsElementaryComposite IsElementaryAutomorphism at h' ⊢
  simpa only [homog_intCast] using h'

/-- An elementary composite is a tame map and a chain map. -/
theorem mem_tame_of_isElementaryComposite {G : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (h : IsElementaryComposite deg D D' G) : G ∈ tame R deg ∧ ∀ p, G (D p) = D' (G p) := by
  suffices ∀ s, Relation.ReflTransGen (fun s t : (FreeAlgebra R X →ₗ[R] FreeAlgebra R X) ×
      (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) =>
        ∃ E, IsElementaryAutomorphism deg s.1 t.1 E ∧ t.2 = E * s.2) (D, 1) s →
      s.2 ∈ tame R deg ∧ ∀ p, s.2 (D p) = s.1 (s.2 p) from this _ h
  intro s hs
  induction hs with
  | refl => exact ⟨one_mem _, fun _ => rfl⟩
  | tail _ hE ih =>
    obtain ⟨E, ⟨hE, hd⟩, he⟩ := hE
    rw [he]
    exact ⟨mul_mem (IsElem.mem_tame hE) ih.1, fun p => by
      rw [AlgHom.mul_apply, AlgHom.mul_apply, ih.2, hd]⟩

end Tame

/-- **Tame equivalence of twists is tame isomorphism of their algebras**, in the official sense,
with the natural degrees of the generators. -/
theorem tameEquiv_iff {ι : Type*} [DecidableEq ι] [Fintype ι] {w : Weight R ι} {t t' : Twist R ι} :
    TameEquiv w t t' ↔
      ∃ F, IsTameIsomorphism (Gen.deg (ι := ι)) Gen.deg (t.diff w) (t'.diff w) F := by
  constructor
  · intro h
    obtain ⟨F, hF, hd⟩ := h.symm
    obtain ⟨l, hl, π, hπ, rfl⟩ := exists_elementary_prod hF
    refine ⟨_, π, (rename R π).toLinearMap ∘ₗ t.diff w ∘ₗ (rename R π.symm).toLinearMap, l.prod, hπ,
      fun p => ?_, isElementaryComposite_prod hl fun p => ?_, rfl⟩
    · change rename R π (t.diff w p) = rename R π (t.diff w (rename R π.symm (rename R π p)))
      rw [rename_symm_rename]
    · change l.prod (rename R π (t.diff w (rename R π.symm p))) = t'.diff w (l.prod p)
      have h' := hd (rename R π.symm p)
      rw [AlgHom.mul_apply, AlgHom.mul_apply] at h'
      rw [← h']
      simp
  · rintro ⟨F, σ, D₀, G, hσ, h₀, hG, -⟩
    obtain ⟨hG, hd⟩ := mem_tame_of_isElementaryComposite hG
    refine TameEquiv.symm ⟨G * rename R σ,
      mul_mem hG (IsPermMap.mem_tame ⟨σ, hσ, fun x => by simp⟩), fun p => ?_⟩
    have h := h₀ p
    change rename R σ (t.diff w p) = D₀ (rename R σ p) at h
    rw [AlgHom.mul_apply, AlgHom.mul_apply, h, hd]

/-- **The augmentable points are the points of the official augmentation set** with invertible
coordinates `λ`, `μ`, `U`, `V`, for a word that closes to a knot. -/
theorem mem_augmentationSet_iff_isAugmentablePoint {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) (lam μ U V : ℂˣ) :
    ![(lam : ℂ), μ, U, V] ∈ augmentationSet n w ↔
      IsAugmentablePoint lam μ U V (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  rw [mem_augmentationSet_iff]
  constructor
  · rintro ⟨-, lam', μ', U', V', h, h'⟩
    obtain rfl : lam = lam' := Units.ext (congrFun h 0)
    obtain rfl : μ = μ' := Units.ext (congrFun h 1)
    obtain rfl : U = U' := Units.ext (congrFun h 2)
    obtain rfl : V = V' := Units.ext (congrFun h 3)
    exact h'
  · exact fun h => ⟨hw, lam, μ, U, V, rfl, h⟩

end Published3.Links.KnotContact
