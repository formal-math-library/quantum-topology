/-
Gluing of the points of the group scheme `PGL_m`.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.ProjectiveLinear
import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.Algebraic

/-!
# Gluing of automorphisms of algebras of matrices

Let elements of a ring `R` generate the unit ideal.  Elements of the localisations of `R` at these
that agree wherever two of them can be compared come from an element of `R`.  So do automorphisms of
the algebras of matrices.

## Main statements

* `FockGoncharov.exists_algebraMap_eq`: functions to the localisations come from a function to `R`.
* `FockGoncharov.MatrixAut.exists_map_eq`: automorphisms come from an automorphism.
* `FockGoncharov.MatrixAut.eq_of_forall_map_eq`: jointly injective homomorphisms separate them.
-/

open CategoryTheory ComplementaryLemmas Matrix

noncomputable section

namespace FockGoncharov

variable {m : ℕ}

section Separated

variable {R : Type*} [CommRing R] {ι : Type*} {S : ι → Type*} [∀ t, CommRing (S t)]
  {φ : ∀ t, R →+* S t}

/-- Jointly injective homomorphisms separate automorphisms of the algebra of matrices. -/
theorem MatrixAut.eq_of_forall_map_eq (hφ : ∀ x y, (∀ t, φ t x = φ t y) → x = y)
    {e e' : MatrixAut m R} (h : ∀ t, map (φ t) e = map (φ t) e') : e = e' :=
  AlgEquiv.ext fun a => Matrix.ext fun i j => hφ _ _ fun t => by
    have h1 := map_apply_map (φ t) e a
    rw [h t, map_apply_map] at h1
    exact (congrFun (congrFun h1 i) j).symm

end Separated

variable {R : CommAlgCat.{0} ℚ} {s : Set R} (hs : Ideal.span s = ⊤)

include hs in
/-- Functions to localisations that agree wherever two of them can be compared come from a function
to the ring. -/
theorem exists_algebraMap_eq {T : Type*} (u : ∀ f : s, T → Localization.Away f.1)
    (hu : ∀ (f g : s) (S : CommAlgCat.{0} ℚ) (a : .of ℚ (Localization.Away f.1) ⟶ S)
      (b : .of ℚ (Localization.Away g.1) ⟶ S), toAway f.1 ≫ a = toAway g.1 ≫ b →
        ∀ t, a.hom (u f t) = b.hom (u g t)) :
    ∃ w : T → R, ∀ t (f : s), algebraMap R (Localization.Away f.1) (w t) = u f t := by
  have key (t : T) : ∃ r : R, ∀ f : s, algebraMap R (Localization.Away f.1) r = u f t := by
    refine (Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs
      (fun f => u f t) fun f g => ?_).exists
    let a : Localization.Away f.1 →+* Localization.Away (f * g : R) :=
      IsLocalization.Away.awayToAwayRight f.1 g.1
    let b : Localization.Away g.1 →+* Localization.Away (f * g : R) :=
      IsLocalization.Away.awayToAwayLeft g.1 f.1
    have hab (x : R) : a (algebraMap R _ x) = b (algebraMap R _ x) :=
      (IsLocalization.Away.awayToAwayRight_eq f.1 g.1 x).trans
        (IsLocalization.Away.awayToAwayLeft_eq g.1 f.1 x).symm
    exact hu f g (.of ℚ (Localization.Away (f * g : R))) (CommAlgCat.ofHom a.toRatAlgHom)
      (CommAlgCat.ofHom b.toRatAlgHom) (CommAlgCat.hom_ext (AlgHom.ext hab)) t
  exact Classical.skolem.1 key

include hs in
theorem eq_of_forall_algebraMap_eq (x y : R)
    (h : ∀ f : s, algebraMap R (Localization.Away f.1) x = algebraMap R (Localization.Away f.1) y) :
    x = y :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext h)

include hs in
/-- Endomorphisms of algebras of matrices over localisations, that agree wherever two of them can be
compared, come from an endomorphism. -/
theorem MatrixAut.exists_mapHom_eq
    (e : ∀ f : s, Matrix (Fin m) (Fin m) (Localization.Away f.1) →ₐ[Localization.Away f.1]
      Matrix (Fin m) (Fin m) (Localization.Away f.1))
    (he : ∀ (f g : s) (S : CommAlgCat.{0} ℚ) (a : .of ℚ (Localization.Away f.1) ⟶ S)
      (b : .of ℚ (Localization.Away g.1) ⟶ S), toAway f.1 ≫ a = toAway g.1 ≫ b →
        mapHom a.hom.toRingHom (e f) = mapHom b.hom.toRingHom (e g)) :
    ∃ e' : Matrix (Fin m) (Fin m) R →ₐ[R] Matrix (Fin m) (Fin m) R,
      ∀ (f : s) a, (e' a).map (algebraMap R (Localization.Away f.1)) =
        e f (a.map (algebraMap R (Localization.Away f.1))) := by
  obtain ⟨w, hw⟩ := exists_algebraMap_eq hs
    (T := Matrix (Fin m) (Fin m) R × Fin m × Fin m)
    (fun f t => e f (t.1.map (algebraMap R (Localization.Away f.1))) t.2.1 t.2.2)
    fun f g S a b hab t => by
      have h1 := mapHom_map a.hom.toRingHom (e f) (t.1.map (algebraMap R (Localization.Away f.1)))
      have h2 := mapHom_map b.hom.toRingHom (e g) (t.1.map (algebraMap R (Localization.Away g.1)))
      have h3 : (t.1.map (algebraMap R (Localization.Away f.1))).map a.hom.toRingHom =
          (t.1.map (algebraMap R (Localization.Away g.1))).map b.hom.toRingHom :=
        Matrix.ext fun i j => congrArg (fun c => c.hom (t.1 i j)) hab
      rw [he f g S a b hab, h3, h2] at h1
      exact (congrFun (congrFun h1 t.2.1) t.2.2).symm
  have key (f : s) (a : Matrix (Fin m) (Fin m) R) :
      (Matrix.of fun i j => w (a, i, j)).map (algebraMap R (Localization.Away f.1)) =
        e f (a.map (algebraMap R (Localization.Away f.1))) :=
    Matrix.ext fun i j => hw (a, i, j) f
  have hext {a b : Matrix (Fin m) (Fin m) R}
      (h : ∀ f : s, a.map (algebraMap R (Localization.Away f.1)) =
        b.map (algebraMap R (Localization.Away f.1))) : a = b :=
    Matrix.ext fun i j => eq_of_forall_algebraMap_eq hs _ _ fun f => congrFun (congrFun (h f) i) j
  refine ⟨AlgHom.ofLinearMap
    { toFun := fun a => Matrix.of fun i j => w (a, i, j)
      map_add' := fun a b => hext fun f => ?_
      map_smul' := fun c a => hext fun f => ?_ }
    (hext fun f => ?_) fun a b => hext fun f => ?_, key⟩
  · rw [Matrix.map_add _ (map_add _), key, key, key, Matrix.map_add _ (map_add _), map_add]
  · rw [RingHom.id_apply, Matrix.map_smul' _ _ _ (map_mul _), key, key,
      Matrix.map_smul' _ _ _ (map_mul _), map_smul]
  · refine (key f 1).trans ?_
    rw [Matrix.map_one _ (map_zero _) (map_one _), map_one]
  · refine (key f (a * b)).trans ?_
    rw [Matrix.map_mul, map_mul, ← key, ← key, ← Matrix.map_mul]
    rfl

include hs in
/-- Automorphisms of algebras of matrices over localisations, that agree wherever two of them can be
compared, come from an automorphism. -/
theorem MatrixAut.exists_map_eq (e : ∀ f : s, MatrixAut m (Localization.Away f.1))
    (he : ∀ (f g : s) (S : CommAlgCat.{0} ℚ) (a : .of ℚ (Localization.Away f.1) ⟶ S)
      (b : .of ℚ (Localization.Away g.1) ⟶ S), toAway f.1 ≫ a = toAway g.1 ≫ b →
        map a.hom.toRingHom (e f) = map b.hom.toRingHom (e g)) :
    ∃ e' : MatrixAut m R, ∀ f : s, map (algebraMap R (Localization.Away f.1)) e' = e f := by
  obtain ⟨u, hu⟩ := exists_mapHom_eq hs (fun f => (e f).toAlgHom) fun f g S a b hab =>
    congrArg AlgEquiv.toAlgHom (he f g S a b hab)
  obtain ⟨v, hv⟩ := exists_mapHom_eq hs (fun f => (e f).symm.toAlgHom) fun f g S a b hab =>
    congrArg (fun e : MatrixAut m S => e.symm.toAlgHom) (he f g S a b hab)
  have hext {a b : Matrix (Fin m) (Fin m) R}
      (h : ∀ f : s, a.map (algebraMap R (Localization.Away f.1)) =
        b.map (algebraMap R (Localization.Away f.1))) : a = b :=
    Matrix.ext fun i j => eq_of_forall_algebraMap_eq hs _ _ fun f => congrFun (congrFun (h f) i) j
  refine ⟨AlgEquiv.ofAlgHom u v (AlgHom.ext fun a => hext fun f => ?_)
    (AlgHom.ext fun a => hext fun f => ?_), fun f => ext_map (algebraMap R _) fun a => ?_⟩
  · refine (hu f (v a)).trans ?_
    rw [hv]
    exact (e f).apply_symm_apply _
  · refine (hv f (u a)).trans ?_
    rw [hu]
    exact (e f).symm_apply_apply _
  · exact (map_apply_map _ _ a).trans (hu f a)

end FockGoncharov
