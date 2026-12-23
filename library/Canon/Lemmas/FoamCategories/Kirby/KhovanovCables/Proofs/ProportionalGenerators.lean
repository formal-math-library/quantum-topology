/-
Multilinear functors whose values lie in common spaces.
-/
import Canon.Lemmas.FoamCategories.Kirby.CablingTuples
import Canon.Lemmas.FurtherNotions.KirbyFixes.Signs

/-!
# Multilinear functors with values in common spaces

Let the values of two multilinear functors be embedded, with the same images, in spaces that do not
depend on the bidegrees and the shifts.  If each cup and each cap acts in both functors by multiples
of one map of these spaces, and so does each dot, by units that do not depend on the shifts, then
the functors are isomorphic: a cup followed by its cap goes to twice the identity, so the multiples
are zero only if the values are.

## Main results

* `FoamCat.KirbyColour.nonempty_iso_of_embeddings`.
-/

noncomputable section

open CategoryTheory
open Function (Injective)

namespace FoamCat.KirbyColour

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

variable {n : ℕ} {k : Type} [Field k] [CharZero k] {Φ Φ' : MultilinearFunctor k n}
  {t : Fin n → ℤ} {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {hj : j ≤ m i} {p : ℤ × ℤ}

/-- A value is zero if a cup followed by its cap goes to zero there. -/
theorem subsingleton_of_comp_eq_zero (h : Φ.toFunctor.map (cupAt t m i j hj) p ≫
      Φ.toFunctor.map (capAt t m i j hj) p = 0) :
    Subsingleton (Φ.toFunctor.obj (powers k t m) p) := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  have h2 := MultilinearFunctor.map_cupAt_capAt (Φ := Φ) t m i j hj p
  rw [Φ.toFunctor.map_comp] at h2
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h2.symm.trans h)) v
  simpa using this

/-- A cup goes to zero only where its source does. -/
theorem map_cupAt_eq_zero_iff : Φ.toFunctor.map (cupAt t m i j hj) p = 0 ↔
    Subsingleton (Φ.toFunctor.obj (powers k t m) p) :=
  ⟨fun h => subsingleton_of_comp_eq_zero (by rw [h, Limits.zero_comp]), fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero])⟩

/-- A cap goes to zero only where its target does. -/
theorem map_capAt_eq_zero_iff : Φ.toFunctor.map (capAt t m i j hj) p = 0 ↔
    Subsingleton (Φ.toFunctor.obj (powers k t m) p) :=
  ⟨fun h => subsingleton_of_comp_eq_zero (by rw [h, Limits.comp_zero]), fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩

variable {V : (Fin n → ℕ) → Type*} [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)]
  {a : ∀ t m p, Φ.toFunctor.obj (powers k t m) p →ₗ[k] V m}
  {b : ∀ t m p, Φ'.toFunctor.obj (powers k t m) p →ₗ[k] V m}

/-- **Multilinear functors with values in common spaces** are isomorphic, if cups and caps act by
multiples of the same maps and the dots on the first strands by multiples by units that do not
depend on the shifts. -/
theorem nonempty_iso_of_embeddings (ha : ∀ t m p, Injective (a t m p))
    (hb : ∀ t m p, Injective (b t m p))
    (hab : ∀ t m p, LinearMap.range (a t m p) = LinearMap.range (b t m p))
    (hcup : ∀ t m i j, ∀ hj : j ≤ m i, ∃ (U : V m →ₗ[k] V (addPair m i)) (x y : k), ∀ p,
      (∀ v, a t _ p (Φ.toFunctor.map (cupAt t m i j hj) p v) = x • U (a t m p v)) ∧
        ∀ v, b t _ p (Φ'.toFunctor.map (cupAt t m i j hj) p v) = y • U (b t m p v))
    (hcap : ∀ t m i j, ∀ hj : j ≤ m i, ∃ (U : V (addPair m i) →ₗ[k] V m) (x y : k), ∀ p,
      (∀ v, a t m p (Φ.toFunctor.map (capAt t m i j hj) p v) = x • U (a t _ p v)) ∧
        ∀ v, b t m p (Φ'.toFunctor.map (capAt t m i j hj) p v) = y • U (b t _ p v))
    (hdot : ∀ m i, ∀ h : 0 < m i, ∃ (U : V m →ₗ[k] V m) (c : kˣ), ∀ t p,
      (∀ v, a _ m p (Φ.toFunctor.map (dotAt t m ⟨i, ⟨0, h⟩⟩) p v) = (c : k) • U (a t m p v)) ∧
        ∀ v, b _ m p (Φ'.toFunctor.map (dotAt t m ⟨i, ⟨0, h⟩⟩) p v) = U (b t m p v)) :
    Nonempty (Φ.toFunctor ≅ Φ'.toFunctor) := by
  let e (t m) (p : ℤ × ℤ) : Φ.toFunctor.obj (powers k t m) p ≃ₗ[k]
      Φ'.toFunctor.obj (powers k t m) p :=
    LinearEquiv.ofInjective _ (ha t m p) ≪≫ₗ LinearEquiv.ofEq _ _ (hab t m p) ≪≫ₗ
      (LinearEquiv.ofInjective _ (hb t m p)).symm
  have he : ∀ t m p v, b t m p (e t m p v) = a t m p v := fun t m p v =>
    congrArg Subtype.val ((LinearEquiv.ofInjective _ (hb t m p)).apply_symm_apply
      (LinearEquiv.ofEq _ _ (hab t m p) (LinearEquiv.ofInjective _ (ha t m p) v)))
  let E (t m) : Φ.toFunctor.obj (powers k t m) ≅ Φ'.toFunctor.obj (powers k t m) :=
    GradedObject.isoMk _ _ fun p => (e t m p).toModuleIso
  have key : ∀ {t t' m m'} (f : powers k t m ⟶ powers k t' m') (c : k), (∀ p v,
      a t' m' p (Φ.toFunctor.map f p v) = c • b t' m' p (Φ'.toFunctor.map f p (e t m p v))) →
        Φ.toFunctor.map f ≫ (E t' m').hom = c • ((E t m).hom ≫ Φ'.toFunctor.map f) :=
    fun {t t' m m'} f c h => funext fun p => ModuleCat.hom_ext (LinearMap.ext fun v => hb _ _ _
      ((he _ _ _ _).trans ((h p v).trans (map_smul (b t' m' p) c _).symm)))
  have scale : ∀ {t t' m m'} (f : powers k t m ⟶ powers k t' m'),
      (∀ p, Φ.toFunctor.map f p = 0 ↔ Φ'.toFunctor.map f p = 0) →
      (∃ (U : V m →ₗ[k] V m') (x y : k), ∀ p,
        (∀ v, a t' m' p (Φ.toFunctor.map f p v) = x • U (a t m p v)) ∧
          ∀ v, b t' m' p (Φ'.toFunctor.map f p v) = y • U (b t m p v)) →
      ∃ c : kˣ, Φ.toFunctor.map f ≫ (E t' m').hom =
        (c : k) • ((E t m).hom ≫ Φ'.toFunctor.map f) := by
    rintro t t' m m' f h0 ⟨U, x, y, hU⟩
    by_cases h : ∀ p, Φ.toFunctor.map f p = 0
    · refine ⟨1, key f _ fun p v => ?_⟩
      rw [h p, (h0 p).1 (h p)]
      simp
    · have hx : x ≠ 0 := by
        rintro rfl
        exact h fun p => ModuleCat.hom_ext (LinearMap.ext fun v => ha _ _ _
          (((hU p).1 v).trans ((zero_smul _ _).trans (map_zero _).symm)))
      have hy : y ≠ 0 := by
        rintro rfl
        exact h fun p => (h0 p).2 (ModuleCat.hom_ext (LinearMap.ext fun v => hb _ _ _
          (((hU p).2 v).trans ((zero_smul _ _).trans (map_zero _).symm))))
      refine ⟨Units.mk0 (x / y) (div_ne_zero hx hy), key f _ fun p v => ?_⟩
      rw [(hU p).1, (hU p).2, he, smul_smul, Units.val_mk0, div_mul_cancel₀ _ hy]
  refine FurtherNotions.KirbyFixes.nonempty_iso_of_generatorMaps E
    (fun t m i j hj => scale _ (fun p => ?_) (hcup t m i j hj))
    (fun t m i j hj => scale _ (fun p => ?_) (hcap t m i j hj)) fun m i h => ?_
  · rw [map_cupAt_eq_zero_iff, map_cupAt_eq_zero_iff]
    exact (e t m p).toEquiv.subsingleton_congr
  · rw [map_capAt_eq_zero_iff, map_capAt_eq_zero_iff]
    exact (e t m p).toEquiv.subsingleton_congr
  · obtain ⟨U, c, hU⟩ := hdot m i h
    exact ⟨c, fun t => key _ c fun p v => by rw [(hU t p).1, (hU t p).2, he]⟩

end FoamCat.KirbyColour

end
