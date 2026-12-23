/-
Morphisms of tuples under functors that are linear in each variable.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves

/-!
# Tuples of morphisms under a multilinear functor

Under a functor that is linear in each variable a morphism of tuples that is a scalar multiple of
the identity in one place and the identity in the others goes to that multiple of the identity,
and one that is zero in one place to zero. So a cup followed by its cap goes to twice the identity,
two dots on one strand to zero.
-/

noncomputable section

open CategoryTheory

namespace FoamCat.KirbyColour

variable {n : ℕ} {k : Type} [Field k] {Φ : MultilinearFunctor k n}

/-- The components of an identification of equal tuples. -/
theorem eqToHom_component {X Y : Fin n → ShiftedDottedTL k} (e : X = Y) (l : Fin n) :
    (eqToHom e : X ⟶ Y) l = eqToHom (congrFun e l) := by
  subst e; rfl

/-- Identifications around a multiple of the identity cancel. -/
theorem conj_smul_id {X Y Z : ShiftedDottedTL k} (c : k) (e₁ : X = Y) (e₂ : Y = Z) (e₃ : Z = Y)
    (e₄ : Y = X) : eqToHom e₁ ≫ (eqToHom e₂ ≫ (c • 𝟙 Z) ≫ eqToHom e₃) ≫ eqToHom e₄ = c • 𝟙 X := by
  subst e₁ e₂
  simp

/-- Identifications around an identity cancel. -/
theorem conj_id {X Y Z : ShiftedDottedTL k} (e₁ : X = Y) (e₂ : Y = Z) (e₃ : Z = Y) (e₄ : Y = X) :
    eqToHom e₁ ≫ (eqToHom e₂ ≫ 𝟙 Z ≫ eqToHom e₃) ≫ eqToHom e₄ = 𝟙 X := by
  subst e₁ e₂
  simp

namespace MultilinearFunctor

/-- A morphism that is zero in a variable goes to zero. -/
theorem map_zero_variable (i : Fin n) (X : {j : Fin n // j ≠ i} → ShiftedDottedTL k)
    {A B : ShiftedDottedTL k} (p : ℤ × ℤ) :
    (Prod.sectR X _ ⋙ colourInsert i ⋙ Φ.toFunctor).map (0 : A ⟶ B) p = 0 := by
  have h := Φ.map_smul_add i X (1 : k) (0 : A ⟶ B) 0 p
  rw [one_smul, one_smul, add_zero] at h
  exact (left_eq_add.1 h)

/-- Scalars come out of each variable. -/
theorem map_smul_variable (i : Fin n) (X : {j : Fin n // j ≠ i} → ShiftedDottedTL k)
    {A B : ShiftedDottedTL k} (c : k) (f : A ⟶ B) (p : ℤ × ℤ) :
    (Prod.sectR X _ ⋙ colourInsert i ⋙ Φ.toFunctor).map (c • f) p =
      c • (Prod.sectR X _ ⋙ colourInsert i ⋙ Φ.toFunctor).map f p := by
  have h := Φ.map_smul_add i X c f 0 p
  rwa [add_zero, map_zero_variable, add_zero] at h

/-- A tuple that is `c` times the identity in the place `i` and the identity elsewhere goes to
`c` times the identity. -/
theorem map_scalar {P : Fin n → ShiftedDottedTL k}
    (i : Fin n) (c : k) (f : P ⟶ P) (hi : f i = c • 𝟙 (P i)) (hl : ∀ l, l ≠ i → f l = 𝟙 (P l))
    (p : ℤ × ℤ) : Φ.toFunctor.map f p = c • 𝟙 (Φ.toFunctor.obj P p) := by
  let F := Prod.sectR (fun l : {l // l ≠ i} => P l.1) (ShiftedDottedTL k) ⋙ colourInsert i
  have hP : F.obj (P i) = P := by
    funext l
    show (if h : l = i then CategoryTheory.Prod.snd _ _ else _).obj _ = _
    split_ifs with hl' <;> simp [hl']
  have hf : f = eqToHom hP.symm ≫ F.map (c • 𝟙 (P i)) ≫ eqToHom hP := by
    funext l
    show f l = (eqToHom hP.symm : P ⟶ F.obj (P i)) l ≫
      (if h : l = i then CategoryTheory.Prod.snd _ _ else _).map _ ≫
        (eqToHom hP : F.obj (P i) ⟶ P) l
    rw [eqToHom_component, eqToHom_component]
    by_cases hl' : l = i
    · subst hl'
      rw [Functor.congr_hom (dif_pos rfl) ((Prod.sectR _ _).map (c • 𝟙 (P l))), hi]
      exact (conj_smul_id c _ _ _ _).symm
    · rw [Functor.congr_hom (dif_neg hl') ((Prod.sectR _ _).map (c • 𝟙 (P i))), hl l hl']
      exact (conj_id (Z := P l) _ _ _ _).symm
  have key : Φ.toFunctor.map (F.map (c • 𝟙 (P i))) p = c • 𝟙 (Φ.toFunctor.obj (F.obj (P i)) p) := by
    refine (map_smul_variable (Φ := Φ) i _ c (𝟙 (P i)) p).trans ?_
    rw [CategoryTheory.Functor.map_id]
    rfl
  have : ∀ {Q} (e : F.obj (P i) = Q), Φ.toFunctor.map (eqToHom e.symm ≫ F.map (c • 𝟙 (P i)) ≫ eqToHom e) p =
      c • 𝟙 (Φ.toFunctor.obj Q p) := by
    rintro Q rfl
    simpa using key
  rw [hf]
  exact this hP

/-- A tuple that is zero in one place goes to zero. -/
theorem map_zero_component 
    {P Q : Fin n → ShiftedDottedTL k} (i : Fin n) (f : P ⟶ Q) (hi : f i = 0) (p : ℤ × ℤ) :
    Φ.toFunctor.map f p = 0 := by
  let e : Q ⟶ Q := fun l => if l = i then 0 else 𝟙 (Q l)
  have hfe : f = f ≫ e := by
    funext l
    show f l = f l ≫ e l
    by_cases hl : l = i
    · subst hl; simp [e, hi]
    · simp [e, hl]
  rw [hfe, Φ.toFunctor.map_comp]
  show Φ.toFunctor.map f p ≫ Φ.toFunctor.map e p = 0
  rw [map_scalar (Φ := Φ) i 0 e (by simp [e]) (fun l hl => by simp [e, hl]) p, zero_smul,
    Limits.comp_zero]

/-- A cup followed by its cap goes to twice the identity. -/
theorem map_cupAt_capAt (t : Fin n → ℤ)
    (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (hj : j ≤ m i) (p : ℤ × ℤ) :
    Φ.toFunctor.map (cupAt t m i j hj ≫ capAt t m i j hj) p = (2 : k) • 𝟙 (Φ.toFunctor.obj (powers k t m) p) := by
  refine map_scalar (Φ := Φ) i 2 _ ?_ (fun l hl => ?_) p
  · show cupAt t m i j hj i ≫ capAt t m i j hj i = _
    simp only [cupAt, capAt, dif_pos]
    apply Subtype.ext
    exact DottedTL.cup_cap_self rfl rfl (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod, addPair]; omega) (by simp [DottedTLGen.dom, addPair]; omega)
      (by simp [DottedTLGen.cod]; omega)
  · show cupAt t m i j hj l ≫ capAt t m i j hj l = _
    simp only [cupAt, capAt, dif_neg hl, eqToHom_trans, eqToHom_refl]

/-- Two dots on one strand go to zero. -/
theorem map_dotAt_dotAt (t : Fin n → ℤ)
    (m : Fin n → ℕ) (a : Parallel m) (p : ℤ × ℤ) :
    Φ.toFunctor.map (dotAt t m a ≫ dotAt (t - Pi.single a.1 2) m a) p = 0 := by
  refine map_zero_component (Φ := Φ) a.1 _ ?_ p
  show dotAt t m a a.1 ≫ dotAt (t - Pi.single a.1 2) m a a.1 = 0
  simp only [dotAt, dif_pos]
  apply Subtype.ext
  exact DottedTL.dot_dot_self (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega)

end MultilinearFunctor

end FoamCat.KirbyColour

end
