import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.DiscreteSegal

/-!
# The Segal condition from its cases `(m, 1)`

Homotopy fibre products in the path-space model are associative up to isomorphism, and from
this one gets a pasting lemma for homotopy pullback squares of Kan complexes. Applied to a
simplicial space with Kan levels it shows that the squares of the Segal condition for all pairs
`(m, n)` are homotopy pullback squares as soon as those for the pairs `(m, 1)` are.

## Main statements

* `HigherCat.hoPullback.assocHom`, `HigherCat.hoPullback.assocInv`: the two rebracketing maps
  between `A ×ʰ_B (C ×ʰ_D E)` and `(A ×ʰ_B C) ×ʰ_D E`, inverse to each other.
* `HigherCat.isWeakEquivalence_hoPullback_lift_of_assoc`: the pasting lemma.
* `HigherCat.isHomotopyPullback_subinterval_of_forall_one`: the Segal squares `(m, n)` from the
  Segal squares `(m, 1)`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace HigherCat

section assoc

variable {A B C D E : SSet.{u}} (f : A ⟶ B) (g : C ⟶ B) (h : C ⟶ D) (k : E ⟶ D)

/-- Rebracketing of iterated homotopy fibre products, from `A ×ʰ_B (C ×ʰ_D E)` to
`(A ×ʰ_B C) ×ʰ_D E`: both consist of a simplex of `A`, one of `C`, one of `E`, a path in `B`
and a path in `D`. -/
noncomputable def hoPullback.assocHom :
    hoPullback f (hoPullback.fst h k ≫ g) ⟶ hoPullback (hoPullback.snd f g ≫ h) k :=
  hoPullback.mk
    (hoPullback.mk (hoPullback.fst _ _) (hoPullback.snd _ _ ≫ hoPullback.fst h k)
      (hoPullback.path _ _) (hoPullback.condition₀ _ _)
      (by rw [Category.assoc, hoPullback.condition₁]))
    (hoPullback.snd _ _ ≫ hoPullback.snd h k)
    (hoPullback.snd _ _ ≫ hoPullback.path h k)
    (by rw [hoPullback.mk_snd_assoc, Category.assoc, hoPullback.condition₀, Category.assoc])
    (by rw [Category.assoc, hoPullback.condition₁, Category.assoc])

/-- Rebracketing of iterated homotopy fibre products, from `(A ×ʰ_B C) ×ʰ_D E` to
`A ×ʰ_B (C ×ʰ_D E)`. -/
noncomputable def hoPullback.assocInv :
    hoPullback (hoPullback.snd f g ≫ h) k ⟶ hoPullback f (hoPullback.fst h k ≫ g) :=
  hoPullback.mk (hoPullback.fst _ _ ≫ hoPullback.fst f g)
    (hoPullback.mk (hoPullback.fst _ _ ≫ hoPullback.snd f g) (hoPullback.snd _ _)
      (hoPullback.path _ _)
      (by rw [Category.assoc, hoPullback.condition₀])
      (hoPullback.condition₁ _ _))
    (hoPullback.fst _ _ ≫ hoPullback.path f g)
    (by rw [Category.assoc, hoPullback.condition₀, Category.assoc])
    (by rw [hoPullback.mk_fst_assoc, Category.assoc, hoPullback.condition₁, Category.assoc])

/-- The two rebracketing maps of iterated homotopy fibre products are inverse to each other. -/
theorem hoPullback.assocHom_assocInv :
    hoPullback.assocHom f g h k ≫ hoPullback.assocInv f g h k = 𝟙 _ := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp [hoPullback.assocHom, hoPullback.assocInv]
  · refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [hoPullback.assocHom, hoPullback.assocInv]
  · simp [hoPullback.assocHom, hoPullback.assocInv]

/-- The two rebracketing maps of iterated homotopy fibre products are inverse to each other. -/
theorem hoPullback.assocInv_assocHom :
    hoPullback.assocInv f g h k ≫ hoPullback.assocHom f g h k = 𝟙 _ := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [hoPullback.assocHom, hoPullback.assocInv]
  · simp [hoPullback.assocHom, hoPullback.assocInv]
  · simp [hoPullback.assocHom, hoPullback.assocInv]

/-- Rebracketing an iterated homotopy fibre product is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_assocHom :
    IsWeakEquivalence (hoPullback.assocHom f g h k) :=
  isWeakEquivalence_of_homotopyInverse _ (hoPullback.assocInv f g h k)
    (by rw [hoPullback.assocHom_assocInv]) (by rw [hoPullback.assocInv_assocHom])

end assoc

section pasting

variable {A B C P Q R Z : SSet.{u}}

/-- Pasting of homotopy pullback squares of Kan complexes. Let `P` be the homotopy fibre product
of `A` and `B` over `Z`, let `Q` be that of `B` and `C`, and let `R` be that of `P` and `C`,
along the maps `lA`, `fB`, `lB`, `fC` to `Z` and the induced ones. Then `R` is also the
homotopy fibre product of `A` and `Q`. -/
theorem isWeakEquivalence_hoPullback_lift_of_assoc [SSet.KanComplex A] [SSet.KanComplex B]
    [SSet.KanComplex C] [SSet.KanComplex P] [SSet.KanComplex Q] [SSet.KanComplex Z]
    {lA : A ⟶ Z} {fB lB : B ⟶ Z} {fC : C ⟶ Z} {lP : P ⟶ Z} {fQ : Q ⟶ Z}
    {pA : P ⟶ A} {pB : P ⟶ B} {qB : Q ⟶ B} {qC : Q ⟶ C}
    {rP : R ⟶ P} {rC : R ⟶ C} {rA : R ⟶ A} {rQ : R ⟶ Q}
    {wP : pA ≫ lA = pB ≫ fB} {wQ : qB ≫ lB = qC ≫ fC} {wR : rP ≫ lP = rC ≫ fC}
    (hP : IsWeakEquivalence (hoPullback.lift wP)) (hQ : IsWeakEquivalence (hoPullback.lift wQ))
    (hR : IsWeakEquivalence (hoPullback.lift wR))
    (hlP : lP = pB ≫ lB) (hfQ : fQ = qB ≫ fB)
    (e₁ : rA = rP ≫ pA) (e₂ : rQ ≫ qB = rP ≫ pB) (e₃ : rQ ≫ qC = rC)
    (w : rA ≫ lA = rQ ≫ fQ) : IsWeakEquivalence (hoPullback.lift w) := by
  subst hlP hfQ
  have := kanComplex_hoPullback lA fB
  have := kanComplex_hoPullback lB fC
  have hT := isWeakEquivalence_hoPullback_map (α := 𝟙 A) (β := hoPullback.lift wQ)
    (isWeakEquivalence_id A) hQ (f' := lA) (g' := qB ≫ fB) (f := lA)
    (g := hoPullback.fst lB fC ≫ fB) (by simp) (by simp)
  have hU := isWeakEquivalence_hoPullback_map (α := hoPullback.lift wP) (β := 𝟙 C) hP
    (isWeakEquivalence_id C) (f' := pB ≫ lB) (g' := fC) (f := hoPullback.snd lA fB ≫ lB)
    (g := fC) (by simp) (by simp)
  have e : hoPullback.lift w ≫ hoPullback.map (𝟙 A) (hoPullback.lift wQ) (𝟙 Z) (by simp)
        (by simp) ≫ hoPullback.assocHom lA fB lB fC =
      hoPullback.lift wR ≫ hoPullback.map (hoPullback.lift wP) (𝟙 C) (𝟙 Z) (by simp)
        (by simp) := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [hoPullback.assocHom, e₁]
      · simp [hoPullback.assocHom, e₂]
      · simp [hoPullback.assocHom, e₁]
    · simp [hoPullback.assocHom, e₃]
    · simp [hoPullback.assocHom, reassoc_of% e₂]
  exact IsWeakEquivalence.of_comp_right (hT.comp (isWeakEquivalence_hoPullback_assocHom _ _ _ _))
    (e ▸ hR.comp hU)

end pasting

section segal

open SimplexCategory

variable (S : SimplicialObject SSet.{u})

/-- The Segal squares for all pairs `(m, n)` follow from those for the pairs `(m, 1)`. Let `S`
be a simplicial space whose levels are Kan complexes, such that for every `m` level `m + 1` is
the homotopy fibre product of level `m` and level `1` over level `0`, along the last vertex of
the front `m`-face and the first vertex of the last edge. Then for all `m` and `n` level `m + n`
is the homotopy fibre product of the levels `m` and `n` over level `0`. -/
theorem isHomotopyPullback_subinterval_of_forall_one (hS : ∀ m : ℕ, SSet.KanComplex (S _⦋m⦌))
    (h : ∀ m : ℕ, IsHomotopyPullback
      (S.map (subinterval (n := m + 1) 0 m (by omega)).op)
      (S.map (subinterval (n := m + 1) m 1 le_rfl).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)) (m n : ℕ) :
    IsHomotopyPullback
      (S.map (subinterval (n := m + n) 0 m (by omega)).op)
      (S.map (subinterval (n := m + n) m n le_rfl).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := by
  induction n generalizing m with
  | zero =>
    have key : ∀ (a : S _⦋m + 0⦌ ⟶ S _⦋m⦌) (b : S _⦋m + 0⦌ ⟶ S _⦋0⦌) (g : S _⦋0⦌ ⟶ S _⦋0⦌),
        a = 𝟙 _ → b = S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op → g = 𝟙 _ →
        IsHomotopyPullback a b (S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) g := by
      rintro a b g rfl rfl rfl
      have := hS m
      have := hS 0
      exact .of_isWeakEquivalence_lift (by simp) (isWeakEquivalence_hoPullback_lift_id _)
    refine key _ _ _ ?_ ?_ ?_
    · have e : subinterval (n := m + 0) 0 m (by omega) = 𝟙 ⦋m⦌ := by
        ext i : 3
        rfl
      rw [e]
      exact S.map_id _
    · have e : subinterval (n := m + 0) m 0 le_rfl =
          SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) := by
        ext i : 3
        apply Fin.ext
        simp [subinterval, SimplexCategory.mkHom]
      rw [e]
    · rw [hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)]
      exact S.map_id _
  | succ n ih =>
    have := hS 0
    have := hS 1
    have := hS m
    have := hS n
    have := hS (m + n)
    have := hS (n + 1)
    have hP := (ih m).isWeakEquivalence_lift
    have hQ := (h n).isWeakEquivalence_lift
    have hR := (h (m + n)).isWeakEquivalence_lift
    refine .of_isWeakEquivalence_lift (map_subinterval_comp_map_const S m (n + 1)) ?_
    refine isWeakEquivalence_hoPullback_lift_of_assoc hP hQ hR ?_ ?_ ?_ ?_ ?_ _
    · rw [← Functor.map_comp, ← op_comp]
      congr 2
      ext i : 3
      apply Fin.ext
      change m + n = n + m
      omega
    · rw [← Functor.map_comp, ← op_comp]
      congr 2
    · rw [← Functor.map_comp, ← op_comp]
      congr 2
    · rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp]
      congr 2
    · rw [← Functor.map_comp, ← op_comp]
      congr 2
      ext i : 3
      apply Fin.ext
      change (i : ℕ) + n + m = i + (m + n)
      omega

end segal

end HigherCat
