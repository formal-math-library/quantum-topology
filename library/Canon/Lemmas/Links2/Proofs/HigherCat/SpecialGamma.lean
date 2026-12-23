import Canon.CobordismProgram.Excision.Proofs.ConstantTarget
import Canon.HigherCat.SpecialGamma
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Special Γ-spaces

The proofs ask of a special Γ-space that the map from its value at `⟨m⟩` to the `m`-th power of its
value at `⟨1⟩` is a weak equivalence for all `m`. The official notion compares the value at
`⟨k + l⟩` with the product of those at `⟨k⟩` and `⟨l⟩`. The two conditions are equivalent for all
Γ-spaces; the proofs also ask the values to be Kan complexes.

## Main results

* `Published2.Links.HigherCat.isSpecialGamma_iff`
* `Published2.Links.HigherCat.isSegalSpecial_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open _root_.HigherCat

noncomputable section

namespace Published2.Links.HigherCat

/-- Keeping the first `k` elements and then the `i`-th of them keeps the `i`-th element. -/
theorem collapseLeft_segalMorphism (k l : ℕ) (i : Fin k) :
    SegalGamma.collapseLeft k l ≫ SegalGamma.segalMorphism k i =
      SegalGamma.segalMorphism (k + l) (i.castAdd l) := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j => ?_))
  change (if (if h : j.val ≤ k then (⟨j.val, Nat.lt_succ_of_le h⟩ : Fin (k + 1)) else 0).val =
    i.succ.val then 1 else 0 : Fin 2) = if j.val = (i.castAdd l).succ.val then 1 else 0
  have := i.2
  congr 1
  split_ifs
  · rfl
  · simp
    omega

/-- Keeping the last `l` elements and then the `i`-th of them keeps the element `k + i`. -/
theorem collapseRight_segalMorphism (k l : ℕ) (i : Fin l) :
    SegalGamma.collapseRight k l ≫ SegalGamma.segalMorphism l i =
      SegalGamma.segalMorphism (k + l) (i.natAdd k) := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j => ?_))
  change (if (if h : k < j.val then (⟨j.val - k, by omega⟩ : Fin (l + 1)) else 0).val =
    i.succ.val then 1 else 0 : Fin 2) = if j.val = (i.natAdd k).succ.val then 1 else 0
  congr 1
  split_ifs <;> simp <;> omega

/-- A power with `k + l` factors is the product of one with `k` and one with `l` factors. -/
instance isIso_lift_pi (W : SSet.{u}) (k l : ℕ) :
    IsIso (lift (Pi.lift fun i : Fin k => Pi.π (fun _ : Fin (k + l) => W) (i.castAdd l))
      (Pi.lift fun i : Fin l => Pi.π (fun _ : Fin (k + l) => W) (i.natAdd k))) := by
  refine ⟨Pi.lift fun i => Fin.addCases (fun i => fst _ _ ≫ Pi.π (fun _ : Fin k => W) i)
    (fun i => snd _ _ ≫ Pi.π (fun _ : Fin l => W) i) i, Pi.hom_ext _ _ fun i => ?_,
    CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => ?_)
      (Pi.hom_ext _ _ fun i => ?_)⟩
  · refine i.addCases (fun i => ?_) fun i => ?_ <;> simp
  · simp
  · simp

variable (X : SegalGamma ⥤ SSet.{u})

/-- The map from the value at `⟨m⟩` to the `m`-th power of the value at `⟨1⟩`. -/
abbrev segalMap (m : ℕ) : X.obj m ⟶ ∏ᶜ fun _ : Fin m => X.obj (1 : ℕ) :=
  Pi.lift fun i : Fin m => X.map (SegalGamma.segalMorphism m i)

/-- The map to the power with `k + l` factors splits into the ones with `k` and `l` factors. -/
theorem segalMap_add (k l : ℕ) : segalMap X (k + l) ≫
    lift (Pi.lift fun i : Fin k => Pi.π (fun _ : Fin (k + l) => X.obj (1 : ℕ)) (i.castAdd l))
      (Pi.lift fun i : Fin l => Pi.π (fun _ : Fin (k + l) => X.obj (1 : ℕ)) (i.natAdd k)) =
    lift (X.map (SegalGamma.collapseLeft k l)) (X.map (SegalGamma.collapseRight k l)) ≫
      (segalMap X k ⊗ₘ segalMap X l) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => ?_)
    (Pi.hom_ext _ _ fun i => ?_)
  · simp [← collapseLeft_segalMorphism, segalMap]
  · simp [← collapseRight_segalMorphism, segalMap]

variable {X}

/-- If the maps to the `k`-th and the `l`-th power are weak equivalences, then the one to the power
with `k + l` factors is a weak equivalence exactly when the value at `⟨k + l⟩` is equivalent to the
product of those at `⟨k⟩` and `⟨l⟩`. -/
theorem isWeakEquivalence_segalMap_add_iff {k l : ℕ} (hk : IsWeakEquivalence (segalMap X k))
    (hl : IsWeakEquivalence (segalMap X l)) : IsWeakEquivalence (segalMap X (k + l)) ↔
      IsWeakEquivalence
        (lift (X.map (SegalGamma.collapseLeft k l)) (X.map (SegalGamma.collapseRight k l))) := by
  have h := (hk.tensor_right _).comp (hl.tensor_left _)
  rw [← tensorHom_def] at h
  have hs := segalMap_add X k l
  exact ⟨fun hkl => h.of_comp_right (hs ▸ hkl.comp (isWeakEquivalence_of_isIso _)),
    fun hkl => (isWeakEquivalence_of_isIso _).of_comp_right (hs.symm ▸ hkl.comp h)⟩

/-- The map to the power with one factor is a weak equivalence. -/
theorem isWeakEquivalence_segalMap_one : IsWeakEquivalence (segalMap X 1) := by
  have h : SegalGamma.segalMorphism 1 0 = 𝟙 (show SegalGamma from (1 : ℕ)) := by
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j => ?_))
    revert j
    decide
  have e : segalMap X 1 ≫ (productUniqueIso fun _ : Fin 1 => X.obj (1 : ℕ)).hom = 𝟙 _ :=
    (Pi.lift_π _ _).trans ((congrArg X.map h).trans (X.map_id _))
  exact (isWeakEquivalence_of_isIso _).of_comp_right (e ▸ isWeakEquivalence_id _)

/-- The map to the power with no factor is a weak equivalence exactly when the value at `⟨0⟩` is
weakly contractible. -/
theorem isWeakEquivalence_segalMap_zero_iff : IsWeakEquivalence (segalMap X 0) ↔
    IsWeakEquivalence (toUnit (X.obj (0 : ℕ))) := by
  have : IsIso (toUnit (∏ᶜ fun _ : Fin 0 => X.obj (1 : ℕ))) :=
    ⟨Pi.lift fun i => i.elim0, Pi.hom_ext _ _ fun i => i.elim0, toUnit_unique _ _⟩
  rw [← toUnit_unique (segalMap X 0 ≫ toUnit _) (toUnit (X.obj (0 : ℕ)))]
  exact ⟨fun h => h.comp (isWeakEquivalence_of_isIso _),
    fun h => (isWeakEquivalence_of_isIso _).of_comp_right h⟩

/-- **The two special conditions agree.** A Γ-space is special in the official sense exactly when,
for all `m`, the map from its value at `⟨m⟩` to the `m`-th power of its value at `⟨1⟩` is a weak
equivalence. -/
theorem isSpecialGamma_iff : IsSpecialGamma X ↔ ∀ m, IsWeakEquivalence (segalMap X m) := by
  refine ⟨fun h m => ?_, fun h => ⟨fun k l => (isWeakEquivalence_segalMap_add_iff (h k) (h l)).1
    (h (k + l)), isWeakEquivalence_segalMap_zero_iff.1 (h 0)⟩⟩
  induction m with
  | zero => exact isWeakEquivalence_segalMap_zero_iff.2 h.2
  | succ m ih =>
    exact (isWeakEquivalence_segalMap_add_iff ih isWeakEquivalence_segalMap_one).2 (h.1 m 1)

/-- **Special Γ-spaces in the sense of the proofs** are the official special Γ-spaces whose values
are Kan complexes. -/
theorem isSegalSpecial_iff {D : SegalGamma ⥤ SSet.{0}} : CobordismProgram.IsSegalSpecial D ↔
    (∀ m, SSet.KanComplex (D.obj m)) ∧ IsSpecialGamma D :=
  ⟨fun h => ⟨h.kan, isSpecialGamma_iff.2 h.segal⟩, fun h => ⟨h.1, isSpecialGamma_iff.1 h.2⟩⟩

end Published2.Links.HigherCat
