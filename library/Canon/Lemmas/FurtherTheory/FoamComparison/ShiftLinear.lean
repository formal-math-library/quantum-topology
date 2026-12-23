/-
The quantum shifts of the completed categorified quantum group are linear.
-/
import Canon.Lemmas.FoamCategories.Invariance.GlExtremal
import Canon.Lemmas.FoamCategories.Invariance.KilledWords
import Canon.Lemmas.FoamCategories.Invariance.ShiftComposite

/-!
# Linearity of the quantum shifts

* `FurtherTheory.FoamComparison.translationKar_map_smul`: translating formal sums of shifted
  1-morphisms and their images of idempotents is linear.
* `FurtherTheory.FoamComparison.killedShiftFunctor_map_smul`: so are the quantum shifts of `gl_m`
  modulo the unbounded weights.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody Idempotents FoamCat

noncomputable section

namespace FurtherTheory.FoamComparison

section Generic

variable {K : Type w} [Field K]

/-- A functor from a quotient by objects is linear if its restriction is. -/
theorem liftObjectQuotient_map_smul {C : Type*} [Category C] [Preadditive C] [Linear K C]
    {D : Type*} [Category D] [Preadditive D] [Linear K D] {Z : ObjectProperty C} (F : C ⥤ D)
    [F.Additive] (h0 : ∀ z, Z z → 𝟙 (F.obj z) = 0)
    (hF : ∀ (X Y : C) (r : K) (f : X ⟶ Y), F.map (r • f) = r • F.map f) (r : K)
    {X Y : ObjectQuotient Z} (f : X ⟶ Y) :
    (liftObjectQuotient F h0).map (r • f) = r • (liftObjectQuotient F h0).map f := by
  obtain ⟨f, rfl⟩ := (objectQuotientFunctor Z).map_surjective f
  rw [← Functor.map_smul]
  exact hF _ _ r f

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear K (a ⟶ b)] [Grading B]
  (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : K) {x : f ⟶ g},
    x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)

/-- The translations of the completed categories of shifted 1-morphisms are linear. -/
theorem translationKar_map_smul (a b : Shifted B) (t : ℤ) (r : K) {P R : Karoubi (Mat_ (a ⟶ b))}
    (f : P ⟶ R) :
    letI := completedHomLinear hdeg a b
    (translationKar a b t).map (r • f) = r • (translationKar a b t).map f :=
  Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun _ _ => Subtype.ext rfl)

end Generic

section Quantum

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {C : QuantumGroup.CartanDatum I}
  {hα : ∀ i j, h i (α j) = C.cartan i j} {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}

/-- The quantum shifts of the completed categorified quantum group are linear. -/
theorem completedShift_map_smul (a b : X) (t : ℤ) (r : k) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) a b
    ∀ {P R : Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c a) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c b)))} (f : P ⟶ R),
    (U.completedShift k α h Q c C hα hQ0 hQ a b t).map (r • f) =
      r • (U.completedShift k α h Q c C hα hQ0 hQ a b t).map f := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro P R f
  exact translationKar_map_smul (B := U k α h Q c)
    (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx) _ _ t r f

/-- The quantum shifts are linear modulo killed weights. -/
theorem killedShift_map_smul (bad : Set X) (a b : X) (t : ℤ) (r : k) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) a b
    ∀ {P R : KilledHom (k := k) (α := α) (h := h) (Q := Q) (c := c) bad a b} (f : P ⟶ R),
    (killedShift (C := C) (hα := hα) (hQ0 := hQ0) (hQ := hQ) bad a b t).map (r • f) =
      r • (killedShift (C := C) (hα := hα) (hQ0 := hQ0) (hQ := hQ) bad a b t).map f := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) a b
  intro P R f
  let S := U.completedShift k α h Q c C hα hQ0 hQ a b t
  let F := killedFunctor (k := k) (α := α) (h := h) (Q := Q) (c := c) bad a b
  exact liftObjectQuotient_map_smul (S ⋙ F) _ (fun P R r f =>
    (congrArg F.map (completedShift_map_smul a b t r f)).trans (F.map_smul r (S.map f))) r f

end Quantum

variable {k : Type u} [Field k] {n m : ℕ}

/-- The quantum shifts of `gl_m` are linear modulo the unbounded weights. -/
theorem killedShiftFunctor_map_smul {lam mu : Fin m → ℤ} (t : ℤ)
    {X Z : killedWeight (k := k) n lam ⟶ killedWeight n mu} (r : k) (f : X ⟶ Z) :
    (killedShiftFunctor n lam mu t).map (r • f) = r • (killedShiftFunctor n lam mu t).map f :=
  killedShift_map_smul (C := QuantumGroup.glCartan m)
    (hα := fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
    (hQ0 := fun i => glQ_self k i) (hQ := glQ_isWeightedHomogeneous k) _ lam mu t r f

end FurtherTheory.FoamComparison

end
