import Canon.Lemmas.HigherCat.LoopClasses

/-!
# Homotopy cartesian squares with contractible sides

A square of Kan complexes whose corner maps by a weak equivalence to the homotopy fibre product
of weakly contractible sides identifies the path components of the corner with those of the loops
of the base, the chosen point going to the constant loop, naturally in maps of squares.

## Main definitions and results

* `HigherCat.squareLoopsEquiv`, `HigherCat.squareLoopsEquiv_mk`,
  `HigherCat.squareLoopsEquiv_map`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

variable {A L R M : SSet.{u}}

variable {a : A ⟶ L} {b : A ⟶ R} {f : L ⟶ M} {g : R ⟶ M}

/-- The loops at the image of a point of the corner, in the homotopy fibre product of the
sides. -/
def loopsToSides (w : a ≫ f = b ≫ g) (z : Δ[0] ⟶ A) {q : Δ[0] ⟶ M} (hq : z ≫ a ≫ f = q) :
    hoPullback q q ⟶ hoPullback f g :=
  hoPullback.map (z ≫ a) (z ≫ b) (𝟙 M) (by simp [← hq]) (by simp [← hq, w])

/-- The constant loop goes to the image of the point. -/
theorem lift_loopsToSides (w : a ≫ f = b ≫ g) (z : Δ[0] ⟶ A) {q : Δ[0] ⟶ M}
    (hq : z ≫ a ≫ f = q) :
    hoPullback.lift (f := q) (g := q) (rfl : 𝟙 _ ≫ q = 𝟙 _ ≫ q) ≫ loopsToSides w z hq =
      z ≫ hoPullback.lift w := by
  rw [loopsToSides, hoPullback.lift_map, hoPullback.comp_lift]
  exact hoPullback.lift_congr _ (Category.id_comp _) (Category.id_comp _)

variable [SSet.KanComplex L] [SSet.KanComplex R] [SSet.KanComplex M] (w : a ≫ f = b ≫ g)
  (hw : IsWeakEquivalence (hoPullback.lift w)) (hL : IsWeakEquivalence (toUnit L))
  (hR : IsWeakEquivalence (toUnit R))

/-- The path components of the corner are those of the loops of the base. -/
def squareLoopsEquiv (z : Δ[0] ⟶ A) {q : Δ[0] ⟶ M} (hq : z ≫ a ≫ f = q) :
    SSet.π₀ A ≃ SSet.π₀ (hoPullback q q) :=
  (Equiv.ofBijective _ hw.bijective_mapπ₀).trans
    (Equiv.ofBijective (SSet.mapπ₀ (loopsToSides w z hq))
      (isWeakEquivalence_loops_toHoPullback hL hR _ _).bijective_mapπ₀).symm

/-- What the bijection is. -/
theorem mapπ₀_loopsToSides_squareLoopsEquiv (z : Δ[0] ⟶ A) {q : Δ[0] ⟶ M} (hq : z ≫ a ≫ f = q)
    (c : SSet.π₀ A) :
    SSet.mapπ₀ (loopsToSides w z hq) (squareLoopsEquiv w hw hL hR z hq c) =
      SSet.mapπ₀ (hoPullback.lift w) c :=
  (Equiv.ofBijective (SSet.mapπ₀ (loopsToSides w z hq))
    (isWeakEquivalence_loops_toHoPullback hL hR _ _).bijective_mapπ₀).apply_symm_apply _

/-- **The point goes to the constant loop.** -/
theorem squareLoopsEquiv_mk (z : Δ[0] ⟶ A) {q : Δ[0] ⟶ M} (hq : z ≫ a ≫ f = q) :
    squareLoopsEquiv w hw hL hR z hq (SSet.π₀.mk (SSet.yonedaEquiv z)) =
      SSet.π₀.mk (constLoop q) := by
  refine (isWeakEquivalence_loops_toHoPullback hL hR _ _).bijective_mapπ₀.1
    ((mapπ₀_loopsToSides_squareLoopsEquiv w hw hL hR z hq _).trans ?_)
  change _ = SSet.mapπ₀ (loopsToSides w z hq) _
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
    lift_loopsToSides]

variable {A' L' R' M' : SSet.{u}} [SSet.KanComplex L'] [SSet.KanComplex R'] [SSet.KanComplex M']
  {a' : A' ⟶ L'} {b' : A' ⟶ R'} {f' : L' ⟶ M'} {g' : R' ⟶ M'} (w' : a' ≫ f' = b' ≫ g')
  (hw' : IsWeakEquivalence (hoPullback.lift w')) (hL' : IsWeakEquivalence (toUnit L'))
  (hR' : IsWeakEquivalence (toUnit R'))

/-- **The bijection is natural in maps of squares.** -/
theorem squareLoopsEquiv_map {ω : A ⟶ A'} {α : L ⟶ L'} {β : R ⟶ R'} {γ : M ⟶ M'}
    (ha : ω ≫ a' = a ≫ α) (hb : ω ≫ b' = b ≫ β) (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g')
    (z : Δ[0] ⟶ A) {q : Δ[0] ⟶ M} (hq : z ≫ a ≫ f = q) (z' : Δ[0] ⟶ A') (hz : z ≫ ω = z')
    {q' : Δ[0] ⟶ M'} (hq' : z' ≫ a' ≫ f' = q') (h : q ≫ γ = 𝟙 Δ[0] ≫ q') (c : SSet.π₀ A) :
    squareLoopsEquiv w' hw' hL' hR' z' hq' (SSet.mapπ₀ ω c) =
      SSet.mapπ₀ (hoPullback.map (𝟙 _) (𝟙 _) γ h h)
        (squareLoopsEquiv w hw hL hR z hq c) := by
  refine (isWeakEquivalence_loops_toHoPullback hL' hR' _ _).bijective_mapπ₀.1
    ((mapπ₀_loopsToSides_squareLoopsEquiv w' hw' hL' hR' z' hq' _).trans ?_)
  change _ = SSet.mapπ₀ (loopsToSides w' z' hq') _
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply]
  have e₁ : ω ≫ hoPullback.lift w' = hoPullback.lift w ≫ hoPullback.map α β γ hf hg := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ ha hb
  have e₂ : loopsToSides w z hq ≫ hoPullback.map α β γ hf hg =
      hoPullback.map (𝟙 _) (𝟙 _) γ h h ≫ loopsToSides w' z' hq' := by
    subst hz
    apply hoPullback.hom_ext <;> simp [loopsToSides, ha, hb]
  rw [e₁, ← e₂, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply,
    mapπ₀_loopsToSides_squareLoopsEquiv]

end HigherCat

end
