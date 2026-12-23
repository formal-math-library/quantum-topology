/-
Transfer weights of open foams coloured by one pigment.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CircleSign
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenWeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplitting

/-!
# Open foams coloured by one pigment

An open foam coloured by the pigment `a` alone has no binding.  Measured between the numbers of
circles at its two ends its weight is a power of the value `l = -1 / ∏ (x_a - x_j)` of a sphere,
the exponent being half the Euler characteristic with the change of the number of circles.  So up
to one factor for each web this is its transfer weight.

## Main definitions

* `FloerLinks.RootValue.sphereRoot`: the value of a sphere at a pigment.
* `FloerLinks.RootValue.rootLevel`: the numbers of circles as data of a level.
* `FloerLinks.RootValue.rootGauge`: the factor of a web.

## Main results

* `FloerLinks.RootValue.openWeight_of_single`: the weight of an open foam of one pigment.
* `FloerLinks.RootValue.transferWeight_mul_rootGauge`: its transfer weight.
-/

namespace FloerLinks.RootValue

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

variable {N : ℕ}

/-- The value of a sphere coloured by `a`. -/
noncomputable def sphereRoot (a : Fin N) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  -(∏ j ∈ Finset.univ.erase a, diagonal ℤ a j)⁻¹

/-- The value of a sphere does not vanish. -/
theorem sphereRoot_ne_zero (a : Fin N) : sphereRoot a ≠ 0 :=
  neg_ne_zero.2 (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun _ hj =>
    diagonal_ne_zero (R := ℤ) (Finset.ne_of_mem_erase hj).symm))

/-- The data of a level with `n` circles of the pigment `a` and no binding. -/
def rootLevel (a : Fin N) (n : ℤ) : LevelData N :=
  ⟨fun _ _ => ∅, fun i => if i = a then n else 0, fun i j => if i = a ∨ j = a then n else 0⟩

variable {a : Fin N} {F : Foam ((ℝ × ℝ) × ℝ)} {c : Colouring N F}

/-- A foam with a colouring by one pigment has no binding: the thick facet there would carry two. -/
theorem not_thickSide (hc : ∀ f, c.1 f = {a}) (s : F.Side) : ¬ IsThick F.vertex F.prev s := by
  intro hs
  have card : ∀ f, F.thickness f = 1 := fun f => by rw [← c.2.1 f, hc f]; rfl
  simpa [card] using F.flow s hs

/-- The surface of a pigment is the whole foam for `a` and empty for the others. -/
theorem monochrome_of_single (hc : ∀ f, c.1 f = {a}) (i : Fin N) :
    c.monochrome i = Finset.univ.filter fun _ => i = a := by
  simp only [Colouring.monochrome, Colouring.pigments, hc, Finset.mem_singleton]

/-- The surface of two pigments is the whole foam if one of them is `a`, and else empty. -/
theorem bichrome_of_single (hc : ∀ f, c.1 f = {a}) (i j : Fin N) :
    c.bichrome i j = Finset.univ.filter fun _ => ¬ (i = a ↔ j = a) := by
  simp only [Colouring.bichrome, Colouring.pigments, hc, Finset.mem_singleton]

/-- The data fit a foam coloured by one pigment. -/
theorem fitsReferences_of_single (hc : ∀ f, c.1 f = {a}) (m n : ℤ) :
    c.FitsReferences (rootLevel a m) (rootLevel a n) := by
  have h : ∀ i j : Fin N, IsEmpty (c.PositiveSides i j) := fun i j =>
    ⟨fun x => not_thickSide hc x.1 x.2.1.1⟩
  have hs : ∀ i j z, c.startsAt i j z = ∅ ∧ c.endsAt i j z = ∅ := fun i j z =>
    ⟨Set.eq_empty_iff_forall_notMem.2 fun _ ⟨x, _⟩ => (h i j).false x,
      Set.eq_empty_iff_forall_notMem.2 fun _ ⟨x, _⟩ => (h i j).false x⟩
  constructor <;> intro i j _ <;> rw [(hs i j _).1, (hs i j _).2] <;>
    exact SlabFoam.isLevelReference_empty

/-- There are no circles of bindings. -/
theorem openCircleCount_of_single (hc : ∀ f, c.1 f = {a}) (i j : Fin N) :
    c.openCircleCount i j ∅ ∅ = 0 := by
  have : IsEmpty (c.PositiveSides i j ⊕ (↥(∅ : Finset ((ℝ × ℝ) × (ℝ × ℝ))) ⊕
      ↥(∅ : Finset ((ℝ × ℝ) × (ℝ × ℝ))))) := by
    refine ⟨fun x => ?_⟩
    rcases x with x | x | x
    · exact not_thickSide hc x.1 x.2.1.1
    all_goals exact absurd x.2 (Finset.notMem_empty _)
  unfold Colouring.openCircleCount arcCircleCount
  have : IsEmpty (Quot fun e e' => c.arcEnd i j ∅ ∅ e = c.arcStart i j ∅ ∅ e') :=
    ⟨fun q => Quot.inductionOn q fun e => IsEmpty.false e⟩
  exact Nat.card_of_isEmpty

/-- The weight of an open foam coloured by one pigment. -/
theorem openWeight_of_single (hc : ∀ f, c.1 f = {a}) (m n : ℤ) :
    c.openWeight (rootLevel a m) (rootLevel a n) =
      sphereRoot a ^ ((eulerChar F.vertex Finset.univ + n - m) / 2) := by
  have hχ : eulerChar F.vertex (∅ : Finset (Fin F.numTriangles)) = 0 := by simp [eulerChar]
  set e := (eulerChar F.vertex Finset.univ + n - m) / 2 with he
  have hsign : c.openSign (rootLevel a m) (rootLevel a n) = ((a : ℕ) + 1 : ℤ) * e := by
    unfold Colouring.openSign
    simp only [rootLevel, openCircleCount_of_single hc, Finset.card_empty, add_zero,
      Nat.cast_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_single a (fun i _ hi => ?_) (by simp)).trans ?_
    · simp [monochrome_of_single hc, hi, hχ]
    · simp [monochrome_of_single hc, he]
  have hden : c.openDenominator (rootLevel a m) (rootLevel a n) =
      ((-1) ^ (a : ℕ) * ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j) ^ e := by
    rw [← FoamCat.prod_pigmentPairs_mem, ← Finset.prod_zpow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
    by_cases h₁ : p.1 = a <;> by_cases h₂ : p.2 = a
    · exact absurd (h₁.trans h₂.symm) hp'
    all_goals simp [h₁, h₂, bichrome_of_single hc, rootLevel, hχ, he, diagonal]
  rw [Colouring.openWeight, hsign, hden, sphereRoot, zpow_mul, ← div_zpow]
  congr 1
  rw [show ((a : ℕ) + 1 : ℤ) = (((a : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
    pow_succ, mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), neg_div, one_div]

variable {Γ Γ' : PlaneWeb}

open Classical in
/-- The numbers of circles have their parity on a web of one pigment. -/
theorem hasParity_rootLevel (a : Fin N) :
    (rootLevel a (Γ.circlesOf Finset.univ : ℤ)).HasParity
      (fun _ : Fin Γ.numEdges => ({a} : Finset (Fin N))) := by
  have h0 : Γ.circlesOf ∅ = 0 := by
    have : IsEmpty ↥(∅ : Finset (Fin Γ.numEdges)) := ⟨fun e => Finset.notMem_empty _ e.2⟩
    have : IsEmpty (Quot fun e e' : ↥(∅ : Finset (Fin Γ.numEdges)) => ∃ p,
        (Γ.tail e.1 = p ∨ Γ.head e.1 = p) ∧ (Γ.tail e'.1 = p ∨ Γ.head e'.1 = p)) :=
      ⟨fun q => Quot.inductionOn q fun e => IsEmpty.false e⟩
    exact Nat.card_of_isEmpty
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i = a
    · simp [rootLevel, hi]
    · simp [rootLevel, hi, h0]
  · by_cases hi : i = a
    · simp [rootLevel, hi, (hi ▸ hij).ne']
    · by_cases hj : j = a
      · simp [rootLevel, hi, hj]
      · simp [rootLevel, hi, hj, h0]

/-- The factor of a web coloured by one pigment. -/
noncomputable def rootGauge (Γ : PlaneWeb) (a : Fin N) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  SlabFoam.levelGauge (rootLevel a (Γ.circlesOf Finset.univ : ℤ))
    (fun _ : Fin Γ.numEdges => ({a} : Finset (Fin N)))

/-- The factor does not vanish where the colouring can be filled. -/
theorem rootGauge_ne_zero (h : FoamBetween.IsFillable (fun _ : Fin Γ.numEdges => ({a} : Finset _))) :
    rootGauge Γ a ≠ 0 :=
  SlabFoam.levelGauge_ne_zero h

/-- The transfer weight of a foam coloured by one pigment. -/
theorem transferWeight_mul_rootGauge (W : FoamBetween Γ Γ') (y : Colouring N W.toFoam)
    (hy : ∀ f, y.1 f = {a})
    (hb : FoamBetween.IsFillable (fun _ : Fin Γ.numEdges => ({a} : Finset _)))
    (ht : FoamBetween.IsFillable (fun _ : Fin Γ'.numEdges => ({a} : Finset _))) :
    FoamBetween.transferWeight W y * rootGauge Γ a =
      rootGauge Γ' a * sphereRoot a ^ ((eulerChar W.vertex Finset.univ +
        Γ'.circlesOf Finset.univ - Γ.circlesOf Finset.univ) / 2) := by
  have eb : W.bottomPigments y = fun _ => {a} := funext fun _ => hy _
  have et : W.topPigments y = fun _ => {a} := funext fun _ => hy _
  have hb' : FoamBetween.IsFillable (W.bottomPigments y) := eb ▸ hb
  have ht' : FoamBetween.IsFillable (W.topPigments y) := et ▸ ht
  have eb' : W.toSlab.bottomPigments y = fun _ => {a} := eb
  have et' : W.toSlab.topPigments y = fun _ => {a} := et
  have key := SlabFoam.transferWeight_mul_levelGauge W.toSlab y (eb'.symm ▸ hb) (et'.symm ▸ ht)
    (fitsReferences_of_single (F := W.toSlab.toFoam) hy (Γ.circlesOf Finset.univ : ℤ)
      (Γ'.circlesOf Finset.univ : ℤ))
    (eb'.symm ▸ hasParity_rootLevel a) (et'.symm ▸ hasParity_rootLevel a)
  rw [SlabFoam.transferWeight_toSlab W y hb' ht', eb', et'] at key
  rw [rootGauge, rootGauge, ← openWeight_of_single hy (Γ.circlesOf Finset.univ : ℤ)
    (Γ'.circlesOf Finset.univ : ℤ)]
  exact key

end FloerLinks.RootValue
