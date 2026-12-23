/-
The exponents and the tips on a torsion part of a winding, as one step of the induction takes them.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Domains
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Rise
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Sides
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FlatTranslates
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.PartClasses

/-!
# The restrictions of one step

On a set of generators any two of which are joined by a class, with the points on the wound circle
`i` at levels of absolute value at most `B` and the discs of index one of multiplicity at most `C`
at the basepoint, the exponent at the turn points of `i` is zero or one, one only from the rising
piece to the others, and there is no disc back; at the two tips the multiplicities are those at
the basepoint moved by coboundaries, but for the discs that have to be off the level zero.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.exists_stepRestrictions`: the three restrictions, in
  the shapes of `hasTwoClasses_twistedMatrix` and `isExact_cone_sides`.
* `FloerTheory.TorsionNonvanishing.WindFrame.exists_stepBundle`: the same on a part, with the
  grading.
-/

open Set HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {γ : Fin d → Circle → X} {n l : ℤ} {i : Fin k} {σ ρ : ℝ → ℝ}
  {B : ℕ} {C : ℤ} {J : ℝ → ∀ x : SymmetricProductSpace X d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **The restrictions of a step**: exponents at the turn points, multiplicities at the tips. -/
theorem exists_stepRestrictions (hA : F.IsWoundArc γ n i σ ρ) (hγ : CurveFamily.IsCurveFamily γ)
    {G : Set (Gen F.lower γ)} (hconn : ∀ x y : G, Nonempty (Cls F.lower γ x.1 y.1))
    (w : G → Fin d → Circle)
    (hw : ∀ x : G, SymmetricProductSpace.mk (fun j => γ j (w x j)) =
      (x.1 : SymmetricProductSpace X d))
    (hlevel : ∀ x : G, IsBoundedLevel n ρ B (w x (F.idx i)))
    (hl : (B : ℤ) + 1 < l) (hln : l ≤ -n) (hlC : C + 3 * F.tipBound i B < l)
    (hz : F.z ∈ offCurves (range ∘ F.lower) (range ∘ γ))
    (hT : F.tipPoint n l i ∈ offCurves (range ∘ F.lower) (range ∘ γ))
    (hB : F.tipPoint n (-l) i ∈ offCurves (range ∘ F.lower) (range ∘ γ))
    (hL : F.turnLeft i ∈ offCurves (range ∘ F.lower) (range ∘ γ))
    (hR : F.turnRight i ∈ offCurves (range ∘ F.lower) (range ∘ γ))
    (hpos : ∀ x y : G, ∀ t : Disc F.lower γ J x.1 y.1,
      ∀ p ∈ offCurves (range ∘ F.lower) (range ∘ γ), ∀ m,
        IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) p t.1.1 m → 0 ≤ m)
    (hC : ∀ x y : G, ∀ t : Disc F.lower γ J x.1 y.1, ∀ m,
      IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) F.z t.1.1 m → m ≤ C) :
    let r : G → Prop := fun x => risen ρ (w x (F.idx i)) = 1
    ∃ s s' : G → ℤ,
      (∀ x y : G, ∀ t : Disc F.lower γ J x.1 y.1, ∀ nL nR : ℤ,
        IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) (F.turnLeft i) t.1.1 nL →
          IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) (F.turnRight i) t.1.1 nR →
            (r y → r x ∧ nR = nL) ∧ (¬r x → nR = nL) ∧ (nR = nL ∨ nR = nL + 1)) ∧
      (∀ x y : G, ∀ t : Disc F.lower γ J x.1 y.1, ∀ m mT nL nR : ℤ,
        IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) F.z t.1.1 m →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) (F.tipPoint n l i) t.1.1 mT →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) (F.turnLeft i) t.1.1 nL →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) (F.turnRight i) t.1.1 nR →
          0 ≤ mT ∧ (nR = nL → mT = m + s x - s y) ∧ (nR ≠ nL → mT ≠ 0)) ∧
      (∀ x y : G, ∀ t : Disc F.lower γ J x.1 y.1, ∀ m mB nL nR : ℤ,
        IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) F.z t.1.1 m →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) (F.tipPoint n (-l) i) t.1.1 mB →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) (F.turnLeft i) t.1.1 nL →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ γ) (F.turnRight i) t.1.1 nR →
          0 ≤ mB ∧ (¬(r x ∧ ¬r y ∧ nR = nL) → mB = m + s' x - s' y) ∧
            (r x ∧ ¬r y ∧ nR = nL → mB ≠ 0)) := by
  intro r
  obtain ⟨s, s', hs⟩ := exists_potential hA hγ (l := l)
    (abs_le.2 ⟨by have := abs_nonneg n; omega, hln.trans (neg_le_abs n)⟩)
    (fun x : G => w x (F.idx i))
    fun x y => by
      obtain ⟨φ⟩ := hconn x y
      obtain ⟨g, hg⟩ := exists_isDomain φ
      exact ⟨g, exists_isArcJump hA hγ hg (hw x) (hw y)⟩
  -- the facts on one disc, in the values of its domain
  have key : ∀ x y : G, ∀ t : Disc F.lower γ J x.1 y.1, ∃ g : X → ℤ,
      IsDomain (range ∘ F.lower) (range ∘ γ) t.1.1 g ∧
      0 ≤ g (F.tipPoint n l i) ∧ 0 ≤ g (F.tipPoint n (-l) i) ∧
      g (F.tipPoint n l i) = g F.z - l * F.exponent g i + s x - s y ∧
      g (F.tipPoint n (-l) i) = g F.z +
        l * (F.exponent g i + risen ρ (w x (F.idx i)) - risen ρ (w y (F.idx i))) + s' x - s' y ∧
      F.exponent g i ≤ 0 ∧
      risen ρ (w y (F.idx i)) - risen ρ (w x (F.idx i)) ≤ F.exponent g i ∧
      (F.exponent g i < 0 → 0 < g (F.tipPoint n l i)) ∧
      (0 < F.exponent g i + risen ρ (w x (F.idx i)) - risen ρ (w y (F.idx i)) →
        0 < g (F.tipPoint n (-l) i)) := fun x y t => by
    obtain ⟨g, hg⟩ := exists_isDomain t.1.1
    obtain ⟨K, hK⟩ := exists_isArcJump hA hγ hg (hw x) (hw y)
    have hv := fun p hp => hpos x y t p hp (g p) ((hg p hp _).2 rfl)
    have hmz : g F.z ≤ C := hC x y t _ ((hg _ hz _).2 rfl)
    have hu : ∀ v : G, γ (F.idx i) (w v (F.idx i)) ∈ circleSet F.lower := fun v =>
      mem_lower_of_mem_torus v.1.2.1 (hw v) _
    obtain ⟨e₁, e₂⟩ := hK.exponent_of_nonneg hA hγ (hu x) (hu y) (hlevel x) (hlevel y) hl hln
      (abs_le.2 ⟨by have := hv _ hz; omega, hmz⟩) hlC (hv _ hT) (hv _ hB)
    obtain ⟨p₁, p₂⟩ := hK.apply_tipPoint_pos hA hγ (hu x) (hu y) (hlevel x) (hlevel y) hl hln
      (hv _ hz) (by have := hv _ hz; omega)
    exact ⟨g, hg, hv _ hT, hv _ hB, (hs x y g K hK).1, (hs x y g K hK).2, e₁, e₂, p₁, p₂⟩
  refine ⟨s, s', fun x y t nL nR hnL hnR => ?_, fun x y t m mT nL nR hm hmT hnL hnR => ?_,
    fun x y t m mB nL nR hm hmB hnL hnR => ?_⟩ <;>
    obtain ⟨g, hg, vT, vB, eT, eB, e₁, e₂, p₁, p₂⟩ := key x y t <;>
    obtain rfl := (hg _ hL _).1 hnL <;> obtain rfl := (hg _ hR _).1 hnR <;>
    simp only [exponent] at e₁ e₂ p₁ p₂ eT eB <;>
    have hx := risen_mem ρ (w x (F.idx i)) <;> have hy := risen_mem ρ (w y (F.idx i))
  · simp only [r]
    exact ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega, by omega⟩
  · obtain rfl := (hg _ hT _).1 hmT
    obtain rfl := (hg _ hz _).1 hm
    refine ⟨vT, fun h => ?_, fun h => (p₁ (by omega)).ne'⟩
    rw [eT, show g (F.turnLeft i) - g (F.turnRight i) = 0 by omega]
    ring
  · obtain rfl := (hg _ hB _).1 hmB
    obtain rfl := (hg _ hz _).1 hm
    simp only [r]
    refine ⟨vB, fun h => ?_, fun h => (p₂ (by omega)).ne'⟩
    rw [eB, show g (F.turnLeft i) - g (F.turnRight i) + risen ρ (w x (F.idx i)) -
      risen ρ (w y (F.idx i)) = 0 by omega]
    ring

section Winding

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k}

omit [RiemannSurface X] [Nonempty X] in
/-- The types read off the parameters of the wound circle are those read off the points. -/
theorem isRisenAt_iff_risen {γ : Fin d → Circle → X} {n : ℤ} {h : Fin d → ℝ → ℝ} {i : Fin k}
    {ρ : ℝ → ℝ} (hA : F.IsWoundArc γ n i (F.windAngle n h i) ρ)
    (hγ : CurveFamily.IsCurveFamily γ) {y : SymmetricProductSpace X d} {w : Fin d → Circle}
    (hw : SymmetricProductSpace.mk (fun j => γ j (w j)) = y) :
    F.IsRisenAt n h i y ↔ risen ρ (w (F.idx i)) = 1 := by
  have hout : ∀ t ∈ Icc (-17 / 20 : ℝ) (-13 / 20), t ∈ outerHeights := fun t ht =>
    mem_outerHeights ⟨by linarith [ht.1], ht.2⟩
  unfold risen
  constructor
  · rintro ⟨v, hv, t, ht, j, hj⟩
    obtain ⟨e, he⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hw.trans hv.symm)
    have hj' : v j = γ (e j) (w (e j)) := congrFun he j
    obtain ⟨hidx, -⟩ := hA.eq_σ (e j) (w (e j)) (_, t) (hout t ht) (hj'.symm.trans hj)
    rw [hidx] at hj'
    refine if_pos ⟨t, ht, hγ.injective (F.idx i) ?_⟩
    rw [hA.apply_exp t (hout t ht), ← hj, hj']
  · intro h1
    by_cases he : ∃ t ∈ Icc (-17 / 20 : ℝ) (-13 / 20), Circle.exp (ρ t) = w (F.idx i)
    · obtain ⟨t, ht, hte⟩ := he
      refine ⟨_, hw, t, ht, F.idx i, ?_⟩
      rw [← hte]
      exact hA.apply_exp t (hout t ht)
    · rw [if_neg he] at h1
      exact absurd h1 (by decide)

/-- **The bundle of a step** on the part of a torsion generator of a winding, with a grading. -/
theorem exists_stepBundle (hd : 0 < d) {n l : ℤ} {h : Fin d → ℝ → ℝ}
    (hw : F.IsWinding n h) {A : Finset (Fin k)} {i : Fin k} (hi : i ∈ A)
    (Δ : AnalyticData
      (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)))
    {J : ℝ → ∀ y : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y}
    (hJ : Δ.IsPath J)
    {x₀ : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).Generator}
    (hx₀ : AbsoluteGrading.IsTorsionAt _ x₀) {B : ℕ} {C : ℤ}
    (hlevel : ∀ y ∈ part _ x₀, ∀ v : Fin d → X, SymmetricProductSpace.mk v = (y.1 : _) →
      ∀ t ∈ outerHeights, ∀ j, v j = F.dual i (F.windAngle n h i t, t) → |turns n t| ≤ B)
    (hdeg : ∀ y ∈ part _ x₀, ∀ z ∈ part _ x₀, ∀ m,
      (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
        (hw.z_notMem A)).HasDegreeDifference
        y z m → |m| ≤ C)
    (hl : (B : ℤ) + 1 < l) (hln : l ≤ -n) (hlC : C + 3 * F.tipBound i B < l) :
    let G : Set (Gen F.lower (F.family A n h)) :=
      part (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) x₀
    let r : G → Prop := fun y => F.IsRisenAt n h i y.1.1
    let mult := fun (x y : G) (t : Disc (S := X) F.lower (F.family A n h) J x.1 y.1) (p : X) =>
      IsClassMultiplicity (range ∘ F.lower) (range ∘ F.family A n h) p t.1.1
    ∃ M s s' : G → ℤ,
      (∀ x y t, ∀ m, mult x y t F.z m → 0 ≤ m ∧ M x - M y + 2 * m = 1) ∧
      (∀ x y t, ∀ nL nR, mult x y t (F.turnLeft i) nL → mult x y t (F.turnRight i) nR →
        (r y → r x ∧ nR = nL) ∧ (¬r x → nR = nL) ∧ (nR = nL ∨ nR = nL + 1)) ∧
      (∀ x y t, ∀ m mT nL nR, mult x y t F.z m → mult x y t (F.tipPoint n l i) mT →
        mult x y t (F.turnLeft i) nL → mult x y t (F.turnRight i) nR →
          0 ≤ mT ∧ (nR = nL → mT = m + s x - s y) ∧ (nR ≠ nL → mT ≠ 0)) ∧
      (∀ x y t, ∀ m mB nL nR, mult x y t F.z m → mult x y t (F.tipPoint n (-l) i) mB →
        mult x y t (F.turnLeft i) nL → mult x y t (F.turnRight i) nR →
          0 ≤ mB ∧ (¬(r x ∧ ¬r y ∧ nR = nL) → mB = m + s' x - s' y) ∧
            (r x ∧ ¬r y ∧ nR = nL → mB ≠ 0)) := by
  intro G r mult
  let D := hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  obtain ⟨ρ, hρ⟩ := hw.exists_isWoundArc A i hi
  have hγ : CurveFamily.IsCurveFamily (F.family A n h) :=
    F.isCurveFamily_family A n hw.isSmallTranslate.contDiff hw.isSmallTranslate.periodic
      hw.isSmallTranslate.abs_lt
  -- the grading
  have hgr := isGradedSet_part hx₀
  have hM : ∀ y : G, ∃ m, D.HasDegreeDifference x₀ y.1 m := fun y =>
    (y.2 : (y.1 : D.Generator) ∈ part D x₀)
  choose M₀ hM₀ using hM
  have hM₁ : ∀ (y z : G) (m : ℤ), D.HasDegreeDifference y.1 z.1 m → m = M₀ z - M₀ y :=
    fun y z m hm => by
      obtain ⟨m', -, hu⟩ := hgr y.1 y.2 z.1 z.2
      have := hu _ ((hM₀ y).symm.trans (hM₀ z))
      have := hu _ hm
      omega
  have hdisc : ∀ (x y : G) (t : Disc (S := X) F.lower (F.family A n h) J x.1 y.1) (p : X),
      p ∈ offCurves (range ∘ F.lower) (range ∘ F.family A n h) → ∀ m, mult x y t p m → 0 ≤ m :=
    fun x y t p hp m hm => by
      obtain ⟨-, u, hu, -⟩ :=
        (⟨_, t.2.2⟩ : (Orbits (S := X) F.lower (F.family A n h) J t.1.1).Nonempty)
      exact GLUA.isClassMultiplicity_nonneg (D := D) Δ.toNearlySymmetricData hJ hu hp hm
  have hgrade : ∀ x y t m, mult x y t F.z m →
      0 ≤ m ∧ (fun v => -M₀ v) x - (fun v => -M₀ v) y + 2 * m = 1 ∧ m ≤ C := fun x y t m hm => by
    have h1 : D.HasDegreeDifference x.1 y.1 (1 - 2 * m) :=
      ⟨t.1.1, 1, fun _ => m, t.1.2, fun _ => hm, by
        show (1 - 2 * m : ℤ) = maslovDifference 1 fun _ : Fin 1 => m
        simp [maslovDifference]⟩
    have h2 := hM₁ x y _ h1
    have h3 := abs_le.1 (hdeg _ x.2 _ y.2 _ h1)
    have h4 := hdisc x y t F.z (hw.z_notMem A) m hm
    exact ⟨h4, by simp only; omega, by omega⟩
  -- the parameters of the points
  have hwex : ∀ y : G, ∃ w : Fin d → Circle,
      SymmetricProductSpace.mk (fun j => F.family A n h j (w j)) = y.1.1 := fun y => by
    obtain ⟨p, hp, he⟩ := y.1.2.2
    choose w hw' using hp
    exact ⟨w, (congrArg SymmetricProductSpace.mk (funext hw')).trans he⟩
  choose w hwy using hwex
  have hoff : ∀ p : X, p ∉ circleSet F.lower ∪ circleSet (F.family A n h) →
      p ∈ offCurves (range ∘ F.lower) (range ∘ F.family A n h) := fun p hp => hp
  have hne : n ≠ 0 := by omega
  have hlabs : |l| ≤ |n| := by
    rw [abs_of_pos (show (0 : ℤ) < l by omega)]
    exact hln.trans (neg_le_abs n)
  obtain ⟨s, s', hexp, hT, hB⟩ := exists_stepRestrictions (C := C) (J := J) hρ hγ (G := G)
    (fun y z => by
      obtain ⟨φ, -⟩ := (hM₀ y).symm.trans (hM₀ z)
      exact ⟨φ⟩)
    w hwy (fun y t ht he => hlevel _ y.2 _ (hwy y) t ht (F.idx i)
      (he ▸ hρ.apply_exp t ht))
    hl hln hlC (hoff _ (hw.z_notMem A))
    (hoff _ (hw.tipPoint_notMem A i l hlabs (Or.inl hi)))
    (hoff _ (hw.tipPoint_notMem A i (-l) (by rwa [abs_neg]) (Or.inl hi)))
    (hoff _ (hw.turn_notMem hne A i).1) (hoff _ (hw.turn_notMem hne A i).2) hdisc
    fun x y t m hm => (hgrade x y t m hm).2.2
  have hr : ∀ y : G, r y ↔ risen ρ (w y (F.idx i)) = 1 := fun y =>
    isRisenAt_iff_risen hρ hγ (hwy y)
  refine ⟨fun v => -M₀ v, s, s', fun x y t m hm => ⟨(hgrade x y t m hm).1, (hgrade x y t m hm).2.1⟩,
    ?_, hT, ?_⟩
  · intro x y t nL nR hL hR
    rw [hr, hr]
    exact hexp x y t nL nR hL hR
  · intro x y t m mB nL nR
    rw [hr, hr]
    exact hB x y t m mB nL nR

end Winding

end FloerTheory.TorsionNonvanishing.WindFrame
