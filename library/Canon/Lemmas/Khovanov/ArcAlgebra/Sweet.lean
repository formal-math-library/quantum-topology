/-
The bimodules of flat tangles are projective on each side.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeBijective
import Canon.Lemmas.Khovanov.ArcAlgebra.Mirror
import Mathlib.Algebra.Module.Projective

/-!
# Flat-tangle bimodules are sweet

The generators of the right module of a flat tangle split it into pieces `e H`, one for each
idempotent `e` of an induced middle matching, so it is projective; reflecting the tangle gives
the same for the left module.  For a single matching the bimodules of its cup and of its cap are
the projective modules `H e {-n}` and `e H`.

## Main results

* `KhovanovArc.projective_right`, `KhovanovArc.projective_left`.
* `KhovanovArc.existsUnique_rightMul_capVector`, `KhovanovArc.existsUnique_leftMul_cupVector`,
  `KhovanovArc.degree_capGenerator`, `KhovanovArc.degree_cupGenerator`.
-/

noncomputable section

open TangleB Finset MulOpposite
open scoped Classical

namespace KhovanovArc

variable {k m n : ℕ}

section Right

variable (D : PD (2 * m) (2 * k)) (s : D.State)

/-- The coefficients of a vector on the generators of the right module. -/
def rightSection (v : Generator D s → ℤ) (i : MiddleIndex D s) : ArcAlgebra m :=
  fun q => Function.extend (splitRight D s) v 0 (i, q)

/-- A pair is a splitting exactly when the element of the algebra ends in the induced matching. -/
theorem mem_range_splitRight {i : MiddleIndex D s}
    {q : Generator (vertical m) (verticalState m)} :
    (i, q) ∈ Set.range (splitRight D s) ↔ q.1.2 = middleMatching D s i.1 := by
  constructor
  · rintro ⟨w, h⟩
    cases h
    rfl
  · obtain ⟨e, lam⟩ := i
    obtain ⟨⟨d, b⟩, μ⟩ := q
    rintro (rfl : b = middleMatching D s e)
    exact ⟨_, (splitRight_eq_iff D s d e _ lam μ).2 rfl⟩

/-- The coefficient at a generator is fixed by its idempotent. -/
theorem idempotent_mul_rightSection (v : Generator D s → ℤ) (i : MiddleIndex D s) :
    matchingIdempotent (middleMatching D s i.1) * rightSection D s v i = rightSection D s v i := by
  funext q
  refine (leftMul_matchingIdempotent (vertical m) (verticalState m) _ _ q).trans ?_
  split_ifs with h
  · rfl
  · show (0 : ℤ) = Function.extend (splitRight D s) v 0 (i, q)
    exact (Function.extend_apply' v (0 : MiddleIndex D s × Generator (vertical m) (verticalState m) → ℤ)
      (i, q) fun h' => h ((mem_range_splitRight D s).1 h')).symm

/-- A vector is the combination of the generators with its coefficients. -/
theorem sum_rightSection (v : Generator D s → ℤ) :
    ∑ i, rightMul D s (Pi.single (middleGenerator D s i) 1) (rightSection D s v i) = v := by
  funext w
  refine (sum_bilinearOfCoeff_single (rightCoeff D s) (middleGenerator D s) (splitRight D s)
    (rightCoeff_middleGenerator D s) (rightSection D s v) w).trans ?_
  exact (splitRight_injective D s).extend_apply v 0 w

/-- The coefficients fixed by the idempotents are unique. -/
theorem eq_rightSection {v : Generator D s → ℤ} {r : MiddleIndex D s → ArcAlgebra m}
    (hr : ∀ i, matchingIdempotent (middleMatching D s i.1) * r i = r i)
    (hv : ∑ i, rightMul D s (Pi.single (middleGenerator D s i) 1) (r i) = v) :
    r = rightSection D s v := by
  funext i q
  by_cases hq : (i, q) ∈ Set.range (splitRight D s)
  · obtain ⟨w, hw⟩ := hq
    have h : r (splitRight D s w).1 (splitRight D s w).2 = v w := by
      rw [← hv]
      exact (sum_bilinearOfCoeff_single (rightCoeff D s) (middleGenerator D s) (splitRight D s)
        (rightCoeff_middleGenerator D s) r w).symm
    rw [hw] at h
    refine h.trans ?_
    show v w = Function.extend (splitRight D s) v 0 (i, q)
    rw [← hw, (splitRight_injective D s).extend_apply]
  · refine Eq.trans ?_ (Function.extend_apply' _ _ _ hq).symm
    refine (congrFun (hr i) q).symm.trans
      ((leftMul_matchingIdempotent (vertical m) (verticalState m) _ _ q).trans (if_neg ?_))
    exact fun h => hq ((mem_range_splitRight D s).2 h)

/-- The coefficients are additive. -/
theorem rightSection_add (v w : Generator D s → ℤ) :
    rightSection D s (v + w) = rightSection D s v + rightSection D s w := by
  refine (eq_rightSection D s (fun i => ?_) ?_).symm
  · rw [Pi.add_apply, mul_add, idempotent_mul_rightSection, idempotent_mul_rightSection]
  · refine (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.sum_add_distrib.trans
      (congrArg₂ (· + ·) (sum_rightSection D s v) (sum_rightSection D s w)))
    exact map_add (rightMul D s _) _ _

/-- The coefficients commute with the action from the right. -/
theorem rightSection_rightMul (v : Generator D s → ℤ) (y : ArcAlgebra m) :
    rightSection D s (rightMul D s v y) = fun i => rightSection D s v i * y := by
  refine (eq_rightSection D s (fun i => ?_) ?_).symm
  · rw [← mul_assoc, idempotent_mul_rightSection]
  · exact (Finset.sum_congr rfl fun i _ => (rightMul_rightMul D s _ _ y).symm).trans
      ((LinearMap.sum_apply _ _ _).symm.trans
        (congrArg (fun f => f y) ((map_sum (rightMul D s) _ _).symm.trans
          (congrArg _ (sum_rightSection D s v)))))

/-- **The bimodule of a flat tangle is projective as a right module.** -/
theorem projective_right :
    Module.Projective (ArcAlgebra m)ᵐᵒᵖ (resolutionBimodule D s).carrier := by
  let f : (resolutionBimodule D s).carrier →ₗ[(ArcAlgebra m)ᵐᵒᵖ]
      (MiddleIndex D s → (ArcAlgebra m)ᵐᵒᵖ) :=
    { toFun := fun v i => op (rightSection D s v i)
      map_add' := fun v w => funext fun i =>
        (congrArg op (congrFun (rightSection_add D s v w) i)).trans (op_add _ _)
      map_smul' := fun y v => funext fun i =>
        (congrArg op (congrFun (rightSection_rightMul D s v y.unop) i)).trans (op_mul _ _) }
  refine Module.Projective.of_split f (Fintype.linearCombination (ArcAlgebra m)ᵐᵒᵖ fun i =>
    (Pi.single (middleGenerator D s i) 1 : Generator D s → ℤ)) ?_
  exact LinearMap.ext fun v => sum_rightSection D s v

end Right

/-- An element of the arc algebra read on the mirrored matchings. -/
def flipElt (n : ℕ) : ArcAlgebra n ≃ ArcAlgebra n :=
  Equiv.arrowCongr (isMirror_vertical n).gen.symm (Equiv.refl ℤ)

/-- Mirroring reverses the product. -/
theorem flipElt_mul (x y : ArcAlgebra n) : flipElt n (y * x) = flipElt n x * flipElt n y :=
  mul_comp_mirror x y

/-- Mirroring is additive. -/
theorem flipElt_add (x y : ArcAlgebra n) : flipElt n (x + y) = flipElt n x + flipElt n y :=
  rfl

/-- The left action of a mirror image, with the mirrored element. -/
theorem IsMirror.leftMul_flipElt {D : PD (2 * n) (2 * m)} {s : D.State}
    {D' : PD (2 * m) (2 * n)} {s' : D'.State} {e : Point D' ≃ Point D}
    (h : IsMirror D s D' s' e) (y : ArcAlgebra n) (v : Generator D s → ℤ) :
    leftMul D' s' (flipElt n y) (v ∘ h.gen) = rightMul D s v y ∘ h.gen :=
  h.leftMul_eq y v

/-- The left action of a mirror image, read on the original. -/
theorem IsMirror.leftMul_comp_symm {D : PD (2 * n) (2 * m)} {s : D.State}
    {D' : PD (2 * m) (2 * n)} {s' : D'.State} {e : Point D' ≃ Point D}
    (h : IsMirror D s D' s' e) (x : ArcAlgebra n) (v : Generator D' s' → ℤ) :
    leftMul D' s' x v ∘ h.gen.symm =
      rightMul D s (v ∘ h.gen.symm) ((flipElt n).symm x) := by
  have e0 := h.leftMul_flipElt ((flipElt n).symm x) (v ∘ h.gen.symm)
  rw [Equiv.apply_symm_apply, show (v ∘ h.gen.symm) ∘ h.gen = v from
    funext fun z => congrArg v (h.gen.symm_apply_apply z)] at e0
  rw [e0]
  funext z
  exact congrArg (rightMul D s (v ∘ h.gen.symm) ((flipElt n).symm x)) (h.gen.apply_symm_apply z)

/-- A module with an additive, linear choice of coefficients on finitely many elements is
projective. -/
theorem projective_of_section {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [Fintype ι]
    (p : ι → M) (σ : M → ι → R) (hadd : ∀ v w, σ (v + w) = σ v + σ w)
    (hsmul : ∀ (r : R) v i, σ (r • v) i = r * σ v i) (hsum : ∀ v, ∑ i, σ v i • p i = v) :
    Module.Projective R M :=
  Module.Projective.of_split
    ({ toFun := σ, map_add' := hadd, map_smul' := fun r v => funext (hsmul r v) } :
      M →ₗ[R] ι → R)
    (Fintype.linearCombination R p) (LinearMap.ext hsum)

section Left

variable {D₀ : PD (2 * m) (2 * n)} {s₀ : D₀.State} {D : PD (2 * n) (2 * m)} {s : D.State}
  {e : Point D ≃ Point D₀} (h : IsMirror D₀ s₀ D s e)

/-- The coefficients of a vector on the mirrored generators, as a left module. -/
def leftSection (v : Generator D s → ℤ) (i : MiddleIndex D₀ s₀) : ArcAlgebra m :=
  flipElt m (rightSection D₀ s₀ (v ∘ h.gen.symm) i)

/-- The mirrored coefficients commute with the action from the left. -/
theorem leftSection_leftMul (x : ArcAlgebra m) (v : Generator D s → ℤ) (i : MiddleIndex D₀ s₀) :
    leftSection h (leftMul D s x v) i = x * leftSection h v i := by
  unfold leftSection
  rw [h.leftMul_comp_symm, rightSection_rightMul, flipElt_mul, Equiv.apply_symm_apply]

/-- A vector is the combination of the mirrored generators with its coefficients. -/
theorem sum_leftSection (v : Generator D s → ℤ) :
    ∑ i, leftMul D s (leftSection h v i)
      ((Pi.single (middleGenerator D₀ s₀ i) 1 : Generator D₀ s₀ → ℤ) ∘ h.gen) = v := by
  funext w
  rw [Finset.sum_apply]
  refine (Finset.sum_congr rfl fun i _ => congrFun (h.leftMul_flipElt
    (rightSection D₀ s₀ (v ∘ h.gen.symm) i) (Pi.single (middleGenerator D₀ s₀ i) 1)) w).trans ?_
  refine ((Finset.sum_apply (h.gen w) _ fun i => rightMul D₀ s₀
    (Pi.single (middleGenerator D₀ s₀ i) 1) (rightSection D₀ s₀ (v ∘ h.gen.symm) i)).symm.trans
      (congrFun (sum_rightSection D₀ s₀ _) _)).trans ?_
  exact congrArg v (h.gen.symm_apply_apply w)

/-- The mirrored coefficients are additive. -/
theorem leftSection_add (v w : Generator D s → ℤ) :
    leftSection h (v + w) = leftSection h v + leftSection h w := by
  funext i
  exact (congrArg (fun r => flipElt m (r i))
    (rightSection_add D₀ s₀ (v ∘ h.gen.symm) (w ∘ h.gen.symm))).trans (flipElt_add _ _)

include h in
/-- The bimodule of a mirror image is projective as a left module. -/
theorem IsMirror.projective_left :
    Module.Projective (ArcAlgebra m) (resolutionBimodule D s).carrier :=
  projective_of_section (R := ArcAlgebra m) (M := (resolutionBimodule D s).carrier)
    (fun i => (Pi.single (middleGenerator D₀ s₀ i) 1 : Generator D₀ s₀ → ℤ) ∘ h.gen)
    (leftSection h) (leftSection_add h) (leftSection_leftMul h) (sum_leftSection h)

end Left

/-- **The bimodule of a flat tangle is projective as a left module.** -/
theorem projective_left (D : PD (2 * n) (2 * m)) (s : D.State) :
    Module.Projective (ArcAlgebra m) (resolutionBimodule D s).carrier :=
  (isMirror_reflect D s).symm.projective_left

/-! ### Cups and caps of a matching -/

/-- The empty matching. -/
def noPointMatching : Matching 0 :=
  ⟨Sum.elim (fun i => i.elim0) fun i => i.elim0, by decide⟩

/-- There is only one matching of no points. -/
theorem eq_noPointMatching (e : Matching 0) : e = noPointMatching :=
  Subtype.ext (funext fun x => by rcases x with i | i <;> exact i.elim0)

/-- The code of the flat tangle `W(a)`: the arcs of a matching hanging from the bottom line. -/
def capCode (a : Matching n) : PD (2 * n) (2 * 0) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) fun p => Sum.inr ((TemperleyLiebB.Diagram.flip a).1 p)
  edge_edge := by
    rintro (x | p)
    · exact x.1.elim0
    · exact congrArg Sum.inr ((TemperleyLiebB.Diagram.flip a).2.1 p)
  edge_ne := by
    rintro (x | p)
    · exact x.1.elim0
    · exact fun h => (TemperleyLiebB.Diagram.flip a).2.2.1 p (Sum.inr_injective h)
  oddOver c := c.elim0
  loops := 0
  planar := PD.isPlanar_of_isDiagram (TemperleyLiebB.Diagram.flip a).2

/-- The code of a matching as a flat tangle: its arcs stand on the top line. -/
def cupCode (a : Matching n) : PD (2 * 0) (2 * n) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) fun p => Sum.inr (a.1 p)
  edge_edge := by
    rintro (x | p)
    · exact x.1.elim0
    · exact congrArg Sum.inr (a.2.1 p)
  edge_ne := by
    rintro (x | p)
    · exact x.1.elim0
    · exact fun h => a.2.2.1 p (Sum.inr_injective h)
  oddOver c := c.elim0
  loops := 0
  planar := PD.isPlanar_of_isDiagram a.2

variable (a : Matching n)

/-- The resolution of a cap. -/
abbrev capState : (capCode a).State := fun c => c.elim0

/-- The resolution of a cup. -/
abbrev cupState : (cupCode a).State := fun c => c.elim0

/-- The label `1` on every circle of a cap closed by its matching. -/
def capGenerator : Generator (capCode a) (capState a) :=
  ⟨(a, noPointMatching), fun _ => false⟩

/-- The label `1` on every circle of a cup closed by its matching. -/
def cupGenerator : Generator (cupCode a) (cupState a) :=
  ⟨(noPointMatching, a), fun _ => false⟩

/-- The matching induced by a cap is its matching. -/
theorem middleMatching_capCode (e : Matching 0) :
    middleMatching (capCode a) (capState a) e = a := by
  have key : ∀ i, (middleMatching (capCode a) (capState a) e).partner i = a.partner i := by
    intro i
    have hedge : (capCode a).edge (Sum.inr (Sum.inl i)) = Sum.inr (Sum.inl (a.partner i)) :=
      congrArg (fun p => Sum.inr (Sum.swap p)) (a.apply_inr i)
    rcases (circleSetoid_bottom_iff (capCode a) (capState a) e i (a.partner i)).1
      (.rel _ _ (.inl hedge.symm)) with h | h
    · exact absurd h (a.partner_ne i)
    · exact h.symm
  refine Subtype.ext (funext fun x => ?_)
  rcases x with i | i
  · exact i.elim0
  · rw [Matching.apply_inr, Matching.apply_inr, key]

/-- A cap closed at its top has no circle away from the bottom line. -/
instance isEmpty_closedCircle_capCode (e : Matching 0) :
    IsEmpty (ClosedCircle (capCode a) (capState a) e) :=
  ⟨fun C => Quotient.inductionOn (motive := fun x =>
    (∀ i, x ≠ bottomCircle (capCode a) (capState a) e i) → False) C.1 (fun p h => by
      rcases p with (x | i | j) | l
      · exact x.1.elim0
      · exact h i rfl
      · exact j.elim0
      · exact l.elim0) C.2⟩

/-- The only index of the generators of a cap. -/
def capIndex : MiddleIndex (capCode a) (capState a) :=
  ⟨noPointMatching, isEmptyElim⟩

/-- It is the only one. -/
theorem eq_capIndex (i : MiddleIndex (capCode a) (capState a)) : i = capIndex a := by
  obtain ⟨e, lam⟩ := i
  obtain rfl := eq_noPointMatching e
  exact congrArg (Sigma.mk noPointMatching) (funext isEmptyElim)

/-- Its generator labels every circle by `1`. -/
theorem middleGenerator_capCode :
    middleGenerator (capCode a) (capState a) (capIndex a) = capGenerator a := by
  have key : ∀ (d : Matching n), d = a →
      ∀ ℓ : Circle (capCode a) (capState a) d noPointMatching → Bool, (∀ C, ℓ C = false) →
      (⟨(d, noPointMatching), ℓ⟩ : Generator (capCode a) (capState a)) = capGenerator a := by
    rintro d rfl ℓ hℓ
    exact congrArg (Sigma.mk _) (funext hℓ)
  refine key _ (middleMatching_capCode a _) _ fun C => ?_
  by_contra h
  obtain ⟨C', -⟩ := exists_of_closedLabels _ (Bool.eq_true_of_not_eq_false h)
  exact isEmptyElim C'

/-- **`F(W(a))` is the right module `e H` of `a`:** every element is `u y` for exactly one `y`
fixed by the idempotent of `a`, where `u` has all labels `1`. -/
theorem existsUnique_rightMul_capVector (v : Generator (capCode a) (capState a) → ℤ) :
    ∃! y : ArcAlgebra n, matchingIdempotent a * y = y ∧
      rightMul (capCode a) (capState a) (Pi.single (capGenerator a) 1) y = v := by
  have hsum : ∀ r : MiddleIndex (capCode a) (capState a) → ArcAlgebra n,
      ∑ i, rightMul (capCode a) (capState a)
          (Pi.single (middleGenerator (capCode a) (capState a) i) 1) (r i) =
        rightMul (capCode a) (capState a) (Pi.single (capGenerator a) 1) (r (capIndex a)) := by
    intro r
    rw [Fintype.sum_eq_single (capIndex a) fun i hi => absurd (eq_capIndex a i) hi,
      middleGenerator_capCode]
  have hmid : ∀ i : MiddleIndex (capCode a) (capState a),
      middleMatching (capCode a) (capState a) i.1 = a := fun i => middleMatching_capCode a i.1
  refine ⟨rightSection _ _ v (capIndex a), ⟨?_, ?_⟩, fun y hy => ?_⟩
  · exact (congrArg (fun c => matchingIdempotent c * _) (hmid _).symm).trans
      (idempotent_mul_rightSection _ _ v _)
  · exact (hsum _).symm.trans (sum_rightSection _ _ v)
  · exact congrFun (eq_rightSection _ _ (r := fun _ => y)
      (fun i => (congrArg (fun c => matchingIdempotent c * y) (hmid i)).trans hy.1)
      ((hsum fun _ => y).trans hy.2)) (capIndex a)

/-- The cap and the cup of a matching are mirror images. -/
theorem isMirror_cupCode : IsMirror (capCode a) (capState a) (cupCode a) (cupState a)
    (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)) (Equiv.refl _)) :=
  IsMirror.of_dart (D := capCode a) (D' := cupCode a) (Equiv.refl _) (Equiv.refl _)
    (by
      rintro (x | p)
      · exact x.1.elim0
      · exact congrArg (fun q => Sum.inr (Sum.swap (a.1 q))) (Sum.swap_swap p).symm)
    fun z => z.1.elim0

/-- A mirror changes a degree by the difference of the numbers of pairs of end points. -/
theorem IsMirror.degree_gen {D : PD (2 * n) (2 * m)} {s : D.State} {D' : PD (2 * m) (2 * n)}
    {s' : D'.State} {e : Point D' ≃ Point D} (h : IsMirror D s D' s' e) (v : Generator D' s') :
    v.degree + n = (h.gen v).degree + m := by
  obtain ⟨⟨c, a⟩, ℓ⟩ := v
  have key : ∀ b : Bool, (univ.filter fun C => ℓ C = b).card =
      (univ.filter fun C => (ℓ ∘ (h.circle c a).symm) C = b).card := fun b =>
    Finset.card_equiv (h.circle c a) fun C => by
      rw [mem_filter, mem_filter, Function.comp_apply, Equiv.symm_apply_apply]
      simp
  show ((univ.filter fun C => ℓ C = true).card : ℤ) - (univ.filter fun C => ℓ C = false).card + m
      + n = ((univ.filter fun C => (ℓ ∘ (h.circle c a).symm) C = true).card : ℤ) -
      (univ.filter fun C => (ℓ ∘ (h.circle c a).symm) C = false).card + n + m
  rw [key, key]
  ring

/-- The generator of a cap has degree zero. -/
theorem degree_capGenerator : (capGenerator a).degree = 0 := by
  have hE : Fintype.card (Circle (capCode a) (capState a) a noPointMatching) =
      Fintype.card (Circle (vertical n) (verticalState n) a a) := by
    rw [Fintype.card_congr (rightCircleEquiv (capCode a) (capState a) noPointMatching a),
      Fintype.card_sum, Fintype.card_eq_zero, zero_add]
    exact congrArg (fun c => Fintype.card (Circle (vertical n) (verticalState n) a c))
      (middleMatching_capCode a noPointMatching)
  have hdeg : ∀ {p q : ℕ} {E : PD (2 * p) (2 * q)} {t : E.State} (x : Matching p) (y : Matching q),
      Generator.degree (D := E) (s := t) ⟨(x, y), fun _ => false⟩ =
        -(Fintype.card (Circle E t x y) : ℤ) + p := by
    intro p q E t x y
    simp [Generator.degree]
  have h0 := degree_eq_zero_of_unitVector_ne_zero
    (v := ⟨(a, a), fun _ => false⟩) (show unitVector n _ ≠ 0 by simp [unitVector])
  rw [hdeg] at h0
  rw [capGenerator, hdeg, hE]
  exact h0

/-- The mirror of the cap's generator is the cup's. -/
theorem gen_cupGenerator : (isMirror_cupCode a).gen (cupGenerator a) = capGenerator a :=
  rfl

/-- The generator of a cup has degree `-n`. -/
theorem degree_cupGenerator : (cupGenerator a).degree = -(n : ℤ) := by
  have h := (isMirror_cupCode a).degree_gen (cupGenerator a)
  rw [gen_cupGenerator, degree_capGenerator] at h
  omega

/-- **`F(b)` is the left module `H e` of `b`, shifted by `{-n}`:** every element is `y u` for
exactly one `y` fixed by the idempotent of `b`, where `u` has all labels `1`. -/
theorem existsUnique_leftMul_cupVector (v : Generator (cupCode a) (cupState a) → ℤ) :
    ∃! y : ArcAlgebra n, y * matchingIdempotent a = y ∧
      leftMul (cupCode a) (cupState a) y (Pi.single (cupGenerator a) 1) = v := by
  have hG : flipElt n (matchingIdempotent a) = matchingIdempotent a := by
    funext w
    show (Pi.single (⟨(a, a), fun _ => false⟩ : Generator (vertical n) (verticalState n))
        (1 : ℤ) : Generator (vertical n) (verticalState n) → ℤ) ((isMirror_vertical n).gen w) =
      (Pi.single (⟨(a, a), fun _ => false⟩ : Generator (vertical n) (verticalState n))
        (1 : ℤ) : Generator (vertical n) (verticalState n) → ℤ) w
    rcases eq_or_ne w ⟨(a, a), fun _ => false⟩ with rfl | hw
    · rfl
    · exact (Pi.single_eq_of_ne (fun e => hw ((isMirror_vertical n).gen.injective (e.trans rfl))) 1).trans
        (Pi.single_eq_of_ne (M := fun _ : Generator (vertical n) (verticalState n) => ℤ) hw 1).symm
  have hu : (Pi.single (capGenerator a) (1 : ℤ) : Generator (capCode a) (capState a) → ℤ) ∘
      (isMirror_cupCode a).gen = Pi.single (cupGenerator a) 1 := by
    funext w
    rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
    exact if_congr ((isMirror_cupCode a).gen.injective.eq_iff' (gen_cupGenerator a)) rfl rfl
  obtain ⟨y, ⟨hy1, hy2⟩, hyu⟩ :=
    existsUnique_rightMul_capVector a (v ∘ (isMirror_cupCode a).gen.symm)
  refine ⟨flipElt n y, ⟨?_, ?_⟩, fun z hz => ?_⟩
  · have h := flipElt_mul y (matchingIdempotent a)
    rw [hy1, hG] at h
    exact h.symm
  · rw [← hu, (isMirror_cupCode a).leftMul_flipElt, hy2]
    exact funext fun w => congrArg v ((isMirror_cupCode a).gen.symm_apply_apply w)
  · suffices h2 : (flipElt n).symm z = y by rw [← h2, Equiv.apply_symm_apply]
    refine hyu _ ⟨?_, ?_⟩
    · refine (flipElt n).injective ?_
      rw [flipElt_mul, hG, Equiv.apply_symm_apply]
      exact hz.1
    · have h := (isMirror_cupCode a).leftMul_comp_symm z (Pi.single (cupGenerator a) 1)
      rw [hz.2, show (Pi.single (cupGenerator a) (1 : ℤ) :
        Generator (cupCode a) (cupState a) → ℤ) ∘ (isMirror_cupCode a).gen.symm =
          Pi.single (capGenerator a) 1 from by
        rw [← hu]
        exact funext fun w => congrArg _ ((isMirror_cupCode a).gen.apply_symm_apply w)] at h
      exact h.symm

end KhovanovArc
