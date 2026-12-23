/-
The form on the levels of a presentation for annular Temperley–Lieb tangles, without assumptions.
-/
import Canon.Lemmas.PlanarAlgebra.AnnularTL.Form
import Canon.Lemmas.PlanarAlgebra.SphericalForm

/-!
# The form at the boundaries, for every presentation

For combinations of tangles `f` and `g` at a boundary the value of the closed network `g* f` only
depends on the element that `f` presents.  It only depends on the element that `g` presents when
the reflection `*` preserves the kernel of the presentation, and in a spherical non-degenerate
planar algebra this happens only then.

## Main results

* `FurtherTheory.levelForm_eq_of_star`: the form is the value of any combination that presents
  `y* x`, the adjoint being that of the star algebra.
* `FurtherTheory.levelForm_eq_of_forall`: the form as the common value of all presenting
  combinations.
* `FurtherTheory.levelForm_eq_boundaryValue`: the form under a star-stable kernel.
* `FurtherTheory.levelForm_conj`: the form is Hermitian in a planar *-algebra.
* `FurtherTheory.starStable_iff_boundaryValue_congr`: the converse.
-/

universe u v w

namespace FurtherTheory

open PlanarAlgebraB AnnularTL

variable {𝕜 : Type w} [RCLike 𝕜] {L : ℕ → Type u} [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, Algebra 𝕜 (P k)] {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}
  {Φ : Presentation 𝕜 L P incl}

/-- The value of the closure of a combination of tangles at a boundary. -/
noncomputable def boundaryValue (Φ : Presentation 𝕜 L P incl) (a : ShadedObj)
    (z : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) : 𝕜 :=
  Φ.partitionFunction (markShade a) (MonoidAlgebra.mapDomain (TangleB.closureRight a.weight) z)

/-- The reflection preserves the kernel of a presentation. -/
def StarStable (Φ : Presentation 𝕜 L P incl) : Prop :=
  ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
    Φ.toFun k y = 0 → Φ.toFun k (TangleB.starCombination y) = 0

omit [∀ k, InvolutiveStar (L k)] in
/-- Combinations that present the same element at a boundary have closures of the same value. -/
theorem boundaryValue_congr (Φ : Presentation 𝕜 L P incl) (a : ShadedObj)
    {z z' : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)}
    (h : Φ.levelMap a z = Φ.levelMap a z') : boundaryValue Φ a z = boundaryValue Φ a z' := by
  rcases a with (_ | _) | k
  · exact (Φ.rightTrace_toFun 0 z).symm.trans
      ((congrArg (Φ.rightTrace 0) h).trans (Φ.rightTrace_toFun 0 z'))
  · have key : ∀ y y' : MonoidAlgebra 𝕜 (TangleB L true 0 0),
        Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft y) =
          Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft y') →
        Φ.partitionFunction true (MonoidAlgebra.mapDomain (TangleB.closureRight 0) y) =
          Φ.partitionFunction true (MonoidAlgebra.mapDomain (TangleB.closureRight 0) y') := by
      intro y y' hy
      have e : ∀ w : MonoidAlgebra 𝕜 (TangleB L true 0 0),
          MonoidAlgebra.mapDomain (TangleB.closureRight 0) w = w := by
        intro w
        rw [show (TangleB.closureRight 0 : TangleB L true 0 0 → TangleB L true 0 0) = id from rfl]
        ext
        simp
      rw [e, e]
      classical
      exact congrArg (fun u : P 1 =>
        if h : ∃! c : 𝕜, algebraMap 𝕜 (P 1) c = u then h.exists.choose else 0) hy
    exact key z z' h
  · exact (Φ.rightTrace_toFun k z).symm.trans
      ((congrArg (Φ.rightTrace k) h).trans (Φ.rightTrace_toFun k z'))

omit [∀ k, InvolutiveStar (L k)] in
/-- At the unshaded empty boundary the value is that of the closure. -/
theorem boundaryValue_empty_false (Φ : Presentation 𝕜 L P incl)
    (z : MonoidAlgebra 𝕜 (TangleB L false 0 0)) :
    boundaryValue Φ (.empty false) z = Φ.closureValue 0 z :=
  (Φ.rightTrace_toFun 0 z).symm.trans (Φ.rightTrace_toFun_eq_closure 0 z)

omit [∀ k, InvolutiveStar (L k)] in
/-- At a boundary with marked points the value is that of the closure. -/
theorem boundaryValue_marked (Φ : Presentation 𝕜 L P incl) (k : ℕ+)
    (z : MonoidAlgebra 𝕜 (TangleB L false k k)) :
    boundaryValue Φ (.marked k) z = Φ.closureValue k z :=
  (Φ.rightTrace_toFun k z).symm.trans (Φ.rightTrace_toFun_eq_closure k z)

/-- The reflection of combinations takes differences to differences. -/
theorem starCombination_sub {s : Bool} {a b : ℕ}
    (x y : MonoidAlgebra 𝕜 (TangleB L s a b)) :
    TangleB.starCombination (x - y) = TangleB.starCombination x - TangleB.starCombination y := by
  rw [eq_sub_iff_add_eq, ← TangleB.starCombination_add, sub_add_cancel]

/-- Where some combination presenting `y` has an adjoint presenting `y*`, the form is the value of
every combination that presents `y* x`. -/
theorem levelForm_eq_of_star [∀ k, StarRing (P k)] (Φ : Presentation 𝕜 L P incl) {a : ShadedObj}
    (x y : Φ.levelSpace a)
    {g : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)} (hg : Φ.levelMap a g = y)
    (hg' : Φ.levelMap a (TangleB.starCombination g) = star (y : P (levelIndex a)))
    (h : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight))
    (hh : Φ.levelMap a h = star (y : P (levelIndex a)) * x) :
    Φ.levelForm x y = boundaryValue Φ a h := by
  have hq : ∃ g, Φ.levelMap a g = y ∧
      Φ.levelMap a (TangleB.starCombination g) = star (y : P (levelIndex a)) := ⟨g, hg, hg'⟩
  have e : Φ.levelMap a (TangleB.starCombination (Φ.levelLift y fun g =>
      Φ.levelMap a (TangleB.starCombination g) = star (y : P (levelIndex a)))) =
        star (y : P (levelIndex a)) := by
    unfold Presentation.levelLift
    rw [dif_pos hq]
    exact hq.choose_spec.2
  refine boundaryValue_congr Φ a ?_
  rw [Φ.levelMap_mul, e, Φ.levelMap_levelLift, hh]

/-- Where every pair of presenting combinations gives the value `c`, the form is `c`. -/
theorem levelForm_eq_of_forall [∀ k, StarRing (P k)] (Φ : Presentation 𝕜 L P incl) {a : ShadedObj}
    (x y : Φ.levelSpace a) (c : 𝕜)
    (h : ∀ f g : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight),
      Φ.levelMap a f = x → Φ.levelMap a g = y →
        boundaryValue Φ a (TangleB.starCombination g * f) = c) :
    Φ.levelForm x y = c := by
  unfold Presentation.levelForm
  exact h _ _ (Φ.levelMap_levelLift x) (Φ.levelMap_levelLift y)

/-- A kernel preserved by the reflection is preserved at every boundary. -/
theorem StarStable.levelMap_eq_zero (hs : StarStable Φ) (a : ShadedObj)
    (y : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight))
    (h : Φ.levelMap a y = 0) : Φ.levelMap a (TangleB.starCombination y) = 0 := by
  rcases a with (_ | _) | k
  · exact hs 0 y h
  · have hadd : ∀ T : TangleB L true 0 0, T.addStrandLeft.star = T.star.addStrandLeft := by
      intro T
      obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
      exact TangleB.ofWord_congr (starWord_map_shift 1 t) _ _
    exact (congrArg (Φ.toFun 1) (TangleB.starCombination_mapDomain (𝕜 := 𝕜)
      (TangleB.addStrandLeft : TangleB L true 0 0 → TangleB L false 1 1) TangleB.addStrandLeft
      hadd y).symm).trans (hs 1 _ h)
  · exact hs k y h

/-- With a kernel preserved by the reflection, reflections of combinations that present the same
element present the same element. -/
theorem StarStable.levelMap_congr (hs : StarStable Φ) {a : ShadedObj}
    {g g' : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)}
    (h : Φ.levelMap a g = Φ.levelMap a g') :
    Φ.levelMap a (TangleB.starCombination g) = Φ.levelMap a (TangleB.starCombination g') := by
  have h' := hs.levelMap_eq_zero a (g - g') (by rw [map_sub, h, sub_self])
  rwa [starCombination_sub, map_sub, sub_eq_zero] at h'

/-- In a presentation whose kernel the reflection preserves, the form is computed by any
presenting combinations. -/
theorem levelForm_eq_boundaryValue [∀ k, StarRing (P k)] (hs : StarStable Φ) {a : ShadedObj}
    (f g : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    Φ.levelForm ⟨Φ.levelMap a f, Φ.levelMap_mem a f⟩ ⟨Φ.levelMap a g, Φ.levelMap_mem a g⟩ =
      boundaryValue Φ a (TangleB.starCombination g * f) :=
  levelForm_eq_of_forall Φ _ _ _ fun f' g' hf hg => by
    refine boundaryValue_congr Φ a ?_
    rw [Φ.levelMap_mul, Φ.levelMap_mul, show Φ.levelMap a f' = Φ.levelMap a f from hf,
      hs.levelMap_congr (show Φ.levelMap a g' = Φ.levelMap a g from hg)]

/-! ### Planar algebras -/

section Planar

omit [∀ k, InvolutiveStar (L k)] in
/-- In a planar algebra the value at a boundary is additive. -/
theorem boundaryValue_add (hΦ : Φ.IsPlanar) (a : ShadedObj)
    (z z' : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    boundaryValue Φ a (z + z') = boundaryValue Φ a z + boundaryValue Φ a z' := by
  unfold boundaryValue
  rw [MonoidAlgebra.mapDomain_add, Presentation.IsPlanar.partitionFunction_add hΦ]

omit [∀ k, InvolutiveStar (L k)] in
/-- In a planar algebra the value at a boundary commutes with scalars. -/
theorem boundaryValue_smul (hΦ : Φ.IsPlanar) (a : ShadedObj) (c : 𝕜)
    (z : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    boundaryValue Φ a (c • z) = c * boundaryValue Φ a z := by
  unfold boundaryValue
  rw [MonoidAlgebra.mapDomain_smul, Presentation.IsPlanar.partitionFunction_smul hΦ]

omit [∀ k, InvolutiveStar (L k)] in
/-- In a planar algebra the empty combination has value zero. -/
theorem boundaryValue_zero (hΦ : Φ.IsPlanar) (a : ShadedObj) :
    boundaryValue Φ a 0 = 0 := by
  have h := boundaryValue_smul hΦ a (0 : 𝕜) 0
  rwa [zero_smul, zero_mul] at h

/-- A reflection that fixes the kernel of a planar algebra conjugates the partition function: the
partition function is sesquilinear. -/
theorem StarStable.partitionFunction_star (hs : StarStable Φ) (hΦ : Φ.IsPlanar) (s : Bool)
    (z : MonoidAlgebra 𝕜 (TangleB L s 0 0)) :
    Φ.partitionFunction s (TangleB.starCombination z) =
      starRingEnd 𝕜 (Φ.partitionFunction s z) := by
  have e1 : ∀ t : Bool, TangleB.starCombination (1 : MonoidAlgebra 𝕜 (TangleB L t 0 0)) = 1 := by
    intro t
    rw [MonoidAlgebra.one_def, TangleB.starCombination_single, map_one]
    rfl
  cases s
  · set c := Φ.partitionFunction false z
    refine Presentation.partitionFunction_false_eq Φ
      (Presentation.IsPlanar.algebraMap_injective_zero hΦ) _ _ ?_
    have h0 : Φ.toFun 0 (z - c • 1) = 0 := by
      rw [map_sub, map_smul, map_one, Presentation.IsPlanar.toFun_zero hΦ z,
        Algebra.algebraMap_eq_smul_one, sub_self]
    have h1 := hs 0 _ h0
    rw [starCombination_sub, TangleB.starCombination_smul, e1, map_sub, map_smul, map_one,
      sub_eq_zero] at h1
    rw [h1, Algebra.algebraMap_eq_smul_one]
  · set c := Φ.partitionFunction true z
    refine Presentation.partitionFunction_true_eq Φ
      (Presentation.IsPlanar.algebraMap_injective_one hΦ) _ _ ?_
    let l := (Φ.toFun 1).toLinearMap ∘ₗ MonoidAlgebra.mapDomainLinearMap 𝕜 𝕜
      (TangleB.addStrandLeft : TangleB L true 0 0 → TangleB L false 1 1)
    have hl : l 1 = 1 := by
      show Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft
        (1 : MonoidAlgebra 𝕜 (TangleB L true 0 0))) = 1
      rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single]
      exact Φ.toFun_of_one 1
    have h0 : l (z - c • 1) = 0 := by
      rw [map_sub, map_smul, hl, show l z = algebraMap 𝕜 (P 1) c from
        Presentation.IsPlanar.toFun_one hΦ z, Algebra.algebraMap_eq_smul_one, sub_self]
    have h1 : l (TangleB.starCombination (z - c • 1)) = 0 :=
      hs.levelMap_eq_zero (.empty true) _ h0
    rw [starCombination_sub, TangleB.starCombination_smul, e1, map_sub, map_smul, hl,
      sub_eq_zero] at h1
    exact h1.trans (Algebra.algebraMap_eq_smul_one _).symm

/-- The value at a boundary of a reflected combination is the conjugate value. -/
theorem StarStable.boundaryValue_star (hs : StarStable Φ) (hΦ : Φ.IsPlanar) (a : ShadedObj)
    (z : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)) :
    boundaryValue Φ a (TangleB.starCombination z) = starRingEnd 𝕜 (boundaryValue Φ a z) := by
  unfold boundaryValue
  rw [TangleB.closureRight_eq, ← TangleB.starCombination_mapDomain (TangleB.closure a.weight)
    (TangleB.closure a.weight) (TangleB.star_closure a.weight),
    hs.partitionFunction_star hΦ]

variable {a : ShadedObj}

/-- In a planar *-algebra the form is linear in the first variable. -/
theorem isLinearMap_levelForm [∀ k, StarRing (P k)] (hs : StarStable Φ) (hΦ : Φ.IsPlanar)
    (y : Φ.levelSpace a) : IsLinearMap 𝕜 fun x => Φ.levelForm x y := by
  obtain ⟨g, rfl⟩ := Φ.exists_levelMap_eq y
  constructor
  · intro x x'
    obtain ⟨f, rfl⟩ := Φ.exists_levelMap_eq x
    obtain ⟨f', rfl⟩ := Φ.exists_levelMap_eq x'
    rw [show (⟨Φ.levelMap a f, Φ.levelMap_mem a f⟩ + ⟨Φ.levelMap a f', Φ.levelMap_mem a f'⟩ :
        Φ.levelSpace a) = ⟨Φ.levelMap a (f + f'), Φ.levelMap_mem a _⟩ from
      Subtype.ext (map_add _ _ _).symm, levelForm_eq_boundaryValue hs,
      levelForm_eq_boundaryValue hs, levelForm_eq_boundaryValue hs, mul_add,
      boundaryValue_add hΦ]
  · intro c x
    obtain ⟨f, rfl⟩ := Φ.exists_levelMap_eq x
    rw [show (c • ⟨Φ.levelMap a f, Φ.levelMap_mem a f⟩ : Φ.levelSpace a) =
        ⟨Φ.levelMap a (c • f), Φ.levelMap_mem a _⟩ from Subtype.ext (map_smul _ _ _).symm,
      levelForm_eq_boundaryValue hs, levelForm_eq_boundaryValue hs, mul_smul_comm,
      boundaryValue_smul hΦ, smul_eq_mul]

/-- In a planar *-algebra the form is Hermitian, without any positivity. -/
theorem levelForm_conj [∀ k, StarRing (P k)] (hs : StarStable Φ) (hΦ : Φ.IsPlanar)
    (x y : Φ.levelSpace a) : Φ.levelForm y x = starRingEnd 𝕜 (Φ.levelForm x y) := by
  obtain ⟨f, rfl⟩ := Φ.exists_levelMap_eq x
  obtain ⟨g, rfl⟩ := Φ.exists_levelMap_eq y
  rw [levelForm_eq_boundaryValue hs, levelForm_eq_boundaryValue hs, ← hs.boundaryValue_star hΦ,
    TangleB.starCombination_mul, TangleB.starCombination_starCombination]

omit [∀ k, InvolutiveStar (L k)] in
/-- In a spherical planar algebra every closure by an annular tangle is the closure of a product
with a fixed tangle, also for combinations. -/
theorem exists_partitionFunction_act_eq_closureValue (hΦ : Φ.IsPlanar) (hsph : Φ.IsSpherical)
    {k : ℕ} (A : AnnularTangle L k 0) :
    ∃ E : TangleB L false k k, ∀ x : MonoidAlgebra 𝕜 (TangleB L false k k),
      Φ.partitionFunction false (MonoidAlgebra.mapDomain A.act x) =
        Φ.closureValue k (x * MonoidAlgebra.of 𝕜 _ E) := by
  obtain ⟨E, hE⟩ := hsph.exists_partitionFunction_act_eq A
  refine ⟨E, fun x => ?_⟩
  unfold Presentation.closureValue
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, zero_mul, MonoidAlgebra.mapDomain_zero]
  | add f g hf hg =>
    rw [MonoidAlgebra.mapDomain_add, Presentation.IsPlanar.partitionFunction_add hΦ, hf, hg,
      add_mul, MonoidAlgebra.mapDomain_add, Presentation.IsPlanar.partitionFunction_add hΦ]
  | single T d =>
    have e : ∀ S : TangleB L false 0 0,
        MonoidAlgebra.single S d = d • MonoidAlgebra.of 𝕜 _ S := fun S => by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, e, e,
      Presentation.IsPlanar.partitionFunction_smul hΦ,
      Presentation.IsPlanar.partitionFunction_smul hΦ, hE]

omit [∀ k, InvolutiveStar (L k)] in
/-- In a non-degenerate spherical planar algebra a combination of which every product has
closure of value zero presents zero. -/
theorem toFun_eq_zero_of_closureValue (hΦ : Φ.IsPlanar) (hsph : Φ.IsSpherical)
    (hnd : Φ.IsNondegenerate) {k : ℕ} (x : MonoidAlgebra 𝕜 (TangleB L false k k))
    (h : ∀ y, Φ.closureValue k (x * y) = 0) : Φ.toFun k x = 0 := by
  refine hnd k x fun A => ?_
  obtain ⟨E, hE⟩ := exists_partitionFunction_act_eq_closureValue hΦ hsph A
  rw [Presentation.IsPlanar.toFun_zero hΦ, hE, h, map_zero]

/-- **In a non-degenerate spherical planar algebra the value of `g* f` depends only on the
elements presented exactly when the reflection preserves the kernel.** -/
theorem starStable_iff_boundaryValue_congr (hΦ : Φ.IsPlanar) (hsph : Φ.IsSpherical)
    (hnd : Φ.IsNondegenerate) :
    StarStable Φ ↔ ∀ (a : ShadedObj)
      (f g g' : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)),
      Φ.levelMap a g = Φ.levelMap a g' →
        boundaryValue Φ a (TangleB.starCombination g * f) =
          boundaryValue Φ a (TangleB.starCombination g' * f) := by
  refine ⟨fun hs a f g g' h => boundaryValue_congr Φ a
    (by rw [Φ.levelMap_mul, Φ.levelMap_mul, hs.levelMap_congr h]), fun h k y hy => ?_⟩
  have key : ∀ (a : ShadedObj)
      (g f : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)),
      Φ.levelMap a g = 0 → boundaryValue Φ a (TangleB.starCombination g * f) = 0 := by
    intro a g f hg
    rw [h a f g 0 (hg.trans (map_zero (Φ.levelMap a)).symm), TangleB.starCombination_zero,
      zero_mul, boundaryValue_zero hΦ]
  have main : ∀ (j : ℕ) (y f : MonoidAlgebra 𝕜 (TangleB L false j j)), Φ.toFun j y = 0 →
      Φ.closureValue j (TangleB.starCombination y * f) = 0 := by
    intro j y f hy
    rcases j with _ | j
    · exact (boundaryValue_empty_false Φ _).symm.trans (key (.empty false) y f hy)
    · exact (boundaryValue_marked Φ j.succPNat _).symm.trans (key (.marked j.succPNat) y f hy)
  exact toFun_eq_zero_of_closureValue hΦ hsph hnd _ fun f => main k y f hy

omit [∀ k, InvolutiveStar (L k)] in
/-- In a planar algebra, if every product with a combination has closure of value zero, then
non-degeneracy is the statement that it presents zero. -/
theorem isNondegenerate_iff_closureValue (hΦ : Φ.IsPlanar) (hsph : Φ.IsSpherical) :
    Φ.IsNondegenerate ↔ ∀ (k : ℕ) (x : MonoidAlgebra 𝕜 (TangleB L false k k)),
      (∀ y, Φ.closureValue k (x * y) = 0) → Φ.toFun k x = 0 := by
  refine ⟨fun hnd k x => toFun_eq_zero_of_closureValue hΦ hsph hnd x, fun h k x hx => ?_⟩
  refine h k x fun y => Presentation.IsPlanar.closureValue_eq_zero hΦ k _ ?_
  let l := (Φ.toFun 0).toLinearMap ∘ₗ MonoidAlgebra.mapDomainLinearMap 𝕜 𝕜
    (TangleB.closure k : TangleB L false k k → TangleB L false 0 0)
  show l (x * y) = 0
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, map_zero]
  | add f g hf hg => rw [mul_add, map_add, hf, hg, add_zero]
  | single S d =>
    obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_closure_mul (L := L) S
    have e : ∀ z : MonoidAlgebra 𝕜 (TangleB L false k k),
        l (z * MonoidAlgebra.single S d) = d • Φ.toFun 0 (MonoidAlgebra.mapDomain A.act z) := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => rw [zero_mul, map_zero, MonoidAlgebra.mapDomain_zero, map_zero, smul_zero]
      | add f g hf hg =>
        rw [add_mul, map_add, hf, hg, MonoidAlgebra.mapDomain_add, map_add, smul_add]
      | single T c =>
        rw [MonoidAlgebra.single_mul_single]
        show Φ.toFun 0 (MonoidAlgebra.mapDomain (TangleB.closure k)
          (MonoidAlgebra.single (T * S) (c * d))) = _
        rw [MonoidAlgebra.mapDomain_single,
          MonoidAlgebra.mapDomain_single, ← map_smul, MonoidAlgebra.smul_single, smul_eq_mul,
          hA, mul_comm]
    rw [e, hx A, smul_zero]

/-- **Proposition 1.29 of Jones for the form**: a spherical planar *-algebra is non-degenerate
exactly when its form is non-degenerate at every boundary. -/
theorem isNondegenerate_iff_levelForm [∀ k, StarRing (P k)] (hs : StarStable Φ) (hΦ : Φ.IsPlanar)
    (hsph : Φ.IsSpherical) :
    Φ.IsNondegenerate ↔
      ∀ (a : ShadedObj) (x : Φ.levelSpace a), (∀ y, Φ.levelForm x y = 0) → x = 0 := by
  constructor
  · intro hnd a x hx
    obtain ⟨f, rfl⟩ := Φ.exists_levelMap_eq x
    refine Subtype.ext ?_
    show Φ.levelMap a f = 0
    have hv : ∀ g, boundaryValue Φ a (TangleB.starCombination g * f) = 0 := fun g => by
      rw [← levelForm_eq_boundaryValue hs f g]
      exact hx _
    have hall : ∀ (k : ℕ) (f : MonoidAlgebra 𝕜 (TangleB L false k k)),
        (∀ g, Φ.closureValue k (TangleB.starCombination g * f) = 0) → Φ.toFun k f = 0 := by
      intro k f hf
      refine toFun_eq_zero_of_closureValue hΦ hsph hnd f fun y => ?_
      rw [Presentation.closureValue_mul_comm]
      have := hf (TangleB.starCombination y)
      rwa [TangleB.starCombination_starCombination] at this
    rcases a with (_ | _) | k
    · exact hall 0 f fun g => (boundaryValue_empty_false Φ _).symm.trans (hv g)
    · have h1 := hv 1
      have key : ∀ z : MonoidAlgebra 𝕜 (TangleB L true 0 0),
          Φ.partitionFunction true (MonoidAlgebra.mapDomain (TangleB.closureRight 0)
            (TangleB.starCombination 1 * z)) = 0 →
          Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft z) = 0 := by
        intro z hz
        have e : TangleB.starCombination (1 : MonoidAlgebra 𝕜 (TangleB L true 0 0)) = 1 := by
          rw [MonoidAlgebra.one_def, TangleB.starCombination_single, map_one]
          rfl
        have ei : MonoidAlgebra.mapDomain (TangleB.closureRight 0) z = z := by
          rw [show (TangleB.closureRight 0 : TangleB L true 0 0 → TangleB L true 0 0) = id from
            rfl]
          ext
          simp
        rw [e, one_mul, ei] at hz
        rw [Presentation.IsPlanar.toFun_one hΦ, hz, map_zero]
      exact key f h1
    · exact hall k f fun g => (boundaryValue_marked Φ k _).symm.trans (hv g)
  · intro h
    refine (isNondegenerate_iff_closureValue hΦ hsph).2 fun k x hx => ?_
    have hlevel : ∀ (a : ShadedObj)
        (f : MonoidAlgebra 𝕜 (TangleB L (markShade a) a.weight a.weight)),
        (∀ g, boundaryValue Φ a (TangleB.starCombination g * f) = 0) → Φ.levelMap a f = 0 := by
      intro a f hf
      refine congrArg Subtype.val (h a ⟨Φ.levelMap a f, Φ.levelMap_mem a f⟩ fun y => ?_)
      obtain ⟨g, rfl⟩ := Φ.exists_levelMap_eq y
      rw [levelForm_eq_boundaryValue hs]
      exact hf g
    rcases k with _ | k
    · exact hlevel (.empty false) x fun g => ((boundaryValue_empty_false Φ _).trans
        (Presentation.closureValue_mul_comm Φ 0 _ x)).trans (hx _)
    · exact hlevel (.marked k.succPNat) x fun g => ((boundaryValue_marked Φ k.succPNat _).trans
        (Presentation.closureValue_mul_comm Φ _ _ x)).trans (hx _)

end Planar

end FurtherTheory
