/-
Intervals glued at a point, and the values of boundary fields at points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.ExactVectors
import Canon.Lemmas.FieldTheory.BVBFV.IntervalHalves
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FieldTheory.BVBFV.PointIntegral
import Canon.Lemmas.FieldTheory.BVBFV.SingleField
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.FurtherNotions.BVBFV.GluingUnion

/-!
# Intervals glued at a point

The right end of one interval, carrying `𝔹`, is glued to the left end of another, carrying `𝔸`.
On a boundary of dimension zero the fields are functions, and their values at the points are the
coordinates of the fields.

## Main definitions

* `FurtherNotions.GluedState.joined s₁ s₂`: two intervals glued to one.
* `FurtherNotions.GluedState.arcs`, `FurtherNotions.GluedState.twoArcs`: gluings with one and with two
  points in the seam.
* `FurtherNotions.GluedState.valueA y`, `FurtherNotions.GluedState.valueB y`: values at a boundary point.
-/

open scoped Manifold ContDiff
open Set Manifold Function Topology Module
open BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV.DisjointUnion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

/-- The unit interval, a manifold of dimension `0 + 1`. -/
local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

/-- The outer ends of the two intervals are those that are not glued. -/
theorem range_outerEnds :
    range outerEnds = Sum.inl '' (range Sum.inr)ᶜ ∪ Sum.inr '' (range Sum.inl)ᶜ := by
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨u | u, rfl⟩
    · exact Or.inl ⟨Sum.inl u, fun ⟨_, h⟩ => Sum.inr_ne_inl h, rfl⟩
    · exact Or.inr ⟨Sum.inr u, fun ⟨_, h⟩ => Sum.inl_ne_inr h, rfl⟩
  · rintro (⟨u | u, hu, rfl⟩ | ⟨u | u, hu, rfl⟩)
    exacts [⟨Sum.inl u, rfl⟩, absurd ⟨u, rfl⟩ hu, absurd ⟨u, rfl⟩ hu, ⟨Sum.inr u, rfl⟩]

/-- Two unit intervals glued to one, the right end of the first, with the field `𝔹`, to the left end
of the second, with the field `𝔸`. -/
def joined (s₁ s₂ : Set Ends) (h₁ : ∀ z, Sum.inr z ∉ s₁) (h₂ : ∀ z, Sum.inl z ∈ s₂) :
    BoundaryGluing (interval s₁) (interval s₂) (interval (gluedPart s₁ s₂)) where
  S := EuclideanSpace ℝ (Fin 0)
  seamOrientation := Manifold.Orientation.euclidean 0
  seam₁ := Sum.inr
  seam₁_spec := ⟨ContMDiff.inr, IsEmbedding.inr, Manifold.Orientation.preserves_inr _ _,
    isClopen_range_inr, by rintro _ ⟨u, rfl⟩; exact h₁ u⟩
  seam₂ := Sum.inl
  seam₂_spec := ⟨ContMDiff.inl, IsEmbedding.inl, by
      have h := Manifold.Orientation.preserves_inl (Manifold.Orientation.euclidean 0)
        (-Manifold.Orientation.euclidean 0)
      intro x
      obtain ⟨A, hA, hA'⟩ := h x
      exact ⟨A, hA, hA'.trans (neg_neg _).symm⟩,
    isClopen_range_inl, by rintro _ ⟨u, rfl⟩; exact h₂ u⟩
  seam := fun _ => middle
  fold := Sum.elim lower upper
  isCutAlong := isCutAlong_halves
  preserves_fold := (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨preserves_halfMap 0 ⟨le_rfl, by norm_num⟩, preserves_halfMap (1 / 2) ⟨by norm_num, le_rfl⟩⟩
  outer := outerEnds
  outer_spec := by
    refine ⟨(ContMDiff.inl (M := Ends) (M' := Ends)).comp (ContMDiff.inl
      (M := EuclideanSpace ℝ (Fin 0)) (M' := EuclideanSpace ℝ (Fin 0))) |>.sumElim
      ((ContMDiff.inr (M := Ends) (M' := Ends)).comp (ContMDiff.inr
        (M := EuclideanSpace ℝ (Fin 0)) (M' := EuclideanSpace ℝ (Fin 0)))),
      Sum.inl_injective.sumMap Sum.inr_injective, range_outerEnds, ?_, rfl⟩
    rintro (u | u)
    exacts [lower_zero.symm, upper_one.symm]

section Fields

variable {n : ℕ} {P : PolarisedManifold n} {s : Set P.N} {q : ℕ}

/-- An `𝔸`-field given on a part of `∂₁M`. -/
def fieldA (h : s ⊆ P.aPart) (α : formsOn P s q) : (stateFields P).Point :=
  ⟨Sum.inr (Sum.inl q), α.1, α.2.1, fun y hy => α.2.2 y fun h' => hy (h h')⟩

/-- A `𝔹`-field given on a part of `∂₂M`. -/
def fieldB (h : s ⊆ P.bPart) (β : formsOn P s q) : (stateFields P).Point :=
  ⟨Sum.inr (Sum.inr q), β.1, β.2.1, fun y hy => β.2.2 y fun h' => hy (h h')⟩

end Fields

/-- The integral of a product of two functions over finitely many positive points. -/
theorem integral_wedge_pullback {S N₁ N₂ : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) S] [IsManifold (𝓡 0) ∞ S] [T2Space S]
    [SigmaCompactSpace S] [Fintype S] [TopologicalSpace N₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N₁] [TopologicalSpace N₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N₂] (o : Manifold.Orientation (𝓡 0) S)
    (ho : ∀ x v, frameSign (o.toFun x) v = 1) (f : S → N₁) (g : S → N₂)
    (η : (y : N₁) → TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ)
    (θ : (y : N₂) → TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ) :
    integral (𝓡 0) o (wedgeForms (pullback (𝓡 0) (𝓡 0) f η) (pullback (𝓡 0) (𝓡 0) g θ)) =
      ∑ x, η (f x) ![] * θ (g x) ![] := by
  refine (integral_eq_sum_of_dim_zero o _).trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [ho, one_mul]
  refine (LocalCohomology.wedgeAt_degree_zero (E := EuclideanSpace ℝ (Fin 0)) _ _ _).trans
    (congrArg₂ (· * ·) ?_ ?_)
  · exact congrArg (η (f x)) (funext fun i => i.elim0)
  · exact congrArg (θ (g x)) (funext fun i => i.elim0)

/-- The unit interval with the field `𝔸` at `0` and the field `𝔹` at `1`. -/
abbrev arc : PolarisedManifold 0 :=
  interval leftEnd

/-- The interval glued from two of these. -/
abbrev gluedArc : PolarisedManifold 0 :=
  interval (gluedPart leftEnd leftEnd)

/-- The end `0`. -/
abbrev pointZero : Ends :=
  Sum.inl 0

/-- The end `1`. -/
abbrev pointOne : Ends :=
  Sum.inr 0

/-- Two arcs glued to one: the end `1` of the first to the end `0` of the second. -/
abbrev arcs : BoundaryGluing arc arc gluedArc :=
  joined leftEnd leftEnd (fun _ ⟨_, h⟩ => Sum.inl_ne_inr h) fun z => ⟨z, rfl⟩

/-- Two copies of this gluing side by side, with two points in the seam. -/
abbrev twoArcs : BoundaryGluing (arc.disjointUnion arc) (arc.disjointUnion arc)
    (gluedArc.disjointUnion gluedArc) :=
  gluingUnion arcs arcs

/-- The seam is one point. -/
abbrev uniqueSeam (s₁ s₂ : Set Ends) (h₁ : ∀ z, Sum.inr z ∉ s₁) (h₂ : ∀ z, Sum.inl z ∈ s₂) :
    Unique (joined s₁ s₂ h₁ h₂).S :=
  ⟨⟨(0 : EuclideanSpace ℝ (Fin 0))⟩, fun z => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) z 0⟩

/-- The integral over the seam of two glued intervals is a value. -/
theorem integral_joined {s₁ s₂ : Set Ends} (h₁ : ∀ z, Sum.inr z ∉ s₁) (h₂ : ∀ z, Sum.inl z ∈ s₂)
    (η : (y : (interval s₁).N) → TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ)
    (θ : (y : (interval s₂).N) → TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ) :
    integral (𝓡 0) (joined s₁ s₂ h₁ h₂).seamOrientation (wedgeForms
      (pullback (𝓡 0) (𝓡 0) (joined s₁ s₂ h₁ h₂).seam₁ η)
      (pullback (𝓡 0) (𝓡 0) (joined s₁ s₂ h₁ h₂).seam₂ θ)) = η pointOne ![] * θ pointZero ![] :=
  let _ := uniqueSeam s₁ s₂ h₁ h₂
  (integral_wedge_pullback (joined s₁ s₂ h₁ h₂).seamOrientation
    (fun x v => (frameSign_euclidean_zero x v).1) (joined s₁ s₂ h₁ h₂).seam₁
    (joined s₁ s₂ h₁ h₂).seam₂ η θ).trans (Fintype.sum_unique fun x =>
      η ((joined s₁ s₂ h₁ h₂).seam₁ x) ![] * θ ((joined s₁ s₂ h₁ h₂).seam₂ x) ![])

local instance : Unique arcs.S :=
  uniqueSeam _ _ _ _

local instance : Fintype twoArcs.S :=
  inferInstanceAs (Fintype (arcs.S ⊕ arcs.S))

/-- The integral over the seam of two copies of the arcs is a sum of two values. -/
theorem integral_twoArcs
    (η θ : (y : (arc.disjointUnion arc).N) → TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ) :
    integral (𝓡 0) twoArcs.seamOrientation (wedgeForms
      (pullback (𝓡 0) (𝓡 0) twoArcs.seam₁ η) (pullback (𝓡 0) (𝓡 0) twoArcs.seam₂ θ)) =
        η (Sum.inl pointOne) ![] * θ (Sum.inl pointZero) ![] +
          η (Sum.inr pointOne) ![] * θ (Sum.inr pointZero) ![] := by
  refine (integral_wedge_pullback twoArcs.seamOrientation (fun x v => ?_)
    twoArcs.seam₁ twoArcs.seam₂ η θ).trans ?_
  · rcases x with x | x
    exacts [(frameSign_euclidean_zero x v).1, (frameSign_euclidean_zero x v).1]
  · refine (Fintype.sum_sum_type _).trans ?_
    rw [Fintype.sum_unique, Fintype.sum_unique]
    rfl

section Values

variable {P : PolarisedManifold 0}

/-- The value of a function on the boundary at a point. -/
def evalAt {s : Set P.N} (y : P.N) : formsOn P s 0 →ₗ[ℝ] ℂ :=
  Complex.ofRealCLM.toLinearMap ∘ₗ
    { toFun := fun β => β.1 y ![], map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

open scoped Classical in
/-- The function that is one at the point `y` of the part `s` and zero elsewhere. -/
def unitAt (s : Set P.N) (y : P.N) : formsOn P s 0 :=
  ⟨fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) z) (Fin 0)
      (if z = y ∧ y ∈ s then 1 else 0),
    fun _ => contDiffOn_const.congr fun u _ =>
      congrArg _ (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) u 0),
    fun z hz => ContinuousAlternatingMap.ext fun _ =>
      if_neg fun h : z = y ∧ y ∈ s => hz (h.1 ▸ h.2)⟩

/-- Its value at `y`. -/
theorem unitAt_self {s : Set P.N} {y : P.N} (hy : y ∈ s) : (unitAt s y).1 y ![] = 1 :=
  if_pos ⟨rfl, hy⟩

/-- Its value at another point. -/
theorem unitAt_of_ne {s : Set P.N} {y z : P.N} (h : z ≠ y) : (unitAt s y).1 z ![] = 0 :=
  if_neg fun h' => h h'.1

/-- On a boundary of dimension zero there are no forms of positive degree. -/
theorem formsOn_eq_zero {s : Set P.N} {q : ℕ} (hq : q ≠ 0) (β : formsOn P s q) : β = 0 := by
  refine Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v => ?_)
  exact (β.1 y).map_coord_zero ⟨0, Nat.pos_of_ne_zero hq⟩
    (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

/-- Two functions that are zero off one point are proportional. -/
theorem eq_smul_of_support {s : Set P.N} {y : P.N} {u b : formsOn P s 0} (hu : u.1 y ![] ≠ 0)
    (hu' : ∀ z ≠ y, u.1 z = 0) (hb : ∀ z ≠ y, b.1 z = 0) :
    b = (b.1 y ![] / u.1 y ![]) • u := by
  refine Subtype.ext (funext fun z => ContinuousAlternatingMap.ext fun v => ?_)
  show _ = b.1 y ![] / u.1 y ![] * u.1 z v
  rcases eq_or_ne z y with rfl | hz
  · rw [Subsingleton.elim v ![], div_mul_cancel₀ _ hu]
  · rw [hu' z hz, hb z hz]
    exact (mul_zero _).symm

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- A formal function is linear in a field `𝔹` at a point. -/
theorem apply_fieldB
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ) {y : P.N}
    {u b : formsOn P P.bPart 0} (hu : u.1 y ![] ≠ 0) (hu' : ∀ z ≠ y, u.1 z = 0)
    (hb : ∀ z ≠ y, b.1 z = 0) (pre post : List _) :
    f (pre ++ ⟨Sum.inr (Sum.inr 0), b⟩ :: post) =
      (b.1 y ![] / u.1 y ![]) • f (pre ++ ⟨Sum.inr (Sum.inr 0), u⟩ :: post) :=
  (congrArg (fun δ => f (pre ++ ⟨Sum.inr (Sum.inr 0), δ⟩ :: post))
    (eq_smul_of_support hu hu' hb)).trans (hf.2.1 pre post (Sum.inr (Sum.inr 0)) _ u)

/-- A formal function vanishes on two fields `𝔹` at one point, which are odd. -/
theorem apply_fieldB_fieldB
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ) {y : P.N}
    {q q' : ℕ} (b : formsOn P P.bPart q) (b' : formsOn P P.bPart q') (hb : ∀ z ≠ y, b.1 z = 0)
    (hb' : ∀ z ≠ y, b'.1 z = 0) (l : List _) :
    f (⟨Sum.inr (Sum.inr q), b⟩ :: ⟨Sum.inr (Sum.inr q'), b'⟩ :: l) = 0 := by
  by_cases h0 : b = 0
  · rw [h0]
    exact apply_zero_entry hf [] _ rfl
  obtain rfl : q = 0 := by_contra fun hq => h0 (formsOn_eq_zero hq b)
  rcases eq_or_ne q' 0 with rfl | hq
  swap
  · rw [formsOn_eq_zero hq b']
    exact apply_zero_entry hf [_] _ rfl
  have hy : b.1 y ![] ≠ 0 := fun hy => h0 <| by
    refine Subtype.ext (funext fun z => ContinuousAlternatingMap.ext fun v => ?_)
    rcases eq_or_ne z y with rfl | hz
    · rw [Subsingleton.elim v ![], hy]
      rfl
    · rw [hb z hz]
      rfl
  refine (apply_fieldB hf hy hb hb' [_] l).trans (smul_eq_zero_of_right _ ?_)
  have h := hf.2.2 [] l ⟨Sum.inr (Sum.inr 0), b⟩ ⟨Sum.inr (Sum.inr 0), b⟩
  have hk : koszulSign ℂ (((0 : ℕ) : ℤ) - 1 - (0 : ℕ)) (((0 : ℕ) : ℤ) - 1 - (0 : ℕ)) = -1 := by
    simp [koszulSign]
  exact self_eq_neg.1 (h.trans ((congrArg (· * _) hk).trans (neg_one_mul _)))

variable (V) in
/-- The value `𝔸 (y)`, a function of the fields. -/
def valueA (y : P.N) : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ
  | [⟨Sum.inr (Sum.inl 0), α⟩] => (α.1 y ![] : ℝ)
  | _ => 0

variable (V) in
/-- The value `𝔹 (y)`, a function of the fields. -/
def valueB (y : P.N) : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ
  | [⟨Sum.inr (Sum.inr 0), β⟩] => (β.1 y ![] : ℝ)
  | _ => 0

/-- The value `𝔸 (y)` as a function of one boundary field. -/
theorem valueA_eq (y : P.N) : valueA V y = singleField V (Sum.inl 0) (evalAt (s := P.aPart) y) := by
  funext l
  rcases l with _ | ⟨⟨i | (_ | i) | i, a⟩, _ | ⟨x, l⟩⟩
  all_goals first | rfl | skip
  · exact (singleField_self (V := V) (P := P) (j := Sum.inl 0) (evalAt (s := P.aPart) y) a).symm
  · exact (singleField_of_ne _ (fun h => Nat.succ_ne_zero i (Sum.inl_injective h)) a).symm
  · exact (singleField_of_ne _ Sum.inr_ne_inl a).symm

/-- The value `𝔹 (y)` as a function of one boundary field. -/
theorem valueB_eq (y : P.N) : valueB V y = singleField V (Sum.inr 0) (evalAt (s := P.bPart) y) := by
  funext l
  rcases l with _ | ⟨⟨i | i | (_ | i), a⟩, _ | ⟨x, l⟩⟩
  all_goals first | rfl | skip
  · exact (singleField_of_ne _ Sum.inl_ne_inr a).symm
  · exact (singleField_self (V := V) (P := P) (j := Sum.inr 0) (evalAt (s := P.bPart) y) a).symm
  · exact (singleField_of_ne _ (fun h => Nat.succ_ne_zero i (Sum.inr_injective h)) a).symm

/-- The value `𝔸 (y)` of a field. -/
theorem valueA_apply (y : P.N) (α : formsOn P P.aPart 0) :
    valueA V y [⟨Sum.inr (Sum.inl 0), α⟩] = (α.1 y ![] : ℝ) :=
  rfl

/-- The value `𝔹 (y)` of a field. -/
theorem valueB_apply (y : P.N) (β : formsOn P P.bPart 0) :
    valueB V y [⟨Sum.inr (Sum.inr 0), β⟩] = (β.1 y ![] : ℝ) :=
  rfl

/-- The value `𝔸 (y)` is a formal function. -/
theorem valueA_mem (y : P.N) : valueA V y ∈ formalFunctionals _ ℂ :=
  valueA_eq (V := V) y ▸ singleField_mem _

/-- The value `𝔹 (y)` is a formal function. -/
theorem valueB_mem (y : P.N) : valueB V y ∈ formalFunctionals _ ℂ :=
  valueB_eq (V := V) y ▸ singleField_mem _

/-- The value `𝔸 (y)` is zero except on single fields. -/
theorem valueA_of_length (y : P.N) {l : List _} (h : l.length ≠ 1) : valueA V y l = 0 :=
  (congrFun (valueA_eq y) l).trans (singleField_of_length _ h)

/-- The value `𝔹 (y)` is zero except on single fields. -/
theorem valueB_of_length (y : P.N) {l : List _} (h : l.length ≠ 1) : valueB V y l = 0 :=
  (congrFun (valueB_eq y) l).trans (singleField_of_length _ h)

end Values

section Products

variable {W : GradedSpace.{0}} {f g : List W.Point → ℂ}

/-- The product of two linear functions is zero except on pairs. -/
theorem mul_of_length (hf : ∀ l, l.length ≠ 1 → f l = 0) (hg : ∀ l, l.length ≠ 1 → g l = 0)
    {l : List W.Point} (hl : l.length ≠ 2) : mul f g l = 0 := by
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  have h := (length_and_degree_of_mem_splits hs).1
  by_cases h1 : s.1.length = 1
  · rw [hg s.2.1 (by omega), mul_zero, mul_zero]
  · rw [hf s.1 h1, zero_mul, mul_zero]

/-- The product of two linear functions on a pair. -/
theorem mul_pair (hf : ∀ l, l.length ≠ 1 → f l = 0) (hg : ∀ l, l.length ≠ 1 → g l = 0)
    (x y : W.Point) : mul f g [x, y] =
      f [x] * g [y] + koszulSign ℂ (W.degree x.1) (W.degree y.1) * (f [y] * g [x]) := by
  simp [mul, splits, hf [] (by simp), hg [] (by simp), GradedSpace.listDegree, add_comm]

end Products

section Pairs

variable {P : PolarisedManifold 0} {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The product `𝔸 (y) 𝔸 (y')` is zero except on pairs. -/
theorem mul_valueA_of_length (y y' : P.N) {l : List _} (hl : l.length ≠ 2) :
    mul (valueA V y) (valueA V y') l = 0 :=
  mul_of_length (fun _ => valueA_of_length y) (fun _ => valueA_of_length y') hl

/-- The product `𝔹 (y) 𝔹 (y')` is zero except on pairs. -/
theorem mul_valueB_of_length (y y' : P.N) {l : List _} (hl : l.length ≠ 2) :
    mul (valueB V y) (valueB V y') l = 0 :=
  mul_of_length (fun _ => valueB_of_length y) (fun _ => valueB_of_length y') hl

/-- The product `𝔸 (y) 𝔸 (y')` of odd variables on two fields. -/
theorem mul_valueA (y y' : P.N) (α α' : formsOn P P.aPart 0) :
    mul (valueA V y) (valueA V y')
        [⟨Sum.inr (Sum.inl 0), α⟩, ⟨Sum.inr (Sum.inl 0), α'⟩] =
      (α.1 y ![] * α'.1 y' ![] - α'.1 y ![] * α.1 y' ![] : ℝ) := by
  refine (mul_pair (fun _ => valueA_of_length y) (fun _ => valueA_of_length y') _ _).trans ?_
  have hk : koszulSign ℂ ((1 : ℤ) - (0 : ℕ)) ((1 : ℤ) - (0 : ℕ)) = -1 := by simp [koszulSign]
  rw [valueA_apply, valueA_apply, valueA_apply, valueA_apply]
  refine (congrArg (_ + · * _) hk).trans ?_
  push_cast
  ring

/-- The product `𝔹 (y) 𝔹 (y')` of odd variables on two fields. -/
theorem mul_valueB (y y' : P.N) (β β' : formsOn P P.bPart 0) :
    mul (valueB V y) (valueB V y')
        [⟨Sum.inr (Sum.inr 0), β⟩, ⟨Sum.inr (Sum.inr 0), β'⟩] =
      (β.1 y ![] * β'.1 y' ![] - β'.1 y ![] * β.1 y' ![] : ℝ) := by
  refine (mul_pair (fun _ => valueB_of_length y) (fun _ => valueB_of_length y') _ _).trans ?_
  have hk : koszulSign ℂ (((0 : ℕ) : ℤ) - 1 - (0 : ℕ)) (((0 : ℕ) : ℤ) - 1 - (0 : ℕ)) = -1 := by
    simp [koszulSign]
  rw [valueB_apply, valueB_apply, valueB_apply, valueB_apply]
  refine (congrArg (_ + · * _) hk).trans ?_
  push_cast
  ring

end Pairs

end FurtherNotions.GluedState
