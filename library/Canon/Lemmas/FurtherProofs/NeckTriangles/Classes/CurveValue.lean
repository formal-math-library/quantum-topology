/-
The terms of the index of a class that live on its circles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CarriedPush
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CarriedValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TriangleSplit

/-!
# The value of a class on its circles

The index of a class is a sum of values of its domain at the zeros of a section and of terms that
live on the circles.  The latter are kept by an open embedding with derivative the identity along
the circles that carries the data, and are additive when one more circle is appended to each family.

## Main definitions

* `FurtherProofs.NeckTriangles.curveValue`: the terms on the circles.
* `FurtherProofs.NeckTriangles.HasCornersIn`: the corners are points of a set.
* `FurtherProofs.NeckTriangles.IsEmbeddedData`: data that agree through an embedding.

## Main results

* `FurtherProofs.NeckTriangles.IsEmbeddedData.curveValue_comp`: the carried value.
* `FurtherProofs.NeckTriangles.curveValue_snoc`: one more circle on each family.
-/

open Set Manifold3 FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment FloerTheory.AbsoluteGrading HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T] {d : ℕ}

/-- Angles on one more circle for each family are those on the first ones and on the last one. -/
theorem snoc_init (O : TriangleAngles (d + 1)) :
    TriangleAngles.snoc ⟨fun k => O.startA k.castSucc, fun k => O.endA k.castSucc,
      fun k => O.startC k.castSucc, fun k => O.endC k.castSucc, fun k => O.startB k.castSucc,
      fun k => O.endB k.castSucc⟩ ⟨fun _ => O.startA (Fin.last d), fun _ => O.endA (Fin.last d),
      fun _ => O.startC (Fin.last d), fun _ => O.endC (Fin.last d),
      fun _ => O.startB (Fin.last d), fun _ => O.endB (Fin.last d)⟩ = O := by
  have h : ∀ s : Fin (d + 1) → ℝ, Fin.snoc (fun k => s k.castSucc) (s (Fin.last d)) = s :=
    Fin.snoc_init_self
  simp only [TriangleAngles.snoc, h]

/-- The corners at the angles `O` are points of `W`. -/
def HasCornersIn (W : Set S) (a b c : Fin d → Circle → S) (O : TriangleAngles d) : Prop :=
  ∀ k, (a k (Circle.exp (O.startA k)) ∈ W ∧ a k (Circle.exp (O.endA k)) ∈ W) ∧
    (b k (Circle.exp (O.startB k)) ∈ W ∧ b k (Circle.exp (O.endB k)) ∈ W) ∧
    (c k (Circle.exp (O.startC k)) ∈ W ∧ c k (Circle.exp (O.endC k)) ∈ W)

/-- The data on two surfaces agree along `U` through an open embedding that preserves orientation
and has there derivative the identity. -/
structure IsEmbeddedData (f : OpenPartialHomeomorph S T) (I : IndexData S) (I' : IndexData T)
    (U : Set S) : Prop extends IsCarriedData f I I' U where
  /-- The embedding is continuously differentiable. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f f.source
  /-- It preserves orientation. -/
  orientation : IsOrientationPreservingOn f f.source
  /-- Its derivative is the identity. -/
  mfderiv_eq : ∀ p ∈ U,
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ

variable {f : OpenPartialHomeomorph S T} {I : IndexData S} {I' : IndexData T} {U W : Set S} {z : S}
  {a b c : Fin d → Circle → S} {O : TriangleAngles d}

/-- The increments of the carried field are those of the field. -/
theorem IsEmbeddedData.edgeTurning_comp (h : IsEmbeddedData f I I' U) (ha : circleSet a ⊆ U)
    (s t : Fin d → ℝ) : edgeTurning I' (fun k => f ∘ a k) s t = edgeTurning I a s t := by
  refine Finset.sum_congr rfl fun k _ => increment_congr fun u _ => ?_
  have hu := ha (mem_iUnion.2 ⟨k, mem_range_self (Circle.exp u)⟩)
  have hd := h.mfderiv_eq _ hu
  have h1 : holFactor f (a k (Circle.exp u)) = 1 := by
    rw [holFactor, hd]
    simp [clmHol]
  have h2 : I'.field (f (a k (Circle.exp u))) = I.field (a k (Circle.exp u)) := by
    rw [h.field _ hu, hd]
    rfl
  simp only [fieldRatio, Function.comp_apply, h2, h.sect _ hu, h1, one_pow, one_mul]

/-- The terms on the circles of the index of a class with domain `f` and angles `O`, multiplied by
eight times `π i`: the values at the pushes of the first corner, the turns at the corners, the pair
increments and the increments of the field. -/
def curveValue (I : IndexData S) (a b c : Fin d → Circle → S) (f : S → ℤ) (O : TriangleAngles d) :
    ℂ :=
  ((4 * pushValues I a f O + 4 * cornerTurns I a b c O : ℤ) : ℂ) * (2 * π * Complex.I) -
    4 * edgeBoxes I a b c O +
    (edgeTurning I a O.startA O.endA + edgeTurning I c O.startC O.endC +
      edgeTurning I b O.startB O.endB)

/-- The terms depend on the domain through its values at the pushes of the first corner. -/
theorem curveValue_add_const {f g : S → ℤ} {κ : ℤ} (h : ∀ k t, t = I.time ∨ t = -I.time →
      f (I.push t (a k (Circle.exp (O.startA k)))) =
        g (I.push t (a k (Circle.exp (O.startA k)))) + κ) :
    curveValue I a b c f O =
      curveValue I a b c g O + (8 * d * κ : ℤ) * (2 * π * Complex.I) := by
  have e : pushValues I a f O = pushValues I a g O + 2 * d * κ := by
    simp only [pushValues, h _ _ (Or.inl rfl), h _ _ (Or.inr rfl), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [curveValue, e]
  push_cast
  ring

variable [RiemannSurface S] [Nonempty S] [RiemannSurface T] [Nonempty T]

/-! ### Carried data -/

omit [Nonempty S] [Nonempty T] in
/-- A push of a surface is read on another one near a compact set along which the derivative of an
open embedding is the identity. -/
theorem exists_push_of_embedding (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f.symm f.target)
    {Φ' : ℝ → T → T} {V' : T → ℂ} (hΦ' : IsPush Φ' V') (hU : IsCompact U) (hUs : U ⊆ f.source)
    (hid : ∀ p ∈ U,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm (f p) : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ) :
    ∃ Φ V, IsPush Φ V ∧ (∀ p ∈ U, V p = V' (f p)) ∧ ∃ ε > (0 : ℝ), ∀ t, |t| < ε → ∀ p ∈ U,
      Φ t p ∈ f.source ∧ Φ' t (f p) = f (Φ t p) := by
  obtain ⟨Φ, V, hΦ, ⟨ε, hε, hag⟩, hV⟩ := exists_carriedPush f.symm hf hΦ'
    (hU.image_of_continuousOn (f.continuousOn.mono hUs))
    (image_subset_iff.2 fun p hp => f.map_source (hUs hp))
  refine ⟨Φ, V, hΦ, fun p hp => ?_, ε, hε, fun t ht p hp => ?_⟩
  · have e := hV _ ⟨p, hp, rfl⟩
    rw [f.left_inv (hUs hp), hid p hp] at e
    exact e
  · obtain ⟨hm, he⟩ := hag t ht.le _ ⟨p, hp, rfl⟩
    rw [f.left_inv (hUs hp)] at he
    rw [he]
    exact ⟨f.map_target hm, (f.right_inv hm).symm⟩

omit [RiemannSurface S] [Nonempty S] [RiemannSurface T] [Nonempty T] in
/-- Data that agree along a set through an embedding with derivative the identity there. -/
theorem isEmbeddedData (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f f.source)
    (hfo : IsOrientationPreservingOn f f.source) (hUs : U ⊆ f.source)
    (hid : ∀ p ∈ U, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ)
    (ht : I'.time = I.time)
    (hΦ : ∀ u, |u| = |I.time| → ∀ p ∈ U, I.push u p ∈ f.source ∧ I'.push u (f p) = f (I.push u p))
    (hV : ∀ p ∈ U, I.field p = I'.field (f p)) (hσ : ∀ p ∈ U, I'.sect (f p) = I.sect p) :
    IsEmbeddedData f I I' U where
  subset := hUs
  time := ht
  push := hΦ
  field p hp := by
    rw [hid p hp]
    exact (hV p hp).symm
  sect p hp := by
    rw [holFactor, hid p hp, hσ p hp]
    simp [clmHol]
  contMDiffOn := hf
  orientation := hfo
  mfderiv_eq := hid

/-- The carried pair increments of two systems. -/
theorem IsEmbeddedData.pushBox_comp (h : IsEmbeddedData f I I' U) (hI : IsIndexData I W z)
    (hA : IsSystemData I W z a) (hB : IsSystemData I W z b) (ha : circleSet a ⊆ U)
    (hb : circleSet b ⊆ U) {x x' y y' : Fin d → ℝ}
    (hx : ∀ k, a k (Circle.exp (x k)) ∈ W ∧ a k (Circle.exp (x' k)) ∈ W)
    (hy : ∀ k, b k (Circle.exp (y k)) ∈ W ∧ b k (Circle.exp (y' k)) ∈ W) :
    pushBox (I'.push I'.time) (fun k => f ∘ a k) (fun k => f ∘ b k) x x' y y' =
      pushBox (I.push I.time) a b x x' y y' := by
  have hU : ∀ {g : Fin d → Circle → S}, circleSet g ⊆ U → ∀ k t, g k t ∈ U := fun hg k t =>
    hg (mem_iUnion.2 ⟨k, mem_range_self t⟩)
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show ((I'.push I'.time ∘ (f ∘ b l)) ∘ Circle.exp) =
      f ∘ ((I.push I.time ∘ b l) ∘ Circle.exp) from funext fun t => by
        simp only [Function.comp_apply, h.time, (h.push _ rfl _ (hU hb l _)).2],
    show ((f ∘ a k) ∘ Circle.exp) = f ∘ (a k ∘ Circle.exp) from rfl]
  refine pairIncrement_map f.open_source h.contMDiffOn h.orientation f.injOn
    ((hA.family.continuous k).comp Circle.exp.continuous)
    (((hI.push.continuous.comp (Continuous.prodMk continuous_const (hB.family.continuous l))) :
        Continuous fun t => I.push I.time (b l t)).comp Circle.exp.continuous)
    (fun t => h.subset (hU ha k _)) (fun t => (h.push _ rfl _ (hU hb l _)).1) ?_
  rintro ⟨p, q⟩ (⟨-, hq⟩ | ⟨hp, -⟩)
  · have hw : b l (Circle.exp q) ∈ W := by
      rcases hq with rfl | rfl
      exacts [(hy l).1, (hy l).2]
    exact hA.points.symm.ne hI.push.apply_zero hI.ne_zero le_rfl
      (mem_iUnion.2 ⟨k, mem_range_self _⟩) hw
  · have hw : a k (Circle.exp p) ∈ W := by
      rcases hp with rfl | rfl
      exacts [(hx k).1, (hx k).2]
    exact hB.points.ne hI.push.apply_zero hI.ne_zero le_rfl hw
      (mem_iUnion.2 ⟨l, mem_range_self _⟩)

/-- **The carried value** is the value of the function read back. -/
theorem IsEmbeddedData.curveValue_comp (h : IsEmbeddedData f I I' U) (hI : IsIndexData I W z)
    (hA : IsSystemData I W z a) (hB : IsSystemData I W z b) (hC : IsSystemData I W z c)
    (ha : circleSet a ⊆ U) (hb : circleSet b ⊆ U) (hc : circleSet c ⊆ U)
    (hO : HasCornersIn W a b c O) (g : T → ℤ) :
    curveValue I' (fun k => f ∘ a k) (fun k => f ∘ b k) (fun k => f ∘ c k) g O =
      curveValue I a b c (g ∘ f) O := by
  have hturn : ∀ {e e' : Fin d → Circle → S}, IsSystemData I W z e → IsSystemData I W z e' →
      circleSet e ⊆ U → circleSet e' ⊆ U → ∀ p ∈ U,
      Index.turnTerm (fun k => f ∘ e k) (fun k => f ∘ e' k) I'.field (f p) =
        Index.turnTerm e e' I.field p := fun he he' hu hu' _ hp =>
    turnTerm_carried h.contMDiffOn h.orientation h.toIsCarriedData he.family he'.family hu hu' hp
  have hmem : ∀ {e : Fin d → Circle → S}, circleSet e ⊆ U → ∀ k t, e k t ∈ U := fun he k t =>
    he (mem_iUnion.2 ⟨k, mem_range_self t⟩)
  have e₁ : pushValues I' (fun k => f ∘ a k) g O = pushValues I a (g ∘ f) O := by
    simp only [pushValues, Function.comp_apply, h.time, (h.push _ rfl _ (hmem ha _ _)).2,
      (h.push _ (abs_neg _) _ (hmem ha _ _)).2]
  have e₂ : cornerTurns I' (fun k => f ∘ a k) (fun k => f ∘ b k) (fun k => f ∘ c k) O =
      cornerTurns I a b c O := by
    simp only [cornerTurns, Function.comp_apply, hturn hA hC ha hc _ (hmem ha _ _),
      hturn hA hB ha hb _ (hmem ha _ _), hturn hB hC hb hc _ (hmem hb _ _)]
  simp only [curveValue, e₁, e₂, edgeBoxes, h.edgeTurning_comp ha, h.edgeTurning_comp hb,
    h.edgeTurning_comp hc,
    h.pushBox_comp hI hC hA hc ha (fun k => (hO k).2.2) fun k => (hO k).1,
    h.pushBox_comp hI hB hA hb ha (fun k => (hO k).2.1) fun k => (hO k).1,
    h.pushBox_comp hI hB hC hb hc (fun k => (hO k).2.1) fun k => (hO k).2.2]

/-! ### One more circle -/

/-- **The value is additive** when a circle is appended to each family, apart from the others. -/
theorem curveValue_snoc (I : IndexData S)
    (hφ : Continuous (I.push I.time)) {e₀ e₁ e₂ : Circle → S} (ha : ∀ k, Continuous (a k))
    (hb : ∀ k, Continuous (b k)) (hc : ∀ k, Continuous (c k)) (h₀ : Continuous e₀)
    (h₁ : Continuous e₁) (h₂ : Continuous e₂)
    (hdis : Disjoint (circleSet a ∪ circleSet b ∪ circleSet c) (range e₀ ∪ range e₁ ∪ range e₂))
    (hmix : ∀ p ∈ circleSet a ∪ circleSet b ∪ circleSet c, ∀ q ∈ range e₀ ∪ range e₁ ∪ range e₂,
      p ≠ I.push I.time q ∧ q ≠ I.push I.time p)
    (f : S → ℤ) (O : TriangleAngles d) (H : TriangleAngles 1) :
    curveValue I (Fin.snoc a e₀) (Fin.snoc b e₁) (Fin.snoc c e₂) f (O.snoc H) =
      curveValue I a b c f O +
        curveValue I (fun _ : Fin 1 => e₀) (fun _ => e₁) (fun _ => e₂) f H := by
  have hfin : ∀ w : Fin 1 → ℝ, (fun _ => w 0) = w := fun w =>
    funext fun i => congrArg w (Subsingleton.elim 0 i)
  have hA : ∀ k t, a k t ∈ circleSet a ∪ circleSet b ∪ circleSet c := fun k t =>
    Or.inl (Or.inl (mem_iUnion.2 ⟨k, t, rfl⟩))
  have hB : ∀ k t, b k t ∈ circleSet a ∪ circleSet b ∪ circleSet c := fun k t =>
    Or.inl (Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩))
  unfold curveValue
  rw [pushValues_snoc, edgeBoxes_snoc I hφ ha hb hc h₀ h₁ h₂ hmix,
    cornerTurns_snoc I O H
      (fun k t => ⟨disjoint_left.1 hdis (hA k t), disjoint_left.1 hdis (hB k t)⟩)
      fun t => ⟨disjoint_right.1 hdis (Or.inl (Or.inl ⟨t, rfl⟩)),
        disjoint_right.1 hdis (Or.inl (Or.inr ⟨t, rfl⟩))⟩]
  simp only [TriangleAngles.snoc, edgeTurning_snoc, hfin]
  push_cast
  ring

end FurtherProofs.NeckTriangles

end
