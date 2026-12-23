/-
Unions of multicurves in the classical limit.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneCurves

/-!
# Products of classes of multicurves

If two multicurves of a surface meet in finitely many points, then the product of their classes in
the classical limit is the class of their union, and a multicurve without components has the class
`1`.

## Main definitions and results

* `FurtherTheory.RogerYang.curvePoints K`: the points of the curves `K`.
* `FurtherTheory.RogerYang.Multicurve.union`: the union of two multicurves.
* `FurtherTheory.RogerYang.ForgetsHeights.mk_union`: union is the product.
* `FurtherTheory.RogerYang.ForgetsHeights.mk_empty`: the unit.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

section Union

variable {Sbar : Type*} {n m n' m' : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar}
  {K' : Fin n' ⊕ Fin m' → ℝ → Sbar}

/-- Two systems of curves side by side. -/
def unionCurves (K : Fin n ⊕ Fin m → ℝ → Sbar) (K' : Fin n' ⊕ Fin m' → ℝ → Sbar) :
    Fin (n + n') ⊕ Fin (m + m') → ℝ → Sbar :=
  Sum.elim (Fin.append (fun i => K (.inl i)) fun i => K' (.inl i))
    (Fin.append (fun j => K (.inr j)) fun j => K' (.inr j))

/-- The points of the curves. -/
def curvePoints (K : Fin n ⊕ Fin m → ℝ → Sbar) : Set Sbar :=
  ⋃ κ, K κ '' coreDom (n := n) (m := m) κ

/-- A curve of two systems side by side belongs to one of the systems. -/
theorem unionCurves_side (κ : Fin (n + n') ⊕ Fin (m + m')) :
    (∃ κ₁ : Fin n ⊕ Fin m, κ = Sum.map (Fin.castAdd n') (Fin.castAdd m') κ₁ ∧
      unionCurves K K' κ = K κ₁) ∨
    ∃ κ₂ : Fin n' ⊕ Fin m', κ = Sum.map (Fin.natAdd n) (Fin.natAdd m) κ₂ ∧
      unionCurves K K' κ = K' κ₂ := by
  rcases κ with i | j
  · induction i using Fin.addCases with
    | left i => exact .inl ⟨.inl i, rfl, by simp [unionCurves]⟩
    | right i => exact .inr ⟨.inl i, rfl, by simp [unionCurves]⟩
  · induction j using Fin.addCases with
    | left j => exact .inl ⟨.inr j, rfl, by simp [unionCurves]⟩
    | right j => exact .inr ⟨.inr j, rfl, by simp [unionCurves]⟩

theorem sameParam_map {f : Fin n → Fin n'} {g : Fin m → Fin m'} {κ κ' : Fin n ⊕ Fin m} {t t' : ℝ}
    (h : SameParam κ κ' t t') : SameParam (Sum.map f g κ) (Sum.map f g κ') t t' := by
  obtain ⟨rfl, h | ⟨h, h'⟩⟩ := h
  · exact ⟨rfl, .inl h⟩
  · exact ⟨rfl, .inr ⟨by simpa using h, h'⟩⟩

theorem coreDom_map {f : Fin n → Fin n'} {g : Fin m → Fin m'} (κ : Fin n ⊕ Fin m) :
    coreDom (n := n') (m := m') (Sum.map f g κ) = coreDom (n := n) (m := m) κ := by
  cases κ <;> rfl

/-- Side by side the curves have the multiple points of each system and the common points. -/
theorem multiplePoints_unionCurves :
    multiplePoints (unionCurves K K') ⊆
      multiplePoints K ∪ multiplePoints K' ∪ curvePoints K ∩ curvePoints K' := by
  rintro x ⟨κ, κ', t, ht, t', ht', e, e', hs⟩
  rcases unionCurves_side (K := K) (K' := K') κ with ⟨κ₁, rfl, h₁⟩ | ⟨κ₁, rfl, h₁⟩ <;>
    rcases unionCurves_side (K := K) (K' := K') κ' with ⟨κ₂, rfl, h₂⟩ | ⟨κ₂, rfl, h₂⟩ <;>
    rw [coreDom_map] at ht ht' <;> rw [h₁] at e <;> rw [h₂] at e'
  · exact .inl (.inl ⟨κ₁, κ₂, t, ht, t', ht', e, e', fun h => hs (sameParam_map h)⟩)
  · exact .inr ⟨mem_iUnion.2 ⟨κ₁, t, ht, e⟩, mem_iUnion.2 ⟨κ₂, t', ht', e'⟩⟩
  · exact .inr ⟨mem_iUnion.2 ⟨κ₂, t', ht', e'⟩, mem_iUnion.2 ⟨κ₁, t, ht, e⟩⟩
  · exact .inl (.inr ⟨κ₁, κ₂, t, ht, t', ht', e, e', fun h => hs (sameParam_map h)⟩)

end Union

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m n' m' : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar} {K' : Fin n' ⊕ Fin m' → ℝ → Sbar}

theorem IsShadow.union (hK : IsShadow V K) (hK' : IsShadow V K') :
    IsShadow V (unionCurves K K') := by
  have h1 : ∀ {P : (ℝ → Sbar) → Prop}, (∀ i, P (K (.inl i))) → (∀ i, P (K' (.inl i))) →
      ∀ i, P (unionCurves K K' (.inl i)) := fun h h' i => by
    induction i using Fin.addCases with
    | left i => simpa [unionCurves] using h i
    | right i => simpa [unionCurves] using h' i
  have h2 : ∀ {P : (ℝ → Sbar) → Prop}, (∀ j, P (K (.inr j))) → (∀ j, P (K' (.inr j))) →
      ∀ j, P (unionCurves K K' (.inr j)) := fun h h' j => by
    induction j using Fin.addCases with
    | left j => simpa [unionCurves] using h j
    | right j => simpa [unionCurves] using h' j
  exact ⟨h1 hK.contMDiff hK'.contMDiff, h1 (P := fun k => k.Periodic 1) hK.periodic hK'.periodic,
    h1 (P := fun k => ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k t ≠ 0) hK.mfderiv_ne hK'.mfderiv_ne,
    h1 (P := fun k => ∀ t, k t ∉ V) hK.notMem hK'.notMem,
    h2 (P := fun k => ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ k (Icc 0 1)) hK.arcs.contMDiffOn
      hK'.arcs.contMDiffOn,
    h2 (P := fun k => ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) k (Icc 0 1) t)) hK.arcs.injective_deriv
      hK'.arcs.injective_deriv,
    h2 (P := fun k => ∀ t ∈ Icc (0 : ℝ) 1, k t ∈ V ↔ t = 0 ∨ t = 1) hK.arcs.mem_iff
      hK'.arcs.mem_iff⟩

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- The union of two multicurves that meet in finitely many points. -/
def Multicurve.union (γ γ' : Multicurve V)
    (h : (curvePoints γ.curve ∩ curvePoints γ'.curve).Finite) : Multicurve V :=
  ⟨_, _, unionCurves γ.curve γ'.curve, γ.isShadow.union γ'.isShadow,
    ((γ.finite.union γ'.finite).union h).subset multiplePoints_unionCurves⟩

/-- **The product of the classes of two multicurves is the class of their union.** -/
theorem ForgetsHeights.mk_union {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R]
    {w : V → Rˣ} (hw : ForgetsHeights o R w) (γ γ' : Multicurve V)
    (h : (curvePoints γ.curve ∩ curvePoints γ'.curve).Finite) :
    ClassicalLimit.mk o R w (γ.union γ' h).link =
      ClassicalLimit.mk o R w γ.link * ClassicalLimit.mk o R w γ'.link := by
  rw [← ClassicalLimit.mk_stack]
  have h₁ := (γ.isShadow.exists_isLift γ.finite).choose_spec.choose_spec.isLinkParam γ.isShadow
  have h₂ := (γ'.isShadow.exists_isLift γ'.finite).choose_spec.choose_spec.isLinkParam γ'.isShadow
  refine (hw.mk_eq (γ.union γ' h) (h₁.stack h₂) ?_ (fun i s t _ => ?_) fun j q _ => ?_).symm
  · refine Eq.trans ?_ (TangleStack.bandSystemSet_append _ _ _ _).symm
    rw [TangleStack.bandSystemSet_comp, TangleStack.bandSystemSet_comp]
    rfl
  · change Fin (γ.n + γ'.n) at i
    show _ = unionCurves γ.curve γ'.curve (.inl i) s
    induction i using Fin.addCases with
    | left i => simp [unionCurves, loopBands, verticalBand]
    | right i => simp [unionCurves, loopBands, verticalBand]
  · change Fin (γ.m + γ'.m) at j
    show _ = unionCurves γ.curve γ'.curve (.inr j) q.1
    induction j using Fin.addCases with
    | left j => simp [unionCurves, arcBands, verticalBand]
    | right j => simp [unionCurves, arcBands, verticalBand]

/-- The class of a multicurve without components is the unit. -/
theorem ForgetsHeights.mk_empty {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R]
    {w : V → Rˣ} (hw : ForgetsHeights o R w) (γ : Multicurve V) (hn : γ.n = 0) (hm : γ.m = 0) :
    ClassicalLimit.mk o R w γ.link = 1 := by
  obtain ⟨n, m, K, hK, hf⟩ := γ
  obtain rfl : n = 0 := hn
  obtain rfl : m = 0 := hm
  rw [← ClassicalLimit.mk_empty]
  refine (hw.mk_eq _ isLinkParam_empty ?_ (fun i => i.elim0) fun j => j.elim0).symm
  simp [Link.empty, bandSystemSet, bandSet, arcBandSet]

end FurtherTheory.RogerYang
