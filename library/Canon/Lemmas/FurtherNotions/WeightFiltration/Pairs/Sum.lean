/-
Disjoint unions of smooth projective varieties.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.NonsingularUnion
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Component
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Locus
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Retract

/-!
# Disjoint unions of smooth projective varieties

Two smooth projective varieties are embedded in one product of two Grassmannians, by adding a fixed
point of the other one and a label to each point, so that their images are disjoint.

## Main definitions

* `FurtherNotions.WeightFiltration.sum X Y`: the disjoint union.
* `FurtherNotions.WeightFiltration.sumHomeo X Y`: its points.

## Main results

* `FurtherNotions.WeightFiltration.exists_disjointUnion`.
* `FurtherNotions.WeightFiltration.isRegularPairMap_sum_iff`: regular maps on a disjoint union.
-/

open Module Module.Grassmannian Set Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

section Const

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b : ℕ}
  {V' : Type*} [AddCommGroup V'] [Module K V'] {c : ℕ}
  {S : Set (Grassmannian K V a × Grassmannian K V b)}

/-- Constant maps are regular. -/
theorem isRegularMap_const (W : Grassmannian K V' c) : IsRegularMap fun _ : S => W := by
  obtain ⟨χ, hχ⟩ := exists_isCoframe W
  refine isRegularMap_of_pluckerCoord fun _ => ⟨fun v => MvPolynomial.C (pluckerCoord χ v),
    fun φ ψ _ _ => ?_, fun _ φ ψ _ _ => ⟨χ, hχ, fun v w => ?_⟩⟩
  · simpa using hχ.exists_pluckerCoord_ne_zero
  · simp [mul_comm]

end Const

section Slice

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n a b : ι → ℕ}
  (c : ∀ i, Grassmannian ℂ (Fin (n i) → ℂ) (a i) × Grassmannian ℂ (Fin (n i) → ℂ) (b i)) (i₀ : ι)

/-- The point of the product with the component `x` at `i₀` and those of `c` elsewhere. -/
noncomputable def slice
    (x : Grassmannian ℂ (Fin (n i₀) → ℂ) (a i₀) × Grassmannian ℂ (Fin (n i₀) → ℂ) (b i₀)) :
    Grassmannian ℂ (Fin (∑ i, n i) → ℂ) (∑ i, a i) ×
      Grassmannian ℂ (Fin (∑ i, n i) → ℂ) (∑ i, b i) :=
  productPair (coordinateEquiv n) (fun _ => univ) fun i => ⟨Function.update c i₀ x i, mem_univ _⟩

variable {c i₀}

/-- The components of a point of the slice are `x` at `i₀` and those of `c` elsewhere. -/
theorem factor_slice
    (x : Grassmannian ℂ (Fin (n i₀) → ℂ) (a i₀) × Grassmannian ℂ (Fin (n i₀) → ℂ) (b i₀))
    (h : slice c i₀ x ∈ range (productPair (coordinateEquiv n) fun i =>
      (univ : Set (Grassmannian ℂ (Fin (n i) → ℂ) (a i) × Grassmannian ℂ (Fin (n i) → ℂ) (b i)))))
    (i : ι) : (factor (coordinateEquiv n) _ ⟨slice c i₀ x, h⟩ i).1 = Function.update c i₀ x i :=
  congrArg Subtype.val (congrFun (factor_productPair (coordinateEquiv n) _ _) i)

/-- A point of the slice determines its component at `i₀`. -/
theorem slice_injective : Function.Injective (slice c i₀) := fun x y h => by
  simpa using congrArg Subtype.val (congrFun (productPair_injective _ _ h) i₀)

variable {X : Set (Grassmannian ℂ (Fin (n i₀) → ℂ) (a i₀) × Grassmannian ℂ (Fin (n i₀) → ℂ) (b i₀))}

/-- Adding fixed components is a regular map. -/
theorem isRegularPairMap_slice {T : Set (Grassmannian ℂ (Fin (∑ i, n i) → ℂ) (∑ i, a i) ×
      Grassmannian ℂ (Fin (∑ i, n i) → ℂ) (∑ i, b i))} {f : X → T}
    (hf : ∀ x, (f x).1 = slice c i₀ x.1) : IsRegularPairMap X T f := by
  rw [isRegularPairMap_iff]
  simp only [hf]
  refine ⟨isRegularMap_productPoint (coordinateEquiv n) fun i => ?_,
    isRegularMap_productPoint (coordinateEquiv n) fun i => ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      simpa only [Function.update_self] using isRegularMap_fst
    · simpa only [Function.update_of_ne hi] using isRegularMap_const _
  · by_cases hi : i = i₀
    · subst hi
      simpa only [Function.update_self] using isRegularMap_snd
    · simpa only [Function.update_of_ne hi] using isRegularMap_const _

variable (c i₀) in
/-- The points of the slice belong to the product. -/
theorem slice_mem_range
    (x : Grassmannian ℂ (Fin (n i₀) → ℂ) (a i₀) × Grassmannian ℂ (Fin (n i₀) → ℂ) (b i₀)) :
    slice c i₀ x ∈ range (productPair (coordinateEquiv n) fun i =>
      (univ : Set (Grassmannian ℂ (Fin (n i) → ℂ) (a i) × Grassmannian ℂ (Fin (n i) → ℂ) (b i)))) :=
  ⟨_, rfl⟩

/-- The component at `i₀` is a regular map. -/
theorem isRegularPairMap_of_slice {g : slice c i₀ '' X → X}
    (hg : ∀ y, slice c i₀ (g y).1 = y.1) : IsRegularPairMap (slice c i₀ '' X) X g := by
  have hsub := (image_subset_range (slice c i₀) X).trans (range_subset_iff.2 (slice_mem_range c i₀))
  have h := isRegularPairMap_comp (isRegularPairMap_factor (coordinateEquiv n) (fun i =>
    (univ : Set (Grassmannian ℂ (Fin (n i) → ℂ) (a i) × Grassmannian ℂ (Fin (n i) → ℂ) (b i)))) i₀)
    (isRegularPairMap_inclusion hsub)
  have hval : ∀ y, (factor (coordinateEquiv n) _ (inclusion hsub y) i₀).1 = (g y).1 := fun y => by
    have : inclusion hsub y = ⟨slice c i₀ (g y).1, slice_mem_range c i₀ _⟩ :=
      Subtype.ext (hg y).symm
    rw [this, factor_slice, Function.update_self]
  rw [isRegularPairMap_iff] at h ⊢
  simpa only [hval] using h

/-- Adding fixed components to the points of a closed set gives a closed set. -/
theorem isZariskiClosedPair_image_slice (hX : IsZariskiClosedPair X) :
    IsZariskiClosedPair (slice c i₀ '' X) := by
  let E := coordinateEquiv n
  have hR := isZariskiClosedPair_range_productPair E (fun i =>
    (univ : Set (Grassmannian ℂ (Fin (n i) → ℂ) (a i) × Grassmannian ℂ (Fin (n i) → ℂ) (b i))))
    fun _ => isZariskiClosedPair_univ
  have hr := isRegularPairMap_factor E (fun i =>
    (univ : Set (Grassmannian ℂ (Fin (n i) → ℂ) (a i) × Grassmannian ℂ (Fin (n i) → ℂ) (b i)))) i₀
  have h := isZariskiClosedPair_inter (isZariskiClosedPair_preimage hr hR hX)
    (isZariskiClosedPair_eqLocus hR (isRegularPairMap_comp (isRegularPairMap_slice (c := c)
      (f := fun x => ⟨slice c i₀ x.1, mem_univ _⟩) fun _ => rfl) hr)
      (isRegularPairMap_inclusion (subset_univ _)))
  convert h using 1
  ext W
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨slice_mem_range c i₀ x, ?_⟩, slice_mem_range c i₀ x, Subtype.ext ?_⟩
    · rwa [factor_slice, Function.update_self]
    · show slice c i₀ (factor E _ _ i₀).1 = slice c i₀ x
      rw [factor_slice, Function.update_self]
  · rintro ⟨⟨hW, hx⟩, _, h⟩
    exact ⟨_, hx, congrArg Subtype.val h⟩

/-- Adding fixed components to the points of a nonsingular set gives a nonsingular set. -/
theorem isNonsingularPair_image_slice (hX : IsNonsingularPair X) :
    IsNonsingularPair (slice c i₀ '' X) := by
  choose g hgX hg using fun y : slice c i₀ '' X => y.2
  exact isNonsingularPair_of_leftInverse hX (f := fun x => ⟨slice c i₀ x.1, x.1, x.2, rfl⟩)
    (g := fun y => ⟨g y, hgX y⟩) (isRegularPairMap_slice fun _ => rfl)
    (isRegularPairMap_of_slice fun y => hg y) fun y => Subtype.ext (hg y)

end Slice

/-- A map on the union of two disjoint closed sets is regular when its restrictions are. -/
theorem isRegularPairMap_union {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {a b : ℕ} {V' : Type*} [AddCommGroup V'] [Module K V'] {a' b' : ℕ}
    {A B : Set (Grassmannian K V a × Grassmannian K V b)}
    {T : Set (Grassmannian K V' a' × Grassmannian K V' b')} (hA : IsZariskiClosedPair A)
    (hB : IsZariskiClosedPair B) (hAB : Disjoint A B) {f : ↥(A ∪ B) → T}
    (h₁ : IsRegularPairMap A T fun x => f ⟨x, Or.inl x.2⟩)
    (h₂ : IsRegularPairMap B T fun x => f ⟨x, Or.inr x.2⟩) : IsRegularPairMap (A ∪ B) T f := by
  refine FurtherTheory.isRegularPairMap_of_locally fun x => ?_
  rcases x with ⟨x, hx | hx⟩
  · exact ⟨A, B, _, hB, hAB.notMem_of_mem_left hx, subset_rfl, h₁, fun _ _ _ => rfl⟩
  · exact ⟨B, A, _, hA, hAB.notMem_of_mem_right hx, (union_comm A B).subset, h₂, fun _ _ _ => rfl⟩

/-- There are two different points in a projective line. -/
theorem exists_labels : ∃ q q' : Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0,
    q ≠ q' := by
  obtain ⟨q, hq⟩ := exists_homogeneousCoord_eq (x := Pi.single (0 : Fin 2) (1 : ℂ)) (by simp)
  obtain ⟨q', hq'⟩ := exists_homogeneousCoord_eq (x := Pi.single (1 : Fin 2) (1 : ℂ)) (by simp)
  refine ⟨q, q', ?_⟩
  rintro rfl
  have h : Pi.single (1 : Fin 2) (1 : ℂ) ∈ q.1.toSubmodule := hq.mem_iff.2 fun i => by
    simp [rowForm_apply]
  simpa [rowForm_apply] using hq'.mem_iff.1 h 0

/-- **Disjoint unions of smooth projective varieties.** -/
theorem exists_disjointUnion (X Y : SmoothProjectiveVariety) :
    ∃ (Z : SmoothProjectiveVariety) (e : X.points ⊕ Y.points ≃ₜ Z.points),
      IsRegularPairMap _ _ (fun x => e (Sum.inl x)) ∧
        IsRegularPairMap _ _ (fun y => e (Sum.inr y)) ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
          {T : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {f : Z.points → T},
          IsRegularPairMap _ _ (fun x => f (e (Sum.inl x))) →
            IsRegularPairMap _ _ (fun y => f (e (Sum.inr y))) → IsRegularPairMap _ _ f := by
  rcases isEmpty_or_nonempty X.points with hX | ⟨⟨x₀, hx₀⟩⟩
  · exact ⟨Y, Homeomorph.emptySum _ _, fun x => isEmptyElim x,
      isRegularPairMap_iff.2 ⟨isRegularMap_fst, isRegularMap_snd⟩, fun _ h => h⟩
  rcases isEmpty_or_nonempty Y.points with hY | ⟨⟨y₀, hy₀⟩⟩
  · exact ⟨X, Homeomorph.sumEmpty _ _, isRegularPairMap_iff.2 ⟨isRegularMap_fst, isRegularMap_snd⟩,
      fun x => isEmptyElim x, fun h _ => h⟩
  obtain ⟨q, q', hq⟩ := exists_labels
  let n : Option Bool → ℕ
    | none => 2
    | some true => X.dim
    | some false => Y.dim
  let a : Option Bool → ℕ
    | none => 1
    | some true => X.codimFst
    | some false => Y.codimFst
  let b : Option Bool → ℕ
    | none => 0
    | some true => X.codimSnd
    | some false => Y.codimSnd
  let c (r : Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0) :
      ∀ i, Grassmannian ℂ (Fin (n i) → ℂ) (a i) × Grassmannian ℂ (Fin (n i) → ℂ) (b i)
    | none => r
    | some true => x₀
    | some false => y₀
  let A := slice (c q) (some true) '' X.points
  let B := slice (c q') (some false) '' Y.points
  have hA : IsZariskiClosedPair A := isZariskiClosedPair_image_slice X.isZariskiClosed
  have hB : IsZariskiClosedPair B := isZariskiClosedPair_image_slice Y.isZariskiClosed
  have hA' : IsNonsingularPair A := isNonsingularPair_image_slice X.isNonsingular
  have hB' : IsNonsingularPair B := isNonsingularPair_image_slice Y.isNonsingular
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, hyx⟩
    exact hq (congrArg Subtype.val (congrFun (productPair_injective _ _ hyx) none)).symm
  let Z : SmoothProjectiveVariety := ⟨_, _, _, A ∪ B, isZariskiClosedPair_union hA hB,
    FurtherTheory.isNonsingularPair_union hA' hB' hA hB hAB⟩
  let f₁ : X.points → Z.points := fun x => ⟨slice (c q) (some true) x.1, Or.inl ⟨_, x.2, rfl⟩⟩
  let f₂ : Y.points → Z.points := fun y => ⟨slice (c q') (some false) y.1, Or.inr ⟨_, y.2, rfl⟩⟩
  have h₁ : IsRegularPairMap _ _ f₁ :=
    isRegularPairMap_slice (c := c q) (i₀ := some true) (X := X.points) fun _ => rfl
  have h₂ : IsRegularPairMap _ _ f₂ :=
    isRegularPairMap_slice (c := c q') (i₀ := some false) (X := Y.points) fun _ => rfl
  have hbij : Function.Bijective (Sum.elim f₁ f₂) := by
    refine ⟨Function.Injective.sumElim (fun x y h => Subtype.ext (slice_injective (c := c q)
      (i₀ := some true) (congrArg Subtype.val h))) (fun x y h => Subtype.ext (slice_injective
      (c := c q') (i₀ := some false) (congrArg Subtype.val h))) fun x y h => ?_, ?_⟩
    · exact hAB.ne_of_mem ⟨_, x.2, rfl⟩ ⟨_, y.2, rfl⟩ (congrArg Subtype.val h)
    · rintro ⟨_, ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩⟩
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
  have hcont : Continuous (Equiv.ofBijective _ hbij) :=
    (FurtherTheory.continuous_of_isRegularPairMap h₁).sumElim
      (FurtherTheory.continuous_of_isRegularPairMap h₂)
  have := t2Space_pairs Z.points
  refine ⟨Z, hcont.homeoOfEquivCompactToT2, h₁, h₂, fun {V} _ _ a b T f hf₁ hf₂ => ?_⟩
  choose g₁ hg₁ hg₁' using fun y : A => y.2
  choose g₂ hg₂ hg₂' using fun y : B => y.2
  refine isRegularPairMap_union hA hB hAB ?_ ?_
  · convert isRegularPairMap_comp hf₁ (isRegularPairMap_of_slice (c := c q) (i₀ := some true)
      (X := X.points) (g := fun y => ⟨g₁ y, hg₁ y⟩) hg₁') using 2 with y
    exact congrArg f (Subtype.ext (hg₁' y).symm)
  · convert isRegularPairMap_comp hf₂ (isRegularPairMap_of_slice (c := c q') (i₀ := some false)
      (X := Y.points) (g := fun y => ⟨g₂ y, hg₂ y⟩) hg₂') using 2 with y
    exact congrArg f (Subtype.ext (hg₂' y).symm)

/-- The disjoint union of two smooth projective varieties. -/
noncomputable def sum (X Y : SmoothProjectiveVariety) : SmoothProjectiveVariety :=
  (exists_disjointUnion X Y).choose

/-- The points of the disjoint union. -/
noncomputable def sumHomeo (X Y : SmoothProjectiveVariety) :
    X.points ⊕ Y.points ≃ₜ (sum X Y).points :=
  (exists_disjointUnion X Y).choose_spec.choose

variable (X Y : SmoothProjectiveVariety)

/-- The inclusion of the first variety in the disjoint union is regular. -/
theorem isRegularPairMap_sumHomeo_inl :
    IsRegularPairMap _ _ fun x : X.points => sumHomeo X Y (Sum.inl x) :=
  (exists_disjointUnion X Y).choose_spec.choose_spec.1

/-- The inclusion of the second variety in the disjoint union is regular. -/
theorem isRegularPairMap_sumHomeo_inr :
    IsRegularPairMap _ _ fun y : Y.points => sumHomeo X Y (Sum.inr y) :=
  (exists_disjointUnion X Y).choose_spec.choose_spec.2.1

variable {X Y}

/-- A map on a disjoint union is regular when it is regular on both parts. -/
theorem isRegularPairMap_sum_iff {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
    {T : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {f : (sum X Y).points → T} :
    IsRegularPairMap _ _ f ↔ (IsRegularPairMap _ _ fun x => f (sumHomeo X Y (Sum.inl x))) ∧
      IsRegularPairMap _ _ fun y => f (sumHomeo X Y (Sum.inr y)) :=
  ⟨fun h => ⟨isRegularPairMap_comp h (isRegularPairMap_sumHomeo_inl X Y),
    isRegularPairMap_comp h (isRegularPairMap_sumHomeo_inr X Y)⟩,
    fun h => (exists_disjointUnion X Y).choose_spec.choose_spec.2.2 h.1 h.2⟩

end FurtherNotions.WeightFiltration
