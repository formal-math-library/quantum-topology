import Canon.Lemmas.FurtherTheory.DefectTQFT.PointWeights

/-!
# The weights of the points on morphisms

The space of the line label of the orbifold datum of a spherical category is the sum of the spaces
`Hom(S a ⊗ S c, S b)`.  On their vectors the weights of the two points are the maps `α` and `ᾱ`,
which bracket a tree of two vertices anew and divide by the dimension of its new inner edge.

## Main definitions

* `FurtherTheory.PointWeights.homVec`: the vector of a morphism in the space of the line label.

## Main results

* `FurtherTheory.PointWeights.existsUnique_homVec`: the space is the sum of the spaces of morphisms.
* `FurtherTheory.PointWeights.sum_weight_one_homVec`: the map `α`.
* `FurtherTheory.PointWeights.sum_weight_neg_one_homVec`: the map `ᾱ`.
* `FurtherTheory.PointWeights.sum_weight_mul_weight`: up to dimensions they are inverse.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum DefectTQFT
open FurtherTheory.AssociatorBlocks

universe u u₁ v₁

noncomputable section

namespace FurtherTheory.PointWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} {S : Fin N → C}
  {hS : ∀ i, IsSimpleObject k (S i)}

attribute [local instance] IsAdditiveSpherical.finite_hom

/-- The vector of a morphism `u : S a ⊗ S c ⟶ S b` in the space of the line label.  Its coordinates
are the traces of the composites of `u` with the basis of `Hom(S b, S a ⊗ S c)`. -/
def homVec {a b c : Fin N} (u : S a ⊗ S c ⟶ S b) : TriangleColour k S → k :=
  ∑ i, Pi.single (M := fun _ : TriangleColour k S => k) ⟨(a, b, c), i⟩
    (sphericalTrace k (S b) (Module.finBasis k _ i ≫ u))

theorem homVec_smul (r : k) {a b c : Fin N} (u : S a ⊗ S c ⟶ S b) :
    homVec (r • u) = r • homVec (k := k) u := by
  rw [homVec, homVec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Linear.comp_smul, map_smul, Pi.single_smul]

/-- Functions of the three colours act on the vector of a morphism by their value. -/
theorem mul_homVec (g : Fin N × Fin N × Fin N → k) {a b c : Fin N} (u : S a ⊗ S c ⟶ S b) :
    (fun t => g t.1 * homVec u t) = g (a, b, c) • homVec (k := k) u := by
  funext t
  simp only [homVec, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : t = ⟨(a, b, c), i⟩
  · rw [h]
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

theorem homVec_apply {a b c : Fin N} (u : S a ⊗ S c ⟶ S b) (t : TriangleColour k S) :
    homVec (k := k) u t = dualCoord (Pi.single (a, b, c) u) t := by
  obtain ⟨⟨a', b', c'⟩, i⟩ := t
  rw [homVec, Finset.sum_apply, dualCoord]
  by_cases h : (a', b', c') = (a, b, c)
  · obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ b' = b ∧ c' = c := by simpa using h
    rw [Finset.sum_eq_single i, Pi.single_eq_same, Pi.single_eq_same]
    · intro j _ hj
      refine Pi.single_eq_of_ne (M := fun _ : TriangleColour k S => k) (fun e => hj ?_) _
      exact (eq_of_heq (Sigma.mk.inj e).2).symm
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [Pi.single_eq_of_ne h]
    refine (Finset.sum_eq_zero fun j _ => ?_).trans (by simp)
    exact Pi.single_eq_of_ne (M := fun _ : TriangleColour k S => k)
      (fun e => h (Sigma.mk.inj e).1) _

theorem sum_homVec_apply (u : ∀ a b c : Fin N, S a ⊗ S c ⟶ S b) (a b c : Fin N) (i) :
    (∑ a, ∑ b, ∑ c, homVec (k := k) (u a b c)) ⟨(a, b, c), i⟩ =
      sphericalTrace k (S b) (basis k S a b c i ≫ u a b c) := by
  have h (x : Fin N × Fin N × Fin N) : homVec (k := k) (u x.1 x.2.1 x.2.2) ⟨(a, b, c), i⟩ =
      if x = (a, b, c) then sphericalTrace k (S b) (basis k S a b c i ≫ u a b c) else 0 := by
    rw [homVec_apply, dualCoord]
    split_ifs with hx
    · subst hx
      exact congrArg (fun v => sphericalTrace k (S b) (basis k S a b c i ≫ v))
        (Pi.single_eq_same _ _)
    · refine (congrArg (fun v => sphericalTrace k (S b) (basis k S a b c i ≫ v))
        (Pi.single_eq_of_ne (fun e => hx e.symm) _)).trans ?_
      rw [Limits.comp_zero, map_zero]
  have h2 : ∑ a, ∑ b, ∑ c, homVec (k := k) (u a b c) =
      ∑ x : Fin N × Fin N × Fin N, homVec (u x.1 x.2.1 x.2.2) := by
    simp only [Fintype.sum_prod_type]
  rw [h2, Finset.sum_apply, Finset.sum_congr rfl fun x _ => h x, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]

/-- **The space of the line label** is the sum of the spaces `Hom(S a ⊗ S c, S b)`. -/
theorem existsUnique_homVec (hC : IsNonDegenerate C) (v : TriangleColour k S → k) :
    ∃! u : ∀ a b c : Fin N, S a ⊗ S c ⟶ S b, v = ∑ a, ∑ b, ∑ c, homVec (u a b c) := by
  choose δ hδ using fun a b c : Fin N => exists_isTraceDual hC (basis k S a b c)
  refine ⟨fun a b c => ∑ i, v ⟨(a, b, c), i⟩ • δ a b c i, funext ?_, fun u hu => ?_⟩
  · rintro ⟨⟨a, b, c⟩, i⟩
    rw [sum_homVec_apply]
    simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, hδ a b c i]
    simp
  · subst hu
    funext a b c
    simp only [sum_homVec_apply]
    exact ((isDualPair (hδ a b c) hC).2 (u a b c)).symm

/-- The morphisms with which a linear form on the space of the line label pairs by the trace. -/
def formHom (w : Module.Dual k (TriangleColour k S → k)) (x : Fin N × Fin N × Fin N) :
    S x.2.1 ⟶ S x.1 ⊗ S x.2.2 :=
  ∑ i, w (Pi.single ⟨x, i⟩ 1) • basis k S x.1 x.2.1 x.2.2 i

theorem coord_formHom (w : Module.Dual k (TriangleColour k S → k)) (t : TriangleColour k S) :
    coord (formHom w) t = w (Pi.single t 1) := by
  have h := (basis k S t.1.1 t.1.2.1 t.1.2.2).repr_sum_self fun i => w (Pi.single ⟨t.1, i⟩ 1)
  exact congrFun h t.2

theorem apply_homVec (w : Module.Dual k (TriangleColour k S → k)) {a b c : Fin N}
    (u : S a ⊗ S c ⟶ S b) : w (homVec u) = sphericalTrace k (S b) (formHom w (a, b, c) ≫ u) := by
  rw [homVec, formHom, map_sum, Preadditive.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Linear.smul_comp, map_smul, smul_eq_mul, mul_comm]
  have h : (Pi.single ⟨(a, b, c), i⟩ (sphericalTrace k (S b) (Module.finBasis k _ i ≫ u)) :
      TriangleColour k S → k) = sphericalTrace k (S b) (Module.finBasis k _ i ≫ u) •
        (Pi.single ⟨(a, b, c), i⟩ 1 : TriangleColour k S → k) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul]

/-- There is no non-zero morphism between simple objects that are not isomorphic. -/
theorem eq_zero_of_isEmpty_iso (hC : IsNonDegenerate C) {X Y : C} (hX : IsSimpleObject k X)
    (hY : IsSimpleObject k Y) (h : IsEmpty (X ≅ Y)) (g : X ⟶ Y) : g = 0 := by
  refine eq_zero_of_scalarTraceForm_comp_eq_zero k
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)) hC g fun f => ?_
  obtain ⟨r, hr⟩ := hX.exists_smul_id_eq (g ≫ f)
  obtain ⟨s, hs⟩ := hY.exists_smul_id_eq (f ≫ g)
  by_cases hr0 : r = 0
  · rw [← hr, hr0, zero_smul, map_zero]
  by_cases hg : g = 0
  · rw [hg, Limits.zero_comp, map_zero]
  have hrs : r • g = s • g := by
    rw [← Category.id_comp g, ← Linear.smul_comp, hr, Category.assoc, ← hs, Linear.comp_smul,
      Category.comp_id, Category.id_comp]
  obtain rfl := smul_left_injective k hg hrs
  refine h.elim ⟨g, r⁻¹ • f, ?_, ?_⟩
  · rw [Linear.comp_smul, ← hr, inv_smul_smul₀ hr0]
  · rw [Linear.smul_comp, ← hs, inv_smul_smul₀ hr0]

/-- The composite of morphisms to and from a sum of simple objects. -/
theorem comp_eq_of_isSimpleObject (hC : IsNonDegenerate C) {X Y : C} (hX : IsSimpleObject k X)
    (g : X ⟶ Y) (g' : Y ⟶ X) :
    g ≫ g' = ((PivotalCategoryB.scalarDim k X)⁻¹ * sphericalTrace k X (g ≫ g')) • 𝟙 X := by
  have h0 := scalarDim_ne_zero_of_isSimpleObject k
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)) hC hX
  obtain ⟨r, hr⟩ := hX.exists_smul_id_eq (g ≫ g')
  rw [← hr, map_smul, sphericalTrace_id, smul_eq_mul, mul_comm r, inv_mul_cancel_left₀ h0]

section Sums

variable {M : Type*} [AddCommMonoid M]

omit [RightRigidCategory C] [PivotalCategoryB C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] in
theorem sum_single_right (F : ∀ a b c d _e f : Fin N, (S c ⊗ S a ⟶ S b) → (S d ⊗ S b ⟶ S f) → M)
    (h₁ : ∀ a b c d e f v, F a b c d e f 0 v = 0) (h₂ : ∀ a b c d e f u, F a b c d e f u 0 = 0)
    {a b c d f : Fin N} (m : S c ⊗ S a ⟶ S b) (l : S d ⊗ S b ⟶ S f) :
    (∑ a', ∑ b', ∑ c', ∑ d', ∑ e', ∑ f', F a' b' c' d' e' f'
        ((Pi.single (c, b, a) m : ∀ x : Fin N × Fin N × Fin N, S x.1 ⊗ S x.2.2 ⟶ S x.2.1)
          (c', b', a'))
        ((Pi.single (d, f, b) l : ∀ x : Fin N × Fin N × Fin N, S x.1 ⊗ S x.2.2 ⟶ S x.2.1)
          (d', f', b'))) = ∑ e', F a b c d e' f m l := by
  have hm {x} (hx : x ≠ (c, b, a)) : (Pi.single (c, b, a) m : ∀ x : Fin N × Fin N × Fin N,
      S x.1 ⊗ S x.2.2 ⟶ S x.2.1) x = 0 := Pi.single_eq_of_ne hx _
  have hl {x} (hx : x ≠ (d, f, b)) : (Pi.single (d, f, b) l : ∀ x : Fin N × Fin N × Fin N,
      S x.1 ⊗ S x.2.2 ⟶ S x.2.1) x = 0 := Pi.single_eq_of_ne hx _
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b, Fintype.sum_eq_single c,
    Fintype.sum_eq_single d]
  · refine Finset.sum_congr rfl fun e' _ => ?_
    rw [Fintype.sum_eq_single f, Pi.single_eq_same, Pi.single_eq_same]
    intro x hx
    rw [hl (fun e => hx (by simp_all)), h₂]
  · intro x hx
    refine Finset.sum_eq_zero fun e' _ => Finset.sum_eq_zero fun f' _ => ?_
    rw [hl (fun e => hx (by simp_all)), h₂]
  all_goals
    intro x hx
    repeat refine Finset.sum_eq_zero fun _ _ => ?_
    rw [hm (fun e => hx (by simp_all)), h₁]

omit [RightRigidCategory C] [PivotalCategoryB C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] in
theorem sum_single_left (F : ∀ a _b c d e f : Fin N, (S d ⊗ S c ⟶ S e) → (S e ⊗ S a ⟶ S f) → M)
    (h₁ : ∀ a b c d e f v, F a b c d e f 0 v = 0) (h₂ : ∀ a b c d e f u, F a b c d e f u 0 = 0)
    {a c d e f : Fin N} (m : S d ⊗ S c ⟶ S e) (l : S e ⊗ S a ⟶ S f) :
    (∑ a', ∑ b', ∑ c', ∑ d', ∑ e', ∑ f', F a' b' c' d' e' f'
        ((Pi.single (d, e, c) m : ∀ x : Fin N × Fin N × Fin N, S x.1 ⊗ S x.2.2 ⟶ S x.2.1)
          (d', e', c'))
        ((Pi.single (e, f, a) l : ∀ x : Fin N × Fin N × Fin N, S x.1 ⊗ S x.2.2 ⟶ S x.2.1)
          (e', f', a'))) = ∑ b', F a b' c d e f m l := by
  have hm {x} (hx : x ≠ (d, e, c)) : (Pi.single (d, e, c) m : ∀ x : Fin N × Fin N × Fin N,
      S x.1 ⊗ S x.2.2 ⟶ S x.2.1) x = 0 := Pi.single_eq_of_ne hx _
  have hl {x} (hx : x ≠ (e, f, a)) : (Pi.single (e, f, a) l : ∀ x : Fin N × Fin N × Fin N,
      S x.1 ⊗ S x.2.2 ⟶ S x.2.1) x = 0 := Pi.single_eq_of_ne hx _
  rw [Fintype.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Fintype.sum_eq_single c, Fintype.sum_eq_single d, Fintype.sum_eq_single e,
      Fintype.sum_eq_single f, Pi.single_eq_same, Pi.single_eq_same]
    · intro x hx
      rw [hl (fun e => hx (by simp_all)), h₂]
    all_goals
      intro x hx
      repeat refine Finset.sum_eq_zero fun _ _ => ?_
      rw [hm (fun e => hx (by simp_all)), h₁]
  · intro x hx
    repeat refine Finset.sum_eq_zero fun _ _ => ?_
    rw [hl (fun e => hx (by simp_all)), h₂]

end Sums

section Apply

/-- The weights of a negative point on two morphisms depend only on their tree. -/
theorem sum_weight_neg_one_tree (hC : IsNonDegenerate C) {a c d e f : Fin N} (l : S e ⊗ S a ⟶ S f)
    (m : S d ⊗ S c ⟶ S e) (w₁ w₃ : Module.Dual k (TriangleColour k S → k)) :
    ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS (-1) s *
        (homVec m (s 0) * w₁ (Pi.single (s 1) 1) * (homVec l (s 2) * w₃ (Pi.single (s 3) 1))) =
      ∑ b, sphericalTrace k (S f) (formHom w₁ (d, f, b) ≫ S d ◁ formHom w₃ (c, b, a) ≫
        (α_ (S d) (S c) (S a)).inv ≫ m ▷ S a ≫ l) := by
  have h1 := sum_weight_neg_one hS hC (formHom w₁) (formHom w₃) (Pi.single (d, e, c) m)
    (Pi.single (e, f, a) l)
  simp only [coord_formHom, ← homVec_apply] at h1
  exact h1.trans (sum_single_left (fun a b c d e f u v => sphericalTrace k (S f)
    (formHom w₁ (d, f, b) ≫ S d ◁ formHom w₃ (c, b, a) ≫ (α_ (S d) (S c) (S a)).inv ≫
      u ▷ S a ≫ v)) (by simp) (by simp) m l)

variable (hC : IsNonDegenerate C) (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j)

include hS hC hne

theorem sum_trace_left (u₀ u₂ : ∀ x : Fin N × Fin N × Fin N, S x.2.1 ⟶ S x.1 ⊗ S x.2.2)
    {a c d f : Fin N} {ι : Type*} [Fintype ι] (e : ι → Fin N) (m : ∀ i, S d ⊗ S c ⟶ S (e i))
    (l : ∀ i, S (e i) ⊗ S a ⟶ S f) :
    ∑ e', sphericalTrace k (S f) (u₂ (e', f, a) ≫ u₀ (d, e', c) ▷ S a ≫ ∑ i, m i ▷ S a ≫ l i) =
      ∑ i, (PivotalCategoryB.scalarDim k (S (e i)))⁻¹ *
        (sphericalTrace k (S (e i)) (u₀ (d, e i, c) ≫ m i) *
          sphericalTrace k (S f) (u₂ (e i, f, a) ≫ l i)) := by
  simp only [Preadditive.comp_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (e i)]
  · conv_lhs => rw [← comp_whiskerRight_assoc, comp_eq_of_isSimpleObject hC (hS (e i))]
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, map_smul, smul_eq_mul, mul_assoc]
  · intro x hx
    rw [← comp_whiskerRight_assoc, eq_zero_of_isEmpty_iso (k := k) hC (hS x) (hS (e i))
      ⟨fun g => hx (hne _ _ ⟨g⟩)⟩ (u₀ (d, x, c) ≫ m i)]
    simp

theorem sum_trace_right (u₁ u₃ : ∀ x : Fin N × Fin N × Fin N, S x.2.1 ⟶ S x.1 ⊗ S x.2.2)
    {a c d f : Fin N} {ι : Type*} [Fintype ι] (b : ι → Fin N) (m : ∀ i, S c ⊗ S a ⟶ S (b i))
    (l : ∀ i, S d ⊗ S (b i) ⟶ S f) :
    ∑ b', sphericalTrace k (S f) (u₁ (d, f, b') ≫ S d ◁ u₃ (c, b', a) ≫ ∑ i, S d ◁ m i ≫ l i) =
      ∑ i, (PivotalCategoryB.scalarDim k (S (b i)))⁻¹ *
        (sphericalTrace k (S f) (u₁ (d, f, b i) ≫ l i) *
          sphericalTrace k (S (b i)) (u₃ (c, b i, a) ≫ m i)) := by
  simp only [Preadditive.comp_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (b i)]
  · conv_lhs => rw [← whiskerLeft_comp_assoc, comp_eq_of_isSimpleObject hC (hS (b i))]
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, map_smul, smul_eq_mul, mul_assoc, mul_comm (sphericalTrace k (S (b i)) _)]
  · intro x hx
    rw [← whiskerLeft_comp_assoc, eq_zero_of_isEmpty_iso (k := k) hC (hS x) (hS (b i))
      ⟨fun g => hx (hne _ _ ⟨g⟩)⟩ (u₃ (c, x, a) ≫ m i)]
    simp

/-- **The map `α`.** -/
theorem sum_weight_one_homVec {a b c d f : Fin N} (l : S d ⊗ S b ⟶ S f) (m : S c ⊗ S a ⟶ S b)
    {ι : Type*} [Fintype ι] (e : ι → Fin N) (m' : ∀ i, S d ⊗ S c ⟶ S (e i))
    (l' : ∀ i, S (e i) ⊗ S a ⟶ S f)
    (h : (α_ (S d) (S c) (S a)).hom ≫ S d ◁ m ≫ l = ∑ i, m' i ▷ S a ≫ l' i)
    (w₀ w₂ : Module.Dual k (TriangleColour k S → k)) :
    ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS 1 s *
        (w₀ (Pi.single (s 0) 1) * homVec l (s 1) * (w₂ (Pi.single (s 2) 1) * homVec m (s 3))) =
      ∑ i, (PivotalCategoryB.scalarDim k (S (e i)))⁻¹ *
        (w₀ (homVec (m' i)) * w₂ (homVec (l' i))) := by
  have h1 := sum_weight_one hS hC (formHom w₀) (formHom w₂) (Pi.single (d, f, b) l)
    (Pi.single (c, b, a) m)
  simp only [coord_formHom, ← homVec_apply] at h1
  refine (h1.trans (sum_single_right (fun a b c d e f u v => sphericalTrace k (S f)
    (formHom w₂ (e, f, a) ≫ formHom w₀ (d, e, c) ▷ S a ≫ (α_ (S d) (S c) (S a)).hom ≫
      S d ◁ u ≫ v)) (by simp) (by simp) m l)).trans ?_
  simp only [apply_homVec]
  refine Eq.trans (Finset.sum_congr rfl fun e' _ => ?_)
    (sum_trace_left (hS := hS) hC hne (formHom w₀) (formHom w₂) e m' l')
  exact congrArg (fun z => sphericalTrace k (S f)
    (formHom w₂ (e', f, a) ≫ formHom w₀ (d, e', c) ▷ S a ≫ z)) h

/-- **The map `ᾱ`.** -/
theorem sum_weight_neg_one_homVec {a c d e f : Fin N} (l : S e ⊗ S a ⟶ S f) (m : S d ⊗ S c ⟶ S e)
    {ι : Type*} [Fintype ι] (b : ι → Fin N) (m' : ∀ i, S c ⊗ S a ⟶ S (b i))
    (l' : ∀ i, S d ⊗ S (b i) ⟶ S f)
    (h : (α_ (S d) (S c) (S a)).inv ≫ m ▷ S a ≫ l = ∑ i, S d ◁ m' i ≫ l' i)
    (w₁ w₃ : Module.Dual k (TriangleColour k S → k)) :
    ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS (-1) s *
        (homVec m (s 0) * w₁ (Pi.single (s 1) 1) * (homVec l (s 2) * w₃ (Pi.single (s 3) 1))) =
      ∑ i, (PivotalCategoryB.scalarDim k (S (b i)))⁻¹ *
        (w₁ (homVec (l' i)) * w₃ (homVec (m' i))) := by
  refine (sum_weight_neg_one_tree hC l m w₁ w₃).trans ?_
  simp only [apply_homVec]
  refine Eq.trans (Finset.sum_congr rfl fun b' _ => ?_)
    (sum_trace_right (hS := hS) hC hne (formHom w₁) (formHom w₃) b m' l')
  exact congrArg (fun z => sphericalTrace k (S f)
    (formHom w₁ (d, f, b') ≫ S d ◁ formHom w₃ (c, b', a) ≫ z)) h

end Apply

section Incompatible

variable (hC : IsNonDegenerate C) {a b b' c d e e' f : Fin N}

include hC

/-- The map `α` is zero where the two morphisms have no common edge. -/
theorem sum_weight_one_eq_zero (hb : b ≠ b') (l : S d ⊗ S b ⟶ S f) (m : S c ⊗ S a ⟶ S b')
    (w₀ w₂ : Module.Dual k (TriangleColour k S → k)) :
    ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS 1 s *
      (w₀ (Pi.single (s 0) 1) * homVec l (s 1) * (w₂ (Pi.single (s 2) 1) * homVec m (s 3))) =
        0 := by
  have h1 := sum_weight_one hS hC (formHom w₀) (formHom w₂) (Pi.single (d, f, b) l)
    (Pi.single (c, b', a) m)
  simp only [coord_formHom, ← homVec_apply] at h1
  refine h1.trans (Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun b₁ _ =>
    Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun d₁ _ => Finset.sum_eq_zero fun e₁ _ =>
    Finset.sum_eq_zero fun f₁ _ => ?_)
  by_cases h : b₁ = b
  · rw [Pi.single_eq_of_ne (i := (c, b', a)) (by simp [h, hb])]
    simp
  · rw [Pi.single_eq_of_ne (i := (d, f, b)) (by simp [h])]
    simp

/-- The map `ᾱ` is zero where the two morphisms have no common edge. -/
theorem sum_weight_neg_one_eq_zero (he : e ≠ e') (l : S e ⊗ S a ⟶ S f) (m : S d ⊗ S c ⟶ S e')
    (w₁ w₃ : Module.Dual k (TriangleColour k S → k)) :
    ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS (-1) s *
      (homVec m (s 0) * w₁ (Pi.single (s 1) 1) * (homVec l (s 2) * w₃ (Pi.single (s 3) 1))) =
        0 := by
  have h1 := sum_weight_neg_one hS hC (formHom w₁) (formHom w₃) (Pi.single (d, e', c) m)
    (Pi.single (e, f, a) l)
  simp only [coord_formHom, ← homVec_apply] at h1
  refine h1.trans (Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun b₁ _ =>
    Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun d₁ _ => Finset.sum_eq_zero fun e₁ _ =>
    Finset.sum_eq_zero fun f₁ _ => ?_)
  by_cases h : e₁ = e
  · rw [Pi.single_eq_of_ne (i := (d, e', c)) (by simp [h, he])]
    simp
  · rw [Pi.single_eq_of_ne (i := (e, f, a)) (by simp [h])]
    simp

end Incompatible

section Coordinates

section Indicators

/-! Sums over the indices of four lines with the indicators of two of them. -/

variable {T : Type*} [Fintype T] [DecidableEq T] (F : (Fin 4 → T) → k) (v v' : T → k) (t t' : T)

theorem sum_indicators_even :
    ∑ s : Fin 4 → T, F s * ((Pi.single (s 0) 1 : T → k) t * v (s 1) *
        ((Pi.single (s 2) 1 : T → k) t' * v' (s 3))) =
      ∑ s, ∑ s', F ![t, s, t', s'] * (v s * v' s') := by
  refine Eq.trans ?_ (Fintype.sum_prod_type' _)
  refine (Fintype.sum_of_injective (fun x : T × T => ![t, x.1, t', x.2])
    (fun x y h => Prod.ext (congrFun h 1) (congrFun h 3)) _ _ (fun s hs => ?_) fun x => ?_).symm
  · by_cases h0 : t = s 0
    · have h2 : t' ≠ s 2 := fun h2 => hs ⟨(s 1, s 3), funext fun i => by fin_cases i <;> simp [*]⟩
      rw [Pi.single_eq_of_ne h2]
      ring
    · rw [Pi.single_eq_of_ne h0]
      ring
  · simp

theorem sum_indicators_odd :
    ∑ s : Fin 4 → T, F s * (v (s 0) * (Pi.single (s 1) 1 : T → k) t *
        (v' (s 2) * (Pi.single (s 3) 1 : T → k) t')) =
      ∑ s, ∑ s', F ![s, t, s', t'] * (v s * v' s') := by
  refine Eq.trans ?_ (Fintype.sum_prod_type' _)
  refine (Fintype.sum_of_injective (fun x : T × T => ![x.1, t, x.2, t'])
    (fun x y h => Prod.ext (congrFun h 0) (congrFun h 2)) _ _ (fun s hs => ?_) fun x => ?_).symm
  · by_cases h1 : t = s 1
    · have h3 : t' ≠ s 3 := fun h3 => hs ⟨(s 0, s 2), funext fun i => by fin_cases i <;> simp [*]⟩
      rw [Pi.single_eq_of_ne h3]
      ring
    · rw [Pi.single_eq_of_ne h1]
      ring
  · simp

end Indicators

variable (hC : IsNonDegenerate C) (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j)

include hC hne

/-- **The map `α`** in coordinates. -/
theorem sum_weight_one_coord {a b c d f : Fin N} (l : S d ⊗ S b ⟶ S f) (m : S c ⊗ S a ⟶ S b)
    {ι : Type*} [Fintype ι] (e : ι → Fin N) (m' : ∀ i, S d ⊗ S c ⟶ S (e i))
    (l' : ∀ i, S (e i) ⊗ S a ⟶ S f)
    (h : (α_ (S d) (S c) (S a)).hom ≫ S d ◁ m ≫ l = ∑ i, m' i ▷ S a ≫ l' i)
    (t t' : TriangleColour k S) :
    ∑ s, ∑ s', sphericalPointWeight S hS 1 ![t, s, t', s'] * (homVec l s * homVec m s') =
      ∑ i, (PivotalCategoryB.scalarDim k (S (e i)))⁻¹ * (homVec (m' i) t * homVec (l' i) t') :=
  (sum_indicators_even _ _ _ t t').symm.trans (sum_weight_one_homVec hC hne l m e m' l' h
    (LinearMap.proj t) (LinearMap.proj t'))

/-- **The map `ᾱ`** in coordinates. -/
theorem sum_weight_neg_one_coord {a c d e f : Fin N} (l : S e ⊗ S a ⟶ S f) (m : S d ⊗ S c ⟶ S e)
    {ι : Type*} [Fintype ι] (b : ι → Fin N) (m' : ∀ i, S c ⊗ S a ⟶ S (b i))
    (l' : ∀ i, S d ⊗ S (b i) ⟶ S f)
    (h : (α_ (S d) (S c) (S a)).inv ≫ m ▷ S a ≫ l = ∑ i, S d ◁ m' i ≫ l' i)
    (t t' : TriangleColour k S) :
    ∑ s, ∑ s', sphericalPointWeight S hS (-1) ![s, t, s', t'] * (homVec m s * homVec l s') =
      ∑ i, (PivotalCategoryB.scalarDim k (S (b i)))⁻¹ * (homVec (l' i) t * homVec (m' i) t') :=
  (sum_indicators_odd _ _ _ t t').symm.trans (sum_weight_neg_one_homVec hC hne l m b m' l' h
    (LinearMap.proj t) (LinearMap.proj t'))

end Coordinates

section Inverse

theorem homVec_of_isTraceDual {a b c : Fin N} {δ : Fin _ → (S a ⊗ S c ⟶ S b)}
    (hδ : IsTraceDual (k := k) (basis k S a b c) δ) (i) :
    homVec (δ i) = (Pi.single ⟨(a, b, c), i⟩ 1 : TriangleColour k S → k) := by
  rw [homVec, Finset.sum_eq_single i, hδ i i, if_pos rfl]
  · intro j _ hj
    rw [hδ j i, if_neg hj, Pi.single_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

variable (hC : IsSemisimpleSpherical k C) (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
  (hall : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))

include hC hne hall

/-- **Up to dimensions the map `ᾱ` is inverse to the map `α`.** -/
theorem sum_weight_mul_weight (s s' t t' : TriangleColour k S) (h : s.1.2.2 = s'.1.2.1) :
    ∑ u, ∑ u', PivotalCategoryB.scalarDim k (S u.1.2.1) *
        (sphericalPointWeight S hS 1 ![u, s, u', s'] *
          sphericalPointWeight S hS (-1) ![u, t, u', t']) =
      if s = t ∧ s' = t' then (PivotalCategoryB.scalarDim k (S s'.1.2.1))⁻¹ else 0 := by
  obtain ⟨⟨d, f, b⟩, p⟩ := s
  obtain ⟨⟨c, b', a⟩, q⟩ := s'
  obtain rfl : b = b' := h
  obtain ⟨l, hl⟩ := exists_isTraceDual hC.2.1 (basis k S d f b)
  obtain ⟨m, hm⟩ := exists_isTraceDual hC.2.1 (basis k S c b a)
  obtain ⟨n, x, hx⟩ := (hC.isSplittingFamily hS hne hall).exists_sum_comp_eq_id (S d ⊗ S c)
  have hz (z : (S d ⊗ S c) ⊗ S a ⟶ S f) :
      z = ∑ i, (x i).2.1 ▷ S a ≫ (x i).2.2 ▷ S a ≫ z := by
    conv_lhs => rw [← Category.id_comp z, ← id_whiskerRight, ← hx, sum_whiskerRight,
      Preadditive.sum_comp]
    simp only [comp_whiskerRight, Category.assoc]
  have h0 (i) : PivotalCategoryB.scalarDim k (S (x i).1) ≠ 0 :=
    scalarDim_ne_zero_of_isSimpleObject k
      (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)) hC.2.1 (hS _)
  set z := (α_ (S d) (S c) (S a)).hom ≫ S d ◁ m q ≫ l p with hzd
  have h1 (u u' : TriangleColour k S) :
      sphericalPointWeight S hS 1 ![u, ⟨(d, f, b), p⟩, u', ⟨(c, b, a), q⟩] =
        ∑ i, (PivotalCategoryB.scalarDim k (S (x i).1))⁻¹ *
          (homVec (x i).2.1 u * homVec ((x i).2.2 ▷ S a ≫ z) u') := by
    rw [← sum_weight_one_coord (hS := hS) hC.2.1 hne (l p) (m q) _ _ _ (hz z) u u',
      homVec_of_isTraceDual hl, homVec_of_isTraceDual hm, Fintype.sum_eq_single ⟨(d, f, b), p⟩,
      Fintype.sum_eq_single ⟨(c, b, a), q⟩, Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one]
    · intro y hy
      rw [Pi.single_eq_of_ne hy, mul_zero, mul_zero]
    · intro y hy
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [Pi.single_eq_of_ne hy, zero_mul, mul_zero]
  have h2 (i) (u : TriangleColour k S) : PivotalCategoryB.scalarDim k (S u.1.2.1) *
      homVec (x i).2.1 u = PivotalCategoryB.scalarDim k (S (x i).1) * homVec (x i).2.1 u :=
    congrFun (mul_homVec (fun y => PivotalCategoryB.scalarDim k (S y.2.1)) (x i).2.1) u
  have h3 (u u' : TriangleColour k S) : PivotalCategoryB.scalarDim k (S u.1.2.1) *
      (sphericalPointWeight S hS 1 ![u, ⟨(d, f, b), p⟩, u', ⟨(c, b, a), q⟩] *
        sphericalPointWeight S hS (-1) ![u, t, u', t']) = ∑ i, sphericalPointWeight S hS (-1)
          ![u, t, u', t'] * (homVec (x i).2.1 u * homVec ((x i).2.2 ▷ S a ≫ z) u') := by
    rw [h1, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (PivotalCategoryB.scalarDim k (S (x i).1))⁻¹ *
      homVec ((x i).2.2 ▷ S a ≫ z) u' * sphericalPointWeight S hS (-1) ![u, t, u', t'] * h2 i u +
      homVec ((x i).2.2 ▷ S a ≫ z) u' * sphericalPointWeight S hS (-1) ![u, t, u', t'] *
        homVec (x i).2.1 u * inv_mul_cancel₀ (h0 i)
  simp only [h3]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  have h4 (i) := (sum_indicators_odd _ _ _ t t').symm.trans (sum_weight_neg_one_tree (hS := hS)
    hC.2.1 ((x i).2.2 ▷ S a ≫ z) (x i).2.1 (LinearMap.proj t) (LinearMap.proj t'))
  simp only [h4]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun b' _ => ?_) ((sum_trace_right (hS := hS) hC.2.1 hne
    (formHom (LinearMap.proj t)) (formHom (LinearMap.proj t')) (ι := Unit) (fun _ => b)
    (fun _ => m q) fun _ => l p).trans ?_)
  · rw [← map_sum]
    simp only [← Preadditive.comp_sum]
    rw [← hz, hzd, Iso.inv_hom_id_assoc, Finset.univ_unique, Finset.sum_singleton]
  · rw [Finset.univ_unique, Finset.sum_singleton, ← apply_homVec, ← apply_homVec,
      homVec_of_isTraceDual hl, homVec_of_isTraceDual hm]
    simp only [LinearMap.proj_apply, Pi.single_apply, ite_and, eq_comm (b := t), eq_comm (b := t')]
    split_ifs <;> simp

end Inverse

end FurtherTheory.PointWeights

end
