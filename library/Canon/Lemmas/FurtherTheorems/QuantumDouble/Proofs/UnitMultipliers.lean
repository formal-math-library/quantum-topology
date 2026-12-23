import Canon.Lemmas.FurtherTheorems.QuantumDouble.MutationRelations
import Canon.Models.Cluster.QuantumDoubleKronecker

/-!
# The quantum double of a feed with multipliers `1`

Every feed with multipliers `1` has a quantum double. The polygon relations with `i ≠ j` of its
saturated coordinate groupoid are the rectangle and the pentagon relations, which the quantum
mutations of the doubles satisfy.

## Main results

* `FurtherTheorems.QuantumDouble.isDoubleCompatible`: the relations of the groupoid hold for the
  doubles.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open CategoryTheory Opposite Cluster Cluster.IsQuantumDouble Cluster.SaturatedCoordinateGroupoid
open Cluster.QuantumXVarietySanity (unitFeed unitFeed_ε)

attribute [local instance] FintypeCat.fintype

section Letters

variable {I J K : Type} [Finite I] [Finite J] [Finite K] {f : RationalFeed I} {g : RationalFeed J}
  {h : RationalFeed K}

/-- A feed isomorphism followed by a mutation is a mutation. -/
theorem isMutation_of_isIsomorphism_left {σ : I ≃ J} {k : J} {μ : J ≃ K}
    (hσ : f.IsIsomorphism g σ) (hμ : g.IsMutation h k μ) :
    f.IsMutation h (σ.symm k) (σ.trans μ) := by
  obtain ⟨k, rfl⟩ := σ.surjective k
  rw [σ.symm_apply_apply]
  refine ⟨fun a => (hμ.1 _).trans (hσ.2 a), fun a b hab => ?_, fun a b ha hb hle => ?_,
    fun a b ha hb hlt => ?_⟩
  · rw [← hσ.1 a b]
    exact hμ.2.1 _ _ (by rwa [σ.apply_eq_iff_eq, σ.apply_eq_iff_eq])
  · rw [← hσ.1 a b]
    exact hμ.2.2.1 _ _ (σ.injective.ne ha) (σ.injective.ne hb) (by rwa [hσ.1, hσ.1])
  · rw [← hσ.1 a b, ← hσ.1 a k, ← hσ.1 k b]
    exact hμ.2.2.2 _ _ (σ.injective.ne ha) (σ.injective.ne hb) (by rwa [hσ.1, hσ.1])

/-- A mutation followed by a feed isomorphism is a mutation. -/
theorem isMutation_of_isIsomorphism_right {k : I} {μ : I ≃ J} {σ : J ≃ K}
    (hμ : f.IsMutation g k μ) (hσ : g.IsIsomorphism h σ) : f.IsMutation h k (μ.trans σ) :=
  ⟨fun a => (hσ.2 _).trans (hμ.1 a), fun a b hab => (hσ.1 _ _).trans (hμ.2.1 a b hab),
    fun a b ha hb hle => (hσ.1 _ _).trans (hμ.2.2.1 a b ha hb hle),
    fun a b ha hb hlt => (hσ.1 _ _).trans (hμ.2.2.2 a b ha hb hlt)⟩

/-- All multipliers of the feed are `1`. -/
def HasUnitMultipliers (x : IndexedFeed.{0}) : Prop :=
  ∀ a, x.2.d a = 1

/-- A mutation or a feed isomorphism of a feed with multipliers `1` gives such a feed. -/
theorem hasUnitMultipliers_of_letter {x y : IndexedFeed.{0}} (e : x ⟶ y)
    (h : HasUnitMultipliers x) : HasUnitMultipliers y := fun b => by
  rcases e with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
  · obtain ⟨a, rfl⟩ := σ.surjective b
    rw [hσ.2, h]
  · obtain ⟨a, rfl⟩ := μ.surjective b
    rw [hμ.1, h]

/-- A feed reached from a feed with multipliers `1` by mutations and feed isomorphisms is such a
feed. -/
theorem hasUnitMultipliers_of_path {x y : Paths IndexedFeed.{0}} (p : x ⟶ y) :
    HasUnitMultipliers x → HasUnitMultipliers y := by
  induction p using Paths.induction with
  | id => exact id
  | comp p e ih => exact fun h => hasUnitMultipliers_of_letter e (ih h)

/-- The multipliers of the feeds equivalent to a feed with multipliers `1` are `1`. -/
theorem hasUnitMultipliers_of_isEquivalent {i x : IndexedFeed.{0}} (hi : HasUnitMultipliers i)
    (h : IsEquivalent i x) : HasUnitMultipliers x :=
  h.elim fun p => hasUnitMultipliers_of_path p hi

end Letters

section Walk

variable {I : FintypeCat.{0}} [DecidableEq I] {f f' g g' : RationalFeed I} {i j : I}

/-- A mutation in the direction `i` between two transpositions of `i` and `j` is a mutation in the
direction `j`. -/
theorem isMutation_swap (hσ : f.IsIsomorphism f' (Equiv.swap i j))
    (hμ : f'.IsMutation g' i (Equiv.refl I)) (hσ' : g'.IsIsomorphism g (Equiv.swap i j)) :
    f.IsMutation g j (Equiv.refl I) := by
  have h := isMutation_of_isIsomorphism_right (isMutation_of_isIsomorphism_left hσ hμ) hσ'
  rwa [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.trans_refl, Equiv.swap_swap] at h

/-- A quantum mutation of doubles depends only on the direction and the bijection. -/
theorem doubleMutationHom_congr {x y : IndexedFeed.{0}} {k k' : x.1} {μ μ' : x.1 ≃ y.1}
    (hk : k = k') (hμ : μ = μ') (h : x.2.IsMutation y.2 k μ) (h' : x.2.IsMutation y.2 k' μ') :
    doubleMutationHom k μ h = doubleMutationHom k' μ' h' := by
  subst hk hμ
  rfl

/-- The quantum mutation of the doubles in the direction `i` between two transpositions of `i` and
`j` is the quantum mutation in the direction `j`. -/
theorem doubleMutationHom_swap (hσ : f.IsIsomorphism f' (Equiv.swap i j))
    (hμ : f'.IsMutation g' i (Equiv.refl I)) (hσ' : g'.IsIsomorphism g (Equiv.swap i j)) :
    doubleRelabelHom (x := ⟨I, g'⟩) (g := ⟨I, g⟩) (Equiv.swap i j) hσ' ≫
        doubleMutationHom (x := ⟨I, f'⟩) (g := ⟨I, g'⟩) i (Equiv.refl I) hμ ≫
        doubleRelabelHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) (Equiv.swap i j) hσ =
      doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, g⟩) j (Equiv.refl I)
        (isMutation_swap hσ hμ hσ') := by
  have h := isMutation_of_isIsomorphism_left hσ hμ
  have h' := isMutation_of_isIsomorphism_right h hσ'
  rw [doubleMutationHom_comp_doubleRelabelHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) (y := ⟨I, g'⟩)
      (Equiv.swap i j) i (Equiv.refl I) hσ hμ h,
    doubleRelabelHom_comp_doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, g'⟩) (y := ⟨I, g⟩) _ _
      (Equiv.swap i j) h hσ' h']
  exact doubleMutationHom_congr (x := ⟨I, f⟩) (y := ⟨I, g⟩)
    (by rw [Equiv.symm_swap, Equiv.swap_apply_left])
    (by rw [Equiv.trans_refl, Equiv.swap_swap]) _ _

end Walk

section Relations

/-- The quantum mutation of the double along the identity bijection. -/
theorem relabelMutation_refl {I : Type*} [Fintype I] [DecidableEq I] (f f₂ : Feed I) (k : I)
    (hd : ∀ a, f₂.d (Equiv.refl I a) = f.d a)
    (hε : ∀ a b, f₂.ε (Equiv.refl I a) (Equiv.refl I b) = matrixMutation id f.ε k a b)
    (z : (doubleFeed f₂).SkewField) :
    relabelMutation f f₂ k (Equiv.refl I) hd hε z =
      doubleMutation f f₂ k (funext hd) (Matrix.ext hε) z := by
  have h : (relabelMutation f f₂ k (Equiv.refl I) hd hε).toAlgHom =
      (doubleMutation f f₂ k (funext hd) (Matrix.ext hε)).toAlgHom := by
    refine Skein.QuantumTorus.FractionField.algHom_ext_e fun v => ?_
    refine (relabelMutation_gen f f₂ k (Equiv.refl I) hd hε v).trans ?_
    refine Eq.trans ?_ (doubleMutation_gen_eq f f₂ k (funext hd) (Matrix.ext hε) v).symm
    congr 1
    ext (a | a) <;> rfl
  exact DFunLike.congr_fun h z

variable {I : FintypeCat.{0}} {f g : RationalFeed I} {i j : I}

open Classical in
/-- The matrix of the mutated feed, for feeds with multipliers `1`. -/
theorem unitFeed_ε_eq_matrixMutation (h : f.IsMutation g i (Equiv.refl I)) :
    (unitFeed ⟨I, g⟩).ε = matrixMutation id (unitFeed ⟨I, f⟩).ε i :=
  Matrix.ext fun a b => unitFeed_ε_of_isMutation (x := ⟨I, f⟩) (g := ⟨I, g⟩) i (Equiv.refl I) h a b

open Classical in
/-- The quantum mutation of the doubles with the identity bijection, as a map. -/
theorem doubleMutationHom_apply (h : f.IsMutation g i (Equiv.refl I))
    (z : (doubleFeed (unitFeed ⟨I, g⟩)).SkewField) :
    Feed.TorusHom.toRingHom
        (doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, g⟩) i (Equiv.refl I) h) z =
      doubleMutation (unitFeed ⟨I, f⟩) (unitFeed ⟨I, g⟩) i rfl (unitFeed_ε_eq_matrixMutation h)
        z :=
  relabelMutation_refl (unitFeed ⟨I, f⟩) (unitFeed ⟨I, g⟩) i (fun _ => rfl)
    (unitFeed_ε_of_isMutation (x := ⟨I, f⟩) (g := ⟨I, g⟩) i (Equiv.refl I) h) z

/-- The matrix of a feed with multipliers `1` is skew-symmetric. -/
theorem ε_eq_neg {J : Type*} [Finite J] {f : RationalFeed J} (hd : ∀ a, f.d a = 1) (a b : J) :
    f.ε a b = -f.ε b a := by
  have h := f.skew a b
  rw [hd a, hd b, div_one, div_one] at h
  exact_mod_cast h

variable {f₀ f₁ f₂ f₃ f₄ f₅ : RationalFeed I}

/-- **The pentagon relation** for the quantum mutations of the doubles, as morphisms of `QTor*`:
for a feed with multipliers `1` and `ε i j = ± 1`, the composite of the quantum mutations in the
directions `i`, `j`, `i`, `j`, `i` is the relabelling by the transposition of `i` and `j`. -/
theorem doubleMutationHom_pentagon [hI : DecidableEq I] (hd : ∀ a, f₀.d a = 1) (hij : i ≠ j)
    (hε : f₀.ε i j = 1 ∨ f₀.ε i j = -1) (h₁ : f₀.IsMutation f₁ i (Equiv.refl I))
    (h₂ : f₁.IsMutation f₂ j (Equiv.refl I)) (h₃ : f₂.IsMutation f₃ i (Equiv.refl I))
    (h₄ : f₃.IsMutation f₄ j (Equiv.refl I)) (h₅ : f₄.IsMutation f₅ i (Equiv.refl I))
    (hσ : f₀.IsIsomorphism f₅ (Equiv.swap i j)) :
    doubleMutationHom (x := ⟨I, f₄⟩) (g := ⟨I, f₅⟩) i (Equiv.refl I) h₅ ≫
        doubleMutationHom (x := ⟨I, f₃⟩) (g := ⟨I, f₄⟩) j (Equiv.refl I) h₄ ≫
          doubleMutationHom (x := ⟨I, f₂⟩) (g := ⟨I, f₃⟩) i (Equiv.refl I) h₃ ≫
            doubleMutationHom (x := ⟨I, f₁⟩) (g := ⟨I, f₂⟩) j (Equiv.refl I) h₂ ≫
              doubleMutationHom (x := ⟨I, f₀⟩) (g := ⟨I, f₁⟩) i (Equiv.refl I) h₁ =
      doubleRelabelHom (x := ⟨I, f₀⟩) (g := ⟨I, f₅⟩) (Equiv.swap i j) hσ := by
  obtain rfl : hI = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have hd₀ : (unitFeed ⟨I, f₀⟩).ε = f₀.ε := unitFeed_ε (g := ⟨I, f₀⟩) hd
  refine Subtype.ext (RingHom.ext fun z => ?_)
  have h := doubleMutation_pentagon (unitFeed ⟨I, f₀⟩) (unitFeed ⟨I, f₁⟩) (unitFeed ⟨I, f₂⟩)
    (unitFeed ⟨I, f₃⟩) (unitFeed ⟨I, f₄⟩) (unitFeed ⟨I, f₅⟩) hij.symm rfl
    (unitFeed_ε_eq_matrixMutation h₁) rfl (unitFeed_ε_eq_matrixMutation h₂) rfl
    (unitFeed_ε_eq_matrixMutation h₃) rfl (unitFeed_ε_eq_matrixMutation h₄) rfl
    (unitFeed_ε_eq_matrixMutation h₅)
    (by rw [hd₀, ε_eq_neg hd]; rcases hε with h | h <;> rw [h] <;> simp)
    (by rw [hd₀]; exact ε_eq_neg hd i j)
    (unitFeed_ε_of_isIsomorphism (x := ⟨I, f₀⟩) (g := ⟨I, f₅⟩) (Equiv.swap i j) hσ)
    (fun _ => rfl) z
  rw [← doubleMutationHom_apply h₅, ← doubleMutationHom_apply h₄, ← doubleMutationHom_apply h₃,
    ← doubleMutationHom_apply h₂, ← doubleMutationHom_apply h₁] at h
  exact h

/-- **The rectangle relation** for the quantum mutations of the doubles, as morphisms of `QTor*`:
for a feed with multipliers `1` and `ε i j = 0`, the quantum mutations in the directions `i` and
`j` commute. -/
theorem doubleMutationHom_rectangle (hd : ∀ a, f₀.d a = 1) (hij : i ≠ j) (hε : f₀.ε i j = 0)
    (h₁ : f₀.IsMutation f₁ i (Equiv.refl I)) (h₂ : f₁.IsMutation f₂ j (Equiv.refl I))
    (h₃ : f₀.IsMutation f₃ j (Equiv.refl I)) (h₄ : f₃.IsMutation f₂ i (Equiv.refl I)) :
    doubleMutationHom (x := ⟨I, f₁⟩) (g := ⟨I, f₂⟩) j (Equiv.refl I) h₂ ≫
        doubleMutationHom (x := ⟨I, f₀⟩) (g := ⟨I, f₁⟩) i (Equiv.refl I) h₁ =
      doubleMutationHom (x := ⟨I, f₃⟩) (g := ⟨I, f₂⟩) i (Equiv.refl I) h₄ ≫
        doubleMutationHom (x := ⟨I, f₀⟩) (g := ⟨I, f₃⟩) j (Equiv.refl I) h₃ := by
  classical
  have hd₀ : (unitFeed ⟨I, f₀⟩).ε = f₀.ε := unitFeed_ε (g := ⟨I, f₀⟩) hd
  refine Subtype.ext (RingHom.ext fun z => ?_)
  have h := doubleMutation_rectangle (unitFeed ⟨I, f₀⟩) (unitFeed ⟨I, f₁⟩) (unitFeed ⟨I, f₃⟩)
    (unitFeed ⟨I, f₂⟩) hij.symm rfl (unitFeed_ε_eq_matrixMutation h₁) rfl
    (unitFeed_ε_eq_matrixMutation h₂) rfl (unitFeed_ε_eq_matrixMutation h₃) rfl
    (unitFeed_ε_eq_matrixMutation h₄) (by rw [hd₀]; exact hε)
    (by rw [hd₀]; exact (ε_eq_neg hd j i).trans (by rw [hε, neg_zero])) z
  rw [← doubleMutationHom_apply h₄, ← doubleMutationHom_apply h₃,
    ← doubleMutationHom_apply h₂, ← doubleMutationHom_apply h₁] at h
  exact h

end Relations

section Polygon

variable {I : FintypeCat.{0}} [DecidableEq I] {f f' f'' g g' : RationalFeed I} {i j : I}

/-- A transposition carries back. -/
theorem isIsomorphism_swap_symm (h : f.IsIsomorphism g (Equiv.swap i j)) :
    g.IsIsomorphism f (Equiv.swap i j) :=
  ⟨fun a b => by rw [← h.1, Equiv.swap_apply_self, Equiv.swap_apply_self],
    fun a => by rw [← h.2, Equiv.swap_apply_self]⟩

omit [DecidableEq I] in
/-- Three morphisms with a known composite in a longer composite. -/
theorem comp_eq_of_comp_eq {C : Type*} [Category C] {A B A' B' D E : C} (a : A ⟶ B) {b : B ⟶ A'}
    {c : A' ⟶ B'} {d : B' ⟶ D} {e : B ⟶ D} (h : b ≫ c ≫ d = e) (r : D ⟶ E) :
    a ≫ b ≫ c ≫ d ≫ r = a ≫ e ≫ r := by
  simp only [← h, Category.assoc]

/-- The quantum mutation in the direction `i` between two transpositions of `i` and `j`, in the
opposite category. -/
theorem doubleMutationHom_swap_op (hσ : f.IsIsomorphism f' (Equiv.swap i j))
    (hμ : f'.IsMutation g' i (Equiv.refl I)) (hσ' : g'.IsIsomorphism g (Equiv.swap i j)) :
    (doubleRelabelHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) (Equiv.swap i j) hσ).op ≫
        (doubleMutationHom (x := ⟨I, f'⟩) (g := ⟨I, g'⟩) i (Equiv.refl I) hμ).op ≫
        (doubleRelabelHom (x := ⟨I, g'⟩) (g := ⟨I, g⟩) (Equiv.swap i j) hσ').op =
      (doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, g⟩) j (Equiv.refl I)
        (isMutation_swap hσ hμ hσ')).op := by
  rw [← doubleMutationHom_swap hσ hμ hσ', op_comp, op_comp, Category.assoc]

/-- The functor `doublePathFunctor` on two steps of a polygon: a mutation in the direction `i`,
twice followed by the transposition of `i` and `j`, goes to the quantum mutations in the directions
`i` and `j`. -/
theorem doublePathFunctor_two_steps {h : RationalFeed I} (hμ : f.IsMutation f' i (Equiv.refl I))
    (hσ : f'.IsIsomorphism f'' (Equiv.swap i j)) (hμ' : f''.IsMutation g' i (Equiv.refl I))
    (hσ' : g'.IsIsomorphism g (Equiv.swap i j))
    (r : (Paths.of IndexedFeed.{0}).obj ⟨I, g⟩ ⟶ (Paths.of IndexedFeed.{0}).obj ⟨I, h⟩) :
    doublePathFunctor.map (mutationPath (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ ≫
        isoPath (f := ⟨I, f'⟩) (g := ⟨I, f''⟩) (Equiv.swap i j) hσ ≫
          mutationPath (f := ⟨I, f''⟩) (g := ⟨I, g'⟩) i (Equiv.refl I) hμ' ≫
            isoPath (f := ⟨I, g'⟩) (g := ⟨I, g⟩) (Equiv.swap i j) hσ' ≫ r) =
      (doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ).op ≫
        (doubleMutationHom (x := ⟨I, f'⟩) (g := ⟨I, g⟩) j (Equiv.refl I)
          (isMutation_swap hσ hμ' hσ')).op ≫ doublePathFunctor.map r := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    doublePathFunctor_isoPath, doublePathFunctor_isoPath, doublePathFunctor_mutationPath,
    doublePathFunctor_mutationPath]
  exact comp_eq_of_comp_eq _ (doubleMutationHom_swap_op hσ hμ' hσ') _

omit [DecidableEq I] in
/-- Seven morphisms of which the first five and the last two have known composites. -/
theorem comp_eq_id_of_comp_eq {C : Type*} [Category C] {A₀ A₁ A₂ A₃ A₄ A₅ : C} {a : A₀ ⟶ A₁}
    {b : A₁ ⟶ A₂} {c : A₂ ⟶ A₃} {d : A₃ ⟶ A₄} {e : A₄ ⟶ A₅} {r : A₀ ⟶ A₅} {s : A₅ ⟶ A₀}
    (h : a ≫ b ≫ c ≫ d ≫ e = r) (hr : r ≫ s = 𝟙 _) : a ≫ b ≫ c ≫ d ≫ e ≫ s ≫ 𝟙 _ = 𝟙 _ := by
  rw [Category.comp_id, ← hr, ← h]
  simp only [Category.assoc]

/-- The functor `doublePathFunctor` sends the pentagon to an identity. -/
theorem doublePathFunctor_pentagon (hd : ∀ a, f.d a = 1) (hij : i ≠ j)
    (hε : f.ε i j = 1 ∨ f.ε i j = -1)
    (w : (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩)
    (hw : IsPolygonWalk i j 5 f f w) : doublePathFunctor.map w = 𝟙 _ := by
  obtain ⟨a₁, b₁, μ₁, σ₁, r₁, hr₁, rfl⟩ := hw
  obtain ⟨a₂, b₂, μ₂, σ₂, r₂, hr₂, rfl⟩ := hr₁
  obtain ⟨a₃, b₃, μ₃, σ₃, r₃, hr₃, rfl⟩ := hr₂
  obtain ⟨a₄, b₄, μ₄, σ₄, r₄, hr₄, rfl⟩ := hr₃
  obtain ⟨a₅, b₅, μ₅, σ₅, r₅, hr₅, rfl⟩ := hr₄
  obtain ⟨rfl, rfl⟩ := hr₅
  have h := congrArg Quiver.Hom.op (doubleMutationHom_pentagon hd hij hε μ₁
    (isMutation_swap σ₁ μ₂ σ₂) μ₃ (isMutation_swap σ₃ μ₄ σ₄) μ₅ (isIsomorphism_swap_symm σ₅))
  simp only [op_comp, Category.assoc] at h
  have h2 : (doubleRelabelHom (x := ⟨I, b₅⟩) (g := ⟨I, a₅⟩) _ (isIsomorphism_swap_symm σ₅)).op ≫
      (doubleRelabelHom (x := ⟨I, a₅⟩) (g := ⟨I, b₅⟩) _ σ₅).op = 𝟙 _ := by
    have h3 : b₅.IsIsomorphism b₅ ((Equiv.swap i j).trans (Equiv.swap i j)) := by
      rw [Equiv.swap_swap]
      exact ⟨fun _ _ => rfl, fun _ => rfl⟩
    rw [← op_comp, doubleRelabelHom_comp (x := ⟨I, b₅⟩) (g := ⟨I, a₅⟩) (y := ⟨I, b₅⟩) _ _
      (isIsomorphism_swap_symm σ₅) σ₅ h3,
      doubleRelabelHom_eq_id (x := ⟨I, b₅⟩) (Equiv.swap_swap i j) h3]
    rfl
  refine (doublePathFunctor_two_steps μ₁ σ₁ μ₂ σ₂ _).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ t) (doublePathFunctor_two_steps μ₃ σ₃ μ₄ σ₄ _)).trans ?_
  have h4 : doublePathFunctor.map (mutationPath (f := ⟨I, b₄⟩) (g := ⟨I, a₅⟩) i (Equiv.refl I) μ₅ ≫
      isoPath (f := ⟨I, a₅⟩) (g := ⟨I, b₅⟩) (Equiv.swap i j) σ₅ ≫ 𝟙 _) =
      (doubleMutationHom (x := ⟨I, b₄⟩) (g := ⟨I, a₅⟩) i (Equiv.refl I) μ₅).op ≫
        (doubleRelabelHom (x := ⟨I, a₅⟩) (g := ⟨I, b₅⟩) (Equiv.swap i j) σ₅).op ≫ 𝟙 _ := by
    rw [Functor.map_comp, Functor.map_comp, doublePathFunctor_mutationPath,
      doublePathFunctor_isoPath]
    exact congrArg (fun t => _ ≫ _ ≫ t) (doublePathFunctor.map_id _)
  refine (congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ t) h4).trans ?_
  exact comp_eq_id_of_comp_eq h h2

omit [DecidableEq I] in
/-- Four morphisms around a square, with two pairs of inverses, compose to the identity. -/
theorem comp_eq_id_of_square {C : Type*} [Category C] {A₀ A₁ A₂ A₃ : C} {a : A₀ ⟶ A₁} {b : A₁ ⟶ A₂}
    {c : A₂ ⟶ A₃} {d : A₃ ⟶ A₀} {d' : A₀ ⟶ A₃} {c' : A₃ ⟶ A₂} (h : a ≫ b = d' ≫ c')
    (hc : c' ≫ c = 𝟙 _) (hd : d' ≫ d = 𝟙 _) : a ≫ b ≫ c ≫ d ≫ 𝟙 _ = 𝟙 _ := by
  rw [← Category.assoc, h, Category.assoc, ← Category.assoc c', hc, Category.id_comp,
    Category.comp_id, hd]

/-- The functor `doublePathFunctor` sends the rectangle to an identity. -/
theorem doublePathFunctor_rectangle (hd : ∀ a, f.d a = 1) (hij : i ≠ j) (hε : f.ε i j = 0)
    (w : (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩)
    (hw : IsPolygonWalk i j 4 f f w) : doublePathFunctor.map w = 𝟙 _ := by
  obtain ⟨a₁, b₁, μ₁, σ₁, r₁, hr₁, rfl⟩ := hw
  obtain ⟨a₂, b₂, μ₂, σ₂, r₂, hr₂, rfl⟩ := hr₁
  obtain ⟨a₃, b₃, μ₃, σ₃, r₃, hr₃, rfl⟩ := hr₂
  obtain ⟨a₄, b₄, μ₄, σ₄, r₄, hr₄, rfl⟩ := hr₃
  obtain ⟨rfl, rfl⟩ := hr₄
  have ν₃ : a₃.IsMutation b₂ i (Equiv.refl I) := SaturatedTests.isMutation_symm μ₃
  have ν₄ : b₄.IsMutation a₃ j (Equiv.refl I) :=
    SaturatedTests.isMutation_symm (isMutation_swap σ₃ μ₄ σ₄)
  have h := congrArg Quiver.Hom.op (doubleMutationHom_rectangle hd hij hε μ₁
    (isMutation_swap σ₁ μ₂ σ₂) ν₄ ν₃)
  have h₃ := congrArg Quiver.Hom.op (doubleMutationHom_comp_doubleMutationHom (x := ⟨I, a₃⟩)
    (g := ⟨I, b₂⟩) i (Equiv.refl I) ν₃ μ₃)
  have h₄ := congrArg Quiver.Hom.op (doubleMutationHom_comp_doubleMutationHom (x := ⟨I, b₄⟩)
    (g := ⟨I, a₃⟩) j (Equiv.refl I) ν₄ (isMutation_swap σ₃ μ₄ σ₄))
  rw [op_comp] at h₃ h₄
  rw [op_comp, op_comp] at h
  refine (doublePathFunctor_two_steps μ₁ σ₁ μ₂ σ₂ _).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ t) (doublePathFunctor_two_steps μ₃ σ₃ μ₄ σ₄ _)).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ t) (doublePathFunctor.map_id _)).trans ?_
  exact comp_eq_id_of_square h h₃ h₄

/-- The relations of the saturated coordinate groupoid hold for the doubles of the feeds equivalent
to a feed with multipliers `1`. -/
theorem isDoubleCompatible {i : IndexedFeed.{0}} (hi : HasUnitMultipliers i) :
    IsDoubleCompatible i := fun x hx => by
  have hdx : ∀ a, x.2.d a = 1 := hasUnitMultipliers_of_isEquivalent hi hx
  refine ⟨hdx, fun y p q h => doublePathFunctor_eq_of_saturatedRel x y p q h
    fun _ a b p' w hab h1 h2 hw => ?_⟩
  have hp' : p' = 0 ∨ p' = 1 := by
    have h3 := ε_eq_neg hdx b a
    rw [h3, h2] at h1
    have h4 : ((p' : ℕ) : ℤ) * ((p' : ℕ) - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact Or.inl (Fin.ext (by simpa using h5))
    · exact Or.inr (Fin.ext (by simpa using sub_eq_zero.1 h5))
  rcases hp' with rfl | rfl
  · exact doublePathFunctor_rectangle hdx hab (by simpa using h2) w hw
  · exact doublePathFunctor_pentagon hdx hab (Or.inr (by simpa using h2)) w hw

end Polygon

end FurtherTheorems.QuantumDouble
