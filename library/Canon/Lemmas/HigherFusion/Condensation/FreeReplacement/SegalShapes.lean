import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.Shapes

/-!
# Complete n-fold Segal spaces by lifting

An n-uple simplicial space with Kan levels and fibrant restrictions to subshapes is a complete
n-fold Segal space exactly when restriction to the spines, to the first vertices in the frozen
directions, and from pairs of retraction triangles to their vertex are trivial fibrations.

## Main definitions

* `HigherFusion.spineShape`, `HigherFusion.constancyShape`, `HigherFusion.completenessVertex`.

## Main results

* `HigherFusion.isCompleteNFoldSegal_iff_rlp`.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat

universe u

namespace HigherFusion

variable {n : ℕ}

/-- Each component of a slice functor is the identity or constant. -/
theorem sliceFunctor_component (i : Fin n) (k : Fin n → SimplexCategory) (j : Fin n) :
    sliceFunctor i k ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) j = 𝟭 _ ∨
      ∃ a, sliceFunctor i k ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) j =
        (Functor.const _).obj a := by
  change (if j = i then 𝟭 SimplexCategory else (Functor.const _).obj (k j)) = _ ∨
    ∃ a, (if j = i then 𝟭 SimplexCategory else (Functor.const _).obj (k j)) = _
  by_cases h : j = i
  · exact Or.inl (by rw [if_pos h])
  · exact Or.inr ⟨k j, by rw [if_neg h]⟩

/-- A slice sends monomorphisms to monomorphisms. -/
instance mono_sliceFunctor_map (i : Fin n) (k : Fin n → SimplexCategory) {a b : SimplexCategory}
    (φ : a ⟶ b) [Mono φ] : Mono ((sliceFunctor i k).map φ) := by
  refine ⟨fun {e} x y h => funext fun j => ?_⟩
  have key : ∀ G : SimplexCategory ⥤ SimplexCategory,
      (G = 𝟭 _ ∨ ∃ c, G = (Functor.const _).obj c) → Mono (G.map φ) := by
    rintro G (rfl | ⟨c, rfl⟩)
    · exact ‹Mono φ›
    · exact inferInstanceAs (Mono (𝟙 c))
  have := key _ (sliceFunctor_component i k j)
  exact (cancel_mono ((sliceFunctor i k ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) j).map φ)).1
    (congrFun h j)

/-- The opposite of a slice of a monomorphism is an epimorphism. -/
instance epi_sliceFunctor_map_op (i : Fin n) (k : Fin n → SimplexCategory) {a b : SimplexCategory}
    (φ : a ⟶ b) [Mono φ] : Epi ((sliceFunctor i k).map φ).op :=
  op_epi_of_mono _

/-- A slice of two maps whose images meet in a third has the same property. -/
theorem sliceFunctor_meet (i : Fin n) (k : Fin n → SimplexCategory) {b b₀ b₁ b₂ : SimplexCategory}
    (φ₁ : b₁ ⟶ b) (φ₂ : b₂ ⟶ b) (ψ₁ : b₀ ⟶ b₁) (ψ₂ : b₀ ⟶ b₂)
    (h : ∀ (a : SimplexCategory) (x : a ⟶ b₁) (y : a ⟶ b₂), x ≫ φ₁ = y ≫ φ₂ →
      ∃ z : a ⟶ b₀, z ≫ ψ₁ = x ∧ z ≫ ψ₂ = y)
    (d : (Fin n → SimplexCategory)ᵒᵖ) (x : op ((sliceFunctor i k).obj b₁) ⟶ d)
    (y : op ((sliceFunctor i k).obj b₂) ⟶ d)
    (hxy : ((sliceFunctor i k).map φ₁).op ≫ x = ((sliceFunctor i k).map φ₂).op ≫ y) :
    ∃ z : op ((sliceFunctor i k).obj b₀) ⟶ d,
      ((sliceFunctor i k).map ψ₁).op ≫ z = x ∧ ((sliceFunctor i k).map ψ₂).op ≫ z = y := by
  have key : ∀ G : SimplexCategory ⥤ SimplexCategory,
      (G = 𝟭 _ ∨ ∃ c, G = (Functor.const _).obj c) →
      ∀ (a : SimplexCategory) (x : a ⟶ G.obj b₁) (y : a ⟶ G.obj b₂),
        x ≫ G.map φ₁ = y ≫ G.map φ₂ →
          ∃ z : a ⟶ G.obj b₀, z ≫ G.map ψ₁ = x ∧ z ≫ G.map ψ₂ = y := by
    rintro G (rfl | ⟨c, rfl⟩)
    · exact h
    · intro a x y e
      exact ⟨x, Category.comp_id x,
        (Category.comp_id x).trans ((Category.comp_id x).symm.trans (e.trans (Category.comp_id y)))⟩
  choose z hz₁ hz₂ using fun j => key _ (sliceFunctor_component i k j) _ (x.unop j) (y.unop j)
    (congrFun (congrArg Quiver.Hom.unop hxy) j)
  refine ⟨(Quiver.Hom.op (z : d.unop ⟶ (sliceFunctor i k).obj b₀) : _ ⟶ op d.unop),
    Quiver.Hom.unop_inj (funext hz₁), Quiver.Hom.unop_inj (funext hz₂)⟩

/-- The two intervals of a spine meet in their common vertex. -/
theorem subinterval_meet (m j : ℕ) (a : SimplexCategory) (x : a ⟶ ⦋m⦌) (y : a ⟶ ⦋j⦌)
    (h : x ≫ SimplexCategory.subinterval (n := m + j) 0 m (by omega) =
      y ≫ SimplexCategory.subinterval (n := m + j) m j le_rfl) :
    ∃ z : a ⟶ ⦋0⦌, z ≫ SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) = x ∧
      z ≫ SimplexCategory.const ⦋0⦌ ⦋j⦌ 0 = y := by
  have hv : ∀ t, (x.toOrderHom t).val + 0 = (y.toOrderHom t).val + m := fun t =>
    congrArg Fin.val (congrArg (fun f : a ⟶ ⦋m + j⦌ => f.toOrderHom t) h)
  refine ⟨SimplexCategory.const a ⦋0⦌ 0, ?_, ?_⟩ <;> ext t
  · have := hv t
    have : (x.toOrderHom t).val ≤ m := (x.toOrderHom t).is_le
    change m = (x.toOrderHom t).val
    omega
  · have := hv t
    have : (x.toOrderHom t).val ≤ m := (x.toOrderHom t).is_le
    change 0 = (y.toOrderHom t).val
    omega

instance mono_subinterval {p : ℕ} (j l : ℕ) (hjl : j + l ≤ p) :
    Mono (SimplexCategory.subinterval j l hjl) :=
  SimplexCategory.mono_iff_injective.2 fun _ _ h => Fin.ext
    (Nat.add_right_cancel (congrArg Fin.val h))

instance mono_const_zero (b : SimplexCategory) (t : Fin (b.len + 1)) :
    Mono (SimplexCategory.const ⦋0⦌ b t) :=
  SimplexCategory.mono_iff_injective.2 fun a c _ => Subsingleton.elim (α := Fin 1) a c

/-- Two faces of the triangle meet in their common vertex. -/
theorem horn_zero_meet (a : SimplexCategory) (x y : a ⟶ ⦋1⦌)
    (h : x ≫ SimplexCategory.δ (2 : Fin 3) = y ≫ SimplexCategory.δ (1 : Fin 3)) :
    ∃ z : a ⟶ ⦋0⦌,
      z ≫ SimplexCategory.δ (1 : Fin 2) = x ∧ z ≫ SimplexCategory.δ (1 : Fin 2) = y := by
  have hv : ∀ u v : Fin 2, (SimplexCategory.δ (2 : Fin 3)).toOrderHom u =
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom v → u = 0 ∧ v = 0 := by decide
  have ht := fun t => hv _ _ (congrArg (fun f : a ⟶ ⦋2⦌ => f.toOrderHom t) h)
  refine ⟨SimplexCategory.const a ⦋0⦌ 0, ?_, ?_⟩ <;> ext t
  · exact congrArg Fin.val (ht t).1.symm
  · exact congrArg Fin.val (ht t).2.symm

/-- Two faces of the triangle meet in their common vertex. -/
theorem horn_two_meet (a : SimplexCategory) (x y : a ⟶ ⦋1⦌)
    (h : x ≫ SimplexCategory.δ (0 : Fin 3) = y ≫ SimplexCategory.δ (1 : Fin 3)) :
    ∃ z : a ⟶ ⦋0⦌,
      z ≫ SimplexCategory.δ (0 : Fin 2) = x ∧ z ≫ SimplexCategory.δ (0 : Fin 2) = y := by
  have hv : ∀ u v : Fin 2, (SimplexCategory.δ (0 : Fin 3)).toOrderHom u =
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom v → u = 1 ∧ v = 1 := by decide
  have ht := fun t => hv _ _ (congrArg (fun f : a ⟶ ⦋2⦌ => f.toOrderHom t) h)
  refine ⟨SimplexCategory.const a ⦋0⦌ 0, ?_, ?_⟩ <;> ext t
  · exact congrArg Fin.val (ht t).1.symm
  · exact congrArg Fin.val (ht t).2.symm

/-- The two short sides of the triangle meet in their common vertex. -/
theorem spine_two_meet (a : SimplexCategory) (x y : a ⟶ ⦋1⦌)
    (h : x ≫ SimplexCategory.δ (2 : Fin 3) = y ≫ SimplexCategory.δ (0 : Fin 3)) :
    ∃ z : a ⟶ ⦋0⦌,
      z ≫ SimplexCategory.δ (0 : Fin 2) = x ∧ z ≫ SimplexCategory.δ (1 : Fin 2) = y := by
  have hv : ∀ u v : Fin 2, (SimplexCategory.δ (2 : Fin 3)).toOrderHom u =
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom v → u = 1 ∧ v = 0 := by decide
  have ht := fun t => hv _ _ (congrArg (fun f : a ⟶ ⦋2⦌ => f.toOrderHom t) h)
  refine ⟨SimplexCategory.const a ⦋0⦌ 0, ?_, ?_⟩ <;> ext t
  · exact congrArg Fin.val (ht t).1.symm
  · exact congrArg Fin.val (ht t).2.symm

/-- The spine of `⦋m + j⦌` in direction `i`. -/
def spineShape (i : Fin n) (k : Fin n → SimplexCategory) (m j : ℕ) :
    Subfunctor (corepresented.{u} (op ((sliceFunctor i k).obj ⦋m + j⦌))) :=
  gluedShape ((sliceFunctor i k).map (SimplexCategory.subinterval (n := m + j) 0 m (by omega))).op
    ((sliceFunctor i k).map (SimplexCategory.subinterval (n := m + j) m j le_rfl)).op

/-- The first vertex of a multi-index. -/
def zeroVertex (l : Fin n → SimplexCategory) : zeroIndex n ⟶ l :=
  fun j => SimplexCategory.const ⦋0⦌ (l j) 0

/-- The first vertices in the directions after a frozen one. -/
def constancyShape (i : Fin n) (k l : Fin n → SimplexCategory) :
    Subfunctor (corepresented.{u} (op ((freezeFunctor i k).obj l))) :=
  Subfunctor.range (corepresented.map.{u} ((freezeFunctor i k).map (zeroVertex l)).op)

/-- A vertex of the shape of two retraction triangles in direction `i`. -/
noncomputable def completenessVertex (i : Fin n) (k : Fin n → SimplexCategory) :=
  retractionsVertex.{u}
    (((sliceFunctor i (zeroAfter i k)).map (SimplexCategory.δ (0 : Fin 3))).op)
    (((sliceFunctor i (zeroAfter i k)).map (SimplexCategory.δ (1 : Fin 3))).op)
    (((sliceFunctor i (zeroAfter i k)).map (SimplexCategory.δ (2 : Fin 3))).op)
    (((sliceFunctor i (zeroAfter i k)).map (SimplexCategory.σ (0 : Fin 1))).op)
    (((sliceFunctor i (zeroAfter i k)).map (SimplexCategory.δ (1 : Fin 2))).op)

variable {H : NUpleSimplicialSpace.{u} n}

/-- The Segal condition in direction `i` as a lifting property. -/
theorem isSegalSpace_slice_iff_rlp (hH : HasFibrantRestrictions H)
    (hK : ∀ d, SSet.KanComplex (H.obj d)) (i : Fin n) (k : Fin n → SimplexCategory) :
    IsSegalSpace (H.slice i k) ↔ ∀ m j, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (shapeSpace.res (spineShape i k m j).ι H) := by
  have key := fun m j => isHomotopyPullback_iff_rlp_gap (H := H)
    ((sliceFunctor i k).map (SimplexCategory.subinterval (n := m + j) 0 m (by omega))).op
    ((sliceFunctor i k).map (SimplexCategory.subinterval (n := m + j) m j le_rfl)).op
    (g₁ := ((sliceFunctor i k).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).op)
    (g₂ := ((sliceFunctor i k).map (SimplexCategory.const ⦋0⦌ ⦋j⦌ 0)).op)
    (by
      rw [← op_comp, ← op_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 2
      ext t
      change (Fin.last m).val + 0 = 0 + m
      simp)
    (sliceFunctor_meet i k _ _ _ _ (subinterval_meet m j)) hH hK
  exact ⟨fun h m j => (key m j).1 (h.2 m j),
    fun h => ⟨fun m => hK _, fun m j => (key m j).2 (h m j)⟩⟩

/-- Essential constancy after a frozen direction as a lifting property. -/
theorem isEssentiallyConstant_iff_rlp (hH : HasFibrantRestrictions H) (i : Fin n)
    (k : Fin n → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ H) ↔
      ∀ l, (MorphismProperty.monomorphisms SSet.{u}).rlp
        (shapeSpace.res (constancyShape i k l).ι H) := by
  refine forall_congr' fun l => isWeakEquivalence_map_iff_rlp hH
    ((freezeFunctor i k).map (toZero l)).op _ ?_
  rw [← op_comp, ← Functor.map_comp,
    show zeroVertex l ≫ toZero l = 𝟙 _ from funext fun _ => Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id, op_id]

/-- Completeness in direction `i` as a lifting property. -/
theorem isCompleteSegalSpace_slice_iff_rlp (hH : HasFibrantRestrictions H)
    (hK : ∀ d, SSet.KanComplex (H.obj d)) (i : Fin n) (k : Fin n → SimplexCategory)
    (hX : IsSegalSpace (H.slice i (zeroAfter i k))) :
    IsCompleteSegalSpace (H.slice i (zeroAfter i k)) ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp
        (shapeSpace.res (completenessVertex i k) H) := by
  let F := sliceFunctor i (zeroAfter i k)
  have w : ∀ {a₁ a₂ : Fin 3} {b₁ b₂ : Fin 2}
      (_ : SimplexCategory.δ b₁ ≫ SimplexCategory.δ a₁ =
        SimplexCategory.δ b₂ ≫ SimplexCategory.δ a₂),
      (F.map (SimplexCategory.δ a₁)).op ≫ (F.map (SimplexCategory.δ b₁)).op =
        (F.map (SimplexCategory.δ a₂)).op ≫ (F.map (SimplexCategory.δ b₂)).op := fun h => by
    rw [← op_comp, ← op_comp, ← F.map_comp, ← F.map_comp, h]
  have : Fibration (hornZeroMap (H.slice i (zeroAfter i k))) :=
    hH.fibration_gap _ _ (w (by ext t; fin_cases t; rfl))
      (sliceFunctor_meet i _ _ _ _ _ horn_zero_meet)
  have : Fibration (hornTwoMap (H.slice i (zeroAfter i k))) :=
    hH.fibration_gap _ _ (w (by ext t; fin_cases t; rfl))
      (sliceFunctor_meet i _ _ _ _ _ horn_two_meet)
  have : Fibration ((H.slice i (zeroAfter i k)).δ (1 : Fin 2)) :=
    hH.fibration_map (F.map (SimplexCategory.δ (1 : Fin 2))).op
  have hk : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (spineMap (H.slice i (zeroAfter i k))) := by
    have e₁ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) =
        SimplexCategory.δ (2 : Fin 3) := by ext t; fin_cases t <;> rfl
    have e₂ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl =
        SimplexCategory.δ (0 : Fin 3) := by ext t; fin_cases t <;> rfl
    have h := (isSegalSpace_slice_iff_rlp hH hK i _).1 hX 1 1
    have e : spineShape.{u} i (zeroAfter i k) 1 1 = gluedShape
        (F.map (SimplexCategory.δ (2 : Fin 3))).op (F.map (SimplexCategory.δ (0 : Fin 3))).op := by
      rw [← e₁, ← e₂]
      rfl
    rw [e] at h
    exact (rlp_gap_iff _ _ (w (by ext t; fin_cases t; rfl))
      (sliceFunctor_meet i _ _ _ _ _ spine_two_meet)).2 h
  exact (isCompleteSegalSpace_iff_rlp_retractionsBase hX hk).trans
    (rlp_retractionsVertex_iff (H := H) (F.map (SimplexCategory.δ (0 : Fin 3))).op
      (F.map (SimplexCategory.δ (1 : Fin 3))).op (F.map (SimplexCategory.δ (2 : Fin 3))).op
      (F.map (SimplexCategory.σ (0 : Fin 1))).op (F.map (SimplexCategory.δ (1 : Fin 2))).op).symm

/-- **Complete n-fold Segal spaces by lifting.** -/
theorem isCompleteNFoldSegal_iff_rlp (hH : HasFibrantRestrictions H)
    (hK : ∀ d, SSet.KanComplex (H.obj d)) :
    IsCompleteNFoldSegal H ↔
      (∀ i k m j, (MorphismProperty.monomorphisms SSet.{u}).rlp
        (shapeSpace.res (spineShape i k m j).ι H)) ∧
      (∀ i k l, (MorphismProperty.monomorphisms SSet.{u}).rlp
        (shapeSpace.res (constancyShape i k l).ι H)) ∧
      ∀ i k, (MorphismProperty.monomorphisms SSet.{u}).rlp
        (shapeSpace.res (completenessVertex i k) H) := by
  constructor
  · rintro ⟨⟨hs, hc⟩, -, hcss⟩
    exact ⟨fun i k => (isSegalSpace_slice_iff_rlp hH hK i k).1 (hs i k),
      fun i k => (isEssentiallyConstant_iff_rlp hH i k).1 (hc i k),
      fun i k => (isCompleteSegalSpace_slice_iff_rlp hH hK i k (hs i _)).1 (hcss i k)⟩
  · rintro ⟨hs, hc, hcss⟩
    have hs' := fun i k => (isSegalSpace_slice_iff_rlp hH hK i k).2 (hs i k)
    exact ⟨⟨hs', fun i k => (isEssentiallyConstant_iff_rlp hH i k).2 (hc i k)⟩,
      fun k => hK _,
      fun i k => (isCompleteSegalSpace_slice_iff_rlp hH hK i k (hs' i _)).2 (hcss i k)⟩

end HigherFusion
