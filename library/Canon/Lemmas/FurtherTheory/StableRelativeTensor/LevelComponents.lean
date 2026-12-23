import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The first vertex of a family in a left-tensored infinity-category

Over `[n]` a family of a left-tensored infinity-category has `n` scalars and a marked entry, and
the functor of the first vertex sends it to the entry acted on by all scalars.  If the action
preserves small colimits separately in each variable, this functor sends a diagram of families
that varies in one entry only, and there by a colimit-preserving functor, to a colimit-preserving
functor, by induction on `n`.

## Main results

* `FurtherTheory.StableRelativeTensor.isEssentiallyConstant_firstVertex`
* `FurtherTheory.StableRelativeTensor.preservesSmallColimits_firstVertex`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  FoundationalLemmas.MonoidalTensor

namespace FurtherTheory.StableRelativeTensor

open InfinityCat

/-- A map is essentially constant if it is naturally equivalent to a constant map. -/
def IsEssentiallyConstant {K X : SSet.{u}} (f : K ⟶ X) : Prop :=
  ∃ a : X _⦋0⦌, AreNaturallyEquivalent f (SSet.const a)

/-- The edge from `[n]` to `[0]` of the inclusion of the vertex `i`. -/
noncomputable abbrev vertexEdge (n : ℕ) (i : Fin (n + 1)) :
    Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n⦌) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) :=
  NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)

/-- The edge from `[n]` to `[1]` of the cell `i`. -/
noncomputable abbrev cellEdgeAt (n : ℕ) (i : Fin n) :
    Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n⦌) (NDelta.corolla 1) :=
  NDelta.cellEdge (fun _ : Fin 1 => ⦋n⦌) fun _ => i

variable {K X Y Z : SSet.{u}}

/-- A constant map is essentially constant. -/
theorem isEssentiallyConstant_const (a : X _⦋0⦌) :
    IsEssentiallyConstant (SSet.const a : K ⟶ X) :=
  ⟨a, areNaturallyEquivalent_refl _⟩

/-- Being essentially constant is invariant under natural equivalence. -/
theorem IsEssentiallyConstant.congr [Quasicategory X] {f g : K ⟶ X}
    (h : AreNaturallyEquivalent f g) (hg : IsEssentiallyConstant g) : IsEssentiallyConstant f :=
  let ⟨a, ha⟩ := hg
  ⟨a, h.trans ha⟩

/-- A pair of constants followed by a map is constant. -/
theorem lift_const_comp (a : X _⦋0⦌) (b : Y _⦋0⦌) (H : X ⊗ Y ⟶ Z) :
    lift (SSet.const a : K ⟶ X) (SSet.const b : K ⟶ Y) ≫ H = SSet.const (H.app _ (a, b)) := by
  have h : lift (SSet.const a : K ⟶ X) (SSet.const b : K ⟶ Y) =
      SSet.const ((a, b) : (X ⊗ Y) _⦋0⦌) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp <;> rfl
  exact (congrArg (fun φ => φ ≫ H) h).trans (const_comp _ H)

/-- Two essentially constant maps give an essentially constant map of two variables. -/
theorem IsEssentiallyConstant.lift_comp {f : K ⟶ X} {g : K ⟶ Y}
    (hf : IsEssentiallyConstant f) (hg : IsEssentiallyConstant g) (H : X ⊗ Y ⟶ Z) :
    IsEssentiallyConstant (lift f g ≫ H) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨H.app _ (a, b), ?_⟩
  rw [← lift_const_comp a b H]
  exact (InfinityCat.Operators.areNaturallyEquivalent_lift ha hb).comp_right H

/-- A functor of two variables preserving colimits in each sends a colimit-preserving functor and
an essentially constant one to a colimit-preserving one. -/
theorem preservesSmallColimits_lift_comp_left [Quasicategory Z] {f : K ⟶ X} {g : K ⟶ Y}
    {H : X ⊗ Y ⟶ Z} (hH : PreservesColimitsInEachVariable.{w} H)
    (hf : SSet.PreservesSmallColimits.{w} f) (hg : IsEssentiallyConstant g) :
    SSet.PreservesSmallColimits.{w} (lift f g ≫ H) := by
  obtain ⟨b, hb⟩ := hg
  rw [FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    ((InfinityCat.Operators.areNaturallyEquivalent_lift (areNaturallyEquivalent_refl f)
      hb).comp_right H)]
  have e : lift f (SSet.const b) ≫ H = f ≫ lift (𝟙 X) (SSet.const b) ≫ H := by
    rw [← Category.assoc f, comp_lift, Category.comp_id, comp_const]
  rw [e]
  exact PresentableObj.preservesSmallColimits_comp hf (hH.1 b)

/-- A functor of two variables preserving colimits in each sends an essentially constant functor
and a colimit-preserving one to a colimit-preserving one. -/
theorem preservesSmallColimits_lift_comp_right [Quasicategory Z] {f : K ⟶ X} {g : K ⟶ Y}
    {H : X ⊗ Y ⟶ Z} (hH : PreservesColimitsInEachVariable.{w} H)
    (hf : IsEssentiallyConstant f) (hg : SSet.PreservesSmallColimits.{w} g) :
    SSet.PreservesSmallColimits.{w} (lift f g ≫ H) := by
  obtain ⟨a, ha⟩ := hf
  rw [FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    ((InfinityCat.Operators.areNaturallyEquivalent_lift ha
      (areNaturallyEquivalent_refl g)).comp_right H)]
  have e : lift (SSet.const a) g ≫ H = g ≫ lift (SSet.const a) (𝟙 Y) ≫ H := by
    rw [← Category.assoc g, comp_lift, Category.comp_id, comp_const]
  rw [e]
  exact PresentableObj.preservesSmallColimits_comp hg (hH.2 a)

variable {A N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {l : N ⟶ A}

/-- The scalars of a family in a tensored infinity-category. -/
noncomputable abbrev scalarsMap (p : A ⟶ NDelta.{u} 1) (l : N ⟶ A) (n : ℕ) :
    (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
      fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :=
  fibreMap l rfl _

section Step

variable (hp : IsCoCartesianFibration p) (hl : IsCoCartesianFibration (l ≫ p))
  (hlc : ∀ e : N _⦋1⦌, IsCoCartesianEdge (l ≫ p) e → IsCoCartesianEdge p (l.app _ e))

include hp hl hlc in
/-- The first vertex of a family over `[n + 1]` is its first scalar acting on its second vertex,
which is the first vertex of the family with the first scalar forgotten, whose entries are the
other entries. -/
theorem exists_split {T : (deltaUnderlying 1 p : SSet.{u}) ⊗
      (tensoredUnderlying p l : SSet.{u}) ⟶ (tensoredUnderlying p l : SSet.{u})}
    (hT : IsActionFunctor p l T) (n : ℕ) (j : K ⟶ fibre (l ≫ p) (NDelta.pt fun _ => ⦋n + 1⦌))
    {D : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) : SSet.{u}) ⟶ tensoredUnderlying p l}
    (hD : IsAssociatedFunctor (l ≫ p) (vertexEdge (n + 1) 0) D)
    {c : Fin (n + 1) → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) : SSet.{u}) ⟶
      deltaUnderlying 1 p)}
    (hc : ∀ i, IsAssociatedFunctor p (cellEdgeAt (n + 1) i) (c i))
    {F : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) : SSet.{u}) ⟶ tensoredUnderlying p l}
    (hF : IsAssociatedFunctor (l ≫ p) (vertexEdge (n + 1) (Fin.last (n + 1))) F) :
    ∃ (j' : K ⟶ fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
      (D' F' : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
        tensoredUnderlying p l)
      (c' : Fin n → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
        deltaUnderlying 1 p)),
      IsAssociatedFunctor (l ≫ p) (vertexEdge n 0) D' ∧
      (∀ i, IsAssociatedFunctor p (cellEdgeAt n i) (c' i)) ∧
      IsAssociatedFunctor (l ≫ p) (vertexEdge n (Fin.last n)) F' ∧
      (∀ i, AreNaturallyEquivalent (j' ≫ scalarsMap p l n ≫ c' i)
        (j ≫ scalarsMap p l (n + 1) ≫ c i.succ)) ∧
      AreNaturallyEquivalent (j' ≫ F') (j ≫ F) ∧
      AreNaturallyEquivalent (j ≫ D)
        (lift (j ≫ scalarsMap p l (n + 1) ≫ c 0) (j' ≫ D') ≫ T) := by
  have := hp.1
  have := hl.1
  obtain ⟨F₁, D₁, hF₁, hD₁, hT⟩ := hT
  let d : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ 0
  let α : ⦋1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.mkOfSucc 0
  obtain ⟨Fd, hFd⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hl
    (NDelta.edgeOf.{u} d)
  obtain ⟨Cd, hCd⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (NDelta.edgeOf.{u} d)
  obtain ⟨Fα, hFα⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hl
    (NDelta.edgeOf.{u} α)
  obtain ⟨D', hD'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hl
    (vertexEdge.{u} n 0)
  obtain ⟨F', hF'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hl
    (vertexEdge.{u} n (Fin.last n))
  obtain ⟨V, hV⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hl
    (vertexEdge.{u} (n + 1) 1)
  choose c' hc' using fun i : Fin n =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (cellEdgeAt.{u} n i)
  refine ⟨j ≫ Fd, D', F', c', hD', hc', hF', fun i => ?_, ?_, ?_⟩
  · have h₁ := IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hp l rfl hlc hFd hCd
    have h₂ : AreNaturallyEquivalent (Cd ≫ c' i) (c i.succ) :=
      areNaturallyEquivalent_edgeOf_comp hp (ψ := SimplexCategory.mkOfSucc i) hCd (hc' i)
        (χ := SimplexCategory.mkOfSucc i.succ) (by ext x : 3; fin_cases x <;> rfl) (hc i.succ)
    have h₃ := (((@AreNaturallyEquivalent.symm _ _ (InfinityCat.quasicategory_fibre p _) _ _
      h₁).comp_right (c' i)).trans
      ((congrArg (fun φ => AreNaturallyEquivalent φ _) (Category.assoc _ _ _)).mpr
        (h₂.comp_left (scalarsMap p l (n + 1))))).comp_left j
    exact (congrArg (fun φ => AreNaturallyEquivalent φ _) ((congrArg (j ≫ ·)
      (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)).mp h₃
  · have h := areNaturallyEquivalent_edgeOf_comp hl (ψ := SimplexCategory.const ⦋0⦌ ⦋n⦌
      (Fin.last n))
      hFd hF' (χ := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))
      (by ext x : 3; rfl) hF
    simpa only [Category.assoc] using h.comp_left j
  · have e₁ : AreNaturallyEquivalent (Fα ≫ D₁) D :=
      areNaturallyEquivalent_edgeOf_comp hl (ψ := SimplexCategory.δ 1) hFα hD₁
        (χ := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) (by ext x : 3; fin_cases x; rfl) hD
    have e₂ : AreNaturallyEquivalent (Fα ≫ F₁) V :=
      areNaturallyEquivalent_edgeOf_comp hl (ψ := SimplexCategory.δ 0) hFα hF₁
        (χ := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 1) (by ext x : 3; fin_cases x; rfl) hV
    have e₃ : AreNaturallyEquivalent (Fd ≫ D') V :=
      areNaturallyEquivalent_edgeOf_comp hl (ψ := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) hFd hD'
        (χ := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 1) (by ext x : 3; fin_cases x; rfl) hV
    have e₄ := IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hp l rfl hlc
      (f := NDelta.edgeOf.{u} α) hFα (G' := c 0) (hc 0)
    have e₆ : AreNaturallyEquivalent (Fα ≫ lift (scalarsMap p l 1) F₁ ≫ T)
        (lift (scalarsMap p l (n + 1) ≫ c 0) (Fd ≫ D') ≫ T) := by
      refine (congrArg (fun φ => AreNaturallyEquivalent φ _) ?_).mpr
        ((InfinityCat.Operators.areNaturallyEquivalent_lift
          (@AreNaturallyEquivalent.symm _ _ (InfinityCat.quasicategory_fibre p _) _ _ e₄)
          (e₂.trans e₃.symm)).comp_right T)
      exact (Category.assoc _ _ _).symm.trans (congrArg (fun φ => φ ≫ T) (comp_lift _ _ _))
    have e₅ := e₁.symm.trans ((hT.comp_left Fα).trans e₆)
    refine (congrArg (AreNaturallyEquivalent (j ≫ D)) ?_).mp (e₅.comp_left j)
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun φ => φ ≫ T)
      ((comp_lift _ _ _).trans (congrArg (fun φ => lift _ φ) (Category.assoc _ _ _).symm)))

variable {T : (deltaUnderlying 1 p : SSet.{u}) ⊗
    (tensoredUnderlying p l : SSet.{u}) ⟶ (tensoredUnderlying p l : SSet.{u})}

include hp hl hlc in
/-- Families all whose entries are essentially constant have essentially constant first
vertices. -/
theorem isEssentiallyConstant_firstVertex (hT : IsActionFunctor p l T) :
    ∀ (n : ℕ) {K : SSet.{u}} (j : K ⟶ fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
      {D : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p l}
      (_ : IsAssociatedFunctor (l ≫ p) (vertexEdge n 0) D)
      {c : Fin n → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
        deltaUnderlying 1 p)}
      (_ : ∀ i, IsAssociatedFunctor p (cellEdgeAt n i) (c i))
      {F : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p l}
      (_ : IsAssociatedFunctor (l ≫ p) (vertexEdge n (Fin.last n)) F),
      (∀ i, IsEssentiallyConstant (j ≫ scalarsMap p l n ≫ c i)) →
        IsEssentiallyConstant (j ≫ F) → IsEssentiallyConstant (j ≫ D) := by
  have := hl.1
  have := hp.1
  intro n
  induction n with
  | zero =>
    intro K j D hD c _ F hF _ hy
    exact hy.congr ((IsAssociatedFunctor.areNaturallyEquivalent hl rfl hD hF).comp_left j)
  | succ n ih =>
    intro K j D hD c hc F hF ha hy
    obtain ⟨j', D', F', c', hD', hc', hF', hs, hm, he⟩ := exists_split hp hl hlc hT n j hD hc hF
    exact ((ha 0).lift_comp
      (ih j' hD' hc' hF' (fun i => (ha i.succ).congr (hs i)) (hy.congr hm)) T).congr he

include hp hl hlc in
/-- If the action preserves colimits in each variable, families that vary in one entry only, by
a colimit-preserving functor, have colimit-preserving first vertices. -/
theorem preservesSmallColimits_firstVertex (hT : IsActionFunctor p l T)
    (hTc : PreservesColimitsInEachVariable.{w} T) :
    ∀ (n : ℕ) {K : SSet.{u}} (j : K ⟶ fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
      {D : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p l}
      (_ : IsAssociatedFunctor (l ≫ p) (vertexEdge n 0) D)
      {c : Fin n → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
        deltaUnderlying 1 p)}
      (_ : ∀ i, IsAssociatedFunctor p (cellEdgeAt n i) (c i))
      {F : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p l}
      (_ : IsAssociatedFunctor (l ≫ p) (vertexEdge n (Fin.last n)) F),
      ((∃ i, SSet.PreservesSmallColimits.{w} (j ≫ scalarsMap p l n ≫ c i) ∧
            (∀ k, k ≠ i → IsEssentiallyConstant (j ≫ scalarsMap p l n ≫ c k)) ∧
              IsEssentiallyConstant (j ≫ F)) ∨
          ((∀ k, IsEssentiallyConstant (j ≫ scalarsMap p l n ≫ c k)) ∧
            SSet.PreservesSmallColimits.{w} (j ≫ F))) →
        SSet.PreservesSmallColimits.{w} (j ≫ D) := by
  have := hl.1
  have := hp.1
  intro n
  induction n with
  | zero =>
    intro K j D hD c _ F hF h
    obtain ⟨i, -⟩ | ⟨-, hy⟩ := h
    · exact i.elim0
    · exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
        ((IsAssociatedFunctor.areNaturallyEquivalent hl rfl hD hF).comp_left j)).2 hy
  | succ n ih =>
    intro K j D hD c hc F hF h
    obtain ⟨j', D', F', c', hD', hc', hF', hs, hm, he⟩ := exists_split hp hl hlc hT n j hD hc hF
    have hP : ∀ {X : SSet.{u}} [Quasicategory X] {f g : K ⟶ X}, AreNaturallyEquivalent f g →
        SSet.PreservesSmallColimits.{w} g → SSet.PreservesSmallColimits.{w} f := fun e hg =>
      (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e).2 hg
    refine hP he ?_
    obtain ⟨i, hi, hk, hy⟩ | ⟨hk, hy⟩ := h
    · induction i using Fin.cases with
      | zero =>
        exact preservesSmallColimits_lift_comp_left hTc hi
          (isEssentiallyConstant_firstVertex hp hl hlc hT n j' hD' hc' hF'
            (fun k => (hk k.succ (Fin.succ_ne_zero k)).congr (hs k)) (hy.congr hm))
      | succ i =>
        exact preservesSmallColimits_lift_comp_right hTc (hk 0 (Fin.succ_ne_zero i).symm)
          (ih j' hD' hc' hF' (Or.inl ⟨i, hP (hs i) hi,
            fun k hne => (hk k.succ fun e => hne (Fin.succ_injective _ e)).congr (hs k),
            hy.congr hm⟩))
    · exact preservesSmallColimits_lift_comp_right hTc (hk 0)
        (ih j' hD' hc' hF' (Or.inr ⟨fun k => (hk k.succ).congr (hs k), hP hm hy⟩))

end Step

end FurtherTheory.StableRelativeTensor
