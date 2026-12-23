import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalSpace
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.WeakEquivalence
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Mathlib.Logic.Function.CompTypeclasses

/-!
# Segal spaces and completeness under levelwise weak homotopy equivalences

* `isSegalSpace_iff_of_levelwise`: a levelwise weak homotopy equivalence between simplicial spaces
  with Kan levels preserves and reflects the Segal condition.
* `isCompleteSegalSpace_iff_of_levelwise`: a levelwise weak homotopy equivalence between simplicial
  spaces with Kan levels preserves and reflects completeness.
* `isNFoldSegal_iff_of_levelwise`: a levelwise weak homotopy equivalence between diagrams of Kan
  complexes preserves and reflects the n-fold Segal condition.
* `isCompleteNFoldSegal_iff_of_levelwise`: a levelwise weak homotopy equivalence between diagrams
  of Kan complexes preserves and reflects completeness.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- Maps with the same homotopy class induce the same function on path components. -/
theorem mapπ₀_eq_of_homotopyClass_mk_eq {A B : SSet.{u}} {f g : A ⟶ B}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) : SSet.mapπ₀ f = SSet.mapπ₀ g := by
  have e := eq_of_homotopyClass_mk_eq_discrete
    (HomotopyClass.mk_comp_congr_left h (discreteHomEquiv.symm (id : SSet.π₀ B → SSet.π₀ B)))
  have e' := congrArg discreteHomEquiv e
  rw [discreteHomEquiv_comp, discreteHomEquiv_comp, Equiv.apply_symm_apply] at e'
  simpa using e'

section SimplicialSpaces

variable {Z Z' : SimplicialObject SSet.{u}}

/-- A levelwise weak homotopy equivalence between simplicial spaces with Kan levels preserves
and reflects the Segal condition. -/
theorem isSegalSpace_iff_of_levelwise (φ : Z ⟶ Z') (kZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌))
    (kZ' : ∀ m : ℕ, SSet.KanComplex (Z' _⦋m⦌))
    (hφ : ∀ m : ℕ, IsWeakEquivalence (φ.app (op ⦋m⦌))) :
    IsSegalSpace Z ↔ IsSegalSpace Z' := by
  have sq : ∀ m n : ℕ, IsHomotopyPullback
      (Z.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      (Z.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) ↔ IsHomotopyPullback
      (Z'.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      (Z'.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      (Z'.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (Z'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := fun m n => by
    have e : (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) ≫
        SimplexCategory.subinterval (n := m + n) 0 m (by omega) =
          SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫
            SimplexCategory.subinterval (n := m + n) m n le_rfl := by
      rw [SimplexCategory.const_comp, SimplexCategory.const_comp]
      congr 1
      ext
      simp [SimplexCategory.subinterval]
      exact (Nat.zero_add m).symm
    refine isHomotopyPullback_iff_of_isWeakEquivalence (hφ (m + n)) (hφ m) (hφ n) (hφ 0)
      (φ.naturality _) (φ.naturality _) (φ.naturality _) (φ.naturality _) ?_ ?_
    all_goals rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, e]
  exact ⟨fun h => ⟨kZ', fun m n => (sq m n).1 (h.2 m n)⟩,
    fun h => ⟨kZ, fun m n => (sq m n).2 (h.2 m n)⟩⟩

/-- A levelwise weak homotopy equivalence between simplicial spaces with Kan levels induces weak
homotopy equivalences of the spaces of arrows. -/
theorem isWeakEquivalence_mapSpace_map_of_levelwise (φ : Z ⟶ Z')
    (kZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) (kZ' : ∀ m : ℕ, SSet.KanComplex (Z' _⦋m⦌))
    (hφ : ∀ m : ℕ, IsWeakEquivalence (φ.app (op ⦋m⦌))) (x y : (Z _⦋0⦌) _⦋0⦌) :
    IsWeakEquivalence (mapSpace.map φ x y) := by
  have := kZ 0
  have := kZ 1
  have := kZ' 0
  have := kZ' 1
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z' _⦋0⦌) (Z' _⦋0⦌)
  have := kanComplex_stdSimplex_zero.{u}
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hφ 1) (isWeakEquivalence_id _)
    (isWeakEquivalence_tensorHom (hφ 0) (hφ 0)) _ _

/-- Two maps into the space of invertible arrows that are homotopic as maps into the space of
arrows are homotopic as maps into the space of invertible arrows. -/
theorem homotopyClass_mk_lift_invSpace_eq (kZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) {S : SSet.{u}}
    {f g : S ⟶ Z _⦋1⦌} (h : HomotopyClass.mk f = HomotopyClass.mk g)
    (hf : SSet.Subcomplex.range f ≤ invSpace Z) (hg : SSet.Subcomplex.range g ≤ invSpace Z) :
    HomotopyClass.mk (SSet.Subcomplex.lift f hf) =
      HomotopyClass.mk (SSet.Subcomplex.lift g hg) := by
  suffices H : (SSet.Subcomplex.range f ≤ invSpace Z ↔ SSet.Subcomplex.range g ≤ invSpace Z) ∧
      ∀ (hf : SSet.Subcomplex.range f ≤ invSpace Z) (hg : SSet.Subcomplex.range g ≤ invSpace Z),
        HomotopyClass.mk (SSet.Subcomplex.lift f hf) =
          HomotopyClass.mk (SSet.Subcomplex.lift g hg) from H.2 hf hg
  rw [HomotopyClass.mk_eq_mk_iff] at h
  clear hf hg
  induction h with
  | rel a b hab =>
    obtain ⟨H⟩ := hab
    have hv : ∀ s : S _⦋0⦌,
        IsInvertible Z (a.app (op ⦋0⦌) s) ↔ IsInvertible Z (b.app (op ⦋0⦌) s) := fun s => by
      refine isInvertible_congr_of_π₀_mk_eq kZ ?_
      exact congrFun (mapπ₀_eq_of_homotopyClass_mk_eq (HomotopyClass.mk_eq_of_homotopy H))
        (SSet.π₀.mk s)
    have hlift : ∀ {c : S ⟶ Z _⦋1⦌}, SSet.Subcomplex.range c ≤ invSpace Z →
        ∀ s : S _⦋0⦌, IsInvertible Z (c.app (op ⦋0⦌) s) := fun hc s =>
      isInvertible_of_mem_invSpace (hc _ ⟨s, rfl⟩)
    refine ⟨⟨fun ha => range_le_invSpace _ fun s => (hv s).1 (hlift ha s),
      fun hb => range_le_invSpace _ fun s => (hv s).2 (hlift hb s)⟩, fun ha hb => ?_⟩
    have hH : SSet.Subcomplex.range H.h ≤ invSpace Z := by
      refine range_le_invSpace _ fun t => ?_
      have hend : t = (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) t.1 ∨
          t = (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) t.1 := by
        obtain ⟨v, hv'⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t.2
        fin_cases v
        · exact Or.inl (Prod.ext rfl (hv'.symm.trans
            (const_app_vertex (K := S) (SSet.stdSimplex.obj₀Equiv.symm 0) t.1).symm))
        · exact Or.inr (Prod.ext rfl (hv'.symm.trans
            (const_app_vertex (K := S) (SSet.stdSimplex.obj₀Equiv.symm 1) t.1).symm))
      rcases hend with ht | ht <;> rw [ht, ← CategoryTheory.NatTrans.comp_app_apply]
      · rw [H.h₀]
        exact hlift ha t.1
      · rw [H.h₁]
        exact hlift hb t.1
    refine HomotopyClass.mk_eq_of_homotopy
      { h := SSet.Subcomplex.lift H.h hH
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }
    · rw [← cancel_mono (invSpace Z).ι, Category.assoc, SSet.Subcomplex.lift_ι, H.h₀]
      exact (SSet.Subcomplex.lift_ι a ha).symm
    · rw [← cancel_mono (invSpace Z).ι, Category.assoc, SSet.Subcomplex.lift_ι, H.h₁]
      exact (SSet.Subcomplex.lift_ι b hb).symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  | refl a => exact ⟨Iff.rfl, fun _ _ => rfl⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun hb ha => (ih.2 ha hb).symm⟩
  | trans a b c _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun ha hc => (ih₁.2 ha (ih₁.1.1 ha)).trans (ih₂.2 _ hc)⟩

/-- A levelwise weak homotopy equivalence of Segal spaces restricts to a weak homotopy
equivalence of the spaces of invertible arrows. -/
theorem exists_isWeakEquivalence_invSpace (φ : Z ⟶ Z') (hZ : IsSegalSpace Z)
    (hZ' : IsSegalSpace Z') (hφ : ∀ m : ℕ, IsWeakEquivalence (φ.app (op ⦋m⦌))) :
    ∃ ψ : (invSpace Z : SSet.{u}) ⟶ (invSpace Z' : SSet.{u}),
      ψ ≫ (invSpace Z').ι = (invSpace Z).ι ≫ φ.app (op ⦋1⦌) ∧ IsWeakEquivalence ψ := by
  have := hZ.1 1
  have := hZ'.1 1
  obtain ⟨g, hφg, hgφ⟩ := (hφ 1).exists_homotopyInverse
  have hiff := isInvertible_map_iff_of_isSegalSpace hZ hZ' φ
    (isWeakEquivalence_mapSpace_map_of_levelwise φ hZ.1 hZ'.1 hφ)
  have hlφ : SSet.Subcomplex.range ((invSpace Z).ι ≫ φ.app (op ⦋1⦌)) ≤ invSpace Z' :=
    range_le_invSpace _ fun t => (hiff _).2 (isInvertible_of_mem_invSpace t.2)
  have hlg : SSet.Subcomplex.range ((invSpace Z').ι ≫ g) ≤ invSpace Z :=
    range_le_invSpace _ fun t => by
      refine (hiff _).1 ((isInvertible_congr_of_π₀_mk_eq hZ'.1 ?_).2
        (isInvertible_of_mem_invSpace t.2))
      exact congrFun (mapπ₀_eq_of_homotopyClass_mk_eq hgφ) (SSet.π₀.mk t.1)
  refine ⟨SSet.Subcomplex.lift _ hlφ, SSet.Subcomplex.lift_ι _ _,
    isWeakEquivalence_of_homotopyInverse _ (SSet.Subcomplex.lift _ hlg) ?_ ?_⟩
  · have h := HomotopyClass.mk_comp_congr_right (invSpace Z).ι hφg
    rw [← Category.assoc, Category.comp_id] at h
    have hr : SSet.Subcomplex.range (((invSpace Z).ι ≫ φ.app (op ⦋1⦌)) ≫ g) ≤ invSpace Z := by
      rw [← SSet.Subcomplex.lift_ι _ hlφ, Category.assoc]
      exact (Subfunctor.range_comp_le _ _).trans hlg
    have hι : SSet.Subcomplex.range (invSpace Z).ι ≤ invSpace Z := (Subfunctor.range_ι _).le
    refine Eq.trans (congrArg HomotopyClass.mk ?_)
      ((homotopyClass_mk_lift_invSpace_eq hZ.1 h hr hι).trans (congrArg HomotopyClass.mk ?_))
    · rw [← cancel_mono (invSpace Z).ι, Category.assoc, SSet.Subcomplex.lift_ι,
        SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc, Category.assoc]
    · rw [← cancel_mono (invSpace Z).ι, SSet.Subcomplex.lift_ι, Category.id_comp]
  · have h := HomotopyClass.mk_comp_congr_right (invSpace Z').ι hgφ
    rw [← Category.assoc, Category.comp_id] at h
    have hr : SSet.Subcomplex.range (((invSpace Z').ι ≫ g) ≫ φ.app (op ⦋1⦌)) ≤
        invSpace Z' := by
      rw [← SSet.Subcomplex.lift_ι _ hlg, Category.assoc]
      exact (Subfunctor.range_comp_le _ _).trans hlφ
    have hι : SSet.Subcomplex.range (invSpace Z').ι ≤ invSpace Z' := (Subfunctor.range_ι _).le
    refine Eq.trans (congrArg HomotopyClass.mk ?_)
      ((homotopyClass_mk_lift_invSpace_eq hZ'.1 h hr hι).trans (congrArg HomotopyClass.mk ?_))
    · rw [← cancel_mono (invSpace Z').ι, Category.assoc, SSet.Subcomplex.lift_ι,
        SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc, Category.assoc]
    · rw [← cancel_mono (invSpace Z').ι, SSet.Subcomplex.lift_ι, Category.id_comp]

/-- A levelwise weak homotopy equivalence between simplicial spaces with Kan levels preserves
and reflects completeness. -/
theorem isCompleteSegalSpace_iff_of_levelwise (φ : Z ⟶ Z')
    (kZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) (kZ' : ∀ m : ℕ, SSet.KanComplex (Z' _⦋m⦌))
    (hφ : ∀ m : ℕ, IsWeakEquivalence (φ.app (op ⦋m⦌))) :
    IsCompleteSegalSpace Z ↔ IsCompleteSegalSpace Z' := by
  have hS := isSegalSpace_iff_of_levelwise φ kZ kZ' hφ
  have key : IsSegalSpace Z → IsSegalSpace Z' →
      (IsWeakEquivalence (toInvSpace Z) ↔ IsWeakEquivalence (toInvSpace Z')) := fun hZ hZ' => by
    obtain ⟨ψ, hψι, hψ⟩ := exists_isWeakEquivalence_invSpace φ hZ hZ' hφ
    have e : toInvSpace Z ≫ ψ = φ.app (op ⦋0⦌) ≫ toInvSpace Z' := by
      rw [← cancel_mono (invSpace Z').ι, Category.assoc, hψι, ← Category.assoc, toInvSpace_ι,
        Category.assoc, toInvSpace_ι]
      exact φ.naturality (SimplexCategory.σ 0).op
    exact ⟨fun h => IsWeakEquivalence.of_comp_left (hφ 0) (e ▸ h.comp hψ),
      fun h => IsWeakEquivalence.of_comp_right hψ (e.symm ▸ (hφ 0).comp h)⟩
  exact ⟨fun h => ⟨hS.1 h.1, (key h.1 (hS.1 h.1)).1 h.2⟩,
    fun h => ⟨hS.2 h.1, (key (hS.2 h.1) h.1).2 h.2⟩⟩

end SimplicialSpaces

section Uple

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}

/-- A levelwise weak homotopy equivalence between diagrams of Kan complexes preserves and
reflects the Segal condition in every direction. -/
theorem isNUpleSegal_iff_of_levelwise (f : X ⟶ Y) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    IsNUpleSegal X ↔ IsNUpleSegal Y := by
  have h := fun (i : Fin n) (k : Fin n → SimplexCategory) =>
    isSegalSpace_iff_of_levelwise (Functor.whiskerLeft (sliceFunctor i k).op f)
      (fun _ => kX _) (fun _ => kY _) fun _ => hf _
  exact ⟨fun hX i k => (h i k).1 (hX i k), fun hY i k => (h i k).2 (hY i k)⟩

/-- A levelwise weak homotopy equivalence preserves and reflects essential constancy. -/
theorem isEssentiallyConstant_iff_of_levelwise (f : X ⟶ Y)
    (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    IsEssentiallyConstant X ↔ IsEssentiallyConstant Y := by
  refine ⟨fun h k => ?_, fun h =>
    isEssentiallyConstant_of_forall_isWeakEquivalence (fun K => f.app K) hf
      (fun l => f.naturality _) h⟩
  refine IsWeakEquivalence.of_comp_left (hf (op (zeroIndex n))) ?_
  rw [← f.naturality]
  exact (h k).comp (hf _)

/-- A levelwise weak homotopy equivalence between diagrams of Kan complexes preserves and
reflects the n-fold Segal condition. -/
theorem isNFoldSegal_iff_of_levelwise (f : X ⟶ Y) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    IsNFoldSegal X ↔ IsNFoldSegal Y := by
  have hc := fun (i : Fin n) (k : Fin n → SimplexCategory) =>
    isEssentiallyConstant_iff_of_levelwise (Functor.whiskerLeft (freezeFunctor i k).op f)
      fun _ => hf _
  exact and_congr (isNUpleSegal_iff_of_levelwise f kX kY hf)
    (forall_congr' fun i => forall_congr' fun k => hc i k)

/-- A levelwise weak homotopy equivalence between diagrams of Kan complexes preserves and
reflects completeness. -/
theorem isCompleteNFoldSegal_iff_of_levelwise (f : X ⟶ Y) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    IsCompleteNFoldSegal X ↔ IsCompleteNFoldSegal Y := by
  have hc := fun (i : Fin n) (k : Fin n → SimplexCategory) =>
    isCompleteSegalSpace_iff_of_levelwise
      (Functor.whiskerLeft (sliceFunctor i (zeroAfter i k)).op f) (fun _ => kX _) (fun _ => kY _)
      fun _ => hf _
  exact and_congr (isNFoldSegal_iff_of_levelwise f kX kY hf)
    (and_congr (iff_of_true (fun _ => kX _) fun _ => kY _)
      (forall_congr' fun i => forall_congr' fun k => hc i k))

end Uple

end HigherCat

end FurtherTheory.FusionLoops
