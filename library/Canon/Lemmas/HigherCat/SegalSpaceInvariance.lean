import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.ToInvSpace

/-!
# Invariance of Segal spaces under levelwise weak equivalences

A map of simplicial spaces with Kan levels that is a weak homotopy equivalence in every level
preserves and reflects the Segal condition, invertibility of arrows and completeness. The same
follows for complete n-fold Segal spaces.

## Main results

* `HigherCat.isCompleteSegalSpace_iff_of_isWeakEquivalence`
* `HigherCat.isCompleteNFoldSegal_iff_of_isWeakEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {X Y : SimplicialObject SSet.{u}} (φ : X ⟶ Y)
  (hφ : ∀ m : ℕ, IsWeakEquivalence (φ.app (op ⦋m⦌)))
  (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) (hY : ∀ m : ℕ, SSet.KanComplex (Y _⦋m⦌))

include hφ in
/-- The Segal condition is invariant under levelwise weak equivalences between simplicial spaces
with Kan levels. -/
theorem isSegalSpace_iff_of_isWeakEquivalence (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    (hY : ∀ m : ℕ, SSet.KanComplex (Y _⦋m⦌)) : IsSegalSpace X ↔ IsSegalSpace Y := by
  have sq : ∀ m n : ℕ, ∀ {Z : SimplicialObject SSet.{u}},
      Z.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op ≫
          Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
        Z.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op ≫
          Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op := fun m n Z => by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    refine congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋m + n⦌ => Z.map t.op) ?_
    ext i
    simp [SimplexCategory.subinterval]
    exact (Nat.zero_add m).symm
  refine and_congr (iff_of_true hX hY) (forall_congr' fun m => forall_congr' fun n => ?_)
  exact isHomotopyPullback_iff_of_isWeakEquivalence (hφ (m + n)) (hφ m) (hφ n) (hφ 0)
    (φ.naturality _) (φ.naturality _) (φ.naturality _) (φ.naturality _) (sq m n) (sq m n)

include hφ hX hY in
/-- The induced map on spaces of arrows is a weak equivalence. -/
theorem isWeakEquivalence_mapSpace_map (x y : (X _⦋0⦌) _⦋0⦌) :
    IsWeakEquivalence (mapSpace.map φ x y) := by
  have := hX 0
  have := hX 1
  have := hY 0
  have := hY 1
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌)
  have := kanComplex_stdSimplex_zero.{u}
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hφ 1) (isWeakEquivalence_id _)
    (isWeakEquivalence_tensorHom_of_kanComplex (hφ 0) (hφ 0)) _ _

include hφ hX hY in
/-- The induced map on spaces of composition witnesses is a weak equivalence. -/
theorem isWeakEquivalence_compSpace_map (x y z : (X _⦋0⦌) _⦋0⦌) :
    IsWeakEquivalence (compSpace.map φ x y z) := by
  have := hX 0
  have := hX 2
  have := hY 0
  have := hY 2
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌)
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌ ⊗ X _⦋0⦌)
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌ ⊗ Y _⦋0⦌)
  have := kanComplex_stdSimplex_zero.{u}
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hφ 2) (isWeakEquivalence_id _)
    (isWeakEquivalence_tensorHom_of_kanComplex (hφ 0)
      (isWeakEquivalence_tensorHom_of_kanComplex (hφ 0) (hφ 0))) _ _

include hφ hX hY in
/-- A levelwise weak equivalence reflects composition of classes of arrows. -/
theorem IsComposite.of_map {x y z : (X _⦋0⦌) _⦋0⦌} {u : SSet.π₀ (mapSpace X x y)}
    {v : SSet.π₀ (mapSpace X y z)} {w : SSet.π₀ (mapSpace X x z)}
    (h : IsComposite Y (SSet.mapπ₀ (mapSpace.map φ x y) u) (SSet.mapπ₀ (mapSpace.map φ y z) v)
      (SSet.mapπ₀ (mapSpace.map φ x z) w)) : IsComposite X u v w := by
  obtain ⟨t, h₁, h₂, h₃⟩ := h
  obtain ⟨s, hs⟩ := (isWeakEquivalence_compSpace_map φ hφ hX hY x y z).bijective_mapπ₀.2
    (SSet.π₀.mk t)
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective s
  rw [SSet.mapπ₀_mk] at hs
  refine ⟨s, ?_, ?_, ?_⟩ <;>
    refine (isWeakEquivalence_mapSpace_map φ hφ hX hY _ _).bijective_mapπ₀.1 ?_ <;>
    rw [SSet.mapπ₀_mk]
  · rw [← h₁]
    have := congrArg (SSet.mapπ₀ (compSpace.first Y _ _ _)) hs
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    refine Eq.trans (congrArg SSet.π₀.mk ?_) this
    exact congrArg (fun f => f.app (op ⦋0⦌) s) (compSpace.map_first φ x y z).symm
  · rw [← h₂]
    have := congrArg (SSet.mapπ₀ (compSpace.second Y _ _ _)) hs
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    refine Eq.trans (congrArg SSet.π₀.mk ?_) this
    exact congrArg (fun f => f.app (op ⦋0⦌) s) (compSpace.map_second φ x y z).symm
  · rw [← h₃]
    have := congrArg (SSet.mapπ₀ (compSpace.composite Y _ _ _)) hs
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    refine Eq.trans (congrArg SSet.π₀.mk ?_) this
    exact congrArg (fun f => f.app (op ⦋0⦌) s) (compSpace.map_composite φ x y z).symm

include hφ hX hY in
/-- A levelwise weak equivalence preserves and reflects invertibility of arrows. -/
theorem isInvertible_iff_of_isWeakEquivalence (e : (X _⦋1⦌) _⦋0⦌) :
    IsInvertible Y ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) ↔ IsInvertible X e := by
  refine ⟨fun h => ?_, fun h => h.map φ⟩
  have h' := (HoArrow.isIso_ofEdge_iff _).2 h
  rw [← HoArrow.map_ofEdge] at h'
  refine (HoArrow.isIso_ofEdge_iff e).1 ?_
  generalize HoArrow.ofEdge e = u at h' ⊢
  obtain ⟨x, y, c⟩ := u
  obtain ⟨⟨v, a₁, b₁, c₁, u₁, v₁, w₁, hc₁, h₁, rfl, h₁'⟩,
    ⟨v', a₂, b₂, c₂, u₂, v₂, w₂, hc₂, rfl, h₂, h₂'⟩⟩ := h'
  cases h₁
  cases h₁'
  cases h₂
  cases h₂'
  obtain ⟨g, rfl⟩ := (isWeakEquivalence_mapSpace_map φ hφ hX hY y x).bijective_mapπ₀.2 v₁
  obtain ⟨g', rfl⟩ := (isWeakEquivalence_mapSpace_map φ hφ hX hY y x).bijective_mapπ₀.2 u₂
  have hd₁ : IsComposite Y (SSet.mapπ₀ (mapSpace.map φ x y) c) (SSet.mapπ₀ (mapSpace.map φ y x) g)
      (SSet.mapπ₀ (mapSpace.map φ x x) (SSet.π₀.mk (mapSpace.idPoint X x))) := by
    rw [mapSpace.mapπ₀_map_idPoint]
    exact hc₁
  have hd₂ : IsComposite Y (SSet.mapπ₀ (mapSpace.map φ y x) g')
      (SSet.mapπ₀ (mapSpace.map φ x y) c)
      (SSet.mapπ₀ (mapSpace.map φ y y) (SSet.π₀.mk (mapSpace.idPoint X y))) := by
    rw [mapSpace.mapπ₀_map_idPoint]
    exact hc₂
  exact ⟨⟨⟨y, x, g⟩, x, y, x, c, g, _, IsComposite.of_map φ hφ hX hY hd₁, rfl, rfl, rfl⟩,
    ⟨⟨y, x, g'⟩, y, x, y, g', c, _, IsComposite.of_map φ hφ hX hY hd₂, rfl, rfl, rfl⟩⟩

/-- In a simplicial space with Kan levels the inclusion of the space of invertible arrows, a
union of path components, is a Kan fibration. -/
theorem fibration_invSpace_ι_of_kanComplex {V : SimplicialObject SSet.{u}}
    (hV : ∀ m : ℕ, SSet.KanComplex (V _⦋m⦌)) :
    Fibration (invSpace V).ι := by
  rw [fibration_iff]
  intro A B j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have hinv : ∀ t : (Δ[n + 1] : SSet.{u}) _⦋0⦌, IsInvertible V (g.app (op ⦋0⦌) t) := fun t => by
    let ω := g.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
    have hv : ∀ s : (Δ[n + 1] : SSet.{u}) _⦋0⦌, g.app (op ⦋0⦌) s =
        vertex ω ((SSet.stdSimplex.objEquiv s).toOrderHom 0) := fun s => by
      refine Eq.trans ?_ (NatTrans.naturality_apply g
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ ((SSet.stdSimplex.objEquiv s).toOrderHom 0)).op _)
      refine congrArg (g.app (op ⦋0⦌)) (SSet.stdSimplex.objEquiv.injective ?_)
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) a 0
      rfl
    let a := SSet.horn.face i j hj
    let s₀ := (Λ[n + 1, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op a
    have h₀ : IsInvertible V (g.app (op ⦋0⦌) s₀.1) := by
      have e := congrArg (fun ψ => ψ.app (op ⦋0⦌) s₀) sq.w
      exact e ▸ isInvertible_of_mem_invSpace (f.app (op ⦋0⦌) s₀).2
    rw [hv] at h₀ ⊢
    exact (isInvertible_congr_of_π₀_mk_eq hV (π₀_mk_vertex_eq ω _ _)).1 h₀
  refine ⟨⟨⟨SSet.Subcomplex.lift g (range_le_invSpace g hinv), ?_,
    SSet.Subcomplex.lift_ι _ _⟩⟩⟩
  rw [← cancel_mono (invSpace V).ι, Category.assoc, SSet.Subcomplex.lift_ι]
  exact sq.w.symm

include hφ hX hY in
/-- Completeness is invariant under levelwise weak equivalences between simplicial spaces with
Kan levels. -/
theorem isCompleteSegalSpace_iff_of_isWeakEquivalence :
    IsCompleteSegalSpace X ↔ IsCompleteSegalSpace Y := by
  refine and_congr (isSegalSpace_iff_of_isWeakEquivalence φ hφ hX hY) ?_
  have hr : SSet.Subcomplex.range ((invSpace X).ι ≫ φ.app (op ⦋1⦌)) ≤ invSpace Y :=
    range_le_invSpace _ fun t => (isInvertible_of_mem_invSpace t.2).map φ
  let ψ := SSet.Subcomplex.lift _ hr
  have sq : IsPullback ψ (invSpace X).ι (invSpace Y).ι (φ.app (op ⦋1⦌)) := by
    refine ⟨⟨SSet.Subcomplex.lift_ι _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => SSet.Subcomplex.lift s.snd (range_le_invSpace _ fun t => ?_))
      (fun s => ?_) (fun s => SSet.Subcomplex.lift_ι _ _) (fun s m h₁ h₂ => ?_)⟩⟩
    · have e := congrArg (fun f => f.app (op ⦋0⦌) t) s.condition
      refine (isInvertible_iff_of_isWeakEquivalence φ hφ hX hY _).1 ?_
      exact e ▸ isInvertible_of_mem_invSpace (s.fst.app (op ⦋0⦌) t).2
    · rw [← cancel_mono (invSpace Y).ι, Category.assoc, SSet.Subcomplex.lift_ι,
        ← Category.assoc, SSet.Subcomplex.lift_ι]
      exact s.condition.symm
    · rw [← cancel_mono (invSpace X).ι, SSet.Subcomplex.lift_ι]
      exact h₂
  have := fibration_invSpace_ι_of_kanComplex hY
  have := hX 1
  have := hY 1
  obtain ⟨g, hg₁, hg₂⟩ := (hφ 1).exists_homotopyInverse
  have hψ : IsWeakEquivalence ψ := isWeakEquivalence_of_isPullback_of_homotopyInverse g hg₁ hg₂ sq
  have e : toInvSpace X ≫ ψ = φ.app (op ⦋0⦌) ≫ toInvSpace Y := by
    rw [← cancel_mono (invSpace Y).ι, Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
      toInvSpace_ι, Category.assoc, toInvSpace_ι]
    exact φ.naturality (SimplexCategory.σ 0).op
  constructor
  · intro h
    exact IsWeakEquivalence.of_comp_left (hφ 0) (e ▸ h.comp hψ)
  · intro h
    exact IsWeakEquivalence.of_comp_right hψ (e.symm ▸ (hφ 0).comp h)

/-- Complete n-fold Segal spaces are invariant under levelwise weak equivalences between n-uple
simplicial spaces with Kan levels. -/
theorem isCompleteNFoldSegal_iff_of_isWeakEquivalence {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} n} (φ : X ⟶ Y) (hφ : ∀ k, IsWeakEquivalence (φ.app k))
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (hY : ∀ k, SSet.KanComplex (Y.obj k)) :
    IsCompleteNFoldSegal X ↔ IsCompleteNFoldSegal Y := by
  refine and_congr (and_congr (forall_congr' fun i => forall_congr' fun k =>
    isSegalSpace_iff_of_isWeakEquivalence (Functor.whiskerLeft (sliceFunctor i k).op φ)
      (fun _ => hφ _) (fun _ => hX _) fun _ => hY _)
    (forall_congr' fun i => forall_congr' fun k => forall_congr' fun l => ?_))
    (and_congr (iff_of_true (fun _ => hX _) fun _ => hY _) (forall_congr' fun i =>
      forall_congr' fun k => isCompleteSegalSpace_iff_of_isWeakEquivalence
        (Functor.whiskerLeft (sliceFunctor i (zeroAfter i k)).op φ)
        (fun _ => hφ _) (fun _ => hX _) fun _ => hY _))
  have e : ((freezeFunctor i k).op ⋙ X).map (toZero l).op ≫ φ.app _ =
      φ.app _ ≫ ((freezeFunctor i k).op ⋙ Y).map (toZero l).op := φ.naturality _
  constructor
  · intro h
    exact IsWeakEquivalence.of_comp_left (hφ _) (e ▸ h.comp (hφ _))
  · intro h
    exact IsWeakEquivalence.of_comp_right (hφ _) (e.symm ▸ (hφ _).comp h)

end HigherCat
