import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.LanglandsStatement.PointSheaves

/-!
# Transport to a final object over an object

Let `q : Y ⟶ S` and `q' : Y' ⟶ S'` be left fibrations with strongly initial vertices, `R : S ⟶ S'`
a map under `ρ : Y ⟶ Y'` that matches the vertices, and `u` strongly final among the objects of `S`
with an arrow from their image to `N`.  Then applying `ρ` and transporting along the arrow of `u`
is a weak equivalence from the fibre of `q` over the object of `u` to that of `q'` over `N`.

All the fibres embed by weak equivalences in the pairs of a point of `Y` and an object over `N`:
these retract onto the fibre at `u` as left fibrations lift contractions onto final vertices, and
onto the fibre at the initial point as the objects over `N` lift contractions from it backwards.

## Main results

* `InfinityCat.IsTransport`, with existence, uniqueness on classes and naturality.
* `SSet.leftFibrations.isWeakEquivalence_of_isPullback_isStronglyFinal`,
  `InfinityCat.LiftsHomotopiesFromOne.isWeakEquivalence_of_isPullback_isStronglyInitial`.
* `InfinityCat.IsTransport.isWeakEquivalence_of_isStronglyFinal`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace InfinityCat

variable {Y' S' Z Z' : SSet.{u}} {q' : Y' ⟶ S'} {N : S' _⦋0⦌}

/-- A map to the fibre over `N` is a *transport* of `g` along `κ` if it is the end of a lift of
`κ` that starts at `g`. -/
abbrev IsTransport (q' : Y' ⟶ S') {N : S' _⦋0⦌} (g : Z ⟶ Y') (κ : Z ⊗ Δ[1] ⟶ S')
    (Φ : Z ⟶ pullback q' (SSet.const N : (Δ[0] : SSet.{u}) ⟶ S')) : Prop :=
  ∃ H : Z ⊗ Δ[1] ⟶ Y', ι₀ ≫ H = g ∧ H ≫ q' = κ ∧ ι₁ ≫ H = Φ ≫ pullback.fst _ _

/-- Transports exist along homotopies that end constantly at `N`. -/
theorem exists_isTransport (hq' : SSet.leftFibrations q') (g : Z ⟶ Y') (κ : Z ⊗ Δ[1] ⟶ S')
    (h₀ : ι₀ ≫ κ = g ≫ q') (h₁ : ι₁ ≫ κ = SSet.const N) :
    ∃ Φ : Z ⟶ pullback q' (SSet.const N : (Δ[0] : SSet.{u}) ⟶ S'), IsTransport q' g κ Φ := by
  have := leftAnodyne_ι₀ Z q' hq'
  have sq : CommSq g (ι₀ : Z ⟶ Z ⊗ Δ[1]) q' κ := ⟨h₀.symm⟩
  refine ⟨fibreLift (ι₁ ≫ sq.lift) (by rw [Category.assoc, sq.fac_right, h₁]), sq.lift,
    sq.fac_left, sq.fac_right, (fibreLift_fst _ _).symm⟩

/-- Transports are natural in the parameter. -/
theorem IsTransport.precomp {g : Z ⟶ Y'} {κ : Z ⊗ Δ[1] ⟶ S'}
    {Φ : Z ⟶ pullback q' (SSet.const N : (Δ[0] : SSet.{u}) ⟶ S')} (h : IsTransport q' g κ Φ)
    (d : Z' ⟶ Z) : IsTransport q' (d ≫ g) (d ▷ Δ[1] ≫ κ) (d ≫ Φ) := by
  obtain ⟨H, h₀, hH, h₁⟩ := h
  exact ⟨d ▷ Δ[1] ≫ H, by rw [ι₀_comp_assoc, h₀], by rw [Category.assoc, hH],
    by rw [ι₁_comp_assoc, h₁, Category.assoc]⟩

/-- Two transports of one family along one homotopy have one class. -/
theorem IsTransport.homotopyClass_eq (hq' : SSet.leftFibrations q') {g : Z ⟶ Y'}
    {κ : Z ⊗ Δ[1] ⟶ S'} {Φ Φ' : Z ⟶ pullback q' (SSet.const N : (Δ[0] : SSet.{u}) ⟶ S')}
    (h : IsTransport q' g κ Φ) (h' : IsTransport q' g κ Φ') :
    HigherCat.HomotopyClass.mk Φ = HigherCat.HomotopyClass.mk Φ' := by
  obtain ⟨H, h₀, hH, h₁⟩ := h
  obtain ⟨H', h₀', hH', h₁'⟩ := h'
  have : Mono (ι₀ : Z ⟶ Z ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₀_fst _)
  obtain ⟨G, G₀, G₁, hG, -⟩ := hq'.exists_homotopy_of_leftAnodyne ι₀ (leftAnodyne_ι₀ Z) H H'
    (h₀.trans h₀'.symm) (hH.trans hH'.symm)
  have hend : (ι₁ ≫ H) ≫ q' = SSet.const N := by
    rw [h₁, Category.assoc, pullback.condition, comp_const, comp_const]
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyOfCylinder
    (pullback.lift (ι₁ ▷ Δ[1] ≫ G) (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, hG, whiskerRight_fst_assoc, ← Category.assoc ι₁ H q', hend, comp_const,
        comp_const])) ?_ ?_)
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, G₀, h₁]
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, G₁, h₁']

end InfinityCat

/-- A map out of a point is a monomorphism. -/
theorem SSet.mono_const_point {X : SSet.{u}} (x : X _⦋0⦌) :
    Mono (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) := by
  have : ∀ m, Mono ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X).app m) := fun m =>
    (mono_iff_injective _).2 fun a a' _ =>
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact NatTrans.mono_of_mono_app _

/-- In a left fibration over a simplicial set with a strongly final vertex, the inclusion of the
fibre at that vertex is a weak equivalence. -/
theorem SSet.leftFibrations.isWeakEquivalence_of_isPullback_isStronglyFinal {W X F : SSet.{u}}
    {p : W ⟶ X} (hp : SSet.leftFibrations p) {x : X _⦋0⦌} (hx : InfinityCat.IsStronglyFinal x)
    {i : F ⟶ W} {t : F ⟶ Δ[0]} (sq : IsPullback i t p (SSet.const x)) :
    HigherCat.IsWeakEquivalence i := by
  have := SSet.mono_const_point x
  have : Mono i := sq.mono_fst_of_mono
  obtain ⟨K, K₀, K₁, hK⟩ := hx.exists_contraction
  rw [SSet.yonedaEquiv_symm_zero] at hK
  obtain ⟨L, hL, hLi, hL₀⟩ := hp.exists_homotopy_lift i (p ▷ Δ[1] ≫ K) (fst F _ ≫ i) (𝟙 W)
    (by
      rw [Category.assoc, sq.w, ← comp_whiskerRight_assoc, sq.w, comp_whiskerRight_assoc, hK,
        comp_const, comp_const, comp_const])
    (by rw [ι₀_comp_assoc, K₀, Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, ι₀_fst_assoc])
  have hr : (ι₁ ≫ L) ≫ p = stdSimplex.isTerminalObj₀.from W ≫ SSet.const x := by
    rw [Category.assoc, hL, ι₁_comp_assoc, K₁, comp_const, comp_const]
  refine HigherCat.isWeakEquivalence_of_homotopyInverse i (sq.lift _ _ hr) ?_ ?_
  · refine congrArg _ (sq.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [Category.assoc, sq.lift_fst, Category.id_comp, ← ι₁_comp_assoc, hLi, ι₁_fst_assoc]
  · rw [sq.lift_fst]
    exact (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (InfinityCat.homotopyOfCylinder L hL₀ rfl)).symm

/-- When a map lifts homotopies from the end `1` and its target has a strongly initial vertex, the
inclusion of the fibre at that vertex is a weak equivalence. -/
theorem InfinityCat.LiftsHomotopiesFromOne.isWeakEquivalence_of_isPullback_isStronglyInitial
    {W Y F : SSet.{u}} {π : W ⟶ Y} (hπ : InfinityCat.LiftsHomotopiesFromOne π) {y : Y _⦋0⦌}
    (hy : InfinityCat.IsStronglyInitial y) {i : F ⟶ W} {t : F ⟶ Δ[0]}
    (sq : IsPullback i t π (SSet.const y)) : HigherCat.IsWeakEquivalence i := by
  have := SSet.mono_const_point y
  have : Mono i := sq.mono_fst_of_mono
  obtain ⟨K, K₀, K₁, hK⟩ := hy.exists_contraction
  let A : W.Subcomplex := Subcomplex.range i
  have hA : A.ι ≫ π = SSet.const y := by
    rw [← cancel_epi (Subcomplex.toRange i), reassoc_of% Subcomplex.toRange_ι i, sq.w, comp_const,
      comp_const]
  have hKy : (SSet.const y : (A : SSet.{u}) ⟶ Y) ▷ Δ[1] ≫ K = SSet.const y := by
    rw [show (SSet.const y : (A : SSet.{u}) ⟶ Y) ▷ Δ[1] =
      snd _ _ ≫ lift (SSet.const y) (𝟙 _) from by ext : 1 <;> simp [comp_const], Category.assoc,
      hK, comp_const]
  obtain ⟨L, hLA, hL₁, hL⟩ := hπ A (π ▷ Δ[1] ≫ K) (fst _ _ ≫ A.ι) (𝟙 W)
    (by rw [Category.assoc, hA, ← comp_whiskerRight_assoc, hA, hKy, comp_const])
    (by rw [ι₁_comp_assoc, K₁, Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, ι₁_fst_assoc])
  have hr : (ι₀ ≫ L) ≫ π = stdSimplex.isTerminalObj₀.from W ≫ SSet.const y := by
    rw [Category.assoc, hL, ι₀_comp_assoc, K₀, comp_const, comp_const]
  refine HigherCat.isWeakEquivalence_of_homotopyInverse i (sq.lift _ _ hr) ?_ ?_
  · refine congrArg _ (sq.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [Category.assoc, sq.lift_fst, Category.id_comp, ← Subcomplex.toRange_ι i,
      Category.assoc, ← ι₀_comp_assoc A.ι L, hLA, ι₀_fst_assoc]
  · rw [sq.lift_fst]
    exact HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyOfCylinder L rfl hL₁)

namespace InfinityCat

variable {Y Y' S S' : SSet.{u}} [Quasicategory S'] {q : Y ⟶ S} {q' : Y' ⟶ S'}

/-- An isomorphism is a weak equivalence. -/
theorem isWeakEquivalence_of_inverse {A B : SSet.{u}} (f : A ⟶ B) (g : B ⟶ A) (h : f ≫ g = 𝟙 A)
    (h' : g ≫ f = 𝟙 B) : HigherCat.IsWeakEquivalence f :=
  HigherCat.isWeakEquivalence_of_homotopyInverse f g (congrArg _ h) (congrArg _ h')

/-- **Transport of a strongly initial vertex** identifies the fibres with the mapping spaces out
of the object of the vertex. -/
theorem IsTransport.isWeakEquivalence_of_isStronglyInitial (hq' : SSet.leftFibrations q')
    {y' : Y' _⦋0⦌} (hy' : IsStronglyInitial y') {N : S' _⦋0⦌}
    {Φ : pullback (overObjects.base (𝟙 S') N)
        (SSet.const (q'.app _ y') : (Δ[0] : SSet.{u}) ⟶ S') ⟶
      pullback q' (SSet.const N : (Δ[0] : SSet.{u}) ⟶ S')}
    (hΦ : IsTransport q' (SSet.const y') (overObjects.homotopy (pullback.fst _ _)) Φ) :
    HigherCat.IsWeakEquivalence Φ := by
  let v := overObjects.edgeOver (Edge.id N)
  have hv : IsStronglyFinal v :=
    (isStronglyFinal_iff_isHomTerminal v).2 (overObjects.isHomTerminal_edgeOver_id N)
  have hvb : (overObjects.base (𝟙 S') N).app _ v = N := overObjects.base_edgeOver _
  let P := pullback q' (overObjects.base (𝟙 S') N)
  let g : P ⟶ Y' := pullback.fst _ _
  let κ : P ⊗ Δ[1] ⟶ S' := overObjects.homotopy (pullback.snd q' (overObjects.base (𝟙 S') N))
  obtain ⟨ψ, hψ⟩ := exists_isTransport hq' g κ
    (by rw [overObjects.ι₀_homotopy, Category.comp_id, pullback.condition])
    (overObjects.ι₁_homotopy _)
  let F := pullback q' (SSet.const N : (Δ[0] : SSet.{u}) ⟶ S')
  let i : F ⟶ P := pullback.lift (pullback.fst _ _) (SSet.const v)
    (by rw [pullback.condition, comp_const, const_comp, hvb])
  have hi : HigherCat.IsWeakEquivalence i := by
    refine SSet.leftFibrations.isWeakEquivalence_of_isPullback_isStronglyFinal
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback q' (overObjects.base (𝟙 S') N)) hq') hv
      (IsPullback.of_right (v₁₁ := pullback.snd q' (SSet.const N)) (h₁₂ := pullback.fst _ _) ?_
        (by rw [pullback.lift_snd, comp_const])
        (IsPullback.of_hasPullback q' (overObjects.base (𝟙 S') N)))
    rw [pullback.lift_fst, const_comp, hvb]
    exact IsPullback.of_hasPullback _ _
  have hid : IsTransport q' (i ≫ g) (i ▷ Δ[1] ≫ κ) (𝟙 F) := by
    refine ⟨fst F _ ≫ pullback.fst _ _, ?_, ?_, by rw [ι₁_fst_assoc, Category.id_comp]⟩
    · rw [ι₀_fst_assoc, pullback.lift_fst]
    · rw [← overObjects.homotopy_comp, pullback.lift_snd, Category.assoc, pullback.condition,
        comp_const, comp_const,
        show (SSet.const v : F ⟶ overObjects (𝟙 S') N) =
          stdSimplex.isTerminalObj₀.from F ≫ SSet.yonedaEquiv.symm v by
          rw [SSet.yonedaEquiv_symm_zero, comp_const],
        overObjects.homotopy_comp,
        show SSet.yonedaEquiv.symm v = _ from Equiv.symm_apply_apply _ _, overObjects.homotopy_mk,
        whiskerRight_snd_assoc,
        show SSet.yonedaEquiv.symm (Edge.id N).edge = (SSet.const N : Δ[1] ⟶ S') by
          exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
            (congrArg (fun f => S'.map f N) (Quiver.Hom.unop_inj
              (SimplexCategory.isTerminalZero.hom_ext _ _)))),
        comp_const]
  have hψw : HigherCat.IsWeakEquivalence ψ :=
    hi.of_comp_left ((isWeakEquivalence_of_inverse (𝟙 F) (𝟙 F) (Category.comp_id _)
      (Category.comp_id _)).of_homotopyClass_eq (hid.homotopyClass_eq hq' (hψ.precomp i)))
  let j : pullback (overObjects.base (𝟙 S') N) (SSet.const (q'.app _ y') : (Δ[0] : SSet.{u}) ⟶ S')
      ⟶ P := pullback.lift (SSet.const y') (pullback.fst _ _)
    (by rw [pullback.condition, const_comp, comp_const])
  have hj : HigherCat.IsWeakEquivalence j := by
    refine ((overObjects.liftsHomotopiesFromOne_base (𝟙 S') N).of_isPullback
      (IsPullback.of_hasPullback q' _).flip).isWeakEquivalence_of_isPullback_isStronglyInitial hy'
      (IsPullback.of_right (v₁₁ := pullback.snd _ _) (h₁₂ := pullback.snd q' _) ?_
        (by rw [pullback.lift_fst, comp_const]) (IsPullback.of_hasPullback q' _).flip)
    rw [pullback.lift_snd, const_comp]
    exact IsPullback.of_hasPullback _ _
  refine (hj.comp hψw).of_homotopyClass_eq (IsTransport.homotopyClass_eq hq' ?_ hΦ)
  have h := hψ.precomp j
  rwa [pullback.lift_fst, ← overObjects.homotopy_comp, pullback.lift_snd] at h

/-- **Transport to a final object over `N`**: applying `ρ` and transporting along the arrow of a
strongly final object over `N` is a weak equivalence of fibres. -/
theorem IsTransport.isWeakEquivalence_of_isStronglyFinal (hq : SSet.leftFibrations q)
    (hq' : SSet.leftFibrations q') {R : S ⟶ S'} {ρ : Y ⟶ Y'} (hρ : ρ ≫ q' = q ≫ R)
    {y : Y _⦋0⦌} (hy : IsStronglyInitial y) {y' : Y' _⦋0⦌} (hy' : IsStronglyInitial y')
    (hρy : ρ.app _ y = y') {N : S' _⦋0⦌} {v : (overObjects R N) _⦋0⦌} (hv : IsStronglyFinal v)
    {Φ : pullback q (SSet.const ((overObjects.base R N).app _ v) : (Δ[0] : SSet.{u}) ⟶ S) ⟶
      pullback q' (SSet.const N : (Δ[0] : SSet.{u}) ⟶ S')}
    (hΦ : IsTransport q' (pullback.fst _ _ ≫ ρ) (overObjects.homotopy (SSet.const v)) Φ) :
    HigherCat.IsWeakEquivalence Φ := by
  let P := pullback q (overObjects.base R N)
  let κ : P ⊗ Δ[1] ⟶ S' := overObjects.homotopy (pullback.snd q (overObjects.base R N))
  obtain ⟨ψ, hψ⟩ := exists_isTransport hq' (pullback.fst q (overObjects.base R N) ≫ ρ) κ
    (by rw [overObjects.ι₀_homotopy, Category.assoc, Category.assoc, hρ, pullback.condition_assoc])
    (overObjects.ι₁_homotopy _)
  let F := pullback q (SSet.const ((overObjects.base R N).app _ v) : (Δ[0] : SSet.{u}) ⟶ S)
  let i : F ⟶ P := pullback.lift (pullback.fst _ _) (SSet.const v)
    (by rw [pullback.condition, comp_const, const_comp])
  have hi : HigherCat.IsWeakEquivalence i := by
    refine SSet.leftFibrations.isWeakEquivalence_of_isPullback_isStronglyFinal
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback q (overObjects.base R N)) hq) hv
      (IsPullback.of_right (v₁₁ := pullback.snd q (SSet.const ((overObjects.base R N).app _ v)))
        (h₁₂ := pullback.fst _ _) ?_ (by rw [pullback.lift_snd, comp_const])
        (IsPullback.of_hasPullback q (overObjects.base R N)))
    rw [pullback.lift_fst, const_comp]
    exact IsPullback.of_hasPullback _ _
  have hiψ : HigherCat.HomotopyClass.mk (i ≫ ψ) = HigherCat.HomotopyClass.mk Φ := by
    refine IsTransport.homotopyClass_eq hq' ?_ hΦ
    have h := hψ.precomp i
    rwa [← Category.assoc, pullback.lift_fst, ← overObjects.homotopy_comp, pullback.lift_snd] at h
  -- the objects over `N` at the image of the initial vertex
  let F₀ := pullback (overObjects.base R N) (SSet.const (q.app _ y) : (Δ[0] : SSet.{u}) ⟶ S)
  let F₀' := pullback (overObjects.base (𝟙 S') N)
    (SSet.const (q'.app _ y') : (Δ[0] : SSet.{u}) ⟶ S')
  have hRy : R.app _ (q.app _ y) = q'.app _ y' := by
    rw [← hρy]
    exact (congrArg (fun φ => φ.app _ y) hρ).symm
  have hm₀ : ι₀ ≫ overObjects.homotopy (pullback.fst (overObjects.base R N) _ : F₀ ⟶ _) =
      (SSet.const (q'.app _ y') : F₀ ⟶ S') ≫ 𝟙 S' := by
    rw [overObjects.ι₀_homotopy, pullback.condition, Category.assoc, const_comp, comp_const, hRy,
      Category.comp_id]
  have hm₁ : ι₀ ≫ overObjects.homotopy (pullback.fst (overObjects.base (𝟙 S') N) _ : F₀' ⟶ _) =
      (SSet.const (q.app _ y) : F₀' ⟶ S) ≫ R := by
    rw [overObjects.ι₀_homotopy, pullback.condition, Category.comp_id, comp_const, const_comp, hRy]
  let m : F₀ ⟶ F₀' := pullback.lift
    (overObjects.mk _ _ hm₀ (overObjects.ι₁_homotopy _))
    (stdSimplex.isTerminalObj₀.from _) (by rw [overObjects.mk_base, comp_const])
  let m' : F₀' ⟶ F₀ := pullback.lift
    (overObjects.mk _ _ hm₁ (overObjects.ι₁_homotopy _))
    (stdSimplex.isTerminalObj₀.from _) (by rw [overObjects.mk_base, comp_const])
  have hm : HigherCat.IsWeakEquivalence m := by
    refine isWeakEquivalence_of_inverse m m' ?_ ?_ <;>
      refine pullback.hom_ext (overObjects.hom_ext ?_ ?_)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    all_goals simp only [m, m', Category.assoc, pullback.lift_fst, overObjects.homotopy_comp,
      overObjects.homotopy_mk, overObjects.mk_base, comp_const, Category.id_comp,
      pullback.condition]
    all_goals rw [← overObjects.homotopy_comp, pullback.lift_fst, overObjects.homotopy_mk]
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isTransport hq' (SSet.const y' : F₀' ⟶ Y')
    (overObjects.homotopy (pullback.fst _ _))
    (by rw [overObjects.ι₀_homotopy, pullback.condition, Category.comp_id, comp_const, const_comp])
    (overObjects.ι₁_homotopy _)
  have hw₀ := hm.comp (hΦ₀.isWeakEquivalence_of_isStronglyInitial hq' hy')
  let j : F₀ ⟶ P := pullback.lift (SSet.const y) (pullback.fst _ _)
    (by rw [pullback.condition, const_comp, comp_const])
  have hj : HigherCat.IsWeakEquivalence j := by
    refine ((overObjects.liftsHomotopiesFromOne_base R N).of_isPullback
      (IsPullback.of_hasPullback q _).flip).isWeakEquivalence_of_isPullback_isStronglyInitial hy
      (IsPullback.of_right (v₁₁ := pullback.snd _ _) (h₁₂ := pullback.snd q _) ?_
        (by rw [pullback.lift_fst, comp_const]) (IsPullback.of_hasPullback q _).flip)
    rw [pullback.lift_snd, const_comp]
    exact IsPullback.of_hasPullback _ _
  have hjψ : IsTransport q' (m ≫ (SSet.const y' : F₀' ⟶ Y'))
      (m ▷ Δ[1] ≫ overObjects.homotopy (pullback.fst _ _)) (j ≫ ψ) := by
    have h := hψ.precomp j
    rw [← Category.assoc, pullback.lift_fst, const_comp, hρy, ← overObjects.homotopy_comp,
      pullback.lift_snd] at h
    rwa [comp_const, ← overObjects.homotopy_comp, pullback.lift_fst, overObjects.homotopy_mk]
  have hψw : HigherCat.IsWeakEquivalence ψ :=
    hj.of_comp_left (hw₀.of_homotopyClass_eq
      ((hΦ₀.precomp m).homotopyClass_eq hq' hjψ))
  exact (hi.comp hψw).of_homotopyClass_eq hiψ

end InfinityCat

end
