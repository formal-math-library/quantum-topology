import Canon.Lemmas.InfinityCat.Filtered.CommaColimit
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.FunctorSmallColimits

/-!
# Filtered colimits of functors with cofiltered elements

Let `x` be a vertex of a quasicategory `Y` such that, for every colimit cocone in `Y` on a
filtered shape `K`, the arrows from `x` to the stages account up to weak equivalence for those to
the apex. Call elements of a functor `f : S ⟶ Y` the comma object of `x` and `f`. If a functor is
a colimit of a diagram on `K` of functors whose elements all have filtered opposites, then so
have its own elements.

For the spaces, `x` the point and `S` the opposite of an infinity-category, this is the closure of
the presheaves with filtered category of elements under filtered colimits.

See more: Lurie, *Higher topos theory*, Corollary 5.3.5.4.

## Main results

* `SSet.exists_cylinder_of_isCardinalFiltered`: finite diagrams in a filtered shape have cones.
* `SSet.isCardinalFiltered_comma_op_of_isColimitCocone`: the closure.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {Y S K : SSet.{u}}

/-- A finite diagram in a filtered simplicial set has a cylinder to a constant one. -/
theorem exists_cylinder_of_isCardinalFiltered (hK : IsCardinalFiltered.{w} Cardinal.aleph0 K)
    (A : SSet.{u}) [A.Finite] (s : A ⟶ K) :
    ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const v := by
  obtain ⟨c⟩ := hK.2 A s (lift_mk_lt_of_finite A)
  exact ⟨coconeApex c, coconeCylinder c, ι₀_coconeCylinder c, ι₁_coconeCylinder c⟩

/-- Weak equivalence of the arrows to the stages of a cocone with those to the whole of it does
not change when the shape is replaced by an isomorphic one. -/
theorem isWeakEquivalence_pullback_fst_comma_of_iso {K' : SSet.{u}} (f : K' ⟶ K) [IsIso f]
    (x : Y _⦋0⦌) (h : K ⊗ Δ[1] ⟶ Y)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst
      (comma.toProd (const (X := (Δ[0] : SSet.{u})) x) h ≫ snd _ _) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (comma.toProd (const (X := (Δ[0] : SSet.{u})) x) (f ▷ Δ[1] ≫ h) ≫ snd _ _) ι₀) := by
  obtain ⟨r, hr⟩ := exists_isPullback_comma_snd x h (f ▷ Δ[1]) rfl
  have : IsIso r := hr.isIso_fst_of_isIso
  let z := comma.toProd (const (X := (Δ[0] : SSet.{u})) x) h ≫ snd _ _
  let z' := comma.toProd (const (X := (Δ[0] : SSet.{u})) x) (f ▷ Δ[1] ≫ h) ≫ snd _ _
  let ψ := pullback.map z' ι₀ z ι₀ r f (f ▷ Δ[1]) hr.w.symm (ι₀_comp f)
  have : IsIso ψ := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have e : pullback.fst z' ι₀ = ψ ≫ pullback.fst z ι₀ ≫ inv r := by
    rw [pullback.lift_fst_assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  change HigherCat.IsWeakEquivalence (pullback.fst z' ι₀)
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (hw.comp (HigherCat.isWeakEquivalence_of_isIso _))

/-- A filtered colimit of functors whose elements have filtered opposites has elements with
filtered opposite. -/
theorem isCardinalFiltered_comma_op_of_isColimitCocone [Quasicategory Y] [Quasicategory S]
    (x : Y _⦋0⦌) (hY : InfinityCat.HasColimitsOfShape K Y)
    (hx : ∀ (h : K ⊗ Δ[1] ⟶ Y) (a : Y _⦋0⦌), InfinityCat.IsColimitCocone h a →
      HigherCat.IsWeakEquivalence (pullback.fst
        (comma.toProd (const (X := (Δ[0] : SSet.{u})) x) h ≫ snd _ _) ι₀))
    (hK : IsCardinalFiltered.{w} Cardinal.aleph0 K)
    {h : K ⊗ Δ[1] ⟶ (ihom S).obj Y} {a : ((ihom S).obj Y) _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h a)
    (hstage : ∀ k : K _⦋0⦌, IsCardinalFiltered.{w} Cardinal.aleph0
      (comma (const (X := (Δ[0] : SSet.{u})) x)
        (homOfVertex ((ι₀ ≫ h).app _ k))).op) :
    IsCardinalFiltered.{w} Cardinal.aleph0
      (comma (const (X := (Δ[0] : SSet.{u})) x) (homOfVertex a)).op := by
  let α : (S ⊗ K) ⊗ Δ[1] ⟶ S ⊗ (K ⊗ Δ[1]) :=
    lift (fst _ _ ≫ fst S K) (lift (fst _ _ ≫ snd S K) (snd _ _))
  have hα₁ : ι₁ ≫ α = lift (fst S K) (snd S K ≫ ι₁) := by ext n z <;> rfl
  have hq : ι₁ ≫ α ≫ MonoidalClosed.uncurry h = fst S K ≫ homOfVertex a := by
    have e : S ◁ const (stdSimplex.obj₀Equiv.symm 0) =
        lift (fst S K) (const (stdSimplex.obj₀Equiv.symm 0) : S ⊗ K ⟶ Δ[0]) := by
      (ext n z; rfl)
    have e' : (const a : K ⟶ (ihom S).obj Y) =
        const (stdSimplex.obj₀Equiv.symm 0) ≫ yonedaEquiv.symm a := by
      rw [yonedaEquiv_symm_zero, comp_const]
    rw [← Category.assoc, hα₁, ← lift_whiskerLeft, lift_fst_snd, Category.id_comp,
      ← MonoidalClosed.uncurry_natural_left, hh.1, e', MonoidalClosed.uncurry_natural_left, e,
      homOfVertex]
    ext n z
    rfl
  refine isCardinalFiltered_comma_op_of_colimit x (α ≫ MonoidalClosed.uncurry h) _ hq
    (exists_cylinder_of_isCardinalFiltered hK) (fun e => ?_) (fun k => ?_)
  · have e₁ : (const e : Δ[0] ⟶ S) ▷ K ▷ Δ[1] ≫ α ≫ MonoidalClosed.uncurry h =
        snd Δ[0] K ▷ Δ[1] ≫ h ≫ evalAt Y e := by
      rw [InfinityCat.comp_evalAt, ← Category.assoc, ← Category.assoc]
      congr 1
    have : IsIso (snd (Δ[0] : SSet.{u}) K) :=
      ⟨lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K),
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
        lift_snd _ _⟩
    rw [e₁]
    exact isWeakEquivalence_pullback_fst_comma_of_iso _ x _ (hx _ _ (hh.evalAt (fun e' => by
      obtain ⟨c, y, hc, hy⟩ := hY ((ι₀ ≫ h) ≫ evalAt Y e')
      exact ⟨c, y, hc.trans (Category.assoc _ _ _), hy⟩) e))
  · have e₀ : lift (𝟙 S) (const k) ≫ ι₀ ≫ α ≫ MonoidalClosed.uncurry h =
        homOfVertex ((ι₀ ≫ h).app _ k) := by
      rw [InfinityCat.homOfVertex_app_eq, MonoidalClosed.uncurry_natural_left]
      congr 1
    rw [e₀]
    exact hstage k

end SSet
