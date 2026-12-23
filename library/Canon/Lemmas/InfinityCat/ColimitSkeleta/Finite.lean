import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.ColimitSkeleta.GluingNatural
import Canon.Lemmas.InfinityCat.EmptyColimit
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.SSet.LastCell
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor

/-!
# Finite colimits from pushouts and an initial object

A quasicategory with an initial object and pushouts has colimits of all finite shapes, and a map
that preserves the two preserves these colimits: a finite shape is built one cell at a time, and
a diagram on a simplex has the value at the last vertex as colimit, which every map preserves
(Lurie, *Higher topos theory*, Corollary 4.4.2.4).

## Main results

* `InfinityCat.hasColimitsOfShape_and_preserves_of_finite`: the theorem.
* `InfinityCat.hasFiniteColimits_of_pushouts`, `InfinityCat.isRightExact_of_pushouts`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K C D : SSet.{u}}

/-- A map preserves colimits of a shape exactly when it keeps strongly initial vertices of slices
strongly initial. -/
theorem preservesColimitsOfShape_iff_postcomp (F : C ⟶ D) :
    PreservesColimitsOfShape K F ↔ ∀ (p : K ⟶ C) (c : (altSlice p) _⦋0⦌), IsStronglyInitial c →
      IsStronglyInitial ((altSlice.postcomp F (rfl : p ≫ F = _)).app _ c) := by
  constructor
  · intro hF p c hc
    obtain ⟨h, x, hp, hx, rfl⟩ := altSlice.exists_eq_coconeVertexOf c
    rw [altSlice.postcomp_app_coconeVertexOf]
    rw [← isColimitCocone_iff_isStronglyInitial_coconeVertexOf]
    exact hF h x ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).2 hc)
  · intro hF h x hh
    obtain ⟨hx, hs⟩ := id hh
    have := hF (ι₀ ≫ h) _ ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x rfl hx).1 hh)
    rw [altSlice.postcomp_app_coconeVertexOf] at this
    exact (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ _ _).2 this

/-- A shape has colimits exactly when its slices have strongly initial vertices. -/
theorem hasColimitsOfShape_iff_altSlice :
    HasColimitsOfShape K C ↔
      ∀ p : K ⟶ C, ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c := by
  refine ⟨fun hC p => ?_, fun hC p => ?_⟩
  · obtain ⟨h, x, hp, hh⟩ := hC p
    obtain ⟨hx, -⟩ := id hh
    exact ⟨_, (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).1 hh⟩
  · obtain ⟨c, hc⟩ := hC p
    obtain ⟨h, x, hp, hx, rfl⟩ := altSlice.exists_eq_coconeVertexOf c
    exact ⟨h, x, hp, (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).2 hc⟩

namespace FiniteColimit

open altSlice

/-- A simplicial set without nondegenerate simplices has no vertices. -/
theorem isEmpty_vertices_of_isEmpty_N [IsEmpty K.N] : IsEmpty (K _⦋0⦌) :=
  ⟨fun k => isEmptyElim (SSet.N.mk k (by simp))⟩

variable [Quasicategory C] [Quasicategory D] (F : C ⟶ D)

omit [Quasicategory C] [Quasicategory D] in
/-- The colimit of an empty diagram is an initial object. -/
theorem exists_of_isEmpty [IsEmpty (K _⦋0⦌)] {x : C _⦋0⦌} (hx : IsStronglyInitial x)
    (hx' : IsStronglyInitial (F.app _ x)) (p : K ⟶ C) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
      IsStronglyInitial ((postcomp F (rfl : p ≫ F = _)).app _ c) := by
  have : IsEmpty ((K ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
  obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := K ⊗ Δ[1]) C
  refine ⟨coconeVertexOf h x (hom_ext_of_isEmpty_vertex _ _) (hom_ext_of_isEmpty_vertex _ _), ?_,
    ?_⟩
  · rw [← isColimitCocone_iff_isStronglyInitial_coconeVertexOf]
    exact (isColimitCocone_iff_isStronglyInitial_of_isEmpty h x).2 hx
  · rw [postcomp_app_coconeVertexOf, ← isColimitCocone_iff_isStronglyInitial_coconeVertexOf]
    exact (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2 hx'

/-- The value at the last vertex is the colimit of a diagram on a simplex, and every map
preserves it. -/
theorem exists_of_stdSimplex (n : ℕ) (p : Δ[n] ⟶ C) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
      IsStronglyInitial ((postcomp F (rfl : p ≫ F = _)).app _ c) := by
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] := const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  have : Mono i :=
    SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let x : C _⦋0⦌ := p.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n))
  have hp : i ≫ p = const x := const_comp _ _
  have hp' : i ≫ p ≫ F = const (F.app _ x) := by rw [reassoc_of% hp, const_comp]
  have htriv : ∀ {E : SSet.{u}} [Quasicategory E] (q : Δ[n] ⟶ E) {q' : (Δ[0] : SSet.{u}) ⟶ E}
      (h : i ≫ q = q'), trivialFibrations (restrictTo i h) := by
    intro E _ q q' h
    subst h
    simp only [restrictTo, eqToHom_refl, Category.comp_id]
    exact trivialFibrations_restrict_of_isOrth i q fun z =>
      sliceOver.isOrth_lastVertex (LiftsHomotopiesFromOne.altSliceOver_forget z) n q
  obtain ⟨c, hc⟩ := (exists_isStronglyInitial_iff_of_trivialFibration (htriv p hp)).2
    ⟨_, HomInitial.isStronglyInitial_identity x⟩
  refine ⟨c, hc, (isStronglyInitial_app_iff_of_trivialFibration (htriv (p ≫ F) hp') _).1 ?_⟩
  refine (congrArg IsStronglyInitial ((NatTrans.comp_app_apply _ _ _ _).symm.trans
    ((congrArg (fun φ => φ.app _ c) (restrictTo_postcomp F i hp rfl
      (show const x ≫ F = const (F.app _ x) from const_comp _ _)).symm).trans
      (NatTrans.comp_app_apply _ _ _ _)))).mpr ?_
  have := altSlice.quasicategory (const (F.app _ x) : (Δ[0] : SSet.{u}) ⟶ D)
  refine (HomInitial.isStronglyInitial_identity x).app_of_app ?_
    ((isStronglyInitial_app_iff_of_trivialFibration (htriv p hp) c).2 hc)
  refine (isStronglyInitial_postcomp_congr (const_comp x F) _).1 ?_
  rw [postcomp_app_coconeVertexOf, ← isColimitCocone_iff_isStronglyInitial_coconeVertexOf]
  rw [show (const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C) ≫ F = const (F.app _ x) from const_comp _ _]
  exact (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (comp_const _ _)
    (comp_const _ _)).2 (HomInitial.isStronglyInitial_identity (F.app _ x))

variable {F}

/-- Gluing: a map that preserves pushouts and the colimits of diagrams on two shapes and on their
intersection preserves the colimits of diagrams on their union. -/
theorem exists_of_isPushout
    (hC : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) C)
    (hF : PreservesColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) F)
    {A B L : SSet.{u}} {f : B ⟶ A} {g : B ⟶ L} [Mono g] {r : A ⟶ K} {b : L ⟶ K}
    (sq : IsPushout f g r b)
    (hA : ∀ p : A ⟶ C, ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
      IsStronglyInitial ((postcomp F (rfl : p ≫ F = _)).app _ c))
    (hB : ∀ p : B ⟶ C, ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
      IsStronglyInitial ((postcomp F (rfl : p ≫ F = _)).app _ c))
    (hL : ∀ p : L ⟶ C, ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
      IsStronglyInitial ((postcomp F (rfl : p ≫ F = _)).app _ c))
    (p : K ⟶ C) : ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
      IsStronglyInitial ((postcomp F (rfl : p ≫ F = _)).app _ c) := by
  obtain ⟨a, ha, ha'⟩ := hA (r ≫ p)
  obtain ⟨c₀, hb, hb'⟩ := hB (f ≫ r ≫ p)
  obtain ⟨d, hd, hd'⟩ := hL (b ≫ p)
  have hlf : ∀ {E M : SSet.{u}} [Quasicategory E] (q : M ⟶ E), leftFibrations (altSlice.forget q) :=
    fun q => altSlice.leftFibrations_forget q
  have e₁ : g ≫ b ≫ p = f ≫ r ≫ p := by rw [← sq.w_assoc]
  have sqE := isPullback_restrictTo sq (p := p) rfl rfl (rfl : f ≫ r ≫ p = _) e₁
  have sqE' := isPullback_restrictTo sq (p := p ≫ F) (show r ≫ p ≫ F = (r ≫ p) ≫ F by simp)
    (show b ≫ p ≫ F = (b ≫ p) ≫ F by simp)
    (show f ≫ (r ≫ p) ≫ F = (f ≫ r ≫ p) ≫ F by simp) (show g ≫ (b ≫ p) ≫ F = _ by rw [← e₁]; simp)
  obtain ⟨e, he⟩ := exists_isStronglyInitial_of_isPullback (hasColimitsOfShape_iff_altSlice.1 hC)
    (hlf (r ≫ p)) (hlf (f ≫ r ≫ p)) (hlf (b ≫ p)) (restrictTo_forget f rfl)
    (restrictTo_forget g e₁) (leftFibrations_restrictTo g e₁) ha hb hd sqE
  refine ⟨e, he, isStronglyInitial_app_of_isPullback
    ((preservesColimitsOfShape_iff_postcomp F).1 hF)
    ?_ (hlf _) ?_ (leftFibrations_restrictTo g e₁) ?_ (hlf _) ?_ (leftFibrations_restrictTo g _)
    (restrictTo_postcomp F f rfl rfl rfl) (restrictTo_postcomp F g e₁ rfl rfl)
    (postcomp_forget F rfl).symm ha ha' hb hb' hd hd' sqE sqE'
    (restrictTo_postcomp F r rfl rfl rfl) (restrictTo_postcomp F b rfl rfl rfl) he⟩
  all_goals
    rw [restrictTo_forget]
    exact hlf _

end FiniteColimit

variable [Quasicategory C] [Quasicategory D] {F : C ⟶ D}

open FiniteColimit in
/-- **Finite colimits from pushouts and an initial object.** -/
theorem hasColimitsOfShape_and_preserves_of_finite {x : C _⦋0⦌} (hx : IsStronglyInitial x)
    (hx' : IsStronglyInitial (F.app _ x))
    (hC : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) C)
    (hF : PreservesColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) F)
    (K : SSet.{u}) [K.Finite] : HasColimitsOfShape K C ∧ PreservesColimitsOfShape K F := by
  have key : ∀ p : K ⟶ C, ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
      IsStronglyInitial ((altSlice.postcomp F (rfl : p ≫ F = _)).app _ c) := by
    induction K using SSet.finite_cell_induction with
    | hempty K hK =>
      have := isEmpty_vertices_of_isEmpty_N (K := K)
      exact exists_of_isEmpty F hx hx'
    | hcell K A n t b sq hA hB =>
      exact exists_of_isPushout hC hF sq hA hB (exists_of_stdSimplex F n)
  refine ⟨hasColimitsOfShape_iff_altSlice.2 fun p => (key p).imp fun _ => And.left,
    (preservesColimitsOfShape_iff_postcomp F).2 fun p c hc => ?_⟩
  obtain ⟨c₀, h₀, h₀'⟩ := key p
  have := altSlice.quasicategory (p ≫ F)
  exact h₀.app_of_app h₀' hc

/-- A quasicategory with an initial object and pushouts has all finite colimits. -/
theorem hasFiniteColimits_of_pushouts {x : C _⦋0⦌} (hx : IsStronglyInitial x)
    (hC : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) C) :
    SSet.HasFiniteColimits C := by
  intro K _ p
  obtain ⟨h, y, hp, hh⟩ := (hasColimitsOfShape_and_preserves_of_finite (F := 𝟙 C) hx hx hC
    (fun h y hh => by simpa using hh) K).1 p
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := p) h y hp hh.1
  exact ⟨c, IsColimitCocone.sset (by rwa [hc, ha])⟩

/-- A map out of a quasicategory with an initial object and pushouts that preserves them is right
exact. -/
theorem isRightExact_of_pushouts {x : C _⦋0⦌} (hx : IsStronglyInitial x)
    (hx' : IsStronglyInitial (F.app _ x))
    (hC : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) C)
    (hF : PreservesColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) F) :
    SSet.IsRightExact F := fun K _ _ c hc =>
  (mapsToColimit_iff_isColimitCocone F c).2
    ((hasColimitsOfShape_and_preserves_of_finite hx hx' hC hF K).2 _ _ (isColimitCocone_of_sset hc))

end InfinityCat
