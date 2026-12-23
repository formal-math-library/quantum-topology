import Canon.Lemmas.InfinityCat.Stable.BandNerve
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.Staircase

/-!
# The staircase inside the nerve of the band

The staircase is the simplicial subset `Band.squares` of the nerve of the band, so diagrams on
the nerve of the band restrict to diagrams on the staircase by a trivial fibration.  This is how
spectrum objects become diagrams on an `∞`-category.

## Main definitions and results

* `InfinityFoundations.staircaseToBand`: the inclusion.
* `InfinityFoundations.hasLiftingProperty_pre_staircaseToBand`: restriction along it lifts
  against boundary inclusions.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat (Band)

/-- Every vertex of a simplex of the staircase lies in the band. -/
theorem staircase_mem_band {m : SimplexCategoryᵒᵖ} (x : (staircase.{u} : SSet.{u}).obj m)
    (i : Fin (m.unop.len + 1)) :
    (x.1.obj i).down.1 ≤ (x.1.obj i).down.2 + 1 ∧ (x.1.obj i).down.2 ≤ (x.1.obj i).down.1 + 1 := by
  obtain ⟨n, hn⟩ := x.2
  have := hn i
  omega

/-- The inclusion of the staircase into the nerve of the band. -/
def staircaseToBand : (staircase.{u} : SSet.{u}) ⟶ nerve Band.{u} where
  app m := ↾fun x ↦ Monotone.functor
    (f := fun i : Fin (m.unop.len + 1) ↦
      (⟨⟨(x.1.obj i).down, staircase_mem_band x i⟩⟩ : Band.{u}))
    fun _ _ h ↦ leOfHom (x.1.map (homOfLE h))
  naturality _ _ _ := rfl

/-- The inclusion of the staircase into the band is injective on simplices. -/
theorem staircaseToBand_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective (staircaseToBand.{u}.app m) := fun x y h ↦ by
  have e : ∀ i, (x.1.obj i).down = (y.1.obj i).down := fun i ↦
    congrArg (fun z : ComposableArrows Band.{u} m.unop.len ↦ (z.obj i).down.1) h
  exact staircase.ext (fun i ↦ congrArg Prod.fst (e i)) (fun i ↦ congrArg Prod.snd (e i))

instance : Mono staircaseToBand.{u} :=
  have := fun m ↦ (CategoryTheory.mono_iff_injective _).2 (staircaseToBand_injective.{u} m)
  NatTrans.mono_of_mono_app _

/-- The image of the staircase in the band consists of the squares. -/
theorem range_staircaseToBand :
    Subcomplex.range staircaseToBand.{u} = Band.squares.{u} := by
  ext ⟨⟨d⟩⟩ y
  let z : ComposableArrows Band.{u} d := y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    refine (Band.mem_squares_iff _).2 ?_
    obtain ⟨n, hn⟩ := x.2
    exact ⟨n, ⟨(hn 0).1, (hn 0).2.2.1⟩, ⟨(hn _).2.1, (hn _).2.2.2⟩⟩
  · obtain ⟨n, h₀, h₁⟩ := (Band.mem_squares_iff z).1 hy
    have hbound : ∀ i : Fin (d + 1), n ≤ (z.obj i).down.1.1 ∧ (z.obj i).down.1.1 ≤ n + 1 ∧
        n ≤ (z.obj i).down.1.2 ∧ (z.obj i).down.1.2 ≤ n + 1 := fun i ↦ by
      have ha := h₀.trans (z.monotone (Fin.zero_le i))
      have hb := (z.monotone (Fin.le_last i)).trans h₁
      exact ⟨ha.1, hb.1, ha.2, hb.2⟩
    refine ⟨⟨Monotone.functor (f := fun i : Fin (d + 1) ↦ ULift.up.{u} (z.obj i).down.1)
      (fun i j h ↦ z.monotone h), n, hbound⟩, nerve.ext_of_isThin rfl⟩

variable {X : SSet.{u}}

/-- Restriction of diagrams along the inclusion of the staircase into the band lifts against
boundary inclusions. -/
theorem hasLiftingProperty_pre_staircaseToBand [Quasicategory X] (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((MonoidalClosed.pre staircaseToBand.{u}).app X) := by
  refine ⟨fun {σ τ} sq ↦ ?_⟩
  let S := Subcomplex.range staircaseToBand.{u}
  let e := asIso (Subcomplex.toRange staircaseToBand.{u})
  have he : staircaseToBand.{u} = e.hom ≫ S.ι := (Subcomplex.toRange_ι _).symm
  have hS : innerAnodyneExtensions S.ι := by
    rw [show S = Band.squares from range_staircaseToBand]
    exact Band.innerAnodyne_squares
  have hpre : (MonoidalClosed.pre staircaseToBand.{u}).app X ≫
      (MonoidalClosed.pre e.inv).app X = (MonoidalClosed.pre S.ι).app X := by
    rw [← InfinityCat.pre_app_comp, show e.inv ≫ staircaseToBand.{u} = S.ι from
      (congrArg (e.inv ≫ ·) he).trans (Iso.inv_hom_id_assoc _ _)]
  obtain ⟨f, h₁, h₂⟩ := InfinityCat.exists_uncurried_pair (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
    σ (τ ≫ (MonoidalClosed.pre e.inv).app X) (S := S) (by
      rw [← hpre, ← Category.assoc, sq.w, Category.assoc])
  obtain ⟨F, hF⟩ :=
    InfinityCat.exists_inner_extension (innerAnodyneExtensions_unionProd_ι' S _ hS) f
  obtain ⟨e₁, e₂⟩ := InfinityCat.lift_of_uncurried_extension h₁ h₂ hF
  have : IsIso ((MonoidalClosed.pre e.inv).app X) :=
    ⟨(MonoidalClosed.pre e.hom).app X,
      by rw [← InfinityCat.pre_app_comp, Iso.hom_inv_id, MonoidalClosed.pre_id]; rfl,
      by rw [← InfinityCat.pre_app_comp, Iso.inv_hom_id, MonoidalClosed.pre_id]; rfl⟩
  refine ⟨⟨⟨MonoidalClosed.curry F, e₁, ?_⟩⟩⟩
  rw [← cancel_mono ((MonoidalClosed.pre e.inv).app X), Category.assoc, hpre, e₂]

end InfinityFoundations
