import Canon.ClassicalLanglands.AlgebraicStack
import Canon.Lemmas.ClassicalLanglands.RelativeDimensionUnique
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusCase

/-!
# The dimension of `Bun_N` for a torus

For a torus `Bun_{N,F}` on test schemes has a terminal object over the base: it is a point, so it
is smooth of no dimension but zero.

## Main results

* `CategoryTheory.Functor.IsSmoothOfDimension.eq_zero_of_isTerminal`: a stack with a terminal
  object over the base has no dimension but zero.
* `HopfAlgebra.BorelTorus.BunFixedTorus.eq_zero_of_isSmoothOfDimension`: the case of a torus.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands
open scoped MonObj

namespace CategoryTheory.Functor

/-- A stack with a terminal object over a nonempty base is smooth of no dimension but zero. -/
theorem IsSmoothOfDimension.eq_zero_of_isTerminal {B : Scheme.{u}} [Nonempty B] {𝒳 : Type*}
    [Category 𝒳] {p : 𝒳 ⥤ Over B} {t : 𝒳} (ht : IsTerminal t) [IsIso (p.obj t).hom] {d : ℤ}
    (h : p.IsSmoothOfDimension d) : d = 0 := by
  obtain ⟨x, hx, h⟩ := h
  have key : ∀ (Q : MorphismProperty Scheme.{u}) [Q.RespectsIso] (y : 𝒳),
      p.IsSchematicAt Q y → Q (p.obj y).hom := by
    intro Q _ y hy
    obtain ⟨c, φ, ψ, ⟨hl⟩, hQ⟩ := hy t
    let s : y ⟶ c := (BinaryFan.IsLimit.lift' hl (𝟙 y) (ht.from y)).1
    have hs : s ≫ φ = 𝟙 y := (BinaryFan.IsLimit.lift' hl (𝟙 y) (ht.from y)).2.1
    have : IsIso φ := ⟨s, BinaryFan.IsLimit.hom_ext hl
      (show (φ ≫ s) ≫ φ = 𝟙 c ≫ φ by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
      (ht.hom_ext _ _), hs⟩
    have : IsIso (p.map φ).left := inferInstanceAs (IsIso ((Over.forget B).map (p.map φ)))
    have h₁ : (p.map φ).left ≫ (p.obj y).hom = (p.obj c).hom := Over.w _
    have h₂ : (p.map ψ).left ≫ (p.obj t).hom = (p.obj c).hom := Over.w _
    rw [show (p.obj y).hom = CategoryTheory.inv (p.map φ).left ≫ (p.map ψ).left ≫ (p.obj t).hom by
      rw [IsIso.eq_inv_comp, h₁, h₂]]
    exact (Q.cancel_left_of_respectsIso _ _).2 ((Q.cancel_right_of_respectsIso _ _).2 hQ)
  have := MorphismProperty.IsStableUnderBaseChange.inf (P := @Smooth) (Q := @Surjective)
  have hsurj : Surjective (p.obj x).hom := (key _ x hx).2
  obtain ⟨v, -⟩ := (p.obj x).hom.surjective (Classical.arbitrary B)
  obtain ⟨x', j, r, n, -, ⟨v', -⟩, hr, hn, hd⟩ := h v
  have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension r) :=
    smoothOfRelativeDimension_isStableUnderBaseChange r
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension r) :=
    MorphismProperty.RespectsIso.mk _
      (fun e f hf => MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback e.hom (e.hom ≫ f) f (𝟙 _)) hf)
      (fun e f hf => MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 _) (f ≫ e.hom) f e.inv) hf)
  have : Nonempty (p.obj x').left := ⟨v'⟩
  have : n = r := SmoothOfRelativeDimension.unique (p.obj x').hom hn (key _ x' hr)
  omega

end CategoryTheory.Functor

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {Y Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y} {E : SchemeTorsor P.borelGroup Y'}
  {F : SchemeTorsor P.torusGroup Y} {v : E.tot ⟶ F.tot}

/-- For a torus the map to the induced torus torsor makes a cartesian square. -/
theorem InducesTorusTorsor.isPullback (hinj : Function.Injective P.torus)
    (hv : InducesTorusTorsor q E F v) : IsPullback v E.proj F.proj q := by
  have := isIso_torusInclusion hinj
  exact SchemeTorsor.isPullback_of_equivariant (Q := E.alongIso P.torusInclusion) v
    hv.comp_proj ((Category.assoc _ _ _).trans hv.torus_equivariant)

/-- For a torus the map to the induced torus torsor is equivariant along `B ≅ T`. -/
theorem InducesTorusTorsor.act_hom (hinj : Function.Injective P.torus)
    (hv : InducesTorusTorsor q E F v) :
    letI := isIso_torusInclusion hinj
    E.act ≫ v = lift (fst E.tot _ ≫ v) (snd E.tot _ ≫ inv P.torusInclusion) ≫ F.act := by
  have := isIso_torusInclusion hinj
  have h := lift (fst E.tot P.borelGroup) (snd E.tot P.borelGroup ≫ inv P.torusInclusion) ≫=
    hv.torus_equivariant
  simpa [comp_lift_assoc] using h

variable {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}

/-- For a torus `Bun_{N,F}` is smooth of no dimension but zero. -/
theorem BunFixedTorus.eq_zero_of_isSmoothOfDimension (hinj : Function.Injective P.torus) {d : ℤ}
    (h : (BunFixedTorus.toBase (P := P) (C := C) (F := F)).IsSmoothOfDimension d) : d = 0 := by
  obtain ⟨A, hA⟩ := LanglandsStatement.exists_point_of_injective (C := C) (F := F) hinj
    (CommAlgCat.of k k)
  let S := (algSpec (CommRingCat.of k)).obj (op A.borel.algebra)
  have hS : IsIso S.hom := by
    change IsIso (Spec.map (CommRingCat.ofHom (algebraMap k A.borel.algebra)))
    have : IsIso (CommRingCat.ofHom (algebraMap k A.borel.algebra)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (by
        show Function.Bijective (algebraMap k A.borel.algebra)
        rw [hA]
        exact Function.bijective_id)
    infer_instance
  let t : BunFixedTorus P C F := ⟨⟨S, A.borel.torsor⟩, A.toFixed, A.fixed⟩
  have ht := A.fixed.isPullback hinj
  have hu : ∀ a : BunFixedTorus P C F, ∃! m : a ⟶ t, True := fun a => by
    let f : a.bundle.base ⟶ S := Over.homMk (a.bundle.base.hom ≫ inv S.hom)
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsIso.inv_hom_id S.hom)).trans (Category.comp_id _)))
    let g := C ◁ f
    let u := ht.lift a.toFixed (a.bundle.torsor.proj ≫ g)
      (by rw [a.induces.comp_proj, Category.assoc, whiskerLeft_fst])
    have hu₁ : u ≫ A.toFixed = a.toFixed := IsPullback.lift_fst _ _ _ _
    have hu₂ : u ≫ A.borel.torsor.proj = a.bundle.torsor.proj ≫ g := IsPullback.lift_snd _ _ _ _
    have hu : a.bundle.torsor.act ≫ u =
        lift (fst _ _ ≫ u) (snd _ _) ≫ A.borel.torsor.act := by
      have := isIso_torusInclusion hinj
      apply ht.hom_ext
      · rw [Category.assoc, hu₁, Category.assoc, a.induces.act_hom hinj, A.fixed.act_hom hinj,
          comp_lift_assoc]
        simp [hu₁]
      · rw [Category.assoc, hu₂, Category.assoc, A.borel.torsor.act_proj, lift_fst_assoc,
          Category.assoc, hu₂, reassoc_of% a.bundle.torsor.act_proj]
    refine ⟨⟨⟨_, u, SchemeTorsor.isPullback_of_equivariant u hu₂ hu, hu⟩, hu₁⟩, trivial,
      fun m _ => BunFixedTorus.Hom.ext ?_⟩
    have hb : m.bundle.base = f :=
      Over.OverMorphism.ext ((cancel_mono S.hom).1 ((Over.w m.bundle.base).trans (Over.w f).symm))
    refine Bun.Hom.ext' hb (ht.hom_ext (m.hom_toFixed.trans hu₁.symm) ?_)
    rw [hu₂]
    exact m.bundle.map.isPullback.w.trans (by rw [hb])
  have : IsIso ((BunFixedTorus.toBase (P := P) (C := C) (F := F)).obj t).hom := hS
  exact h.eq_zero_of_isTerminal (t := t)
    (IsTerminal.ofUniqueHom (fun a => (hu a).exists.choose) fun a m => (hu a).unique trivial trivial)

end HopfAlgebra.BorelTorus

end
