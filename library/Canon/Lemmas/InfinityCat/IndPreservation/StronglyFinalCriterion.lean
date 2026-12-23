import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.TwistedArrow.InitialVertex

/-!
# Strongly final vertices from colimit generators

Let `P` be a set of vertices of a quasicategory `R` such that every vertex is the apex of a
colimit cocone on a diagram with values in `P`.  A vertex `u` is strongly final as soon as the
spaces of morphisms to it from the vertices in `P` are contractible: the fat slice over `u` is
then trivially fibred over the diagrams in `P`, hence over their colimits, hence over `R`.

## Main results

* `InfinityCat.exists_filler_of_isColimitCocone`: filling passes to colimits.
* `InfinityCat.isStronglyFinal_of_forall_filler`: filling everywhere makes a vertex strongly final.
* `InfinityCat.isStronglyFinal_of_generators`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {R : SSet.{u}} [Quasicategory R] {u : R _⦋0⦌}

/-- If spheres fill in the fibres of the fat slice over `u` above the vertices in `P`, then it
lifts monomorphisms over diagrams with values in `P`. -/
theorem exists_lift_of_vertices_mem (P : Set (R _⦋0⦌))
    (hP : ∀ g ∈ P, ∀ (m : ℕ) (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u)),
      f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const g →
        ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
          ∂Δ[m].ι ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const g)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (f : A ⟶ altSliceOver (SSet.yonedaEquiv.symm u))
    (w : B ⟶ R) (hw : ∀ b : B _⦋0⦌, w.app _ b ∈ P)
    (hf : f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = i ≫ w) :
    ∃ F : B ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
      i ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = w := by
  let π := altSliceOver.forget (SSet.yonedaEquiv.symm u : Δ[0] ⟶ R)
  let D : R.Subcomplex := fullSubcomplex R P
  have hπ := (LiftsHomotopiesFromOne.altSliceOver_forget u)
  have := hπ.quasicategory
  have htriv : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd π D.ι) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    refine ⟨fun {s v} sq => ?_⟩
    have hv : ∀ z, (v ≫ D.ι).app _ z ∈ P := fun z => by
      have h := (v.app _ z).2 (𝟙 _)
      rwa [op_id, Functor.map_id_apply] at h
    have hs : (s ≫ pullback.fst π D.ι) ≫ π = ∂Δ[m].ι ≫ v ≫ D.ι := by
      rw [Category.assoc, pullback.condition, sq.w_assoc]
    obtain ⟨F, hF, hFπ⟩ : ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
        ∂Δ[m].ι ≫ F = s ≫ pullback.fst π D.ι ∧ F ≫ π = v ≫ D.ι := by
      cases m with
      | zero =>
        have hv₀ : v ≫ D.ι = SSet.const ((v ≫ D.ι).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
          conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply (v ≫ D.ι), yonedaEquiv_symm_zero]
          exact congrArg SSet.const (congrArg ((v ≫ D.ι).app _)
            (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
        obtain ⟨F, hF, hFπ⟩ := hP _ (hv (stdSimplex.obj₀Equiv.symm 0)) 0 (s ≫ pullback.fst π D.ι)
          (hs.trans ((congrArg (∂Δ[0].ι ≫ ·) hv₀).trans (comp_const _ _)))
        exact ⟨F, hF, hFπ.trans hv₀.symm⟩
      | succ n =>
        exact hπ.isRightFibration.exists_lift_boundary_of_first (v ≫ D.ι) (hP _ (hv _) _) _ hs
    exact ⟨⟨⟨pullback.lift F v hFπ, pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, hF])
      (by rw [Category.assoc, pullback.lift_snd, sq.w]), pullback.lift_snd _ _ _⟩⟩⟩
  have hD : Subcomplex.range w ≤ D := by
    rintro d _ ⟨y, rfl⟩ v
    rw [← NatTrans.naturality_apply w v.op y]
    exact hw _
  have sq : CommSq (pullback.lift f (i ≫ Subcomplex.lift w hD)
      (by rw [Category.assoc, Subcomplex.lift_ι, hf]) : A ⟶ pullback π D.ι) i
      (pullback.snd π D.ι) (Subcomplex.lift w hD) := ⟨pullback.lift_snd _ _ _⟩
  have := htriv i (MorphismProperty.monomorphisms.infer_property i)
  refine ⟨sq.lift ≫ pullback.fst π D.ι, ?_, ?_⟩
  · rw [sq.fac_left_assoc, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, sq.fac_right_assoc, Subcomplex.lift_ι]

/-- Spheres of morphisms to `u` fill over the apex of a colimit cocone as soon as they fill over
the values of its diagram. -/
theorem exists_filler_of_isColimitCocone (P : Set (R _⦋0⦌))
    (hP : ∀ g ∈ P, ∀ (m : ℕ) (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u)),
      f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const g →
        ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
          ∂Δ[m].ι ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const g)
    {U : SSet.{u}} {h : U ⊗ Δ[1] ⟶ R} {x : R _⦋0⦌} (hh : IsColimitCocone h x)
    (hU : ∀ v : U _⦋0⦌, (ι₀ ≫ h).app _ v ∈ P) (m : ℕ)
    (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u))
    (hf : f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const x) :
    ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
      ∂Δ[m].ι ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const x := by
  let π := altSliceOver.forget (SSet.yonedaEquiv.symm u : Δ[0] ⟶ R)
  have hπ := LiftsHomotopiesFromOne.altSliceOver_forget u
  obtain ⟨hx, -⟩ := id hh
  let p : cone U ⟶ R := coneDesc h x hx
  have hp : conePoint U ≫ p = SSet.const x := pushout.inr_desc _ _ _
  obtain ⟨g₀⟩ := exists_hom_bot_tensor (∂Δ[m] : SSet.{u}) (cone U)
    (altSliceOver (SSet.yonedaEquiv.symm u))
  obtain ⟨G, hG, -, hGπ⟩ := hπ.isOrth_conePoint p (⊥ : (∂Δ[m] : SSet.{u}).Subcomplex)
    (fst _ _ ≫ f) g₀ (by rw [Category.assoc, hf, hp, comp_const, comp_const])
    (bot_tensor_hom_ext _ _) (bot_tensor_hom_ext _ _)
  have : Mono ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ▷ U) := ⟨fun a b h =>
    CartesianMonoidalCategory.hom_ext _ _
      ((cancel_mono ∂Δ[m].ι).1 (by simpa using congrArg (· ≫ fst _ _) h))
      (by simpa using congrArg (· ≫ snd _ _) h)⟩
  obtain ⟨g₁, hg₁, hg₁π⟩ := exists_lift_of_vertices_mem P hP (∂Δ[m].ι ▷ U)
    ((∂Δ[m] : SSet.{u}) ◁ coneBase U ≫ G) (snd _ U ≫ ι₀ ≫ h) (fun b => hU _)
    (by rw [Category.assoc, hGπ, whiskerLeft_snd_assoc, coneBase_coneDesc,
      whiskerRight_snd_assoc])
  obtain ⟨g, -, hg, hgπ⟩ := isOrth_coneBase h x hh hx u (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)
    g₁ G (by rw [hg₁π, coneBase_coneDesc]) hGπ hg₁
  let s : Δ[m] ⟶ Δ[m] ⊗ cone U :=
    CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ conePoint U)
  refine ⟨s ≫ g, ?_, ?_⟩
  · have e : ∂Δ[m].ι ≫ s = CartesianMonoidalCategory.lift (𝟙 _)
        (stdSimplex.isTerminalObj₀.from (∂Δ[m] : SSet.{u})) ≫
        (∂Δ[m] : SSet.{u}) ◁ conePoint U ≫ ∂Δ[m].ι ▷ cone U := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [s]
      · simp only [s, Category.assoc, lift_snd, whiskerRight_snd, whiskerLeft_snd, lift_snd_assoc]
        rw [← Category.assoc]
        exact congrArg (· ≫ conePoint U) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [reassoc_of% e, hg, hG, lift_fst_assoc, Category.id_comp]
  · rw [Category.assoc, hgπ, lift_snd_assoc, Category.assoc, hp, comp_const]

/-- A vertex `u` is strongly final if spheres of morphisms to it fill over every vertex. -/
theorem isStronglyFinal_of_forall_filler
    (hfill : ∀ (x : R _⦋0⦌) (m : ℕ)
      (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u)),
      f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const x →
        ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
          ∂Δ[m].ι ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const x) :
    IsStronglyFinal u := by
  -- the contraction to `u`
  obtain ⟨eu, heu, heuπ⟩ := exists_lift_of_cocone (SSet.const u : (Δ[0] : SSet.{u}) ⟶ R)
    (SSet.const u) (comp_const _ _) (comp_const _ _)
  have : Mono (SSet.const u : (Δ[0] : SSet.{u}) ⟶ R) :=
    mono_of_mono_fac (show SSet.const u ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨s, hs, hsπ⟩ := exists_lift_of_vertices_mem Set.univ (fun x _ => hfill x) (SSet.const u)
    eu (𝟙 R) (fun _ => Set.mem_univ _) (by rw [heuπ, Category.comp_id])
  refine isStronglyFinal_of_contraction (s ▷ Δ[1] ≫ altSliceOver.cocone u)
    (by rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hsπ])
    (by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]) ?_
  refine ⟨(Edge.InvStruct.invStructId u).ofEq ?_⟩
  have e : CartesianMonoidalCategory.lift (SSet.const u) (𝟙 Δ[1]) ≫ s ▷ Δ[1] =
      CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ eu ▷ Δ[1] := by
    rw [lift_whiskerRight, lift_whiskerRight]
    refine congrArg (CartesianMonoidalCategory.lift · _) ?_
    rw [← hs, ← Category.assoc, comp_const]
  rw [reassoc_of% e, heu, comp_const]
  exact congrArg (fun φ => R.map φ u) (congrArg Quiver.Hom.op (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))

/-- **Strongly final vertices from generators.**  If every vertex of `R` is the apex of a colimit
cocone on a diagram with values in `P` and spheres of morphisms from the vertices in `P` to `u`
fill, then `u` is strongly final. -/
theorem isStronglyFinal_of_generators (P : Set (R _⦋0⦌))
    (hP : ∀ g ∈ P, ∀ (m : ℕ) (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u)),
      f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const g →
        ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
          ∂Δ[m].ι ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const g)
    (hgen : ∀ x : R _⦋0⦌, ∃ (U : SSet.{u}) (h : U ⊗ Δ[1] ⟶ R),
      IsColimitCocone h x ∧ ∀ v : U _⦋0⦌, (ι₀ ≫ h).app _ v ∈ P) :
    IsStronglyFinal u :=
  isStronglyFinal_of_forall_filler fun x m f hf =>
    let ⟨_, _, hh, hU⟩ := hgen x
    exists_filler_of_isColimitCocone P hP hh hU m f hf

end InfinityCat
