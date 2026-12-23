import Canon.InfinityCat.LeftModuleObject
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.FreeLinear.FillSquare
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalArrows
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# The ends and the image of an arrow

For an inner fibration `q : V ⟶ S` an arrow of `V` is sent to its two ends and its image in `S`.
This map is an inner fibration, and an arrow of arrows is coCartesian for it as soon as both of
its ends are coCartesian for `q` (Lurie, *Higher topos theory*, Propositions 2.4.1.3 and 3.1.2.1).

## Main results

* `InfinityCat.innerFibration_arrowSides`
* `InfinityCat.isCoCartesianEdge_arrowSides`
* `InfinityCat.innerFibration_coCartesianSides`, `InfinityCat.isCoCartesianEdge_coCartesianSides`:
  the same for the coCartesian arrows.
* `InfinityCat.exists_lift_coCartesianSides`: families of coCartesian arrows move along given
  coCartesian ends over given images.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {V S : SSet.{u}} (q : V ⟶ S)

/-- The inclusion of a full simplicial subset is an inner fibration, a horn having all the
vertices of its simplex. -/
theorem innerFibration_ι_fullSubcomplex {Z : SSet.{u}} (P : Set (Z _⦋0⦌)) :
    InnerFibration (fullSubcomplex Z P).ι := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {a b} sq => ?_⟩
  have hb : Subcomplex.range b ≤ fullSubcomplex Z P := range_le_fullSubcomplex b fun y => by
    have hy : y ∈ (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [horn_obj_zero]; trivial
    rw [show b.app (op ⦋0⦌) y = (a.app _ ⟨y, hy⟩).1 from
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) ⟨y, hy⟩).symm]
    exact (vertex_mem_fullSubcomplex_iff _).1 (a.app _ ⟨y, hy⟩).2
  exact ⟨⟨⟨Subcomplex.lift b hb,
    by rw [← cancel_mono (fullSubcomplex Z P).ι, Category.assoc, Subcomplex.lift_ι, sq.w],
    Subcomplex.lift_ι _ _⟩⟩⟩

/-- A product of two inner fibrations is one. -/
theorem innerFibration_tensorHom {A A' B B' : SSet.{u}} (f : A ⟶ B) (g : A' ⟶ B')
    [InnerFibration f] [InnerFibration g] : InnerFibration (f ⊗ₘ g) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {a b} sq => ?_⟩
  have : HasLiftingProperty (Λ[_, i] : Subcomplex.{u} _).ι f :=
    mem_innerFibrations f _ ⟨i, h0, hn⟩
  have : HasLiftingProperty (Λ[_, i] : Subcomplex.{u} _).ι g :=
    mem_innerFibrations g _ ⟨i, h0, hn⟩
  have sq₁ : CommSq (a ≫ fst _ _) (Λ[_, i] : Subcomplex.{u} _).ι f (b ≫ fst _ _) :=
    ⟨by rw [← reassoc_of% sq.w, tensorHom_fst, Category.assoc]⟩
  have sq₂ : CommSq (a ≫ snd _ _) (Λ[_, i] : Subcomplex.{u} _).ι g (b ≫ snd _ _) :=
    ⟨by rw [← reassoc_of% sq.w, tensorHom_snd, Category.assoc]⟩
  refine ⟨⟨⟨lift sq₁.lift sq₂.lift, ?_, ?_⟩⟩⟩
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- An edge of a product with coCartesian components is coCartesian. -/
theorem isCoCartesianEdge_tensorHom {A A' B B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    {e : (A ⊗ A' : SSet.{u}) _⦋1⦌} (h₁ : IsCoCartesianEdge f e.1) (h₂ : IsCoCartesianEdge g e.2) :
    IsCoCartesianEdge (f ⊗ₘ g) e := fun n σ₀ τ w hd => by
  obtain ⟨s₁, hs₁, ht₁⟩ := h₁ n (σ₀ ≫ fst _ _) (τ ≫ fst _ _)
    (by rw [← reassoc_of% w, tensorHom_fst, Category.assoc]) (congrArg Prod.fst hd)
  obtain ⟨s₂, hs₂, ht₂⟩ := h₂ n (σ₀ ≫ snd _ _) (τ ≫ snd _ _)
    (by rw [← reassoc_of% w, tensorHom_snd, Category.assoc]) (congrArg Prod.snd hd)
  exact ⟨lift s₁ s₂, CartesianMonoidalCategory.hom_ext _ _ (by simp [hs₁]) (by simp [hs₂]),
    CartesianMonoidalCategory.hom_ext _ _ (by simp [ht₁]) (by simp [ht₂])⟩

/-- The pairs of two objects of `V` and an arrow of `S` between their images. -/
noncomputable abbrev arrowBoundary : SSet.{u} :=
  pullback (q ⊗ₘ q) (lift (arrowEnd S 0) (arrowEnd S 1))

/-- An arrow of `V` goes to its two ends and its image. -/
noncomputable def arrowSides : (ihom (Δ[1] : SSet.{u})).obj V ⟶ arrowBoundary q :=
  pullback.lift (lift (arrowEnd V 0) (arrowEnd V 1)) ((ihom (Δ[1] : SSet.{u})).map q)
    (by rw [lift_map, comp_lift, map_arrowEnd, map_arrowEnd])

/-- The sides of a map into the arrows. -/
theorem comp_arrowSides {T : SSet.{u}} (k : T ⟶ (ihom (Δ[1] : SSet.{u})).obj V) :
    k ≫ arrowSides q ≫ pullback.fst _ _ = lift (k ≫ arrowEnd V 0) (k ≫ arrowEnd V 1) ∧
      k ≫ arrowSides q ≫ pullback.snd _ _ = k ≫ (ihom (Δ[1] : SSet.{u})).map q := by
  rw [arrowSides, pullback.lift_fst, pullback.lift_snd, comp_lift]
  exact ⟨rfl, rfl⟩

/-- The ends in the sides of a simplex of arrows. -/
theorem arrowSides_fst_app {d : SimplexCategoryᵒᵖ} (z : ((ihom (Δ[1] : SSet.{u})).obj V).obj d) :
    (pullback.fst (q ⊗ₘ q) _).app d ((arrowSides q).app d z) =
      ((arrowEnd V 0).app d z, (arrowEnd V 1).app d z) := by
  rw [← NatTrans.comp_app_apply, arrowSides, pullback.lift_fst]
  rfl

/-- An arrow is sent to its ends and its image by an inner fibration. -/
theorem innerFibration_arrowSides [InnerFibration q] : InnerFibration (arrowSides q) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {a b} sq => ?_⟩
  have hb : b ≫ pullback.fst _ _ ≫ (q ⊗ₘ q) =
      b ≫ pullback.snd _ _ ≫ lift (arrowEnd S 0) (arrowEnd S 1) := by rw [pullback.condition]
  have hfst := ((comp_arrowSides q a).1.symm.trans (sq.w =≫ pullback.fst _ _)).trans
    (Category.assoc _ _ _)
  have hsnd := ((comp_arrowSides q a).2.symm.trans (sq.w =≫ pullback.snd _ _)).trans
    (Category.assoc _ _ _)
  obtain ⟨l, hl, hlA, hlq⟩ := exists_lift_cylinder_horn q h0 hn
    ![b ≫ pullback.fst _ _ ≫ fst _ _, b ≫ pullback.fst _ _ ≫ snd _ _] (uncurry a)
    (uncurry (b ≫ pullback.snd _ _))
    (fun ε => by
      rw [lift_const_uncurry]
      match ε with
      | 0 => simpa using hfst =≫ fst _ _
      | 1 => simpa using hfst =≫ snd _ _)
    (fun ε => by
      rw [lift_const_uncurry, Category.assoc]
      match ε with
      | 0 => simpa using hb =≫ fst _ _
      | 1 => simpa using hb =≫ snd _ _)
    (by rw [← uncurry_natural_right, hsnd, uncurry_natural_left])
  refine ⟨⟨⟨curry l, ?_, ?_⟩⟩⟩
  · rw [← curry_natural_left, hlA, curry_uncurry]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, (comp_arrowSides q (curry l)).1, curry_arrowEnd, curry_arrowEnd]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Category.assoc]
        exact hl 0
      · rw [lift_snd, Category.assoc]
        exact hl 1
    · rw [Category.assoc, (comp_arrowSides q (curry l)).2, ← curry_natural_right, hlq,
        curry_uncurry]

/-- An arrow of arrows between coCartesian arrows of `V` is coCartesian over the ends and the
image as soon as its two ends are coCartesian. -/
theorem isCoCartesianEdge_arrowSides [Quasicategory S] [InnerFibration q]
    (e : ((ihom (Δ[1] : SSet.{u})).obj V) _⦋1⦌)
    (he : ∀ i, IsCoCartesianEdge q ((arrowEnd V i).app _ e)) :
    IsCoCartesianEdge (arrowSides q) e := by
  have := innerFibration_tensorHom q q
  have : InnerFibration (pullback.snd (q ⊗ₘ q) (lift (arrowEnd S 0) (arrowEnd S 1))) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) InnerFibration.mem⟩
  have : Quasicategory (arrowBoundary q) := quasicategory_of_innerFibration
    (pullback.snd (q ⊗ₘ q) (lift (arrowEnd S 0) (arrowEnd S 1)))
  refine IsCoCartesianEdge.of_comp (q := pullback.snd (q ⊗ₘ q) (lift (arrowEnd S 0) (arrowEnd S 1)))
    (innerFibration_arrowSides q) ?_ ?_
  · rw [arrowSides, pullback.lift_snd]
    refine isCoCartesianEdge_ihom_map inferInstance e fun l => ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective l
    refine (congrArg (IsCoCartesianEdge q) ?_).mp (he i)
    change ((ihom.ev (Δ[1] : SSet.{u})).app V).app _
      ((SSet.const (stdSimplex.obj₀Equiv.symm i) : _ ⟶ (Δ[1] : SSet.{u})).app _ e, e) = _
    refine congrArg (((ihom.ev (Δ[1] : SSet.{u})).app V).app _) (Prod.ext ?_ rfl)
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ =>
      (Δ[1] : SSet.{u}).map r.op (stdSimplex.obj₀Equiv.symm i)) (Subsingleton.elim _ _)
  · refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    rw [← NatTrans.comp_app_apply, arrowSides, pullback.lift_fst]
    exact isCoCartesianEdge_tensorHom (he 0) (he 1)

/-- A coCartesian arrow goes to its ends and its image by an inner fibration. -/
theorem innerFibration_coCartesianSides [InnerFibration q] :
    InnerFibration ((coCartesianArrows q).ι ≫ arrowSides q) :=
  ⟨innerFibrations.comp_mem _ _ (innerFibration_ι_fullSubcomplex _).mem
    (innerFibration_arrowSides q).mem⟩

/-- An arrow of coCartesian arrows with coCartesian ends is coCartesian over the ends and the
image. -/
theorem isCoCartesianEdge_coCartesianSides [Quasicategory S] [InnerFibration q]
    (e : (coCartesianArrows q : SSet.{u}) _⦋1⦌)
    (he : ∀ i, IsCoCartesianEdge q ((arrowEnd V i).app _ e.1)) :
    IsCoCartesianEdge ((coCartesianArrows q).ι ≫ arrowSides q) e :=
  (isCoCartesianEdge_fullSubcomplex_ι _ e).comp_of_app (isCoCartesianEdge_arrowSides q e.1 he)

/-- Exchange of the first two factors of a triple product. -/
abbrev swapOuter (A B K : SSet.{u}) : A ⊗ (B ⊗ K) ⟶ B ⊗ (A ⊗ K) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- Exchanging twice gives the identity. -/
theorem swapOuter_swapOuter (A B K : SSet.{u}) : swapOuter A B K ≫ swapOuter B A K = 𝟙 _ :=
  rfl

/-- A family of coCartesian arrows moves along given families of edges out of its ends that are
coCartesian, over a given family of images. -/
theorem exists_lift_coCartesianSides [Quasicategory S] [InnerFibration q] {K : SSet.{u}}
    (x : K ⟶ (coCartesianArrows q : SSet.{u})) (b : Δ[1] ⊗ K ⟶ arrowBoundary q)
    (hb₀ : endIncl 0 K ≫ b = x ≫ (coCartesianArrows q).ι ≫ arrowSides q)
    (hb : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv
          (lift (𝟙 Δ[1]) (SSet.const k) ≫ b ≫ pullback.fst _ _ ≫ fst _ _)) ∧
        IsCoCartesianEdge q (SSet.yonedaEquiv
          (lift (𝟙 Δ[1]) (SSet.const k) ≫ b ≫ pullback.fst _ _ ≫ snd _ _))) :
    ∃ l : Δ[1] ⊗ K ⟶ (coCartesianArrows q : SSet.{u}), endIncl 0 K ≫ l = x ∧
      l ≫ (coCartesianArrows q).ι ≫ arrowSides q = b := by
  let a : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V := x ≫ (coCartesianArrows q).ι
  have ha := comp_arrowSides q a
  simp only [a, Category.assoc, ← reassoc_of% hb₀] at ha
  let v : Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ S := swapOuter _ _ K ≫ uncurry (b ≫ pullback.snd _ _)
  let g : Fin 2 → (Δ[1] ⊗ K ⟶ V) :=
    ![b ≫ pullback.fst _ _ ≫ fst _ _, b ≫ pullback.fst _ _ ≫ snd _ _]
  have hcond : b ≫ pullback.fst _ _ ≫ (q ⊗ₘ q) =
      b ≫ pullback.snd _ _ ≫ lift (arrowEnd S 0) (arrowEnd S 1) := by rw [pullback.condition]
  let O : K.Subcomplex := ⊥
  let c : Δ[1] ⊗ (Δ[1] ⊗ (O : SSet.{u})) ⟶ V :=
    { app := fun d => ↾fun z => False.elim z.2.2.2
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun z => False.elim z.2.2.2 }
  have hbot : ∀ {Z : SSet.{u}} (φ ψ : Δ[1] ⊗ (Δ[1] ⊗ (O : SSet.{u})) ⟶ Z), φ = ψ := fun φ ψ =>
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => False.elim z.2.2.2)
  have hbot' : ∀ {Z : SSet.{u}} (φ ψ : Δ[1] ⊗ (O : SSet.{u}) ⟶ Z), φ = ψ := fun φ ψ =>
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => False.elim z.2.2)
  obtain ⟨l, hlq, hl₀, hlg, -⟩ := exists_fill_square (r := q) O v (uncurry a) g c
    (by
      refine curry_injective ?_
      rw [curry_natural_right, curry_uncurry]
      refine ha.2.symm.trans ?_
      refine uncurry_injective ?_
      rw [uncurry_curry, uncurry_natural_left]
      rfl)
    (fun i => by
      have h : Δ[1] ◁ HomInitial.endMap i K ≫ v =
          endIncl i _ ≫ uncurry (b ≫ pullback.snd _ _) := rfl
      rw [h, lift_const_uncurry, Category.assoc]
      match i with
      | 0 => simpa [g] using hcond =≫ fst _ _
      | 1 => simpa [g] using hcond =≫ snd _ _)
    (fun i => by
      rw [lift_const_uncurry]
      match i with
      | 0 => simpa [g, a] using ha.1 =≫ fst _ _
      | 1 => simpa [g, a] using ha.1 =≫ snd _ _)
    (hbot _ _) (hbot' _ _) (fun i => hbot' _ _) (fun k => (hb k).1)
  let m : Δ[1] ⊗ K ⟶ (ihom (Δ[1] : SSet.{u})).obj V := curry (swapOuter _ _ K ≫ l)
  have hm₀ : endIncl 0 K ≫ m = a := by
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry, ← hl₀]
    rfl
  have hmem : Subcomplex.range m ≤ coCartesianArrows q := range_le_fullSubcomplex m fun z => by
    obtain ⟨t, k⟩ := z
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have hx : IsCoCartesianEdge q (ihomEdge ((endIncl 0 K ≫ m).app _ k)) := by
      rw [hm₀]
      exact (vertex_mem_fullSubcomplex_iff _).1 (x.app _ k).2
    rw [ihomEdge_app, uncurry_natural_left, uncurry_curry] at hx
    have hi : ∀ j, (endIncl j K).app _ k = ((stdSimplex.obj₀Equiv.symm j, k) :
        ((Δ[1] : SSet.{u}) ⊗ K) _⦋0⦌) := fun j => Prod.ext (by
      change (SSet.const (stdSimplex.obj₀Equiv.symm j) : K ⟶ Δ[1]).app _ k = _
      simp) rfl
    rw [← hi]
    show IsCoCartesianEdge q (ihomEdge ((endIncl i K ≫ m).app _ k))
    rw [ihomEdge_app, uncurry_natural_left, uncurry_curry]
    match i with
    | 0 => exact hx
    | 1 =>
      exact isCoCartesianEdge_fourth_side inferInstance l k hx fun j => by
        rw [hlg]
        match j with
        | 0 => exact (hb k).1
        | 1 => exact (hb k).2
  refine ⟨Subcomplex.lift m hmem, ?_, ?_⟩
  · rw [← cancel_mono (coCartesianArrows q).ι, Category.assoc, Subcomplex.lift_ι, hm₀]
  · rw [← Category.assoc, Subcomplex.lift_ι]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, (comp_arrowSides q m).1, curry_arrowEnd, curry_arrowEnd]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Category.assoc]
        exact (hlg 0)
      · rw [lift_snd, Category.assoc]
        exact (hlg 1)
    · rw [Category.assoc, (comp_arrowSides q m).2, ← curry_natural_right, Category.assoc, hlq]
      refine uncurry_injective ?_
      rw [uncurry_curry]
      rfl

end InfinityCat
