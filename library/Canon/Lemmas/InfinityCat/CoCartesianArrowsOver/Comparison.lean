import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.ModuleUnit.LiftsOverAlgebra
import Canon.Lemmas.InfinityCat.Monadicity.Deformation
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# CoCartesian arrows compared with their images and their ends

Let `L : M ⟶ B` be an isofibration from a coCartesian fibration over `N(D)` to one,
`π : B ⟶ N(D)`, that preserves coCartesian edges, and `g` a family of edges of `N(D)`.  A
coCartesian arrow of `M` over a value of `g` has an image arrow in `B` and an end in `M`.  The
pairs of a coCartesian arrow of `B` and a lift of its end form a coCartesian fibration over the
parameters, and the comparison is an isofibration that preserves coCartesian edges.

## Main definitions and results

* `InfinityCat.coCartesianArrowsOver.map`, the image arrows.
* `InfinityCat.coCartesianArrowsOver.endLifts`, with `toEndLifts`.
* `InfinityCat.coCartesianArrowsOver.isCoCartesianFibration_endLifts`.
* `InfinityCat.coCartesianArrowsOver.isIsofibration_toEndLifts`.
* `InfinityCat.coCartesianArrowsOver.isCoCartesianEdge_toEndLifts`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat.coCartesianArrowsOver

variable {M B S W : SSet.{u}} (L : M ⟶ B) (π : B ⟶ S)
  (g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hmap : ∀ e : M _⦋1⦌, IsCoCartesianEdge (L ≫ π) e → IsCoCartesianEdge π (L.app _ e))

/-- The image of a coCartesian arrow. -/
noncomputable def map : coCartesianArrowsOver (L ≫ π) g ⟶ coCartesianArrowsOver π g :=
  pullback.lift
    (Subcomplex.lift (arrow (L ≫ π) g ≫ (ihom (Δ[1] : SSet.{u})).map L)
      (range_le_fullSubcomplex _ fun x => by
        change IsCoCartesianEdge π (ihomEdge (((ihom (Δ[1] : SSet.{u})).map L).app _ _))
        rw [ihomEdge_ihomMap]
        exact hmap _ (isCoCartesianEdge_arrow x)))
    (proj _ _) (by
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans ?_
      rw [Category.assoc, ← (ihom Δ[1]).map_comp]
      exact arrow_map)

/-- The image lies over the same parameter. -/
@[reassoc]
theorem map_proj : map L π g hmap ≫ proj π g = proj (L ≫ π) g :=
  pullback.lift_snd _ _ _

/-- The arrow of the image. -/
@[reassoc]
theorem map_arrow :
    map L π g hmap ≫ arrow π g = arrow (L ≫ π) g ≫ (ihom (Δ[1] : SSet.{u})).map L := by
  rw [arrow, ← Category.assoc, map, pullback.lift_fst]
  exact Subcomplex.lift_ι _ _

/-- The start of the image. -/
@[reassoc]
theorem map_start : map L π g hmap ≫ start π g = start (L ≫ π) g ≫ L := by
  rw [start, ← Category.assoc, map_arrow, Category.assoc, map_arrowEnd, ← Category.assoc]

/-- The end of the image. -/
@[reassoc]
theorem map_finish : map L π g hmap ≫ finish π g = finish (L ≫ π) g ≫ L := by
  rw [finish, ← Category.assoc, map_arrow, Category.assoc, map_arrowEnd, ← Category.assoc]

/-- The arrows of `B` with a lift of their end. -/
noncomputable abbrev endLifts : SSet.{u} :=
  pullback (finish π g) L

/-- The parameter of such a pair. -/
noncomputable abbrev endLifts.proj : endLifts L π g ⟶ W :=
  pullback.fst _ _ ≫ coCartesianArrowsOver.proj π g

/-- The image arrow with the end. -/
noncomputable def toEndLifts : coCartesianArrowsOver (L ≫ π) g ⟶ endLifts L π g :=
  pullback.lift (map L π g hmap) (finish (L ≫ π) g) (map_finish L π g hmap)

/-- The comparison lies over the parameters. -/
@[reassoc]
theorem toEndLifts_proj : toEndLifts L π g hmap ≫ endLifts.proj L π g = proj (L ≫ π) g := by
  rw [toEndLifts, pullback.lift_fst_assoc, map_proj]

variable {L π g}

/-- An edge of pairs with coCartesian start and relatively coCartesian lift is coCartesian over
the parameters. -/
theorem isCoCartesianEdge_endLifts (hπ : IsCoCartesianFibration π) {e : endLifts L π g _⦋1⦌}
    (h₁ : IsCoCartesianEdge π ((pullback.fst _ _ ≫ start π g).app _ e))
    (h₂ : IsCoCartesianEdge L ((pullback.snd (finish π g) L).app _ e)) :
    IsCoCartesianEdge (endLifts.proj L π g) e :=
  (h₂.of_isPullback (IsPullback.of_hasPullback (finish π g) L).flip).comp_of_app
    (isCoCartesianEdge_proj_of_start hπ h₁)

variable {D : Type u} [Category.{0} D] {p : B ⟶ nerve D}
  {f : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)}

/-- The pairs form a coCartesian fibration over the parameters. -/
theorem isCoCartesianFibration_endLifts (hL : IsIsofibration L) (hp : IsCoCartesianFibration p)
    (hM : IsCoCartesianFibration (L ≫ p))
    (hc : ∀ e : M _⦋1⦌, IsCoCartesianEdge (L ≫ p) e → IsCoCartesianEdge p (L.app _ e)) :
    IsCoCartesianFibration (endLifts.proj L p f) := by
  have sq := (IsPullback.of_hasPullback (finish p f) L).flip
  have h₁ : InnerFibration (pullback.fst (finish p f) L) :=
    Straightening.innerFibration_of_isPullback sq hL.2.2.1
  have h₂ := (isCoCartesianFibration_proj (g := f) hp).1
  refine ⟨⟨innerFibrations.comp_mem _ _ h₁.mem h₂.mem⟩, fun x a ha => ?_⟩
  obtain ⟨e, he₁, he₂, he₃⟩ := exists_isCoCartesianEdge_start hp
    ((pullback.fst (finish p f) L).app _ x) a ha
  obtain ⟨m, hm₁, hm₂, hm₃, -⟩ := exists_isCoCartesianEdge_lift_over hL hp hM hc
    ((pullback.snd (finish p f) L).app _ x) ((finish p f).app _ e)
    (by
      rw [← δ_naturality_apply, he₁]
      exact congrArg (fun φ => φ.app _ x) (pullback.condition (f := finish p f) (g := L)))
    (isCoCartesianEdge_finish hp he₃)
  obtain ⟨z, hz₁, hz₂⟩ := exists_app_of_isPullback sq m e hm₂
  refine ⟨z, app_ext_of_isPullback sq ?_ ?_, ?_, ?_⟩
  · rw [δ_naturality_apply, hz₁, hm₁]
  · rw [δ_naturality_apply, hz₂, he₁]
  · rw [NatTrans.comp_app_apply, hz₂, he₂]
  · refine isCoCartesianEdge_endLifts hp ?_ (by rw [hz₁]; exact hm₃)
    rw [NatTrans.comp_app_apply, hz₂]
    exact he₃

/-- The comparison preserves coCartesian edges. -/
theorem isCoCartesianEdge_toEndLifts [Quasicategory W] (hL : IsIsofibration L)
    (hp : IsCoCartesianFibration p) (hM : IsCoCartesianFibration (L ≫ p))
    (hc : ∀ e : M _⦋1⦌, IsCoCartesianEdge (L ≫ p) e → IsCoCartesianEdge p (L.app _ e))
    {e : coCartesianArrowsOver (L ≫ p) f _⦋1⦌}
    (he : IsCoCartesianEdge (proj (L ≫ p) f) e) :
    IsCoCartesianEdge (endLifts.proj L p f) ((toEndLifts L p f hc).app _ e) := by
  have hs := (isCoCartesianEdge_proj_iff hM e).1 he
  refine isCoCartesianEdge_endLifts hp ?_ ?_
  · rw [← NatTrans.comp_app_apply, toEndLifts, pullback.lift_fst_assoc, map_start,
      NatTrans.comp_app_apply]
    exact hc _ hs
  · rw [← NatTrans.comp_app_apply, toEndLifts, pullback.lift_snd]
    exact ((isCoCartesianEdge_comp_iff_of_preserves hL hc _).1
      (isCoCartesianEdge_finish hM hs)).1

/-- The comparison is an inner fibration. -/
theorem innerFibration_toEndLifts [InnerFibration L] (hp : InnerFibration π) :
    InnerFibration (toEndLifts L π g hmap) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {a b} sq => ?_⟩
  let A := (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex)
  have : InnerFibration (L ≫ π) :=
    ⟨innerFibrations.comp_mem _ _ InnerFibration.mem hp.mem⟩
  let y := b ≫ pullback.fst _ _
  have hy : a ≫ map L π g hmap = A.ι ≫ y := by
    rw [← reassoc_of% sq.w, toEndLifts, pullback.lift_fst]
  have hfin : a ≫ finish (L ≫ π) g = A.ι ≫ b ≫ pullback.snd _ _ := by
    rw [← reassoc_of% sq.w, toEndLifts, pullback.lift_snd]
  obtain ⟨x₀, hx₀, hx₀L⟩ := exists_inner_horn_lift L h0 hn (a ≫ start (L ≫ π) g)
    (y ≫ start π g) (by rw [Category.assoc, ← map_start L π g hmap, reassoc_of% hy])
  obtain ⟨k, hk, hkp, hk₀, hk₁⟩ := exists_edges_of_innerAnodyne (p := L) A
    (innerAnodyneExtensions.horn_ι h0 hn) (y ≫ arrow π g) x₀ (b ≫ pullback.snd _ _)
    (a ≫ arrow (L ≫ π) g)
    (by rw [hx₀L]; simp only [y, Category.assoc])
    (by simp only [y, Category.assoc]; rw [← pullback.condition]; simp only [Category.assoc])
    (by rw [Category.assoc, ← map_arrow L π g hmap, reassoc_of% hy])
    (by rw [Category.assoc, ← hx₀]) (by rw [Category.assoc, hfin])
  have hedge : ∀ x, IsCoCartesianEdge (L ≫ π) (ihomEdge (k.app _ x)) := fun x => by
    obtain ⟨x', rfl⟩ : ∃ x' : (A : SSet.{u}) _⦋0⦌, x'.1 = x :=
      ⟨⟨x, by simp [A, horn_obj_zero]⟩, rfl⟩
    rw [show k.app _ x'.1 = (arrow (L ≫ π) g).app _ (a.app _ x') from
      ConcreteCategory.congr_hom (NatTrans.congr_app hk _) x']
    exact isCoCartesianEdge_arrow _
  have hkg : k ≫ (ihom (Δ[1] : SSet.{u})).map (L ≫ π) = (y ≫ proj π g) ≫ g := by
    rw [Functor.map_comp, reassoc_of% hkp]
    simp only [Category.assoc]
    exact congrArg (y ≫ ·) ((Category.assoc _ _ _).symm.trans arrow_map)
  obtain ⟨σ, hσ, hσk⟩ := exists_lift (p := L ≫ π) (g := g) (y ≫ proj π g) (uncurry k)
    (by rw [← uncurry_natural_right, hkg])
    (fun x => by rw [← ihomEdge_app]; exact hedge x)
  rw [curry_uncurry] at hσk
  refine ⟨⟨⟨σ, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [← cancel_mono (coCartesianArrows (L ≫ π)).ι]
    simp only [Category.assoc]
    exact (congrArg (A.ι ≫ ·) hσk).trans hk
  · rw [Category.assoc]
    refine (congrArg (A.ι ≫ ·) hσ).trans ?_
    rw [← reassoc_of% hy, map_proj]
  · rw [Category.assoc, toEndLifts, pullback.lift_fst]
    refine pullback.hom_ext ?_ ?_
    · rw [← cancel_mono (coCartesianArrows π).ι]
      simp only [Category.assoc]
      change σ ≫ map L π g hmap ≫ arrow π g = b ≫ pullback.fst _ _ ≫ arrow π g
      rw [map_arrow]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hσk).trans ?_)
      rw [hkp, Category.assoc]
    · rw [Category.assoc]
      change σ ≫ map L π g hmap ≫ proj π g = _
      rw [map_proj, hσ]
  · rw [Category.assoc, toEndLifts, pullback.lift_snd]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hσk).trans hk₁)

/-- The comparison is an isofibration: an invertible edge lifts from the start and the end. -/
theorem isIsofibration_toEndLifts [Quasicategory W] (hL : IsIsofibration L)
    (hp : IsCoCartesianFibration p) (hM : IsCoCartesianFibration (L ≫ p))
    (hc : ∀ e : M _⦋1⦌, IsCoCartesianEdge (L ≫ p) e → IsCoCartesianEdge p (L.app _ e)) :
    IsIsofibration (toEndLifts L p f hc) := by
  obtain ⟨hMq, hBq, hLi, hlift⟩ := id hL
  have hX := isCoCartesianFibration_proj (g := f) hM
  have := hX.1
  have hT := (isCoCartesianFibration_endLifts (f := f) hL hp hM hc).1
  refine ⟨quasicategory_of_innerFibration (proj (L ≫ p) f),
    quasicategory_of_innerFibration (endLifts.proj L p f), innerFibration_toEndLifts hc hp.1,
    fun x z ef ⟨I⟩ => ?_⟩
  -- the edge of images, the edge of ends and a lift of the edge of starts
  let eY : coCartesianArrowsOver p f _⦋1⦌ := (pullback.fst (finish p f) L).app _ ef.edge
  let α₀ := (ef.map (pullback.fst (finish p f) L)).map (start p f)
  have hα₀ : (start p f).app _ ((pullback.fst (finish p f) L).app _
      ((toEndLifts L p f hc).app _ x)) = L.app _ ((start (L ≫ p) f).app _ x) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, toEndLifts,
      pullback.lift_fst_assoc, map_start, NatTrans.comp_app_apply]
  obtain ⟨_, α, ⟨Iα⟩, hα⟩ := hlift _ _ (Edge.mk α₀.edge (α₀.src_eq.trans hα₀) α₀.tgt_eq)
    ⟨((I.map (pullback.fst (finish p f) L)).map (start p f)).ofEq rfl⟩
  let β := ef.map (pullback.snd (finish p f) L)
  let e : (Δ[1] : SSet.{u}) _⦋0⦌ → M _⦋1⦌ := fun k =>
    ![α.edge, β.edge] (stdSimplex.obj₀Equiv k)
  have he : ∀ k, M.IsInvertibleEdge (e k) := fun k => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    simp only [e, Equiv.apply_symm_apply]
    fin_cases j
    · exact ⟨Iα.ofEq rfl⟩
    · exact ⟨(I.map (pullback.snd (finish p f) L)).ofEq rfl⟩
  let sw : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  let u : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj B := SSet.yonedaEquiv.symm eY ≫ arrow p f
  let a : Δ[1] ⟶ M :=
    SSet.yonedaEquiv.symm (ihomEdge ((arrow (L ≫ p) f).app _ x))
  have hu : ∀ j : Fin 2, SSet.yonedaEquiv (u ≫ arrowEnd B j) =
      (arrow p f ≫ arrowEnd B j).app _ eY := fun j => by
    rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hsw : ∀ j : Fin 2, lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ sw =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) := fun j => by
    rw [comp_lift, lift_snd, lift_fst]
  have hsw' : ∀ j : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) ≫ sw =
      lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := fun j => by
    rw [comp_lift, lift_snd, lift_fst]
  have hxY : (coCartesianArrowsOver p f).δ 1 eY = (map L p f hc).app _ x :=
    (ef.map (pullback.fst (finish p f) L)).src_eq.trans (by
      rw [← NatTrans.comp_app_apply, toEndLifts, pullback.lift_fst])
  have hv : a ≫ L = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ sw ≫ uncurry u := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, reassoc_of% hsw' 0, ← ihomEdge_app,
      ← ihomEdge_ihomMap]
    refine congrArg ihomEdge ?_
    rw [← NatTrans.comp_app_apply, ← map_arrow L p f hc, NatTrans.comp_app_apply,
      NatTrans.comp_app_apply]
    change _ = (arrow p f).app _ ((SSet.yonedaEquiv.symm eY).app _ _)
    rw [yonedaEquiv_symm_app_zero, hxY]
    rfl
  obtain ⟨l, hlL, hl₀, hle⟩ := Monadicity.exists_lift_homotopy_of_components (p := L) a
    (sw ≫ uncurry u) hv e (fun k => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
      simp only [e, Equiv.apply_symm_apply]
      have ha : a.app _ (stdSimplex.obj₀Equiv.symm j) =
          (arrowEnd M j).app _ ((arrow (L ≫ p) f).app _ x) := by
        simp only [a, ihomEdge, Equiv.symm_apply_apply]
        change ((ihom.ev Δ[1]).app M).app _ (_, _) = ((ihom.ev Δ[1]).app M).app _ (_, _)
        refine congrArg (((ihom.ev Δ[1]).app M).app _) (Prod.ext ?_ ?_)
        · exact (const_app_zero (X := (ihom (Δ[1] : SSet.{u})).obj M) (Y := (Δ[1] : SSet.{u}))
            (stdSimplex.obj₀Equiv.symm j) ((arrow (L ≫ p) f).app _ x)).symm
        · exact const_app_zero (X := (Δ[1] : SSet.{u})) (Y := (ihom (Δ[1] : SSet.{u})).obj M)
            ((arrow (L ≫ p) f).app _ x) (stdSimplex.obj₀Equiv.symm j)
      rw [ha]
      fin_cases j
      · exact α.src_eq
      · refine β.src_eq.trans ?_
        rw [← NatTrans.comp_app_apply, toEndLifts, pullback.lift_snd, NatTrans.comp_app_apply]
        rfl)
    (fun k => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
      simp only [e, Equiv.apply_symm_apply]
      rw [reassoc_of% hsw j, lift_const_uncurry, hu]
      fin_cases j
      · exact hα
      · change L.app _ ((pullback.snd (finish p f) L).app _ ef.edge) = _
        rw [← NatTrans.comp_app_apply, ← pullback.condition (f := finish p f) (g := L)]
        rfl)
    fun k => isCoCartesianEdge_of_isInvertibleEdge hLi (Edge.mk' _) (he k)
  let k : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj M := curry (sw ≫ l)
  have hk : ∀ j : Fin 2, SSet.yonedaEquiv (k ≫ arrowEnd M j) = ![α.edge, β.edge] j := fun j => by
    rw [curry_arrowEnd, reassoc_of% hsw' j, hle]
    simp only [e, Equiv.apply_symm_apply]
  have hkv : ∀ j : Fin 2, ihomEdge (k.app _ (stdSimplex.obj₀Equiv.symm j)) =
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) ≫ l) :=
    fun j => by rw [ihomEdge_app, uncurry_curry, reassoc_of% hsw j]
  have hkL : k ≫ (ihom (Δ[1] : SSet.{u})).map L = u := by
    rw [← curry_natural_right, Category.assoc, hlL, ← Category.assoc]
    have : sw ≫ sw = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [sw]
    rw [this, Category.id_comp, curry_uncurry]
  have hsquare := isCoCartesianEdge_of_square (r := L ≫ p) hM.1 l
    (by
      rw [hl₀, Equiv.apply_symm_apply]
      exact isCoCartesianEdge_arrow x)
    (fun j => by
      rw [hle]
      exact isCoCartesianEdge_of_isInvertibleEdge hM.1 (Edge.mk' _) (he _))
  obtain ⟨σ, hσ, hσk⟩ := exists_lift (p := L ≫ p) (g := f)
    (SSet.yonedaEquiv.symm eY ≫ proj p f) (sw ≫ l)
    (by
      rw [← uncurry_curry (sw ≫ l), ← uncurry_natural_right, Functor.map_comp, reassoc_of% hkL]
      refine congrArg uncurry ?_
      rw [Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) arrow_map)
    (fun v => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      rw [reassoc_of% hsw j]
      fin_cases j
      · change IsCoCartesianEdge _ (SSet.yonedaEquiv
          (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ l))
        rw [hl₀, Equiv.apply_symm_apply]
        exact isCoCartesianEdge_arrow x
      · exact hsquare)
  have hσY : σ ≫ map L p f hc = SSet.yonedaEquiv.symm eY := by
    refine pullback.hom_ext ?_ ?_
    · rw [← cancel_mono (coCartesianArrows p).ι]
      simp only [Category.assoc]
      change σ ≫ map L p f hc ≫ arrow p f = u
      rw [map_arrow, ← Category.assoc, hσk, hkL]
    · rw [Category.assoc]
      change σ ≫ map L p f hc ≫ proj p f = _
      rw [map_proj, hσ]
  let es := SSet.yonedaEquiv σ
  have hes : (coCartesianArrowsOver (L ≫ p) f).δ 1 es = x := by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (Subtype.ext ?_) ?_
    · refine ihomEdge_injective ?_
      change ihomEdge ((arrow (L ≫ p) f).app _ _) = _
      rw [δ_one_yonedaEquiv, ← NatTrans.comp_app_apply, hσk, hkv 0, hl₀,
        Equiv.apply_symm_apply]
      rfl
    · change (proj (L ≫ p) f).app _ _ = (proj (L ≫ p) f).app _ x
      rw [δ_one_yonedaEquiv, ← NatTrans.comp_app_apply, hσ, NatTrans.comp_app_apply,
        yonedaEquiv_symm_app_zero, hxY, ← NatTrans.comp_app_apply, map_proj]
  have hσT : (toEndLifts L p f hc).app _ es = ef.edge := by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback (finish p f) L) ?_ ?_
    · rw [← NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp]
      simp only [toEndLifts, pullback.lift_fst]
      rw [hσY, Equiv.apply_symm_apply]
      rfl
    · rw [← NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp]
      simp only [toEndLifts, pullback.lift_snd]
      change SSet.yonedaEquiv (σ ≫ arrow (L ≫ p) f ≫ arrowEnd M 1) = _
      rw [← Category.assoc, hσk, hk]
      rfl
  have hco : IsCoCartesianEdge (proj (L ≫ p) f) es := by
    refine isCoCartesianEdge_proj_of_start hM ?_
    rw [← SSet.yonedaEquiv_comp, start, ← Category.assoc, hσk, hk]
    exact isCoCartesianEdge_of_isInvertibleEdge hM.1 α ⟨Iα.ofEq rfl⟩
  obtain ⟨J⟩ := IsCoCartesianEdge.isInvertibleEdge_of_base hX.1 (Edge.mk es hes rfl) hco (by
    change W.IsInvertibleEdge ((proj (L ≫ p) f).app _ es)
    rw [← toEndLifts_proj L p f hc, NatTrans.comp_app_apply, hσT]
    exact ⟨(I.map (endLifts.proj L p f)).ofEq rfl⟩)
  exact ⟨_, Edge.mk es hes rfl, ⟨J.ofEq rfl⟩, hσT⟩

end InfinityCat.coCartesianArrowsOver
