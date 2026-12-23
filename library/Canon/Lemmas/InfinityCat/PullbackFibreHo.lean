import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Fibres, arrows and transport along a diagram of the base

For `q : Z ⟶ B` and a diagram `j : N(D) ⟶ B` the fibres of `q` at the vertices of the diagram
are fibres of the homotopy category of the pullback over `D`.  An edge of `Z` over the edge of an
arrow `l` of `D` gives an arrow over `l`, strongly cocartesian if the edge is coCartesian, and a
functor associated to the edge of `l` gives natural strongly cocartesian arrows.

## Main definitions and results

* `InfinityCat.fibreTo q j d`, with `InfinityCat.isFibreModel_fibreTo`.
* `InfinityCat.edgeArrow`, with `InfinityCat.edgeArrow_comp`.
* `InfinityCat.exists_transportArrows`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)

namespace CategoryTheory.Functor

/-- A fibre model composed with an isomorphism of categories is one. -/
theorem IsFibreModel.comp_iso {𝒮 𝒳 A A' : Type*} [Category 𝒮] [Category 𝒳] [Category A]
    [Category A'] {π : 𝒳 ⥤ 𝒮} {R : 𝒮} {ι : A ⥤ 𝒳} (hι : π.IsFibreModel R ι) (F : A' ⥤ A)
    (H : A ⥤ A') (h₁ : F ⋙ H = 𝟭 A') (h₂ : H ⋙ F = 𝟭 A) : π.IsFibreModel R (F ⋙ ι) := by
  let e : A' ≌ A := CategoryTheory.Equivalence.mk F H (eqToIso h₁.symm) (eqToIso h₂)
  have : F.Faithful := inferInstanceAs e.functor.Faithful
  have : F.Full := inferInstanceAs e.functor.Full
  refine ⟨fun m => hι.isHomLift (F.map m), fun ψ hψ => ?_, fun h => F.map_injective
    (hι.map_injective h), fun c hc => ?_⟩
  · obtain ⟨m, hm⟩ := hι.exists_map_eq ψ hψ
    obtain ⟨m', rfl⟩ := F.map_surjective m
    exact ⟨m', hm⟩
  · obtain ⟨x, rfl⟩ := hι.exists_obj_eq c hc
    exact ⟨H.obj x, congrArg ι.obj (Functor.congr_obj h₂ x).symm⟩

end CategoryTheory.Functor

namespace InfinityCat

variable {D : Type u} [Category.{u} D] {Z B : SSet.{u}} (q : Z ⟶ B) (j : nerve D ⟶ B)

/-- The fibre of `q` at a vertex of the diagram, in the pullback. -/
noncomputable def fibreTo (d : D) :
    (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u}) ⟶ pullback q j :=
  pullback.lift (fibre q (j.app _ (nerveEquiv.symm d))).ι (SSet.const (nerveEquiv.symm d))
    ((fibre_ι_comp _ _).trans (SSet.const_comp _ _).symm)

/-- In the pullback a vertex of a fibre lies over the vertex of the diagram. -/
theorem snd_fibreTo_app (d : D) (a : (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u}) _⦋0⦌) :
    (pullback.snd q j).app _ ((fibreTo q j d).app _ a) = nerveEquiv.symm d :=
  by
  show (fibreTo q j d ≫ pullback.snd q j).app _ a = _
  rw [fibreTo, pullback.lift_snd]
  exact InfinityCat.const_app_vertex _ a

/-- In the pullback a vertex of a fibre is that vertex. -/
theorem fst_fibreTo_app (d : D) (a : (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u}) _⦋0⦌) :
    (pullback.fst q j).app _ ((fibreTo q j d).app _ a) = a.1 :=
  by
  show (fibreTo q j d ≫ pullback.fst q j).app _ a = _
  rw [fibreTo, pullback.lift_fst]
  rfl

variable [InnerFibration q]

/-- The pullback is an inner fibration over the category. -/
theorem innerFibration_pullback_snd : InnerFibration (pullback.snd q j) :=
  Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback q j) inferInstance

/-- **The fibre at a vertex is the fibre of the homotopy category of the pullback.** -/
theorem isFibreModel_fibreTo (d : D) :
    (indexFunctor (pullback.snd q j)).IsFibreModel d (mapHo (fibreTo q j d)) := by
  have := innerFibration_pullback_snd q j
  let e := fibreIsoOfIsPullback (IsPullback.of_hasPullback q j) (nerveEquiv.symm d)
  have he : fibreTo q j d = e.inv ≫ (fibre (pullback.snd q j) (nerveEquiv.symm d)).ι := by
    refine pullback.hom_ext ?_ ?_
    · rw [fibreTo, pullback.lift_fst, Category.assoc]
      exact (fibreIsoOfIsPullback_inv_ι _ _).symm
    · rw [fibreTo, pullback.lift_snd, Category.assoc]
      exact ((congrArg (e.inv ≫ ·) (fibre_ι_comp (pullback.snd q j) _)).trans
        (SSet.comp_const _ _)).symm
  have hid : ∀ {X Y : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X →
      mapHo f ⋙ mapHo g = 𝟭 _ := fun f g h => by
    rw [← mapHo_comp, h]
    exact HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [he, mapHo_comp]
  exact (isFibreModel_fibreHo (p := pullback.snd q j) d).comp_iso (mapHo e.inv) (mapHo e.hom)
    (hid _ _ e.inv_hom_id) (hid _ _ e.hom_inv_id)

variable {q j} {d d' d'' : D} {l : d ⟶ d'} {l' : d' ⟶ d''} {l'' : d ⟶ d''}
  {a : (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u}) _⦋0⦌}
  {b : (fibre q (j.app _ (nerveEquiv.symm d')) : SSet.{u}) _⦋0⦌}
  {c : (fibre q (j.app _ (nerveEquiv.symm d'')) : SSet.{u}) _⦋0⦌}
  (e : Edge a.1 b.1) (he : q.app _ e.edge = j.app _ (nerve.edgeMk l).edge)

/-- The edge of the pullback of an edge over the edge of an arrow. -/
noncomputable def liftEdge : Edge ((fibreTo q j d).app _ a) ((fibreTo q j d').app _ b) :=
  let x := (exists_app_of_isPullback (IsPullback.of_hasPullback q j) e.edge
    (nerve.edgeMk l).edge he).choose
  have hx := (exists_app_of_isPullback (IsPullback.of_hasPullback q j) e.edge
    (nerve.edgeMk l).edge he).choose_spec
  Edge.mk x
    (app_ext_of_isPullback (IsPullback.of_hasPullback q j)
      ((δ_naturality_apply _ 1 x).trans
        ((congrArg (Z.δ 1) hx.1).trans (e.src_eq.trans (fst_fibreTo_app q j d a).symm)))
      ((δ_naturality_apply _ 1 x).trans ((congrArg ((nerve D).δ 1) hx.2).trans
        ((nerve.edgeMk l).src_eq.trans (snd_fibreTo_app q j d a).symm))))
    (app_ext_of_isPullback (IsPullback.of_hasPullback q j)
      ((δ_naturality_apply _ 0 x).trans
        ((congrArg (Z.δ 0) hx.1).trans (e.tgt_eq.trans (fst_fibreTo_app q j d' b).symm)))
      ((δ_naturality_apply _ 0 x).trans ((congrArg ((nerve D).δ 0) hx.2).trans
        ((nerve.edgeMk l).tgt_eq.trans (snd_fibreTo_app q j d' b).symm))))

omit [InnerFibration q] in
/-- The image of the lifted edge in `Z`. -/
theorem fst_liftEdge : (pullback.fst q j).app _ (liftEdge e he).edge = e.edge :=
  (exists_app_of_isPullback (IsPullback.of_hasPullback q j) e.edge
    (nerve.edgeMk l).edge he).choose_spec.1

omit [InnerFibration q] in
/-- The image of the lifted edge in the category. -/
theorem snd_liftEdge :
    (pullback.snd q j).app _ (liftEdge e he).edge = ComposableArrows.mk₁ l :=
  (exists_app_of_isPullback (IsPullback.of_hasPullback q j) e.edge
    (nerve.edgeMk l).edge he).choose_spec.2

/-- **The arrow of an edge over the edge of an arrow.** -/
noncomputable def edgeArrow :
    (mapHo (fibreTo q j d)).obj (HomotopyCategory.mk a) ⟶
      (mapHo (fibreTo q j d')).obj (HomotopyCategory.mk b) :=
  HomotopyCategory.homMk (liftEdge e he).toTruncated

omit [InnerFibration q] in
/-- The arrow lies over `l`. -/
theorem isHomLift_edgeArrow : (indexFunctor (pullback.snd q j)).IsHomLift l (edgeArrow e he) :=
  isHomLift_homMk _ _ _ (snd_liftEdge e he)

/-- The arrow of a coCartesian edge is strongly cocartesian. -/
theorem isStronglyCocartesian_edgeArrow (hec : IsCoCartesianEdge q e.edge) :
    (indexFunctor (pullback.snd q j)).IsStronglyCocartesian l (edgeArrow e he) := by
  have := innerFibration_pullback_snd q j
  have := quasicategory_of_innerFibration (pullback.snd q j)
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk ?_ l (snd_liftEdge e he)
  exact IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q j)
    ((fst_liftEdge e he).symm ▸ hec)

omit [InnerFibration q] in
/-- A triangle over the triangle of two arrows gives a composite. -/
theorem edgeArrow_comp (e' : Edge b.1 c.1)
    (he' : q.app _ e'.edge = j.app _ (nerve.edgeMk l').edge) (e'' : Edge a.1 c.1)
    (he'' : q.app _ e''.edge = j.app _ (nerve.edgeMk l'').edge) (h : l ≫ l' = l'')
    (t : Edge.CompStruct e e' e'')
    (ht : q.app _ t.simplex =
      j.app (op ⦋2⦌) ((ComposableArrows.mk₂ l l' :) : (nerve D) _⦋2⦌)) :
    edgeArrow e he ≫ edgeArrow e' he' = edgeArrow e'' he'' := by
  subst h
  obtain ⟨x, hx₁, hx₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback q j) t.simplex
    (ComposableArrows.mk₂ l l' : (nerve D) _⦋2⦌) ht
  let s : Edge.CompStruct (liftEdge e he) (liftEdge e' he') (liftEdge e'' he'') :=
    Edge.CompStruct.mk x
      (app_ext_of_isPullback (IsPullback.of_hasPullback q j)
        ((δ_naturality_apply _ 2 x).trans ((congrArg (Z.δ 2) hx₁).trans
          (t.d₂.trans (fst_liftEdge e he).symm)))
        ((δ_naturality_apply _ 2 x).trans ((congrArg ((nerve D).δ 2) hx₂).trans
          ((nerve.δ₂_mk₂_eq l l').trans (snd_liftEdge e he).symm))))
      (app_ext_of_isPullback (IsPullback.of_hasPullback q j)
        ((δ_naturality_apply _ 0 x).trans ((congrArg (Z.δ 0) hx₁).trans
          (t.d₀.trans (fst_liftEdge e' he').symm)))
        ((δ_naturality_apply _ 0 x).trans ((congrArg ((nerve D).δ 0) hx₂).trans
          ((nerve.δ₀_mk₂_eq l l').trans (snd_liftEdge e' he').symm))))
      (app_ext_of_isPullback (IsPullback.of_hasPullback q j)
        ((δ_naturality_apply _ 1 x).trans ((congrArg (Z.δ 1) hx₁).trans
          (t.d₁.trans (fst_liftEdge e'' he'').symm)))
        ((δ_naturality_apply _ 1 x).trans ((congrArg ((nerve D).δ 1) hx₂).trans
          ((nerve.δ₁_mk₂_eq l l').trans (snd_liftEdge e'' he'').symm))))
  exact HomotopyCategory.homMk_comp_homMk s.toTruncated

omit [InnerFibration q] in
/-- An edge over an identity of the category is a map of the fibre. -/
theorem edgeArrow_map_ι {a' : (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u}) _⦋0⦌}
    (g : Edge a a')
    (hg : q.app _ (g.map (fibre q (j.app _ (nerveEquiv.symm d))).ι).edge =
      j.app _ (nerve.edgeMk (𝟙 d)).edge) :
    edgeArrow (g.map (fibre q (j.app _ (nerveEquiv.symm d))).ι) hg =
      (mapHo (fibreTo q j d)).map (HomotopyCategory.homMk g.toTruncated) := by
  refine congrArg (fun z => HomotopyCategory.homMk (Edge.toTruncated z)) (Edge.ext ?_) |>.trans
    (Truncated.mapHomotopyCategory_homMk _ _).symm
  refine app_ext_of_isPullback (IsPullback.of_hasPullback q j) ?_ ?_
  · refine (fst_liftEdge _ hg).trans ?_
    show _ = (fibreTo q j d ≫ pullback.fst q j).app (op ⦋1⦌) g.edge
    rw [fibreTo, pullback.lift_fst]
    rfl
  · refine (snd_liftEdge _ hg).trans ?_
    show _ = (fibreTo q j d ≫ pullback.snd q j).app (op ⦋1⦌) g.edge
    rw [fibreTo, pullback.lift_snd]
    exact (const_app_one_eq_mk₁_id d g.edge).symm

variable (l) in
/-- **A functor associated to the edge of an arrow gives natural cocartesian arrows.** -/
theorem exists_transportArrows
    {T : (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u}) ⟶
      fibre q (j.app _ (nerveEquiv.symm d'))}
    (hT : IsAssociatedFunctor q ((nerve.edgeMk l).map j) T) :
    ∃ τ : ∀ y, (mapHo (fibreTo q j d)).obj y ⟶ (mapHo (fibreTo q j d')).obj ((mapHo T).obj y),
      (∀ y, (indexFunctor (pullback.snd q j)).IsStronglyCocartesian l (τ y)) ∧
      ∀ {y y'} (m : y ⟶ y'), (mapHo (fibreTo q j d)).map m ≫ τ y' =
        τ y ≫ (mapHo (fibreTo q j d')).map ((mapHo T).map m) := by
  have := innerFibration_pullback_snd q j
  have := quasicategory_of_innerFibration (pullback.snd q j)
  obtain ⟨h, ⟨hb, hc⟩, h₀, h₁⟩ := hT
  let f : (Δ[1] : SSet.{u}) ⟶ nerve D := SSet.yonedaEquiv.symm (nerve.edgeMk l).edge
  have hf : f ≫ j = SSet.yonedaEquiv.symm ((nerve.edgeMk l).map j).edge :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg (j.app _) (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm))
  let H : (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u}) ⊗ Δ[1] ⟶ pullback q j :=
    pullback.lift h (snd _ _ ≫ f) (by rw [Category.assoc, hf, hb])
  have H₀ : ι₀ ≫ H = fibreTo q j d := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, h₀, fibreTo, pullback.lift_fst])
    (by
      rw [Category.assoc, pullback.lift_snd, fibreTo, pullback.lift_snd]
      exact (ι₀_snd_yonedaEquiv_symm _).trans (congrArg SSet.const (nerve.edgeMk l).src_eq))
  have H₁ : ι₁ ≫ H = T ≫ fibreTo q j d' := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, h₁, Category.assoc, fibreTo, pullback.lift_fst])
    (by
      rw [Category.assoc, pullback.lift_snd, Category.assoc, fibreTo, pullback.lift_snd]
      exact ((ι₁_snd_yonedaEquiv_symm _).trans (congrArg SSet.const
        (nerve.edgeMk l).tgt_eq)).trans (SSet.comp_const _ _).symm)
  let η := homotopyHo H H₀ H₁
  refine ⟨fun y => η.app y, fun y => ?_, fun m => (η.naturality m).trans ?_⟩
  case refine_2 =>
    exact congrArg (η.app _ ≫ ·)
      (Functor.congr_hom (mapHo_comp T (fibreTo q j d')) m |>.trans
        ((Category.id_comp _).trans (Category.comp_id _)))
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk (e := MapEdge.component H H₀ H₁ y) ?_ l ?_
  · refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q j) ?_
    refine cast (congrArg (IsCoCartesianEdge q) ?_) (hc y)
    show SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ h) = (pullback.fst q j).app _
      (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst]
  · show (pullback.snd q j).app _ (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_snd, lift_snd_assoc,
      Category.id_comp]
    exact Equiv.apply_symm_apply _ _

end InfinityCat
