import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.CoCartesianDescent
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Restriction of a commutative module to a left action

A module over a symmetric monoidal infinity-category, restricted along the cut functor, is left
tensored over the underlying monoidal infinity-category.

## Main results

* `InfinityCat.IsIsofibration.of_isPullback`: isofibrations are stable under base change along
  maps of quasicategories.
* `InfinityCat.IsCommutativeModule.isLeftTensored`: the restriction is left tensored.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- An edge of an inner fibration of quasicategories that is coCartesian over an invertible edge
has a left inverse that is again coCartesian, over the given inverse. -/
theorem IsCoCartesianEdge.exists_left_inverse_over {X S : SSet.{u}} {p : X ⟶ S}
    [hp : InnerFibration p] [Quasicategory S] {x y : X _⦋0⦌} (e : Edge x y)
    (he : IsCoCartesianEdge p e.edge) {g : Edge (p.app _ y) (p.app _ x)}
    (s : Edge.CompStruct (e.map p) g (Edge.id (p.app _ x))) :
    ∃ g' : Edge y x, p.app _ g'.edge = g.edge ∧ IsCoCartesianEdge p g'.edge ∧
      Nonempty (Edge.CompStruct e g' (Edge.id x)) := by
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := he.exists_two_simplex (Edge.id x).edge
    ((Edge.id x).src_eq.trans e.src_eq.symm) s.simplex s.d₂
    (s.d₁.trans (by rw [Edge.id_edge, Edge.id_edge, σ_naturality_apply]))
  refine ⟨Edge.mk (X.δ 0 τ) ?_ ?_, ?_, ?_, ⟨Edge.CompStruct.mk τ hτ₂ rfl hτ₁⟩⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans e.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans (Edge.id x).tgt_eq)
  · change p.app _ (X.δ 0 τ) = _
    rw [δ_naturality_apply, hτ, s.d₀]
  · refine IsCoCartesianEdge.second_of_triangle hp τ (hτ₂ ▸ he) (hτ₁ ▸ ?_)
    exact isCoCartesianEdge_of_isInvertibleEdge hp (Edge.id x)
      ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩

/-- An edge of an inner fibration of quasicategories that is coCartesian over an invertible edge
is invertible. -/
theorem IsCoCartesianEdge.invStruct_of_invStruct_map {X S : SSet.{u}} {p : X ⟶ S}
    [InnerFibration p] [Quasicategory S] {x y : X _⦋0⦌} (e : Edge x y)
    (he : IsCoCartesianEdge p e.edge) (h : Nonempty (e.map p).InvStruct) :
    Nonempty e.InvStruct := by
  have : Quasicategory X := SSet.quasicategory_of_innerFibration p
  obtain ⟨I⟩ := h
  obtain ⟨g, hg, hgc, ⟨s⟩⟩ := he.exists_left_inverse_over e I.homInvId
  obtain ⟨f', -, -, ⟨t⟩⟩ := hgc.exists_left_inverse_over g (g := e.map p)
    (Edge.CompStruct.mk I.invHomId.simplex (I.invHomId.d₂.trans hg.symm) I.invHomId.d₀
      I.invHomId.d₁)
  refine nonempty_invStruct_of_isIso_homMk e ?_
  have hg' := (isInvertibleEdge_iff_isIso_homMk g).1 (isInvertibleEdge_of_left_right g t s)
  have hs := (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  rw [(IsIso.eq_inv_of_inv_hom_id hs : Truncated.HomotopyCategory.homMk e.toTruncated = inv _)]
  infer_instance

/-- A base change of an isofibration along a map out of a quasicategory is an isofibration. -/
theorem IsIsofibration.of_isPullback {X' X S' S : SSet.{u}} {t : X' ⟶ X} {F' : X' ⟶ S'}
    {F : X ⟶ S} {g : S' ⟶ S} (hF : IsIsofibration F) (sq : IsPullback t F' F g)
    [Quasicategory S'] : IsIsofibration F' := by
  obtain ⟨-, hS, hi, hlift⟩ := hF
  have hi' : InnerFibration F' := Straightening.innerFibration_of_isPullback sq hi
  refine ⟨SSet.quasicategory_of_innerFibration F', inferInstance, hi', fun x y f hf => ?_⟩
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (a : X'.obj Δ),
      F.app Δ (t.app Δ a) = g.app Δ (F'.app Δ a) :=
    fun Δ a => congrArg (fun φ => φ.app Δ a) sq.w
  obtain ⟨I⟩ := hf
  obtain ⟨z, e, ⟨J⟩, hFe⟩ := hlift (t.app _ x) (g.app _ y)
    (Edge.mk (g.app _ f.edge) ((f.map g).src_eq.trans (hw _ x).symm) (f.map g).tgt_eq)
    ⟨(I.map g).ofEq rfl⟩
  have he : IsCoCartesianEdge F e.edge := isCoCartesianEdge_of_isInvertibleEdge hi e
    ⟨J.ofEq rfl⟩
  obtain ⟨e', he't, he'F⟩ := exists_app_of_isPullback sq e.edge f.edge hFe
  have hsrc : X'.δ 1 e' = x := by
    apply app_ext_of_isPullback sq
    · rw [δ_naturality_apply, he't, e.src_eq]
    · rw [δ_naturality_apply, he'F, f.src_eq]
  refine ⟨_, Edge.mk e' hsrc rfl, ?_, he'F⟩
  exact IsCoCartesianEdge.invStruct_of_invStruct_map _
    (IsCoCartesianEdge.of_isPullback sq (he't.symm ▸ he)) ⟨I.ofEq he'F.symm⟩

/-- A functor associated to the image of an edge gives one associated to the edge, through
isomorphisms of the fibres over named vertices. -/
theorem exists_isAssociatedFunctor_of_isPullback_named {X' X S' S : SSet.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' p g) {a b : S' _⦋0⦌}
    (f : Edge a b) {v w : S _⦋0⦌} (φ : Edge v w) (ha : g.app _ a = v) (hb : g.app _ b = w)
    (hf : g.app _ f.edge = φ.edge) {F : (fibre p v : SSet.{u}) ⟶ fibre p w}
    (hF : IsAssociatedFunctor p φ F) :
    ∃ (e : (fibre p' a : SSet.{u}) ≅ fibre p v) (e' : (fibre p' b : SSet.{u}) ≅ fibre p w),
      e.hom ≫ (fibre p v).ι = (fibre p' a).ι ≫ t ∧
        e'.hom ≫ (fibre p w).ι = (fibre p' b).ι ≫ t ∧
          IsAssociatedFunctor p' f (e.hom ≫ F ≫ e'.inv) := by
  subst ha hb
  obtain rfl : f.map g = φ := Edge.ext hf
  exact ⟨_, _, fibreIsoOfIsPullback_hom_ι sq a, fibreIsoOfIsPullback_hom_ι sq b,
    hF.of_isPullback sq f⟩

variable {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)

/-- The comparison of the two bases of the restriction along the cut functor. -/
noncomputable abbrev restrictionBase :
    pullback q (NDelta.cut.{u} 1) ⟶ pullback q (NMarked.collapse.{u} (ι := Unit)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ NMarked.cut) (by
    rw [Category.assoc, NMarked.cut_collapse, pullback.condition])

/-- The restriction along the cut functor is the base change of the map to the fibre product of
the bases. -/
theorem isPullback_restriction (h : r ≫ q = s ≫ NMarked.collapse) :
    IsPullback (pullback.fst s NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q s r h) (pullback.lift r s h)
      (restrictionBase q) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd q (NDelta.cut.{u} 1))
    (v₂₂ := pullback.snd q NMarked.collapse) (h₃₁ := NMarked.cut) ?_ ?_ ?_
  · rw [commutativeModuleRestrictionToMonoidal, pullback.lift_snd, pullback.lift_snd]
    exact IsPullback.of_hasPullback s NMarked.cut.{u}
  · apply pullback.hom_ext
    · simp only [commutativeModuleRestrictionToMonoidal, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
    · simp only [commutativeModuleRestrictionToMonoidal, Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc]
      exact pullback.condition
  · refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback q NMarked.collapse)
    rw [pullback.lift_fst, NMarked.cut_collapse]
    exact IsPullback.of_hasPullback q (NDelta.cut.{u} 1)

/-- The last vertex of an interval goes to forgetting all points. -/
theorem map_cut_lastVertexEdge (n : ℕ) :
    NMarked.cut.{u}.app _ (NDelta.lastVertexEdge n).edge =
      (NMarked.forgetEdge Unit (DeltaN.numCells fun _ : Fin 1 => ⦋n⦌)).edge := by
  let f : DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋n⦌ :=
    fun _ => SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)
  refine (nerveMap_app_mk₁ MarkedFin.cut f.op).trans ?_
  refine congrArg ComposableArrows.mk₁ ?_
  funext i
  change MarkedFin.cutPos f _ = MarkedPos.base
  rw [MarkedFin.cutPos]
  split
  · rename_i d _
    exact (d 0).elim0
  · rw [if_neg]
    exact not_le.2 (Fin.castSucc_lt_last _)

/-- A functor associated to an edge gives one associated to its image, through isomorphisms of
the fibres over named vertices. -/
theorem exists_isAssociatedFunctor_app_of_isPullback {X' X S' S : SSet.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' p g)
    (hp : IsCoCartesianFibration p) {a b : S' _⦋0⦌} (f : Edge a b) {v w : S _⦋0⦌}
    (φ : Edge v w) (hf : g.app _ f.edge = φ.edge)
    (e : (fibre p' a : SSet.{u}) ≅ fibre p v) (he : e.hom ≫ (fibre p v).ι = (fibre p' a).ι ≫ t)
    (e' : (fibre p' b : SSet.{u}) ≅ fibre p w) (he' : e'.hom ≫ (fibre p w).ι = (fibre p' b).ι ≫ t)
    (ha : g.app _ a = v) (hb : g.app _ b = w)
    {F : (fibre p' a : SSet.{u}) ⟶ fibre p' b} (hF : IsAssociatedFunctor p' f F) :
    IsAssociatedFunctor p φ (e.inv ≫ F ≫ e'.hom) := by
  subst ha hb
  obtain rfl : f.map g = φ := Edge.ext hf
  obtain rfl : e = fibreIsoOfIsPullback sq a :=
    Iso.ext ((cancel_mono (fibre p _).ι).1 (he.trans (fibreIsoOfIsPullback_hom_ι sq a).symm))
  obtain rfl : e' = fibreIsoOfIsPullback sq b :=
    Iso.ext ((cancel_mono (fibre p _).ι).1 (he'.trans (fibreIsoOfIsPullback_hom_ι sq b).symm))
  exact hF.of_isPullback_of_forall sq
    (fun x hx => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sq x).2 hx) f

namespace IsCommutativeModule

variable {q s r} (h : IsCommutativeModule q s r)

include h

/-- A module, restricted along the cut functor, is left tensored over the underlying monoidal
infinity-category. -/
theorem isLeftTensored : IsLeftTensored (associativeMonoidal q)
    (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) where
  isDeltaMonoidal := @isDeltaMonoidal_associativeMonoidal _ q h.isSymmetricMonoidal
  isIsofibration := by
    have : InnerFibration (pullback.snd q (NDelta.cut.{u} 1)) :=
      Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        h.isSymmetricMonoidal.isCoCartesianFibration.1
    have : Quasicategory (NDelta.{u} 1) :=
      inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
    have : Quasicategory (associativeMonoidalTotal q) :=
      SSet.quasicategory_of_innerFibration (pullback.snd q (NDelta.cut.{u} 1))
    exact h.isIsofibration.of_isPullback (isPullback_restriction q s r h.comp_eq)
  isCoCartesianFibration := by
    rw [commutativeModuleRestrictionToMonoidal, associativeMonoidal, pullback.lift_snd]
    exact h.isCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
  isCoCartesianEdge_map e he := by
    rw [commutativeModuleRestrictionToMonoidal, associativeMonoidal, pullback.lift_snd] at he
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) ?_
    have := h.isCoCartesianEdge_map _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      h.isCoCartesianFibration (IsPullback.of_hasPullback s NMarked.cut.{u}) e).2 he)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ r) (op ⦋1⦌)) e).symm ▸ this
  segal n := by
    obtain ⟨F, hF, hE⟩ := h.segal (DeltaN.numCells fun _ : Fin 1 => ⦋n⦌)
    have sq : IsPullback (pullback.fst s NMarked.cut.{u})
        (commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q) s
        NMarked.cut := by
      rw [commutativeModuleRestrictionToMonoidal, associativeMonoidal, pullback.lift_snd]
      exact IsPullback.of_hasPullback _ _
    have sqq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
    obtain ⟨e, e', he, -, hF'⟩ := exists_isAssociatedFunctor_of_isPullback_named sq
      (NDelta.lastVertexEdge n) (NMarked.forgetEdge Unit _) (ComposableArrows.ext₀ rfl)
      (ComposableArrows.ext₀ rfl) (map_cut_lastVertexEdge n) hF
    refine ⟨_, hF', ?_⟩
    obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sqq
      (s := NDelta.pt fun _ : Fin 1 => ⦋n⦌)
      (v := NMarked.collapse.app _ (NMarked.pt (DeltaN.numCells fun _ : Fin 1 => ⦋n⦌)))
      (ComposableArrows.ext₀ rfl)
    have key : fibreMap (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) rfl
        (NDelta.pt fun _ : Fin 1 => ⦋n⦌) =
          e.hom ≫ fibreMapOver NMarked.collapse r h.comp_eq _ ≫ e₁.inv := by
      refine Eq.trans ((Iso.eq_comp_inv e₁).2 ((cancel_mono (fibre q _).ι).1 ?_))
        (Category.assoc _ _ _)
      refine ((Category.assoc _ _ _).trans (congrArg (fibreMap
        (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) rfl
          (NDelta.pt fun _ : Fin 1 => ⦋n⦌) ≫ ·) he₁)).trans ?_
      refine Eq.trans ?_ (Category.assoc e.hom
        (fibreMapOver NMarked.collapse r h.comp_eq _) (fibre q _).ι).symm
      refine Eq.trans ?_ (congrArg (e.hom ≫ ·) (Subcomplex.lift_ι _ _)).symm
      refine Eq.trans ?_ ((congrArg (· ≫ r) he).symm.trans (Category.assoc _ _ _))
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst q (NDelta.cut.{u} 1))
        (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).trans ?_))
      exact congrArg ((fibre _ _).ι ≫ ·) (pullback.lift_fst _ _ _)
    have := hE.iso_comp_iso e (tensorIso e₁.symm e'.symm)
    refine Eq.mpr (congrArg IsEquivalence
      ((congrArg (fun φ => lift φ (e.hom ≫ F ≫ e'.inv)) key).trans ?_)) this
    exact ((congrArg (e.hom ≫ ·) (lift_map _ _ _ _)).trans (comp_lift _ _ _)).symm

end IsCommutativeModule

end InfinityCat
