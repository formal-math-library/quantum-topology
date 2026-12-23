import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Comparison functors of strict pullbacks of quasi-categories

A pullback square of simplicial sets gives a pullback square of exponentials for every `A`, so its
comparison functor on homotopy categories is bijective on objects. When it lies over a cospan of
quasi-categories whose right leg is an inner fibration, an arrow of `E` and an arrow of `F` with
one class in `B` lift to an arrow of the corner, which is invertible as soon as its two images are:
the comparison functor is full and conservative.

## Main results

* `ComplementaryLemmas.WeakPullback.quasicategory_corner`: the corner is a quasi-category.
* `ComplementaryLemmas.WeakPullback.existsUnique_obj`: the bijection on objects.
* `ComplementaryLemmas.WeakPullback.exists_hom`: fullness.
* `ComplementaryLemmas.WeakPullback.isIso_hom`: conservativity.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits
  Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory)
open SSet.Truncated (mapHomotopyCategory)

namespace FoundationalLemmas.WeakPullback

/-- The functor of homotopy categories of a map. -/
noncomputable abbrev mapHo {X Y : SSet.{u}} (f : X ⟶ Y) :
    ((truncation 2).obj X).HomotopyCategory ⥤ ((truncation 2).obj Y).HomotopyCategory :=
  mapHomotopyCategory ((truncation 2).map f)

variable {P E F B : SSet.{u}} {p : E ⟶ B} {q : F ⟶ B} {π₁ : P ⟶ E} {π₂ : P ⟶ F}

/-- An edge of `F` over an edge homotopic to a given one is homotopic to an edge over the given
one, for an inner fibration `q`. -/
theorem exists_homotopic_lift [Quasicategory B] [Quasicategory F] (hq : InnerFibration q)
    {y y' : F _⦋0⦌} (v : Edge y y') (b : Edge (q.app _ y) (q.app _ y'))
    (h : HomotopyCategory.homMk (v.map q).toTruncated = HomotopyCategory.homMk b.toTruncated) :
    ∃ v' : Edge y y', q.app _ v'.edge = b.edge ∧
      HomotopyCategory.homMk v'.toTruncated = HomotopyCategory.homMk v.toTruncated := by
  obtain ⟨s⟩ := (InfinityCat.homotopicL_of_homMk_eq h :
    Nonempty (Truncated.Edge.CompStruct _ _ _))
  let σ : Edge.CompStruct (v.map q) (Edge.id (q.app _ y')) b := Edge.CompStruct.ofTruncated s
  have w : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm v.edge =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm (Edge.id y').edge := by
    rw [δ_comp_yonedaEquiv_symm, δ_comp_yonedaEquiv_symm, v.tgt_eq, (Edge.id y').src_eq]
  let σ₀ := horn₂₁.isPushout.desc (yonedaEquiv.symm v.edge) (yonedaEquiv.symm (Edge.id y').edge) w
  have e₂ : horn.ι (1 : Fin 3) 2 (by decide) ≫ σ₀ = yonedaEquiv.symm v.edge :=
    horn₂₁.isPushout.inl_desc _ _ _
  have e₀ : horn.ι (1 : Fin 3) 0 (by decide) ≫ σ₀ = yonedaEquiv.symm (Edge.id y').edge :=
    horn₂₁.isPushout.inr_desc _ _ _
  have sq : CommSq σ₀ Λ[2, 1].ι q (yonedaEquiv.symm σ.simplex) := ⟨by
    refine horn₂₁.isPushout.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) e₂)).trans ?_
      rw [← Category.assoc, horn.ι_ι, δ_comp_yonedaEquiv_symm, σ.d₂, yonedaEquiv_symm_comp]
      rfl
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) e₀)).trans ?_
      rw [← Category.assoc, horn.ι_ι, δ_comp_yonedaEquiv_symm, σ.d₀, yonedaEquiv_symm_comp]
      exact congrArg _ (σ_naturality_apply q 0 y')⟩
  have := hq
  have := hq.mem Λ[2, 1].ι (horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let T : F _⦋2⦌ := yonedaEquiv sq.lift
  have t₂ : F.δ 2 T = v.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc,
      sq.fac_left, e₂, Equiv.apply_symm_apply]
  have t₀ : F.δ 0 T = (Edge.id y').edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc,
      sq.fac_left, e₀, Equiv.apply_symm_apply]
  have tq : q.app _ T = σ.simplex := by
    rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  let v' : Edge y y' := Edge.mk (F.δ 1 T)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T).symm.trans
      ((congrArg (F.δ 1) t₂).trans v.src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl T).trans
      ((congrArg (F.δ 0) t₀).trans (Edge.id y').tgt_eq))
  refine ⟨v', ?_, ?_⟩
  · change q.app _ (F.δ 1 T) = b.edge
    exact (δ_naturality_apply q 1 T).trans ((congrArg (B.δ 1) tq).trans σ.d₁)
  · let c : Edge.CompStruct v (Edge.id y') v' := Edge.CompStruct.mk T t₂ t₀ rfl
    refine (HomotopyCategory.homMk_comp_homMk c.toTruncated).symm.trans ?_
    exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- **Fullness**: in a pullback square along an inner fibration of quasi-categories, an arrow of
`E` and an arrow of `F` with one class in `B` are the images of one arrow of the corner. -/
theorem exists_arrow_lift [Quasicategory E] [Quasicategory B] [Quasicategory F]
    (hq : InnerFibration q) (sq : IsPullback π₁ π₂ p q)
    {z z' : ((truncation 2).obj P).HomotopyCategory} (u : (mapHo π₁).obj z ⟶ (mapHo π₁).obj z')
    (v : (mapHo π₂).obj z ⟶ (mapHo π₂).obj z')
    (h : Arrow.mk ((mapHo p).map u) = Arrow.mk ((mapHo q).map v)) :
    ∃ w : z ⟶ z', (mapHo π₁).map w = u ∧ (mapHo π₂).map w = v := by
  obtain ⟨a, rfl⟩ := z.mk_surjective
  obtain ⟨a', rfl⟩ := z'.mk_surjective
  obtain ⟨eu, rfl⟩ :=
    InfinityCat.TwoCells.exists_homMk_eq (E := E) (x := π₁.app _ a) (y := π₁.app _ a') u
  obtain ⟨ev, rfl⟩ :=
    InfinityCat.TwoCells.exists_homMk_eq (E := F) (x := π₂.app _ a) (y := π₂.app _ a') v
  have w₀ : ∀ c : P _⦋0⦌, p.app _ (π₁.app _ c) = q.app _ (π₂.app _ c) :=
    fun c => congrArg (fun g : P ⟶ B => g.app (op ⦋0⦌) c) sq.w
  let b : Edge (q.app _ (π₂.app _ a)) (q.app _ (π₂.app _ a')) :=
    Edge.mk (p.app _ eu.edge) ((eu.map p).src_eq.trans (w₀ a)) ((eu.map p).tgt_eq.trans (w₀ a'))
  have hb : HomotopyCategory.homMk (ev.map q).toTruncated =
      HomotopyCategory.homMk b.toTruncated := by
    refine (Arrow.mk_inj _ _).1 (Eq.trans ?_ ((InfinityCat.TwoCells.eqToHom_homMk_eqToHom
      (eu.map p).toTruncated b.toTruncated rfl (congrArg _ (w₀ a).symm)
      (congrArg _ (w₀ a'))).symm ▸ ((Arrow.mk_eq_mk_iff _ _).2
        ⟨_, congrArg HomotopyCategory.mk (w₀ a').symm, rfl⟩).symm))
    exact h.symm
  obtain ⟨v', hv', hvv⟩ := exists_homotopic_lift hq ev b hb
  obtain ⟨x, hx₁, hx₂⟩ := InfinityCat.exists_app_of_isPullback sq eu.edge v'.edge hv'.symm
  let e : Edge a a' := Edge.mk x
    (InfinityCat.app_ext_of_isPullback sq
      ((δ_naturality_apply _ 1 x).trans ((congrArg (E.δ 1) hx₁).trans eu.src_eq))
      ((δ_naturality_apply _ 1 x).trans ((congrArg (F.δ 1) hx₂).trans v'.src_eq)))
    (InfinityCat.app_ext_of_isPullback sq
      ((δ_naturality_apply _ 0 x).trans ((congrArg (E.δ 0) hx₁).trans eu.tgt_eq))
      ((δ_naturality_apply _ 0 x).trans ((congrArg (F.δ 0) hx₂).trans v'.tgt_eq)))
  exact ⟨HomotopyCategory.homMk e.toTruncated,
    congrArg (fun t : Edge _ _ => HomotopyCategory.homMk t.toTruncated)
      (Edge.ext hx₁ : e.map π₁ = eu),
    (congrArg (fun t : Edge _ _ => HomotopyCategory.homMk t.toTruncated)
      (Edge.ext hx₂ : e.map π₂ = v')).trans hvv⟩

/-- **Conservativity**: in a pullback square along an inner fibration of quasi-categories, an
arrow of the corner with invertible images is invertible. -/
theorem isIso_of_isIso_map [Quasicategory E] [Quasicategory B] [Quasicategory F]
    (hq : InnerFibration q) (sq : IsPullback π₁ π₂ p q)
    {z z' : ((truncation 2).obj P).HomotopyCategory} (w : z ⟶ z')
    (h₁ : IsIso ((mapHo π₁).map w)) (h₂ : IsIso ((mapHo π₂).map w)) : IsIso w := by
  have hπ : InnerFibration π₁ :=
    InfinityCat.Straightening.innerFibration_of_isPullback sq.flip hq
  have : Quasicategory P := have := hπ; quasicategory_of_innerFibration π₁
  obtain ⟨a, rfl⟩ := z.mk_surjective
  obtain ⟨a', rfl⟩ := z'.mk_surjective
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := P) (x := a) (y := a') w
  have hco : InfinityCat.IsCoCartesianEdge π₁ e.edge :=
    InfinityCat.IsCoCartesianEdge.of_isPullback sq.flip
      (InfinityCat.isCoCartesianEdge_of_isInvertibleEdge hq (e.map π₂)
        ((isInvertibleEdge_iff_isIso_homMk _).2 h₂))
  exact (isInvertibleEdge_iff_isIso_homMk e).1
    (hco.isInvertibleEdge_of_base hπ e ((isInvertibleEdge_iff_isIso_homMk (e.map π₁)).2 h₁))

/-- The exponentials of a pullback square of simplicial sets form a pullback square. -/
theorem isPullback_sHom (A : SSet.{u}) (sq : IsPullback π₁ π₂ p q) :
    IsPullback (eHomWhiskerLeft SSet A π₁) (eHomWhiskerLeft SSet A π₂) (eHomWhiskerLeft SSet A p)
      (eHomWhiskerLeft SSet A q) :=
  sq.map (ihom A)

end FoundationalLemmas.WeakPullback

namespace ComplementaryLemmas.WeakPullback

open FoundationalLemmas.WeakPullback

variable {P E F B : SSet.{u}} {p : E ⟶ B} {q : F ⟶ B} {π₁ : P ⟶ E} {π₂ : P ⟶ F}

/-- The corner of a pullback square is a quasi-category when the left leg has a quasi-category as
its source and the right leg is an inner fibration. -/
theorem quasicategory_corner [Quasicategory E] (hq : InnerFibration q)
    (sq : IsPullback π₁ π₂ p q) : Quasicategory P :=
  have : InnerFibration π₁ := InfinityCat.Straightening.innerFibration_of_isPullback sq.flip hq
  quasicategory_of_innerFibration π₁

/-- **The bijection on objects**, in every pullback square of simplicial sets. -/
theorem existsUnique_obj (sq : IsPullback π₁ π₂ p q) (A : SSet.{u})
    (x : hoFunctor.obj (sHom A E)) (y : hoFunctor.obj (sHom A F))
    (hxy : (hoEHomMap A p).obj x = (hoEHomMap A q).obj y) :
    ∃! z, (hoEHomMap A π₁).obj z = x ∧ (hoEHomMap A π₂).obj z = y := by
  obtain ⟨a, rfl⟩ := x.mk_surjective
  obtain ⟨b, rfl⟩ := y.mk_surjective
  have hab : (eHomWhiskerLeft SSet A p).app _ a = (eHomWhiskerLeft SSet A q).app _ b :=
    congrArg (fun t : ((truncation 2).obj (sHom A B)).HomotopyCategory => t.as.as) hxy
  obtain ⟨c, hc₁, hc₂⟩ :=
    InfinityCat.exists_app_of_isPullback (isPullback_sHom A sq) a b hab
  refine ⟨HomotopyCategory.mk c, ⟨congrArg
      (fun t => HomotopyCategory.mk (V := (truncation 2).obj (sHom A E)) t) hc₁,
    congrArg (fun t => HomotopyCategory.mk (V := (truncation 2).obj (sHom A F)) t) hc₂⟩,
    fun z' hz' => ?_⟩
  obtain ⟨c', rfl⟩ := z'.mk_surjective
  refine congrArg HomotopyCategory.mk (InfinityCat.app_ext_of_isPullback (isPullback_sHom A sq)
    (Eq.trans ?_ hc₁.symm) (Eq.trans ?_ hc₂.symm))
  · exact congrArg (fun t : ((truncation 2).obj (sHom A E)).HomotopyCategory => t.as.as) hz'.1
  · exact congrArg (fun t : ((truncation 2).obj (sHom A F)).HomotopyCategory => t.as.as) hz'.2

/-- Maps into a quasi-category form a quasi-category. -/
theorem quasicategory_sHom (A X : SSet.{u}) [Quasicategory X] : Quasicategory (sHom A X) :=
  inferInstanceAs (Quasicategory ((ihom A).obj X))

/-- **Fullness** at every `A`, along an inner fibration. -/
theorem exists_hom [Quasicategory E] [Quasicategory B] [Quasicategory F] (hq : InnerFibration q)
    (sq : IsPullback π₁ π₂ p q) (A : SSet.{u}) {z z' : hoFunctor.obj (sHom A P)}
    (u : (hoEHomMap A π₁).obj z ⟶ (hoEHomMap A π₁).obj z')
    (v : (hoEHomMap A π₂).obj z ⟶ (hoEHomMap A π₂).obj z')
    (h : Arrow.mk ((hoEHomMap A p).map u) = Arrow.mk ((hoEHomMap A q).map v)) :
    ∃ w : z ⟶ z', (hoEHomMap A π₁).map w = u ∧ (hoEHomMap A π₂).map w = v :=
  have := quasicategory_sHom A E
  have := quasicategory_sHom A B
  have := quasicategory_sHom A F
  exists_arrow_lift (inferInstance : InnerFibration ((ihom A).map q)) (isPullback_sHom A sq) u v h

/-- **Conservativity** at every `A`, along an inner fibration. -/
theorem isIso_hom [Quasicategory E] [Quasicategory B] [Quasicategory F] (hq : InnerFibration q)
    (sq : IsPullback π₁ π₂ p q) (A : SSet.{u}) {z z' : hoFunctor.obj (sHom A P)} (w : z ⟶ z')
    (hu : IsIso ((hoEHomMap A π₁).map w)) (hv : IsIso ((hoEHomMap A π₂).map w)) : IsIso w :=
  have := quasicategory_sHom A E
  have := quasicategory_sHom A B
  have := quasicategory_sHom A F
  isIso_of_isIso_map (inferInstance : InnerFibration ((ihom A).map q)) (isPullback_sHom A sq)
    w hu hv

end ComplementaryLemmas.WeakPullback
