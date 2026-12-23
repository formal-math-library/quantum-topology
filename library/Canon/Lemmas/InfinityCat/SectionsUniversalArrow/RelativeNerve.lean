import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFaces
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.SectionsUniversalArrow.Universal
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# Universal arrows of coCartesian sections of relative nerves

Let `μ : F ⟶ G` be a transformation of diagrams of quasicategories and `m` a compatible system of
objects of the values of `G`, as a section of the relative nerve with degenerate last values.  If
each `m i` has a universal arrow to `μ i` and these stay universal along the arrows of the index
category, the section has a universal arrow to the map of coCartesian sections: partial left
adjoints pass to limits of categories.

## Main results

* `InfinityCat.RelativeNerve.exists_isUniversalArrow_nerveMapNat`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.Monadicity
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat.RelativeNerve

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}}

/-- The chain of an edge over a morphism. -/
theorem map_homEdge {c : ComposableArrows I 1} {i j : I} {f : i ⟶ j} (hc : c = homEdge f)
    (hi : c.obj 0 = i) (hj : c.obj (Fin.last 1) = j) (h : (0 : Fin 2) ≤ Fin.last 1) :
    c.map (homOfLE h) = eqToHom hi ≫ f ≫ eqToHom hj.symm := by
  subst hc
  cases hi
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The chain from the last object to itself. -/
theorem map_last {n : ℕ} (c : ComposableArrows I n) {l : Fin (n + 1)} (hl : l = Fin.last n) {j : I}
    (hj : c.obj (Fin.last n) = j) (hj' : c.obj l = j) (h : l ≤ Fin.last n) :
    c.map (homOfLE h) = eqToHom hj' ≫ 𝟙 j ≫ eqToHom hj.symm := by
  subst hl
  cases hj
  exact (c.map_id _).trans (by simp)

/-- An edge of the nerve between the vertices of two objects is a morphism between them. -/
theorem exists_homEdge {k k' : (nerve I) _⦋0⦌} (e : Edge k k') :
    ∃ (i j : I) (f : i ⟶ j), k = objVertex i ∧ k' = objVertex j ∧ e.edge = homEdge f := by
  let c : ComposableArrows I 1 := e.edge
  exact ⟨_, _, c.hom, e.src_eq.symm.trans (ComposableArrows.ext₀ rfl),
    e.tgt_eq.symm.trans (ComposableArrows.ext₀ rfl),
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

variable (F) in
/-- The fibre of a relative nerve over an object, as the value there. -/
theorem exists_fibreIso (i : I) :
    ∃ Φ : F.obj i ≅ (fibre (Export.relativeNerve.proj F) (objVertex i) : SSet.{u}),
      Φ.hom ≫ (fibre (Export.relativeNerve.proj F) (objVertex i)).ι = valueIncl F i :=
  ⟨fibreValueIso F (𝟙 (nerve I)) i, rfl⟩

/-- A universal arrow to a value of a transformation is one to the map of fibres. -/
theorem isUniversalArrow_fibreMap (hF : ∀ i, Quasicategory (F.obj i))
    (hG : ∀ i, Quasicategory (G.obj i)) (μ : F ⟶ G) {i : I} {m : (G.obj i) _⦋0⦌}
    {z : (F.obj i) _⦋0⦌} {a : Edge m ((μ.app i).app _ z)} (ha : IsUniversalArrow (μ.app i) a)
    {c : (fibre (Export.relativeNerve.proj G) (objVertex i) : SSet.{u}) _⦋0⦌}
    {x : (fibre (Export.relativeNerve.proj F) (objVertex i) : SSet.{u}) _⦋0⦌}
    (hc : c.1 = (valueIncl G i).app _ m) (hx : x.1 = (valueIncl F i).app _ z)
    (a' : Edge c ((fibreMap (nerveMapNat μ) (nerveMapNat_proj μ) (objVertex i)).app _ x))
    (h : a'.edge.1 = (valueIncl G i).app _ a.edge) :
    IsUniversalArrow (fibreMap (nerveMapNat μ) (nerveMapNat_proj μ) (objVertex i)) a' := by
  have := hF i
  have := hG i
  have := innerFibration_proj F hF
  have := innerFibration_proj G hG
  obtain ⟨Φ, hΦ⟩ := exists_fibreIso F i
  obtain ⟨Ψ, hΨ⟩ := exists_fibreIso G i
  have hsq : Φ.hom ≫ fibreMap (nerveMapNat μ) (nerveMapNat_proj μ) (objVertex i) =
      μ.app i ≫ Ψ.hom := by
    rw [← cancel_mono (fibre _ _).ι, Category.assoc, fibreMap, Subcomplex.lift_ι,
      reassoc_of% hΦ, valueIncl_nerveMapNat, Category.assoc, hΨ]
  let b := (a.map Ψ.hom).ofEq rfl
    (ConcreteCategory.congr_hom (NatTrans.congr_app hsq.symm (op ⦋0⦌)) z :)
  refine (ha.of_isos Φ Ψ hsq b rfl).of_endpoints_eq ?_ ?_ a' ?_
  · exact Subtype.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app hΨ _) m :).trans hc.symm)
  · exact Subtype.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app hΦ _) z :).trans hx.symm)
  · exact Subtype.ext
      (h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ _) a.edge :).symm)

/-- A universal arrow to the map of fibres comes from one to the value of the transformation. -/
theorem exists_isUniversalArrow_of_fibreMap (hF : ∀ i, Quasicategory (F.obj i))
    (hG : ∀ i, Quasicategory (G.obj i)) (μ : F ⟶ G) {i : I} {m : (G.obj i) _⦋0⦌}
    {c : (fibre (Export.relativeNerve.proj G) (objVertex i) : SSet.{u}) _⦋0⦌}
    {x : (fibre (Export.relativeNerve.proj F) (objVertex i) : SSet.{u}) _⦋0⦌}
    (hc : c.1 = (valueIncl G i).app _ m)
    {a' : Edge c ((fibreMap (nerveMapNat μ) (nerveMapNat_proj μ) (objVertex i)).app _ x)}
    (ha' : IsUniversalArrow (fibreMap (nerveMapNat μ) (nerveMapNat_proj μ) (objVertex i)) a') :
    ∃ (z : (F.obj i) _⦋0⦌) (a : Edge m ((μ.app i).app _ z)),
      x.1 = (valueIncl F i).app _ z ∧ a'.edge.1 = (valueIncl G i).app _ a.edge ∧
        IsUniversalArrow (μ.app i) a := by
  have := hF i
  have := hG i
  have := innerFibration_proj F hF
  have := innerFibration_proj G hG
  obtain ⟨Φ, hΦ⟩ := exists_fibreIso F i
  obtain ⟨Ψ, hΨ⟩ := exists_fibreIso G i
  have hsq : Φ.inv ≫ μ.app i =
      fibreMap (nerveMapNat μ) (nerveMapNat_proj μ) (objVertex i) ≫ Ψ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (fibre _ _).ι,
      Category.assoc, Category.assoc, fibreMap, Subcomplex.lift_ι, reassoc_of% hΦ,
      valueIncl_nerveMapNat, hΨ]
  have hm : Ψ.inv.app _ c = m := by
    have hcm : c = Ψ.hom.app _ m :=
      Subtype.ext (hc.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ _) m).symm)
    rw [hcm]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app Ψ.hom_inv_id _) m
  let a : Edge m ((μ.app i).app _ (Φ.inv.app _ x)) := (a'.map Ψ.inv).ofEq hm
    (ConcreteCategory.congr_hom (NatTrans.congr_app hsq.symm (op ⦋0⦌)) x :)
  refine ⟨Φ.inv.app _ x, a, ?_, ?_, ?_⟩
  · rw [← hΦ]
    exact (congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app Φ.inv_hom_id _) x)).symm
  · rw [← hΨ]
    exact (congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app Ψ.inv_hom_id _) a'.edge)).symm
  · exact (ha'.of_isos (G' := μ.app i) Φ.symm Ψ.symm hsq
      ((a'.map Ψ.inv).ofEq rfl
        (ConcreteCategory.congr_hom (NatTrans.congr_app hsq.symm (op ⦋0⦌)) x :)) rfl)
      |>.of_endpoints_eq hm rfl a rfl

/-- An edge of a fibre over an object lies over the identity. -/
theorem proj_fibre_edge {i : I}
    (w : (fibre (Export.relativeNerve.proj G) (objVertex i) : SSet.{u}) _⦋1⦌) :
    (Export.relativeNerve.proj G).app _ w.1 = homEdge (𝟙 i) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibre_ι_comp (Export.relativeNerve.proj G) (objVertex i)) (op ⦋1⦌)) w :).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Universal arrows of sections of relative nerves from those of the values.** -/
theorem exists_isUniversalArrow_nerveMapNat (hF : ∀ i, Quasicategory (F.obj i))
    (hG : ∀ i, Quasicategory (G.obj i)) (μ : F ⟶ G) (m : ∀ i, (G.obj i) _⦋0⦌)
    (hm : ∀ {i j : I} (f : i ⟶ j), (G.map f).app _ (m i) = m j)
    {y : nerve I ⟶ relativeNerve G} (hyp : y ≫ Export.relativeNerve.proj G = 𝟙 _)
    (hy₀ : ∀ i, y.app _ (objVertex i) = (valueIncl G i).app _ (m i))
    (hy₁ : ∀ {i j : I} (f : i ⟶ j)
      (h : (show RelativeNerveSimplex G ⦋1⦌ from y.app _ (homEdge f)).chain.obj (Fin.last 1) = j),
      lastValue (show RelativeNerveSimplex G ⦋1⦌ from y.app _ (homEdge f)) h =
        (G.obj j).σ 0 (m j))
    (Y : (fibre (coCartesianSectionsProj (Export.relativeNerve.proj G)
      (fst (nerve I) (Δ[0] : SSet.{u}) ≫ 𝟙 _)) (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) _⦋0⦌)
    (hY : fibreSections.family (SSet.const Y : Δ[0] ⟶ _) = fst (nerve I) Δ[0] ≫ y)
    (hfree : ∀ i, ∃ (z : (F.obj i) _⦋0⦌) (a : Edge (m i) ((μ.app i).app _ z)),
      IsUniversalArrow (μ.app i) a)
    (hstable : ∀ {i j : I} (f : i ⟶ j) (z : (F.obj i) _⦋0⦌) (a : Edge (m i) ((μ.app i).app _ z))
      (a' : Edge (m j) ((μ.app j).app _ ((F.map f).app _ z))),
      a'.edge = (G.map f).app _ a.edge → IsUniversalArrow (μ.app i) a →
        IsUniversalArrow (μ.app j) a') :
    ∃ (A : (fibre (coCartesianSectionsProj (Export.relativeNerve.proj F)
        (fst (nerve I) (Δ[0] : SSet.{u}) ≫ 𝟙 _)) (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) _⦋0⦌)
      (e : Edge Y ((fibreMap (sectionsMap (g := fst (nerve I) (Δ[0] : SSet.{u}) ≫ 𝟙 _)
        (nerveMapNat_proj μ) (mapsCoCartesianEdges_nerveMapNat hF hG μ))
        (sectionsMap_base _ _) (stdSimplex.obj₀Equiv.symm 0)).app _ A)),
      IsUniversalArrow (fibreMap (sectionsMap (g := fst (nerve I) (Δ[0] : SSet.{u}) ≫ 𝟙 _)
        (nerveMapNat_proj μ) (mapsCoCartesianEdges_nerveMapNat hF hG μ))
        (sectionsMap_base _ _) (stdSimplex.obj₀Equiv.symm 0)) e := by
  have := innerFibration_proj F hF
  have := innerFibration_proj G hG
  have hu : y ≫ Export.relativeNerve.proj G =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        fst (nerve I) (Δ[0] : SSet.{u}) ≫ 𝟙 _ := by
    rw [hyp, lift_fst_assoc, Category.id_comp]
  have hco : ∀ H : I ⥤ SSet.{u}, (∀ i, Quasicategory (H.obj i)) →
      IsCoCartesianFibration (Export.relativeNerve.proj H) := fun H hH => by
    simpa only [Category.comp_id] using isCoCartesianFibration_proj_comp hH (𝟙 (nerve I))
  refine (exists_isUniversalArrow_sections (nerveMapNat_proj μ) (hco G hG) (hco F hF)
    (mapsCoCartesianEdges_nerveMapNat hF hG μ) hu Y hY (fun k => ?_) ?_).imp
      fun A h => h.imp fun e he => he.1
  · obtain ⟨i, rfl⟩ : ∃ i, k = objVertex i :=
      ⟨(show ComposableArrows I 0 from k).obj 0, ComposableArrows.ext₀ rfl⟩
    obtain ⟨z, a, ha⟩ := hfree i
    obtain ⟨Φ, hΦ⟩ := exists_fibreIso F i
    obtain ⟨Ψ, hΨ⟩ := exists_fibreIso G i
    refine ⟨Φ.hom.app _ z, (a.map Ψ.hom).ofEq (Subtype.ext ?_) (Subtype.ext ?_), ?_⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ _) (m i)).trans (hy₀ i).symm
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ _) _).trans ?_
      refine (ConcreteCategory.congr_hom
        (NatTrans.congr_app (valueIncl_nerveMapNat μ i).symm _) z).trans ?_
      exact congrArg ((nerveMapNat μ).app _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ _) z).symm
    · exact isUniversalArrow_fibreMap hF hG μ ha (hy₀ i)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ _) z) _
        (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ (op ⦋1⦌)) a.edge :)
  · intro k k' ε x a x' a' γ ha hγ hγp heq
    have : Quasicategory (relativeNerve G) :=
      quasicategory_of_innerFibration (Export.relativeNerve.proj G)
    obtain ⟨i, j, f, rfl, rfl, hε⟩ := exists_homEdge ε
    obtain ⟨z, a₀, hz, ha₀, hu₀⟩ := exists_isUniversalArrow_of_fibreMap hF hG μ (hy₀ i) ha
    let a₁ : Edge (m j) ((μ.app j).app _ ((F.map f).app _ z)) := (a₀.map (G.map f)).ofEq (hm f)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (μ.naturality f) _) z).symm
    have hu₁ := hstable f z a₀ a₁ rfl hu₀
    have := hF j
    have := hG j
    obtain ⟨Φ, hΦ⟩ := exists_fibreIso F j
    obtain ⟨Ψ, hΨ⟩ := exists_fibreIso G j
    let z' := Φ.inv.app _ x'
    have hz' : x'.1 = (valueIncl F j).app _ z' := by
      rw [← hΦ]
      exact (congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app Φ.inv_hom_id _) x')).symm
    let t := Ψ.inv.app _ a'.edge
    have ht : a'.edge.1 = (valueIncl G j).app _ t := by
      rw [← hΨ]
      exact (congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app Ψ.inv_hom_id _) a'.edge)).symm
    -- the coCartesian edge gives an invertible edge of the value at the target
    have hγc : (show RelativeNerveSimplex F ⦋1⦌ from γ.edge).chain = homEdge f := hγp.trans hε
    have hγj : (show RelativeNerveSimplex F ⦋1⦌ from γ.edge).chain.obj (Fin.last 1) = j :=
      congrArg (fun c : ComposableArrows I 1 => c.obj (Fin.last 1)) hγc
    have hγi : (show RelativeNerveSimplex F ⦋1⦌ from γ.edge).chain.obj 0 = i :=
      congrArg (fun c : ComposableArrows I 1 => c.obj 0) hγc
    let g : Edge ((F.map f).app _ z) z' := Edge.mk (lastValue _ hγj)
      ((δ_lastValue _ 1 f hγj hγi (map_homEdge hγc hγi hγj _)).trans
        (congrArg ((F.map f).app _)
          ((lastValue_congr (γ.src_eq.trans hz) _ rfl).trans (lastValue_valueIncl i z))))
      ((δ_lastValue _ 0 (𝟙 j) hγj hγj
        (map_last _ rfl hγj hγj _)).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id j) _) _).trans
          ((lastValue_congr (γ.tgt_eq.trans hz') _ rfl).trans (lastValue_valueIncl j z'))))
    have : IsIso (HomotopyCategory.homMk g.toTruncated) :=
      (SSet.isInvertibleEdge_iff_isIso_homMk g).1 (isInvertibleEdge_lastValue hF hγ hγj)
    let a₁' : Edge (m j) ((μ.app j).app _ z') := (a'.map Ψ.inv).ofEq
      (show Ψ.inv.app _ _ = m j by
        refine Eq.trans (congrArg (Ψ.inv.app _) (Subtype.ext ((hy₀ j).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ _) (m j)).symm))) ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app Ψ.hom_inv_id _) (m j))
      (show Ψ.inv.app _ _ = (μ.app j).app _ z' by
        refine Eq.trans (congrArg (Ψ.inv.app _)
          (Subtype.ext (a2 := Ψ.hom.app _ ((μ.app j).app _ z')) ?_)) ?_
        · refine ((congrArg ((nerveMapNat μ).app _) hz').trans ?_).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ _) _).symm
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (valueIncl_nerveMapNat μ j) _) z'
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app Ψ.hom_inv_id _) _)
    -- the two triangles over the diagonal
    obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (E := relativeNerve G)
      (HomotopyCategory.homMk (a.map (fibre _ _).ι).toTruncated ≫
        HomotopyCategory.homMk (γ.map (nerveMapNat μ)).toTruncated)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ d).2 hd.symm
    obtain ⟨s'⟩ := (TwoCells.nonempty_compStruct_iff _ _ d).2 (heq.trans hd.symm)
    let S : RelativeNerveSimplex G ⦋2⦌ := s.simplex
    let S' : RelativeNerveSimplex G ⦋2⦌ := s'.simplex
    -- the triangle with the arrow at the source
    have hS₀ : S.chain.whiskerLeft (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor =
        homEdge f :=
      (congrArg (fun w : (relativeNerve G) _⦋1⦌ =>
        (show RelativeNerveSimplex G ⦋1⦌ from w).chain) s.d₀).trans hγc
    have hS₂ : S.chain.obj (Fin.last 2) = j :=
      congrArg (fun c : ComposableArrows I 1 => c.obj (Fin.last 1)) hS₀
    have hS₁ : S.chain.obj 1 = i := congrArg (fun c : ComposableArrows I 1 => c.obj 0) hS₀
    have hV₂ : (G.obj j).δ 2 (lastValue S hS₂) = a₁.edge :=
      (δ_lastValue S 2 f hS₂ hS₁ (map_homEdge hS₀ hS₁ hS₂ (by decide))).trans
        (congrArg ((G.map f).app _)
          ((lastValue_congr (s.d₂.trans ha₀) _ rfl).trans (lastValue_valueIncl i a₀.edge)))
    have hV₀ : (G.obj j).δ 0 (lastValue S hS₂) = (g.map (μ.app j)).edge :=
      (δ_lastValue S 0 (𝟙 j) hS₂ hS₂ (map_last _ rfl hS₂ hS₂ _)).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id j) _) _).trans
          ((lastValue_congr s.d₀ _ hγj).trans (lastValue_nerveMapNat μ _ hγj)))
    -- the triangle with the arrow at the target
    have ha'p := proj_fibre_edge a'.edge
    have hS₀' : S'.chain.whiskerLeft (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor =
        homEdge (𝟙 j) :=
      (congrArg (fun w : (relativeNerve G) _⦋1⦌ =>
        (show RelativeNerveSimplex G ⦋1⦌ from w).chain) s'.d₀).trans ha'p
    have hS₂' : S'.chain.obj (Fin.last 2) = j :=
      congrArg (fun c : ComposableArrows I 1 => c.obj (Fin.last 1)) hS₀'
    have hS₁' : S'.chain.obj 1 = j := congrArg (fun c : ComposableArrows I 1 => c.obj 0) hS₀'
    have hyj : (show RelativeNerveSimplex G ⦋1⦌ from y.app _ (homEdge f)).chain.obj (Fin.last 1) =
        j :=
      congrArg (fun c : ComposableArrows I 1 => c.obj (Fin.last 1))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hyp (op ⦋1⦌)) (homEdge f) :)
    have hV₂' : (G.obj j).δ 2 (lastValue S' hS₂') = (Edge.id (m j)).edge :=
      (δ_lastValue S' 2 (𝟙 j) hS₂' hS₁' (map_homEdge hS₀' hS₁' hS₂' (by decide))).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id j) _) _).trans
          ((lastValue_congr (s'.d₂.trans (congrArg (y.app _) hε)) _ hyj).trans (hy₁ f hyj)))
    have hV₀' : (G.obj j).δ 0 (lastValue S' hS₂') = a₁'.edge :=
      (δ_lastValue S' 0 (𝟙 j) hS₂' hS₂' (map_last _ rfl hS₂' hS₂' _)).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id j) _) _).trans
          ((lastValue_congr (s'.d₀.trans ht) _ rfl).trans (lastValue_valueIncl j t)))
    have hdiag : (G.obj j).δ 1 (lastValue S hS₂) = (G.obj j).δ 1 (lastValue S' hS₂') :=
      (δ_lastValue S 1 (𝟙 j) hS₂ hS₂ (map_last _ rfl hS₂ hS₂ _)).trans
        (((congrArg (fun φ => (G.map (𝟙 j)).app _ φ) (lastValue_congr
          (s.d₁.trans s'.d₁.symm) _ hS₂'))).trans
          (δ_lastValue S' 1 (𝟙 j) hS₂' hS₂' (map_last _ rfl hS₂' hS₂' _)).symm)
    let b : Edge (m j) ((μ.app j).app _ z') := Edge.mk ((G.obj j).δ 1 (lastValue S hS₂))
      (by rw [hdiag, show (G.obj j).δ 1 ((G.obj j).δ 1 (lastValue S' hS₂')) =
          (G.obj j).δ 1 ((G.obj j).δ 2 (lastValue S' hS₂')) from
            SSet.δ_comp_δ_self_apply (S := G.obj j) (i := 1) _, hV₂', Edge.src_eq])
      (by rw [show (G.obj j).δ 0 ((G.obj j).δ 1 (lastValue S hS₂)) =
          (G.obj j).δ 0 ((G.obj j).δ 0 (lastValue S hS₂)) from
            (SSet.δ_comp_δ_self_apply (S := G.obj j) (i := 0) _).symm, hV₀, Edge.tgt_eq])
    have h₁ : HomotopyCategory.homMk a₁.toTruncated ≫
        HomotopyCategory.homMk (g.map (μ.app j)).toTruncated =
          HomotopyCategory.homMk b.toTruncated :=
      (TwoCells.nonempty_compStruct_iff _ _ b).1 ⟨Edge.CompStruct.mk _ hV₂ hV₀ rfl⟩
    have h₂ : HomotopyCategory.homMk a₁'.toTruncated = HomotopyCategory.homMk b.toTruncated := by
      refine Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff (Edge.id (m j)) a₁' b).1
        ⟨Edge.CompStruct.mk _ hV₂' hV₀' hdiag.symm⟩)
      exact ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)).symm
    have hu₁' : IsUniversalArrow (μ.app j) a₁' := hu₁.of_homMk_eq g (h₁.trans h₂.symm)
    exact isUniversalArrow_fibreMap hF hG μ hu₁' (hy₀ j) hz' a' ht

end

end InfinityCat.RelativeNerve
