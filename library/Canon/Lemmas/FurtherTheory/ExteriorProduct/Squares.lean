import Canon.Lemmas.FurtherTheory.ExteriorProduct.LeftAction
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.RightSelfTensored

/-!
# Squares in a monoidal infinity-category and their sides

Let `q : E ⟶ N(Δᵒᵖ)` be a monoidal infinity-category.  A coCartesian square of families of `E`
over `[n + 2]`, over `[n + 1]` with the last entry left out, over `[n + 1]` with the first entry
left out, and over `[n]` is given, up to a contractible choice, by its two sides into the family
over `[n]`: both amount to `n + 2` objects.

See more: Lurie, *Higher algebra*, Notation 4.2.2.17 and Construction 4.4.2.7.

## Main results

* `FurtherTheory.ExteriorProduct.rlp_toEndLifts`: the squares are trivially fibred over the pairs
  of a side and an object of the action of `E` on itself over its end.
* `FurtherTheory.ExteriorProduct.exists_square_extension`: a family of squares extends as soon as
  the two families of sides do.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat MonoidalClosed

namespace FurtherTheory.ExteriorProduct

/-- The edge of `N(Δᵒᵖ)` given by the forgetting of the marked first vertex. -/
theorem ihomEdge_markedFirstArrow (x : (DeltaN.{u} 1)ᵒᵖ) :
    ihomEdge ((NDelta.markedFirstArrow.{u}).app _ (nerveEquiv.symm x)) =
      ComposableArrows.mk₁ (DeltaN.skipMarkedFirst.{u}.app x.unop).op :=
  ihomEdge_curry_nerveHomotopy
    (NatTrans.op DeltaN.skipMarkedFirst : DeltaN.addMarkedFirst.{u}.op ⟶ 𝟭 _) x

/-- Leaving out the first vertex and then all vertices but the last two leaves out all but the
last two. -/
theorem skipMarkedFirst_comp_cellHom (n : ℕ) :
    (DeltaN.addMarked.{u}.map (DeltaN.skipMarkedFirst.{u}.app
        (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌))).op ≫
        (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋n + 1⦌) fun _ => Fin.last n).op =
      (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋n + 2⦌) fun _ => Fin.last (n + 1)).op := by
  refine congrArg Quiver.Hom.op (funext fun k => ?_)
  ext i : 3
  change (SimplexCategory.addTop.map (SimplexCategory.δ (0 : Fin (n + 2)))).toOrderHom
    ((SimplexCategory.mkOfSucc (Fin.last n)).toOrderHom i) =
      (SimplexCategory.mkOfSucc (Fin.last (n + 1))).toOrderHom i
  fin_cases i
  · exact (SimplexCategory.addTop_map_apply_castSucc _ (Fin.last n)).trans
      (congrArg Fin.castSucc ((Fin.zero_succAbove _).trans (Fin.succ_last n)))
  · exact SimplexCategory.addTop_map_apply_last _

variable {E : SSet.{u}} {q : E ⟶ NDelta.{u} 1}

/-- Forgetting the first of the scalars keeps the marked last entry. -/
theorem exists_segal_comparison (hq : IsDeltaMonoidal 1 q) {K : SSet.{u}}
    {a b : (NDelta.{u} 1) _⦋0⦌} (φ : Edge a b) (n : ℕ)
    (hφ : φ.edge = (nerve.edgeMk (DeltaN.skipMarkedFirst.{u}.app
      (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌)).op).edge)
    {H : K ⊗ Δ[1] ⟶ (selfTensored q : SSet.{u})}
    (hH : IsCoCartesianTransformation (selfTensored.toOperad q ≫ q) φ.edge H)
    {x : K ⟶ fibre (selfTensored.toOperad q ≫ q) a}
    {y : K ⟶ fibre (selfTensored.toOperad q ≫ q) b}
    (h₀ : ι₀ ≫ H = x ≫ (fibre (selfTensored.toOperad q ≫ q) a).ι)
    (h₁ : ι₁ ≫ H = y ≫ (fibre (selfTensored.toOperad q ≫ q) b).ι) :
    ∃ (F₀ : (fibre (selfTensored.toOperad q ≫ q) a : SSet.{u}) ⟶ deltaUnderlying 1 q)
      (F₁ : (fibre (selfTensored.toOperad q ≫ q) b : SSet.{u}) ⟶ deltaUnderlying 1 q),
        IsEquivalence (CartesianMonoidalCategory.lift (fibreMap (p := selfTensored.toOperad q ≫ q)
          (q := q) (selfTensored.toOperad q) rfl a) F₀) ∧
        IsEquivalence (CartesianMonoidalCategory.lift (fibreMap (p := selfTensored.toOperad q ≫ q)
          (q := q) (selfTensored.toOperad q) rfl b) F₁) ∧
          AreNaturallyEquivalent (x ≫ F₀) (y ≫ F₁) := by
  obtain rfl : a = NDelta.pt fun _ => ⦋n + 1⦌ :=
    φ.src_eq.symm.trans ((congrArg ((NDelta.{u} 1).δ 1) hφ).trans (Edge.src_eq _))
  obtain rfl : b = NDelta.pt fun _ => ⦋n⦌ :=
    φ.tgt_eq.symm.trans ((congrArg ((NDelta.{u} 1).δ 0) hφ).trans (Edge.tgt_eq _))
  have hc := hq.isCoCartesianFibration
  obtain ⟨S₀, G₀, hS₀, hG₀, hE₀⟩ := exists_lastEntry hq (n + 1)
  obtain ⟨S₁, G₁, hS₁, hG₁, hE₁⟩ := exists_lastEntry hq n
  have hbase : (H ≫ selfTensored.source q) ≫ q =
      snd K Δ[1] ≫ SSet.yonedaEquiv.symm ((NDelta.addMarked.{u}).app _ φ.edge) := by
    rw [Category.assoc, selfTensored.source_comp, selfTensored.toBase, ← Category.assoc, hH.1,
      Category.assoc, SSet.yonedaEquiv_symm_comp]
  have hedge : (NDelta.addMarked.{u}).app _ φ.edge = (nerve.edgeMk (DeltaN.addMarked.{u}.map
      (DeltaN.skipMarkedFirst.{u}.app (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌))).op).edge :=
    (congrArg _ hφ).trans (nerveMap_app_mk₁ _ _)
  refine ⟨S₀ ≫ G₀, S₁ ≫ G₁, hE₀, hE₁, ?_⟩
  have h := areNaturallyEquivalent_composite hc (skipMarkedFirst_comp_cellHom n) (a := x ≫ S₀)
    (b := y ≫ S₁) (H := H ≫ selfTensored.source q)
    ⟨hbase.trans (congrArg (snd K Δ[1] ≫ SSet.yonedaEquiv.symm ·) hedge), fun k => ?_⟩ ?_ ?_
    hG₁ hG₀
  · exact h
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact selfTensored.isCoCartesianEdge_source hc (hH.2 k)
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ selfTensored.source q) h₀)).trans
      ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) hS₀.symm).trans (Category.assoc _ _ _).symm))
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ selfTensored.source q) h₁)).trans
      ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) hS₁.symm).trans (Category.assoc _ _ _).symm))

/-- A coCartesian arrow of the action of `E` on itself that forgets the first scalar is determined
up to a contractible choice by its image in `E` and its end. -/
theorem rlp_toEndLifts (hq : IsDeltaMonoidal 1 q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coCartesianArrowsOver.toEndLifts
      (selfTensored.toOperad q) q NDelta.markedFirstArrow fun _ he =>
        selfTensored.isCoCartesianEdge_toOperad_of_toBase hq.isCoCartesianFibration he) := by
  have hc := hq.isCoCartesianFibration
  have hM : IsCoCartesianFibration (selfTensored.toOperad q ≫ q) :=
    selfTensored.isCoCartesianFibration_toBase hc
  have := hc.1
  have := quasicategory_nDelta_one.{u}
  refine coCartesianArrowsOver.rlp_toEndLifts (selfTensored.isIsofibration_toOperad hc) hc hM _
    fun w => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w = NDelta.pt fun _ => ⦋n⦌ :=
    ⟨((nerveEquiv w).unop.shape 0).len, nerveEquiv.injective (by
      refine Eq.trans ?_ (nerveEquiv.apply_symm_apply _).symm
      refine congrArg (fun I => op (DeltaN.of I)) (funext fun k => ?_)
      rw [Subsingleton.elim k 0]
      exact (SimplexCategory.mk_len _).symm)⟩
  let g := NDelta.markedFirstArrow.{u}
  obtain ⟨H, hH, h₀, h₁⟩ := exists_transformation (q := selfTensored.toOperad q ≫ q)
    ((fibre (coCartesianArrowsOver.proj (selfTensored.toOperad q ≫ q) g) w).ι ≫
      coCartesianArrowsOver.arrow (selfTensored.toOperad q ≫ q) g) (z := g.app _ w)
    (by rw [Category.assoc, coCartesianArrowsOver.arrow_map, ← Category.assoc, fibre_ι_comp,
      const_comp])
    fun y => coCartesianArrowsOver.isCoCartesianEdge_arrow
      ((fibre (coCartesianArrowsOver.proj (selfTensored.toOperad q ≫ q) g) w).ι.app _ y)
  obtain ⟨F₀, F₁, hE₀, hE₁, hF⟩ := exists_segal_comparison hq
    (Edge.mk (ihomEdge (g.app _ w)) (ihomEdge_δ g w).1 (ihomEdge_δ g w).2) n
    (by subst hn; exact ihomEdge_markedFirstArrow _) hH
    (x := fibreMapOver (g ≫ arrowEnd (NDelta.{u} 1) 0)
      (coCartesianArrowsOver.start (selfTensored.toOperad q ≫ q) g)
      coCartesianArrowsOver.start_comp w)
    (y := fibreMapOver (g ≫ arrowEnd (NDelta.{u} 1) 1)
      (coCartesianArrowsOver.finish (selfTensored.toOperad q ≫ q) g)
      coCartesianArrowsOver.finish_comp w)
    (by rw [h₀, fibreMapOver, Subcomplex.lift_ι, Category.assoc])
    (by rw [h₁, fibreMapOver, Subcomplex.lift_ι, Category.assoc])
  exact ⟨_, quasicategory_fibre q _, F₀, F₁, hE₀, hE₁, hF⟩

/-- The coCartesian arrows that forget the first entry are the action of `C` on itself from the
right. -/
theorem exists_iso_rightSelfTensored {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1) :
    ∃ e : coCartesianArrowsOver p NDelta.markedFirstArrow ≅ (rightSelfTensored p : SSet.{u}),
      e.hom ≫ (rightSelfTensored p).ι =
        coCartesianArrowsOver.arrow p NDelta.markedFirstArrow := by
  have hend : coCartesianArrowsOver.arrow p NDelta.markedFirstArrow ≫ arrowEnd C 1 ≫ p =
      coCartesianArrowsOver.proj p NDelta.markedFirstArrow := by
    have := coCartesianArrowsOver.finish_comp (p := p) (g := NDelta.markedFirstArrow)
    rwa [NDelta.markedFirstArrow_arrowEnd_one, Category.comp_id, Category.assoc] at this
  have h₁ : Subcomplex.range (coCartesianArrowsOver.arrow p NDelta.markedFirstArrow) ≤
      rightSelfTensored p :=
    rightSelfTensored.range_le _ (by rw [hend]; exact coCartesianArrowsOver.arrow_map)
      coCartesianArrowsOver.isCoCartesianEdge_arrow
  have h₂ : rightSelfTensored p ≤ coCartesianArrows p := inf_le_left
  have hι : Subcomplex.homOfLE h₂ ≫ (coCartesianArrows p).ι = (rightSelfTensored p).ι := rfl
  refine ⟨⟨Subcomplex.lift _ h₁, pullback.lift (Subcomplex.homOfLE h₂) (rightSelfTensored.toBase p)
    (by rw [← Category.assoc, hι, rightSelfTensored.ι_map]), pullback.hom_ext ?_ ?_, ?_⟩,
    Subcomplex.lift_ι _ h₁⟩
  · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono (coCartesianArrows p).ι,
      Category.assoc, hι, Subcomplex.lift_ι]
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp, rightSelfTensored.toBase,
      rightSelfTensored.toOperad, Category.assoc, ← Category.assoc (Subcomplex.lift _ h₁),
      Subcomplex.lift_ι]
    exact hend
  · rw [← cancel_mono (rightSelfTensored p).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp,
      ← Category.assoc, pullback.lift_fst, hι]

/-- **Squares extend with their sides.**  A family `σ` of squares extends along a monomorphism,
with given sides `r` and `l` that have a common end, as soon as these extend the sides of `σ`. -/
theorem exists_square_extension (hq : IsDeltaMonoidal 1 q) {A K : SSet.{u}} (i : A ⟶ K) [Mono i]
    (σ : A ⟶ (rightSelfTensored (selfTensored.toBase q) : SSet.{u}))
    (r : K ⟶ (rightSelfTensored q : SSet.{u})) (l : K ⟶ (selfTensored q : SSet.{u}))
    (h : r ≫ rightSelfTensored.toOperad q = l ≫ selfTensored.toOperad q)
    (hr : σ ≫ (rightSelfTensored (selfTensored.toBase q)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad q) = i ≫ r ≫ (rightSelfTensored q).ι)
    (hl : σ ≫ rightSelfTensored.toOperad (selfTensored.toBase q) = i ≫ l) :
    ∃ σ' : K ⟶ (rightSelfTensored (selfTensored.toBase q) : SSet.{u}), i ≫ σ' = σ ∧
      σ' ≫ (rightSelfTensored (selfTensored.toBase q)).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad q) = r ≫ (rightSelfTensored q).ι ∧
      σ' ≫ rightSelfTensored.toOperad (selfTensored.toBase q) = l := by
  let g := NDelta.markedFirstArrow.{u}
  let L := selfTensored.toOperad q
  obtain ⟨e, he⟩ : ∃ e : coCartesianArrowsOver (L ≫ q) g ≅
      (rightSelfTensored (selfTensored.toBase q) : SSet.{u}),
      e.hom ≫ (rightSelfTensored (selfTensored.toBase q)).ι =
        coCartesianArrowsOver.arrow (L ≫ q) g := exists_iso_rightSelfTensored (L ≫ q)
  obtain ⟨e', he'⟩ := exists_iso_rightSelfTensored q
  have hi : e.inv ≫ coCartesianArrowsOver.arrow (L ≫ q) g = (rightSelfTensored _).ι := by
    rw [← he, Iso.inv_hom_id_assoc]
  have hi' : e'.inv ≫ coCartesianArrowsOver.arrow q g = (rightSelfTensored _).ι := by
    rw [← he', Iso.inv_hom_id_assoc]
  have hc := fun x hx => selfTensored.isCoCartesianEdge_toOperad_of_toBase
    hq.isCoCartesianFibration (e := x) hx
  have hmono : ∀ {T : SSet.{u}} {a b : T ⟶ coCartesianArrowsOver q g},
      a ≫ coCartesianArrowsOver.arrow q g = b ≫ coCartesianArrowsOver.arrow q g → a = b :=
    fun {T a b} hab => by
      rw [← cancel_mono e'.hom, ← cancel_mono (rightSelfTensored q).ι, Category.assoc, he', hab,
        Category.assoc, he']
  let b : K ⟶ coCartesianArrowsOver.endLifts L q g := pullback.lift (r ≫ e'.inv) l (by
    rw [coCartesianArrowsOver.finish, Category.assoc, ← Category.assoc e'.inv, hi']
    exact h)
  have := rlp_toEndLifts hq i ‹Mono i›
  have hm : coCartesianArrowsOver.map L q g hc ≫ coCartesianArrowsOver.arrow q g =
      coCartesianArrowsOver.arrow (L ≫ q) g ≫ (ihom (Δ[1] : SSet.{u})).map L :=
    coCartesianArrowsOver.map_arrow L q g hc
  have sq : CommSq (σ ≫ e.inv) i (coCartesianArrowsOver.toEndLifts L q g hc) b := ⟨by
    refine pullback.hom_ext (hmono ?_) ?_
    · simp only [b, Category.assoc, coCartesianArrowsOver.toEndLifts, pullback.lift_fst_assoc, hi']
      exact (congrArg (σ ≫ e.inv ≫ ·) hm).trans ((congrArg (σ ≫ · ≫ _) hi).trans hr)
    · simp only [b, Category.assoc, coCartesianArrowsOver.toEndLifts, pullback.lift_snd]
      exact (congrArg (σ ≫ · ≫ arrowEnd _ 1) hi).trans hl⟩
  refine ⟨sq.lift ≫ e.hom, by rw [← Category.assoc, sq.fac_left, Category.assoc, e.inv_hom_id,
    Category.comp_id], ?_, ?_⟩
  · have h₁ := congrArg (· ≫ pullback.fst _ _ ≫ coCartesianArrowsOver.arrow q g) sq.fac_right
    simp only [b, Category.assoc, coCartesianArrowsOver.toEndLifts, pullback.lift_fst_assoc,
      hi'] at h₁
    exact (Category.assoc _ _ _).trans ((congrArg (sq.lift ≫ · ≫ _) he).trans
      ((congrArg (sq.lift ≫ ·) hm.symm).trans h₁))
  · have h₂ := congrArg (· ≫ pullback.snd _ _) sq.fac_right
    simp only [b, Category.assoc, coCartesianArrowsOver.toEndLifts, pullback.lift_snd] at h₂
    exact (Category.assoc _ _ _).trans ((congrArg (sq.lift ≫ · ≫ arrowEnd _ 1) he).trans h₂)

end FurtherTheory.ExteriorProduct
