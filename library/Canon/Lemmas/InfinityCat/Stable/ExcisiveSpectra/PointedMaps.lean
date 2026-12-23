import Canon.Lemmas.InfinityCat.ArrowTriangles
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Generation.CoherentRestriction
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.RightComplete.CompletionTStructure
import Canon.Lemmas.InfinityCat.SpacesHomotopyProduct
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses

/-!
# Maps of pointed objects

An edge between arrows of a quasicategory is a square that commutes in the homotopy category, and a
map of pointed objects is invertible when the map beneath it is.  So a pointed object whose object
is, in the homotopy category, the coproduct of the base point and another point is freely generated
by that point.

## Main results

* `InfinityCat.exists_arrows_edge_of_square`: edges of arrows from squares.
* `InfinityCat.isInvertibleEdge_of_forget`: invertible maps of pointed objects.
* `InfinityCat.exists_isInvertibleEdge_of_isUniversalArrow`: coproducts with the base point are
  free.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}} [Quasicategory S]

/-- A square that commutes in the homotopy category comes from an edge of arrows. -/
theorem exists_arrows_edge_of_square {α β : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌}
    {x y x' y' : S _⦋0⦌}
    (hx : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ α = x)
    (hy : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ α = y)
    (hx' : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ β = x')
    (hy' : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ β = y')
    (p : Edge x x') (q : Edge y y')
    (h : homOfArrow α hx hy ≫ HomotopyCategory.homMk q.toTruncated =
      HomotopyCategory.homMk p.toTruncated ≫ homOfArrow β hx' hy') :
    ∃ E : Edge α β, (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ E.edge = p.edge ∧
      (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ E.edge = q.edge := by
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (homOfArrow α hx hy ≫ HomotopyCategory.homMk q.toTruncated)
  obtain ⟨τ₂⟩ := (TwoCells.nonempty_compStruct_iff _ q d).2 hd.symm
  obtain ⟨τ₁⟩ := (TwoCells.nonempty_compStruct_iff p _ d).2 (h.symm.trans hd.symm)
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  have hz : ∀ {i j k l : Fin 2} (hik : i ≤ k) (hjl : j ≤ l)
      (r : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]),
      SSet.yonedaEquiv r = (unitSquareEdge i j k l hik hjl).edge →
        SSet.yonedaEquiv (r ≫ z) = z.app _ (unitSquareEdge i j k l hik hjl).edge :=
    fun _ _ r hr => (SSet.yonedaEquiv_comp r z).trans (congrArg (z.app _) hr)
  have e₀₀ : z.app _ (unitSquareEdge 0 0 1 0).edge = ihomEdge α :=
    (congrArg (z.app _) (unitSquareTriangle 1 0).d₂.symm).trans
      ((NatTrans.naturality_apply z _ _).trans ((congrArg (S.δ 2) h₂).trans τ₂.d₂))
  have e₁₁ : z.app _ (unitSquareEdge 1 0 1 1).edge = q.edge :=
    (congrArg (z.app _) (unitSquareTriangle 1 0).d₀.symm).trans
      ((NatTrans.naturality_apply z _ _).trans ((congrArg (S.δ 0) h₂).trans τ₂.d₀))
  have e₀₁ : z.app _ (unitSquareEdge 0 0 0 1).edge = p.edge :=
    (congrArg (z.app _) (unitSquareTriangle 0 1).d₂.symm).trans
      ((NatTrans.naturality_apply z _ _).trans ((congrArg (S.δ 2) h₁).trans τ₁.d₂))
  have e₁₀ : z.app _ (unitSquareEdge 0 1 1 1).edge = ihomEdge β :=
    (congrArg (z.app _) (unitSquareTriangle 0 1).d₀.symm).trans
      ((NatTrans.naturality_apply z _ _).trans ((congrArg (S.δ 0) h₁).trans τ₁.d₀))
  have hext : ∀ {a b : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌},
      (∀ l, stdSimplex.asOrderHom a.1 l = stdSimplex.asOrderHom b.1 l) →
        (∀ l, stdSimplex.asOrderHom a.2 l = stdSimplex.asOrderHom b.2 l) → a = b := fun h₁ h₂ =>
    Prod.ext (SSet.stdSimplex.ext _ _ h₁) (SSet.stdSimplex.ext _ _ h₂)
  have hv : ∀ k : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.yonedaEquiv (curry z ≫ SSet.evalAt S k) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ z) := fun k => by
    rw [comp_evalAt, uncurry_curry]
  refine ⟨Edge.mk (SSet.yonedaEquiv (curry z)) ?_ ?_, ?_, ?_⟩
  · rw [δ_one_yonedaEquiv]
    refine ihomEdge_injective ?_
    rw [ihomEdge_app, uncurry_curry, ← e₀₀]
    exact hz _ _ _ (hext (by decide) (by decide))
  · rw [δ_zero_yonedaEquiv]
    refine ihomEdge_injective ?_
    rw [ihomEdge_app, uncurry_curry, ← e₁₀]
    exact hz _ _ _ (hext (by decide) (by decide))
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ((hv _).trans (Eq.trans ?_ e₀₁))
    exact hz _ _ _ (hext (by decide) (by decide))
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ((hv _).trans (Eq.trans ?_ e₁₁))
    exact hz _ _ _ (hext (by decide) (by decide))

/-- A map of pointed objects is invertible when the map of the objects is. -/
theorem isInvertibleEdge_of_forget {x y : (pointedObjectCategory S : SSet.{u}) _⦋0⦌}
    (e : Edge x y) (he : IsInvertibleEdge (e.map (pointedObjectCategory.forget S))) :
    IsInvertibleEdge e := by
  refine Generation.isInvertibleEdge_of_isFullInclusion (isFullInclusion_fullSubcomplex _) e
    (isInvertibleEdge_of_evalAt fun k => ?_)
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  fin_cases i
  · exact ((isStronglyFinal_iff_isHomTerminal _).2 (isHomTerminal_evalAt_zero x)).isInvertibleEdge
      ((isStronglyFinal_iff_isHomTerminal _).2 (isHomTerminal_evalAt_zero y)) _
  · exact he

/-- A morphism to the object of a universal arrow is invertible when it comes from an arrow with
only invertible endomorphisms beneath. -/
theorem isIso_of_universal {K L : Type*} [Category* K] [Category* L] (F : K ⥤ L) {p : L} {x y : K}
    {c : p ⟶ F.obj y} (hx : Function.Surjective fun g : y ⟶ x => c ≫ F.map g)
    (hy : Function.Injective fun g : y ⟶ y => c ≫ F.map g)
    {t : p ⟶ F.obj x} {h : x ⟶ y} (hh : t ≫ F.map h = c)
    (ht : ∀ n : x ⟶ x, t ≫ F.map n = t → IsIso n) : IsIso h := by
  obtain ⟨g, hg⟩ := hx t
  have h₁ : g ≫ h = 𝟙 y := hy (by
    change c ≫ F.map (g ≫ h) = c ≫ F.map (𝟙 y)
    rw [F.map_comp, F.map_id, Category.comp_id, ← Category.assoc]
    exact (congrArg (· ≫ F.map h) hg).trans hh)
  have := ht (h ≫ g) (by rw [F.map_comp, reassoc_of% hh]; exact hg)
  refine ⟨g, ?_, h₁⟩
  rw [← cancel_epi (h ≫ g), Category.assoc, reassoc_of% h₁, Category.comp_id]

/-- **An object that is the coproduct of its base point and another point is free.**  Let `c` be a
universal arrow from `p` to the objects beneath pointed objects, and let the object beneath `x` be,
in the homotopy category, the coproduct of its base point and `t`.  Then `x` is isomorphic to the
pointed object of `c`. -/
theorem exists_isInvertibleEdge_of_isUniversalArrow {p a : S _⦋0⦌}
    {x y : (pointedObjectCategory S : SSet.{u}) _⦋0⦌}
    {c : Edge p ((pointedObjectCategory.forget S).app _ y)}
    (hc : IsUniversalArrow (pointedObjectCategory.forget S) c)
    (hx : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ x.1 = a)
    (t : Edge p ((pointedObjectCategory.forget S).app _ x))
    (ht : ∀ (z : S _⦋0⦌) (f : homotopyObj a ⟶ homotopyObj z) (g : homotopyObj p ⟶ homotopyObj z),
      ∃! m : homotopyObj ((pointedObjectCategory.forget S).app _ x) ⟶ homotopyObj z,
        homOfArrow x.1 hx rfl ≫ m = f ∧ homotopyHom t ≫ m = g) :
    ∃ e : Edge x y, IsInvertibleEdge e := by
  have hfin : ∀ x : (pointedObjectCategory S : SSet.{u}) _⦋0⦌, IsStronglyFinal
      ((SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ x.1) := fun x =>
    (isStronglyFinal_iff_isHomTerminal _).2 (isHomTerminal_evalAt_zero x)
  have : Quasicategory (pointedObjectCategory S : SSet.{u}) := fullSubcomplex_isQuasicategory _
  subst hx
  obtain ⟨u⟩ := (hfin y).nonempty_edge ((SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ x.1)
  obtain ⟨m, ⟨hm₁, hm₂⟩, -⟩ := ht _ (HomotopyCategory.homMk u.toTruncated ≫
    homOfArrow y.1 rfl rfl) (HomotopyCategory.homMk c.toTruncated)
  obtain ⟨q, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨E, -, hE⟩ := exists_arrows_edge_of_square rfl rfl rfl rfl u q hm₁
  obtain ⟨e, he⟩ : ∃ e : Edge x y, (e.map (pointedObjectCategory.forget S)).edge = q.edge :=
    ⟨Edge.mk ⟨E.edge, mem_fullSubcomplex_of_edge
      (P := {f | IsHomTerminal S ((homOfVertex f).app _ (stdSimplex.obj₀Equiv.symm 0))}) E
      ((mem_pointedObjectCategory_iff _).1 x.2) ((mem_pointedObjectCategory_iff _).1 y.2)⟩
      (Subtype.ext E.src_eq) (Subtype.ext E.tgt_eq), hE⟩
  let F := SSet.Truncated.mapHomotopyCategory ((truncation 2).map (pointedObjectCategory.forget S))
  have hF : ∀ {v w : (pointedObjectCategory S : SSet.{u}) _⦋0⦌} (d : Edge v w),
      F.map (homotopyHom d) = homotopyHom (d.map (pointedObjectCategory.forget S)) := fun _ => rfl
  have heq : F.map (homotopyHom e) = homotopyHom q :=
    congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext he)
  refine ⟨e, (isInvertibleEdge_iff_isIso_class _).2 (isIso_of_universal F
    (hc.bijective_homMk x).2 (hc.bijective_homMk y).1
    ((congrArg (homotopyHom t ≫ ·) heq).trans hm₂) fun n hn => ?_)⟩
  obtain ⟨k, rfl⟩ := TwoCells.exists_homMk_eq n
  refine (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_forget k
    ((isInvertibleEdge_iff_isIso_class _).2 ?_))
  have hid : homotopyHom (k.map (pointedObjectCategory.forget S)) = 𝟙 _ := by
    refine (ht _ (homOfArrow x.1 rfl rfl) (homotopyHom t)).unique ⟨?_, hn⟩
      ⟨Category.comp_id _, Category.comp_id _⟩
    refine (homOfArrow_comp_homMk (k.map (pointedObjectCategory S).ι) rfl rfl rfl rfl
      ((k.map (pointedObjectCategory S).ι).map (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)))
      _ rfl rfl).trans ?_
    have h₀ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ((hfin x).nonempty_compStruct
      ((k.map (pointedObjectCategory S).ι).map (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)))
      (Edge.id _) (Edge.id _))
    have h₁ := HomotopyCategory.homMk_id (V := (truncation 2).obj S)
      ((SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ x.1)
    replace h₀ := (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h₁.symm).trans (h₀.trans h₁))
    exact (congrArg (· ≫ homOfArrow x.1 rfl rfl) h₀).trans (Category.id_comp _)
  exact (congrArg (fun d => IsIso d) hid).mpr inferInstance

end InfinityCat
