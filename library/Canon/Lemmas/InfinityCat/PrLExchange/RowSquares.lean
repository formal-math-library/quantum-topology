import Canon.Lemmas.InfinityCat.FamilyTriangles
import Canon.Lemmas.InfinityCat.FullBaseChange
import Canon.Lemmas.InfinityCat.PrLExchange.AdjunctionSquares
import Canon.Lemmas.InfinityCat.RelativeAdjoint.LinearOfMates
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Right adjointable squares whose rows agree

Let both rows of a square in the base of a fibration have the same family `L` over `Δ¹`.  Pushing
forward from the first row to the second is a map from `L` to itself.  If it has a right adjoint
over `Δ¹` that keeps coCartesian arrows, on homotopy categories, then the square is right
adjointable.

## Main results

* `InfinityCat.isRightAdjointableSquare_of_rows`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.HomotopyAction

noncomputable section

namespace InfinityCat

/-- The values of a composite map. -/
theorem app_app_of_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    {n : SimplexCategoryᵒᵖ} (x : X.obj n) : g.app n (f.app n x) = h.app n x := by
  subst w
  rfl

/-- A row of a square. -/
def rowMap (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

/-- A row of a square, in the category of corners. -/
def cornerRow (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ nerve SquareCorner.{u} :=
  rowMap i ≫ (prodStdSimplex.isoNerve.{u} 1 1).hom

/-- A row of a square, read in the square. -/
theorem cornerRow_comp_inv (i : Fin 2) :
    cornerRow.{u} i ≫ (prodStdSimplex.isoNerve.{u} 1 1).inv = rowMap i := by
  rw [cornerRow, Category.assoc, Iso.hom_inv_id]
  exact Category.comp_id _

/-- Rows are full inclusions. -/
theorem isFullPart_cornerRow (i : Fin 2) : IsFullPart (cornerRow.{u} i) := by
  have key {n : ℕ} (c : (Δ[1] : SSet.{u}) _⦋n⦌) : (prodStdSimplex.isoNerve.{u} 1 1).inv.app (op ⦋n⦌)
      ((cornerRow i).app _ c) = (rowMap i).app _ c :=
    app_app_of_comp (cornerRow_comp_inv i) c
  have inv {n : ℕ} (σ : (nerve SquareCorner.{u}) _⦋n⦌) : (prodStdSimplex.isoNerve.{u} 1 1).hom.app _
      ((prodStdSimplex.isoNerve.{u} 1 1).inv.app (op ⦋n⦌) σ) = σ :=
    app_app_of_comp (Iso.inv_hom_id (prodStdSimplex.isoNerve.{u} 1 1)) σ
  refine ⟨fun n a b h => ?_, fun n σ h => ?_⟩
  · have e := congrArg ((prodStdSimplex.isoNerve.{u} 1 1).inv.app (op ⦋n⦌)) h
    rw [key, key] at e
    exact congrArg Prod.snd e
  · let s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋n⦌ := (prodStdSimplex.isoNerve.{u} 1 1).inv.app (op ⦋n⦌) σ
    have hs : (rowMap i).app (op ⦋n⦌) s.2 = s := by
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun a => ?_) rfl
      obtain ⟨b, hb⟩ := h a
      have e := congrArg ((prodStdSimplex.isoNerve.{u} 1 1).inv.app (op ⦋0⦌)) hb
      rw [key, NatTrans.naturality_apply] at e
      exact congrArg (fun z => stdSimplex.obj₀Equiv z) (congrArg Prod.fst e)
    refine ⟨s.2, (app_app_of_comp (rfl : rowMap i ≫ (prodStdSimplex.isoNerve.{u} 1 1).hom =
      cornerRow i) _).symm.trans ?_⟩
    exact (congrArg ((prodStdSimplex.isoNerve.{u} 1 1).hom.app (op ⦋n⦌)) hs).trans (inv σ)

/-- The corner of a vertex of a row. -/
theorem nerveEquiv_cornerRow (i j : Fin 2) :
    nerveEquiv ((cornerRow.{u} i).app _ (stdSimplex.obj₀Equiv.symm j)) = squareCorner i j := by
  fin_cases i <;> fin_cases j <;> rfl

variable {X S L : SSet.{u}} {q : X ⟶ S} {k : L ⟶ Δ[1]}

/-- The ends of a cylinder lie over the rows of the square. -/
theorem comp_lift_eq_rowMap (k : L ⟶ Δ[1]) (i : Fin 2) {f : L ⟶ L ⊗ Δ[1]} (h₁ : f ≫ fst _ _ = 𝟙 L)
    (h₂ : f ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm i)) :
    f ≫ lift (snd _ _) (fst _ _ ≫ k) = k ≫ rowMap i := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, h₂, rowMap, Category.assoc, lift_fst, comp_const]
  · rw [Category.assoc, lift_snd, reassoc_of% h₁, rowMap, Category.assoc, lift_snd,
      Category.comp_id]

/-- A row, with the factors exchanged. -/
theorem rowMap_comp_braiding (i : Fin 2) : rowMap.{u} i ≫ (β_ _ _).hom =
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, braiding_hom_fst, rowMap, lift_snd, lift_fst]
  · rw [Category.assoc, braiding_hom_snd, rowMap, lift_fst, lift_snd]

/-- The class of a coCartesian edge. -/
def IsCoCartesianClass (k : L ⟶ Δ[1]) {c d : ((truncation 2).obj L).HomotopyCategory} (f : c ⟶ d) :
    Prop :=
  ∃ (x y : L _⦋0⦌) (e : Edge x y), IsCoCartesianEdge k e.edge ∧
    Arrow.mk (HomotopyCategory.homMk e.toTruncated) = Arrow.mk f

/-- **A square whose rows agree is right adjointable** if the pushforward between them has a right
adjoint that keeps coCartesian arrows. -/
theorem isRightAdjointableSquare_of_rows [Quasicategory S] [Quasicategory L]
    (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration (opFunctor.map q))
    {τ : Δ[1] ⊗ Δ[1] ⟶ S} {x : Fin 2 → (L ⟶ X)} (hx : ∀ i, IsPullback (x i) k q (rowMap i ≫ τ))
    {B : L ⟶ L} (hB : B ≫ k = k) {G : L ⊗ Δ[1] ⟶ X}
    (hG : G ≫ q = lift (snd _ _) (fst _ _ ≫ k) ≫ τ) (G₀ : ι₀ ≫ G = x 0) (G₁ : ι₁ ≫ G = B ≫ x 1)
    (hc : IsCoCartesianArrows q G)
    {T : ((truncation 2).obj L).HomotopyCategory ⥤ ((truncation 2).obj L).HomotopyCategory}
    (adj : toBaseHo B ⊣ T) (hT : ∀ c, (toBaseHo k).obj (T.obj c) = (toBaseHo k).obj c)
    (hTc : ∀ {c d} (f : c ⟶ d), IsCoCartesianClass k f → IsCoCartesianClass k (T.map f)) :
    IsRightAdjointableSquare q τ := by
  let e := prodStdSimplex.isoNerve.{u} 1 1
  let p := squareFamily q τ
  have sq : IsPullback (pullback.fst q (e.inv ≫ τ)) p q (e.inv ≫ τ) := IsPullback.of_hasPullback _ _
  have hp : IsCoCartesianFibration p := hq.of_isPullback sq
  have : InnerFibration p := hp.1
  have : Quasicategory (pullback q (e.inv ≫ τ)) := quasicategory_of_innerFibration p
  have hr (i) : cornerRow i ≫ e.inv ≫ τ = rowMap i ≫ τ := by
    rw [cornerRow, Category.assoc, Iso.hom_inv_id_assoc]
  let j (i : Fin 2) : L ⟶ pullback q (e.inv ≫ τ) :=
    pullback.lift (x i) (k ≫ cornerRow i) (by rw [Category.assoc, hr, (hx i).w])
  have hj (i) : IsPullback (j i) k p (cornerRow i) := by
    have h := hx i
    rw [← hr] at h
    have e₁ : j i ≫ pullback.fst q (e.inv ≫ τ) = x i := pullback.lift_fst _ _ _
    have h' : IsPullback (j i ≫ pullback.fst q (e.inv ≫ τ)) k q (cornerRow i ≫ e.inv ≫ τ) := by
      rwa [e₁]
    exact IsPullback.of_right h' (pullback.lift_snd _ _ _) sq
  let J (i : Fin 2) := toBaseHo (j i)
  let P : ((truncation 2).obj L).HomotopyCategory ⥤ Fin 2 := J 0 ⋙ indexFunctor p ⋙
    Monotone.functor (f := fun c : SquareCorner.{u} => c.down.2) fun _ _ h => h.2
  have hkv (i) (l : L _⦋0⦌) : (indexFunctor p).obj ((J i).obj (HomotopyCategory.mk l)) =
      squareCorner i (stdSimplex.obj₀Equiv (k.app _ l)) := by
    obtain ⟨b, hb⟩ := stdSimplex.obj₀Equiv.symm.surjective (k.app _ l)
    have e : p.app _ ((j i).app _ l) = (cornerRow i).app _ (k.app _ l) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (hj i).w (op ⦋0⦌)) l
    refine (congrArg nerveEquiv e).trans ?_
    rw [← hb, nerveEquiv_cornerRow, Equiv.apply_symm_apply]
  have hPk (l : L _⦋0⦌) : P.obj (HomotopyCategory.mk l) = stdSimplex.obj₀Equiv (k.app _ l) :=
    congrArg (fun c : SquareCorner.{u} => c.down.2) (hkv 0 l)
  let Ĝ : L ⊗ Δ[1] ⟶ pullback q (e.inv ≫ τ) :=
    pullback.lift G (lift (snd _ _) (fst _ _ ≫ k) ≫ e.hom) (by
      rw [hG, Category.assoc, Iso.hom_inv_id_assoc])
  have Ĝ₀ : ι₀ ≫ Ĝ = j 0 := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, G₀]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, cornerRow, ← Category.assoc,
        ← Category.assoc, comp_lift_eq_rowMap k 0 (ι₀_fst L) (ι₀_snd L)]
  have Ĝ₁ : ι₁ ≫ Ĝ = B ≫ j 1 := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, G₁]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, cornerRow,
        ← Category.assoc, ← Category.assoc, ← Category.assoc, hB,
        comp_lift_eq_rowMap k 1 (ι₁_fst L) (ι₁_snd L)]
  refine isRightAdjointableSquare_of_adjunction hq hq' P J (fun i c => ?_) (fun i => ?_)
    (fun i => ?_) (fun i b z hz => ?_) adj (fun c => ?_) (fun {c d} f hf => ?_)
    (homotopyNatTrans Ĝ Ĝ₀ Ĝ₁ ≫ eqToHom (toBaseHo_comp B (j 1))) (fun c => ?_) (fun c => ?_)
  · obtain ⟨l, rfl⟩ := HomotopyCategory.mk_surjective c
    exact (hkv i l).trans (congrArg (squareCorner i) (hPk l).symm)
  · exact (IsFullPart.of_isPullback (hj i) (isFullPart_cornerRow i)).full_toBaseHo
  · exact (IsFullPart.of_isPullback (hj i) (isFullPart_cornerRow i)).faithful_toBaseHo
  · obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective z
    obtain ⟨l, hl, -⟩ := exists_app_of_isPullback (hj i) z (stdSimplex.obj₀Equiv.symm b)
      (nerveEquiv.injective (hz.trans (nerveEquiv_cornerRow i b).symm))
    exact ⟨HomotopyCategory.mk l, ⟨eqToIso (congrArg HomotopyCategory.mk hl)⟩⟩
  · have hP (c) : P.obj c =
        ((indexFunctor.{u, u} (cornerRow.{u} 0)).obj ((toBaseHo k).obj c)).down.2 := by
      obtain ⟨l, rfl⟩ := HomotopyCategory.mk_surjective c
      exact congrArg (fun c : SquareCorner.{u} => c.down.2) (congrArg nerveEquiv
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hj 0).w (op ⦋0⦌)) l))
    rw [hP, hP, hT]
  · obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective c
    obtain ⟨d, rfl⟩ := HomotopyCategory.mk_surjective d
    obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq (E := L) f
    have ha : IsCoCartesianEdge p (a.map (j 0)).edge :=
      SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hp (a.map (j 0)) _ (he := hf)
    obtain ⟨x, y, b, hb, e⟩ := hTc _ ⟨c, d, a, IsCoCartesianEdge.of_isPullback (hj 0) ha, rfl⟩
    have hb' : IsCoCartesianEdge p (b.map (j 0)).edge :=
      (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp (hj 0) _).2 hb
    have key : ∀ a : Arrow ((truncation 2).obj L).HomotopyCategory,
        Arrow.mk (HomotopyCategory.homMk b.toTruncated) = a →
          (indexFunctor p).IsStronglyCocartesian ((indexFunctor p).map ((J 0).map a.hom))
            ((J 0).map a.hom) := by
      rintro _ rfl
      exact isStronglyCocartesian_of_isThin (hb'.isStronglyCocartesian_homMk
        (arrowBelow p (b.map (j 0))) (mk₁_arrowBelow p _).symm) _ rfl rfl
    exact key _ e
  · obtain ⟨l, rfl⟩ := HomotopyCategory.mk_surjective c
    refine (hPk (B.app _ l)).trans (Eq.trans ?_ (hPk l).symm)
    exact congrArg stdSimplex.obj₀Equiv (ConcreteCategory.congr_hom (NatTrans.congr_app hB _) l)
  · obtain ⟨l, rfl⟩ := HomotopyCategory.mk_surjective c
    have hĜ : IsCoCartesianEdge p (MapEdge.component Ĝ Ĝ₀ Ĝ₁ l).edge := by
      refine IsCoCartesianEdge.of_isPullback sq ?_
      have h := hc l
      have e₁ : Ĝ ≫ pullback.fst q (e.inv ≫ τ) = G := pullback.lift_fst _ _ _
      rwa [← e₁, ← Category.assoc, SSet.yonedaEquiv_comp] at h
    have h := isStronglyCocartesian_of_isThin (hĜ.isStronglyCocartesian_homMk
      (arrowBelow p (MapEdge.component Ĝ Ĝ₀ Ĝ₁ l)) (mk₁_arrowBelow p _).symm) ((indexFunctor p).map
        (HomotopyCategory.homMk (MapEdge.component Ĝ Ĝ₀ Ĝ₁ l).toTruncated)) rfl rfl
    refine (congrArg (fun f => (indexFunctor p).IsStronglyCocartesian ((indexFunctor p).map f) f)
      ?_).mpr h
    exact (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Category.comp_id _)

/-- The same, for a fibration that is the base change of another one. -/
theorem isRightAdjointableSquare_of_rows_of_isPullback [Quasicategory S] [Quasicategory L]
    {Y V : SSet.{u}} {π : Y ⟶ V} {t : X ⟶ Y} {j : S ⟶ V} (sq : IsPullback t q π j)
    (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration (opFunctor.map q))
    {τ : Δ[1] ⊗ Δ[1] ⟶ S} {x : L ⟶ Y} (hx : ∀ i, IsPullback x k π ((rowMap i ≫ τ) ≫ j))
    {B : L ⟶ L} (hB : B ≫ k = k) {G : L ⊗ Δ[1] ⟶ Y}
    (hG : G ≫ π = (lift (snd _ _) (fst _ _ ≫ k) ≫ τ) ≫ j) (G₀ : ι₀ ≫ G = x) (G₁ : ι₁ ≫ G = B ≫ x)
    (hc : IsCoCartesianArrows π G)
    {T : ((truncation 2).obj L).HomotopyCategory ⥤ ((truncation 2).obj L).HomotopyCategory}
    (adj : toBaseHo B ⊣ T) (hT : ∀ c, (toBaseHo k).obj (T.obj c) = (toBaseHo k).obj c)
    (hTc : ∀ {c d} (f : c ⟶ d), IsCoCartesianClass k f → IsCoCartesianClass k (T.map f)) :
    IsRightAdjointableSquare q τ := by
  let x' (i : Fin 2) : L ⟶ X := sq.lift x (k ≫ rowMap i ≫ τ) (by
    rw [(hx i).w]
    simp only [Category.assoc])
  let G' : L ⊗ Δ[1] ⟶ X := sq.lift G _ hG
  refine isRightAdjointableSquare_of_rows (x := x') (G := G') hq hq' (fun i => ?_) hB
    (sq.lift_snd _ _ _) (sq.hom_ext ?_ ?_) (sq.hom_ext ?_ ?_) (fun l => ?_) adj hT hTc
  · refine IsPullback.of_right ?_ (sq.lift_snd _ _ _) sq
    rw [sq.lift_fst]
    exact hx i
  · rw [Category.assoc, sq.lift_fst, sq.lift_fst, G₀]
  · rw [Category.assoc, sq.lift_snd, sq.lift_snd, ← Category.assoc,
      comp_lift_eq_rowMap k 0 (ι₀_fst L) (ι₀_snd L), Category.assoc]
  · rw [Category.assoc, Category.assoc, sq.lift_fst, sq.lift_fst, G₁]
  · rw [Category.assoc, Category.assoc, sq.lift_snd, sq.lift_snd, ← Category.assoc,
      comp_lift_eq_rowMap k 1 (ι₁_fst L) (ι₁_snd L), Category.assoc, reassoc_of% hB]
  · refine IsCoCartesianEdge.of_isPullback sq ?_
    have h := hc l
    have e : G' ≫ t = G := sq.lift_fst _ _ hG
    rwa [← e, ← Category.assoc, SSet.yonedaEquiv_comp] at h

end InfinityCat

end
