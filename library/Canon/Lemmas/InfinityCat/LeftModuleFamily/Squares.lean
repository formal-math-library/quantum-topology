import Canon.Lemmas.InfinityCat.LeftModuleFamily.ArrowEnds
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ExtensionOverZero
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# Families of squares between coCartesian arrows

A family of squares with two given sides is a family of coCartesian arrows over an interval of
time.  In a symmetric monoidal infinity-category such a family extends from both ends of the
interval and from a simplicial subset when its last corner lies over `{*}`; over any inner
fibration it extends from the end of the interval when the side at the targets is invertible and
the one at the sources coCartesian.

## Main results

* `InfinityCat.isCoCartesianEdge_first_side`
* `InfinityCat.IsSymmetricMonoidal.exists_square_over_zero`
* `InfinityCat.exists_square_to_invertible`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge homMk_square)
open InfinityCat.HomInitial (endMap exists_glue_ends)

namespace InfinityCat

variable {V S : SSet.{u}}

/-- The edge of the interval. -/
def stdEdge : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)
    (by apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; rfl)

/-- In a square whose side at the sources is coCartesian, whose side at the targets is invertible
and whose last side is coCartesian, the first side is coCartesian. -/
theorem isCoCartesianEdge_first_side [Quasicategory S] {p : V ⟶ S} (hp : InnerFibration p)
    (F : Δ[1] ⊗ Δ[1] ⟶ V)
    (h₀ : IsCoCartesianEdge p (SSet.yonedaEquiv (endMap 0 Δ[1] ≫ F)))
    (h₁ : V.IsInvertibleEdge (SSet.yonedaEquiv (endMap 1 Δ[1] ≫ F)))
    (h : IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ F))) :
    IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ F)) := by
  have := hp
  have : Quasicategory V := quasicategory_of_innerFibration p
  let z : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun j => stdSimplex.obj₀Equiv.symm j
  have hid : ∀ j, (Δ[1] : SSet.{u}).σ 0 (z j) = SSet.yonedaEquiv (SSet.const (z j)) := fun j =>
    congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => (Δ[1] : SSet.{u}).map g.op (z j)) (Subsingleton.elim _ _)
  have side : ∀ j, ((pairEdge (Edge.id (z j)) stdEdge).map F).edge =
      SSet.yonedaEquiv (endMap j Δ[1] ≫ F) := fun j => by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (F.app _) (Prod.ext (hid j) rfl)
  have top : ∀ j, ((pairEdge stdEdge (Edge.id (z j))).map F).edge =
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (z j)) ≫ F) := fun j => by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (F.app _) (Prod.ext rfl (hid j))
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk ((pairEdge (Edge.id (z 0)) stdEdge).map F).toTruncated ≫
      HomotopyCategory.homMk ((pairEdge stdEdge (Edge.id (z 1))).map F).toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ d).2 hd.symm
  have hdc : IsCoCartesianEdge p d.edge := t.d₁ ▸ IsCoCartesianEdge.long_of_triangle hp _
    (t.d₂.symm ▸ (side 0).symm ▸ h₀) (t.d₀.symm ▸ (top 1).symm ▸ h)
  have := (isInvertibleEdge_iff_isIso_homMk ((pairEdge (Edge.id (z 1)) stdEdge).map F)).1
    (by rw [side 1]; exact h₁)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (inv (HomotopyCategory.homMk ((pairEdge (Edge.id (z 1)) stdEdge).map F).toTruncated))
  have hei : V.IsInvertibleEdge e.edge := by
    rw [isInvertibleEdge_iff_isIso_homMk, he]
    infer_instance
  obtain ⟨t'⟩ := (TwoCells.nonempty_compStruct_iff d e
    ((pairEdge stdEdge (Edge.id (z 0))).map F)).2 (by
      rw [hd, ← homMk_square F stdEdge stdEdge, he, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id])
  rw [← top 0]
  exact t'.d₁ ▸ IsCoCartesianEdge.long_of_triangle hp _ (t'.d₂.symm ▸ hdc)
    (t'.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp e hei)

variable {B : SSet.{u}}

/-- A simplex of a cylinder outside a union of the two ends with a smaller cylinder ends at the
end `1`. -/
theorem fst_last_eq_one (C : B.Subcomplex) {m : ℕ} (b : (Δ[1] ⊗ B : SSet.{u}) _⦋m⦌)
    (hb : b ∉ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd C).obj (op ⦋m⦌)) :
    b.1 (Fin.last m) = 1 := by
  by_contra h
  refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_))
  rw [mem_boundary_iff_notMem_range]
  refine ⟨1, fun ⟨j, hj⟩ => h (le_antisymm (Fin.le_last _) ?_)⟩
  exact hj.ge.trans (stdSimplex.monotone_apply b.1 (Fin.le_last j))

/-- The last vertex of a simplex of a cylinder whose interval coordinate ends at `1`. -/
theorem last_eq_endMap_one {m : ℕ} (b : (Δ[1] ⊗ B : SSet.{u}) _⦋m⦌)
    (hb : b.1 (Fin.last m) = 1) :
    (Δ[1] ⊗ B : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op b =
      (endMap 1 B).app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op b.2) := by
  refine Prod.ext ?_ rfl
  refine Eq.trans ?_ (const_app_zero _ _).symm
  ext j
  fin_cases j
  exact congrArg _ hb

variable {q : V ⟶ NFin.{u}}

/-- A map out of a cylinder over a family of images whose ends are coCartesian arrows is a family
of coCartesian arrows. -/
theorem exists_coCartesianArrows_of_square (L : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ V)
    (a : Fin 2 → (Δ[1] ⊗ B ⟶ V)) (f : Δ[1] ⊗ B ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u})
    (ha : ∀ i, endMap i _ ≫ L = a i) (hf : L ≫ q = uncurry f)
    (hL : ∀ (x : B _⦋0⦌) (j : Fin 2),
      IsCoCartesianEdge q (ihomEdge ((endMap j B ≫ curry L).app _ x))) :
    ∃ l : Δ[1] ⊗ B ⟶ (coCartesianArrows q : SSet.{u}),
      l ≫ (coCartesianArrows q).ι = curry L ∧
      (∀ i, l ≫ (coCartesianArrows q).ι ≫ arrowEnd V i = a i) ∧
      l ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q = f := by
  have hmem : Subcomplex.range (curry L) ≤ coCartesianArrows q :=
    range_le_fullSubcomplex _ fun z => by
      obtain ⟨t, x⟩ := z
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      change IsCoCartesianEdge q _
      refine (congrArg (fun y => IsCoCartesianEdge q (ihomEdge ((curry L).app _ y))) ?_).mpr
        (hL x j)
      exact Prod.ext (const_app_zero _ _).symm rfl
  refine ⟨Subcomplex.lift (curry L) hmem, Subcomplex.lift_ι _ _, fun i => ?_, ?_⟩
  · rw [← Category.assoc, Subcomplex.lift_ι, curry_arrowEnd]
    exact ha i
  · rw [← Category.assoc, Subcomplex.lift_ι, ← MonoidalClosed.curry_natural_right, hf,
      MonoidalClosed.curry_uncurry]

/-- **Squares whose last corner lies over `{*}`.**  A family of coCartesian arrows over an
interval extends from both ends and from a simplicial subset. -/
theorem IsSymmetricMonoidal.exists_square_over_zero (hq : IsSymmetricMonoidal q)
    (C : B.Subcomplex) (f : Δ[1] ⊗ B ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u})
    (hf : endMap 1 B ≫ f ≫ arrowEnd NFin.{u} 1 = SSet.const (NFin.pt 0))
    (a : Fin 2 → (Δ[1] ⊗ B ⟶ V)) (ha : ∀ i, a i ≫ q = f ≫ arrowEnd NFin.{u} i)
    (eC : Δ[1] ⊗ (C : SSet.{u}) ⟶ (coCartesianArrows q : SSet.{u}))
    (e : Fin 2 → (B ⟶ (coCartesianArrows q : SSet.{u})))
    (hC : ∀ i, eC ≫ (coCartesianArrows q).ι ≫ arrowEnd V i = Δ[1] ◁ C.ι ≫ a i)
    (hC' : eC ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q = Δ[1] ◁ C.ι ≫ f)
    (he : ∀ j i, e j ≫ (coCartesianArrows q).ι ≫ arrowEnd V i = endMap j B ≫ a i)
    (he' : ∀ j, e j ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q = endMap j B ≫ f)
    (hCe : ∀ j, endMap j (C : SSet.{u}) ≫ eC = C.ι ≫ e j) :
    ∃ l : Δ[1] ⊗ B ⟶ (coCartesianArrows q : SSet.{u}),
      (∀ i, l ≫ (coCartesianArrows q).ι ≫ arrowEnd V i = a i) ∧
      l ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q = f ∧
      Δ[1] ◁ C.ι ≫ l = eC ∧ ∀ j, endMap j B ≫ l = e j := by
  let U : (Δ[1] ⊗ B : SSet.{u}).Subcomplex := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd C
  let ends : ∀ j, B ⟶ (U : SSet.{u}) := fun j =>
    Subcomplex.lift (endMap j B) (endMap_mem_unionProd C j)
  have hends : ∀ j, ends j ≫ U.ι = endMap j B := fun j => Subcomplex.lift_ι _ _
  obtain ⟨g, hg₀, hg₁, hgC⟩ := exists_glue_ends C eC (e 0) (e 1) (hCe 0) (hCe 1)
  have hge : ∀ j, ends j ≫ g = e j := fun j => by
    ext d k
    fin_cases j
    · exact hg₀ d _ rfl
    · exact hg₁ d _ rfl
  have hgι : Subcomplex.unionProd.ι₁ _ C ≫ g = eC := by
    ext d ⟨t, k⟩
    exact hgC d _ k.2
  let U' : (Δ[1] ⊗ (Δ[1] ⊗ B) : SSet.{u}).Subcomplex :=
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd U
  let gι := g ≫ (coCartesianArrows q).ι
  have hgi : ∀ i, gι ≫ arrowEnd V i = U.ι ≫ a i := fun i => by
    refine hom_ext_of_ends C ?_ fun j => ?_
    · rw [← Category.assoc (Subcomplex.unionProd.ι₁ _ C) U.ι, Subcomplex.unionProd.ι₁_ι,
        ← hC, ← hgι]
      simp only [gι, Category.assoc]
    · refine Eq.trans ?_ ((congrArg (· ≫ a i) (hends j)).symm.trans (Category.assoc _ _ _))
      rw [← he, ← hge]
      simp only [gι, ends, Category.assoc]
  have hgf : gι ≫ (ihom (Δ[1] : SSet.{u})).map q = U.ι ≫ f := by
    refine hom_ext_of_ends C ?_ fun j => ?_
    · rw [← Category.assoc (Subcomplex.unionProd.ι₁ _ C) U.ι, Subcomplex.unionProd.ι₁_ι,
        ← hC', ← hgι]
      simp only [gι, Category.assoc]
    · refine Eq.trans ?_ ((congrArg (· ≫ f) (hends j)).symm.trans (Category.assoc _ _ _))
      rw [← he', ← hge]
      simp only [gι, ends, Category.assoc]
  obtain ⟨G, hG₀, hG₁, hGC⟩ := exists_glue_ends U (uncurry gι) (a 0) (a 1)
    ((lift_const_uncurry gι 0).trans (hgi 0)) ((lift_const_uncurry gι 1).trans (hgi 1))
  let ends' : ∀ i, (Δ[1] ⊗ B : SSet.{u}) ⟶ (U' : SSet.{u}) := fun i =>
    Subcomplex.lift (endMap i _) (endMap_mem_unionProd U i)
  have hGe : ∀ i, ends' i ≫ G = a i := fun i => by
    ext d k
    fin_cases i
    · exact hG₀ d _ rfl
    · exact hG₁ d _ rfl
  have hGι : Subcomplex.unionProd.ι₁ _ U ≫ G = uncurry gι := by
    ext d ⟨t, k⟩
    exact hGC d _ k.2
  obtain ⟨L, hL, hLq⟩ := hq.exists_extension_over_zero U' G (uncurry f) (by
      refine hom_ext_of_ends U ?_ fun i => ?_
      · rw [← Category.assoc, hGι, ← Category.assoc, Subcomplex.unionProd.ι₁_ι,
          ← MonoidalClosed.uncurry_natural_right, hgf, MonoidalClosed.uncurry_natural_left]
      · rw [← Category.assoc, ← Category.assoc, Subcomplex.lift_ι]
        refine (congrArg (· ≫ q) (hGe i)).trans ((ha i).trans ?_)
        exact (lift_const_uncurry f i).symm)
    fun m b hb => by
      have hb₁ : b.1 (Fin.last m) = 1 := fst_last_eq_one U b hb
      have hb₂ : b.2.1 (Fin.last m) = 1 := fst_last_eq_one C b.2 fun h =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      rw [last_eq_endMap_one b hb₁, last_eq_endMap_one b.2 hb₂]
      refine (congrArg (fun φ : (Δ[1] ⊗ B : SSet.{u}) ⟶ NFin.{u} => φ.app _ _)
        (lift_const_uncurry f 1)).trans ?_
      exact (congrArg (fun φ : B ⟶ NFin.{u} => φ.app _ _) hf).trans (const_app_zero _ _)
  have hLU : ∀ j, endMap j B ≫ curry L = e j ≫ (coCartesianArrows q).ι := fun j => by
    rw [← hge, Category.assoc, ← hends, Category.assoc]
    refine congrArg (ends j ≫ ·) ?_
    rw [← MonoidalClosed.curry_natural_left, ← Subcomplex.unionProd.ι₁_ι_assoc, hL, hGι,
      MonoidalClosed.curry_uncurry]
  obtain ⟨l, hl, hla, hlf⟩ := exists_coCartesianArrows_of_square L a f
    (fun i => by rw [← hGe i, ← hL, ← Category.assoc, Subcomplex.lift_ι]) hLq
    (fun x j => by
      rw [hLU]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((e j).app _ x).2)
  refine ⟨l, hla, hlf, ?_, fun j => ?_⟩
  · rw [← cancel_mono (coCartesianArrows q).ι, Category.assoc, hl, ← hgι,
      ← Subcomplex.unionProd.ι₁_ι (S := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) (T := C),
      Category.assoc, Category.assoc]
    refine congrArg (Subcomplex.unionProd.ι₁ _ C ≫ ·) ?_
    rw [← MonoidalClosed.curry_natural_left, ← Subcomplex.unionProd.ι₁_ι_assoc, hL, hGι,
      MonoidalClosed.curry_uncurry]
  · rw [← cancel_mono (coCartesianArrows q).ι, Category.assoc, hl, hLU]

/-- The ends of a cylinder commute past another interval. -/
theorem whiskerLeft_endMap_swapOuter (i : Fin 2) (X : SSet.{u}) :
    Δ[1] ◁ endMap i X ≫ swapOuter _ _ X = endMap i (Δ[1] ⊗ X) :=
  rfl

/-- **Squares with an invertible side at the targets.**  A family of coCartesian arrows over an
interval extends from the end of the interval and from a simplicial subset. -/
theorem exists_square_to_invertible [InnerFibration q] (C : B.Subcomplex)
    (f : Δ[1] ⊗ B ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u})
    (a : Fin 2 → (Δ[1] ⊗ B ⟶ V)) (ha : ∀ i, a i ≫ q = f ≫ arrowEnd NFin.{u} i)
    (hco : ∀ x : B _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ a 0)))
    (hinv : ∀ x : B _⦋0⦌, V.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ a 1)))
    (eC : Δ[1] ⊗ (C : SSet.{u}) ⟶ (coCartesianArrows q : SSet.{u}))
    (e₁ : B ⟶ (coCartesianArrows q : SSet.{u}))
    (hC : ∀ i, eC ≫ (coCartesianArrows q).ι ≫ arrowEnd V i = Δ[1] ◁ C.ι ≫ a i)
    (hC' : eC ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q = Δ[1] ◁ C.ι ≫ f)
    (he : ∀ i, e₁ ≫ (coCartesianArrows q).ι ≫ arrowEnd V i = endMap 1 B ≫ a i)
    (he' : e₁ ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q = endMap 1 B ≫ f)
    (hCe : endMap 1 (C : SSet.{u}) ≫ eC = C.ι ≫ e₁) :
    ∃ l : Δ[1] ⊗ B ⟶ (coCartesianArrows q : SSet.{u}),
      (∀ i, l ≫ (coCartesianArrows q).ι ≫ arrowEnd V i = a i) ∧
      l ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q = f ∧
      Δ[1] ◁ C.ι ≫ l = eC ∧ endMap 1 B ≫ l = e₁ := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  -- the time first and the arrow second
  let U : (Δ[1] ⊗ B : SSet.{u}).Subcomplex := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd C
  let ends : ∀ j, B ⟶ (U : SSet.{u}) := fun j =>
    Subcomplex.lift (endMap j B) (endMap_mem_unionProd C j)
  have hends : ∀ j, ends j ≫ U.ι = endMap j B := fun j => Subcomplex.lift_ι _ _
  let aC : Δ[1] ⊗ (Δ[1] ⊗ (C : SSet.{u})) ⟶ V :=
    swapOuter _ _ _ ≫ uncurry (eC ≫ (coCartesianArrows q).ι)
  have haC : ∀ i, endMap i (C : SSet.{u}) ≫ curry aC = C.ι ≫ curry (a i) := fun i => by
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, ← hC i,
      ← Category.assoc, whiskerLeft_endMap_swapOuter, ← Category.assoc eC]
    exact congrArg curry (lift_const_uncurry (eC ≫ (coCartesianArrows q).ι) i)
  obtain ⟨g, hg₀, hg₁, hgC⟩ := exists_glue_ends C (curry aC) (curry (a 0)) (curry (a 1))
    (haC 0) (haC 1)
  have hge : ∀ j, Δ[1] ◁ ends j ≫ uncurry g = a j := fun j => by
    rw [← MonoidalClosed.uncurry_natural_left, show ends j ≫ g = curry (a j) by
      ext d k
      fin_cases j
      · exact hg₀ d _ rfl
      · exact hg₁ d _ rfl, MonoidalClosed.uncurry_curry]
  have hgι : Δ[1] ◁ Subcomplex.unionProd.ι₁ _ C ≫ uncurry g = aC := by
    rw [← MonoidalClosed.uncurry_natural_left, show Subcomplex.unionProd.ι₁ _ C ≫ g = curry aC by
      ext d ⟨t, k⟩
      exact hgC d _ k.2, MonoidalClosed.uncurry_curry]
  have hU : ∀ b : (Δ[1] ⊗ B : SSet.{u}) _⦋0⦌, b ∈ U.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (by simp [boundary_obj_eq_univ]))
  let w : Δ[1] ⊗ B ⟶ V := uncurry (e₁ ≫ (coCartesianArrows q).ι)
  let v : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ NFin.{u} := swapOuter _ _ _ ≫ uncurry f
  obtain ⟨L, hLU, hL₁, hLq⟩ := exists_lift_homotopy_one (p := q) U hU (uncurry g) w v
    (by
      refine hom_ext_of_ends C ?_ fun j => ?_
      · change Subcomplex.unionProd.ι₁ _ C ≫ endMap 1 _ ≫ uncurry g = _
        rw [← Category.assoc, ← endMap_comp, Category.assoc, hgι,
          Subcomplex.unionProd.ι₁_ι_assoc]
        change endMap 1 _ ≫ swapOuter _ _ _ ≫ uncurry (eC ≫ (coCartesianArrows q).ι) = _
        rw [← MonoidalClosed.uncurry_natural_left, ← reassoc_of% hCe,
          MonoidalClosed.uncurry_natural_left]
        rfl
      · change ends j ≫ endMap 1 _ ≫ uncurry g = _
        rw [← Category.assoc, ← endMap_comp, Category.assoc, hge, ← Category.assoc (ends j),
          hends, ← he j, ← Category.assoc e₁]
        exact (lift_const_uncurry (e₁ ≫ (coCartesianArrows q).ι) j).symm)
    (by
      apply MonoidalClosed.curry_injective
      rw [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry,
        MonoidalClosed.curry_natural_left]
      refine hom_ext_of_ends C ?_ fun j => ?_
      · rw [← Category.assoc, ← Category.assoc, Subcomplex.unionProd.ι₁_ι,
          show Subcomplex.unionProd.ι₁ _ C ≫ g = curry aC by rw [← hgι,
            MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry],
          ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left]
        refine congrArg curry ?_
        rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc, hC',
          MonoidalClosed.uncurry_natural_left]
        rfl
      · rw [← Category.assoc, ← Category.assoc, hends,
          show ends j ≫ g = curry (a j) by rw [← hge j,
            MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry],
          ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left, ha j]
        refine congrArg curry ?_
        rw [← Category.assoc, whiskerLeft_endMap_swapOuter]
        exact (lift_const_uncurry f j).symm)
    (by
      change uncurry _ ≫ q = endMap 1 _ ≫ swapOuter _ _ _ ≫ uncurry f
      rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, he',
        MonoidalClosed.uncurry_natural_left]
      rfl)
    (fun m b _ hb => by
      let x := B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.2
      have hk : (⟨(Δ[1] ⊗ B : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, hU _⟩ : U.obj (op ⦋0⦌)) =
            (ends 1).app _ x :=
        Subtype.ext (last_eq_endMap_one b (fst_last_eq_one C b hb))
      rw [hk]
      obtain ⟨I⟩ := hinv x
      refine ⟨I.ofEq ?_⟩
      change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
      rw [← hge 1, lift_whiskerLeft_assoc, const_comp])
  let L' : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ V := swapOuter _ _ _ ≫ L
  have hLs : ∀ i, endMap i _ ≫ L' = a i := fun i => by
    rw [← hge i, ← hLU, ← MonoidalCategory.whiskerLeft_comp_assoc, hends]
    rfl
  have h₁ : endMap 1 B ≫ curry L' = e₁ ≫ (coCartesianArrows q).ι := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    exact hL₁
  obtain ⟨l, hl, hla, hlf⟩ := exists_coCartesianArrows_of_square L' a f hLs
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hLq).trans ?_)
      rfl)
    (fun x j => by
      have h := isCoCartesianEdge_first_side (p := q) inferInstance
        (Δ[1] ◁ lift (𝟙 Δ[1]) (SSet.const x) ≫ L')
        (by
          refine (congrArg (fun φ => IsCoCartesianEdge q (SSet.yonedaEquiv φ)) ?_).mpr (hco x)
          rw [← hLs 0, ← Category.assoc, endMap_comp, Category.assoc])
        (by
          refine (congrArg (fun φ => V.IsInvertibleEdge (SSet.yonedaEquiv φ)) ?_).mpr (hinv x)
          rw [← hLs 1, ← Category.assoc, endMap_comp, Category.assoc])
      have hj : ∀ j, ihomEdge ((endMap j B ≫ curry L').app _ x) = SSet.yonedaEquiv
          (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
            Δ[1] ◁ lift (𝟙 Δ[1]) (SSet.const x) ≫ L') := fun j => by
        rw [ihomEdge_app, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
        refine congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ L') ?_).trans (Category.assoc _ _ _)))
        rw [lift_whiskerLeft, lift_whiskerLeft]
        refine congrArg (lift (𝟙 _)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
          simp [endMap]
      have h₁' : IsCoCartesianEdge q (ihomEdge ((endMap 1 B ≫ curry L').app _ x)) := by
        rw [h₁]
        exact (vertex_mem_fullSubcomplex_iff _).1 (e₁.app _ x).2
      match j with
      | 1 => exact h₁'
      | 0 => exact (hj 0).symm ▸ h ((hj 1) ▸ h₁'))
  refine ⟨l, hla, hlf, ?_, ?_⟩
  · rw [← cancel_mono (coCartesianArrows q).ι, Category.assoc, hl,
      ← MonoidalClosed.curry_natural_left]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_curry, ← Subcomplex.unionProd.ι₁_ι
      (S := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) (T := C)]
    refine Eq.trans ?_ (rfl : swapOuter _ _ _ ≫ aC = _)
    rw [← hgι, ← hLU]
    rfl
  · rw [← cancel_mono (coCartesianArrows q).ι, Category.assoc, hl, h₁]

end InfinityCat
