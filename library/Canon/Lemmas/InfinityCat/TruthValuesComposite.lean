import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.InfinityCat.TruthValuesDelta

/-!
# Composite algebras in the truth values with `n` compatible tensor products

In a pullback of the symmetric monoidal infinity-category of truth values along the nerve of
the cut functor, the algebra over `Δⁿ_{/I}` of a monotone predicate on boxes is composite
exactly when the value at a morphism from the corolla is the disjunction of the values at the
cells of its factorisations into an active and a cellular morphism.

## Main results

* `DeltaN.ActCell.padded`: a factorisation of a morphism from the corolla into an active and a
  cellular morphism whose middle object has a cell.
* `PropFam.isComposite_boxAlg_iff`: the composite algebras among those of monotone predicates
  on boxes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace DeltaN

variable {n : ℕ}

/-- The cellular morphism from `[hi - lo + 1]` that runs from `lo` to `hi`, staying once at
`lo`: it has the values `lo, lo, lo + 1, …, hi`. -/
def pathHom {m : ℕ} (lo hi : Fin (m + 1)) (h : lo ≤ hi) : ⦋(hi : ℕ) - lo + 1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨(lo : ℕ) + ((i : ℕ) - 1), by
        have h1 := i.2
        have h2 := hi.2
        have h3 : (lo : ℕ) ≤ hi := h
        change (i : ℕ) < (hi : ℕ) - lo + 1 + 1 at h1
        omega⟩
      monotone' := fun i j hij => by
        simp only [Fin.le_def] at hij ⊢
        omega }

namespace ActCell

variable {I : Fin n → SimplexCategory}

/-- A factorisation of a morphism `ξ` from the corolla to `I` into an active and a cellular
morphism whose middle object has a cell: in each coordinate the cellular morphism runs from
`ξ 0` to `ξ 1`, staying once at `ξ 0`. -/
def padded (ξ : corolla.{u} n ⟶ of I) : ActCell ξ :=
  ⟨⟨of fun k => ⦋((ξ k).toOrderHom (1 : Fin 2) : ℕ) - ((ξ k).toOrderHom (0 : Fin 2) : ℕ) + 1⦌,
    fun k => SimplexCategory.mkOfLe 0 (Fin.last _) (Fin.zero_le _),
    fun k => pathHom ((ξ k).toOrderHom (0 : Fin 2)) ((ξ k).toOrderHom (1 : Fin 2))
      ((ξ k).toOrderHom.monotone (Fin.zero_le _))⟩,
    fun k => ⟨rfl, rfl⟩,
    fun k i => by
      change (_ : ℕ) + ((i.succ : ℕ) - 1) ≤ (_ : ℕ) + ((i.castSucc : ℕ) - 1) + 1
      rw [Fin.val_succ, Fin.val_castSucc]
      omega,
    funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      have h3 : ((ξ k).toOrderHom (0 : Fin 2) : ℕ) ≤ (ξ k).toOrderHom (1 : Fin 2) :=
        (ξ k).toOrderHom.monotone (Fin.zero_le _)
      have key : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      rcases key i with rfl | rfl
      · exact Fin.ext (Nat.add_zero _)
      · refine Fin.ext ?_
        change ((ξ k).toOrderHom (0 : Fin 2) : ℕ) +
          (((ξ k).toOrderHom (1 : Fin 2) : ℕ) - ((ξ k).toOrderHom (0 : Fin 2) : ℕ) + 1 - 1) = _
        omega))⟩

end ActCell

end DeltaN

namespace PropFam

/-! ### Composite algebras -/

section Composite

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n)) {I : Fin n → SimplexCategory}
  {Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop}
  (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')

variable (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I)

/-- The functor from the factorisations of `ξ` into an active and a cellular morphism to the
pairs over the corolla: a factorisation goes to the disjunction of the values of the predicate
at the cells of its middle object. -/
def pushPair : (DeltaN.ActCell ξ)ᵒᵖ ⥤ Pair (DeltaN.cut.{u} n) :=
  Pair.lift ((Functor.const _).obj (op (DeltaN.corolla.{u} n)))
    (fun a _ => ∃ c, boxFam I Pval (op (Over.mk a.unop.cell)) c)
    fun {a b} f _ _ _ ⟨c, hc⟩ => by
      have hγ : DeltaN.IsActive f.unop.1 :=
        DeltaN.isActive_of_comp b.unop.2.1
          ((congrArg DeltaN.IsActive f.unop.2.1).mpr a.unop.2.1)
      obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 (DeltaN.cut_map_ne_none_of_isActive hγ c)
      exact ⟨c', boxFam_mono hmono ((DeltaN.ActCell.toOver ξ).op.map f) c c' hc' hc⟩

/-- The natural transformation from the values of a predicate on boxes at the factorisations
of `ξ` to their disjunctions, over the active parts of the factorisations. -/
def pushPairIn : (DeltaN.ActCell.toOver ξ).op ⋙ boxPair hmono ⟶ pushPair hmono ξ where
  app a := ⟨a.unop.act.op, fun c _ _ hc => ⟨c, hc⟩⟩
  naturality _ _ f :=
    Subtype.ext ((congrArg Quiver.Hom.op f.unop.2.1).trans (Category.comp_id _).symm)

/-- The natural transformation from the disjunctions of the values of a predicate on boxes at
the factorisations of `ξ` to its value at `ξ`, over the identity of the corolla. -/
def pushPairOut : pushPair hmono ξ ⟶
    (Functor.const _).obj ((boxPair hmono).obj (DeltaN.ActCell.cocone ξ).pt) where
  app a := ⟨𝟙 _, fun _ x' _ ⟨c, hc⟩ => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
      (DeltaN.cut_map_ne_none_of_isActive a.unop.2.1 c)
    exact (boxFam_mk_iff ξ x').2 ((boxFam_mk_iff ξ y).1
      (boxFam_mono hmono ((DeltaN.ActCell.cocone ξ).ι.app a) c y hy hc))⟩
  naturality _ _ _ := Subtype.ext rfl

/-- The composite of the two natural transformations is given by the legs of the cocone of
the factorisations of `ξ`. -/
theorem pushPairIn_comp_pushPairOut :
    pushPairIn hmono ξ ≫ pushPairOut hmono ξ =
      ((boxPair hmono).mapCocone (DeltaN.ActCell.cocone ξ)).ι := by
  ext a
  exact Subtype.ext (Category.comp_id _)

/-- The two natural transformations lie over the constant functor at the corolla after the
second one. -/
theorem transformationFunctor_pushPairOut_comp_forget :
    transformationFunctor (pushPairOut hmono ξ) ⋙ Pair.forget (DeltaN.cut.{u} n) =
      (Functor.const _).obj (op (DeltaN.corolla.{u} n)) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases i'
    · exact heq_of_eq (Category.comp_id _)
    · exact heq_of_eq (Category.comp_id _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq (Category.comp_id _)

/-- In a pullback of the truth values along the nerve of the cut functor, the algebra of a
monotone predicate on boxes is composite as soon as the predicate holds at a morphism `ξ` from
the corolla only if it holds at a cell of the middle object of some factorisation of `ξ` into
an active and a cellular morphism. -/
theorem isComposite_boxAlg_of
    (h : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, Pval ξ →
      ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
        Pval (DeltaN.cellHom.{u} a.mid.shape c ≫ a.cell)) :
    DeltaAlg.IsComposite p I (boxAlg sq I Pval hmono) := by
  refine ⟨isDeltaMonoidal_of_isPullback (Φ := DeltaN.cut n) sq (DeltaN.numCells_corolla.{u} n)
      fun I => ⟨DeltaN.cellEquiv I, fun c a => DeltaN.cut_map_cellHom_isSome_iff I c a⟩,
    fun k D r hr => hr.2.elim fun _ sq' => hasGoodRelativeTensorProducts_of_isPullback_incl sq sq',
    isDeltaAlg_boxAlg sq hmono, fun ξ => ?_⟩
  have h₀ : ((DeltaN.cut.{u} n).obj (op (DeltaN.corolla n))).card = 1 :=
    DeltaN.numCells_corolla.{u} n
  have hthin := isThin_fibre (Φ := DeltaN.cut n) sq (op (DeltaN.corolla.{u} n)) h₀
  have hβ : (nerveHomotopy (pushPairOut hmono ξ) ≫ pairMap (Φ := DeltaN.cut n) sq) ≫ p =
      const (NDelta.corolla n) :=
    (Category.assoc _ _ _).trans
      ((congrArg (nerveHomotopy (pushPairOut hmono ξ) ≫ ·)
        (pairMap_comp_snd (Φ := DeltaN.cut n) sq)).trans
        (nerveHomotopy_comp_nerveMap_eq_const _ _ _
          (transformationFunctor_pushPairOut_comp_forget hmono ξ)))
  refine ⟨nervePrism (pushPairIn hmono ξ) (pushPairOut hmono ξ) ≫ pairMap (Φ := DeltaN.cut n) sq,
    Subcomplex.lift (nerveHomotopy (pushPairOut hmono ξ) ≫ pairMap (Φ := DeltaN.cut n) sq)
      (range_le_fibre p _ _ hβ),
    fibreVertex (Φ := DeltaN.cut n) sq (op (DeltaN.corolla.{u} n))
      (boxFam I Pval (op (Over.mk ξ))), ?_, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pairMap (Φ := DeltaN.cut n) sq)
        ((δ_one_nervePrism (pushPairIn hmono ξ) (pushPairOut hmono ξ)).trans
          ((congrArg nerveHomotopy (pushPairIn_comp_pushPairOut hmono ξ)).trans
            (nerveCocone_comp_nerveMap (DeltaN.ActCell.cocone ξ) (boxPair hmono)).symm))).trans
        ((Category.assoc _ _ _).trans (congrArg (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ ·)
          (nerveMap_boxPair_comp_pairMap sq hmono))))
  · have hG2 : (_ ◁ stdSimplex.δ 2) ≫ nervePrism (pushPairIn hmono ξ) (pushPairOut hmono ξ) ≫
        pairMap (Φ := DeltaN.cut n) sq =
        nerveHomotopy (pushPairIn hmono ξ) ≫ pairMap (Φ := DeltaN.cut n) sq :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pairMap (Φ := DeltaN.cut n) sq)
        (δ_two_nervePrism (pushPairIn hmono ξ) (pushPairOut hmono ξ)))
    refine (congrArg (IsActivePushforward p) hG2).mpr fun k => ?_
    obtain ⟨a, rfl⟩ : ∃ a, k = nerveEquiv.symm a :=
      ⟨nerveEquiv k, (nerveEquiv.symm_apply_apply k).symm⟩
    have he := component_nerveHomotopy_pairMap (Φ := DeltaN.cut n) sq (pushPairIn hmono ξ) a
    refine ⟨(congrArg (IsCoCartesianEdge p) he).mpr ?_,
      (congrArg (fun e => NDelta.IsActiveEdge (p.app _ e)) he).mpr ?_⟩
    · refine (isCoCartesianEdge_pullEdge_iff (Φ := DeltaN.cut n) sq _ _ _ _).2 fun y =>
        ⟨fun ⟨c, hc⟩ => ?_, fun ⟨c, _, hc⟩ => ⟨c, hc⟩⟩
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1
        (DeltaN.cut_map_ne_none_of_isActive a.unop.2.1 c)
      exact ⟨c, hy'.trans (congrArg some (DeltaN.eq_of_numCells_corolla.{u} y' y)), hc⟩
    · exact (congrArg NDelta.IsActiveEdge (snd_pullEdge (Φ := DeltaN.cut n) sq _ _ _ _)).mpr
        a.unop.2.1
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pairMap (Φ := DeltaN.cut n) sq)
        (δ_zero_nervePrism (pushPairIn hmono ξ) (pushPairOut hmono ξ))).trans
        (Subcomplex.lift_ι _ _).symm)
  · refine (hthin.isColimitCocone_iff _ _).2 ⟨?_, fun hv => ?_⟩
    · exact (cancel_mono (fibre p _).ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (ι₁ ≫ ·) (Subcomplex.lift_ι _ _)).trans
          ((ι₁_nerveHomotopy_assoc (pushPairOut hmono ξ) (pairMap (Φ := DeltaN.cut n) sq)).trans
            ((congrArg (· ≫ pairMap (Φ := DeltaN.cut n) sq) (nerveMap_const _)).trans
              ((const_comp _ _).trans
                ((congrArg (fun v => const v) (pairMap_app_mk₀ (Φ := DeltaN.cut n) sq _)).trans
                  (const_comp (fibreVertex (Φ := DeltaN.cut n) sq (op (DeltaN.corolla.{u} n))
                    (boxFam I Pval (op (Over.mk ξ)))) (fibre p _).ι).symm))))))
    · have hP : Pval ξ := by
        obtain ⟨y, hy⟩ := (fibreVal_fibreVertex (Φ := DeltaN.cut n) sq _ _).1 hv
        exact (boxFam_mk_iff ξ y).1 hy
      obtain ⟨a, c, hc⟩ := h ξ hP
      have e : (ι₀ ≫ Subcomplex.lift
          (nerveHomotopy (pushPairOut hmono ξ) ≫ pairMap (Φ := DeltaN.cut n) sq)
          (range_le_fibre p _ _ hβ)) ≫ (fibre p _).ι =
          nerveMap (pushPair hmono ξ) ≫ pairMap (Φ := DeltaN.cut n) sq :=
        (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (Subcomplex.lift_ι _ _)).trans
          (ι₀_nerveHomotopy_assoc _ _))
      refine ⟨nerveEquiv.symm (op a), (fibreVal_iff_of_eq_pullVertex sq _
        (fun _ => ∃ c, boxFam I Pval (op (Over.mk a.cell)) c) ?_).2
        ⟨⟨0, by rw [h₀]; exact Nat.one_pos⟩, DeltaN.cellEquiv _ c, ?_⟩⟩
      · exact (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (op a))) e).trans
          ((congrArg ((pairMap (Φ := DeltaN.cut n) sq).app _)
            (nerveMap_app_mk₀ (pushPair hmono ξ) (op a))).trans
            (pairMap_app_mk₀ (Φ := DeltaN.cut n) sq _))
      · exact (congrArg (fun c' => Pval (DeltaN.cellHom.{u} a.mid.shape c' ≫ a.cell))
          ((DeltaN.cellEquiv _).symm_apply_apply c)).mpr hc

/-- In a pullback of the truth values along the nerve of the cut functor, if the algebra of a
monotone predicate on boxes is composite and the predicate holds at a morphism `ξ` from the
corolla, then it holds at a cell of the middle object of some factorisation of `ξ` into an
active and a cellular morphism. -/
theorem exists_actCell_of_isComposite_boxAlg
    (hc : DeltaAlg.IsComposite p I (boxAlg sq I Pval hmono))
    (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) (hξ : Pval ξ) :
    ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
      Pval (DeltaN.cellHom.{u} a.mid.shape c ≫ a.cell) := by
  obtain ⟨G, h, x, h1, h2, h0, hcol⟩ := hc.2.2.2 ξ
  have h₀ : ((DeltaN.cut.{u} n).obj (op (DeltaN.corolla n))).card = 1 :=
    DeltaN.numCells_corolla.{u} n
  have hthin := isThin_fibre (Φ := DeltaN.cut n) sq (op (DeltaN.corolla.{u} n)) h₀
  obtain ⟨hx, hsup⟩ := (hthin.isColimitCocone_iff h x).1 hcol
  have hxv : x.1 = pullVertex (Φ := DeltaN.cut n) sq (op (DeltaN.corolla n))
      (boxFam I Pval (op (Over.mk ξ))) := by
    have e1 : (ι₁ ≫ h) ≫ (fibre p _).ι =
        ι₁ ≫ nerveCocone (DeltaN.ActCell.cocone ξ) ≫ boxAlg sq I Pval hmono :=
      (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) h0.symm).trans
        (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) (ι₁_whiskerLeft_δ_zero _)).trans
          (Category.assoc _ _ _))).trans (congrArg (ι₁ ≫ ·) h1)))
    have e2 := congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ))))
      e1
    have l : ((ι₁ ≫ h) ≫ (fibre p _).ι).app (op ⦋0⦌)
        (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ))) = x.1 :=
      (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ))))
        ((congrArg (· ≫ (fibre p _).ι) hx).trans (const_comp _ _))).trans (const_app_vertex _ _)
    have r : (ι₁ ≫ nerveCocone (DeltaN.ActCell.cocone ξ) ≫ boxAlg sq I Pval hmono).app (op ⦋0⦌)
        (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ))) =
        pullVertex (Φ := DeltaN.cut n) sq (op (DeltaN.corolla n))
          (boxFam I Pval (op (Over.mk ξ))) :=
      (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (op (DeltaN.ActCell.padded ξ))))
        ((ι₁_nerveCocone_assoc (DeltaN.ActCell.cocone ξ) (boxAlg sq I Pval hmono)).trans
          (const_comp _ _))).trans ((const_app_vertex _ _).trans
            (pullMap_app_mk₀ (Φ := DeltaN.cut n) sq _ _ _ (op (Over.mk ξ))))
    exact l.symm.trans (e2.trans r)
  have hv : fibreVal t (op (DeltaN.corolla.{u} n)) x :=
    (fibreVal_iff_of_eq_pullVertex sq x _ hxv).2
      ⟨⟨0, by rw [h₀]; exact Nat.one_pos⟩, (boxFam_mk_iff ξ _).2 hξ⟩
  obtain ⟨k, hk⟩ := hsup hv
  obtain ⟨a, rfl⟩ : ∃ a, k = nerveEquiv.symm a :=
    ⟨nerveEquiv k, (nerveEquiv.symm_apply_apply k).symm⟩
  have hsrc : C.δ 1 (yonedaEquiv (CartesianMonoidalCategory.lift (const (nerveEquiv.symm a))
      (𝟙 Δ[1]) ≫ (_ ◁ stdSimplex.δ 2) ≫ G)) =
      pullVertex (Φ := DeltaN.cut n) sq (op a.unop.mid)
        (boxFam I Pval (op (Over.mk a.unop.cell))) :=
    (δ_one_component _ _).trans
      ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm a))
        (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) (ι₀_whiskerLeft_δ_two _)).trans
          (Category.assoc _ _ _))).trans ((congrArg (ι₀ ≫ ·) h1).trans
            (ι₀_nerveCocone_assoc (DeltaN.ActCell.cocone ξ) (boxAlg sq I Pval hmono))))).trans
        ((congrArg ((boxAlg sq I Pval hmono).app _)
          (nerveMap_app_mk₀ (DeltaN.ActCell.toOver ξ).op a)).trans
          (pullMap_app_mk₀ (Φ := DeltaN.cut n) sq _ _ _ _)))
  have htgt : C.δ 0 (yonedaEquiv (CartesianMonoidalCategory.lift (const (nerveEquiv.symm a))
      (𝟙 Δ[1]) ≫ (_ ◁ stdSimplex.δ 2) ≫ G)) = ((ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm a)).1 :=
    (δ_zero_component _ _).trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm a))
        (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) (ι₀_whiskerLeft_δ_zero _).symm).trans
          (Category.assoc _ _ _))).trans ((congrArg (ι₀ ≫ ·) h0).trans
            (Category.assoc _ _ _).symm)))
  obtain ⟨b', f, q', -, hq'v, hq'⟩ := exists_eq_pullVertex_of_isCoCartesianEdge
    (Φ := DeltaN.cut n) sq _ (h2 (nerveEquiv.symm a)).1 hsrc
  have hz := htgt.symm.trans hq'v
  have hb' : b' = op (DeltaN.corolla.{u} n) :=
    congrArg (fun s : ComposableArrows (DeltaN.{u} n)ᵒᵖ 0 => s.obj 0)
      ((snd_pullVertex (Φ := DeltaN.cut n) sq b' q').symm.trans
        ((congrArg (p.app _) hz.symm).trans
          ((vertex_mem_fibre_iff p _ _).1 ((ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm a)).2)))
  subst hb'
  obtain ⟨a', ha'⟩ := (fibreVal_iff_of_eq_pullVertex sq _ q' hz).1 hk
  obtain ⟨c, -, hc⟩ := (hq' a').1 ha'
  exact ⟨a.unop, (DeltaN.cellEquiv _).symm c, hc⟩

/-- In a pullback of the truth values along the nerve of the cut functor, the algebra of a
monotone predicate on boxes is composite exactly when the predicate holds at a morphism `ξ`
from the corolla only if it holds at a cell of the middle object of some factorisation of `ξ`
into an active and a cellular morphism: its value at `ξ` is the disjunction of its values at
these cells. -/
theorem isComposite_boxAlg_iff :
    DeltaAlg.IsComposite p I (boxAlg sq I Pval hmono) ↔
      ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, Pval ξ →
        ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
          Pval (DeltaN.cellHom.{u} a.mid.shape c ≫ a.cell) :=
  ⟨exists_actCell_of_isComposite_boxAlg sq hmono, isComposite_boxAlg_of sq hmono⟩

end Composite

end PropFam

end InfinityCat
