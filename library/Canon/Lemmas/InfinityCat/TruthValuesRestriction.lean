import Canon.Lemmas.InfinityCat.TruthValuesComposite

/-!
# Restriction of algebras in the truth values with `n` compatible tensor products

In a pullback of the symmetric monoidal infinity-category of truth values along the nerve of
the cut functor, every algebra over `Δⁿ_{/I}` is the algebra of a monotone predicate on boxes,
and restriction along a morphism `I ⟶ I'` of shapes carries composite algebras of shape `I'`
to composite algebras of shape `I`.

## Main results

* `PropFam.exists_eq_boxAlg`: every algebra over `Δⁿ_{/I}` is the algebra of a monotone
  predicate on boxes.
* `PropFam.nerveMap_over_map_comp_boxAlg`: the restriction of the algebra of a predicate.
* `PropFam.isComposite_nerveMap_over_map_comp`: the restriction of a composite algebra is
  composite.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace DeltaN

variable {n : ℕ}

/-- The morphism `⦋3⦌ ⟶ ⦋m⦌` with the values `a ≤ b ≤ c ≤ d`. -/
def nestHom {m : ℕ} (a b c d : Fin (m + 1)) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) :
    ⦋3⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom
    { toFun := fun | 0 => a | 1 => b | 2 => c | 3 => d
      monotone' := fun
        | 0, 0, _ | 1, 1, _ | 2, 2, _ | 3, 3, _ => le_rfl
        | 0, 1, _ => h₁
        | 1, 2, _ => h₂
        | 2, 3, _ => h₃
        | 0, 2, _ => h₁.trans h₂
        | 1, 3, _ => h₂.trans h₃
        | 0, 3, _ => (h₁.trans h₂).trans h₃ }

/-- Two boxes of `I`, one contained in the other, are the middle cell and the whole of one
object over `I` with three intervals in each coordinate: there are a morphism `x` to `I`, a
cell and an active morphism from the corolla whose composites with `x` are the two boxes. -/
theorem exists_cellHom_comp_eq_of_boxLE {I : Fin n → SimplexCategory}
    {ξ ξ' : corolla.{u} n ⟶ of I} (h : BoxLE ξ ξ') :
    ∃ (X : DeltaN.{u} n) (x : X ⟶ of I) (c : Cell X.shape) (act : corolla.{u} n ⟶ X),
      IsActive act ∧ cellHom.{u} X.shape c ≫ x = ξ ∧ act ≫ x = ξ' := by
  refine ⟨of fun _ => ⦋3⦌,
    fun k => nestHom (m := (I k).len) ((ξ' k).toOrderHom 0) ((ξ k).toOrderHom 0)
      ((ξ k).toOrderHom 1) ((ξ' k).toOrderHom 1) (h k).1
      ((ξ k).toOrderHom.monotone (Fin.zero_le _)) (h k).2,
    fun _ => (1 : Fin 3), fun _ => SimplexCategory.mkOfLe 0 (Fin.last _) (Fin.zero_le _),
    fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  all_goals
    funext k
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    have key : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases key i with rfl | rfl <;> rfl

/-- Composition with a morphism preserves the inclusion of boxes. -/
theorem boxLE_comp {Y Z : DeltaN.{u} n} {ξ ξ' : corolla.{u} n ⟶ Y} (h : BoxLE ξ ξ')
    (g : Y ⟶ Z) : BoxLE (ξ ≫ g) (ξ' ≫ g) := fun k =>
  ⟨(g k).toOrderHom.monotone (h k).1, (g k).toOrderHom.monotone (h k).2⟩

/-- Along a sequence `P 0, …, P L` with at least one step, a pair `b, b'` with `b' ≤ b + 1`
that lies between the first and the last term lies inside one step: there is a `j` with
`P j ≤ b` and `b' ≤ P (j + 1)`. -/
theorem exists_step_of_le {L m : ℕ} (P : Fin (L + 1) → Fin (m + 1)) (b b' : Fin (m + 1))
    (hL : 0 < L) (h0 : P 0 ≤ b) (h1 : b' ≤ P (Fin.last L)) (hb : (b' : ℕ) ≤ (b : ℕ) + 1) :
    ∃ j : Fin L, P j.castSucc ≤ b ∧ b' ≤ P j.succ := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j : Fin L => P j.castSucc ≤ b) (fun j => j)
    ⟨⟨0, hL⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  refine ⟨j, (Finset.mem_filter.1 hj).2, ?_⟩
  rcases Fin.eq_castSucc_or_eq_last j.succ with ⟨d, hd⟩ | hlast
  · have hd' : ¬ P d.castSucc ≤ b := fun h => by
      have h2 : d ≤ j := hmax d (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have h3 : (d : ℕ) = (j : ℕ) + 1 := by
        have := congrArg Fin.val hd
        rw [Fin.val_succ, Fin.val_castSucc] at this
        exact this.symm
      rw [Fin.le_def] at h2
      omega
    rw [hd]
    rw [not_le, Fin.lt_def] at hd'
    rw [Fin.le_def]
    omega
  · rw [hlast]
    exact h1

namespace ActCell

variable {I : Fin n → SimplexCategory} {ξ : corolla.{u} n ⟶ of I}

/-- The cellular part of a factorisation of `ξ` starts where `ξ` starts. -/
theorem cell_zero (a : ActCell ξ) (k : Fin n) :
    (a.cell k).toOrderHom 0 = (ξ k).toOrderHom 0 :=
  (congrArg (a.cell k).toOrderHom (a.2.1 k).1).symm.trans
    (congrArg (fun f : corolla.{u} n ⟶ of I => (f k).toOrderHom 0) a.fac)

/-- The cellular part of a factorisation of `ξ` ends where `ξ` ends. -/
theorem cell_last (a : ActCell ξ) (k : Fin n) :
    (a.cell k).toOrderHom (Fin.last _) = (ξ k).toOrderHom 1 :=
  (congrArg (a.cell k).toOrderHom (a.2.1 k).2).symm.trans
    (congrArg (fun f : corolla.{u} n ⟶ of I => (f k).toOrderHom 1) a.fac)

end ActCell

/-- Let `g` be a morphism from `I` to `I'` and `ξ` a morphism from the corolla to `I`.  Every
cell of a factorisation of `ξ ≫ g` into an active and a cellular morphism is contained in the
image under `g` of a cell of the factorisation of `ξ` whose cellular morphism runs from `ξ 0`
to `ξ 1`. -/
theorem exists_cell_padded_boxLE {I I' : Fin n → SimplexCategory} (g : of.{u} I ⟶ of I')
    (ξ : corolla.{u} n ⟶ of I) (a : ActCell (ξ ≫ g)) (c : Cell a.mid.shape) :
    ∃ c' : Cell (ActCell.padded ξ).mid.shape,
      BoxLE (cellHom.{u} a.mid.shape c ≫ a.cell)
        ((cellHom.{u} (ActCell.padded ξ).mid.shape c' ≫ (ActCell.padded ξ).cell) ≫ g) := by
  have hstep : ∀ k, ∃ j : Fin ((ActCell.padded ξ).mid.shape k).len,
      (g k).toOrderHom (((ActCell.padded ξ).cell k).toOrderHom j.castSucc) ≤
          (a.cell k).toOrderHom (c k).castSucc ∧
        (a.cell k).toOrderHom (c k).succ ≤
          (g k).toOrderHom (((ActCell.padded ξ).cell k).toOrderHom j.succ) := by
    intro k
    refine exists_step_of_le
      (fun i => (g k).toOrderHom (((ActCell.padded ξ).cell k).toOrderHom i)) _ _
      (Nat.succ_pos _) ?_ ?_ (a.2.2.1 k (c k))
    · exact ((congrArg (g k).toOrderHom ((ActCell.padded ξ).cell_zero k)).trans
        (a.cell_zero k).symm).le.trans ((a.cell k).toOrderHom.monotone (Fin.zero_le _))
    · exact ((a.cell k).toOrderHom.monotone (Fin.le_last _)).trans
        ((a.cell_last k).trans
          (congrArg (g k).toOrderHom ((ActCell.padded ξ).cell_last k)).symm).le
  choose c' hc' using hstep
  exact ⟨c', fun k => hc' k⟩

end DeltaN

namespace PropFam

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n))

/-- In a pullback of the truth values along the nerve of the cut functor, every algebra over
`Δⁿ_{/I}` is the algebra of a predicate on boxes that is monotone for the inclusion of boxes:
the predicate is the value of the algebra at the morphisms from the corolla. -/
theorem exists_eq_boxAlg {I : Fin n → SimplexCategory} (M : NDelta.over.{u} I ⟶ C)
    (hM : IsDeltaAlg (NDelta.overProj.{u} I) p M) :
    ∃ (Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop)
      (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ'),
      M = boxAlg sq I Pval hmono := by
  obtain ⟨fam, hfam, rfl⟩ := exists_eq_pullMap (Φ := DeltaN.cut n) sq
    (Over.forget (DeltaN.of.{u} I)).op M hM.1
  have hpush : ∀ {j j' : (Over (DeltaN.of.{u} I))ᵒᵖ} (f : j ⟶ j'),
      DeltaN.IsInert f.unop.left → ∀ a', fam j' a' ↔
        ∃ a, (DeltaN.cut n).map ((Over.forget (DeltaN.of.{u} I)).op.map f) a = some a' ∧
          fam j a :=
    fun f hin => (isDeltaAlg_pullMap_iff (Φ := DeltaN.cut n) sq _ fam hfam).1 hM f
      (isCoCartesianEdge_nerveMap_over_forget_op _ f) hin
  have h₀ : 0 < ((DeltaN.cut.{u} n).obj (op (DeltaN.corolla n))).card := by
    rw [show ((DeltaN.cut.{u} n).obj (op (DeltaN.corolla n))).card = 1 from
      DeltaN.numCells_corolla.{u} n]
    exact Nat.one_pos
  have key : ∀ (x : (Over (DeltaN.of.{u} I))ᵒᵖ) (c : DeltaN.Cell x.unop.left.shape),
      fam x (DeltaN.cellEquiv x.unop.left.shape c) ↔
        fam (op (Over.mk (DeltaN.cellHom.{u} x.unop.left.shape c ≫ x.unop.hom))) ⟨0, h₀⟩ := by
    intro x c
    have h1 := hpush (j := x)
      (j' := op (Over.mk (DeltaN.cellHom.{u} x.unop.left.shape c ≫ x.unop.hom)))
      (Over.homMk (DeltaN.cellHom.{u} x.unop.left.shape c) rfl :
        Over.mk (DeltaN.cellHom.{u} x.unop.left.shape c ≫ x.unop.hom) ⟶ x.unop).op
      (DeltaN.isInert_cellHom _ c) ⟨0, h₀⟩
    refine (h1.trans ⟨?_, fun h => ⟨_, ?_, h⟩⟩).symm
    · rintro ⟨a, ha, hfa⟩
      rw [(DeltaN.cut_map_cellHom_eq_some_iff.{u} _ c a _).1 ha] at hfa
      exact hfa
    · exact (DeltaN.cut_map_cellHom_eq_some_iff.{u} _ c _ _).2 rfl
  have hmono : ∀ ξ ξ' : DeltaN.corolla.{u} n ⟶ DeltaN.of I, DeltaN.BoxLE ξ ξ' →
      fam (op (Over.mk ξ)) ⟨0, h₀⟩ → fam (op (Over.mk ξ')) ⟨0, h₀⟩ := by
    intro ξ ξ' h hξ
    obtain ⟨X, x, c, act, hact, rfl, rfl⟩ := DeltaN.exists_cellHom_comp_eq_of_boxLE h
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1
      (DeltaN.cut_map_ne_none_of_isActive hact (DeltaN.cellEquiv X.shape c))
    obtain rfl : j = ⟨0, h₀⟩ := DeltaN.eq_of_numCells_corolla.{u} _ _
    exact hfam (j := op (Over.mk x)) (j' := op (Over.mk (act ≫ x)))
      (Over.homMk act rfl : Over.mk (act ≫ x) ⟶ Over.mk x).op _ _ hj
      ((key (op (Over.mk x)) c).2 hξ)
  refine ⟨fun ξ => fam (op (Over.mk ξ)) ⟨0, h₀⟩, hmono, ?_⟩
  have hcongr : ∀ (fam' : ∀ j : (Over (DeltaN.of.{u} I))ᵒᵖ,
      Fin ((DeltaN.cut n).obj ((Over.forget (DeltaN.of.{u} I)).op.obj j)).card → Prop)
      (hfam' : ∀ {j j' : (Over (DeltaN.of.{u} I))ᵒᵖ} (f : j ⟶ j') (a a'),
        (DeltaN.cut n).map ((Over.forget (DeltaN.of.{u} I)).op.map f) a = some a' →
          fam' j a → fam' j' a'),
      fam = fam' → pullMap (Φ := DeltaN.cut n) sq _ fam hfam =
        pullMap (Φ := DeltaN.cut n) sq _ fam' hfam' := by
    rintro _ _ rfl
    rfl
  refine hcongr _ _ (funext fun x => funext fun a => propext ?_)
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv x.unop.left.shape).surjective a
  refine (key x c).trans (iff_of_eq ?_)
  unfold boxFam
  rw [Equiv.symm_apply_apply]

/-- In a pullback of the truth values along the nerve of the cut functor, the restriction
along a morphism `g` from `I` to `I'` of the algebra of a monotone predicate on the boxes of
`I'` is the algebra of the predicate on the boxes of `I` that takes the value at the image of
a box under `g`. -/
theorem nerveMap_over_map_comp_boxAlg {I I' : Fin n → SimplexCategory}
    (g : DeltaN.of.{u} I ⟶ DeltaN.of I')
    (Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I') → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ') :
    nerveMap (Over.map g).op ≫ boxAlg sq I' Pval hmono =
      boxAlg sq I (fun ξ => Pval (ξ ≫ g)) fun _ _ h => hmono _ _ (DeltaN.boxLE_comp h g) := by
  refine pull_hom_ext (Φ := DeltaN.cut n) sq ?_ fun k => ?_
  · have h0 : nerveMap (Over.map g).op ≫ nerveMap (Over.forget (DeltaN.of.{u} I')).op =
        nerveMap (Over.forget (DeltaN.of.{u} I)).op := rfl
    exact (Category.assoc _ _ _).trans ((congrArg (nerveMap (Over.map g).op ≫ ·)
      (pullMap_comp_snd (Φ := DeltaN.cut n) sq _ _ _)).trans
      (h0.trans (pullMap_comp_snd (Φ := DeltaN.cut n) sq _ _ _).symm))
  · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective k
    refine (congrArg ((boxAlg sq I' Pval hmono).app _)
      (nerveMap_app_mk₀ (Over.map g).op x)).trans ?_
    refine (pullMap_app_mk₀ (Φ := DeltaN.cut n) sq _ _ _ _).trans ?_
    refine Eq.trans ?_ (pullMap_app_mk₀ (Φ := DeltaN.cut n) sq _ _ _ x).symm
    refine congrArg (pullVertex (Φ := DeltaN.cut n) sq _) (funext fun a => ?_)
    exact congrArg Pval (Category.assoc _ _ _).symm

include sq in
/-- In a pullback of the truth values along the nerve of the cut functor, the restriction of
a composite algebra of shape `I'` along a morphism `g` from `I` to `I'` is a composite algebra
of shape `I`: a cell of a factorisation of the image of a box under `g` is contained in the
image of a cell of the box. -/
theorem isComposite_nerveMap_over_map_comp {I I' : Fin n → SimplexCategory}
    (g : DeltaN.of.{u} I ⟶ DeltaN.of I') (M : NDelta.over.{u} I' ⟶ C)
    (hM : DeltaAlg.IsComposite p I' M) :
    DeltaAlg.IsComposite p I (nerveMap (Over.map g).op ≫ M) := by
  obtain ⟨Pval, hmono, rfl⟩ := exists_eq_boxAlg sq M hM.2.2.1
  rw [nerveMap_over_map_comp_boxAlg sq g Pval hmono]
  refine (isComposite_boxAlg_iff sq _).2 fun ξ hξ => ?_
  obtain ⟨a, c, hc⟩ := (isComposite_boxAlg_iff sq hmono).1 hM (ξ ≫ g) hξ
  obtain ⟨c', hc'⟩ := DeltaN.exists_cell_padded_boxLE g ξ a c
  exact ⟨DeltaN.ActCell.padded ξ, c', hmono _ _ hc' hc⟩

end PropFam

end InfinityCat
