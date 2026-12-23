import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.TruthValuesCut
import Canon.Lemmas.InfinityCat.TruthValuesPairs
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Algebras in the truth values with `n` compatible tensor products

In a pullback of the symmetric monoidal infinity-category of truth values along the nerve of
the cut functor, a map from the nerve of a category over the opposite of `Δⁿ` is a family of
propositions over every object, monotone along the morphisms; it is an algebra exactly when
the families are pushed forward along the inert morphisms.  We describe the algebras over the
base (the truth values themselves) and the algebras over the objects over `I` given by
monotone predicates on boxes.

## Main results

* `PropFam.isDeltaAlg_pullMap_iff`: the algebras among the maps given by families.
* `PropFam.isDeltaAlg_id_iff`: the algebras over the base are the constant sections.
* `PropFam.boxAlg`, `PropFam.isDeltaAlg_boxAlg`: the algebra over `Δⁿ_{/I}` of a monotone
  predicate on boxes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-! ### CoCartesian edges over the objects over an object -/

section Over

variable {D : Type u} [Category.{0} D] (X : D)

/-- For the functor from the opposite of the category of objects over `X` that forgets the map
to `X`, every edge of the nerve is coCartesian. -/
theorem isCoCartesianEdge_nerveMap_over_forget_op {x y : (Over X)ᵒᵖ} (f : x ⟶ y) :
    IsCoCartesianEdge (nerveMap (Over.forget X).op) (ComposableArrows.mk₁ f) := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  intro z g w hw
  have hw' : w.unop ≫ f.unop.left = g.unop.left := congrArg Quiver.Hom.unop hw
  have hw'' : w.unop ≫ y.unop.hom = z.unop.hom :=
    (congrArg (w.unop ≫ ·) (Over.w f.unop).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x.unop.hom) hw').trans (Over.w g.unop)))
  refine ⟨(Over.homMk w.unop hw'').op, ⟨rfl, ?_⟩, ?_⟩
  · apply Quiver.Hom.unop_inj
    ext
    exact hw'
  · rintro h' ⟨hh', -⟩
    apply Quiver.Hom.unop_inj
    ext
    exact congrArg Quiver.Hom.unop hh'

end Over

namespace DeltaN

variable {n : ℕ}

/-- The morphism from the corolla that picks out a cell is inert. -/
theorem isInert_cellHom (I : Fin n → SimplexCategory) (c : Cell I) :
    IsInert (cellHom.{u} I c) := by
  intro k i
  have key : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases key i with rfl | rfl
  · rfl
  · change (((SimplexCategory.mkOfSucc (c k)).toOrderHom 1 : Fin _) : ℕ) =
      ((SimplexCategory.mkOfSucc (c k)).toOrderHom 0 : Fin _) + 1
    rw [SimplexCategory.mkOfSucc_homToOrderHom_zero, SimplexCategory.mkOfSucc_homToOrderHom_one]
    rfl

/-- The box of `ξ` is contained in the box of `ξ'`: in every coordinate the interval from
`ξ 0` to `ξ 1` lies in the interval from `ξ' 0` to `ξ' 1`. -/
def BoxLE {Y : DeltaN.{u} n} (ξ ξ' : corolla.{u} n ⟶ Y) : Prop :=
  ∀ k, (ξ' k).toOrderHom (0 : Fin 2) ≤ (ξ k).toOrderHom (0 : Fin 2) ∧
    (ξ k).toOrderHom (1 : Fin 2) ≤ (ξ' k).toOrderHom (1 : Fin 2)

/-- A box that contains a box with a side of length at least two has a side of length at least
two: the predicate "some side has length at least two" is monotone for the inclusion of
boxes. -/
theorem exists_long_of_boxLE {Y : DeltaN.{u} n} (ξ ξ' : corolla.{u} n ⟶ Y) (h : BoxLE ξ ξ')
    (hξ : ∃ k, ((ξ k).toOrderHom (0 : Fin 2) : ℕ) + 2 ≤ (ξ k).toOrderHom (1 : Fin 2)) :
    ∃ k, ((ξ' k).toOrderHom (0 : Fin 2) : ℕ) + 2 ≤ (ξ' k).toOrderHom (1 : Fin 2) := by
  obtain ⟨k, hk⟩ := hξ
  obtain ⟨h1, h2⟩ := h k
  rw [Fin.le_def] at h1 h2
  exact ⟨k, by omega⟩

/-- If the cut functor sends the cell `c` of `X` to the cell `c'` of `X'` along `g`, then for
every `x` from `X` the box of the cell `c` is contained in the box of the cell `c'`. -/
theorem boxLE_of_cut_map_eq_some {X X' Y : DeltaN.{u} n} (g : X' ⟶ X) (x : X ⟶ Y)
    (c : Cell X.shape) (c' : Cell X'.shape)
    (h : (cut n).map g.op (cellEquiv X.shape c) = some (cellEquiv X'.shape c')) :
    BoxLE (cellHom.{u} X.shape c ≫ x) (cellHom.{u} X'.shape c' ≫ g ≫ x) := by
  intro k
  obtain ⟨h1, h2⟩ := (cut_map_eq_some_iff g c c').1 h k
  constructor
  · change (x k).toOrderHom ((g k).toOrderHom ((SimplexCategory.mkOfSucc (c' k)).toOrderHom 0)) ≤
      (x k).toOrderHom ((SimplexCategory.mkOfSucc (c k)).toOrderHom 0)
    rw [SimplexCategory.mkOfSucc_homToOrderHom_zero, SimplexCategory.mkOfSucc_homToOrderHom_zero]
    exact (x k).toOrderHom.monotone h1
  · change (x k).toOrderHom ((SimplexCategory.mkOfSucc (c k)).toOrderHom 1) ≤
      (x k).toOrderHom ((g k).toOrderHom ((SimplexCategory.mkOfSucc (c' k)).toOrderHom 1))
    rw [SimplexCategory.mkOfSucc_homToOrderHom_one, SimplexCategory.mkOfSucc_homToOrderHom_one]
    exact (x k).toOrderHom.monotone h2

/-- If the cut functor sends the cell `c` of `X` to the cell `c'` of `X'` along an inert
morphism `g`, then `g` carries the cell `c'` onto the cell `c`. -/
theorem cellHom_comp_eq_of_isInert {X X' : DeltaN.{u} n} {g : X' ⟶ X} (hg : IsInert g)
    (c : Cell X.shape) (c' : Cell X'.shape)
    (h : (cut n).map g.op (cellEquiv X.shape c) = some (cellEquiv X'.shape c')) :
    cellHom.{u} X'.shape c' ≫ g = cellHom.{u} X.shape c := by
  funext k
  obtain ⟨h1, h2⟩ := (cut_map_eq_some_iff g c c').1 h k
  have e1 := hg k (c' k).castSucc
  have e2 := hg k (c' k).succ
  rw [Fin.val_castSucc] at e1
  rw [Fin.val_succ] at e2
  rw [Fin.le_def, Fin.val_castSucc] at h1
  rw [Fin.le_def, Fin.val_succ] at h2
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  have key : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases key i with rfl | rfl
  · change (g k).toOrderHom ((SimplexCategory.mkOfSucc (c' k)).toOrderHom 0) =
      (SimplexCategory.mkOfSucc (c k)).toOrderHom 0
    rw [SimplexCategory.mkOfSucc_homToOrderHom_zero, SimplexCategory.mkOfSucc_homToOrderHom_zero]
    exact Fin.ext (by rw [Fin.val_castSucc]; omega)
  · change (g k).toOrderHom ((SimplexCategory.mkOfSucc (c' k)).toOrderHom 1) =
      (SimplexCategory.mkOfSucc (c k)).toOrderHom 1
    rw [SimplexCategory.mkOfSucc_homToOrderHom_one, SimplexCategory.mkOfSucc_homToOrderHom_one]
    exact Fin.ext (by rw [Fin.val_succ]; omega)

/-- A morphism following an active morphism with active composite is active. -/
theorem isActive_of_comp {X Y Z : DeltaN.{u} n} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsActive f)
    (hfg : IsActive (f ≫ g)) : IsActive g := by
  intro k
  refine ⟨?_, ?_⟩
  · have h := (hfg k).1
    change (g k).toOrderHom ((f k).toOrderHom 0) = 0 at h
    rwa [(hf k).1] at h
  · have h := (hfg k).2
    change (g k).toOrderHom ((f k).toOrderHom (Fin.last _)) = Fin.last _ at h
    rwa [(hf k).2] at h

/-- The corolla has only one cell: any two numbers of cells of the corolla are equal. -/
theorem eq_of_numCells_corolla (a b : Fin (numCells (corolla.{u} n).shape)) : a = b :=
  Fin.ext (by
    have h1 := a.2
    have h2 := b.2
    have h := numCells_corolla.{u} n
    omega)

/-- The morphism from the corolla that picks out the cell of the corolla is the identity. -/
theorem cellHom_corolla (c : Cell (corolla.{u} n).shape) :
    cellHom.{u} (corolla.{u} n).shape c = 𝟙 (corolla.{u} n) := by
  obtain rfl : c = fun _ => (0 : Fin 1) := funext fun k => Subsingleton.elim (α := Fin 1) _ _
  funext k
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  have key : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases key i with rfl | rfl
  · exact SimplexCategory.mkOfSucc_homToOrderHom_zero (0 : Fin 1)
  · exact SimplexCategory.mkOfSucc_homToOrderHom_one (0 : Fin 1)

end DeltaN

namespace PropFam

section Alg

variable {n : ℕ} {Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}} {C : SSet.{u}}
  {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (baseMap Φ)) {J : Type u} [Category.{0} J]

/-- A map to a pullback of the truth values given by families of propositions over a functor
`G` is an algebra exactly when, along every morphism of `J` whose edge is coCartesian and that
`G` sends to an inert morphism, the family at the target is the pushforward of the family at
the source. -/
theorem isDeltaAlg_pullMap_iff (G : J ⥤ (DeltaN.{u} n)ᵒᵖ)
    (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a') :
    IsDeltaAlg (nerveMap G : nerve J ⟶ NDelta.{u} n) p (pullMap sq G fam hfam) ↔
      ∀ {j j' : J} (f : j ⟶ j'),
        IsCoCartesianEdge (nerveMap G : nerve J ⟶ NDelta.{u} n) (ComposableArrows.mk₁ f) →
        DeltaN.IsInert (G.map f).unop →
          ∀ a', fam j' a' ↔ ∃ a, Φ.map (G.map f) a = some a' ∧ fam j a := by
  constructor
  · rintro ⟨-, h⟩ j j' f hco hin a'
    have h1 : IsCoCartesianEdge p ((pullMap sq G fam hfam).app _ (ComposableArrows.mk₁ f)) :=
      h (ComposableArrows.mk₁ f) hco hin
    exact (isCoCartesianEdge_pullEdge_iff sq (G.map f) (fam j) (fam j') (hfam f)).1
      ((congrArg (IsCoCartesianEdge p) (pullMap_app_mk₁ sq G fam hfam f)).mp h1) a'
  · intro h
    refine ⟨pullMap_comp_snd sq G fam hfam, fun e hco hin => ?_⟩
    obtain ⟨j, j', f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact (congrArg (IsCoCartesianEdge p) (pullMap_app_mk₁ sq G fam hfam f)).mpr
      ((isCoCartesianEdge_pullEdge_iff sq (G.map f) (fam j) (fam j') (hfam f)).2 (h f hco hin))

end Alg

/-! ### Algebras over the base: the truth values -/

section Cut

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n))

/-- The section of a pullback of the truth values along the nerve of the cut functor that takes
the value `P` at every cell of every object: the truth value `P` as an algebra with `n`
compatible multiplications. -/
noncomputable def constAlg (P : Prop) : NDelta.{u} n ⟶ C :=
  pullMap (Φ := DeltaN.cut n) sq (𝟭 (DeltaN.{u} n)ᵒᵖ) (fun _ _ => P) fun _ _ _ _ h => h

/-- The constant section is a section. -/
theorem constAlg_comp (P : Prop) : constAlg sq P ≫ p = 𝟙 (NDelta.{u} n) :=
  pullMap_comp_snd (Φ := DeltaN.cut n) sq (𝟭 (DeltaN.{u} n)ᵒᵖ) (fun _ _ => P) fun _ _ _ _ h => h

/-- The constant section at `P` sends every object to the constant family at `P`. -/
theorem constAlg_app (P : Prop) (X : (DeltaN.{u} n)ᵒᵖ) :
    (constAlg sq P).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
      pullVertex (Φ := DeltaN.cut n) sq X fun _ => P :=
  pullMap_app_mk₀ (Φ := DeltaN.cut n) sq (𝟭 (DeltaN.{u} n)ᵒᵖ) (fun _ _ => P)
    (fun _ _ _ _ h => h) X

/-- Different truth values give different constant sections. -/
theorem constAlg_injective : Function.Injective (constAlg sq) := by
  intro P Q h
  have h1 := congrArg (fun A : NDelta.{u} n ⟶ C =>
    A.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (DeltaN.corolla.{u} n)))) h
  simp only [constAlg_app] at h1
  have h2 := congrFun (pullVertex_injective (Φ := DeltaN.cut n) sq _ h1)
    ⟨0, by rw [show ((DeltaN.cut.{u} n).obj (op (DeltaN.corolla n))).card = 1 from
      DeltaN.numCells_corolla.{u} n]; exact Nat.one_pos⟩
  exact h2

/-- In a pullback of the truth values along the nerve of the cut functor, the algebras over
the base, with `n` compatible multiplications, are exactly the constant sections: every truth
value is an algebra in exactly one way. -/
theorem isDeltaAlg_id_iff (A : NDelta.{u} n ⟶ C) :
    IsDeltaAlg (𝟙 (NDelta.{u} n)) p A ↔ ∃ P : Prop, A = constAlg sq P := by
  constructor
  · intro hA
    obtain ⟨fam, hfam, rfl⟩ := exists_eq_pullMap (Φ := DeltaN.cut n) sq (𝟭 (DeltaN.{u} n)ᵒᵖ) A hA.1
    have hpush : ∀ {j j' : (DeltaN.{u} n)ᵒᵖ} (f : j ⟶ j'),
        IsCoCartesianEdge (nerveMap (𝟭 (DeltaN.{u} n)ᵒᵖ) : nerve _ ⟶ NDelta.{u} n)
          (ComposableArrows.mk₁ f) → DeltaN.IsInert f.unop →
          ∀ a', fam j' a' ↔ ∃ a, (DeltaN.cut n).map f a = some a' ∧ fam j a :=
      fun f => (isDeltaAlg_pullMap_iff (Φ := DeltaN.cut n) sq (𝟭 (DeltaN.{u} n)ᵒᵖ)
        fam hfam).1 hA f
    have h₀ : 0 < ((DeltaN.cut.{u} n).obj (op (DeltaN.corolla n))).card := by
      rw [show ((DeltaN.cut.{u} n).obj (op (DeltaN.corolla n))).card = 1 from
        DeltaN.numCells_corolla.{u} n]
      exact Nat.one_pos
    refine ⟨fam (op (DeltaN.corolla n)) ⟨0, h₀⟩, ?_⟩
    have key : fam = fun _ _ => fam (op (DeltaN.corolla n)) ⟨0, h₀⟩ := by
      funext X a
      obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv X.unop.shape).surjective a
      have h1 := hpush (j := X) (j' := op (DeltaN.corolla n))
        (DeltaN.cellHom.{u} X.unop.shape c).op (isCoCartesianEdge_id _)
        (DeltaN.isInert_cellHom _ c) ⟨0, h₀⟩
      refine propext (h1.trans ⟨?_, fun h => ⟨_, ?_, h⟩⟩).symm
      · rintro ⟨a, ha, hfa⟩
        rw [(DeltaN.cut_map_cellHom_eq_some_iff.{u} _ c a _).1 ha] at hfa
        exact hfa
      · exact (DeltaN.cut_map_cellHom_eq_some_iff.{u} _ c _ _).2 rfl
    generalize fam (op (DeltaN.corolla n)) ⟨0, h₀⟩ = P at key
    subst key
    rfl
  · rintro ⟨P, rfl⟩
    refine (isDeltaAlg_pullMap_iff (Φ := DeltaN.cut n) sq (𝟭 (DeltaN.{u} n)ᵒᵖ) (fun _ _ => P)
      fun _ _ _ _ h => h).2 fun {j j'} f _ hin a' => ⟨fun h => ?_, fun ⟨_, _, h⟩ => h⟩
    obtain ⟨a, ha, -⟩ := DeltaN.existsUnique_cut_map_eq_some_of_isInert hin a'
    exact ⟨a, ha, h⟩

end Cut

/-! ### Algebras over the objects over `I`: monotone predicates on boxes -/

section Box

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n)) (I : Fin n → SimplexCategory)
  (Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop)

/-- The family of propositions over an object `x` of `Δⁿ` over `I` given by a predicate on the
morphisms from the corolla to `I`: its member at a cell of `x` is the value of the predicate
at the restriction of `x` to this cell. -/
def boxFam (x : (Over (DeltaN.of.{u} I))ᵒᵖ) (a : Fin (DeltaN.numCells x.unop.left.shape)) :
    Prop :=
  Pval (DeltaN.cellHom.{u} x.unop.left.shape ((DeltaN.cellEquiv x.unop.left.shape).symm a) ≫
    x.unop.hom)

variable {I Pval}

/-- The families of a predicate on boxes that is monotone for the inclusion of boxes are
monotone along the morphisms over `I`. -/
theorem boxFam_mono (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')
    {x x' : (Over (DeltaN.of.{u} I))ᵒᵖ} (f : x ⟶ x') (a : Fin (DeltaN.numCells x.unop.left.shape))
    (a' : Fin (DeltaN.numCells x'.unop.left.shape))
    (h : (DeltaN.cut n).map ((Over.forget (DeltaN.of.{u} I)).op.map f) a = some a') :
    boxFam I Pval x a → boxFam I Pval x' a' := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv x.unop.left.shape).surjective a
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv x'.unop.left.shape).surjective a'
  have hb := DeltaN.boxLE_of_cut_map_eq_some f.unop.left x.unop.hom c c' h
  have hw : f.unop.left ≫ x.unop.hom = x'.unop.hom := Over.w f.unop
  have hb' : DeltaN.BoxLE (DeltaN.cellHom.{u} x.unop.left.shape c ≫ x.unop.hom)
      (DeltaN.cellHom.{u} x'.unop.left.shape c' ≫ x'.unop.hom) :=
    (congrArg (fun y => DeltaN.BoxLE (DeltaN.cellHom.{u} x.unop.left.shape c ≫ x.unop.hom)
      (DeltaN.cellHom.{u} x'.unop.left.shape c' ≫ y)) hw).mp hb
  unfold boxFam
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hmono _ _ hb'

variable (I Pval)

/-- The map from the nerve of the opposite of `Δⁿ_{/I}` to a pullback of the truth values
along the nerve of the cut functor given by a predicate on the morphisms from the corolla to
`I`, monotone for the inclusion of boxes: it sends `x` to the family of the values of the
predicate at the cells of `x`. -/
noncomputable def boxAlg (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ') :
    NDelta.over.{u} I ⟶ C :=
  pullMap (Φ := DeltaN.cut n) sq (Over.forget (DeltaN.of.{u} I)).op (boxFam I Pval)
    fun f a a' h => boxFam_mono hmono f a a' h

variable {I Pval}

/-- The map of a monotone predicate on boxes is an algebra over `Δⁿ_{/I}`. -/
theorem isDeltaAlg_boxAlg (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ') :
    IsDeltaAlg (NDelta.overProj I) p (boxAlg sq I Pval hmono) := by
  refine (isDeltaAlg_pullMap_iff (Φ := DeltaN.cut n) sq (Over.forget (DeltaN.of.{u} I)).op
    (boxFam I Pval) fun f a a' h => boxFam_mono hmono f a a' h).2
    fun {x x'} f _ hin a' => ⟨fun h => ?_, fun ⟨a, ha, h⟩ => boxFam_mono hmono f a a' ha h⟩
  obtain ⟨a, ha, -⟩ := DeltaN.existsUnique_cut_map_eq_some_of_isInert hin a'
  refine ⟨a, ha, ?_⟩
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv x.unop.left.shape).surjective a
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv x'.unop.left.shape).surjective a'
  have he := DeltaN.cellHom_comp_eq_of_isInert hin c c' ha
  have hw : f.unop.left ≫ x.unop.hom = x'.unop.hom := Over.w f.unop
  unfold boxFam at h ⊢
  rw [Equiv.symm_apply_apply] at h ⊢
  have e : DeltaN.cellHom.{u} x'.unop.left.shape c' ≫ x'.unop.hom =
      DeltaN.cellHom.{u} x.unop.left.shape c ≫ x.unop.hom :=
    (congrArg (DeltaN.cellHom.{u} x'.unop.left.shape c' ≫ ·) hw.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.unop.hom) he))
  exact (congrArg Pval e).mp h

end Box

/-! ### The pairs of a predicate on boxes -/

section BoxPair

variable {n : ℕ} {C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (NDelta.cut.{u} n)) {I : Fin n → SimplexCategory}
  {Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop}
  (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')

/-- The family of a predicate on boxes over a morphism `ξ` from the corolla, seen as an object
over `I`, has the value of the predicate at `ξ` as its only member. -/
theorem boxFam_mk_iff (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I)
    (y : Fin (DeltaN.numCells (DeltaN.corolla.{u} n).shape)) :
    boxFam I Pval (op (Over.mk ξ)) y ↔ Pval ξ :=
  iff_of_eq (congrArg Pval ((congrArg (· ≫ ξ) (DeltaN.cellHom_corolla _)).trans
    (Category.id_comp ξ)))

/-- The functor from the opposite of `Δⁿ_{/I}` to the pairs of an object of `Δⁿ` and a family
of propositions given by a monotone predicate on boxes. -/
def boxPair : (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ Pair (DeltaN.cut.{u} n) :=
  Pair.lift (Over.forget (DeltaN.of.{u} I)).op (boxFam I Pval)
    fun f a a' h => boxFam_mono hmono f a a' h

/-- The map of a monotone predicate on boxes factors through the nerve of the pairs. -/
theorem nerveMap_boxPair_comp_pairMap :
    nerveMap (boxPair hmono) ≫ pairMap sq = boxAlg sq I Pval hmono :=
  nerveMap_lift_comp_pairMap sq _ _ _

/-- A vertex of a fibre whose underlying vertex is the vertex of a family has the disjunction
of the family as truth value. -/
theorem fibreVal_iff_of_eq_pullVertex {b : (DeltaN.{u} n)ᵒᵖ}
    (z : (fibre p (nerveVertex b) : SSet.{u}) _⦋0⦌)
    (q : Fin ((DeltaN.cut.{u} n).obj b).card → Prop)
    (hz : z.1 = pullVertex (Φ := DeltaN.cut n) sq b q) : fibreVal t b z ↔ ∃ a, q a := by
  obtain rfl : z = fibreVertex (Φ := DeltaN.cut n) sq b q := Subtype.ext hz
  exact fibreVal_fibreVertex (Φ := DeltaN.cut n) sq b q

end BoxPair

end PropFam

end InfinityCat
