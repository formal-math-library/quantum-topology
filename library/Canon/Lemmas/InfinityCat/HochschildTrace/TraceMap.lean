import Canon.InfinityCat.EnvelopingAlgebra.Trace
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopySquare

/-!
# The trace map

Let a cone exhibit an object `S` as the trace of an associative algebra `T` in a symmetric monoidal
infinity-category.  Then there is a map from `T` to `S` whose composites with the multiplication of
`T` and with the opposite multiplication agree: in the trace the two ends of a product are joined.

The legs of the cone give maps from the values of `T` at the circles with two and with four cells.
The two faces of the interval multiply neighbours on the circle with four cells in two ways, and the
legs do not tell them apart.  With units in all but two of the four cells these are the two
multiplications of `T`.

## Main results

* `Supplements.HochschildTrace.exists_fold`: the maps from the values at the two circles.
* `Supplements.HochschildTrace.exists_traceMap`: the trace map.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FurtherTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements.HochschildTrace

/-! ### Maps with ordered fibres -/

/-- Two maps with ordered fibres are equal if their fibres are. -/
theorem hom_ext_fibre {m n : ℕ} {f g : Ass.Hom m n} (h : ∀ j, f.fibre j = g.fibre j) : f = g := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))) (funext h)
  cases o with
  | none => exact f.toFinPointed.hom.map_point.trans g.toFinPointed.hom.map_point.symm
  | some i => exact Option.ext fun j => (f.mem_fibre i j).symm.trans (h j ▸ g.mem_fibre i j)

/-- The composite of maps with ordered fibres. -/
abbrev comp {l m n : ℕ} (f : Ass.Hom l m) (g : Ass.Hom m n) : Ass.Hom l n :=
  CategoryStruct.comp (obj := Assoc) (X := l) (Y := m) (Z := n) f g

/-- The map with values `f` whose fibres have their usual order. -/
def increasing {m n : ℕ} (f : Fin m → Fin n) : Ass.Hom m n where
  toFinPointed := FinPointed.ofPartial fun i => some (f i)
  fibre j := (List.finRange m).filter fun i => f i = j
  nodup _ := (List.nodup_finRange m).filter _
  mem_fibre i j := by
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨fun h => congrArg some h.2, fun h => ⟨List.mem_finRange i, Option.some_injective _ h⟩⟩

/-- The interval `[n]` in the opposite of the category of intervals. -/
abbrev interval (n : ℕ) : (DeltaN.{u} 1)ᵒᵖ :=
  op (DeltaN.of fun _ => ⦋n⦌)

/-- A face of the interval `[1]`. -/
abbrev side (i : Fin 2) : interval.{u} 1 ⟶ interval 0 :=
  Quiver.Hom.op fun _ => SimplexCategory.δ i

/-- The map from the circle with four cells to the one with two cells for a face of `[1]`. -/
def face (i : Fin 2) : Ass.Hom 4 2 :=
  DeltaN.doubleCircle.{u}.map (side i)

/-- One face multiplies the cells `0` and `1` in this order. -/
theorem comp_face_zero : comp (increasing ![0, 1]) (face.{u} 0) =
    comp (Ass.ofOrdering [0, 1] (by decide)) (increasing ![0]) :=
  hom_ext_fibre fun j => by fin_cases j <;> rfl

/-- One face multiplies the cells `0` and `3` in the opposite order. -/
theorem comp_face_zero' : comp (increasing ![0, 3]) (face.{u} 0) =
    comp (Ass.ofOrdering [1, 0] (by decide)) (increasing ![0]) :=
  hom_ext_fibre fun j => by fin_cases j <;> rfl

/-- The other face keeps the cells `0` and `1` apart. -/
theorem comp_face_one : comp (increasing ![0, 1]) (face.{u} 1) =
    CategoryStruct.id (obj := Assoc) (2 : ℕ) :=
  hom_ext_fibre fun j => by fin_cases j <;> rfl

/-- The other face keeps the cells `0` and `3` apart. -/
theorem comp_face_one' : comp (increasing ![0, 3]) (face.{u} 1) =
    CategoryStruct.id (obj := Assoc) (2 : ℕ) :=
  hom_ext_fibre fun j => by fin_cases j <;> rfl

/-! ### The values of an algebra in the homotopy category -/

/-- A map with ordered fibres as an edge of the associative ∞-operad. -/
def arrow {m n : ℕ} (f : Ass.Hom m n) : Edge (assVertex.{u} m) (assVertex.{u} n) :=
  Edge.mk (assEdge f) (congrArg ULift.up (nerve.edgeMk (C := Assoc) (x := m) (y := n) f).src_eq)
    (congrArg ULift.up (nerve.edgeMk (C := Assoc) (x := m) (y := n) f).tgt_eq)

variable {V : SSet.{u}}

/-- The class of an edge in the homotopy category. -/
abbrev cls {x y : V _⦋0⦌} (e : Edge x y) :
    HomotopyCategory.mk (V := (truncation 2).obj V) x ⟶ HomotopyCategory.mk y :=
  HomotopyCategory.homMk e.toTruncated

/-- A triangle gives a composite, also for edges that have the same simplices as its sides. -/
theorem cls_comp_eq {x y z x' y' z' : V _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (s : Edge.CompStruct e f g) (e' : Edge x' y') (f' : Edge y' z') (g' : Edge x' z')
    (he : e'.edge = e.edge) (hf : f'.edge = f.edge) (hg : g'.edge = g.edge) :
    cls e' ≫ cls f' = cls g' :=
  HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk s.simplex (s.d₂.trans he.symm)
    (s.d₀.trans hf.symm) (s.d₁.trans hg.symm) : Edge.CompStruct e' f' g').toTruncated

/-- The values of a map from the associative ∞-operad at composable maps compose. -/
theorem cls_arrow_comp (T : assNerve.{u} ⟶ V) {l m n : ℕ} (f : Ass.Hom l m) (g : Ass.Hom m n)
    (h : Ass.Hom l n) (w : comp f g = h) :
    cls ((arrow f).map T) ≫ cls ((arrow g).map T) = cls ((arrow h).map T) := by
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff (C := Assoc) (x₀ := l) (x₁ := m) (x₂ := n) f g h).2 w
  let t : Edge.CompStruct (arrow.{u} f) (arrow g) (arrow h) := Edge.CompStruct.mk
    (ULift.up s.simplex) (congrArg ULift.up s.d₂) (congrArg ULift.up s.d₀) (congrArg ULift.up s.d₁)
  exact HomotopyCategory.homMk_comp_homMk (t.map T).toTruncated

/-- The value of a map from the associative ∞-operad at an identity is an identity. -/
theorem cls_arrow_id (T : assNerve.{u} ⟶ V) {n : ℕ} {f : Ass.Hom n n}
    (h : f = CategoryStruct.id (obj := Assoc) n) : cls ((arrow f).map T) = 𝟙 _ := by
  subst h
  have h : arrow.{u} (CategoryStruct.id (obj := Assoc) n) = Edge.id (assVertex n) :=
    Edge.ext (congrArg ULift.up (congrArg Edge.edge (nerve.edgeMk_id (C := Assoc) n)))
  rw [h, Edge.map_id]
  exact HomotopyCategory.homMk_id _

/-! ### Edges that forget no point -/

/-- A map of finite pointed sets, as an edge of the nerve, that sends no other point to the base
point. -/
def IsTotal (x : NFin.{u} _⦋1⦌) : Prop :=
  ∀ i : Fin (ComposableArrows.left x).card, (ComposableArrows.hom x : _ → Option _) i ≠ none

/-- Edges that forget no point compose. -/
theorem isTotal_comp {x y z : NFin.{u} _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (s : Edge.CompStruct e f g) (he : IsTotal e.edge) (hf : IsTotal f.edge) : IsTotal g.edge := by
  rw [← s.d₂] at he
  rw [← s.d₀] at hf
  rw [← s.d₁]
  let F : ComposableArrows FinPtd.{u} 2 := s.simplex
  intro i hi
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (he i)
  refine hf j ?_
  have h := congrFun (F.map_comp (homOfLE (Fin.zero_le 1) : (0 : Fin 3) ⟶ 1)
    (homOfLE (by decide) : (1 : Fin 3) ⟶ 2)) i
  exact (congrArg (Option.bind · _) hj).symm.trans (h.symm.trans hi)

/-- An edge that forgets no point between sets with one point is an identity. -/
theorem IsTotal.eq_σ {x : NFin.{u} _⦋1⦌} (hx : IsTotal x) (h₀ : (ComposableArrows.left x).card = 1)
    (h₁ : (ComposableArrows.right x).card = 1) : x = NFin.σ 0 (NFin.pt 1) := by
  obtain ⟨⟨m⟩, ⟨n⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  obtain rfl : m = 1 := h₀
  obtain rfl : n = 1 := h₁
  refine Eq.trans (congrArg (ComposableArrows.mk₁ (C := FinPtd.{u})) (funext fun i => ?_))
    (nerve.σ_zero_nerveEquiv_symm (FinPtd.of.{u} 1)).symm
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hx i)
  exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j i))

/-! ### The trace map -/

variable {q : V ⟶ NFin.{u}} {T : assNerve.{u} ⟶ V}
  {c : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ V}

/-- The folding followed by the legs of a trace gives maps from the values of the algebra at the
circles with two and with four cells.  They are compatible with both faces. -/
theorem exists_fold (h : IsHochschildTrace q T c) :
    ∃ f : ∀ n : ℕ, Edge (T.app _ (assVertex (2 * n + 2)))
        (c.app _ (nerveEquiv.symm (Join.right 0))), (∀ n, IsTotal (q.app _ (f n).edge)) ∧
      ∀ i, cls ((arrow (face.{u} i)).map T) ≫ cls (f 0) = cls (f 1) := by
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨k, hk, hk₀, hk₁, -⟩ := h.exists_folding
  obtain ⟨γ, hγ, -, hγ'⟩ := h.exists_legs
  have hv (n : ℕ) : (doubleCircleMap ≫ T).app (op ⦋0⦌) (nerveEquiv.symm (interval n)) =
      T.app (op ⦋0⦌) (assVertex (2 * n + 2)) :=
    congrArg (fun x => T.app (op ⦋0⦌) (ULift.up x)) (ComposableArrows.ext₀ rfl)
  let F (n : ℕ) : Edge (T.app _ (assVertex (2 * n + 2)))
      (c.app _ (nerveEquiv.symm (Join.left (interval n)))) :=
    Edge.mk (MapEdge.component k hk₀ hk₁ (nerveEquiv.symm (interval n))).edge
      ((Edge.src_eq _).trans (hv n)) (Edge.tgt_eq _)
  let L (n : ℕ) := (nerve.edgeMk (Join.edge (interval.{u} n) (0 : Fin 1))).map c
  let M (i : Fin 2) := (nerve.edgeMk ((Join.inclLeft _ (Fin 1)).map (side.{u} i))).map c
  have h1 (i : Fin 2) : cls (M i) ≫ cls (L 0) = cls (L 1) := by
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff ((Join.inclLeft _ (Fin 1)).map (side.{u} i))
      (Join.edge (interval.{u} 0) (0 : Fin 1)) (Join.edge (interval.{u} 1) (0 : Fin 1))).2 rfl
    exact HomotopyCategory.homMk_comp_homMk (s.map c).toTruncated
  have h2 (i : Fin 2) : cls ((arrow (face.{u} i)).map T) ≫ cls (F 0) = cls (F 1) ≫ cls (M i) := by
    obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := exists_compStruct_of_homotopy k hk₀ hk₁ (nerve.edgeMk (side.{u} i))
    let d' : Edge (T.app _ (assVertex (2 * 1 + 2)))
        (c.app _ (nerveEquiv.symm (Join.left (interval 0)))) :=
      Edge.mk d.edge (d.src_eq.trans (hv 1)) d.tgt_eq
    refine (cls_comp_eq s ((arrow (face.{u} i)).map T) (F 0) d' ?_ rfl rfl).trans
      (cls_comp_eq t (F 1) (M i) d' rfl ?_ rfl).symm
    · exact congrArg (fun x => T.app (op ⦋1⦌) (ULift.up x))
        (ComposableArrows.ext₁ (F := ComposableArrows.mk₁ (C := Assoc) (face.{u} i))
          (G := ComposableArrows.mk₁ (side.{u} i) ⋙ DeltaN.doubleCircle) rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm)
    · exact congrArg (c.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (by rfl))
  choose f hf using fun n => TwoCells.exists_homMk_eq (cls (F n) ≫ cls (L n))
  refine ⟨f, fun n => ?_, fun i => ?_⟩
  · obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (F n) (L n) (f n)).2 (hf n).symm
    refine isTotal_comp (s.map q) ?_ ?_
    · have e : q.app (op ⦋1⦌) (F n).edge =
          ComposableArrows.mk₁ (DeltaN.circleFolding.{u}.app (interval n)) :=
        (congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ φ)) hk).trans
          (component_nerveHomotopy _ _)
      rw [Edge.map_edge, e]
      exact fun i => Option.some_ne_none _
    · have e : q.app (op ⦋1⦌) (L n).edge = (nerveMap γ).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (Join.edge (interval.{u} n) (0 : Fin 1))) :=
        congrArg (fun φ : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ NFin.{u} => φ.app (op ⦋1⦌)
          (ComposableArrows.mk₁ (Join.edge (interval.{u} n) (0 : Fin 1)))) hγ
      rw [Edge.map_edge, e]
      exact hγ' _
  · refine (congrArg (cls ((arrow (face.{u} i)).map T) ≫ ·) (hf 0)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cls (L 0)) (h2 i)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (cls (F 1) ≫ ·) (h1 i)).trans (hf 1).symm)

/-- **The trace map**: there is a map `t` from an associative algebra to its trace whose composites
with the multiplication and with the opposite multiplication agree. -/
theorem exists_traceMap (h : IsHochschildTrace q T c) :
    ∃ (t : Edge (T.app _ (assVertex 1)) (c.app _ (nerveEquiv.symm (Join.right 0))))
      (e : Edge (T.app _ (assVertex 2)) (c.app _ (nerveEquiv.symm (Join.right 0)))),
      q.app _ t.edge = NFin.σ 0 (NFin.pt 1) ∧
        Nonempty (Edge.CompStruct ((arrow (Ass.ofOrdering [0, 1] (by decide))).map T) t e) ∧
        Nonempty (Edge.CompStruct ((arrow (Ass.ofOrdering [1, 0] (by decide))).map T) t e) := by
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨f, hf, hf'⟩ := exists_fold h
  obtain ⟨γ, hγ, hγ₁, -⟩ := h.exists_legs
  let u : Ass.Hom 1 2 := increasing ![0]
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq (cls ((arrow u).map T) ≫ cls (f 0))
  have key {i : Ass.Hom 2 4} {m : Ass.Hom 2 1} (h₀ : comp i (face.{u} 0) = comp m u)
      (h₁ : comp i (face.{u} 1) = CategoryStruct.id (obj := Assoc) (2 : ℕ)) :
      cls ((arrow m).map T) ≫ cls t = cls (f 0) := by
    have e₀ := (cls_arrow_comp T i (face.{u} 0) _ h₀).trans (cls_arrow_comp T m u _ rfl).symm
    have e₁ := (cls_arrow_comp T i (face.{u} 1) _ rfl).trans (cls_arrow_id T h₁)
    refine (congrArg (cls ((arrow m).map T) ≫ ·) ht).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ cls (f 0)) e₀.symm).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (cls ((arrow i).map T) ≫ ·) ((hf' 0).trans (hf' 1).symm)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ cls (f 0)) e₁).trans (Category.id_comp _))
  refine ⟨t, f 0, ?_, (TwoCells.nonempty_compStruct_iff _ _ _).2 (key comp_face_zero comp_face_one),
    (TwoCells.nonempty_compStruct_iff _ _ _).2 (key comp_face_zero' comp_face_one')⟩
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 ht.symm
  refine (isTotal_comp (s.map q) ?_ (hf 0)).eq_σ ?_ ?_
  · have e : q.app (op ⦋1⦌) ((arrow u).map T).edge =
        AssociativeCut.forgetMap.app (op ⦋1⦌) (assEdge u) :=
      congrArg (fun φ : assNerve.{u} ⟶ NFin.{u} => φ.app (op ⦋1⦌) (assEdge u)) h.isOperadMap.1
    rw [Edge.map_edge, e]
    exact fun i => Option.some_ne_none _
  · exact congrArg (fun x : NFin.{u} _⦋0⦌ => (nerveEquiv x).card) ((t.map q).src_eq.trans
      (congrArg (fun φ : assNerve.{u} ⟶ NFin.{u} => φ.app (op ⦋0⦌) (assVertex 1)) h.isOperadMap.1))
  · exact (congrArg (fun x : NFin.{u} _⦋0⦌ => (nerveEquiv x).card) ((t.map q).tgt_eq.trans
      (congrArg (fun φ : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ NFin.{u} =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm (Join.right 0))) hγ))).trans hγ₁

end Supplements.HochschildTrace
