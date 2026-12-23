import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.InfinityCat.KanExtension.Single
import Canon.Lemmas.InfinityCat.RightComplete.SingletonCone
import Canon.Lemmas.InfinityCat.Thickening
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# The last term of a tower of covers

Suppose each object of a quasicategory has covers in every degree, their sources lie in classes
`GE k` growing with `k`, covers compose, and a final horn whose last edge is a cover fills when
its first vertex is in that class.  Then the towers of covers with a last term map to the
quasicategory by a trivial fibration: such a tower is a relative right Kan extension from its
last term.

## Main definitions and results

* `InfinityCat.RightCompleteness.IsCoverSystem`, `InfinityCat.RightCompleteness.IsCoverTower`
* `InfinityCat.RightCompleteness.hasLiftingProperty_evalTop`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet Simplicial
  Opposite

noncomputable section

namespace InfinityCat.RightCompleteness

/-- The integers with a greatest element. -/
abbrev Index : Type w := ULift.{w} (WithTop ℤ)

/-- The greatest element. -/
abbrev top : Index.{w} := ULift.up ⊤

/-- An integer as an index. -/
abbrev idx (k : ℤ) : Index.{w} := ULift.up (k : WithTop ℤ)

variable {C : SSet.{w}}

/-- The value of a map on the nerve of the indices at an edge. -/
def edgeValue (G : nerve Index.{w} ⟶ C) {a b : Index.{w}} (h : a ≤ b) : C _⦋1⦌ :=
  G.app _ (ComposableArrows.mk₁ (homOfLE h))

/-- The edge from an integer to the top. -/
def toTopEdge (k : ℤ) : (nerve Index.{w}) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show idx k ≤ top from ULift.up_le.2 le_top))

/-- The faces of the value at a triangle of indices are the values at its edges. -/
theorem exists_faces_edgeValue (G : nerve Index.{w} ⟶ C) {a b c : Index.{w}} (h : a ≤ b)
    (h' : b ≤ c) : ∃ t : C _⦋2⦌, C.δ 0 t = edgeValue G h' ∧ C.δ 1 t = edgeValue G (h.trans h') ∧
      C.δ 2 t = edgeValue G h := by
  refine ⟨G.app _ (ComposableArrows.mk₂ (homOfLE h) (homOfLE h')), ?_, ?_, ?_⟩ <;>
  · refine (NatTrans.naturality_apply G _ _).symm.trans ?_
    exact congrArg (G.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

/-- The source of the value at an edge is the value at its start. -/
theorem δ_one_edgeValue (G : nerve Index.{w} ⟶ C) {a b : Index.{w}} (h : a ≤ b) :
    C.δ 1 (edgeValue G h) = G.app (op ⦋0⦌) (nerveEquiv.symm a) :=
  (NatTrans.naturality_apply G _ _).symm.trans
    (congrArg (G.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

variable (GE : ℤ → Set (C _⦋0⦌)) (Cover : ℤ → C _⦋1⦌ → Prop)

/-- The vertex at the start of a final horn. -/
def firstVertex (n : ℕ) : (Λ[n + 2, Fin.last (n + 2)] : SSet.{w}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_eq_univ _ 0 (by omega)]; trivial⟩

/-- Classes of connective objects and covers that allow towers of covers to be built. -/
structure IsCoverSystem : Prop where
  /-- The classes grow. -/
  mono : Monotone GE
  /-- The source of a cover is in the class. -/
  src_mem {k : ℤ} {e : C _⦋1⦌} : Cover k e → C.δ 1 e ∈ GE k
  /-- Each object has covers. -/
  exists_cover (k : ℤ) (x : C _⦋0⦌) : ∃ e, Cover k e ∧ C.δ 0 e = x
  /-- A cover factors through a later one by a cover. -/
  of_comp {k l : ℤ} (h : k ≤ l) (t : C _⦋2⦌) :
    Cover k (C.δ 1 t) → Cover l (C.δ 0 t) → Cover k (C.δ 2 t)
  /-- Final horns at covers fill when all vertices before the last are in the class. -/
  fill (k : ℤ) (n : ℕ) (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{w}) ⟶ C) :
    Cover k (σ.app _ (NerveCone.lastEdge n)) →
      (∀ v : (Λ[n + 2, Fin.last (n + 2)] : SSet.{w}) _⦋0⦌, v.1 0 ≠ Fin.last (n + 2) →
        σ.app _ v ∈ GE k) →
      ∃ l : Δ[n + 2] ⟶ C, Λ[n + 2, Fin.last (n + 2)].ι ≫ l = σ

/-- The maps on the indices all whose edges from integers are covers. -/
def IsCoverTower (G : nerve Index.{w} ⟶ C) : Prop :=
  (∀ (k l : ℤ) (h : k ≤ l), Cover k
    (edgeValue G (show idx k ≤ idx l from ULift.up_le.2 (WithTop.coe_le_coe.2 h)))) ∧
    ∀ k : ℤ, Cover k (edgeValue G (show idx k ≤ top from ULift.up_le.2 le_top))

/-- The pairs of an index and an object that is in its class if it is an integer. -/
def bounded : Set ((nerve Index.{w} ⊗ C) _⦋0⦌) :=
  {z | ∀ k : ℤ, (z.1.obj 0).down = (k : WithTop ℤ) → z.2 ∈ GE k}

/-- The bounded part of the product. -/
abbrev boundedPart : SSet.{w} := (fullSubcomplex (nerve Index.{w} ⊗ C) (bounded GE) : SSet.{w})

/-- The projection to the indices. -/
abbrev proj : boundedPart GE ⟶ nerve Index.{w} := (fullSubcomplex _ (bounded GE)).ι ≫ fst _ _

/-- The projection to the quasicategory. -/
abbrev projC : boundedPart GE ⟶ C := (fullSubcomplex _ (bounded GE)).ι ≫ snd _ _

/-- The projection to the indices is an inner fibration. -/
theorem innerFibration_proj [Quasicategory C] : InnerFibration (proj GE) := by
  have := innerFibration_fullSubcomplex_ι (bounded GE)
  have := innerFibration_fst (nerve Index.{w}) C
  exact ⟨MorphismProperty.comp_mem _ _ _ (mem_innerFibrations _) (mem_innerFibrations _)⟩

/-- The chains with at most one integer among their terms. -/
def star : (nerve Index.{w}).Subcomplex where
  obj _ := {z | ∃ k : ℤ, ∀ i, (z : ComposableArrows Index.{w} _).obj i = top ∨
    (z : ComposableArrows Index.{w} _).obj i = idx k}
  map _ _ hz := ⟨hz.choose, fun _ => hz.choose_spec _⟩

/-- The top index, seen in the opposite category. -/
abbrev isTop : Index.{w}ᵒᵖ → Prop := fun a => a.unop = top

variable {GE Cover}

/-- Below an integer there is exactly one top. -/
@[instance_reducible]
def uniqueBelow (b : Index.{w}ᵒᵖ) : Unique (KanExtension.Below.{w, w} isTop b) where
  default := CostructuredArrow.mk (Y := (⟨op top, rfl⟩ : ObjectProperty.FullSubcategory isTop))
    (homOfLE (show b.unop ≤ top from ULift.up_le.2 le_top)).op
  uniq a := by
    obtain ⟨⟨⟨a⟩, ha : a = top⟩, ⟨⟨⟩⟩, f⟩ := a
    subst ha
    exact congrArg CostructuredArrow.mk (Subsingleton.elim _ _)

/-- The objects below an integer form a thin category. -/
theorem isThin_below (b : Index.{w}ᵒᵖ) : Quiver.IsThin (KanExtension.Below.{w, w} isTop b) :=
  fun _ _ => ⟨fun _ _ => CostructuredArrow.hom_ext _ _
    (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))⟩

variable [Quasicategory C] (hS : IsCoverSystem GE Cover)

include hS

omit [Quasicategory C] in
/-- A cone on the top over the indices whose edge is a cover is a limit cone. -/
theorem isColimitOver_cone (k : ℤ)
    (F : nerve (Join (KanExtension.Below.{w, w} isTop (op (idx k))) (Fin 1)) ⟶ (boundedPart GE).op)
    (hF : F ≫ opFunctor.map (proj GE) =
      nerveMap (KanExtension.cone.{w, w} isTop (ComposableArrows.mk₀ (op (idx k)))) ≫
        KanExtension.dual (𝟭 Index.{w}ᵒᵖ) (𝟙 _))
    (hcover : letI := uniqueBelow (op (idx.{w} k))
      Cover k ((projC GE).app _ (opObjEquiv (F.app _ NerveCone.coneEdge)))) :
    NerveCone.IsColimitOver (opFunctor.map (proj GE)) F := by
  let := uniqueBelow (op (idx.{w} k))
  have := isThin_below (op (idx.{w} k))
  refine NerveCone.isColimitOver_op_of_cartesian _ _ fun n σ τ hτ hσ => ?_
  have hlast : (τ.app _ (NerveCone.lastEdge n).1).obj 0 = idx k := by
    rw [← show (σ ≫ proj GE).app _ (NerveCone.lastEdge n) =
      τ.app _ (NerveCone.lastEdge n).1 by rw [hτ]; rfl]
    change ((proj GE).app _ (σ.app _ (NerveCone.lastEdge n))).obj 0 = _
    rw [hσ]
    exact congrArg (fun φ : _ ⟶ (nerve Index.{w}).op =>
      (opObjEquiv (φ.app _ NerveCone.coneEdge)).obj 0) hF
  have hmem : ∀ v : (Λ[n + 2, Fin.last (n + 2)] : SSet.{w}) _⦋0⦌, v.1 0 ≠ Fin.last (n + 2) →
      (σ.app _ v).1.2 ∈ GE k := fun v hv => by
    have hle : ((σ.app _ v).1.1).obj 0 ≤ idx k := by
      rw [show (σ.app _ v).1.1 = τ.app _ v.1 from congrArg (fun φ => φ.app _ v) hτ, ← hlast]
      let P : (nerve Index.{w}) _⦋n + 2⦌ := yonedaEquiv τ
      have hP : ∀ {d : ℕ} (s : (Δ[n + 2] : SSet.{w}) _⦋d⦌) (i : Fin (d + 1)),
          (τ.app _ s).obj i = P.obj (s i) := fun {d} s i => by
        obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
        rw [show τ.app _ (stdSimplex.objEquiv.symm f) = (nerve Index.{w}).map f.op P by
          conv_lhs => rw [← yonedaEquiv.symm_apply_apply τ]
          rfl]
        rfl
      rw [hP, hP]
      exact leOfHom (P.map (homOfLE (Fin.le_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 hv))))
    have h := ULift.down_le.2 hle
    rcases hj : (((σ.app _ v).1.1).obj 0).down with _ | j
    · rw [hj] at h
      exact absurd h (WithTop.not_top_le_coe k)
    · rw [hj] at h
      exact hS.mono (WithTop.coe_le_coe.1 h)
        ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ v).2 j hj)
  obtain ⟨l, hl⟩ := hS.fill k n (σ ≫ projC GE)
    (by
      change Cover k ((projC GE).app _ (σ.app _ (NerveCone.lastEdge n)))
      rw [hσ]
      exact hcover) hmem
  have hσe : Λ[n + 2, Fin.last (n + 2)].ι ≫ lift τ l = σ ≫ (fullSubcomplex _ (bounded GE)).ι := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc]
      exact hτ.symm
    · rw [Category.assoc, lift_snd, Category.assoc]
      exact hl
  have hrange : Subcomplex.range (lift τ l) ≤ fullSubcomplex _ (bounded GE) :=
    range_le_fullSubcomplex _ fun y => by
      have hy : y ∈ Λ[n + 2, Fin.last (n + 2)].obj (op ⦋0⦌) := by
        rw [horn_obj_eq_univ _ 0 (by omega)]; trivial
      rw [show (lift τ l).app _ y = (σ.app _ ⟨y, hy⟩).1 from
        congrArg (fun φ => φ.app _ ⟨y, hy⟩) hσe]
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2
  refine ⟨Subcomplex.lift _ hrange, ?_, ?_⟩
  · rw [← cancel_mono (fullSubcomplex _ (bounded GE)).ι, Category.assoc, Subcomplex.lift_ι]
    exact hσe
  · rw [Subcomplex.lift_ι_assoc, lift_fst]

omit [Quasicategory C] in
/-- A map over the indices that is a tower of covers has limit cones outside the top. -/
theorem isColimitOver_outsideCone (G : nerve Index.{w} ⟶ boundedPart GE) (hG : G ≫ proj GE = 𝟙 _)
    (hcov : IsCoverTower Cover (G ≫ projC GE)) (b : Index.{w}ᵒᵖ) (hb : ¬ isTop b) :
    NerveCone.IsColimitOver (opFunctor.map (proj GE))
      (nerveMap (KanExtension.outsideCone.{w, w} isTop b) ≫
        KanExtension.dual (𝟭 Index.{w}ᵒᵖ) G) := by
  obtain ⟨⟨_ | k⟩⟩ := b
  · exact absurd rfl hb
  refine isColimitOver_cone hS k _ ?_ ?_
  · ext d x
    exact congrArg (fun φ : nerve Index.{w} ⟶ _ => opObjEquiv.symm (φ.app d (opObjEquiv
      ((nerveReverseAlong (𝟭 Index.{w}ᵒᵖ)).app d
        ((nerveMap (KanExtension.outsideCone.{w, w} isTop (op (idx k)))).app d x))))) hG
  · refine Eq.mpr (congrArg (Cover k) ?_) (hcov.2 k)
    refine congrArg (fun z => (G ≫ projC GE).app (op ⦋1⦌) z) ?_
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

omit hS in
/-- The edge from an integer to the top lies in the chains with one integer. -/
theorem toTop_mem_star (k : ℤ) :
    toTopEdge.{w} k ∈ star.{w}.obj (op ⦋1⦌) :=
  ⟨k, fun i => by match i with
    | 0 => exact Or.inr rfl
    | 1 => exact Or.inl rfl⟩

omit [Quasicategory C] in
/-- Chosen covers of an object make a map on the chains with one integer. -/
theorem exists_starMap (x : C _⦋0⦌) :
    ∃ g : (star.{w} : SSet.{w}) ⟶ boundedPart GE, g ≫ proj GE = star.ι ∧
      ∀ k, Cover k ((g ≫ projC GE).app _ ⟨_, toTop_mem_star k⟩) ∧
        C.δ 0 ((g ≫ projC GE).app _ ⟨_, toTop_mem_star k⟩) = x := by
  classical
  choose e he het using fun k => hS.exists_cover k x
  have hsrc : ∀ j, C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (e j) ∈ GE j := fun j => by
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) by decide]
    exact hS.src_mem (he j)
  have htgt : ∀ j, C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (e j) = x := fun j => by
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) by decide]
    exact het j
  let E (k : ℤ) : (boundedPart GE) _⦋1⦌ :=
    ⟨(ComposableArrows.mk₁ (homOfLE (show idx k ≤ top from ULift.up_le.2 le_top)), e k),
      fun v => by
        obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
          ⟨_, SimplexCategory.eq_const_of_zero v⟩
        intro j hj
        match i with
        | 0 =>
          obtain rfl : j = k := WithTop.coe_injective hj.symm
          exact hsrc j
        | 1 => exact absurd hj.symm WithTop.coe_ne_top⟩
  let pos : ∀ d : SimplexCategoryᵒᵖ, (nerve Index.{w}).obj d → (Δ[1] : SSet.{w}).obj d :=
    fun d z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => if (z : ComposableArrows Index.{w} d.unop.len).obj i = top then 1 else 0,
        fun i j hij => by
          have h := leOfHom ((z : ComposableArrows Index.{w} d.unop.len).map (homOfLE hij))
          dsimp only
          split_ifs with hi hj
          · exact le_rfl
          · exact absurd (ULift.ext _ top.{w}
              (top_unique (ULift.down_le.2 (le_of_eq_of_le hi.symm h)))) hj
          · exact Fin.zero_le _
          · exact le_rfl⟩)
  have hconst : ∀ k, (boundedPart GE).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (E k) =
      (boundedPart GE).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (E 0) := fun k =>
    Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl) ((htgt k).trans (htgt 0).symm))
  have hwd : ∀ d z k k', (∀ i, (z : ComposableArrows Index.{w} _).obj i = top ∨
      (z : ComposableArrows Index.{w} _).obj i = idx k) →
      (∀ i, (z : ComposableArrows Index.{w} _).obj i = top ∨
        (z : ComposableArrows Index.{w} _).obj i = idx k') →
      (yonedaEquiv.symm (E k)).app d (pos d z) = (yonedaEquiv.symm (E k')).app d (pos d z) := by
    intro d z k k' hk hk'
    by_cases hall : ∀ i, (z : ComposableArrows Index.{w} d.unop.len).obj i = top
    · have hp : pos d z = (Δ[1] : SSet.{w}).map (d.unop.const ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 1) :=
        stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun i => if_pos (hall i))))
      rw [hp, NatTrans.naturality_apply, NatTrans.naturality_apply]
      refine congrArg ((boundedPart GE).map _) ?_
      exact (hconst k).trans (hconst k').symm
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      obtain rfl : k = k' := WithTop.coe_injective (ULift.up_injective
        (((hk i).resolve_left hi).symm.trans ((hk' i).resolve_left hi)))
      rfl
  let g : (star.{w} : SSet.{w}) ⟶ boundedPart GE :=
    { app := fun d => ↾fun z => (yonedaEquiv.symm (E z.2.choose)).app d (pos d z.1)
      naturality := fun d d' φ => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        change (yonedaEquiv.symm (E _)).app d' (pos d' _) =
          (boundedPart GE).map φ ((yonedaEquiv.symm (E z.2.choose)).app d (pos d z.1))
        rw [← NatTrans.naturality_apply]
        exact hwd d' _ _ z.2.choose ((star.{w} : SSet.{w}).map φ z).2.choose_spec
          fun i => z.2.choose_spec _ }
  refine ⟨g, ?_, fun k => ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
    change (ComposableArrows.mk₁ (homOfLE (show idx z.2.choose ≤ top from
      ULift.up_le.2 le_top))).obj (if (z.1 : ComposableArrows Index.{w} _).obj i = top then 1
        else 0) = (z.1 : ComposableArrows Index.{w} _).obj i
    split_ifs with h
    · exact h.symm
    · exact ((z.2.choose_spec i).resolve_left h).symm
  · have hk : g.app _ ⟨_, toTop_mem_star k⟩ = E k := by
      refine (hwd _ _ _ k (toTop_mem_star k).choose_spec fun i => ?_).trans ?_
      · match i with
        | 0 => exact Or.inr rfl
        | 1 => exact Or.inl rfl
      · rw [show pos _ (toTopEdge.{w} k) = yonedaEquiv (𝟙 Δ[1]) from
          stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
            (funext fun (i : Fin 2) => match i with
              | 0 => by
                change (if idx.{w} k = top then (1 : Fin 2) else 0) = 0
                exact if_neg fun h => WithTop.coe_ne_top (congrArg ULift.down h)
              | 1 => by
                change (if top.{w} = top then (1 : Fin 2) else 0) = 1
                exact if_pos rfl))),
          ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    change Cover k ((g.app _ _).1.2) ∧ C.δ 0 ((g.app _ _).1.2) = x
    rw [hk]
    exact ⟨he k, het k⟩

/-- Every object is the last term of a tower of covers. -/
theorem exists_coverTower (x : C _⦋0⦌) :
    ∃ G : nerve Index.{w} ⟶ C, IsCoverTower Cover G ∧ G.app (op ⦋0⦌) (nerveEquiv.symm top) = x := by
  have := innerFibration_proj (C := C) GE
  have := SSet.JoyalHorn.innerFibration_op (F := proj GE)
  obtain ⟨g, hgp, hg⟩ := exists_starMap hS x
  let R := KanExtension.reverseSubcomplex (𝟭 Index.{w}ᵒᵖ) star.{w}
  let f : (R : SSet.{w}) ⟶ (boundedPart GE).op :=
    KanExtension.reverseRestrict (𝟭 Index.{w}ᵒᵖ) star.{w} ≫ opFunctor.map g
  let v : nerve Index.{w}ᵒᵖ ⟶ (nerve Index.{w}).op := KanExtension.dual (𝟭 Index.{w}ᵒᵖ) (𝟙 _)
  have hfv : f ≫ opFunctor.map (proj GE) = R.ι ≫ v := by
    rw [Category.assoc, ← Functor.map_comp, hgp]
    rfl
  have hcn : ∀ b, ¬ isTop b → Subcomplex.range
      (nerveMap (KanExtension.cone.{w, w} isTop (ComposableArrows.mk₀ b))) ≤ R := by
    rintro ⟨⟨_ | k⟩⟩ hb
    · exact absurd rfl hb
    rintro d _ ⟨z, rfl⟩
    refine ⟨k, fun i => ?_⟩
    change ((KanExtension.cone.{w, w} isTop (ComposableArrows.mk₀ (op (idx k)))).obj
      ((z : ComposableArrows _ _).obj i.rev)).unop = top ∨ _
    rcases hz : (z : ComposableArrows _ d.unop.len).obj i.rev with a | a
    · exact Or.inl a.left.property
    · refine Or.inr ?_
      change ((KanExtension.cone.{w, w} isTop (ComposableArrows.mk₀ (op (idx k)))).obj
        ((z : ComposableArrows _ _).obj i.rev)).unop = idx k
      rw [hz, Subsingleton.elim (α := Fin 1) a 0]
      rfl
  obtain ⟨G', hG'f, hG'v, -⟩ := KanExtension.exists_extension_single.{w, w} (Y := isTop)
    (q := opFunctor.map (proj GE)) R
    (fun z hz => ⟨0, fun i => Or.inl (hz i.rev)⟩)
    (fun r z hz hzR => by
      obtain ⟨k, hk⟩ := hzR
      rintro d _ ⟨u, rfl⟩
      refine ⟨k, fun i => ?_⟩
      change ((KanExtension.cone.{w, w} isTop z).obj
        ((u : ComposableArrows _ _).obj i.rev)).unop = top ∨
          ((KanExtension.cone.{w, w} isTop z).obj ((u : ComposableArrows _ _).obj i.rev)).unop = _
      rcases (u : ComposableArrows _ d.unop.len).obj i.rev with a | a
      · exact Or.inl a.left.property
      · have h := hk a.rev
        change (z.obj a.rev.rev).unop = top ∨ (z.obj a.rev.rev).unop = idx k at h
        rwa [Fin.rev_rev] at h)
    f v hfv
    (fun b hb => ⟨Subcomplex.lift _ (hcn b hb) ≫ f, by
      rw [Category.assoc, hfv]
      rfl, by
      obtain ⟨⟨_ | k⟩⟩ := b
      · exact absurd rfl hb
      refine isColimitOver_cone hS k _ ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg _ hfv).trans rfl)
      · refine Eq.mpr (congrArg (Cover k) ?_) (hg k).1
        refine congrArg ((g ≫ projC GE).app (op ⦋1⦌)) (Subtype.ext ?_)
        exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _),
      fun d z hz => rfl⟩)
  let G₁ : nerve Index.{w} ⟶ boundedPart GE :=
    KanExtension.dual (opOp Index.{w}) G' ≫ opFunctorCompOpFunctorIso.hom.app _
  have hrev : ∀ (d : SimplexCategoryᵒᵖ) (y : (nerve Index.{w}).obj d),
      opObjEquiv ((nerveReverseAlong (𝟭 Index.{w}ᵒᵖ)).app d (opObjEquiv
        ((nerveReverseAlong (opOp Index.{w})).app d y))) = y := fun d y =>
    KanExtension.reverse_reverse (𝟭 Index.{w}ᵒᵖ) (opOp Index.{w})
      (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _) d y
  have hG₁ : ∀ k, edgeValue (G₁ ≫ projC GE) (show idx k ≤ top from ULift.up_le.2 le_top) =
      (g ≫ projC GE).app _ ⟨_, toTop_mem_star k⟩ := fun k => by
    have hmem : opObjEquiv ((nerveReverseAlong (opOp Index.{w})).app (op ⦋1⦌)
        (toTopEdge k)) ∈
          R.obj (op ⦋1⦌) := by
      change _ ∈ star.{w}.obj _
      rw [hrev]
      exact toTop_mem_star k
    have h : G'.app (op ⦋1⦌) (opObjEquiv ((nerveReverseAlong (opOp Index.{w})).app (op ⦋1⦌)
        (toTopEdge k))) = f.app _ ⟨_, hmem⟩ :=
      congrArg (fun φ => φ.app _ ⟨_, hmem⟩) hG'f
    refine (congrArg (fun z : (boundedPart GE).op _⦋1⦌ => (opObjEquiv z).1.2) h).trans ?_
    exact congrArg ((g ≫ projC GE).app (op ⦋1⦌)) (Subtype.ext (hrev _ (toTopEdge k)))
  refine ⟨G₁ ≫ projC GE, ⟨fun k l h => ?_, fun k => ?_⟩, ?_⟩
  · obtain ⟨t, h₀, h₁, h₂⟩ := exists_faces_edgeValue (G₁ ≫ projC GE)
      (show idx k ≤ idx l from ULift.up_le.2 (WithTop.coe_le_coe.2 h))
      (show idx l ≤ top from ULift.up_le.2 le_top)
    rw [← h₂]
    refine hS.of_comp h _ ?_ ?_
    · rw [h₁, hG₁]
      exact (hg k).1
    · rw [h₀, hG₁]
      exact (hg l).1
  · rw [hG₁]
    exact (hg k).1
  · refine Eq.trans ?_ ((congrArg (C.δ 0) (hG₁ 0)).trans (hg 0).2)
    refine Eq.trans ?_
      (NatTrans.naturality_apply (G₁ ≫ projC GE) (SimplexCategory.δ (0 : Fin 2)).op _)
    exact congrArg ((G₁ ≫ projC GE).app _) (ComposableArrows.ext₀ rfl)

omit hS [Quasicategory C] in
/-- The value at the top of a family on the indices. -/
theorem uncurry_evalTop {K : SSet.{w}} (l : K ⟶ (ihom (nerve Index.{w})).obj C) :
    l ≫ evalAt C (nerveEquiv.symm top) =
      lift (SSet.const (nerveEquiv.symm top)) (𝟙 K) ≫ MonoidalClosed.uncurry l := by
  change l ≫ lift (SSet.const (nerveEquiv.symm top)) (𝟙 _) ≫ (ihom.ev _).app C = _
  rw [MonoidalClosed.uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

omit hS [Quasicategory C] in
/-- The map of a vertex of a family. -/
theorem homOfVertex_app {J K : SSet.{w}} (l : K ⟶ (ihom J).obj C) (a : K _⦋0⦌) :
    homOfVertex (l.app (op ⦋0⦌) a) =
      lift (𝟙 _) (SSet.const a) ≫ MonoidalClosed.uncurry l := by
  have h : yonedaEquiv.symm (l.app (op ⦋0⦌) a) =
      (SSet.const a : (Δ[0] : SSet.{w}) ⟶ K) ≫ l :=
    yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
      exact congrArg (l.app _) ((SSet.yonedaEquiv_const a).symm))
  rw [homOfVertex, h, MonoidalClosed.uncurry_natural_left, ← Category.assoc, lift_whiskerLeft,
    comp_const]

/-- The last term is a trivial fibration from the towers of covers with a last term. -/
theorem hasLiftingProperty_evalTop (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).ι
      ((fullSubcomplex _ {G | IsCoverTower Cover (homOfVertex G)}).ι ≫
        evalAt C (nerveEquiv.symm top)) := by
  have := innerFibration_proj (C := C) GE
  let T := fullSubcomplex ((ihom (nerve Index.{w})).obj C) {G | IsCoverTower Cover (homOfVertex G)}
  refine ⟨fun {t b} sq => ?_⟩
  have hw := sq.w
  rw [← Category.assoc, uncurry_evalTop] at hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨G, hG, hGx⟩ := exists_coverTower hS (yonedaEquiv b)
    let g : (Δ[0] : SSet.{w}) ⟶ (ihom (nerve Index.{w})).obj C :=
      MonoidalClosed.curry (fst _ _ ≫ G)
    have hg : ∀ a, homOfVertex (g.app (op ⦋0⦌) a) = G := fun a => by
      rw [homOfVertex_app, MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp]
    refine ⟨⟨⟨Subcomplex.lift g (range_le_fullSubcomplex g fun a => by
      change IsCoverTower Cover _
      rw [hg]
      exact hG), ?_, ?_⟩⟩⟩
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
      exact (s.2 fun j => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
    · rw [Subcomplex.lift_ι_assoc, uncurry_evalTop, MonoidalClosed.uncurry_curry, lift_fst_assoc]
      refine yonedaEquiv.injective ?_
      rw [← hGx, yonedaEquiv_comp]
      exact congrArg (G.app _) (SSet.yonedaEquiv_const _)
  let P₀ := MonoidalClosed.uncurry (t ≫ T.ι)
  have hslice : ∀ a, homOfVertex ((t ≫ T.ι).app (op ⦋0⦌) a) = lift (𝟙 _) (SSet.const a) ≫ P₀ :=
    fun a => homOfVertex_app _ a
  have htower : ∀ a, IsCoverTower Cover (lift (𝟙 _) (SSet.const a) ≫ P₀) := fun a => by
    rw [← hslice]
    exact (vertex_mem_fullSubcomplex_iff _).1 (t.app _ a).2
  have hP₁ : Subcomplex.range (lift (fst _ _) P₀) ≤ fullSubcomplex _ (bounded GE) :=
    range_le_fullSubcomplex _ fun y j hj => by
      change (y.1.obj 0).down = _ at hj
      change P₀.app _ y ∈ GE j
      have hy : y.1 = nerveEquiv.symm (idx j) := ComposableArrows.ext₀ (ULift.ext _ _ hj)
      have h := hS.src_mem ((htower y.2).2 j)
      rw [δ_one_edgeValue] at h
      refine Eq.mpr (congrArg (fun z => z ∈ GE j) ?_) h
      refine congrArg (P₀.app (op ⦋0⦌)) (Prod.ext hy ?_)
      exact ((congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => (∂Δ[n] : SSet.{w}).map φ.op y.2)
        (Subsingleton.elim _ (𝟙 _))).trans
          (by rw [op_id]; exact (∂Δ[n] : SSet.{w}).map_id_apply _ y.2)).symm
  let P := Subcomplex.lift _ hP₁
  let B₀ : (KanExtension.chainsIn.{w, w} isTop : SSet.{w}) ⊗ Δ[n] ⟶ nerve Index.{w} ⊗ C :=
    lift (fst _ _ ≫ (KanExtension.chainsIn.{w, w} isTop).ι) (snd _ _ ≫ b)
  have hB : Subcomplex.range B₀ ≤ fullSubcomplex _ (bounded GE) :=
    range_le_fullSubcomplex _ fun y j hj =>
      absurd ((congrArg ULift.down (y.1.2 0)).symm.trans hj).symm WithTop.coe_ne_top
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := KanExtension.exists_boundary_family_extension.{w, w} hn.ne'
    (Y := isTop) (q := proj GE) (v := 𝟙 _) P
    (by rw [Category.comp_id, Subcomplex.lift_ι_assoc, lift_fst])
    (Subcomplex.lift B₀ hB)
    (by rw [Category.comp_id, Subcomplex.lift_ι_assoc, lift_fst])
    (by
      rw [← cancel_mono (fullSubcomplex _ (bounded GE)).ι, Category.assoc, Category.assoc,
        Subcomplex.lift_ι, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, whiskerRight_fst,
          whiskerLeft_fst_assoc]
      · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, whiskerLeft_snd_assoc, ← hw]
        refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
        refine congrArg (P₀.app d) (Prod.ext ?_ rfl)
        exact CategoryTheory.Functor.ext (fun i => y.1.2 i) fun _ _ _ => Subsingleton.elim _ _)
    fun a c hc => by
      refine isColimitOver_outsideCone hS _ ?_ ?_ c hc
      · rw [Category.assoc, Subcomplex.lift_ι_assoc, lift_fst, lift_fst]
      · rw [Category.assoc, Subcomplex.lift_ι_assoc, lift_snd]
        exact htower a
  have hval : (nerve Index.{w}) ◁ ∂Δ[n].ι ≫ G ≫ projC GE = P₀ := by
    rw [reassoc_of% hG₁, Subcomplex.lift_ι_assoc, lift_snd]
  have hcover : ∀ a, IsCoverTower Cover
      (homOfVertex ((MonoidalClosed.curry (G ≫ projC GE)).app (op ⦋0⦌) a)) := fun a => by
    have ha : a ∈ (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).obj (op ⦋0⦌) := fun h => by
      obtain ⟨j, hj⟩ := h 0
      obtain ⟨j', hj'⟩ := h (Fin.last n)
      rw [Subsingleton.elim (α := Fin 1) j' j, hj] at hj'
      exact hn.ne (congrArg Fin.val hj')
    let a' : (∂Δ[n] : SSet.{w}) _⦋0⦌ := ⟨a, ha⟩
    rw [homOfVertex_app, MonoidalClosed.uncurry_curry,
      show lift (𝟙 (nerve Index.{w})) (SSet.const a) = lift (𝟙 _) (SSet.const a') ≫
        nerve Index.{w} ◁ ∂Δ[n].ι by rw [lift_whiskerLeft, const_comp]; rfl,
      Category.assoc, hval]
    exact htower a'
  refine ⟨⟨⟨Subcomplex.lift (MonoidalClosed.curry (G ≫ projC GE))
    (range_le_fullSubcomplex _ hcover), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono T.ι, Category.assoc, Subcomplex.lift_ι, ← MonoidalClosed.curry_natural_left,
      hval]
    exact MonoidalClosed.curry_uncurry _
  · rw [Subcomplex.lift_ι_assoc, uncurry_evalTop, MonoidalClosed.uncurry_curry]
    let c : (KanExtension.chainsIn.{w, w} isTop : SSet.{w}) _⦋0⦌ :=
      ⟨nerveEquiv.symm top, fun _ => rfl⟩
    rw [show lift (SSet.const (nerveEquiv.symm top)) (𝟙 (Δ[n] : SSet.{w})) =
      lift (SSet.const c) (𝟙 _) ≫ (KanExtension.chainsIn.{w, w} isTop).ι ▷ _ by
        rw [lift_whiskerRight, const_comp]; rfl,
      Category.assoc, reassoc_of% hG₂, Subcomplex.lift_ι_assoc, lift_snd, lift_snd_assoc,
      Category.id_comp]

end InfinityCat.RightCompleteness
