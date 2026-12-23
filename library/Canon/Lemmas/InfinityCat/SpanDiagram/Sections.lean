import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.KanExtension.InitialUnder
import Canon.Lemmas.InfinityCat.SpanDiagram.Exchange
import Canon.Lemmas.InfinityCat.SpanDiagram.Simplices
import Canon.Lemmas.InfinityCat.SectionsUniversalArrow.RelativeNerve
import Canon.Lemmas.InfinityCat.SpanDiagram.Squares
import Canon.Lemmas.InfinityCat.UnitalLifts.AlgebrasWithUnit

/-!
# Sections over an admissible diagram of correspondences

For a diagram `D` on the intervals of a simplex, the sections of the relative nerve of `D ⋙ F`
that are Cartesian along backward legs and coCartesian along forward legs are the ways of pulling
an object forward and pushing it backward along all the correspondences in `D`.  If `D` is
admissible, evaluation at the first point is a trivial fibration from them to the value there:
they are the coCartesian sections on the intervals starting at the first point, extended by right
Kan extension along the backward legs, and base change makes all forward legs coCartesian.

## Main definitions and results

* `InfinityCat.SpanShape.sections F D`: these sections.
* `InfinityCat.SpanShape.evaluation`: their value at the first point.
* `InfinityCat.SpanShape.evaluation_rlp`: it is a trivial fibration for admissible diagrams.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open MorphismProperty
open InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.SpanShape

open Export (relativeNerve)

variable {O : Type (u + 1)} [Category.{u} O] (F : O ⥤ SSet.{u}) {n : ℕ}
  (D : SpanShape.{u} n ⥤ O)

/-- The projection of the relative nerve of the values of `F` on the diagram. -/
abbrev valueProj : relativeNerve (D ⋙ F) ⟶ nerve (SpanShape.{u} n) :=
  Export.relativeNerve.proj (D ⋙ F)

/-- A map to the values is marked if it is Cartesian along the backward legs and coCartesian
along the forward legs. -/
def IsMarked (G : nerve (SpanShape.{u} n) ⟶ relativeNerve (D ⋙ F)) : Prop :=
  ∀ {x y : SpanShape.{u} n} (h : x ≤ y),
    (x.last = y.last →
      SSet.IsCartesianEdge (valueProj F D) (G.app _ (ComposableArrows.mk₁ (homOfLE h)))) ∧
    (x.first = y.first →
      IsCoCartesianEdge (valueProj F D) (G.app _ (ComposableArrows.mk₁ (homOfLE h))))

/-- The marked sections, as a simplicial subset of the maps to the values. -/
def sections : ((ihom (nerve (SpanShape.{u} n))).obj (relativeNerve (D ⋙ F))).Subcomplex where
  obj Δ := {x | ((ihom (nerve (SpanShape.{u} n))).map (valueProj F D)).app Δ x =
      (SSet.const (homVertexEquiv _ _ (𝟙 (nerve (SpanShape.{u} n)))) :
        (ihom (nerve (SpanShape.{u} n))).obj (relativeNerve (D ⋙ F)) ⟶ _).app Δ x ∧
    x ∈ (fullSubcomplex _
      {s | IsMarked F D ((homVertexEquiv _ _).symm s)}).obj Δ}
  map {U V} φ x hx := by
    refine ⟨?_, (fullSubcomplex _ _).map φ hx.2⟩
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hx.1]

variable {F D}

/-- A map to the sections, read as a family, lies over the shape. -/
theorem uncurry_proj {K : SSet.{u}} (h : K ⟶ (sections F D : SSet.{u})) :
    MonoidalClosed.uncurry (h ≫ (sections F D).ι) ≫ valueProj F D = fst _ _ := by
  have hh : (h ≫ (sections F D).ι) ≫ (ihom (nerve (SpanShape.{u} n))).map (valueProj F D) =
      SSet.const (homVertexEquiv _ _ (𝟙 (nerve (SpanShape.{u} n)))) := by
    ext Δ k
    exact (h.app Δ k).2.1.trans rfl
  rw [← MonoidalClosed.uncurry_natural_right, hh, uncurry_const_homVertexEquiv, Category.comp_id]

/-- A map to the sections, read as a family, is marked at every vertex. -/
theorem isMarked_uncurry {K : SSet.{u}} (h : K ⟶ (sections F D : SSet.{u})) (a : K _⦋0⦌) :
    IsMarked F D (lift (𝟙 _) (const a) ≫ MonoidalClosed.uncurry (h ≫ (sections F D).ι)) := by
  rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  exact (vertex_mem_fullSubcomplex_iff _).1 (h.app _ a).2.2

/-- A family over the shape that is marked at every vertex is a map to the sections. -/
theorem exists_hom_sections {L : SSet.{u}} (G : nerve (SpanShape.{u} n) ⊗ L ⟶ relativeNerve (D ⋙ F))
    (hG : G ≫ valueProj F D = fst _ _)
    (hm : ∀ a : L _⦋0⦌, IsMarked F D (lift (𝟙 _) (const a) ≫ G)) :
    ∃ h : L ⟶ (sections F D : SSet.{u}),
      MonoidalClosed.uncurry (h ≫ (sections F D).ι) = G := by
  have hfull : ∀ a : L _⦋0⦌, (MonoidalClosed.curry G).app _ a ∈
      {s | IsMarked F D ((homVertexEquiv _ _).symm s)} := fun a => by
    change IsMarked F D _
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
    exact hm a
  have heq : MonoidalClosed.curry G ≫ (ihom (nerve (SpanShape.{u} n))).map (valueProj F D) =
      SSet.const (homVertexEquiv _ _ (𝟙 (nerve (SpanShape.{u} n)))) := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hG,
      uncurry_const_homVertexEquiv, Category.comp_id]
  refine ⟨Subcomplex.lift (MonoidalClosed.curry G) ?_, ?_⟩
  · rintro Δ _ ⟨z, rfl⟩
    exact ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app heq Δ) z).trans rfl,
      range_le_fullSubcomplex (MonoidalClosed.curry G) hfull Δ ⟨z, rfl⟩⟩
  · exact (congrArg MonoidalClosed.uncurry (Subcomplex.lift_ι _ _)).trans
      (MonoidalClosed.uncurry_curry G)

/-- The first point. -/
abbrev firstPoint : SpanShape.{u} n := point 0

variable (F D) in
/-- The sections read at the first point. -/
def evaluationAux : (sections F D : SSet.{u}) ⟶ relativeNerve (D ⋙ F) :=
  lift (SSet.const (objVertex firstPoint)) (𝟙 _) ≫ MonoidalClosed.uncurry (sections F D).ι

theorem evaluationAux_proj :
    evaluationAux F D ≫ valueProj F D = SSet.const (objVertex firstPoint) := by
  have h := uncurry_proj (𝟙 (sections F D : SSet.{u}))
  rw [Category.id_comp] at h
  rw [evaluationAux, Category.assoc, h, lift_fst]

variable (F D) in
/-- The value of a section at the first point. -/
def evaluation : (sections F D : SSet.{u}) ⟶ F.obj (D.obj firstPoint) :=
  (exists_eq_comp_valueIncl _ (evaluationAux_proj (F := F) (D := D))).choose

/-- The value at the first point, in the relative nerve. -/
theorem evaluation_valueIncl :
    evaluation F D ≫ valueIncl (D ⋙ F) firstPoint =
      lift (SSet.const (objVertex firstPoint)) (𝟙 _) ≫ MonoidalClosed.uncurry (sections F D).ι :=
  (exists_eq_comp_valueIncl _ (evaluationAux_proj (F := F) (D := D))).choose_spec

/-- The intervals that start at the first point. -/
abbrev Top (n : ℕ) : Type u := {x : SpanShape.{u} n // x.first = 0}

/-- An interval widened to start at the first point. -/
def toTop : SpanShape.{u} n ⥤ Top.{u} n :=
  Monotone.functor (f := fun x : SpanShape.{u} n => (⟨⟨0, x.last, Fin.zero_le _⟩, rfl⟩ : Top n))
    fun _ _ h => ⟨le_rfl, h.2⟩

/-- The intervals starting at the first point, among all. -/
def ofTop : Top.{u} n ⥤ SpanShape.{u} n :=
  Monotone.functor (f := fun x : Top.{u} n => x.1) fun _ _ h => h

/-- An interval lies in its widening. -/
theorem le_ofTop_toTop (b : SpanShape.{u} n) : b ≤ ofTop.obj (toTop.obj b) :=
  le_iff.2 ⟨Fin.zero_le _, le_rfl⟩

/-- Starting at the first point, as a condition on objects of the opposite category. -/
abbrev InTop : (SpanShape.{u} n)ᵒᵖ → Prop := fun b => b.unop.first = 0

/-- An interval widened, below it in the opposite category. -/
def topLeg (b : (SpanShape.{u} n)ᵒᵖ) : KanExtension.Below.{u, u} InTop b :=
  CostructuredArrow.mk (S := ObjectProperty.ι InTop)
    (Y := (⟨op (ofTop.obj (toTop.obj b.unop)), rfl⟩ :
      ObjectProperty.FullSubcategory (InTop (n := n))))
    (homOfLE (le_ofTop_toTop b.unop)).op

/-- The widened interval is the least one that starts at the first point. -/
def isTerminalTopLeg (b : (SpanShape.{u} n)ᵒᵖ) : IsTerminal (topLeg b) :=
  IsTerminal.ofUniqueHom
    (fun a => CostructuredArrow.homMk ⟨(homOfLE (x := ofTop.obj (toTop.obj b.unop))
      (y := a.left.obj.unop) (le_iff.2 ⟨a.left.property.le, a.hom.unop.le.2⟩)).op⟩
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
    fun _ _ => CostructuredArrow.hom_ext _ _
      (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

variable (hF : ∀ X, Quasicategory (F.obj X)) (hD : IsAdmissible F D)
include hF hD

/-- The forward legs of a section are coCartesian when those starting at the first point are, if
the backward legs to these are Cartesian: this is base change. -/
theorem isCoCartesianEdge_of_top (G : nerve (SpanShape.{u} n) ⟶ relativeNerve (D ⋙ F))
    (hG : G ≫ valueProj F D = 𝟙 _)
    (hleg : ∀ b : SpanShape.{u} n, SSet.IsCartesianEdge (valueProj F D)
      (G.app _ (ComposableArrows.mk₁
        (homOfLE (le_ofTop_toTop b)))))
    (htop : ∀ e : (nerve (Top.{u} n)) _⦋1⦌,
      IsCoCartesianEdge (valueProj F D) (G.app _ ((nerveMap ofTop).app _ e)))
    {x y : SpanShape.{u} n} (h : x ≤ y) (hfirst : x.first = y.first) :
    IsCoCartesianEdge (valueProj F D) (G.app _ (ComposableArrows.mk₁ (homOfLE h))) := by
  have : InnerFibration (valueProj F D) := innerFibration_proj (D ⋙ F) fun i => hF _
  have : Quasicategory (relativeNerve (D ⋙ F)) := quasicategory_of_innerFibration (valueProj F D)
  let x' := ofTop.obj (toTop.obj x)
  let y' := ofTop.obj (toTop.obj y)
  have hx : x ≤ x' := le_ofTop_toTop x
  have hy : y ≤ y' := le_ofTop_toTop y
  have h' : x' ≤ y' := ⟨le_rfl, h.2⟩
  have hv : ∀ z, (valueProj F D).app _ (G.app _ (objVertex z)) = objVertex z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG _) (objVertex z)
  obtain ⟨t, ht⟩ : ∃ t : (F.obj (D.obj x')) _⦋0⦌,
      G.app _ (objVertex x') = (valueIncl (D ⋙ F) x').app _ t :=
    ⟨_, eq_valueIncl (congrArg (fun c : ComposableArrows _ 0 => c.obj 0) (hv x'))⟩
  obtain ⟨a, b, c, e₁, f₁, f₁', g₁, sq₁, he₁, hf₁, hf₁', hg₁⟩ :=
    exists_exchangeSquare (F := D ⋙ F) (fun i => hF _) (homOfLE hx) (homOfLE hy) (homOfLE h)
      (homOfLE h') (Subsingleton.elim _ _) (hD.terminal hx rfl)
      (hD.exchange hx hy h h' rfl rfl hfirst rfl) t
  let E {a b : SpanShape.{u} n} (hab : a ≤ b) :
      Edge (G.app _ (objVertex a)) (G.app _ (objVertex b)) :=
    ((nerve.edgeMk (homOfLE hab)).map G).ofEq rfl rfl
  have hp : ∀ {z} (w : (F.obj (D.obj z)) _⦋0⦌),
      (valueProj F D).app _ ((valueIncl (D ⋙ F) z).app _ w) = objVertex z := fun {z} w =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (valueIncl_proj (F := D ⋙ F) z) _) w
  refine isCoCartesianEdge_of_exchange (p := valueProj F D) (e := E hx) (f := E h) (f' := E h')
    (g := E hy) ?_ (hleg x) ?_ (hleg y)
    (e₁ := e₁.ofEq rfl ht.symm) (f₁ := f₁) (f₁' := f₁'.ofEq ht.symm rfl) (g₁ := g₁) ?_ he₁ hf₁
    hf₁' hg₁ ((hp a).trans (hv x).symm) ((hp b).trans (hv y).symm) ((hp c).trans (hv y').symm)
  · have key : ∀ {a b c : SpanShape.{u} n} (h₁ : a ≤ b) (h₂ : b ≤ c),
        SSet.Truncated.HomotopyCategory.homMk (E h₁).toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk (E h₂).toTruncated =
        SSet.Truncated.HomotopyCategory.homMk (E (h₁.trans h₂)).toTruncated := fun h₁ h₂ =>
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk (((nerve.nonempty_compStruct_iff _ _ _).2
        (Subsingleton.elim (homOfLE h₁ ≫ homOfLE h₂) (homOfLE (h₁.trans h₂)))).some.map
            G).toTruncated
    rw [key, key]
  · exact (congrArg (fun z => IsCoCartesianEdge (valueProj F D) (G.app _ z))
      (nerve_ext_of_thin fun i => by fin_cases i <;> rfl)).mp
      (htop (ComposableArrows.mk₁ (homOfLE (x := toTop.obj x) (y := toTop.obj y) h')))
  · have key₂ : ∀ z (hz : (valueIncl (D ⋙ F) x').app _ t = z),
        SSet.Truncated.HomotopyCategory.homMk (e₁.ofEq rfl hz).toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk (f₁'.ofEq hz rfl).toTruncated =
        SSet.Truncated.HomotopyCategory.homMk f₁.toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk g₁.toTruncated := by
      rintro _ rfl
      exact sq₁
    exact key₂ _ ht.symm

/-- Legs to the intervals starting at the first point lift to Cartesian edges. -/
theorem exists_cartesian_leg (b : (SpanShape.{u} n)ᵒᵖ) (y : (relativeNerve (D ⋙ F)) _⦋0⦌)
    (hy : (valueProj F D).app _ y = objVertex (ofTop.obj (toTop.obj b.unop))) :
    ∃ e : (relativeNerve (D ⋙ F)) _⦋1⦌, (relativeNerve (D ⋙ F)).δ 0 e = y ∧
      (valueProj F D).app _ e = ComposableArrows.mk₁ (topLeg b).hom.unop ∧
        IsCoCartesianEdge (opFunctor.map (valueProj F D)) (opObjEquiv.symm e) := by
  have hval := eq_valueIncl (congrArg (fun c : ComposableArrows _ 0 => c.obj 0) hy)
  obtain ⟨c, α, h₁, h₀, ht⟩ :=
    hD.terminal (le_ofTop_toTop b.unop) rfl
      (lastValue (show Export.RelativeNerveSimplex (D ⋙ F) ⦋0⦌ from y)
        (congrArg (fun c : ComposableArrows _ 0 => c.obj 0) hy))
  obtain ⟨e, he, heα⟩ := exists_edge_of_pushed (F := D ⋙ F)
    (homOfLE (le_ofTop_toTop b.unop)) c _ α h₁ h₀
  refine ⟨e.edge, e.tgt_eq.trans hval.symm, he, isCoCartesianEdge_op_of_isCartesianEdge ?_⟩
  exact isCartesianEdge_proj (fun i => hF _) _ c e.edge he e.src_eq (heα.symm ▸ ht)

/-- A family that is coCartesian on the intervals starting at the first point and sends the legs
to them to Cartesian edges is marked. -/
theorem isMarked_of_top (G : nerve (SpanShape.{u} n) ⟶ relativeNerve (D ⋙ F))
    (hG : G ≫ valueProj F D = 𝟙 _)
    (hleg : G ∈ KanExtension.legSections.{u, u} (Y := InTop) (valueProj F D) fun b _ => topLeg b)
    (htop : ∀ e : (nerve (Top.{u} n)) _⦋1⦌,
      IsCoCartesianEdge (valueProj F D) (G.app _ ((nerveMap ofTop).app _ e))) :
    IsMarked F D G := by
  have hp : InnerFibration (valueProj F D) := innerFibration_proj (D ⋙ F) fun i => hF _
  have : Quasicategory (relativeNerve (D ⋙ F)) := quasicategory_of_innerFibration (valueProj F D)
  have hleg' : ∀ b : SpanShape.{u} n, SSet.IsCartesianEdge (valueProj F D)
      (G.app _ (ComposableArrows.mk₁
        (homOfLE (le_ofTop_toTop b)))) := fun b => by
    by_cases hb : b.first = 0
    · have hobj : ofTop.obj (toTop.obj b) = b := SpanShape.ext hb.symm rfl
      have he : (ComposableArrows.mk₁ (homOfLE (le_ofTop_toTop b)) : (nerve (SpanShape.{u} n))
          _⦋1⦌) =
            (nerve (SpanShape.{u} n)).σ 0 (objVertex b) := nerve_ext_of_thin fun i => by
        fin_cases i
        · rfl
        · exact hobj
      rw [he, σ_naturality_apply]
      exact isCartesianEdge_of_isInvertibleEdge hp (Edge.id _)
        ((isInvertibleEdge_iff_edge _).2 ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)
    · exact (isCartesianEdge_iff_isCoCartesianEdge_op _).2 (hleg (op b) hb)
  refine fun {x y} h => ⟨fun hlast => ?_, isCoCartesianEdge_of_top hF hD G hG hleg' htop h⟩
  let x' := ofTop.obj (toTop.obj x)
  have hy : y ≤ x' := ⟨Fin.zero_le _, hlast.symm.le⟩
  let t : (nerve (SpanShape.{u} n)) _⦋2⦌ := ComposableArrows.mk₂ (homOfLE h) (homOfLE hy)
  have h₁ : (nerve (SpanShape.{u} n)).δ 1 t = ComposableArrows.mk₁
      (homOfLE (x := x) (y := x') (h.trans hy)) :=
    (nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ (Subsingleton.elim _ _))
  have h₀ : (nerve (SpanShape.{u} n)).δ 0 t = ComposableArrows.mk₁
      (homOfLE (le_ofTop_toTop y)) :=
    (nerve.δ₀_mk₂_eq _ _).trans (nerve_ext_of_thin fun i => by
      fin_cases i
      · rfl
      · exact SpanShape.ext rfl hlast)
  have key := IsCartesianEdge.first_of_triangle hp (G.app _ t)
    (by rw [← δ_naturality_apply, h₀]; exact hleg' y)
    (by rw [← δ_naturality_apply, h₁]; exact hleg' x)
  rw [← δ_naturality_apply] at key
  exact (congrArg (fun e => SSet.IsCartesianEdge (valueProj F D) (G.app _ e))
    (nerve.δ₂_mk₂_eq (homOfLE h) (homOfLE hy))).mp key

omit hF hD in
/-- The first point is strongly initial among the intervals starting there. -/
theorem isStronglyInitial_firstPoint :
    IsStronglyInitial (X := nerve (Top.{u} n))
      (nerveEquiv.symm (toTop.obj (firstPoint : SpanShape.{u} n))) :=
  nerve_boundary_extension_of_isInitial (IsInitial.ofUniqueHom
    (fun x => homOfLE (x := toTop.obj firstPoint) ⟨x.2.le, Fin.zero_le _⟩)
    fun _ _ => Subsingleton.elim _ _)

/-- **Evaluation at the first point is a trivial fibration** for an admissible diagram. -/
theorem evaluation_rlp : (monomorphisms SSet.{u}).rlp (evaluation F D) := by
  intro K L i hi
  have : Mono i := hi
  refine ⟨fun {k b} w => ?_⟩
  let X := relativeNerve (D ⋙ F)
  have : InnerFibration (valueProj F D) := innerFibration_proj (D ⋙ F) fun i => hF _
  have hco : IsCoCartesianFibration (valueProj F D) := by
    simpa only [Category.comp_id] using
      isCoCartesianFibration_proj_comp (F := D ⋙ F) (fun i => hF _) (𝟙 (nerve (SpanShape.{u} n)))
  let P : SSet.{u} := nerve (Top.{u} n)
  let jP : P ⟶ nerve (SpanShape.{u} n) := nerveMap ofTop
  let v₀ : P _⦋0⦌ := nerveEquiv.symm (toTop.obj (firstPoint : SpanShape.{u} n))
  have hv₀ : jP.app _ v₀ = objVertex (firstPoint : SpanShape.{u} n) :=
    nerve_ext_of_thin fun i => by fin_cases i; rfl
  obtain ⟨c, hc₀, hc₁, hcv⟩ :=
    (isStronglyInitial_firstPoint (n := n)).exists_contraction
  let G₀ := MonoidalClosed.uncurry (k ≫ (sections F D).ι)
  have hconst : ∀ {L : SSet.{u}}, lift (SSet.const v₀) (𝟙 L) ≫ jP ▷ L =
      lift (SSet.const (objVertex (firstPoint : SpanShape.{u} n))) (𝟙 L) := fun {L} => by
    refine (lift_whiskerRight _ _ _).trans (congrArg (fun z => lift z (𝟙 L)) ?_)
    exact (SSet.const_comp _ _).trans (congrArg SSet.const hv₀)
  have hk : lift (SSet.const v₀) (𝟙 K) ≫ jP ▷ K ≫ G₀ =
      i ≫ b ≫ valueIncl (D ⋙ F) firstPoint := by
    rw [← Category.assoc, hconst, ← reassoc_of% w.w, evaluation_valueIncl,
      comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left]
  -- the intervals starting at the first point
  obtain ⟨t, htp, hti, ht₀, hte⟩ := hco.exists_family_extension_of_contraction hc₀ hc₁ hcv i
    (fst P L ≫ jP) (jP ▷ K ≫ G₀) (b ≫ valueIncl (D ⋙ F) firstPoint)
    (by rw [Category.assoc, uncurry_proj, whiskerRight_fst, whiskerLeft_fst_assoc])
    (by
      rw [Category.assoc, valueIncl_proj, comp_const, lift_fst_assoc]
      exact ((SSet.const_comp _ _).trans (congrArg SSet.const hv₀)).symm)
    hk fun e a => by
      let c : ComposableArrows (Top.{u} n) 1 := e
      have hm := (isMarked_uncurry k a (x := (c.obj 0).1) (y := (c.obj 1).1)
        (c.map' 0 1).le).2 ((c.obj 0).2.trans (c.obj 1).2.symm)
      have he : jP.app _ e = ComposableArrows.mk₁
          (homOfLE (x := (c.obj 0).1) (y := (c.obj 1).1) (c.map' 0 1).le) :=
        nerve_ext_of_thin fun i => by fin_cases i <;> rfl
      change IsCoCartesianEdge _ (G₀.app _ (jP.app _ e, K.σ 0 a))
      rw [he]
      exact (congrArg (fun z => IsCoCartesianEdge (valueProj F D) (G₀.app _ z))
        (lift_id_const_app_one _ _)).mp hm
  let r : ((KanExtension.chainsIn (Q := SpanShape.{u} n) InTop) : SSet.{u}) ⟶ P :=
    (KanExtension.chainsIn InTop).ι ≫ nerveMap toTop
  have hr : r ≫ jP = (KanExtension.chainsIn (Q := SpanShape.{u} n) InTop).ι := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact nerve_ext_of_thin fun l => SpanShape.ext (x.2 l).symm rfl
  let j : P ⟶ ((KanExtension.chainsIn (Q := SpanShape.{u} n) InTop) : SSet.{u}) :=
    Subcomplex.lift jP (by
      rintro d _ ⟨x, rfl⟩ l
      exact ((show ComposableArrows (Top.{u} n) _ from x).obj l).2)
  have hjr : j ≫ r = 𝟙 P := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine nerve_ext_of_thin fun l => ?_
    exact Subtype.ext (SpanShape.ext
      ((show ComposableArrows (Top.{u} n) _ from x).obj l).2.symm rfl)
  -- right Kan extension
  obtain ⟨G, hGg, hGp, hGleg, hGi⟩ := KanExtension.exists_extension_of_initial_under.{u, u}
    (Y := InTop) (q := valueProj F D) (t := fun b _ => topLeg b)
    (v := 𝟙 (nerve (SpanShape.{u} n)))
    (fun b _ => isTerminalTopLeg b)
    (fun b _ y hy => by
      obtain ⟨e, h₀, he, hc⟩ := exists_cartesian_leg hF hD b y
        (hy.trans (nerve_ext_of_thin fun l => by fin_cases l; rfl))
      exact ⟨e, h₀, he, hc⟩)
    i (r ▷ L ≫ t)
    (by rw [Category.assoc, htp, whiskerRight_fst_assoc, hr, Category.comp_id])
    G₀
    ((((whisker_exchange_assoc r i t).trans (congrArg (r ▷ K ≫ ·) hti)).trans
      ((comp_whiskerRight_assoc r jP K G₀).symm.trans (by rw [hr]))).symm)
    (by rw [uncurry_proj, Category.comp_id])
    fun a b hb => by
      let leg := (topLeg b).hom.unop
      have hm := (isMarked_uncurry k a leg.le).1 rfl
      exact (isCartesianEdge_iff_isCoCartesianEdge_op _).1 hm
  have hjG : jP ▷ L ≫ G = t := by
    rw [show jP = j ≫ (KanExtension.chainsIn InTop).ι from (Subcomplex.lift_ι _ _).symm,
      comp_whiskerRight_assoc, hGg, ← comp_whiskerRight_assoc, hjr, id_whiskerRight,
      Category.id_comp]
  obtain ⟨h, hh⟩ := exists_hom_sections G (hGp.trans (Category.comp_id _)) fun a =>
    isMarked_of_top hF hD _
      (by rw [Category.assoc, hGp, Category.comp_id, lift_fst]) (hGleg a) fun e => by
      rw [NatTrans.comp_app_apply, lift_id_const_app_one]
      exact (congrArg (fun φ : P ⊗ L ⟶ X => φ.app _ ((e, L.σ 0 a) : (P ⊗ L) _⦋1⦌)) hjG).symm ▸
        hte e a
  refine ⟨⟨h, ?_, ?_⟩⟩
  · rw [← cancel_mono (sections F D).ι]
    refine MonoidalClosed.uncurry_injective ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hh, hGi]
  · have : Mono (valueIncl (D ⋙ F) firstPoint) := by
      obtain ⟨Φ, hΦ⟩ := RelativeNerve.exists_fibreIso (D ⋙ F) (firstPoint : SpanShape.{u} n)
      rw [← hΦ]
      infer_instance
    rw [← cancel_mono (valueIncl (D ⋙ F) firstPoint), Category.assoc, evaluation_valueIncl,
      comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left, hh, ← hconst, Category.assoc,
      hjG, ht₀]

end InfinityCat.SpanShape
