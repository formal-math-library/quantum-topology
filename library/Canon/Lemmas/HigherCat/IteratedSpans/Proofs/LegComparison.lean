import Canon.Lemmas.HigherCat.IteratedSpans.CellOrder
import Canon.Lemmas.HigherCat.IteratedSpans.Proofs.StringCells

/-!
# The legs of a span

A span `G ← M → G'` is the composite of the spans `G ← M = M` and `M = M → G'`.  These two are spans
of maps of spaces, up to equivalence: of Kan fibrations that replace `M → G` and `M → G'`.

## Main definitions

* `HigherCat.SpanLegs.triangleShape`: the shapes in the triangle of a span.

## Main results

* `HigherCat.SpanLegs.exists_isSpanLeg`: the legs of a span.
* `HigherCat.SpanLegs.exists_hom_realize`: the short sides of the triangle.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
  CobordismGeneral.Algebras Supplements

namespace HigherCat.SpanLegs

noncomputable section

variable {n p : ℕ} {m : SegalGamma} {R : Type} [SmallCategory R] {S : Set R}

section Shapes

variable (n p m) in
/-- The shapes of a single step. -/
abbrev StepShape : Type :=
  SpanShape m ((cellIndexFunctor (p + 1) n).obj (⦋1⦌, ⦋0⦌))

variable (n p m) in
/-- The shapes in the triangle of a span. -/
def triangleShape {a : SimplexCategory} (θ : a ⟶ ⦋2⦌) :
    SpanShape m ((cellIndexFunctor (p + 1) n).obj (a, ⦋0⦌)) →o StepShape n p m :=
  (SpanShape.spread _ _ cellDegeneracy_le).comp (SpanShape.map (𝟙 m)
    ((cellIndexFunctor (p + 1) n).map (Prod.mkHom θ (𝟙 _))))

/-- The interval in the triangle. -/
def sideInterval (I : NonemptyInterval (Fin 3)) : NonemptyInterval (Fin 2) :=
  ⟨(Fin.predAbove 0 I.fst, Fin.predAbove 1 I.snd), σ_zero_le_σ_one I.fst_le_snd⟩

variable {a b : SimplexCategory} {θ : a ⟶ ⦋2⦌} {θ' : b ⟶ ⦋2⦌}

/-- The shapes in the triangle are ordered by their intervals and single cells. -/
theorem triangleShape_le (hp : p + 1 < n)
    {x : SpanShape m ((cellIndexFunctor (p + 1) n).obj (a, ⦋0⦌))}
    {y : SpanShape m ((cellIndexFunctor (p + 1) n).obj (b, ⦋0⦌))}
    (h : sideInterval (intervalMap θ.toOrderHom (toCellShape hp (a, ⦋0⦌) x).first) ≤
      sideInterval (intervalMap θ'.toOrderHom (toCellShape hp (b, ⦋0⦌) y).first))
    (h' : (toCellShape hp (a, ⦋0⦌) x).base ≤ (toCellShape hp (b, ⦋0⦌) y).base) :
    triangleShape n p m θ x ≤ triangleShape n p m θ' y := by
  refine (toCellShape_le_iff hp).1 ?_
  refine (toCellShape_spread hp _).trans_le (le_trans ?_ (toCellShape_spread hp _).ge)
  rw [toCellShape_map, toCellShape_map]
  exact ⟨h, ⟨(Subsingleton.elim (α := Fin 1) _ _).le, (Subsingleton.elim (α := Fin 1) _ _).le⟩, h'⟩

/-- The shape of a single cell. -/
theorem toCellShape_base (hp : p + 1 < n) (d : BaseShape n p m) :
    (toCellShape hp (⦋0⦌, ⦋0⦌) d).base = d := by
  refine Eq.trans (congrArg (fun f => SpanShape.map (𝟙 m) ((cellIndexFunctor (p + 1) n).map f) d)
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) :
      (Prod.mkHom default default : (⦋0⦌, ⦋0⦌) ⟶ (⦋0⦌, ⦋0⦌)) = 𝟙 _)) ?_
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The intervals in the directions before the cells do not depend on the side. -/
theorem triangleShape_box (θ θ' : a ⟶ ⦋2⦌)
    (x : SpanShape m ((cellIndexFunctor (p + 1) n).obj (a, ⦋0⦌))) {i : Fin n} (hi : (i : ℕ) < p) :
    (triangleShape n p m θ x).box i = (triangleShape n p m θ' x).box i := by
  have e : (cellIndexFunctor (p + 1) n).map (Prod.mkHom θ (𝟙 _) : (a, ⦋0⦌) ⟶ (⦋2⦌, ⦋0⦌)) i =
      (cellIndexFunctor (p + 1) n).map (Prod.mkHom θ' (𝟙 _) : (a, ⦋0⦌) ⟶ (⦋2⦌, ⦋0⦌)) i := by
    let P (G : SimplexCategory × SimplexCategory ⥤ SimplexCategory) : Prop :=
      G.map (Prod.mkHom θ (𝟙 _) : (a, ⦋0⦌) ⟶ (⦋2⦌, ⦋0⦌)) =
        G.map (Prod.mkHom θ' (𝟙 _) : (a, ⦋0⦌) ⟶ (⦋2⦌, ⦋0⦌))
    change P (if _ then _ else _)
    rw [if_pos (Nat.succ_lt_succ hi)]
    rfl
  exact NonemptyInterval.ext (Prod.ext
    (congrArg (fun f => (cellDegeneracy n (p + 1) 0 i).toOrderHom
      (SimplexCategory.Hom.toOrderHom f (x.box i).fst)) e)
    (congrArg (fun f => (cellDegeneracy n (p + 1) 1 i).toOrderHom
      (SimplexCategory.Hom.toOrderHom f (x.box i).snd)) e))

/-- The sides and the vertices of the triangle of a span are grids of iterated spans. -/
theorem isSpanDiagram_triangleShape {F : (StepShape n p m)ᵒᵖ × R ⥤ SSet.{0}}
    (hF : IsSpanDiagram S m _ F) (θ : a ⟶ ⦋2⦌) :
    IsSpanDiagram S m _ ((restrictShapes (triangleShape n p m θ)).obj F) :=
  have h := isSpanDiagram_spread hF
  ⟨fun r => (h.1 r).comp (𝟙 m) _, fun r hr _ => h.2 r hr _⟩

end Shapes

section Legs

/-- A map of diagrams of Kan complexes is a natural weak equivalence followed by a natural Kan
fibration. -/
theorem exists_fibration {D : Type} [SmallCategory D] {M G : D ⥤ SSet.{0}} (f : M ⟶ G)
    [hM : ∀ x, SSet.KanComplex (M.obj x)] [hG : ∀ x, SSet.KanComplex (G.obj x)] :
    ∃ (M' : D ⥤ SSet.{0}) (ι : M ⟶ M') (f' : M' ⟶ G), (∀ x, IsWeakEquivalence (ι.app x)) ∧
      (∀ x, Fibration (f'.app x)) ∧ ι ≫ f' = f :=
  ⟨hoPullbackFunctor f (𝟙 G),
    hoPullbackFunctor.lift (a := 𝟙 M) (b := f) (by rw [Category.id_comp, Category.comp_id]),
    { app x := hoPullback.snd (f.app x) (𝟙 _)
      naturality _ _ g := hoPullback.map_snd _ _ _ (f.naturality g).symm
        ((𝟙 G : G ⟶ G).naturality g).symm },
    fun x => isWeakEquivalence_hoPullback_lift_id (f.app x), fun _ => fibration_hoPullback_snd _ _,
    NatTrans.ext (funext fun x => hoPullback.lift_snd (a := 𝟙 (M.obj x))
      ((Category.id_comp _).trans (Category.comp_id (f.app x)).symm))⟩

variable (n p m) in
/-- The shapes of the three vertices of the triangle: the two ends of a step, and the step. -/
def vertexShape (u : Fin 3) : BaseShape n p m →o StepShape n p m :=
  triangleShape n p m (SimplexCategory.const ⦋0⦌ ⦋2⦌ u)

/-- A span has a leg to each of its ends. -/
theorem exists_isSpanLeg {F : (StepShape n p m)ᵒᵖ × R ⥤ SSet.{0}} (hF : IsSpanDiagram S m _ F)
    {u : Fin 3} (h : vertexShape n p m u ≤ vertexShape n p m 1) :
    ∃ (M : (BaseShape n p m)ᵒᵖ × R ⥤ SSet.{0})
      (ι : (restrictShapes (vertexShape n p m 1)).obj F ⟶ M)
      (f : M ⟶ (restrictShapes (vertexShape n p m u)).obj F),
      IsSpanLeg S f ∧ (∀ x, IsWeakEquivalence (ι.app x)) ∧ ι ≫ f = (shapeHom h).app F := by
  have hM := isSpanDiagram_triangleShape hF (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
  have hG := isSpanDiagram_triangleShape hF (SimplexCategory.const ⦋0⦌ ⦋2⦌ u)
  have kM x : SSet.KanComplex (((restrictShapes (vertexShape n p m 1)).obj F).obj x) :=
    (hM.1 x.2).kanComplex x.1
  have kG x : SSet.KanComplex (((restrictShapes (vertexShape n p m u)).obj F).obj x) :=
    (hG.1 x.2).kanComplex x.1
  obtain ⟨M, ι, f, hι, hf, e⟩ := exists_fibration ((shapeHom (R := R) h).app F)
  refine ⟨M, ι, f, ⟨hf, ?_, hG, fun i d r hi hd => (hι _).of_comp_left ?_⟩, hι, e⟩
  · exact (isSpanDiagram_iff ι hι kM fun x => isFibrant_of_fibration (f.app x)).1 hM
  · refine Eq.subst (motive := IsWeakEquivalence) (congrArg (fun g => NatTrans.app g (op d, r))
      e).symm ?_
    refine (hF.1 r).isWeakEquivalence (h d) (i := i) ?_
      (fun l hl => triangleShape_box _ _ d (Nat.lt_trans hl hi)) rfl
    exact (congrArg (fun v => (cellDegeneracy n (p + 1) 0 i).toOrderHom
      (((cellIndexFunctor (p + 1) n).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
        (𝟙 ⦋0⦌)) i).toOrderHom v)) hd).trans (congrArg (fun f => SimplexCategory.Hom.toOrderHom f _)
          (cellDegeneracy_of_ne (Nat.succ_lt_succ hi).ne))

end Legs

section Lift

variable {P B Q : Type} [Preorder P] [Preorder B] [Preorder Q] {F : Pᵒᵖ × R ⥤ SSet.{0}}
  {M : Bᵒᵖ × R ⥤ SSet.{0}} {s₀ s₁ : B →o P} {h : s₀ ≤ s₁}
  (ι : (restrictShapes s₁).obj F ⟶ M) {f : M ⟶ (restrictShapes s₀).obj F}
  (e : ι ≫ f = (shapeHom h).app F) {T : Q →o P} {β : Q →o B} (K : Q ⥤ Type)
  (h₀ : s₀.comp β ≤ T) (h₁ : ∀ x, K.obj x → s₁ (β x) ≤ T x)

include e h₀ h₁

/-- The values of a diagram as families of points of a leg. -/
def legLift : (restrictShapes T).obj F ⟶ Functor.prod' (CategoryTheory.Prod.fst _ _ ⋙ K.op)
    (β.monotone.functor.op.prod (𝟭 R)) ⋙ fibrePowers f :=
  fibrePowersLift ((shapeHom h₀).app F)
    (fun x v => F.map (Prod.mkHom (homOfLE (h₁ x.1.unop v)).op (𝟙 x.2)) ≫
      ι.app (op (β x.1.unop), x.2))
    (fun x v => (Category.assoc _ _ _).trans
      ((congrArg (fun g => F.map (Prod.mkHom (homOfLE (h₁ x.1.unop v)).op (𝟙 x.2)) ≫
        NatTrans.app g (op (β x.1.unop), x.2)) e).trans ((F.map_comp _ _).symm.trans
          (congrArg F.map (Prod.ext (Subsingleton.elim _ _) (Category.comp_id _))))))
    fun x y g v => by
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ ((congrArg _ (ι.naturality _)).trans
        (Category.assoc _ _ _).symm))
      refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
      refine (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext (Subsingleton.elim _ _)
        ?_)).trans (F.map_comp _ _))
      exact (Category.comp_id g.2).trans (Category.id_comp g.2).symm

/-- It is an equivalence where the shapes agree. -/
theorem isWeakEquivalence_legLift (hι : ∀ y, IsWeakEquivalence (ι.app y)) (x : Qᵒᵖ × R)
    (hK : Subsingleton (K.obj x.1.unop))
    (hx : IsEmpty (K.obj x.1.unop) → T x.1.unop ≤ s₀ (β x.1.unop))
    (hx' : T x.1.unop ≤ s₁ (β x.1.unop)) : IsWeakEquivalence ((legLift ι e K h₀ h₁).app x) := by
  have key {X Y : P} (h : Y ≤ X) (h' : X ≤ Y) (r : R) :
      IsWeakEquivalence (F.map (Prod.mkHom (homOfLE h).op (𝟙 r))) := by
    have : IsIso (Prod.mkHom (homOfLE h).op (𝟙 r) : (op X, r) ⟶ (op Y, r)) :=
      ⟨Prod.mkHom (homOfLE h').op (𝟙 r), Prod.ext (Subsingleton.elim _ _) (Category.comp_id _),
        Prod.ext (Subsingleton.elim _ _) (Category.comp_id _)⟩
    exact isWeakEquivalence_of_isIso _
  obtain hv | ⟨⟨v⟩⟩ := isEmpty_or_nonempty (K.obj x.1.unop)
  · exact .of_comp_right (isWeakEquivalence_of_isIso (fibrePower.base (f.app (op (β x.1.unop), x.2))
      (K.obj x.1.unop))) ((fibrePower.lift_base _ _ _).symm ▸ key _ (hx hv) _)
  · exact .of_comp_right (isWeakEquivalence_of_isIso (fibrePower.proj
      (f.app (op (β x.1.unop), x.2)) v))
        ((fibrePower.lift_proj _ _ _ _).symm ▸ (key _ hx' _).comp (hι _))

end Lift

/-- A side of the triangle of a span is the span of a leg, if the marked places of a string `σ` lie
in the intervals that the side takes to the whole step, and the others go to one end. -/
theorem exists_hom_realize (hp : p + 1 < n) {F : (StepShape n p m)ᵒᵖ × R ⥤ SSet.{0}}
    (hF : IsSpanDiagram S m _ F) (θ : ⦋1⦌ ⟶ ⦋2⦌) (σ : AdjString ⦋1⦌) (u : Fin 3)
    (h₀ : ∀ i j : Fin 2, i ≤ j → Fin.predAbove 0 (θ.toOrderHom i) ≤ Fin.predAbove 0 u ∧
      Fin.predAbove 1 u ≤ Fin.predAbove 1 (θ.toOrderHom j))
    (h₁ : ∀ i j : Fin 2, i ≤ j → ∀ c : Fin 5, c = 1 ∨ c = 3 → σ.place i ≤ c → c ≤ σ.place j →
      Fin.predAbove 0 (θ.toOrderHom i) = 0 ∧ Fin.predAbove 1 (θ.toOrderHom j) = 1)
    (h₂ : ∀ i j : Fin 2, i ≤ j → (∀ c : Fin 5, c = 1 ∨ c = 3 → σ.place i ≤ c → ¬c ≤ σ.place j) →
      Fin.predAbove 0 u ≤ Fin.predAbove 0 (θ.toOrderHom i) ∧
        Fin.predAbove 1 (θ.toOrderHom j) ≤ Fin.predAbove 1 u)
    (h₃ : ∀ i j : Fin 2, i ≤ j → ∀ c c' : Fin 5, c = 1 ∨ c = 3 → c' = 1 ∨ c' = 3 →
      σ.place i ≤ c → c ≤ σ.place j → σ.place i ≤ c' → c' ≤ σ.place j → c = c') :
    ∃ (M : (BaseShape n p m)ᵒᵖ × R ⥤ SSet.{0})
      (f : M ⟶ (restrictShapes (vertexShape n p m u)).obj F) (hf : IsSpanLeg S f),
      Nonempty ((⟨_, isSpanDiagram_triangleShape hF θ⟩ : EquivalenceCategory _) ⟶
        (realize hp hf (⦋1⦌, ⦋0⦌)).obj (Core.mk (ComposableArrows.mk₀ σ))) := by
  obtain ⟨M, ι, f, hf, hι, e⟩ := exists_isSpanLeg hF (u := u) fun d =>
    triangleShape_le hp ⟨Fin.zero_le _, Fin.le_last _⟩ le_rfl
  let K := (toCellShape hp (⦋1⦌, ⦋0⦌)).monotone.functor ⋙
    chainMarks (n := n) (p := p) (m := m) (ab := (⦋1⦌, ⦋0⦌)) (ComposableArrows.mk₀ σ)
  let β := CellShape.toBase.comp (toCellShape (m := m) hp (⦋1⦌, ⦋0⦌))
  have hI x := (toCellShape (m := m) hp (⦋1⦌, ⦋0⦌) x).first.fst_le_snd
  have h₀' : (vertexShape n p m u).comp β ≤ triangleShape n p m θ := fun x =>
    triangleShape_le hp (h₀ _ _ (hI x)) (toCellShape_base hp _).le
  have h₁' : ∀ x, K.obj x → vertexShape n p m 1 (β x) ≤ triangleShape n p m θ x := fun x v =>
    have h := h₁ _ _ (hI x) v.1 v.2.1 v.2.2.1 v.2.2.2
    triangleShape_le hp ⟨h.1.le, h.2.ge⟩ (toCellShape_base hp _).le
  let L := legLift ι e K h₀' h₁'
  have hL x : IsWeakEquivalence (L.app x) := by
    refine isWeakEquivalence_legLift ι e _ _ _ hι _ ⟨fun v w => Subtype.ext ?_⟩ (fun hx => ?_) ?_
    · exact h₃ _ _ (hI _) _ _ v.2.1 w.2.1 v.2.2.1 v.2.2.2 w.2.2.1 w.2.2.2
    · exact triangleShape_le hp (h₂ _ _ (hI _) fun c hc h h' => hx.elim ⟨c, hc, h, h'⟩)
        (toCellShape_base hp _).ge
    · exact triangleShape_le hp ⟨Fin.zero_le _, Fin.le_last _⟩ (toCellShape_base hp _).ge
  exact ⟨M, f, hf, ⟨⟨L, hL⟩⟩⟩

end

end HigherCat.SpanLegs
