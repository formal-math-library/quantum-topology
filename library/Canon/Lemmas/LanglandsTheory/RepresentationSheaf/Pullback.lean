import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Determined

/-!
# Pullbacks of the sheaf of a representation

The sheaf of a representation `V` pulls back to the sheaf of `V` along a map of prestacks under the
classifying one.  A map of labels restricts tuples of group elements, and the sheaf of `V` is also
that of the restriction of `V`, for the composite map.

## Main results

* `LanglandsTheory.isRepresentationSheaf_underlyingPullback`: the pullback;
* `LanglandsTheory.isRepresentationSheaf_relabel`: the restriction.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry LanglandsStatement
  CommDGAlgCat
open scoped TensorProduct

namespace LanglandsTheory

/-- An edge of a nerve, between given objects, depends on the simplex and the map alone. -/
theorem eqToHom_homEquiv_congr {S : SSet.{u + 1}} {x x' y : S _⦋0⦌} {e : SSet.Edge x y}
    {e' : SSet.Edge x' y} (h : e.edge = e'.edge) {C : Type (u + 1)} [Category.{u} C]
    {q q' : S ⟶ nerve C} (hq : q = q') {A B : C} (hA : A = (q.app _ x).obj 0)
    (hB : (q.app _ y).obj 0 = B) (hA' : A = (q'.app _ x').obj 0) (hB' : (q'.app _ y).obj 0 = B) :
    eqToHom hA ≫ nerve.homEquiv (e.map q) ≫ eqToHom hB =
      eqToHom hA' ≫ nerve.homEquiv (e'.map q') ≫ eqToHom hB' := by
  subst hq
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : e = e' := SSet.Edge.ext h
  rfl

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {m m' : ℕ}

/-! ## Along a map of prestacks -/

section Pullback

variable {Y Z : Prestack k} (f : Z ⟶ Y) {η : powerClassifying k H m ⟶ Z.obj}
  {y : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌}

/-- The image of a frame under a map of prestacks. -/
def frameImage (e : TorsorFrame η y) :
    TorsorFrame (η ≫ f.hom) ((Prestack.dgPointsMap f).app _ y) :=
  ⟨e.torsor, e.edge.map (Prestack.Hom.points f)⟩

/-- The image of a frame has the same map to the components. -/
theorem toComponents_frameImage (e : TorsorFrame η y) :
    (frameImage f e).toComponents = e.toComponents :=
  congrArg (componentsAlgebraIso.inv.app e.torsor.base ≫ ·)
    (eqToHom_homEquiv_congr (S := Z.points) (e := e.edge) (e' := e.edge) rfl
      (q := Prestack.Hom.points f ≫ Y.proj ≫ animatedAlgebras.piZero k)
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ animatedAlgebras.piZero k) (Prestack.Hom.points_proj f))) _ _ _ _)

variable [Algebra ℚ k] {V : PowerRepresentation k H m} {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- The cycles of a point of the pullback are those of its image. -/
theorem tupleCycle_underlyingPullback {M : SemifreeTuple k}
    (hM : tupleOf ((Prestack.sectionMap Z ((Prestack.underlyingPullback f).app _ E)).app _ y) = M)
    (a : zeroCycles M.alg.1) :
    tupleCycle ((Prestack.underlyingPullback f).app _ E) y hM a =
      tupleCycle E ((Prestack.dgPointsMap f).app _ y) hM a := by
  unfold tupleCycle
  rfl

/-- The image of a frame acts through the same scalars. -/
theorem isScalars_frameImage (e : TorsorFrame η y) {M : SemifreeTuple k}
    (hM : tupleOf ((Prestack.sectionMap Z ((Prestack.underlyingPullback f).app _ E)).app _ y) = M)
    {c : e.torsor.base →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology}
    (h : e.IsScalars hM c) : (frameImage f e).IsScalars (E := E) hM c := fun r => by
  obtain ⟨⟨a, ha, hca⟩, hall⟩ := h r
  have ht := congrArg (fun t => t.hom r) (toComponents_frameImage f e)
  have hcomp := fun a => congrArg (fun z => π₀.mk (componentPoint (a := ⟨1⟩)
    (MvPolynomial.aeval fun _ => z : MvPolynomial (Fin 1) k →ₐ[k] _)))
      (tupleCycle_underlyingPullback f hM a)
  exact ⟨⟨a, (hcomp a).symm.trans (ha.trans ht.symm), hca⟩,
    fun a ha => hall a ((hcomp a).trans (ha.trans ht))⟩

set_option maxHeartbeats 400000 in -- all clauses of the sheaf at once
/-- **The sheaf of a representation pulls back** to its sheaf. -/
theorem isRepresentationSheaf_underlyingPullback (hE : IsRepresentationSheaf (η ≫ f.hom) V E) :
    IsRepresentationSheaf η V ((Prestack.underlyingPullback f).app _ E) := by
  obtain ⟨Φ, hΦ, hfree, hchange, hedge⟩ := isRepresentationSheaf_iff.1 hE
  refine isRepresentationSheaf_iff.2
    ⟨fun y M hM j e => Φ ((Prestack.dgPointsMap f).app _ y) M hM j (frameImage f e),
    fun y M hM j e => hΦ _ M hM j (frameImage f e),
    fun y M hM j e b w hw => hfree _ M hM j (frameImage f e) b w hw,
    fun y M hM j e e' a ha c hc v => hchange _ M hM j (frameImage f e) (frameImage f e') a
      (ha.map fun s => s.map (Prestack.Hom.points f)) c (isScalars_frameImage f e' hM hc) v, ?_⟩
  clear hfree hchange
  -- the clause on edges, for an edge with given end points
  have key : ∀ (ε : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌)
      (y y' : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (hy : (Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε = y)
      (hy' : (Prestack.dgPoints Y : SSet.{u + 1}).δ 0 ε = y'),
      let S : (moduleFamily k) _⦋1⦌ := (Prestack.sectionMap Y E).app _ ε
      let M : SemifreeTuple k := tupleOf ((moduleFamily k).δ 1 S)
      let M' : SemifreeTuple k := tupleOf ((moduleFamily k).δ 0 S)
      let g : M.level (op ⦋0⦌) ⟶ M'.level (op ⦋0⦌) := moduleEdgeMap S
      ∀ (hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M)
        (hM' : tupleOf ((Prestack.sectionMap Y E).app _ y') = M')
        (i : Fin M.index.card) (j : Fin M'.index.card), g.indexHom i = some j →
        ∀ (o : PowerTorsor k H m)
          (e : SSet.Edge ((η ≫ f.hom).left.app _ (ComposableArrows.mk₀ o)) y.1.1)
          (e' : SSet.Edge ((η ≫ f.hom).left.app _ (ComposableArrows.mk₀ o)) y'.1.1),
          Nonempty (SSet.Edge.CompStruct e (SSet.Edge.mk ε.1.1
            (congrArg (fun z => z.1.1) hy) (congrArg (fun z => z.1.1) hy')) e') →
          ∀ v (x : (levelModule M i).cycles 0) (x' : (levelModule M' j).cycles 0),
            QuotientAddGroup.mk x = Φ _ M hM i ⟨o, e⟩ v →
            QuotientAddGroup.mk x' = Φ _ M' hM' j ⟨o, e'⟩ v →
            (g.maps j).single i 0 x.1 x.2.1 - x'.1 ∈ (levelModule M' j).boundaries 0 := by
    rintro ε _ _ rfl rfl
    exact hedge ε
  intro ε S M M' g hM hM' i j hij o e e' he v x x' hx hx'
  exact key ((Prestack.dgPointsMap f).app _ ε) _ _
    (SSet.δ_naturality_apply (Prestack.dgPointsMap f) 1 ε).symm
    (SSet.δ_naturality_apply (Prestack.dgPointsMap f) 0 ε).symm hM hM' i j hij o
    (e.map (Prestack.Hom.points f)) (e'.map (Prestack.Hom.points f))
    (he.map fun s => s.map (Prestack.Hom.points f)) v x x' hx hx'

end Pullback

/-! ## Along a map of labels -/

section Relabel

variable (k H) in
/-- A map of labels restricts tuples of group elements. -/
def relabelTorsor (f : Fin m → Fin m') : PowerTorsor k H m' ⥤ PowerTorsor k H m where
  obj o := ⟨o.base, PUnit.unit⟩
  map g := ⟨g.base, fun i => g.elem (f i), rfl⟩
  map_id _ := ActedFunctor.QuotientPoint.Hom.ext rfl rfl
  map_comp _ _ := ActedFunctor.QuotientPoint.Hom.ext rfl rfl

variable (k H) in
/-- The restriction of tuples of group elements, on classifying prestacks. -/
def powerRelabel (f : Fin m → Fin m') : powerClassifying k H m' ⟶ powerClassifying k H m :=
  ClassicalPrestack.animatedPointsMap
    { toFunctor := relabelTorsor k H f
      w := rfl }

theorem powerRelabel_vertex (f : Fin m → Fin m') (o : PowerTorsor k H m') :
    (powerRelabel k H f).left.app (op ⦋0⦌) (ComposableArrows.mk₀ o) =
      ComposableArrows.mk₀ ((relabelTorsor k H f).obj o) :=
  ComposableArrows.ext₀ rfl

theorem powerRelabel_edge (f : Fin m → Fin m') {o o' : PowerTorsor k H m'} (a : o ⟶ o') :
    (powerRelabel k H f).left.app (op ⦋1⦌) (nerve.edgeMk a).edge =
      (nerve.edgeMk ((relabelTorsor k H f).map a)).edge :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [Algebra ℚ k] {Y : Prestack k} {η : powerClassifying k H m ⟶ Y.obj}
  {V : PowerRepresentation k H m} {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
  {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}

omit [Algebra ℚ k] in
/-- A frame for the composite with the restriction is a frame. -/
def relabelFrame (f : Fin m → Fin m') (e : TorsorFrame (powerRelabel k H f ≫ η) y) :
    TorsorFrame η y :=
  ⟨(relabelTorsor k H f).obj e.torsor, SSet.Edge.mk e.edge.edge
    (e.edge.src_eq.trans (congrArg (η.left.app _) (powerRelabel_vertex f e.torsor)))
    e.edge.tgt_eq⟩

omit [Algebra ℚ k] in
/-- It has the same map to the components. -/
theorem toComponents_relabelFrame (f : Fin m → Fin m')
    (e : TorsorFrame (powerRelabel k H f ≫ η) y) :
    (relabelFrame f e).toComponents = e.toComponents :=
  congrArg (componentsAlgebraIso.inv.app e.torsor.base ≫ ·)
    (eqToHom_homEquiv_congr (e := (relabelFrame f e).edge) (e' := e.edge) rfl
      (q := Y.proj ≫ animatedAlgebras.piZero k) rfl _ _ _ _)

/-- It acts through the same scalars. -/
theorem isScalars_relabelFrame (f : Fin m → Fin m')
    {e : TorsorFrame (powerRelabel k H f ≫ η) y} {M : SemifreeTuple k}
    {hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M}
    {c : e.torsor.base →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology}
    (h : e.IsScalars hM c) : (relabelFrame f e).IsScalars hM c := fun r => by
  obtain ⟨⟨a, ha, hca⟩, hall⟩ := h r
  have ht := congrArg (fun t => t.hom r) (toComponents_relabelFrame f e)
  exact ⟨⟨a, ha.trans ht.symm, hca⟩, fun a ha => hall a (ha.trans ht)⟩

omit [Algebra ℚ k] in
/-- Free generators stay so when their number is written otherwise. -/
theorem isFreelyGenerated_cast {R : CommDGAlgCat.{u} k} {a b : ℕ} (h : a = b) {N : DGModule R.obj}
    {w : Fin b → N.cycles 0} (hw : IsFreelyGenerated N fun i => w (Fin.cast h i)) :
    IsFreelyGenerated N w := by
  subst h
  exact hw

/-- **The sheaf of a representation is that of its restriction** along a map of labels, for the
composite map. -/
theorem isRepresentationSheaf_relabel (f : Fin m → Fin m') (hE : IsRepresentationSheaf η V E)
    {W : PowerRepresentation k H m'} (θ : W.carrier ≃ₗ[k] V.carrier)
    (hθ : ∀ (R : CommAlgCat.{u} k) (g : Fin m' → HopfAlgebra.Points k H R) w,
      V.action R (g ∘ f) (1 ⊗ₜ[k] θ w) = θ.toLinearMap.lTensor R (W.action R g (1 ⊗ₜ[k] w))) :
    IsRepresentationSheaf (powerRelabel k H f ≫ η) W E := by
  obtain ⟨Φ, hΦ, hfree, hchange, hedge⟩ := isRepresentationSheaf_iff.1 hE
  have hΨ : ∀ y M hM j (e : TorsorFrame (powerRelabel k H f ≫ η) y) (a : k) v,
      Φ y M hM j (relabelFrame f e) (θ (a • v)) =
        algebraMap k ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology a •
          Φ y M hM j (relabelFrame f e) (θ v) := fun y M hM j e a v =>
    (congrArg _ (map_smul θ a v)).trans (hΦ _ M hM j (relabelFrame f e) a _)
  refine isRepresentationSheaf_iff.2
    ⟨fun y M hM j e => (Φ y M hM j (relabelFrame f e)).comp θ.toLinearMap.toAddMonoidHom,
    hΨ, fun y M hM j e b w hw => ?_, fun y M hM j e e' a ha c hc v => ?_, ?_⟩
  · have hd : Module.finrank k V.carrier = Module.finrank k W.carrier := θ.finrank_eq.symm
    exact isFreelyGenerated_cast hd (hfree y M hM j (relabelFrame f e)
      ((b.map θ).reindex (finCongr hd.symm)) (fun i => w (Fin.cast hd i)) fun i => by
        rw [hw, Module.Basis.reindex_apply, Module.Basis.map_apply]
        rfl)
  · obtain ⟨ha⟩ := ha
    refine (hchange y M hM j (relabelFrame f e) (relabelFrame f e') ((relabelTorsor k H f).map a)
      ⟨SSet.Edge.CompStruct.mk ha.simplex (ha.d₂.trans (congrArg (η.left.app _)
        (powerRelabel_edge f a))) ha.d₀ ha.d₁⟩ c (isScalars_relabelFrame f hc) (θ v)).trans ?_
    exact (congrArg _ (hθ _ a.elem v)).trans (scalarExtension_lTensor c (hΨ y M hM j e')
      (hΦ y M hM j (relabelFrame f e')) (fun _ => rfl) _)
  · intro ε S M M' g hM hM' i j hij o e e' he v x x' hx hx'
    obtain ⟨he⟩ := he
    exact hedge ε hM hM' i j hij ((relabelTorsor k H f).obj o) (relabelFrame f ⟨o, e⟩).edge
      (relabelFrame f ⟨o, e'⟩).edge ⟨SSet.Edge.CompStruct.mk he.simplex he.d₂ he.d₀ he.d₁⟩
      (θ v) x x' hx hx'

end Relabel

end LanglandsTheory
