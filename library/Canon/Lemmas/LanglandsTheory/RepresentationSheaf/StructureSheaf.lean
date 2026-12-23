import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Criterion
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Components
import Canon.Lemmas.LanglandsStatement.UnitTupleClasses

/-!
# The representations of the structure sheaf

The structure sheaf is the sheaf of a representation only if that is a trivial line: at the frame
that identifies an algebra `R` with the components of its point, the scalars of the frame are
injective, so the automorphisms of the frame show that each `R`-point of the group fixes every
vector of `R ⊗ V`, and a frame of the structure sheaf over the ground field that `V` is a line.

## Main results

* `LanglandsTheory.StructureSheafClasses.linearIndependent_mk`: free generators are independent
  classes over `H₀`.
* `LanglandsTheory.StructureSheafClasses.action_eq`: the action is trivial at every algebra.
* `LanglandsTheory.StructureSheafClasses.finrank_eq_one`: the representation is a line.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry CommDGAlgCat
  LanglandsStatement UnitTupleClasses
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory.StructureSheafClasses

variable {k : Type u} [Field k]

/-- A combination of classes with coefficients in `H₀` is the class of the combination. -/
theorem exists_sum_smul_mk {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) {m : ℕ}
    (a : Fin m → zeroCycles R) (w : Fin m → N.cycles 0) :
    ∃ z : N.cycles 0, z.1 = ∑ i, (a i).1 • (w i).1 ∧
      (∑ i, toZeroHomology R (a i) • (QuotientAddGroup.mk (w i) : N.homology 0)) =
        QuotientAddGroup.mk z := by
  let z : Fin m → N.cycles 0 := fun i => ⟨(a i).1 • (w i).1,
    by simpa using N.smul_mem (a i).2.1 (w i).2.1, by
      change N.d _ = 0
      rw [N.d_smul (w i).1 (a i).2.1, (a i).2.2, show N.d (w i).1 = 0 from (w i).2.2, zero_smul,
        smul_zero, smul_zero, add_zero]⟩
  exact ⟨∑ i, z i, map_sum (N.cycles 0).subtype _ _,
    (map_sum (QuotientAddGroup.mk' ((N.boundaries 0).addSubgroupOf (N.cycles 0))) z
      Finset.univ).symm⟩

/-- **Free generators are independent classes** over the homology of degree zero. -/
theorem linearIndependent_mk {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) {m : ℕ}
    {w : Fin m → N.cycles 0} (hw : IsFreelyGenerated N w) :
    LinearIndependent R.zeroHomology fun i => (QuotientAddGroup.mk (w i) : N.homology 0) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  choose a ha using fun i => Ideal.Quotient.mk_surjective (c i)
  obtain rfl : (fun i => toZeroHomology R (a i)) = c := funext ha
  obtain ⟨z, hz, hs⟩ := exists_sum_smul_mk N a w
  have hb : z ∈ (N.boundaries 0).addSubgroupOf (N.cycles 0) :=
    (QuotientAddGroup.eq_zero_iff _).1 (hs.symm.trans hc)
  have hb' : ∑ i, (a i).1 • (w i).1 ∈ N.boundaries 0 := hz ▸ hb
  intro i
  exact Ideal.Quotient.eq_zero_iff_mem.2
    ((hw 0).2 (fun i => (a i).1) (fun i => ⟨(a i).2.1, (a i).2.2⟩) hb' i)

/-- Free generators span the classes over the homology of degree zero. -/
theorem top_le_span_mk {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) {m : ℕ}
    {w : Fin m → N.cycles 0} (hw : IsFreelyGenerated N w) :
    ⊤ ≤ Submodule.span R.zeroHomology
      (Set.range fun i => (QuotientAddGroup.mk (w i) : N.homology 0)) := by
  intro x _
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨r, hr, hb⟩ := (hw 0).1 x.1 x.2
  obtain ⟨z, hz, hs⟩ := exists_sum_smul_mk N (fun i => ⟨r i, (hr i).1, (hr i).2⟩) w
  refine (Submodule.mem_span_range_iff_exists_fun _).2
    ⟨fun i => toZeroHomology R ⟨r i, (hr i).1, (hr i).2⟩, hs.trans (QuotientAddGroup.eq.2 ?_)⟩
  obtain ⟨y, hy, e⟩ := neg_mem hb
  refine ⟨y, hy, e.trans ?_⟩
  change -((∑ i, r i • (w i).1) - x.1) = -z.1 + x.1
  rw [hz, neg_sub, sub_eq_neg_add]

/-- An isomorphism of algebras is injective. -/
theorem injective_of_isIso {A B : CommAlgCat.{u} k} (f : A ⟶ B) (hf : IsIso f) :
    Function.Injective f.hom :=
  fun _ _ h => by
    have e : ∀ x, (inv f).hom (f.hom x) = x := fun x =>
      congrArg (fun φ => φ.hom x) (IsIso.hom_inv_id f)
    exact ((e _).symm.trans (congrArg (inv f).hom h)).trans (e _)

/-- A frame generates freely. -/
theorem isFreelyGenerated_of_frame {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) {v : N.cycles 0}
    (hv : IsFrame N v) : IsFreelyGenerated N fun _ : Fin 1 => v := by
  intro n
  refine ⟨fun z hz => ?_, fun r hr hb i => ?_⟩
  · obtain ⟨r, hr, hd, h⟩ := (hv n).1 z hz
    exact ⟨fun _ => r, fun _ => ⟨hr, hd⟩, by simpa using h⟩
  · obtain rfl := Fin.fin_one_eq_zero i
    exact (hv n).2 (r 0) (hr 0).1 (hr 0).2 (by simpa using hb)

/-- The constants of the forms on a point are bijective on homology. -/
theorem isHomologyBijective_constIncl (R : CommDGAlgCat.{u} k) :
    IsHomologyBijective ((constIncl R).app (op ⦋0⦌)) := by
  refine ⟨fun y hy => ?_, fun a _ ⟨b, hb⟩ => ?_⟩
  · obtain ⟨a, rfl⟩ := DGModule.constIncl_zero_bijective.2 y
    refine ⟨a, 0, DGModule.constIncl_zero_bijective.1 ?_, by rw [map_zero, add_zero]⟩
    rw [((constIncl R).app (op ⦋0⦌)).hom.map_d, hy, map_zero]
  · obtain ⟨c, rfl⟩ := DGModule.constIncl_zero_bijective.2 b
    exact ⟨c, DGModule.constIncl_zero_bijective.1 ((((constIncl R).app (op ⦋0⦌)).hom.map_d c).trans hb)⟩

/-- Tensoring with a space has no kernel if the scalars have none and the images of a basis are
independent. -/
theorem eq_zero_of_scalarExtension_eq_zero {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] {N : Type u} [AddCommGroup N] [Module A N] {W : Type u} [AddCommGroup W]
    [Module k W] {ι : Type*} [Fintype ι] (b : Module.Basis ι k W) (c : R →ₐ[k] A)
    (hc : Function.Injective c) (φ : W →+ N) (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v)
    (hli : LinearIndependent A fun i => φ (b i)) {t : R ⊗[k] W}
    (ht : scalarExtension c φ hφ t = 0) : t = 0 := by
  have e := (Module.Basis.baseChange R b).sum_repr t
  simp only [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at e
  have h : ∀ i, (Module.Basis.baseChange R b).repr t i = 0 := by
    have h0 : ∑ i, c ((Module.Basis.baseChange R b).repr t i) • φ (b i) = 0 := by
      rw [← ht]
      conv_rhs => rw [← e, map_sum]
      rfl
    exact fun i => hc ((Fintype.linearIndependent_iff.1 hli _ h0 i).trans (map_zero c).symm)
  rw [← e]
  exact Finset.sum_eq_zero fun i _ => by rw [h i, TensorProduct.zero_tmul]

variable [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ} {Y : Prestack k}
  {η : powerClassifying k H n ⟶ Y.obj}

omit [Algebra ℚ k] in
/-- Maps to a ring of components act through the classes of cycles of an equal algebra. -/
theorem exists_scalars_of_equiv {A A' B : CommDGAlgCat.{u} k} (h : A = A') (g : A ⟶ B)
    {P R : CommAlgCat.{u} k} (q : zeroCycles A' →ₐ[k] P) (ζ : A'.zeroHomology ≃ₐ[k] P)
    (hq : ∀ a, ζ (CommDGAlgCat.toZeroHomology A' a) = q a) (t : R →ₐ[k] P) :
    ∃ c : R →ₐ[k] B.zeroHomology, ∀ r,
      (∃ a, q (((degreeZeroCycles (k := k)).map (eqToHom h)).hom a) = t r ∧
        c r = CommDGAlgCat.toZeroHomology B (zeroCyclesMap g a)) ∧
      ∀ a, q (((degreeZeroCycles (k := k)).map (eqToHom h)).hom a) = t r →
        c r = CommDGAlgCat.toZeroHomology B (zeroCyclesMap g a) := by
  subst h
  let c₀ := (zeroHomologyMap g).comp (ζ.symm.toAlgHom.comp t)
  have hid : ∀ a, ((degreeZeroCycles (k := k)).map (eqToHom (rfl : A = A))).hom a = a :=
    fun a => rfl
  have hsat : ∀ r a, q a = t r → c₀ r = CommDGAlgCat.toZeroHomology B (zeroCyclesMap g a) :=
    fun r a ha => by
      have hz : ζ.symm (t r) = CommDGAlgCat.toZeroHomology A a := by
        rw [← ha, ← hq, AlgEquiv.symm_apply_apply]
      exact congrArg (zeroHomologyMap g) hz
  refine ⟨c₀, fun r => ⟨?_, fun a ha => hsat r a (hid a ▸ ha)⟩⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ζ.symm (t r))
  have ha' : q a = t r := (hq a).symm.trans ((congrArg ζ ha).trans (ζ.apply_symm_apply _))
  exact ⟨a, (hid a).symm ▸ ha', hsat r a ha'⟩

/-- The algebra of a frame acts on the homology at the point. -/
theorem exists_isScalars {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} {M : SemifreeTuple k}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y)
    (hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M) : ∃ c, e.IsScalars hM c := by
  have hA : M.alg.1 = (simplexAlgebra y.1.2 0).1 := by
    rw [← hM]
    exact congrArg (fun σ => (simplexAlgebra σ 0).1)
      (show (moduleFamilyToAlgebra k).app _ ((Prestack.sectionMap Y E).app _ y) = y.1.2 from
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (sectionMap_moduleFamilyToAlgebra E) _) y)
  obtain ⟨c, hc⟩ := exists_scalars_of_equiv hA ((constIncl M.alg.1).app (op ⦋0⦌))
    (piZeroClass y.1.2 0) (zeroHomologyEquiv y.1.2 0) (zeroHomologyEquiv_toZeroHomology _ 0)
    e.toComponents.hom
  refine ⟨c, fun r => ⟨?_, fun a ha => (hc r).2 a
    ((piZeroClass_apply y.1.2 0 (tupleCycle E y hM a)).trans ha)⟩⟩
  obtain ⟨a, ha, hca⟩ := (hc r).1
  exact ⟨a, (piZeroClass_apply y.1.2 0 (tupleCycle E y hM a)).symm.trans ha, hca⟩

omit [Algebra ℚ k] in
/-- Followed by a triangle and a cast, naturality moves the map of algebras to the front. -/
theorem comp_triangle {C : Type (u + 1)} [Category.{u} C] {o o' A A' X Z : C} {i : o ⟶ A}
    {i' : o' ⟶ A'} {m : o ⟶ o'} {f : A ⟶ A'} {e : A ⟶ X} {e' : A' ⟶ X} (t : X ⟶ Z)
    (hn : i ≫ f = m ≫ i') (he : f ≫ e' = e) : i ≫ e ≫ t = m ≫ i' ≫ e' ≫ t := by
  subst he
  rw [Category.assoc, reassoc_of% hn]

omit [Algebra ℚ k] in
/-- A change of frames changes the map to the components by its map of algebras. -/
theorem toComponents_change {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e e' : TorsorFrame η y) (m : e.torsor ⟶ e'.torsor)
    (c : SSet.Edge.CompStruct ((nerve.edgeMk m).map η.left) e'.edge e.edge) :
    e.toComponents = m.base ≫ e'.toComponents := by
  rw [toComponents_eq, toComponents_eq]
  exact comp_triangle _ (canonicalScalars_naturality η m)
    (nerve.homEquiv_comp (c.map (Y.proj ≫ animatedAlgebras.piZero k)))

/-- **The scalars of a frame are injective** when its map to the components is. -/
theorem injective_of_isScalars {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {M : SemifreeTuple k} {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y)
    {hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M}
    {c : e.torsor.base →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology}
    (hc : e.IsScalars hM c) (hi : Function.Injective e.toComponents.hom) : Function.Injective c := by
  refine (injective_iff_map_eq_zero c).2 fun r hr => hi (Eq.trans ?_ (map_zero _).symm)
  obtain ⟨a, ha, hca⟩ := (hc r).1
  have h0 : toZeroHomology M.alg.1 a = 0 :=
    (bijective_zeroHomologyMap_of_isHomologyBijective (isHomologyBijective_constIncl M.alg.1)).1
      ((zeroHomologyMap_toZeroHomology _ a).trans ((hca.symm.trans hr).trans (map_zero _).symm))
  have h1 : toZeroHomology _ (tupleCycle E y hM a) = 0 :=
    (zeroHomologyMap_toZeroHomology _ a).symm.trans ((congrArg _ h0).trans (map_zero _))
  refine ha.symm.trans ((piZeroClass_apply y.1.2 0 (tupleCycle _ y hM a)).symm.trans ?_)
  rw [← zeroHomologyEquiv_toZeroHomology, h1, map_zero]

variable (η) (V : PowerRepresentation k H n) (h : IsRepresentationSheaf η V (Prestack.structureSheaf Y))
include h

/-- **The action is trivial**: if the structure sheaf is the sheaf of `V`, every point of the
group over every algebra fixes every vector. -/
theorem action_eq (R : CommAlgCat.{u} k) (g : Fin n → HopfAlgebra.Points k H R) (v : V.carrier) :
    V.action R g (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v := by
  obtain ⟨y, ⟨o, e⟩, rfl, hiso⟩ := Frames.exists_frame_isIso η R
  obtain ⟨Φ, hΦ, hfree, hchange, hedge⟩ := isRepresentationSheaf_iff.1 h
  obtain ⟨⟨p, a⟩, hp⟩ := y
  let o : PowerTorsor k H n := ⟨R, PUnit.unit⟩
  let m : o ⟶ o := ⟨𝟙 _, g, rfl⟩
  let l := (nerve.edgeMk m).map η.left
  have hloop : (powerClassifying k H n).hom.app (op ⦋1⦌) (nerve.edgeMk m).edge =
      (animatedAlgebras k).σ 0
        ((powerClassifying k H n).hom.app (op ⦋0⦌) (ComposableArrows.mk₀ o)) := by
    refine Eq.trans (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) ?_)
      (SSet.σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) (0 : Fin 1)
        ((ClassicalPrestack.classifying (powerGroup k H n)).pointsProjection.app (op ⦋0⦌)
          (ComposableArrows.mk₀ o)))
    refine (nerveMap_app_mk₁ (ClassicalPrestack.classifying (powerGroup k H n)).p m).trans ?_
    exact ((congrArg ((nerve (CommAlgCat.{u} k)).σ 0)
      (ComposableArrows.ext₀ rfl : _ = ComposableArrows.mk₀ o.base)).trans (nerve.σ₀_mk₀_eq _)).symm
  have hl : Y.proj.app _ l.edge = (animatedAlgebras k).σ 0
      (Y.proj.app _ (η.left.app _ (ComposableArrows.mk₀ o))) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋1⦌)) _).trans ?_
    exact hloop.trans (congrArg ((animatedAlgebras k).σ 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).symm)
  obtain ⟨e', ε, hε, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_transported_loop Y.property e l hl
  let y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨(p, a), hp⟩
  let ε' : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌ := ⟨(ε.edge, (DGAlgebra k).σ 0 a),
    hε.trans ((congrArg ((animatedAlgebras k).σ 0) hp).trans
      (SSet.σ_naturality_apply (toAnimated k) 0 a).symm)⟩
  have h₁ : (Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε' = y :=
    Subtype.ext (Prod.ext ε.src_eq (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a))
  have h₀ : (Prestack.dgPoints Y : SSet.{u + 1}).δ 0 ε' = y :=
    Subtype.ext (Prod.ext ε.tgt_eq (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) a))
  let X : SemifreeTuple k := tupleOf ((unitSection k).app _ a)
  have hs : Prestack.sectionMap Y (Prestack.structureSheaf Y) =
      Prestack.dgPoints.algebra Y ≫ unitSection k :=
    (InfinityCat.homVertexEquiv _ _).symm_apply_apply _
  have hX : tupleOf ((Prestack.sectionMap Y (Prestack.structureSheaf Y)).app _ y) = X :=
    congrArg tupleOf (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) y)
  have hG : (Prestack.sectionMap Y (Prestack.structureSheaf Y)).app _ ε' =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (show (moduleTuples k).Obj from X))) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) ε').trans ?_
    refine (SSet.σ_naturality_apply (unitSection k) 0 a).trans ?_
    rw [show (unitSection k).app _ a = (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (show (moduleTuples k).Obj from X)) from CoherentNerve.eq_ofNerve_zero _]
    exact (SSet.σ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (0 : Fin 1)
      (ComposableArrows.mk₀ (show (moduleTuples k).Obj from X))).symm.trans
      (congrArg _ (nerve.σ₀_mk₀_eq _))
  have hcard : 0 < X.index.card := by
    rw [show X = unitTuple (simplexAlgebra a 0) from tupleOf_unitSection a]
    exact Nat.one_pos
  let j : Fin X.index.card := ⟨0, hcard⟩
  let P (q : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) p) :=
    fun (M : SemifreeTuple k) (hM : M = X) (i : Fin M.index.card) =>
      Φ y M (hX.trans hM.symm) i ⟨o, q⟩ v
  have key : P e X rfl j = P e' X rfl j := by
    refine eq_of_degenerate X _ hG (P e) (P e') (fun hm₁ hm₀ i i' hi x x' hx hx' => ?_) j
    have hΦ' : ∀ (z : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (hz : z = y) (M : SemifreeTuple k)
        (hMz) (hMy) (i : Fin M.index.card)
        (q : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) z.1.1)
        (q' : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) p),
        q.edge = q'.edge → Φ z M hMz i ⟨o, q⟩ v = Φ y M hMy i ⟨o, q'⟩ v := by
      rintro z rfl M _ _ i q q' hq
      obtain rfl : q = q' := SSet.Edge.ext hq
      rfl
    exact hedge ε' (congrArg tupleOf (SSet.δ_naturality_apply _ 1 ε'))
      (congrArg tupleOf (SSet.δ_naturality_apply _ 0 ε')) i i' hi o
      (SSet.Edge.mk e.edge e.src_eq (e.tgt_eq.trans (congrArg (fun z => z.1.1) h₁).symm))
      (SSet.Edge.mk e'.edge e'.src_eq (e'.tgt_eq.trans (congrArg (fun z => z.1.1) h₀).symm))
      ⟨SSet.Edge.CompStruct.mk c₂.simplex c₂.d₂ c₂.d₀ c₂.d₁⟩ v x x'
      (hx.trans (hΦ' _ h₁ _ _ _ i _ _ rfl).symm) (hx'.trans (hΦ' _ h₀ _ _ _ i' _ _ rfl).symm)
  obtain ⟨c, hc⟩ := exists_isScalars (⟨o, e'⟩ : TorsorFrame η y) hX
  have hi : Function.Injective (TorsorFrame.toComponents (⟨o, e'⟩ : TorsorFrame η y)).hom := by
    have he : (⟨o, e⟩ : TorsorFrame η y).toComponents = (⟨o, e'⟩ : TorsorFrame η y).toComponents :=
      (toComponents_change (⟨o, e⟩ : TorsorFrame η y) ⟨o, e'⟩ m c₁).trans (Category.id_comp _)
    rw [← he]
    exact injective_of_isIso _ hiso
  have hv := (hchange y X hX j ⟨o, e⟩ ⟨o, e'⟩ m ⟨c₁⟩ c hc v).symm.trans key
  rw [← sub_eq_zero]
  let b := Module.finBasis k V.carrier
  choose r hr using fun i => QuotientAddGroup.mk_surjective (Φ y X hX j ⟨o, e'⟩ (b i))
  refine eq_zero_of_scalarExtension_eq_zero b c (injective_of_isScalars _ hc hi) _
    (hΦ y X hX j ⟨o, e'⟩) ?_ ?_
  · exact (funext hr) ▸ linearIndependent_mk _ (hfree y X hX j ⟨o, e'⟩ b r hr)
  · rw [map_sub, sub_eq_zero]
    refine hv.trans ?_
    change _ = scalarExtension _ _ _ (1 ⊗ₜ[k] v)
    exact ((congrArg (· • _) (map_one c)).trans (one_smul _ _)).symm

/-- **The representation is a line**. -/
theorem finrank_eq_one : Module.finrank k V.carrier = 1 := by
  obtain ⟨y, ⟨o, e⟩, rfl, hiso⟩ := Frames.exists_frame_isIso η (CommAlgCat.of k k)
  obtain ⟨Φ, hΦ, hfree, -, -⟩ := isRepresentationSheaf_iff.1 h
  have hX : tupleOf ((Prestack.sectionMap Y (Prestack.structureSheaf Y)).app _ y) =
      unitTuple (simplexAlgebra y.1.2 0) :=
    (congrArg tupleOf (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((InfinityCat.homVertexEquiv _ _).symm_apply_apply _ : Prestack.sectionMap Y
        (Prestack.structureSheaf Y) = Prestack.dgPoints.algebra Y ≫ unitSection k) _) y)).trans
      (tupleOf_unitSection _)
  let j : Fin (unitTuple (simplexAlgebra y.1.2 0)).index.card := (0 : Fin 1)
  let b := Module.finBasis k V.carrier
  choose r hr using fun i => QuotientAddGroup.mk_surjective (Φ y _ hX j ⟨_, e⟩ (b i))
  have hw := hfree y _ hX j ⟨_, e⟩ b r hr
  have hv := isFreelyGenerated_of_frame _ (isFrame_unitCycle (simplexAlgebra y.1.2 0) j)
  have hnt : Nontrivial ((tensorForms (unitTuple (simplexAlgebra y.1.2 0)).alg.1).obj
      (op ⦋0⦌)).zeroHomology := by
    obtain ⟨c, hc⟩ := exists_isScalars (⟨_, e⟩ : TorsorFrame η y) hX
    exact (injective_of_isScalars _ hc (injective_of_isIso _ hiso)).nontrivial
  have e1 := Module.finrank_eq_card_basis
    (Module.Basis.mk (linearIndependent_mk _ hw) (top_le_span_mk _ hw))
  have e2 := Module.finrank_eq_card_basis
    (Module.Basis.mk (linearIndependent_mk _ hv) (top_le_span_mk _ hv))
  simpa using e1.symm.trans e2

end LanglandsTheory.StructureSheafClasses

end
