import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.SheafClasses
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Action
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Components
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Frames
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.StructureSheaf

/-!
# A sheaf determines its representation

Two representations with one sheaf are isomorphic.  Over the ground field a frame identifies each
of them with the homology of the value of the sheaf, so with one another.  Every frame comes from
that one along a map of dg points and a change of frames, so the identification holds at every
frame, and the automorphisms of frames over an algebra show that it respects the action.

## Main results

* `LanglandsTheory.exists_edge_from_groundFrame`: the maps of dg points out of a ground frame.
* `LanglandsTheory.exists_equiv_of_isRepresentationSheaf`: the isomorphism.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry CommDGAlgCat
  LanglandsStatement
open scoped TensorProduct

namespace LanglandsTheory

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {Y : Prestack k} {η : powerClassifying k H n ⟶ Y.obj}

omit [Algebra ℚ k] in
variable (η) in
/-- The trivial torsor over the ground field lies over an initial algebra. -/
theorem isStronglyInitial_groundTorsor : IsStronglyInitial (Y.proj.app (op ⦋0⦌)
    (η.left.app _ (ComposableArrows.mk₀
      (⟨CommAlgCat.of k k, PUnit.unit⟩ : PowerTorsor k H n)))) :=
  (congrArg IsStronglyInitial
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)))).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)

omit [Algebra ℚ k] in
variable (η) in
/-- Some point over the ground algebra has a frame over the ground field. -/
theorem exists_groundFrame : ∃ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (_ : SSet.Edge (η.left.app _ (ComposableArrows.mk₀
      (⟨CommAlgCat.of k k, PUnit.unit⟩ : PowerTorsor k H n))) y.1.1),
      y.1.2 = algebraVertex (groundSemifree k) := by
  obtain ⟨f⟩ := (isStronglyInitial_groundTorsor η).nonempty_edge
    ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
  obtain ⟨p, e, hp, -⟩ := Y.property.exists_edge_lift _ f
  exact ⟨⟨(p, algebraVertex (groundSemifree k)), hp⟩, e, rfl⟩

omit [Algebra ℚ k] in
/-- **A ground frame maps to every frame over the ground field.** -/
theorem exists_edge_from_groundFrame {y₀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy₀ : y₀.1.2 = algebraVertex (groundSemifree k))
    (e₀ : SSet.Edge (η.left.app _ (ComposableArrows.mk₀
      (⟨CommAlgCat.of k k, PUnit.unit⟩ : PowerTorsor k H n))) y₀.1.1)
    (e : SSet.Edge (η.left.app _ (ComposableArrows.mk₀
      (⟨CommAlgCat.of k k, PUnit.unit⟩ : PowerTorsor k H n))) y.1.1) :
    ∃ ε : SSet.Edge y₀ y,
      Nonempty (SSet.Edge.CompStruct e₀ (ε.map (Prestack.dgPoints.point Y)) e) := by
  obtain ⟨⟨p₀, a₀⟩, h₀⟩ := y₀
  obtain ⟨⟨p, a⟩, h⟩ := y
  obtain rfl : a₀ = algebraVertex (groundSemifree k) := hy₀
  obtain ⟨S, rfl⟩ : ∃ S, a = algebraVertex S := ⟨_, (algebraVertex_algebraOf a).symm⟩
  let δ : SSet.Edge (algebraVertex (groundSemifree k)) (algebraVertex S) :=
    algebraEdge (R := groundSemifree k) (S := S) (fromGround S.1)
  obtain ⟨c⟩ := (isStronglyInitial_groundTorsor η).nonempty_compStruct (e₀.map Y.proj)
    (SSet.Edge.mk ((toAnimated k).app _ δ.edge)
      ((δ.map (toAnimated k)).src_eq.trans h₀.symm) ((δ.map (toAnimated k)).tgt_eq.trans h.symm))
    (e.map Y.proj)
  obtain ⟨τ, h₂, h₁, hτ⟩ := Y.property.exists_triangle e₀.edge e.edge c.simplex
    (e₀.src_eq.trans e.src_eq.symm) c.d₂ c.d₁
  let ε : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌ := ⟨(Y.points.δ 0 τ, δ.edge),
    (δ_naturality_apply Y.proj 0 τ).trans ((congrArg _ hτ).trans c.d₀)⟩
  exact ⟨SSet.Edge.mk ε
    (Subtype.ext (Prod.ext ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (Y.points.δ 0) h₂).trans e₀.tgt_eq)) δ.src_eq))
    (Subtype.ext (Prod.ext ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (Y.points.δ 0) h₁).trans e.tgt_eq)) δ.tgt_eq)),
    ⟨SSet.Edge.CompStruct.mk τ h₂ rfl h₁⟩⟩

/-- The scalars of a frame that identifies its algebra with the components are bijective. -/
theorem bijective_pointScalars (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y)
    (h : Function.Bijective e.toComponents.hom) : Function.Bijective (pointScalars E e) := by
  have key : ∀ {A B C D P : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) (hCD : C = D) (i : C ≅ P)
      (t : A ⟶ D), t = f ≫ g ≫ eqToHom hCD → Function.Bijective t.hom →
        Function.Bijective (f ≫ g ≫ i.hom).hom := by
    rintro A B C D P f g rfl i _ rfl hf
    have := (ConcreteCategory.isIso_iff_bijective (f ≫ g ≫ eqToHom rfl)).2 hf
    have h' : f ≫ g ≫ i.hom = (f ≫ g ≫ eqToHom rfl) ≫ i.hom := by simp
    rw [h']
    exact ConcreteCategory.bijective_of_isIso _
  have h1 := toComponents_eq e
  generalize e.toComponents = t at h h1
  exact key _ _ (piZero_dgPoint y) (Prestack.sheafPointRing E y) t h1 h

omit [Algebra ℚ k] in
/-- When the scalars are the field, vectors with independent generating classes are the classes. -/
theorem bijective_of_bijective_algebraMap {A N W : Type u} [CommRing A] [Algebra k A]
    [AddCommGroup N] [Module A N] [AddCommGroup W] [Module k W] {d : ℕ}
    (hA : Function.Bijective (algebraMap k A)) (b : Module.Basis (Fin d) k W) {φ : W →+ N}
    (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v)
    (h : Function.Bijective fun r : Fin d → A => ∑ i, r i • φ (b i)) : Function.Bijective φ := by
  have e : ⇑φ = (fun r : Fin d → A => ∑ i, r i • φ (b i)) ∘
      (fun r : Fin d → k => fun i => algebraMap k A (r i)) ∘ b.equivFun := funext fun v => by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    exact Finset.sum_congr rfl fun i _ => hφ _ _
  rw [e]
  exact h.comp ((Function.Bijective.comp_left hA).comp b.equivFun.bijective)

omit [Algebra ℚ k] in
/-- A point of one factor acts through that factor. -/
theorem action_mulSingle (V : PowerRepresentation k H n) (R : CommAlgCat.{u} k) (i : Fin n)
    (g : HopfAlgebra.Points k H R) :
    V.action R (Pi.mulSingle i g) = V.factorAction R i g := by
  rw [PowerRepresentation.action, List.ofFn_eq_map, List.prod_map_eq_pow_single i _ fun j hj _ => by
    rw [Pi.mulSingle_eq_of_ne hj]
    exact RepresentationAction.factorAction_one V j]
  rw [List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i), pow_one,
    Pi.mulSingle_eq_same]

omit [Algebra ℚ k] in
/-- Every frame is a change by the identity of one over the ground field, to which a ground frame
maps. -/
theorem exists_edge_to_frame {y₀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy₀ : y₀.1.2 = algebraVertex (groundSemifree k))
    (e₀ : SSet.Edge (η.left.app _ (ComposableArrows.mk₀
      (⟨CommAlgCat.of k k, PUnit.unit⟩ : PowerTorsor k H n))) y₀.1.1) (e : TorsorFrame η y) :
    ∃ (m : (⟨CommAlgCat.of k k, PUnit.unit⟩ : PowerTorsor k H n) ⟶ e.torsor)
      (e₁ : SSet.Edge (η.left.app _ (ComposableArrows.mk₀
        (⟨CommAlgCat.of k k, PUnit.unit⟩ : PowerTorsor k H n))) y.1.1) (ε : SSet.Edge y₀ y),
      (∀ (V : PowerRepresentation k H n) (v : V.carrier), V.frameChange m v = 1 ⊗ₜ[k] v) ∧
        Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk m).map η.left) e.edge e₁) ∧
          Nonempty (SSet.Edge.CompStruct e₀ (ε.map (Prestack.dgPoints.point Y)) e₁) := by
  let m : (⟨CommAlgCat.of k k, PUnit.unit⟩ : PowerTorsor k H n) ⟶ e.torsor :=
    ⟨CommAlgCat.ofHom (Algebra.ofId k e.torsor.base), 1, rfl⟩
  obtain ⟨e₁, hc⟩ := Frames.exists_changed_frame e m
  obtain ⟨ε, hε⟩ := exists_edge_from_groundFrame hy₀ e₀ e₁
  exact ⟨m, e₁, ε, fun V v => LinearMap.congr_fun (RepresentationAction.action_one V) _, hc, hε⟩

omit [Algebra ℚ k] in
/-- The scalar extension keeps the vectors. -/
theorem scalarExtension_of_eq_one_tmul {R A N W : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] [AddCommGroup N] [Module A N] [AddCommGroup W] [Module k W] (c : R →ₐ[k] A)
    (φ : W →+ N) (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v) {t : R ⊗[k] W} {v : W}
    (ht : t = 1 ⊗ₜ[k] v) : scalarExtension c φ hφ t = φ v := by
  subst ht
  exact (congrArg (· • φ v) (map_one c)).trans (one_smul _ _)

/-- The classes at a frame are those at a ground frame, pushed along the map of dg points. -/
theorem frameClass_eq_push {V : PowerRepresentation k H n}
    {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {cls : ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (_ : TorsorFrame η y),
      V.carrier →+ (Prestack.sheafPair E y).module.toDGModule.homology 0}
    {hcls : ∀ y e (a : k) v, cls y e (a • v) =
      algebraMap k (Prestack.sheafPair E y).alg.1.zeroHomology a • cls y e v}
    (hframe : ∀ y (e e' : TorsorFrame η y) (m : e.torsor ⟶ e'.torsor),
      Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk m).map η.left) e'.edge e.edge) → ∀ v,
        cls y e v = scalarExtension (pointScalars E e') (cls y e') (hcls y e')
          (V.frameChange m v))
    (hedge : ∀ {y y' : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (ε : SSet.Edge y y')
      (o : PowerTorsor k H n) (e : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y.1.1)
      (e' : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y'.1.1),
      Nonempty (SSet.Edge.CompStruct e (ε.map (Prestack.dgPoints.point Y)) e') → ∀ v,
        pairPushClass (Prestack.sheafEdge E ε) (cls y ⟨o, e⟩ v) = cls y' ⟨o, e'⟩ v)
    {o : PowerTorsor k H n} {y₀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {e₀ : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y₀.1.1} {e : TorsorFrame η y}
    {m : o ⟶ e.torsor} {e₁ : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y.1.1}
    {ε : SSet.Edge y₀ y} {v : V.carrier} (hm : V.frameChange m v = 1 ⊗ₜ[k] v)
    (h₁ : Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk m).map η.left) e.edge e₁))
    (h₂ : Nonempty (SSet.Edge.CompStruct e₀ (ε.map (Prestack.dgPoints.point Y)) e₁)) :
    cls y e v = pairPushClass (Prestack.sheafEdge E ε) (cls y₀ ⟨o, e₀⟩ v) :=
  ((hedge ε o e₀ e₁ h₂ v).trans ((hframe y ⟨o, e₁⟩ e m h₁ v).trans
    (scalarExtension_of_eq_one_tmul _ _ (hcls y e) hm))).symm

omit [Algebra ℚ k] in
/-- An algebra with a bijective map from the field is the field. -/
theorem bijective_algebraMap_of_algHom {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] (c : R →ₐ[k] A) (hc : Function.Bijective c)
    (hR : Function.Bijective (algebraMap k R)) : Function.Bijective (algebraMap k A) := by
  have h : ⇑(algebraMap k A) = c ∘ algebraMap k R := funext fun a => (c.commutes a).symm
  rw [h]
  exact hc.comp hR

/-- Over the ground field the scalars of the value of a sheaf at a ground point are the field. -/
theorem bijective_algebraMap_sheafPair (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : y.1.2 = algebraVertex (groundSemifree k))
    (e : TorsorFrame η y) (he : e.torsor = ⟨CommAlgCat.of k k, PUnit.unit⟩) :
    Function.Bijective (algebraMap k (Prestack.sheafPair E y).alg.1.zeroHomology) := by
  refine bijective_algebraMap_of_algHom (pointScalars E e)
    (bijective_pointScalars E e (Frames.bijective_toComponents_ground hy e he)) ?_
  rw [he]
  exact Function.bijective_id

omit [Algebra ℚ k] in
/-- Corresponding vectors with the same images have corresponding scalar extensions. -/
theorem scalarExtension_lTensor {R A N W W' : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] [AddCommGroup N] [Module A N] [AddCommGroup W] [Module k W] [AddCommGroup W']
    [Module k W'] (c : R →ₐ[k] A) {φ : W →+ N} {φ' : W' →+ N}
    (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v)
    (hφ' : ∀ (a : k) v, φ' (a • v) = algebraMap k A a • φ' v) {θ : W →ₗ[k] W'}
    (hθ : ∀ v, φ' (θ v) = φ v) (t : R ⊗[k] W) :
    scalarExtension c φ' hφ' (θ.lTensor R t) = scalarExtension c φ hφ t := by
  induction t with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r v => exact congrArg (c r • ·) (hθ v)

omit [Algebra ℚ k] in
/-- A linear map that respects the actions of all points respects the coactions. -/
theorem coact_comm_of_action {V V' : PowerRepresentation k H n} {θ : V.carrier →ₗ[k] V'.carrier}
    (h : ∀ (R : CommAlgCat.{u} k) (g : Fin n → HopfAlgebra.Points k H R) v,
      V'.action R g (1 ⊗ₜ[k] θ v) = θ.lTensor R (V.action R g (1 ⊗ₜ[k] v))) (i : Fin n)
    (v : V.carrier) : V'.coact i (θ v) = θ.rTensor H (V.coact i v) := by
  let g : HopfAlgebra.Points k H (CommAlgCat.of k H) :=
    HopfAlgebra.Points.ofAlgHom k H (AlgHom.id k H)
  have e : ∀ (W : PowerRepresentation k H n) (w : W.carrier),
      W.action (CommAlgCat.of k H) (Pi.mulSingle i g) (1 ⊗ₜ[k] w) =
        TensorProduct.comm k W.carrier H (W.coact i w) := fun W w => by
    rw [action_mulSingle, RepresentationAction.factorAction_tmul, one_smul]
    exact congrArg (TensorProduct.comm k W.carrier H)
      (LinearMap.congr_fun (LinearMap.lTensor_id W.carrier H) (W.coact i w))
  have h' := h (CommAlgCat.of k H) (Pi.mulSingle i g) v
  rw [e, e] at h'
  refine (TensorProduct.comm k V'.carrier H).injective (h'.trans ?_)
  generalize V.coact i v = t
  induction t with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul w a => rfl

/-- **A sheaf determines its representation**: representations with one sheaf are isomorphic. -/
theorem exists_equiv_of_isRepresentationSheaf {V V' : PowerRepresentation k H n}
    {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (hE : IsRepresentationSheaf η V E)
    (hE' : IsRepresentationSheaf η V' E) :
    ∃ θ : V.carrier ≃ₗ[k] V'.carrier,
      ∀ i v, V'.coact i (θ v) = θ.toLinearMap.rTensor H (V.coact i v) := by
  obtain ⟨cls, hcls, hb, hframe, hedge⟩ := exists_frameClasses (isRepresentationSheaf_iff.1 hE)
  obtain ⟨cls', hcls', hb', hframe', hedge'⟩ :=
    exists_frameClasses (isRepresentationSheaf_iff.1 hE')
  obtain ⟨y₀, e₀, hy₀⟩ := exists_groundFrame η
  -- both representations are the homology at a ground frame
  have hA := bijective_algebraMap_sheafPair E hy₀ ⟨_, e₀⟩ rfl
  have h₁ := bijective_of_bijective_algebraMap hA (Module.finBasis k V.carrier) (hcls y₀ ⟨_, e₀⟩)
    (hb y₀ ⟨_, e₀⟩ _)
  have h₂ := bijective_of_bijective_algebraMap hA (Module.finBasis k V'.carrier)
    (hcls' y₀ ⟨_, e₀⟩) (hb' y₀ ⟨_, e₀⟩ _)
  let τ : V.carrier ≃+ V'.carrier :=
    (AddEquiv.ofBijective _ h₁).trans (AddEquiv.ofBijective _ h₂).symm
  have hτ : ∀ v, cls' y₀ ⟨_, e₀⟩ (τ v) = cls y₀ ⟨_, e₀⟩ v := fun v =>
    (AddEquiv.ofBijective _ h₂).apply_symm_apply _
  let θ : V.carrier ≃ₗ[k] V'.carrier := τ.toLinearEquiv fun a v => h₂.1
    ((hτ _).trans ((hcls _ _ a v).trans
      ((congrArg _ (hτ v)).symm.trans (hcls' _ _ a (τ v)).symm)))
  -- so they agree at every frame
  have hθ : ∀ y (e : TorsorFrame η y) v, cls' y e (θ v) = cls y e v := fun y e v => by
    obtain ⟨m, e₁, ε, hm, hc, hε⟩ := exists_edge_to_frame hy₀ e₀ e
    exact (frameClass_eq_push hframe' hedge' (hm V' _) hc hε).trans
      ((congrArg _ (hτ v)).trans (frameClass_eq_push hframe hedge (hm V v) hc hε).symm)
  -- and changes of frames compare the actions
  refine ⟨θ, coact_comm_of_action fun R g v => ?_⟩
  obtain ⟨y, ⟨o, e⟩, rfl, hiso⟩ := Frames.exists_frame_isIso η R
  let o : PowerTorsor k H n := ⟨R, PUnit.unit⟩
  let m : o ⟶ o := ⟨𝟙 _, g, rfl⟩
  obtain ⟨e₁, hc⟩ := Frames.exists_changed_frame (⟨o, e⟩ : TorsorFrame η y) m
  have hs := bijective_pointScalars E (⟨o, e⟩ : TorsorFrame η y)
    (ConcreteCategory.bijective_of_isIso _)
  rw [← sub_eq_zero]
  let b := Module.finBasis k V'.carrier
  refine StructureSheafClasses.eq_zero_of_scalarExtension_eq_zero b _ hs.1 _ (hcls' y ⟨o, e⟩)
    (linearIndependent_iff_injective_fintypeLinearCombination.2 (hb' y ⟨o, e⟩ b).1) ?_
  rw [map_sub, sub_eq_zero]
  exact (hframe' y ⟨o, e₁⟩ ⟨o, e⟩ m hc (θ v)).symm.trans ((hθ y ⟨o, e₁⟩ v).trans
    ((hframe y ⟨o, e₁⟩ ⟨o, e⟩ m hc v).trans
      (scalarExtension_lTensor _ (hcls y ⟨o, e⟩) (hcls' y ⟨o, e⟩) (hθ y ⟨o, e⟩) _).symm))

end LanglandsTheory

end
