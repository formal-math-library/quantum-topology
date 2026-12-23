import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.SingleClasses
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties

/-!
# Semifree modules with the modules of a representation

A semifree module over a semifree algebra with a quasi-isomorphism to a free module over an algebra
has as homology in degree zero that module, and cycles over a basis freely generate it.  So a
functor of such modules with a quasi-isomorphism to the modules `R ⊗ V` of a representation at the
trivial torsors has the classes of the representation.

## Main definitions and results

* `DerivedGeometry.SemifreePair.ordinaryScalars`, `DerivedGeometry.SemifreePair.ordinaryValue`: the
  homology in degree zero, with `isFreelyGenerated_of_apply`;
* `LanglandsTheory.hasActionClasses_of_modules`: the classes of a representation.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry LanglandsStatement
open SSet.Truncated (mapHomotopyCategory)
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.SemifreePair

open CommDGAlgCat

variable {k : Type u} [CommRing k] {X : SemifreePair k} {A : CommAlgCat.{u} k} {W : ModuleCat.{u} A}
  (f : X.toSemifreeOver.toDGModuleOver ⟶
    (⟨(ofAlgebra k A).obj, .ofModule W⟩ : DGModuleOver.{u} k))

/-- For a map to a module over an algebra, the scalars of homology in degree zero go to the
algebra. -/
def ordinaryScalars : X.alg.1.zeroHomology →ₐ[k] A :=
  (zeroHomologyOfAlgebraEquiv k A).toAlgHom.comp (zeroHomologyMap (A := X.alg.1)
    (B := ofAlgebra k A) (ObjectProperty.homMk f.algHom))

theorem ordinaryScalars_mk (a : zeroCycles X.alg.1) :
    ordinaryScalars f (Ideal.Quotient.mk _ a) = f.algHom.toAlgHom a.1 :=
  rfl

/-- For a map to a module over an algebra, homology in degree zero goes to the module. -/
def ordinaryValue : X.module.toDGModule.homology 0 →+ W :=
  QuotientAddGroup.lift _ (f.map.toLinearMap.toAddMonoidHom.comp (AddSubgroup.subtype _))
    fun z hz => by
      obtain ⟨w, -, hw⟩ := AddSubgroup.mem_map.1 hz
      exact (congrArg f.apply hw).symm.trans (f.apply_d w)

theorem ordinaryValue_mk (z : X.module.toDGModule.cycles 0) :
    ordinaryValue f (QuotientAddGroup.mk z) = f.apply z.1 :=
  rfl

theorem ordinaryValue_smul (c : X.alg.1.zeroHomology) (m : X.module.toDGModule.homology 0) :
    ordinaryValue f (c • m) = ordinaryScalars f c • ordinaryValue f m := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective m
  exact f.apply_smul a.1 z.1

variable {f}

/-- A map that is bijective on the homology of the algebras is so on the scalars. -/
theorem bijective_ordinaryScalars
    (h : IsHomologyBijective (R := X.alg.1) (S := ofAlgebra k A)
      (ObjectProperty.homMk f.algHom)) : Function.Bijective (ordinaryScalars f) :=
  (zeroHomologyOfAlgebraEquiv k A).bijective.comp
    (bijective_zeroHomologyMap_of_isHomologyBijective h)

/-- A quasi-isomorphism is bijective on homology in degree zero. -/
theorem bijective_ordinaryValue (h : DGModule.quasiIsomorphisms _ f.map) :
    Function.Bijective (ordinaryValue f) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun v => ?_⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine (QuotientAddGroup.eq_zero_iff _).2 ((h 0).2 z.1 z.2 ?_)
    rw [show f.map.toLinearMap z.1 = 0 from hc]
    exact zero_mem _
  · obtain ⟨z, hz, hd⟩ := (h 0).1 v ⟨DGModule.mem_zeroDeg_zero W v, rfl⟩
    obtain ⟨w, -, hw⟩ := AddSubgroup.mem_map.1 hd
    exact ⟨QuotientAddGroup.mk ⟨z, hz⟩, sub_eq_zero.1 hw.symm⟩

/-- Cycles over a basis freely generate the module. -/
theorem isFreelyGenerated_of_apply
    (h : IsHomologyBijective (R := X.alg.1) (S := ofAlgebra k A)
      (ObjectProperty.homMk f.algHom)) (h' : DGModule.quasiIsomorphisms _ f.map) {m : ℕ}
    (b : Module.Basis (Fin m) A W) {w : Fin m → X.module.toDGModule.cycles 0}
    (hw : ∀ i, f.apply (w i).1 = b i) :
    IsFreelyGenerated (R := X.alg.1) X.module.toDGModule w := by
  have hsum : ∀ r : Fin m → X.alg.1.obj.carrier, f.apply (∑ i, r i • (w i).1) =
      ∑ i, (show A from f.algHom.toAlgHom (r i)) • b i := fun r =>
    (map_sum f.map.toLinearMap _ _).trans (Finset.sum_congr rfl fun i _ =>
      (f.apply_smul _ _).trans (congrArg (fun v : W => (show A from f.algHom.toAlgHom (r i)) • v)
        (hw i)))
  have hzero : ∀ {n : ℤ} {v : W}, v ∈ (DGModule.ofModule W).boundaries n → v = 0 := by
    rintro n v ⟨y, -, rfl⟩
    rfl
  refine fun n => ⟨fun z hz => ?_, fun r hr hb i => ?_⟩
  · have hr : ∃ r : Fin m → X.alg.1.obj.carrier,
        (∀ i, r i ∈ X.alg.1.obj.deg n ∧ X.alg.1.obj.d (r i) = 0) ∧
          f.apply (∑ i, r i • (w i).1) = f.apply z := by
      rcases eq_or_ne n 0 with rfl | hn
      · choose c hc using fun i => (bijective_ordinaryScalars h).2 (b.repr (f.apply z) i)
        choose r hr using fun i => Ideal.Quotient.mk_surjective (c i)
        refine ⟨fun i => (r i).1, fun i => (r i).2, (hsum _).trans ?_⟩
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (b.sum_repr (f.apply z))
        exact congrArg (· • b i) ((congrArg (ordinaryScalars f) (hr i)).trans (hc i))
      · refine ⟨0, fun i => ⟨zero_mem _, map_zero _⟩, (hsum _).trans ?_⟩
        rw [show f.apply z = 0 from DGModule.eq_zero_of_mem_zeroDeg W hn (f.apply_mem hz.1)]
        exact Finset.sum_eq_zero fun i _ => (congrArg (· • b i) (map_zero f.algHom.toAlgHom)).trans
          (zero_smul A (b i))
    obtain ⟨r, hr, e⟩ := hr
    refine ⟨r, hr, (h' n).2 _ (sub_mem (sum_mem fun i _ => (DGModule.cyclesMul
      X.module.toDGModule (w i) (add_zero n) ⟨r i, hr i⟩).2) hz) ?_⟩
    rw [show f.map.toLinearMap (∑ i, r i • (w i).1 - z) = 0 from
      (map_sub f.map.toLinearMap _ _).trans (sub_eq_zero.2 e)]
    exact zero_mem _
  · obtain ⟨y, -, hy⟩ := AddSubgroup.mem_map.1 hb
    have e : ∑ i, (show A from f.algHom.toAlgHom (r i)) • b i = 0 :=
      (hsum r).symm.trans ((congrArg f.apply hy).symm.trans (f.apply_d y))
    have hi : f.algHom.toAlgHom (r i) = 0 := Fintype.linearIndependent_iff.1 b.linearIndependent _ e i
    obtain ⟨c, hc⟩ := h.2 (r i) (hr i).2 ⟨0, (map_zero _).trans hi.symm⟩
    classical
    refine ⟨_, (DirectSum.decompose X.alg.1.obj.deg c (n + 1)).2, ?_⟩
    rw [d_decompose, hc, add_sub_cancel_right, DirectSum.decompose_of_mem_same _ (hr i).1]

end DerivedGeometry.SemifreePair

namespace LanglandsTheory

open DerivedGeometry.SemifreePair

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {V : PowerRepresentation k H n} {P : PowerTorsor k H n ⥤ SemifreePair k}
  (q : P ⋙ underlyingModules k ⟶ V.modules)

/-- The scalars at the torsors are natural. -/
theorem ordinaryScalars_map {o o' : PowerTorsor k H n} (f : o ⟶ o')
    (c : (P.obj o).alg.1.zeroHomology) :
    ordinaryScalars (q.app o') (CommDGAlgCat.zeroHomologyMap (algMap (P.map f)) c) =
      f.base.hom (ordinaryScalars (q.app o) c) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact congrArg (fun g => (DGModuleOver.Hom.algHom g).toAlgHom a.1) (q.naturality f)

/-- The values at the torsors are natural. -/
theorem ordinaryValue_map {o o' : PowerTorsor k H n} (f : o ⟶ o')
    (c : (P.obj o).module.toDGModule.homology 0) :
    ordinaryValue (q.app o') (pairPushClass (P.map f) c) =
      V.moduleMap f (ordinaryValue (q.app o) c) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact congrArg (fun g => DGModuleOver.Hom.apply g z.1) (q.naturality f)

/-- A change of frames is the map of modules on the vectors. -/
theorem moduleMap_one_tmul {o o' : PowerTorsor k H n} (f : o ⟶ o') (v : V.carrier) :
    V.moduleMap f (1 ⊗ₜ v) = V.frameChange f v :=
  congrArg (V.action o'.base f.elem) (congrArg (· ⊗ₜ[k] v) (map_one f.base.hom))

variable {q}

/-- **Semifree modules with a quasi-isomorphism to those of a representation have its classes.** -/
theorem hasActionClasses_of_modules [Algebra ℚ k]
    (hq : ∀ o, IsHomologyBijective (R := (P.obj o).alg.1) (S := CommDGAlgCat.ofAlgebra k o.base)
        (ObjectProperty.homMk (q.app o).algHom) ∧
      DGModule.quasiIsomorphisms _ (q.app o).map) :
    HasActionClasses V
      (P ⋙ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (SemifreePair.toSingle k))) := by
  let eR : ∀ o, (P.obj o).alg.1.zeroHomology ≃ₐ[k] o.base := fun o =>
    AlgEquiv.ofBijective (ordinaryScalars (q.app o)) (bijective_ordinaryScalars (hq o).1)
  let eM : ∀ o, (P.obj o).module.toDGModule.homology 0 ≃+ o.base ⊗[k] V.carrier := fun o =>
    AddEquiv.ofBijective (ordinaryValue (q.app o)) (bijective_ordinaryValue (hq o).2)
  have hsmul : ∀ o r (v : o.base ⊗[k] V.carrier),
      (eM o).symm (r • v) = (eR o).symm r • (eM o).symm v := fun o r v =>
    (eM o).symm_apply_eq.2 (((ordinaryValue_smul (q.app o) _ _).trans
      (congrArg₂ (fun (r : o.base) (v : o.base ⊗[k] V.carrier) => r • v)
        ((eR o).apply_symm_apply r) ((eM o).apply_symm_apply v))).symm)
  let cls : ∀ o, V.carrier →+ (P.obj o).module.toDGModule.homology 0 := fun o =>
    (eM o).symm.toAddMonoidHom.comp (TensorProduct.mk k o.base V.carrier 1).toAddMonoidHom
  have hcls : ∀ o (a : k) v, cls o (a • v) =
      algebraMap k (P.obj o).alg.1.zeroHomology a • cls o v := fun o a v => by
    refine (congrArg (eM o).symm ?_).trans ((hsmul o (algebraMap k o.base a) (1 ⊗ₜ v)).trans
      (congrArg (· • _) ((eR o).symm.commutes a)))
    rw [algebraMap_smul]
    exact TensorProduct.tmul_smul a (1 : o.base) v
  refine hasActionClasses_of_pairs P (SemifreePair.toSingle k) (X := P.obj)
    (fun o => SemifreePair.ofVertex_toSingle (P.obj o)) (fun o => (eR o).symm.toAlgHom) cls hcls
    (fun o => ?_) fun {o o'} f t ht => ?_
  · let b := Module.finBasis k V.carrier
    choose w hw using fun i => QuotientAddGroup.mk_surjective (cls o (b i))
    exact ⟨b, w, hw, isFreelyGenerated_of_apply (hq o).1 (hq o).2 (b.baseChange o.base) fun i =>
      (congrArg (ordinaryValue (q.app o)) (hw i)).trans (((eM o).apply_symm_apply _).trans
        (b.baseChange_apply o.base i).symm)⟩
  · obtain rfl : t = P.map f := Arrow.mk_injective _ _ (SemifreePair.arrowMk_eq_of_edge_eq _ _ ht)
    refine ⟨fun r => ((eR o').symm_apply_eq.2 ?_).symm, fun v => (eM o').injective ?_⟩
    · exact (congrArg f.base.hom ((eR o).apply_symm_apply r)).symm.trans
        (ordinaryScalars_map q f _).symm
    · refine (ordinaryValue_map q f _).trans ((congrArg (V.moduleMap f)
        ((eM o).apply_symm_apply (1 ⊗ₜ v))).trans ((moduleMap_one_tmul f v).trans ?_))
      refine ((eM o').symm_apply_eq.1 ?_)
      induction V.frameChange f v with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r v =>
        refine Eq.trans (congrArg (eM o').symm ?_) (hsmul o' r (1 ⊗ₜ v))
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end LanglandsTheory

end
