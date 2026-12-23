import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.SheafClasses

/-!
# The homology at frames of a sheaf with the classes of a representation

Let a sheaf have the classes of a representation `V` at frames.  At a frame with an invertible edge
its homology in degree zero is the module `R ⊗ V` over the algebra `R` of the torsor, and along maps
of dg points it moves as these modules do along the maps of torsors.

## Main results

* `LanglandsTheory.exists_frameModules`: the identification with `R ⊗ V`;
* `LanglandsTheory.eq_of_natural`: natural scalars at the trivial torsors are the only ones.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry CommDGAlgCat
  LanglandsStatement
open scoped TensorProduct
open SSet.Truncated.HomotopyCategory (homMk)

namespace LanglandsTheory

section Scalars

variable {k : Type u} [Field k] {R A N W : Type u} [CommRing R] [Algebra k R] [CommRing A]
  [Algebra k A] [AddCommGroup N] [Module A N] [AddCommGroup W] [Module k W] {c : R →ₐ[k] A}
  {φ : W →+ N} {hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v}

/-- Extensions of scalars are semilinear. -/
theorem scalarExtension_ring_smul (r : R) (t : R ⊗[k] W) :
    scalarExtension c φ hφ (r • t) = c r • scalarExtension c φ hφ t := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul s v =>
    exact (congrArg (· • φ v) (map_mul c r s)).trans (smul_smul (c r) (c s) (φ v)).symm

/-- An extension of scalars keeps the vectors. -/
theorem scalarExtension_one_tmul (v : W) : scalarExtension c φ hφ (1 ⊗ₜ v) = φ v :=
  (congrArg (· • φ v) (map_one c)).trans (one_smul A _)

/-- The extension along bijective scalars is bijective if the classes of a basis are a basis. -/
theorem bijective_scalarExtension (hc : Function.Bijective c) {d : ℕ}
    (b : Module.Basis (Fin d) k W)
    (h : Function.Bijective fun r : Fin d → A => ∑ i, r i • φ (b i)) :
    Function.Bijective (scalarExtension c φ hφ) := by
  let B := Algebra.TensorProduct.basis R b
  refine (Function.Bijective.of_comp_iff _ B.equivFun.symm.bijective).1 ?_
  have e : scalarExtension c φ hφ ∘ B.equivFun.symm =
      (fun r : Fin d → A => ∑ i, r i • φ (b i)) ∘ fun r i => c (r i) := funext fun r => by
    simp only [Function.comp_apply, Module.Basis.equivFun_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scalarExtension_ring_smul, Algebra.TensorProduct.basis_apply, scalarExtension_one_tmul]
  rw [e]
  exact h.comp (Function.Bijective.comp_left hc)

/-- Extensions of scalars commute with semilinear maps if they do on the vectors. -/
theorem scalarExtension_comm {R' A' N' W' : Type u} [CommRing R'] [Algebra k R'] [CommRing A']
    [Algebra k A'] [AddCommGroup N'] [Module A' N'] [AddCommGroup W'] [Module k W']
    {c' : R' →ₐ[k] A'} {φ' : W' →+ N'} {hφ' : ∀ (a : k) v, φ' (a • v) = algebraMap k A' a • φ' v}
    {f : R → R'} {μ : R ⊗[k] W →+ R' ⊗[k] W'} (hμ : ∀ r t, μ (r • t) = f r • μ t)
    {g : A →+* A'} (p : N →ₛₗ[g] N') (hc : ∀ r, g (c r) = c' (f r))
    (h : ∀ v, scalarExtension c' φ' hφ' (μ (1 ⊗ₜ v)) = p (φ v)) (t : R ⊗[k] W) :
    scalarExtension c' φ' hφ' (μ t) = p (scalarExtension c φ hφ t) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    have e : r ⊗ₜ[k] v = r • (1 ⊗ₜ[k] v : R ⊗[k] W) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, hμ, scalarExtension_ring_smul, scalarExtension_ring_smul, h, p.map_smulₛₗ, hc,
      scalarExtension_one_tmul]

end Scalars

/-- Natural maps from the algebras of the trivial torsors are the natural isomorphisms there are. -/
theorem eq_of_natural {k H : Type u} [Field k] [Infinite k] [CommRing H] [HopfAlgebra k H] {n : ℕ}
    {B : PowerTorsor k H n → CommAlgCat.{u} k}
    (β : ∀ {o o' : PowerTorsor k H n}, (o ⟶ o') → (B o ⟶ B o'))
    {x : ∀ o : PowerTorsor k H n, o.base ⟶ B o} (y : ∀ o : PowerTorsor k H n, o.base ≅ B o)
    (hx : ∀ {o o' : PowerTorsor k H n} (m : o ⟶ o'), x o ≫ β m = m.base ≫ x o')
    (hy : ∀ {o o' : PowerTorsor k H n} (m : o ⟶ o'), (y o).hom ≫ β m = m.base ≫ (y o').hom)
    (o : PowerTorsor k H n) : x o = (y o).hom := by
  have h := eq_id_of_natural (fun A => x ⟨A, PUnit.unit⟩ ≫ (y ⟨A, PUnit.unit⟩).inv)
    (fun {A B} g => ?_) o.base
  · exact ((y o).comp_inv_eq.1 h).trans (Category.id_comp _)
  let m : (⟨A, PUnit.unit⟩ : PowerTorsor k H n) ⟶ ⟨B, PUnit.unit⟩ := ⟨g, 1, rfl⟩
  have hg : (y ⟨A, PUnit.unit⟩).inv ≫ g = β m ≫ (y ⟨B, PUnit.unit⟩).inv :=
    (Iso.inv_comp_eq _).2 (by rw [reassoc_of% (hy m), Iso.hom_inv_id, Category.comp_id])
  rw [Category.assoc, hg, reassoc_of% (hx m)]

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {Y : Prestack k} {η : powerClassifying k H n ⟶ Y.obj} {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- The scalars of a frame with an invertible edge are the homology of the algebra. -/
theorem isIso_pointScalars {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y)
    (he : IsIso (homMk e.edge.toTruncated)) : IsIso (CommAlgCat.ofHom (pointScalars E e)) := by
  have h₁ : IsIso (canonicalScalars η e.torsor) :=
    ((componentsAlgebraIso.app e.torsor.base).symm ≪≫
      eqToIso (piZero_torsor (η := η) e.torsor).symm).isIso_hom
  have h₂ := Functor.map_isIso (pointRingFunctor (animatedAlgebras.piZero k) Y.proj)
    (homMk e.edge.toTruncated)
  rw [pointRingFunctor_map_homMk] at h₂
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ (@IsIso.comp_isIso _ _ _ _ _ _ _ h₂
    (Prestack.sheafPointRing E y).isIso_hom)

/-- The scalars of frames are natural. -/
theorem pointScalars_naturality {y y' : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (ε : SSet.Edge y y') (e : TorsorFrame η y) (e' : TorsorFrame η y') (m : e.torsor ⟶ e'.torsor)
    (h : homMk e.edge.toTruncated ≫ homMk (ε.map (Prestack.dgPoints.point Y)).toTruncated =
      homMk ((nerve.edgeMk m).map η.left).toTruncated ≫ homMk e'.edge.toTruncated) :
    CommAlgCat.ofHom (pointScalars E e) ≫
        CommAlgCat.ofHom (zeroHomologyMap (SemifreePair.algMap (Prestack.sheafEdge E ε))) =
      m.base ≫ CommAlgCat.ofHom (pointScalars E e') := by
  let R := pointRingFunctor (animatedAlgebras.piZero k) Y.proj
  have hR := fun {x y : Y.points _⦋0⦌} (e : SSet.Edge x y) =>
    pointRingFunctor_map_homMk (animatedAlgebras.piZero k) Y.proj e
  have key : ∀ {x y z w : Y.points _⦋0⦌} {a : SSet.Edge x y} {b : SSet.Edge y z}
      {c : SSet.Edge x w} {d : SSet.Edge w z} {A A' S S' : CommAlgCat.{u} k}
      {κ : A ⟶ pointRing _ Y.proj x} {κ' : A' ⟶ pointRing _ Y.proj w} {m : A ⟶ A'}
      {s : pointRing _ Y.proj y ⟶ S} {s' : pointRing _ Y.proj z ⟶ S'} {g : S ⟶ S'},
      κ ≫ pointMap _ Y.proj c = m ≫ κ' →
      homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated ≫ homMk d.toTruncated →
      pointMap (animatedAlgebras.piZero k) Y.proj b ≫ s' = s ≫ g →
        (κ ≫ pointMap _ Y.proj a ≫ s) ≫ g = m ≫ κ' ≫ pointMap _ Y.proj d ≫ s' := by
    intro x y z w a b c d A A' S S' κ κ' m s s' g h₁ h h₃
    have h₂ : pointMap _ Y.proj a ≫ pointMap (animatedAlgebras.piZero k) Y.proj b =
        pointMap _ Y.proj c ≫ pointMap _ Y.proj d := by
      have h' := congrArg R.map h
      rwa [R.map_comp, R.map_comp, hR, hR, hR, hR] at h'
    rw [← reassoc_of% h₁, ← reassoc_of% h₂, h₃, Category.assoc, Category.assoc]
  exact key (canonicalScalars_naturality η m) h (Prestack.sheafPointRing_naturality E ε)

/-- **The homology in degree zero of a sheaf with the classes of `V`** at a frame receives the
module `R ⊗ V` of the torsor, over the scalars of the frame.  This is natural, and it is an
isomorphism if the edge of the frame is invertible. -/
theorem exists_frameModules [Quasicategory Y.points] {V : PowerRepresentation k H n}
    (hE : HasFrameClasses η V E) :
    ∃ (c : ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : TorsorFrame η y),
        e.torsor.base ⟶ CommAlgCat.of k (Prestack.sheafPair E y).alg.1.zeroHomology)
      (T : ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : TorsorFrame η y),
        e.torsor.base ⊗[k] V.carrier →+ (Prestack.sheafPair E y).module.toDGModule.homology 0),
      (∀ y e (r : e.torsor.base) t, T y e (r • t) = (c y e).hom r • T y e t) ∧
      (∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : TorsorFrame η y),
        IsIso (homMk e.edge.toTruncated) → Function.Bijective (T y e)) ∧
      ∀ {y y' : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (ε : SSet.Edge y y')
        (e : TorsorFrame η y) (e' : TorsorFrame η y') (m : e.torsor ⟶ e'.torsor),
        homMk e.edge.toTruncated ≫ homMk (ε.map (Prestack.dgPoints.point Y)).toTruncated =
          homMk ((nerve.edgeMk m).map η.left).toTruncated ≫ homMk e'.edge.toTruncated →
        c y e ≫ CommAlgCat.ofHom
            (zeroHomologyMap (SemifreePair.algMap (Prestack.sheafEdge E ε))) = m.base ≫ c y' e' ∧
          ∀ t, T y' e' (V.moduleMap m t) = pairPushClass (Prestack.sheafEdge E ε) (T y e t) := by
  obtain ⟨cls, hcls, hb, hframe, hedge⟩ := exists_frameClasses hE
  refine ⟨fun y e => CommAlgCat.ofHom (pointScalars E e),
    fun y e => scalarExtension (pointScalars E e) (cls y e) (hcls y e),
    fun y e => scalarExtension_ring_smul, fun y e he => ?_, fun {y y'} ε e e' m h =>
      ⟨pointScalars_naturality ε e e' m h, ?_⟩⟩
  · have := isIso_pointScalars (E := E) e he
    exact bijective_scalarExtension
      (ConcreteCategory.bijective_of_isIso (CommAlgCat.ofHom (pointScalars E e)))
      (Module.finBasis k V.carrier) (hb y e _)
  · obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq
      (homMk e.edge.toTruncated ≫ homMk (ε.map (Prestack.dgPoints.point Y)).toTruncated)
    have h₁ := (TwoCells.nonempty_compStruct_iff e.edge (ε.map (Prestack.dgPoints.point Y)) w).2
      hw.symm
    have h₂ := (TwoCells.nonempty_compStruct_iff ((nerve.edgeMk m).map η.left) e'.edge w).2
      (h.symm.trans hw.symm)
    have key : ∀ {A A' : CommAlgCat.{u} k} {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S']
        [Algebra k S'] {p : A →ₐ[k] S} {p' : A' →ₐ[k] S'} {m : A ⟶ A'} {g : S →ₐ[k] S'},
        CommAlgCat.ofHom p ≫ CommAlgCat.ofHom g = m ≫ CommAlgCat.ofHom p' →
          ∀ r, g (p r) = p' (m.hom r) := fun h r => ConcreteCategory.congr_hom h r
    exact scalarExtension_comm (μ := (V.moduleMap m).toAddMonoidHom) (V.moduleMap_smul m)
      (pairPushClass (Prestack.sheafEdge E ε)) (key (pointScalars_naturality ε e e' m h))
      fun v => (congrArg (scalarExtension (pointScalars E e') (cls y' e') (hcls y' e'))
        (congrArg (fun r => V.action e'.torsor.base m.elem (r ⊗ₜ v)) (map_one m.base.hom))).trans
          ((hedge ε _ e.edge w h₁ v).trans (hframe _ ⟨_, w⟩ e' m h₂ v)).symm

end LanglandsTheory
