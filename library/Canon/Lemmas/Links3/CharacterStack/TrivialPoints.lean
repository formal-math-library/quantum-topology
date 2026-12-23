/-
Quasi-coherent sheaves on the quotient of the representations of a group, at the trivial
representations.
-/
import Canon.Published3.CharacterStack.AssociatedSheaf
import Mathlib.RingTheory.IsTensorProduct

/-!
# Quasi-coherent sheaves at the trivial representations

Let `G = Spec H` be an affine group scheme over a field `k` and let `Γ` be a group.  The trivial
representations of `Γ` are points of the quotient `[Hom(Γ, G) / G]`, one over each algebra `R`, and
the elements of `G(R)` are automorphisms of them.  So the group `G` acts on the module of a
quasi-coherent sheaf at the trivial representation over `k`.

## Main definitions

* `Published3.TrivialPoints.arrow`: the arrows between trivial representations.
* `Published3.TrivialPoints.frame`: the module at a trivial representation over `R` is the base
  change of the module at the trivial representation over `k`.
* `Published3.TrivialPoints.coact`: the coaction on the latter.
-/

open CategoryTheory AffineGroup
open scoped TensorProduct

universe u w

noncomputable section

namespace Published3.TrivialPoints

open ComodulePoints

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Γ : Type w} [Group Γ]

variable (k H Γ) in
/-- The trivial representation of `Γ` over the algebra `R`. -/
def triv (R : Type u) [CommRing R] [Algebra k R] : RepresentationPoint (points k H) Γ :=
  ⟨CommAlgCat.of k R, 1⟩

variable {R : Type u} [CommRing R] [Algebra k R] {S : Type u} [CommRing S] [Algebra k S]
  {T : Type u} [CommRing T] [Algebra k T]

variable (Γ) in
/-- The arrow between trivial representations given by an algebra map and a group element. -/
def arrow (f : R →ₐ[k] S) (g : Points k H S) : triv k H Γ R ⟶ triv k H Γ S :=
  RepresentationPoint.Hom.mk (p := ⟨CommAlgCat.of k R, 1⟩) (q := ⟨CommAlgCat.of k S, 1⟩)
    (CommAlgCat.ofHom f) g fun _ =>
      (congrArg (· * g⁻¹) ((congrArg (g * ·) (map_one (Points.map f))).trans (mul_one g))).trans
        (mul_inv_cancel g)

theorem arrow_comp (f : R →ₐ[k] S) (g : Points k H S) (f' : S →ₐ[k] T) (g' : Points k H T) :
    arrow Γ f g ≫ arrow Γ f' g' = arrow Γ (f'.comp f) (g' * Points.map f' g) :=
  rfl

theorem ofId_comp (f : R →ₐ[k] S) (g : Points k H R) (g' : Points k H S) :
    arrow Γ (Algebra.ofId k R) g ≫ arrow Γ f g' =
      arrow Γ (Algebra.ofId k S) (g' * Points.map f g) := by
  rw [arrow_comp, Subsingleton.elim (f.comp (Algebra.ofId k R)) (Algebra.ofId k S)]

variable (F : (representationPrestack (points k H) Γ).QCoh)

variable {x y z : RepresentationPoint (points k H) Γ}

/-- The module of a sheaf at the point `x`. -/
def At (x : RepresentationPoint (points k H) Γ) : Type u :=
  F.module x

instance (x : RepresentationPoint (points k H) Γ) : AddCommGroup (At F x) :=
  (F.module x).isAddCommGroup

instance (x : RepresentationPoint (points k H) Γ) : Module x.ring (At F x) :=
  (F.module x).isModule

instance (R : Type u) [CommRing R] [Algebra k R] : Module R (At F (triv k H Γ R)) :=
  (F.module (triv k H Γ R)).isModule

/-- The restriction of a sheaf along an arrow. -/
def res (φ : x ⟶ y) : At F x →+ At F y :=
  (F.map φ).toAddMonoidHom

theorem res_res (φ : x ⟶ y) (ψ : y ⟶ z) (m : At F x) : res F ψ (res F φ m) = res F (φ ≫ ψ) m :=
  (F.map_comp φ ψ m).symm

theorem res_smul (φ : x ⟶ y) (r : x.ring) (m : At F x) :
    res F φ (r • m) = φ.map.hom r • res F φ m :=
  (F.map φ).map_smulₛₗ r m

theorem res_arrow_smul (f : R →ₐ[k] S) (g : Points k H S) (r : R) (m : At F (triv k H Γ R)) :
    res F (arrow Γ f g) (r • m) = f r • res F (arrow Γ f g) m :=
  (F.map (arrow Γ f g)).map_smulₛₗ r m

theorem exists_frameAt (a : triv k H Γ k ⟶ x) :
    ∃ e : x.ring ⊗[k] At F (triv k H Γ k) ≃ₗ[x.ring] At F x,
      ∀ (r : x.ring) (m : At F (triv k H Γ k)), e (r ⊗ₜ m) = r • res F a m := by
  let : Module k (At F x) := Module.compHom _ (algebraMap k x.ring)
  have : IsScalarTower k x.ring (At F x) := ⟨fun c r m => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let f : k →ₐ[k] x.ring := a.map.hom
  have ha : f = Algebra.ofId k x.ring := Subsingleton.elim _ _
  let t : At F (triv k H Γ k) →ₗ[k] At F x :=
    { toFun := res F a
      map_add' := map_add _
      map_smul' c m := (res_smul F a c m).trans
        (congrArg (fun f : k →ₐ[k] x.ring => f c • res F a m) ha) }
  have ht : IsBaseChange x.ring t := by
    refine IsBaseChange.of_lift_unique t fun Q _ _ _ _ g => ?_
    let : AddCommGroup Q := Module.addCommMonoidToAddCommGroup x.ring
    let g' : At F (triv k H Γ k) →ₛₗ[f.toRingHom] ModuleCat.of x.ring Q :=
      { toFun := g
        map_add' := map_add g
        map_smul' c m := (map_smul g c m).trans ((algebraMap_smul x.ring c (g m)).symm.trans
          (congrArg (fun f : k →ₐ[k] x.ring => f c • g m) ha).symm) }
    obtain ⟨h, hh, hu⟩ := F.cartesian a (ModuleCat.of x.ring Q) g'
    exact ⟨h, LinearMap.ext hh, fun h' hh' => hu h' fun m => LinearMap.congr_fun hh' m⟩
  exact ⟨ht.equiv, ht.equiv_tmul⟩

/-- The module at a point `x` that has an arrow `a` from the trivial representation over `k` is a
base change: the element `r ⊗ m` goes to `r` times the restriction of `m` along `a`. -/
def frameAt (a : triv k H Γ k ⟶ x) : x.ring ⊗[k] At F (triv k H Γ k) ≃ₗ[x.ring] At F x :=
  (exists_frameAt F a).choose

theorem frameAt_tmul (a : triv k H Γ k ⟶ x) (r : x.ring) (m : At F (triv k H Γ k)) :
    frameAt F a (r ⊗ₜ m) = r • res F a m :=
  (exists_frameAt F a).choose_spec r m

variable (R) in
/-- The module at the trivial representation over `R` is the base change to `R` of the module at the
trivial representation over `k`. -/
def frame : R ⊗[k] At F (triv k H Γ k) ≃ₗ[R] At F (triv k H Γ R) :=
  frameAt F (arrow Γ (Algebra.ofId k R) 1)

theorem frame_tmul (r : R) (m : At F (triv k H Γ k)) :
    frame R F (r ⊗ₜ m) = r • res F (arrow Γ (Algebra.ofId k R) 1) m :=
  frameAt_tmul F (arrow Γ (Algebra.ofId k R) 1) r m

theorem res_frame (f : R →ₐ[k] S) (m : R ⊗[k] At F (triv k H Γ k)) :
    res F (arrow Γ f 1) (frame R F m) = frame S F (f.toLinearMap.rTensor _ m) := by
  induction m with
  | zero => simp only [map_zero]
  | add m n hm hn => simp only [map_add, hm, hn]
  | tmul r m =>
    rw [frame_tmul, LinearMap.rTensor_tmul, frame_tmul, res_arrow_smul, res_res, ofId_comp,
      map_one, mul_one]
    rfl

theorem lid_frame_symm (m : At F (triv k H Γ k)) :
    TensorProduct.lid k _ ((frame k F).symm m) = m := by
  have h1 : frame k F (1 ⊗ₜ m) = m :=
    (frame_tmul F (1 : k) m).trans ((one_smul k _).trans (F.map_id (triv k H Γ k) m))
  rw [← h1, LinearEquiv.symm_apply_apply, TensorProduct.lid_tmul, one_smul, h1]

/-- The coaction on the module at the trivial representation over `k`, from the restriction along
the universal point of `G`. -/
def coact : At F (triv k H Γ k) →ₗ[k] At F (triv k H Γ k) ⊗[k] H where
  toFun m := TensorProduct.comm k H _ ((frame H F).symm
    (res F (arrow Γ (Algebra.ofId k H) (Points.of (AlgHom.id k H))) m))
  map_add' m n := by simp only [map_add]
  map_smul' c m := by
    rw [res_arrow_smul, map_smul, ← map_smul (TensorProduct.comm k H (At F (triv k H Γ k)))]
    exact congrArg (TensorProduct.comm k H (At F (triv k H Γ k))) (algebraMap_smul H c _)

theorem res_ofId (g : Points k H R) (m : At F (triv k H Γ k)) :
    res F (arrow Γ (Algebra.ofId k R) g) m = frame R F (translate (coact F) g m) := by
  have h1 : arrow Γ (Algebra.ofId k H) (Points.of (AlgHom.id k H)) ≫ arrow Γ g.hom 1 =
      arrow Γ (Algebra.ofId k R) g := by
    rw [ofId_comp, one_mul]
    rfl
  have h2 := res_frame F g.hom ((frame H F).symm
    (res F (arrow Γ (Algebra.ofId k H) (Points.of (AlgHom.id k H))) m))
  rw [LinearEquiv.apply_symm_apply, res_res, h1] at h2
  rw [h2]
  exact congrArg (frame R F) (LinearMap.congr_fun
    (LinearMap.comm_comp_lTensor_comp_comm_eq g.hom.toLinearMap) _).symm

theorem res_arrow_frame (f : R →ₐ[k] S) (g : Points k H S) (m : R ⊗[k] At F (triv k H Γ k)) :
    res F (arrow Γ f g) (frame R F m) =
      frame S F ((translate (coact F) g).liftBaseChange S (f.toLinearMap.rTensor _ m)) := by
  induction m with
  | zero => simp only [map_zero]
  | add m n hm hn => simp only [map_add, hm, hn]
  | tmul r m =>
    rw [LinearMap.rTensor_tmul, LinearMap.liftBaseChange_tmul, frame_tmul, (frame S F).map_smul,
      ← res_ofId, res_arrow_smul, res_res, ofId_comp, map_one, mul_one]
    rfl

theorem translate_coact_one (m : At F (triv k H Γ k)) :
    translate (coact F) (1 : Points k H R) m = 1 ⊗ₜ m := by
  apply (frame R F).injective
  rw [← res_ofId, frame_tmul, one_smul]

theorem translate_coact_mul (g h : Points k H R) (m : At F (triv k H Γ k)) :
    translate (coact F) (g * h) m =
      (translate (coact F) g).liftBaseChange R (translate (coact F) h m) := by
  apply (frame R F).injective
  have h1 := res_arrow_frame F (AlgHom.id k R) g (translate (coact F) h m)
  rw [AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply] at h1
  rw [← res_ofId, ← h1, ← res_ofId, res_res, ofId_comp]
  rfl

theorem coact_coassoc :
    (TensorProduct.assoc k (At F (triv k H Γ k)) H H).toLinearMap ∘ₗ
        (coact F).rTensor H ∘ₗ coact F =
      (Coalgebra.comul (R := k) (A := H)).lTensor (At F (triv k H Γ k)) ∘ₗ coact F := by
  refine LinearMap.ext fun m => ?_
  have h1 := translate_coact_mul F
    (Points.of (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H))
    (Points.of Algebra.TensorProduct.includeRight) m
  rw [translate_mul, liftBaseChange_translate] at h1
  have h2 : (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)) = AlgHom.id k (H ⊗[k] H) := by
    ext <;> simp
  rw [Points.hom_of, Points.hom_of, h2, AlgHom.toLinearMap_id, LinearMap.lTensor_id] at h1
  exact ((TensorProduct.comm k _ (H ⊗[k] H)).injective h1).symm

theorem coact_counit :
    (Coalgebra.counit (R := k) (A := H)).lTensor (At F (triv k H Γ k)) ∘ₗ coact F =
      (TensorProduct.mk k (At F (triv k H Γ k)) k).flip 1 := by
  refine LinearMap.ext fun m => ?_
  have h1 := translate_coact_one F (R := k) m
  rw [translate_one, Subsingleton.elim (Algebra.ofId k k) (AlgHom.id k k),
    AlgHom.toLinearMap_id, LinearMap.lTensor_id] at h1
  exact (TensorProduct.comm k _ k).injective h1

section Morphism

variable {F} {F' : (representationPrestack (points k H) Γ).QCoh} (α : F ⟶ F')

/-- The map that a morphism of sheaves gives at the point `x`. -/
def app (x : RepresentationPoint (points k H) Γ) : At F x →ₗ[x.ring] At F' x :=
  α.1 x

theorem app_res (φ : x ⟶ y) (m : At F x) : app α y (res F φ m) = res F' φ (app α x m) :=
  α.2 φ m

/-- The map that a morphism of sheaves gives at the trivial representation over `k`. -/
def fibreMap : At F (triv k H Γ k) →ₗ[k] At F' (triv k H Γ k) :=
  α.1 (triv k H Γ k)

theorem app_frameAt (a : triv k H Γ k ⟶ x) (m : x.ring ⊗[k] At F (triv k H Γ k)) :
    app α x (frameAt F a m) = frameAt F' a ((fibreMap α).baseChange x.ring m) := by
  induction m with
  | zero => simp only [map_zero]
  | add m n hm hn => simp only [map_add, hm, hn]
  | tmul r m =>
    rw [frameAt_tmul, LinearMap.baseChange_tmul, frameAt_tmul, map_smul, app_res]
    rfl

theorem frameAt_symm_app (a : triv k H Γ k ⟶ x) (m : At F x) :
    (frameAt F' a).symm (app α x m) = (fibreMap α).baseChange x.ring ((frameAt F a).symm m) := by
  rw [LinearEquiv.symm_apply_eq, ← app_frameAt, LinearEquiv.apply_symm_apply]

theorem translate_fibreMap (g : Points k H R) (m : At F (triv k H Γ k)) :
    translate (coact F') g (fibreMap α m) =
      (fibreMap α).baseChange R (translate (coact F) g m) := by
  apply (frame R F').injective
  rw [← res_ofId]
  refine Eq.trans ?_ (app_frameAt α (arrow Γ (Algebra.ofId k R) 1) _)
  refine (app_res α (arrow Γ (Algebra.ofId k R) g) m).symm.trans ?_
  exact congrArg (app α (triv k H Γ R)) (res_ofId F g m)

end Morphism

section AssociatedSheaf

variable (V : Comod.{u, u, u} k H)

/-- The fibre of the sheaf associated with `V` at the trivial representation over `k` is `V`. -/
def fibreLid : At ((associatedSheaf Γ).obj V) (triv k H Γ k) ≃ₗ[k] V :=
  TensorProduct.lid k V

theorem res_associatedSheaf (g : Points k H R)
    (m : At ((associatedSheaf Γ).obj V) (triv k H Γ k)) :
    res ((associatedSheaf Γ).obj V) (arrow Γ (Algebra.ofId k R) g) m =
      translate V.coact g (fibreLid V m) := by
  change transition V (Algebra.ofId k R) g m = translate V.coact g (TensorProduct.lid k V m)
  change k ⊗[k] V at m
  induction m with
  | zero => simp only [map_zero]
  | add m n hm hn => simp only [map_add, hm, hn]
  | tmul c v =>
    rw [TensorProduct.lid_tmul, map_smul, ← algebraMap_smul R c]
    exact transition_tmul V _ g c v

theorem frame_associatedSheaf (m : R ⊗[k] At ((associatedSheaf Γ).obj V) (triv k H Γ k)) :
    frame R ((associatedSheaf Γ).obj V) m = (fibreLid V).toLinearMap.baseChange R m := by
  induction m with
  | zero => simp only [map_zero]; rfl
  | add m n hm hn => simp only [map_add, hm, hn]; rfl
  | tmul r m =>
    rw [frame_tmul, res_associatedSheaf, ComodulePoints.translate_coact_one,
      LinearMap.baseChange_tmul]
    change r • ((1 : R) ⊗ₜ[k] fibreLid V m) = r ⊗ₜ[k] fibreLid V m
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem translate_fibreLid (g : Points k H R)
    (m : At ((associatedSheaf Γ).obj V) (triv k H Γ k)) :
    translate V.coact g (fibreLid V m) =
      (fibreLid V).toLinearMap.baseChange R (translate (coact _) g m) := by
  rw [← frame_associatedSheaf, ← res_ofId, res_associatedSheaf]

theorem fibreLid_fibreMap {V W : Comod.{u, u, u} k H} (f : V ⟶ W)
    (m : At ((associatedSheaf Γ).obj V) (triv k H Γ k)) :
    fibreLid W (fibreMap ((associatedSheaf Γ).map f) m) =
      Comod.Hom.toLinearMap f (fibreLid V m) := by
  change TensorProduct.lid k W ((Comod.Hom.toLinearMap f).baseChange k m) =
    Comod.Hom.toLinearMap f (TensorProduct.lid k V m)
  change k ⊗[k] V at m
  induction m with
  | zero => simp only [map_zero]
  | add m n hm hn => simp only [map_add, hm, hn]
  | tmul c v => rw [LinearMap.baseChange_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
      map_smul]

end AssociatedSheaf

section Subsingleton

variable [Subsingleton Γ]

/-- If the group `Γ` is trivial, every point has an arrow from the trivial representation over
`k`. -/
def base (x : RepresentationPoint (points k H) Γ) : triv k H Γ k ⟶ x :=
  RepresentationPoint.Hom.mk (p := ⟨CommAlgCat.of k k, 1⟩)
    (CommAlgCat.ofHom (Algebra.ofId k x.ring)) 1 fun γ => by
      rw [Subsingleton.elim γ 1]
      simp

/-- The restriction along an arrow, in terms of the module at the trivial representation. -/
theorem res_frameAt_base (φ : x ⟶ y) (m : x.ring ⊗[k] At F (triv k H Γ k)) :
    res F φ (frameAt F (base x) m) = frameAt F (base y)
      ((translate (coact F) φ.elt).liftBaseChange y.ring (φ.map.hom.toLinearMap.rTensor _ m)) := by
  obtain ⟨R, ρ⟩ := x
  obtain ⟨S, σ⟩ := y
  obtain rfl : ρ = 1 := MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one]
  obtain rfl : σ = 1 := MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one]
  exact res_arrow_frame F φ.map.hom φ.elt m

theorem frameAt_symm_res (φ : x ⟶ y) (m : At F x) :
    (frameAt F (base y)).symm (res F φ m) = (translate (coact F) φ.elt).liftBaseChange y.ring
      (φ.map.hom.toLinearMap.rTensor _ ((frameAt F (base x)).symm m)) := by
  rw [LinearEquiv.symm_apply_eq, ← res_frameAt_base, LinearEquiv.apply_symm_apply]

end Subsingleton

end Published3.TrivialPoints

end
