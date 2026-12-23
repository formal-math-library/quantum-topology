import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Flat.Basic

/-!
# Cell data over a field extension

For a field `L` over `k` the points of `G_L = Spec (L ⊗ H)` in an `L`-algebra are those of
`G = Spec H`, and a torus, root homomorphisms and a big cell of `G` give those of `G_L`, with the
same points.

## Main definitions

* `HopfAlgebra.extensionPoints`: the isomorphism of groups of points.
* `HopfAlgebra.extensionTorus`: the torus of the extended group.

## Main results

* `HopfAlgebra.CellDatum.exists_extension`: the cell datum of the extended group.
-/

noncomputable section

open WithConv Coalgebra
open scoped TensorProduct

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type*} [AddCommGroup X] (L : Type u) [Field L] [Algebra k L]
  (R : Type*) [CommRing R] [Algebra k R] [Algebra L R] [IsScalarTower k L R]

variable (H) in
/-- An algebra map on `L ⊗ H` over `L` is one on `H` over `k`. -/
def extensionHom : (L ⊗[k] H →ₐ[L] R) ≃ (H →ₐ[k] R) where
  toFun f := (f.restrictScalars k).comp Algebra.TensorProduct.includeRight
  invFun g := Algebra.TensorProduct.lift (Algebra.ofId L R) g fun _ _ => .all _ _
  left_inv f := Algebra.TensorProduct.ext (by ext) (by ext x; simp)
  right_inv g := by ext x; simp

variable (H) in
/-- **The points of the extended group** are the points of the group. -/
def extensionPoints : Points L (L ⊗[k] H) R ≃* Points k H R :=
  Units.mapEquiv
    { toFun := fun f => toConv (extensionHom H L R f.ofConv)
      invFun := fun g => toConv ((extensionHom H L R).symm g.ofConv)
      left_inv := fun f => WithConv.ext ((extensionHom H L R).symm_apply_apply f.ofConv)
      right_inv := fun g => WithConv.ext ((extensionHom H L R).apply_symm_apply g.ofConv)
      map_mul' := fun f g => WithConv.ext (AlgHom.ext fun x => by
        change (f * g).ofConv (1 ⊗ₜ[k] x) = _
        rw [AlgHom.convMul_apply, AlgHom.convMul_apply, TensorProduct.comul_tmul, ← (ℛ k x).eq]
        simp [extensionHom, TensorProduct.tmul_sum, map_sum]) }

theorem toAlgHom_extensionPoints (p : Points L (L ⊗[k] H) R) :
    (extensionPoints H L R p).toAlgHom = extensionHom H L R p.toAlgHom :=
  rfl

variable {R} in
theorem pointsMap_extensionPoints {S : Type*} [CommRing S] [Algebra k S] [Algebra L S]
    [IsScalarTower k L S] (φ : R →ₐ[L] S) (p : Points L (L ⊗[k] H) R) :
    extensionPoints H L S (pointsMap L (L ⊗[k] H) φ p) =
      pointsMap k H (φ.restrictScalars k) (extensionPoints H L R p) :=
  rfl

/-- Functions on the torus change their field of coefficients. -/
def coefficientsHom (X : Type*) [AddCommGroup X] :
    AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra L X :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra L X) X (AddMonoidAlgebra.of L X)

theorem coefficientsHom_single (x : X) :
    coefficientsHom (k := k) L X (AddMonoidAlgebra.single x 1) = AddMonoidAlgebra.single x 1 := by
  simp [coefficientsHom]

/-- The functions on the extended torus. -/
def torusExtensionHom (X : Type*) [AddCommGroup X] :
    L ⊗[k] AddMonoidAlgebra k X →ₐc[L] AddMonoidAlgebra L X :=
  BialgHom.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId L _) (coefficientsHom L X) fun _ _ => .all _ _)
    (Algebra.TensorProduct.ext (by ext) (algHom_ext_single fun x => by
      simp [coefficientsHom_single]))
    (Algebra.TensorProduct.ext (by ext) (algHom_ext_single fun x => by
      simp [coefficientsHom_single]))

/-- **The torus of the extended group.** -/
def extensionTorus (τ : H →ₐc[k] AddMonoidAlgebra k X) :
    L ⊗[k] H →ₐc[L] AddMonoidAlgebra L X :=
  (torusExtensionHom L X).comp (Bialgebra.TensorProduct.map (BialgHom.id L L) τ)

theorem extensionTorus_tmul (τ : H →ₐc[k] AddMonoidAlgebra k X) (c : L) (h : H) :
    extensionTorus L τ (c ⊗ₜ h) = c • coefficientsHom L X (τ h) := by
  simp [extensionTorus, torusExtensionHom, Algebra.smul_def]

variable {R} in
/-- Torus points are those of the torus of the group. -/
theorem extensionPoints_torusPoint (τ : H →ₐc[k] AddMonoidAlgebra k X)
    (t : Multiplicative X →* R) :
    extensionPoints H L R (torusPoint (extensionTorus L τ : L ⊗[k] H →ₐ[L] _) t) =
      torusPoint (τ : H →ₐ[k] AddMonoidAlgebra k X) t := by
  refine Points.toAlgHom_injective ?_
  rw [toAlgHom_extensionPoints, torusPoint, torusPoint, Points.toAlgHom_ofAlgHom,
    Points.toAlgHom_ofAlgHom]
  have h : ((AddMonoidAlgebra.lift L R X t).restrictScalars k).comp (coefficientsHom L X) =
      AddMonoidAlgebra.lift k R X t := algHom_ext_single fun x => by simp [coefficientsHom_single]
  refine AlgHom.ext fun a => ?_
  rw [← h]
  simp [extensionHom, extensionTorus_tmul]

/-- The functions of the extended group on a root curve. -/
def extensionRoot (u : H →ₐ[k] Polynomial k) : L ⊗[k] H →ₐ[L] Polynomial L :=
  (extensionHom H L (Polynomial L)).symm ((Polynomial.mapAlgHom (Algebra.ofId k L)).comp u)

variable {R} in
/-- Root points are those of the root curve. -/
theorem extensionPoints_rootPoint (u : H →ₐ[k] Polynomial k) (x : R) :
    extensionPoints H L R (rootPoint (extensionRoot L u) x) = rootPoint u x := by
  refine Points.toAlgHom_injective ?_
  rw [toAlgHom_extensionPoints, rootPoint, rootPoint, Points.toAlgHom_ofAlgHom,
    Points.toAlgHom_ofAlgHom]
  have h : ((Polynomial.aeval (R := L) x).restrictScalars k).comp
      (Polynomial.mapAlgHom (Algebra.ofId k L)) = Polynomial.aeval (R := k) x :=
    Polynomial.algHom_ext (by simp)
  refine AlgHom.ext fun a => ?_
  rw [← h]
  simp [extensionHom, extensionRoot]

/-- The functions on the big cell of the extended group. -/
def cellExtensionHom (ι X : Type*) [AddCommGroup X] :
    L ⊗[k] MvPolynomial ι (AddMonoidAlgebra k X) →ₐ[L] MvPolynomial ι (AddMonoidAlgebra L X) :=
  Algebra.TensorProduct.lift (Algebra.ofId L _)
    (MvPolynomial.mapAlgHom (coefficientsHom L X)) fun _ _ => .all _ _

theorem cellExtensionHom_bijective (ι : Type*) :
    Function.Bijective (cellExtensionHom (k := k) L ι X) := by
  let T := L ⊗[k] MvPolynomial ι (AddMonoidAlgebra k X)
  let c : AddMonoidAlgebra L X →ₐ[L] T := AddMonoidAlgebra.lift L T X
    ((Algebra.TensorProduct.includeRight.toRingHom.comp MvPolynomial.C).toMonoidHom.comp
      (AddMonoidAlgebra.of k X))
  let i : MvPolynomial ι (AddMonoidAlgebra L X) →ₐ[L] T :=
    { MvPolynomial.eval₂Hom (c : AddMonoidAlgebra L X →+* T)
        fun j => 1 ⊗ₜ[k] MvPolynomial.X j with
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply L (AddMonoidAlgebra L X)
          (MvPolynomial ι (AddMonoidAlgebra L X)), MvPolynomial.algebraMap_eq]
        simpa using c.commutes r }
  have hr : (i.comp (cellExtensionHom (k := k) L ι X)) = AlgHom.id L T := by
    refine Algebra.TensorProduct.ext (by ext) (MvPolynomial.algHom_ext' ?_ fun j => ?_)
    · refine algHom_ext_single fun x => ?_
      simp [cellExtensionHom, i, c, coefficientsHom_single, T, ← AddMonoidAlgebra.one_def]
    · simp [cellExtensionHom, i, T, ← AddMonoidAlgebra.one_def]
  have hl : (cellExtensionHom (k := k) L ι X).comp i = AlgHom.id L _ := by
    refine MvPolynomial.algHom_ext' (algHom_ext_single fun x => ?_) fun j => ?_
    · simp [cellExtensionHom, i, c, coefficientsHom_single, ← AddMonoidAlgebra.one_def]
    · simp [cellExtensionHom, i, ← AddMonoidAlgebra.one_def]
  exact ⟨Function.LeftInverse.injective (g := i) (DFunLike.congr_fun hr :),
    Function.RightInverse.surjective (g := i) (DFunLike.congr_fun hl)⟩

/-- The big cell map of the extended group is that of the group with coefficients in `L`. -/
theorem bigCellMap_extension {ι : Type*} (τ : H →ₐc[k] AddMonoidAlgebra k X)
    (u : ι → (H →ₐ[k] Polynomial k)) (lneg lpos : List ι) :
    bigCellMap (extensionTorus L τ : L ⊗[k] H →ₐ[L] AddMonoidAlgebra L X)
        (fun i => extensionRoot L (u i)) lneg lpos =
      (cellExtensionHom L ι X).comp (Algebra.TensorProduct.map (AlgHom.id L L)
        (bigCellMap (τ : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos)) := by
  refine (extensionHom H L _).injective ?_
  let q : MvPolynomial ι (AddMonoidAlgebra k X) →ₐ[k] MvPolynomial ι (AddMonoidAlgebra L X) :=
    MvPolynomial.mapAlgHom (coefficientsHom L X)
  have hr : ∀ l : List ι, pointsMap k H q
      (l.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod =
      extensionPoints H L _ (l.map fun i => rootPoint (extensionRoot L (u i))
        (MvPolynomial.X i)).prod := fun l => by
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => by
      simp [pointsMap_rootPoint, extensionPoints_rootPoint, q])
  have key : pointsMap k H q
      ((lneg.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod *
        torusPoint (τ : H →ₐ[k] AddMonoidAlgebra k X)
          ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp
            (AddMonoidAlgebra.of k X)) *
        (lpos.map fun i => rootPoint (u i) (MvPolynomial.X i)).prod) =
      extensionPoints H L _
      ((lneg.map fun i => rootPoint (extensionRoot L (u i)) (MvPolynomial.X i)).prod *
        torusPoint (extensionTorus L τ : L ⊗[k] H →ₐ[L] AddMonoidAlgebra L X)
          ((MvPolynomial.C : AddMonoidAlgebra L X →+* _).toMonoidHom.comp
            (AddMonoidAlgebra.of L X)) *
        (lpos.map fun i => rootPoint (extensionRoot L (u i)) (MvPolynomial.X i)).prod) := by
    simp only [map_mul, hr, pointsMap_torusPoint, extensionPoints_torusPoint]
    congr 3
    ext x
    simp [q, coefficientsHom]
  refine Eq.trans (congrArg Points.toAlgHom key.symm) ?_
  rw [Points.toAlgHom_pointsMap]
  refine AlgHom.ext fun a => ?_
  simp only [AlgHom.comp_apply, extensionHom, cellExtensionHom, Equiv.coe_fn_mk,
    AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul]
  rfl

namespace CellDatum

variable {ι Y : Type*} [AddCommGroup Y]

/-- The relation of the roots at a unit of any algebra that is the image of the variable. -/
theorem relation_map {R : Type*} [CommRing R] [Algebra k R] (D : CellDatum k H ι X Y)
    (φ : LaurentPolynomial k →ₐ[k] R) (v : Rˣ) (hv : φ (universalUnit k : LaurentPolynomial k) = v)
    {i : ι} :
    (rootPoint (D.root i) (v : R) * rootPoint (D.root (D.P.reflectionPerm i i)) (-(↑v⁻¹ : R)) *
        rootPoint (D.root i) (v : R)) *
      (rootPoint (D.root i) (1 : R) * rootPoint (D.root (D.P.reflectionPerm i i)) (-1 : R) *
        rootPoint (D.root i) (1 : R))⁻¹ =
      torusPoint (D.torus : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterPoint (D.P.coroot' i) v) := by
  have hu : Units.map (φ : LaurentPolynomial k →* R) (universalUnit k) = v := Units.ext hv
  have h := congrArg (pointsMap k H φ) (D.relation i)
  simp only [map_mul, map_inv, pointsMap_rootPoint, pointsMap_torusPoint, map_neg, map_one] at h
  rw [← hu]
  refine h.trans (congrArg _ (MonoidHom.ext fun x => ?_))
  simp [cocharacterPoint, ← map_zpow]

/-- **A cell datum of the group gives one of the extended group**, with the same root datum and
the same torus points. -/
theorem exists_extension (D : CellDatum k H ι X Y) :
    ∃ D' : CellDatum L (L ⊗[k] H) ι X Y, D'.P = D.P ∧ D'.torus = extensionTorus L D.torus := by
  refine ⟨{
    P := D.P
    torus := extensionTorus L D.torus
    root := fun i => extensionRoot L (D.root i)
    lneg := D.lneg
    lpos := D.lpos
    lneg_nodup := D.lneg_nodup
    lpos_nodup := D.lpos_nodup
    mem_lneg_iff := D.mem_lneg_iff
    isRootHom := fun i => ⟨?_, ?_, ?_⟩
    relation := fun i => ?_
    cell := ?_ }, rfl, rfl⟩
  · refine (AlgHom.range_eq_top _).1 (top_unique ?_)
    rw [← Polynomial.adjoin_X, Algebra.adjoin_le_iff]
    rintro _ rfl
    obtain ⟨a, ha⟩ := (D.isRootHom i).1 Polynomial.X
    exact ⟨1 ⊗ₜ a, by simp [extensionRoot, extensionHom, ha]⟩
  · refine (extensionPoints H L _).injective ?_
    simp only [map_mul, extensionPoints_rootPoint]
    exact (D.isRootHom i).rootPoint_add _ _
  · refine (extensionPoints H L _).injective ?_
    simp only [map_mul, map_inv, extensionPoints_rootPoint, extensionPoints_torusPoint]
    exact (D.isRootHom i).conj_rootPoint _ _
  · refine (extensionPoints H L _).injective ?_
    simp only [map_mul, map_inv, extensionPoints_rootPoint, extensionPoints_torusPoint]
    exact D.relation_map (coefficientsHom (k := k) L ℤ) (universalUnit L)
      (coefficientsHom_single L _)
  · obtain ⟨hinj, f, hf, hsurj⟩ := D.cell
    rw [bigCellMap_extension]
    let m := bigCellMap (D.torus : H →ₐ[k] AddMonoidAlgebra k X) D.root D.lneg D.lpos
    let e := cellExtensionHom (k := k) L ι X
    refine ⟨(cellExtensionHom_bijective (k := k) L ι).1.comp
      (Module.Flat.lTensor_preserves_injective_linearMap (R := k) (M := L) m.toLinearMap hinj),
      1 ⊗ₜ f, ?_, ?_⟩
    · exact (hf.map (Algebra.TensorProduct.includeRight (R := k) (A := L))).map e
    intro a
    obtain ⟨z, rfl⟩ := (cellExtensionHom_bijective (k := k) L ι).2 a
    suffices hz : ∃ (h : L ⊗[k] H) (n : ℕ), z * (1 ⊗ₜ m f) ^ n =
        Algebra.TensorProduct.map (AlgHom.id L L) m h by
      obtain ⟨h, n, hn⟩ := hz
      refine ⟨h, n, ?_⟩
      simp only [AlgHom.comp_apply]
      rw [← map_pow, ← map_mul]
      exact congrArg e (Eq.trans (by simp [m]) hn)
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul c p =>
      obtain ⟨h, n, hn⟩ := hsurj p
      exact ⟨c ⊗ₜ h, n, by simp [Algebra.TensorProduct.tmul_pow, ← hn, m]⟩
    | add z z' hz hz' =>
      obtain ⟨h, n, hn⟩ := hz
      obtain ⟨h', n', hn'⟩ := hz'
      refine ⟨h * (1 ⊗ₜ f) ^ n' + h' * (1 ⊗ₜ f) ^ n, n + n', ?_⟩
      simp only [map_add, map_mul, map_pow, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        ← hn, ← hn', pow_add]
      ring

end CellDatum

end HopfAlgebra

end
