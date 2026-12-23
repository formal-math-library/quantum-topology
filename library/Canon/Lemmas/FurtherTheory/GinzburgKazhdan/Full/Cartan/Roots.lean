import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Parabolic
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.ChevalleyInvolution
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.TorusPart
import Canon.Lemmas.RootDatum.BaseFromDominance

/-!
# The Lie algebra of a maximal torus as a Cartan subalgebra

Let `F` be a root decomposition of the Lie algebra of a semisimple group for a torus `T` and a root
datum `R`.  Then `Lie T` is a Cartan subalgebra, its roots are the differentials of those of `R`,
and a base of `R` is a base of its root system.

## Main definitions

* `FurtherTheory.KostantSection.torusSubalgebra φ`: the subalgebra.
* `FurtherTheory.KostantSection.rootEquiv F`: the roots.
* `FurtherTheory.KostantSection.liftBase F b`: the base.
-/

noncomputable section

open HopfAlgebra LieAlgebra LieAlgebra.IsKilling Module RootPairing WithConv

universe u

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X]

/-- The Lie algebra of a torus as a subalgebra. -/
def torusSubalgebra (φ : H →ₐc[k] AddMonoidAlgebra k X) : LieSubalgebra k (PointDerivation k H) :=
  (PointDerivation.map φ).range

/-- The tangent vectors of the torus as elements of the subalgebra. -/
def torusElement (φ : H →ₐc[k] AddMonoidAlgebra k X) :
    PointDerivation k (AddMonoidAlgebra k X) →ₗ[k] torusSubalgebra φ :=
  (PointDerivation.map φ).rangeRestrict.toLinearMap

/-- The tangent vectors of the torus in the Lie algebra of the group. -/
@[simp]
theorem coe_torusElement (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (z : PointDerivation k (AddMonoidAlgebra k X)) :
    (torusElement φ z : PointDerivation k H) = PointDerivation.map φ z :=
  rfl

/-- The elements of the subalgebra. -/
theorem exists_torusElement_eq {φ : H →ₐc[k] AddMonoidAlgebra k X} (x : torusSubalgebra φ) :
    ∃ z, torusElement φ z = x :=
  let ⟨z, hz⟩ := x.2
  ⟨z, Subtype.ext hz⟩

variable [CharZero k] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R)

include F in
/-- The Lie algebra of the torus is a Cartan subalgebra. -/
theorem isCartanSubalgebra_torusSubalgebra [Finite ι] :
    (torusSubalgebra φ).IsCartanSubalgebra := by
  obtain ⟨C, hC, h⟩ := GinzburgKazhdan.exists_isCartanSubalgebra_of_isRootSpanned F.isRootSpanned
  rwa [show torusSubalgebra φ = C from LieSubalgebra.toSubmodule_injective h.symm]

section Weights

variable [(torusSubalgebra φ).IsCartanSubalgebra]

omit [CharZero k] in
/-- A root vector lies in the root space. -/
theorem rootVec_mem_rootSpace_rootForm (i : ι) :
    F.rootVec i ∈ rootSpace (torusSubalgebra φ) (F.rootForm i : torusSubalgebra φ → k) := by
  refine LieModule.weightSpace_le_genWeightSpace _ _ ((LieModule.mem_weightSpace _ _).2 fun x ↦ ?_)
  obtain ⟨z, rfl⟩ := exists_torusElement_eq x
  exact (F.lie_map_rootVec z i).trans (congrArg (· • F.rootVec i) (F.rootForm_map i z).symm)

omit [(torusSubalgebra φ).IsCartanSubalgebra] in
/-- The roots are not zero. -/
theorem rootForm_ne_zero (i : ι) : (F.rootForm i : torusSubalgebra φ → k) ≠ 0 := fun h ↦ by
  have h' := (F.rootForm_map i _).symm.trans
    (congrFun h (torusElement φ (torusVector k X (corootMap k R i))))
  rw [characterDifferential_root_coroot] at h'
  exact two_ne_zero h'

variable [Algebra.FiniteType k H] [IsAlgClosed k] [IsKilling k (PointDerivation k H)]

/-- A root of the root datum as a root of the Cartan subalgebra. -/
def rootIndex (i : ι) : (torusSubalgebra φ).root :=
  ⟨⟨F.rootForm i, fun h ↦ F.rootVec_ne_zero i
    ((LieSubmodule.eq_bot_iff _).1 h _ (rootVec_mem_rootSpace_rootForm F i))⟩, by
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rootForm_ne_zero F i⟩⟩

end Weights

variable [Algebra.FiniteType k H] [IsAlgClosed k] [IsKilling k (PointDerivation k H)]
  [(torusSubalgebra φ).IsCartanSubalgebra] [Module.Free ℤ X]

omit [IsAlgClosed k] [IsKilling k (PointDerivation k H)] in
/-- Every root of the Cartan subalgebra comes from the root datum. -/
theorem rootIndex_bijective : Function.Bijective (rootIndex F) := by
  refine ⟨fun i j h ↦ R.root.injective (by_contra fun hne ↦ ?_), fun α ↦ by_contra fun hα ↦ ?_⟩
  · obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hne
    refine hl ?_
    have h' : F.rootForm i (torusElement φ (torusVector k X l)) =
        F.rootForm j (torusElement φ (torusVector k X l)) :=
      DFunLike.congr_fun (congrArg Subtype.val h) (torusElement φ (torusVector k X l))
    exact (characterDifferential_torusVector _ l).symm.trans ((F.rootForm_map i _).symm.trans
      (h'.trans ((F.rootForm_map j _).trans (characterDifferential_torusVector _ l))))
  · obtain ⟨x, hx, hx0⟩ := α.1.exists_ne_zero
    let N : LieSubmodule k (torusSubalgebra φ) (PointDerivation k H) :=
      ⨆ (χ : torusSubalgebra φ → k) (_ : χ ≠ α.1), rootSpace (torusSubalgebra φ) χ
    have hN {χ : torusSubalgebra φ → k} (hχ : χ ≠ α.1) : rootSpace (torusSubalgebra φ) χ ≤ N :=
      le_iSup₂ (f := fun (χ : torusSubalgebra φ → k) (_ : χ ≠ α.1) ↦
        rootSpace (torusSubalgebra φ) χ) χ hχ
    have hle : (⊤ : Submodule k (PointDerivation k H)) ≤ N.toSubmodule := by
      rw [← F.span_eq_top, sup_le_iff, Submodule.span_le, range_torusLieHom]
      constructor
      · rintro _ ⟨z, rfl⟩
        refine hN (χ := 0) (fun h ↦ (Finset.mem_filter.1 α.2).2 h.symm) ?_
        rw [← LieSubmodule.mem_toSubmodule, rootSpace_zero_eq]
        exact (torusElement φ z).2
      · rintro _ ⟨i, rfl⟩
        exact hN (fun h ↦ hα ⟨i, Subtype.ext (DFunLike.coe_injective h)⟩)
          (rootVec_mem_rootSpace_rootForm F i)
    exact hx0 ((LieModule.iSupIndep_genWeightSpace k (torusSubalgebra φ) (PointDerivation k H)
      α.1).le_bot ((LieSubmodule.mem_inf _ _ _).2 ⟨hx, hle trivial⟩))

/-- The roots of the Cartan subalgebra. -/
def rootEquiv : ι ≃ (torusSubalgebra φ).root := .ofBijective _ (rootIndex_bijective F)

/-- The roots are the differentials of those of the root datum. -/
theorem root_rootEquiv (i : ι) (z : PointDerivation k (AddMonoidAlgebra k X)) :
    (rootSystem (torusSubalgebra φ)).root (rootEquiv F i) (torusElement φ z) =
      characterDifferential (R.root i) z :=
  F.rootForm_map i z

omit [IsAlgClosed k] [IsKilling k (PointDerivation k H)] in
/-- The root vectors lie in the root spaces. -/
theorem rootVec_mem_rootSpace (i : ι) :
    F.rootVec i ∈ rootSpace (torusSubalgebra φ) ((rootEquiv F i).1 : torusSubalgebra φ → k) :=
  rootVec_mem_rootSpace_rootForm F i

/-- The coroots. -/
theorem coroot_rootEquiv (i : ι) : coroot (rootEquiv F i).1 =
    torusElement φ (torusVector k X (corootMap k R i)) := by
  refine Subtype.ext ((IsSl2Triple.h_eq_coroot (α := (rootEquiv F i).1)
    (Finset.mem_filter.1 (rootEquiv F i).2).2 (F.isSl2Triple i) (rootVec_mem_rootSpace F i)
    ?_).symm.trans (map_torusVector φ _).symm)
  convert rootVec_mem_rootSpace F (R.reflectionPerm i i) using 2
  refine funext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := exists_torusElement_eq x
  obtain ⟨l, rfl⟩ := exists_torusVector_eq z
  have h (j : ι) := root_rootEquiv F j (torusVector k X l)
  simp only [characterDifferential_torusVector] at h
  refine (congrArg Neg.neg (h i)).trans (Eq.trans ?_ (h _).symm)
  rw [root_reflectionPerm, RootPairing.reflection_apply_self, map_neg]

/-- A root is the same combination of simple roots as in the root datum. -/
theorem root_rootEquiv_eq_sum {s : Finset ι} {i : ι} {f : ι → ℤ}
    (h : R.root i = ∑ j ∈ s, f j • R.root j) :
    (rootSystem (torusSubalgebra φ)).root (rootEquiv F i) =
      ∑ j ∈ s, f j • (rootSystem (torusSubalgebra φ)).root (rootEquiv F j) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := exists_torusElement_eq x
  obtain ⟨l, rfl⟩ := exists_torusVector_eq z
  rw [root_rootEquiv, characterDifferential_torusVector, h, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_apply, root_rootEquiv, characterDifferential_torusVector, map_zsmul]

variable (b : R.Base)

/-- The simple roots are independent. -/
theorem linearIndepOn_root_rootEquiv : LinearIndepOn k (rootSystem (torusSubalgebra φ)).root
    (rootEquiv F '' (b.support : Set ι)) := by
  have hli : LinearIndependent ℤ fun j : b.support ↦ R.root' j :=
    b.linearIndepOn_root.linearIndependent.map' R.toLinearMap
      (LinearMap.ker_eq_bot.2 R.toPerfPair.injective)
  choose ω hω hω0 using RootDatum.exists_pos_orthogonal _ hli
  let x (j : b.support) : torusSubalgebra φ := torusElement φ (torusVector k X
    ((Int.castAddHom k).comp (R.flip.toLinearMap (ω j)).toAddMonoidHom))
  have hx (i : ι) (j : b.support) : (rootSystem (torusSubalgebra φ)).root (rootEquiv F i) (x j) =
      (R.root' i (ω j) : k) := by
    rw [root_rootEquiv, characterDifferential_torusVector]
    rfl
  refine LinearIndepOn.image_of_comp _ _ ?_
  refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
  have h := LinearMap.congr_fun hg (x j)
  rw [LinearMap.sum_apply, Finset.sum_eq_single j (fun i _ hi ↦ ?_) (by simp)] at h
  · refine (mul_eq_zero.1 ((congrArg (g j * ·) (hx j j).symm).trans h)).resolve_right ?_
    exact Int.cast_ne_zero.2 (hω j).ne'
  · refine (congrArg (g i * ·) (hx i j)).trans ?_
    rw [hω0 j i hi, Int.cast_zero, mul_zero]

/-- The base of the root system of the Cartan subalgebra. -/
def liftBase : (rootSystem (torusSubalgebra φ)).Base :=
  .mk' _ (rootEquiv F '' (b.support : Set ι)) (linearIndepOn_root_rootEquiv F b) fun α ↦ by
    obtain ⟨i, rfl⟩ := (rootEquiv F).surjective α
    obtain ⟨f, -, h⟩ := b.exists_root_eq_sum_nat_or_neg i
    have hf (j) (hj : j ∈ b.support) : f j • (rootSystem (torusSubalgebra φ)).root (rootEquiv F j) ∈
        AddSubmonoid.closure ((rootSystem (torusSubalgebra φ)).root ''
          (rootEquiv F '' (b.support : Set ι))) :=
      nsmul_mem (AddSubmonoid.subset_closure
        (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hj))) _
    refine h.imp (fun h ↦ ?_) fun h ↦ ?_
    · rw [root_rootEquiv_eq_sum F (f := fun j ↦ f j) (by simpa using h)]
      exact sum_mem fun j hj ↦ by simpa using hf j hj
    · rw [root_rootEquiv_eq_sum F (f := fun j ↦ -f j) (by simpa using h)]
      simpa using sum_mem hf

/-- The simple roots. -/
theorem support_liftBase :
    (liftBase F b).support = b.support.map (rootEquiv F).toEmbedding :=
  Finset.ext fun α ↦ by simp [liftBase, RootPairing.Base.mk']

/-- The heights of the roots. -/
theorem height_rootEquiv (i : ι) : (liftBase F b).height (rootEquiv F i) = b.height i := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  rw [Base.height_eq_sum hf, Base.height_eq_sum (f := f ∘ (rootEquiv F).symm)
    (by rw [support_liftBase, Finset.sum_map, root_rootEquiv_eq_sum F hf]; simp),
    support_liftBase, Finset.sum_map]
  simp

namespace IsPrincipalFrame

open GinzburgKazhdan.Generation

variable {F b} {y : PointDerivation k (AddMonoidAlgebra k X)} {e : PointDerivation k H}
  (hF : IsPrincipalFrame F b y e)

include hF

/-- The nilpotent element is a sum of simple root vectors. -/
theorem exists_rootSpace_eq_sum : ∃ c : (torusSubalgebra φ).root → PointDerivation k H,
    (∀ i ∈ (liftBase F b).support, c i ∈ rootSpace (torusSubalgebra φ) (i.1 : _ → k) ∧ c i ≠ 0) ∧
      e = ∑ i ∈ (liftBase F b).support, c i := by
  obtain ⟨c, hc, he⟩ := hF.exists_eq_sum
  refine ⟨fun α ↦ c ((rootEquiv F).symm α) • F.rootVec ((rootEquiv F).symm α), ?_, ?_⟩
  · rw [support_liftBase]
    rintro _ hα
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hα
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    exact ⟨Submodule.smul_mem _ _ (rootVec_mem_rootSpace F i),
      smul_ne_zero (hc i hi) (F.rootVec_ne_zero i)⟩
  · rw [support_liftBase, Finset.sum_map, he]
    simp

variable [R.IsReduced]

/-- The element with the heights of the roots as values. -/
theorem principalElement_eq :
    principalElement (liftBase F b) = torusElement φ ((2 : k)⁻¹ • y) := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff k]
  intro l
  have hl : l ∈ Submodule.span k (Set.range (rootSystem (torusSubalgebra φ)).root) := by
    rw [RootPairing.IsRootSystem.span_root_eq_top]
    trivial
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨α, rfl⟩ := hl
    obtain ⟨i, rfl⟩ := (rootEquiv F).surjective α
    rw [map_sub, root_principalElement, root_rootEquiv, map_smul, hF.root_eq_height,
      height_rootEquiv, smul_eq_mul, inv_mul_cancel_left₀ two_ne_zero, sub_self]
  | zero => rw [LinearMap.zero_apply]
  | add l l' _ _ h h' => rw [LinearMap.add_apply, h, h', add_zero]
  | smul c l _ h => rw [LinearMap.smul_apply, h, smul_zero]

/-- The elements of positive degree. -/
theorem gradedPart_principalElement :
    gradedPart (K := k) ((principalElement (liftBase F b) : torusSubalgebra φ) :
        PointDerivation k H) {n | 0 < n} =
      lowerPart (k := k) (halfNeutral k (-PointDerivation.map φ y)) (-1) := by
  have h (n : ℤ) : weightPiece (k := k) (halfNeutral k (-PointDerivation.map φ y)) (-n) =
      (ad k _ ((principalElement (liftBase F b) : torusSubalgebra φ) :
        PointDerivation k H)).eigenspace (n : k) := by
    rw [weightPiece_halfNeutral_neg, neg_neg, hF.principalElement_eq, coe_torusElement, map_smul]
    rfl
  refine le_antisymm (iSup₂_le fun n hn ↦ ?_) (iSup₂_le fun n hn ↦ ?_)
  · rw [← h]
    exact weightPiece_le_lowerPart _ (neg_le_neg (Int.add_one_le_of_lt hn))
  · rw [← neg_neg n, h]
    exact le_iSup₂ (f := fun (n : ℤ) (_ : 0 < n) ↦ (ad k _ ((principalElement (liftBase F b) :
      torusSubalgebra φ) : PointDerivation k H)).eigenspace (n : k)) (-n) (by
        have := Set.mem_Iic.1 hn
        omega)

/-- The positive root vectors have positive degree. -/
theorem mem_lowerPart_of_mem_rootSpace {α : (torusSubalgebra φ).root} (hα : (liftBase F b).IsPos α)
    {x : PointDerivation k H} (hx : x ∈ rootSpace (torusSubalgebra φ) (α.1 : _ → k)) :
    x ∈ lowerPart (k := k) (halfNeutral k (-PointDerivation.map φ y)) (-1) := by
  rw [← hF.gradedPart_principalElement]
  refine Submodule.mem_iSup_of_mem ((liftBase F b).height α) (Submodule.mem_iSup_of_mem hα ?_)
  rw [End.mem_eigenspace_iff, ad_apply, ← root_principalElement]
  exact lie_eq_smul_of_mem_rootSpace hx _

end IsPrincipalFrame

end FurtherTheory.KostantSection
