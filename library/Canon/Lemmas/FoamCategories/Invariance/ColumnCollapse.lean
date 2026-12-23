/-
Collapsing the columns of a cone onto the retract of its target.
-/
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Columns that collapse

Let `M : KA ⟶ KB` be a map of cochain complexes whose components contract onto the components of
`low : L ⟶ W`: there are projections that are maps of complexes, degreewise inclusions and maps
`back` from `KB` to `KA` satisfying the identities of a partial contraction of each two-term
column.  Then the cone of `M` is homotopy equivalent to the cone of `low`
(`FoamCat.ColumnData.lowEquiv`), hence to `W` if `L` is contractible
(`FoamCat.ColumnData.homotopyEquiv`).  The maps are explicit and no boundedness is used.

In the slide of a crossing past a strand of a neighbouring colour the columns are crossings of a
thin strand, `L` is a contractible string of divided powers and `W` is the complex after the
slide.

## Main definitions

* `FoamCat.ColumnData`, `FoamCat.ColumnData.lowEquiv`, `FoamCat.ColumnData.homotopyEquiv`.
* `FoamCat.coneEquivOfContractible`.
-/

open CategoryTheory Limits HomologicalComplex CochainComplex HomComplex

noncomputable section

namespace FoamCat

variable {V : Type*} [Category V] [Preadditive V]

/-- A contraction of each column of a map of complexes, the projections being maps of
complexes. -/
structure ColumnData {KA KB : CochainComplex V ℤ} (M : KA ⟶ KB) (L W : CochainComplex V ℤ) where
  /-- the projection of the source -/
  projA : KA ⟶ L
  /-- the projection of the target -/
  projB : KB ⟶ W
  /-- the collapsed columns -/
  low : L ⟶ W
  /-- the inclusion in the source -/
  inclA : ∀ p, L.X p ⟶ KA.X p
  /-- the inclusion in the target -/
  inclB : ∀ p, W.X p ⟶ KB.X p
  /-- the contraction of the rest of a column -/
  back : ∀ p, KB.X p ⟶ KA.X p
  comm : M ≫ projB = projA ≫ low
  inclA_comm : ∀ p, inclA p ≫ M.f p = low.f p ≫ inclB p
  inclA_projA : ∀ p, inclA p ≫ projA.f p = 𝟙 _
  inclB_projB : ∀ p, inclB p ≫ projB.f p = 𝟙 _
  back_projA : ∀ p, back p ≫ projA.f p = 0
  totalA : ∀ p, projA.f p ≫ inclA p + M.f p ≫ back p = 𝟙 _
  totalB : ∀ p, projB.f p ≫ inclB p + back p ≫ M.f p = 𝟙 _

namespace ColumnData

variable {KA KB L W : CochainComplex V ℤ} {M : KA ⟶ KB} (D : ColumnData M L W)

attribute [reassoc (attr := simp)] inclA_projA inclB_projB back_projA
attribute [reassoc] inclA_comm

/-- The differential of the collapsed target is the compressed differential. -/
@[reassoc]
theorem inclB_d_projB (p q : ℤ) : D.inclB p ≫ KB.d p q ≫ D.projB.f q = W.d p q := by
  rw [← D.projB.comm, inclB_projB_assoc]

/-- The differential of the collapsed source is the compressed differential. -/
@[reassoc]
theorem inclA_d_projA (p q : ℤ) : D.inclA p ≫ KA.d p q ≫ D.projA.f q = L.d p q := by
  rw [← D.projA.comm, inclA_projA_assoc]

/-- The inclusion of the source commutes with the differentials up to the contraction. -/
theorem inclA_d (p q : ℤ) : D.inclA p ≫ KA.d p q =
    L.d p q ≫ D.inclA q + D.low.f p ≫ D.inclB p ≫ KB.d p q ≫ D.back q := by
  have h := (D.inclA p ≫ KA.d p q) ≫= D.totalA q
  rw [Category.comp_id] at h
  rw [← h, Preadditive.comp_add]
  simp only [Category.assoc, D.inclA_d_projA_assoc]
  rw [← M.comm_assoc, D.inclA_comm_assoc]

/-- The contraction commutes with the differentials up to the retract of the target. -/
theorem back_d (p q : ℤ) : D.back p ≫ KA.d p q =
    KB.d p q ≫ D.back q - D.projB.f p ≫ D.inclB p ≫ KB.d p q ≫ D.back q := by
  have h := (D.back p ≫ KA.d p q) ≫= D.totalA q
  simp only [Category.comp_id, Preadditive.comp_add, Category.assoc, ← D.projA.comm_assoc,
    D.back_projA_assoc, zero_comp, zero_add, ← M.comm_assoc] at h
  have hB := eq_sub_of_add_eq' (D.totalB p)
  rw [← h, reassoc_of% hB]
  simp [Preadditive.sub_comp]

variable [HasBinaryBiproducts V]

/-- The map onto the cone of the collapsed columns. -/
def toLow : mappingCone M ⟶ mappingCone D.low :=
  mappingCone.map M D.low D.projA D.projB D.comm

/-- The shifted component of the map from the collapsed target to the cone. -/
def shiftedBack : Cocycle W KA 1 :=
  Cocycle.mk (Cochain.mk fun p q _ => -(D.inclB p ≫ KB.d p q ≫ D.back q)) 2 (by norm_num) (by
    ext p q hpq
    rw [δ_v 1 2 (by norm_num) _ p q hpq (p + 1) (p + 1) (by omega) rfl]
    simp only [Cochain.mk_v, Cochain.zero_v, Preadditive.neg_comp, Preadditive.comp_neg,
      Category.assoc, Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul]
    rw [D.back_d, ← D.inclB_d_projB p (p + 1)]
    simp only [Preadditive.comp_sub, Category.assoc, d_comp_d_assoc, zero_comp, zero_sub]
    simp)

/-- The map from the collapsed target to the cone. -/
def fromTarget : W ⟶ mappingCone M :=
  mappingCone.lift M D.shiftedBack (Cochain.ofHoms D.inclB) (by
    ext p q hpq
    obtain rfl : q = p + 1 := hpq.symm
    have hB := (D.inclB p ≫ KB.d p (p + 1)) ≫= D.totalB (p + 1)
    rw [Category.comp_id, Preadditive.comp_add] at hB
    simp only [Category.assoc, D.inclB_d_projB_assoc] at hB
    rw [Cochain.add_v, δ_v 0 1 (zero_add 1) _ p (p + 1) rfl p (p + 1) (by omega) rfl,
      Cochain.comp_zero_cochain_v]
    simp only [shiftedBack, Cocycle.mk_coe, Cochain.mk_v, Cochain.ofHoms_v, Cochain.ofHom_v,
      Cochain.zero_v, Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.neg_comp,
      Category.assoc, ← hB]
    abel)

/-- The map from the cone of the collapsed columns. -/
def fromLow : mappingCone D.low ⟶ mappingCone M :=
  mappingCone.desc D.low ((Cochain.ofHoms D.inclA).comp (mappingCone.inl M) (zero_add _))
    D.fromTarget (by
      ext p
      rw [δ_v (-1) 0 (by norm_num) _ p p (by omega) (p - 1) (p + 1) rfl rfl]
      simp only [Cochain.zero_cochain_comp_v, Cochain.ofHoms_v, Cochain.ofHom_v, comp_f,
        Category.assoc, Int.negOnePow_zero, one_smul, fromTarget,
        mappingCone.lift_f M _ _ _ p (p + 1) rfl, shiftedBack, Cocycle.mk_coe, Cochain.mk_v,
        mappingCone.inl_v_d M p (p - 1) (p + 1) (by omega) (by omega),
        Preadditive.comp_sub, Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg]
      rw [reassoc_of% (D.inclA_d p (p + 1)), D.inclA_comm_assoc]
      simp only [Preadditive.add_comp, Category.assoc]
      abel)

/-- The map from the collapsed columns is a right inverse of the map onto them. -/
theorem fromLow_toLow : D.fromLow ≫ D.toLow = 𝟙 _ := by
  ext p
  refine (mappingCone.ext_from_iff D.low (p + 1) p rfl _ _).2 ⟨?_, ?_⟩
  · simp [fromLow, toLow, mappingCone.map]
  · simp [fromLow, toLow, fromTarget, mappingCone.map,
      mappingCone.lift_f M _ _ _ p (p + 1) rfl, shiftedBack]

/-- The homotopy between the identity of the cone and the projection onto the collapsed
columns. -/
def collapse : Homotopy (𝟙 (mappingCone M)) (D.toLow ≫ D.fromLow) :=
  mappingCone.descHomotopy M _ _ 0
    ((Cochain.ofHoms D.back).comp (mappingCone.inl M) (zero_add _))
    (by
      ext p q hpq
      obtain rfl : q = p - 1 := by omega
      rw [δ_zero, zero_add, Cochain.add_v]
      simp only [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
        Cochain.ofHoms_v, id_f, comp_f, Category.comp_id, Category.assoc, toLow, mappingCone.map,
        mappingCone.inl_v_desc_f_assoc, fromLow, mappingCone.inl_v_desc_f]
      have hA := D.totalA p =≫ (mappingCone.inl M).v p (p - 1) hpq
      simp only [Category.id_comp, Category.assoc, Preadditive.add_comp] at hA
      conv_lhs => rw [← hA]
      abel)
    (by
      ext p
      rw [Cochain.add_v, δ_v (-1) 0 (by norm_num) _ p p (by omega) (p - 1) (p + 1) rfl rfl]
      simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.ofHoms_v, comp_f,
        Category.comp_id, Category.assoc, toLow, mappingCone.map, fromLow, fromTarget,
        mappingCone.inr_f_desc_f_assoc, mappingCone.inr_f_desc_f,
        mappingCone.lift_f M _ _ _ p (p + 1) rfl, shiftedBack, Cocycle.mk_coe, Cochain.mk_v,
        Int.negOnePow_zero, one_smul, mappingCone.inl_v_d M p (p - 1) (p + 1) (by omega) (by omega),
        Preadditive.comp_sub, Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg]
      rw [reassoc_of% (D.back_d p (p + 1))]
      have hB := D.totalB p =≫ (mappingCone.inr M).f p
      simp only [Category.id_comp, Category.assoc, Preadditive.add_comp] at hB
      conv_lhs => rw [← hB]
      simp only [Preadditive.sub_comp, Category.assoc]
      abel)

/-- **Collapse of the columns**: the cone is homotopy equivalent to the cone of the collapsed
columns. -/
def lowEquiv : HomotopyEquiv (mappingCone M) (mappingCone D.low) where
  hom := D.toLow
  inv := D.fromLow
  homotopyHomInvId := D.collapse.symm
  homotopyInvHomId := Homotopy.ofEq D.fromLow_toLow

end ColumnData

variable [HasBinaryBiproducts V]

/-- The cone of a map out of a contractible complex is homotopy equivalent to its target. -/
def coneEquivOfContractible {L W : CochainComplex V ℤ} (φ : L ⟶ W) (c : Homotopy (𝟙 L) 0) :
    HomotopyEquiv (mappingCone φ) W where
  hom := mappingCone.desc φ ((Cochain.ofHomotopy c).comp (Cochain.ofHom φ) (add_zero _)) (𝟙 W) (by
    rw [δ_comp_zero_cochain _ _ _ (neg_add_cancel 1), δ_ofHomotopy]
    simp [← Cochain.ofHom_comp])
  inv := mappingCone.inr φ
  homotopyHomInvId :=
    (mappingCone.descHomotopy φ _ _
      (-((Cochain.ofHomotopy c).comp (mappingCone.inl φ) (show (-1 : ℤ) + -1 = -2 by norm_num)))
      0 (by
        ext p q hpq
        obtain rfl : q = p - 1 := by omega
        have hc : c.hom p (p - 1) ≫ L.d (p - 1) p + L.d p (p + 1) ≫ c.hom (p + 1) p =
            𝟙 (L.X p) := by
          have h := c.comm p
          rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
            prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p by simp), zero_f, add_zero,
                id_f] at h
          rw [h, add_comm]
        rw [Cochain.add_v, Cochain.add_v, δ_v (-2) (-1) (by norm_num) _ p (p - 1) (by omega)
          (p - 2) (p + 1) (by omega) (by omega)]
        simp only [Cochain.comp_v _ _ (show (-1 : ℤ) + -1 = -2 by norm_num) p (p - 1) (p - 2)
            (by omega) (by omega),
          Cochain.comp_v _ _ (show (-1 : ℤ) + -1 = -2 by norm_num) (p + 1) p (p - 1)
            (by omega) (by omega),
          Cochain.neg_v, Cochain.comp_zero_cochain_v, Cochain.ofHomotopy, Cochain.mk_v,
          Cochain.ofHom_v, Cochain.zero_v, Cochain.comp_zero, id_f, comp_f, Category.comp_id,
          Category.assoc,
          mappingCone.inl_v_desc_f_assoc, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul,
          one_smul, mappingCone.inl_v_d φ (p - 1) (p - 2) p (by omega) (by omega),
          Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_sub, add_zero, neg_neg]
        have h := hc =≫ (mappingCone.inl φ).v p (p - 1) hpq
        simp only [Category.id_comp, Category.assoc, Preadditive.add_comp] at h
        conv_lhs => rw [← h]
        abel)
      (by simp)).symm
  homotopyInvHomId := Homotopy.ofEq (by simp)

/-- **Collapse onto the target**: the cone is homotopy equivalent to the collapsed target when the
collapsed source is contractible. -/
def ColumnData.homotopyEquiv {KA KB L W : CochainComplex V ℤ} {M : KA ⟶ KB}
    (D : ColumnData M L W) (c : Homotopy (𝟙 L) 0) : HomotopyEquiv (mappingCone M) W :=
  D.lowEquiv.trans (coneEquivOfContractible D.low c)

end FoamCat

end
