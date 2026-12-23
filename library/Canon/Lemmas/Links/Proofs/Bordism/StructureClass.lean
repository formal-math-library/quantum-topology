import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields
import Canon.Published.Bordism.StructuredPlane

/-!
# Classes of tangential structures

A tangential structure on a plane of the ambient space of bordisms is a class of pairs of a frame of
the plane and a point of a space `P`. For `Canon.Bordism.structureClassType` the orthogonal group
acts on `P`, for `Published.Bordism.structuredPlanes` the general linear group does. A space `P` of
the first kind gives the space `GL(n) ×_{O(n)} P` of the second kind, and the structures for these
two spaces are the same.

## Main definitions

* `Published.Links.StructureClass.Induced`: the space `GL(n) ×_{O(n)} P`.
* `Published.Links.StructureClass.toClass`: the translation of the structures.

## Main results

* `Published.Links.StructureClass.isAdmissible_structureClassType_iff`: the structures on each plane
  agree.
* `Published.Links.StructureClass.isEmbedding_toClass`: the topologies agree.
* `Published.Links.StructureClass.map_toClass`: linear maps move the structures in the same way.
-/

open Matrix Set Topology
open Canon (frameSMul)
open Canon.Bordism (Ambient structureClassType structureClassSetoid)
open Published.Bordism

noncomputable section

namespace Published.Links.StructureClass

variable {n : ℕ}

/-- An orthogonal matrix as an invertible matrix. -/
def toGL : orthogonalGroup (Fin n) ℝ →* GL (Fin n) ℝ :=
  Unitary.toUnits

/-- Both actions of an orthogonal matrix on frames are the same. -/
theorem val_toGL_smul {W : Type*} [AddCommGroup W] [Module ℝ W] (h : orthogonalGroup (Fin n) ℝ)
    (b : PlaneFrame n W) : (toGL h • b).1 = frameSMul h b.1 := by
  funext j
  change ∑ i, ((toGL h)⁻¹).1 i j • b.1 i = ∑ i, h.1 j i • b.1 i
  rfl

variable (P : Type) [MulAction (orthogonalGroup (Fin n) ℝ) P]

variable (n) in
/-- The identification of the pairs `(g h⁻¹, h p)` and `(g, p)` for all orthogonal matrices `h`. -/
def inducedSetoid : Setoid (GL (Fin n) ℝ × P) where
  r x y := ∃ h : orthogonalGroup (Fin n) ℝ, x.1 * (toGL h)⁻¹ = y.1 ∧ h • x.2 = y.2
  iseqv :=
    { refl := fun x => ⟨1, by simp, one_smul _ _⟩
      symm := fun {x y} ⟨h, h₁, h₂⟩ => ⟨h⁻¹, by simp [← h₁], by simp [← h₂]⟩
      trans := fun {x y z} ⟨h, h₁, h₂⟩ ⟨k, k₁, k₂⟩ =>
        ⟨k * h, by simp [← k₁, ← h₁, mul_assoc], by rw [mul_smul, h₂, k₂]⟩ }

variable (n) in
/-- The space `GL(n) ×_{O(n)} P` with an action of `GL(n)` that a space `P` with an action of the
orthogonal group `O(n)` gives. -/
def Induced : Type :=
  Quotient (inducedSetoid n P)

namespace Induced

variable {P}

/-- The class of a matrix and a point. -/
def mk (g : GL (Fin n) ℝ) (p : P) : Induced n P :=
  Quotient.mk (inducedSetoid n P) (g, p)

instance : MulAction (GL (Fin n) ℝ) (Induced n P) where
  smul g := Quotient.map (fun x => (g * x.1, x.2)) fun _ _ ⟨h, h₁, h₂⟩ =>
    ⟨h, by rw [← h₁, mul_assoc], h₂⟩
  one_smul := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk _) (Prod.ext (one_mul _) rfl)
  mul_smul g h := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk _) (Prod.ext (mul_assoc _ _ _) rfl)

variable [TopologicalSpace P]

instance : TopologicalSpace (Induced n P) :=
  instTopologicalSpaceQuotient

/-- The quotient onto the induced space is open. -/
theorem isOpenQuotientMap_mk [ContinuousConstSMul (orthogonalGroup (Fin n) ℝ) P] :
    IsOpenQuotientMap (Quotient.mk (inducedSetoid n P)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => isOpen_coinduced.2 ?_⟩
  change IsOpen (Quotient.mk (inducedSetoid n P) ⁻¹' _)
  have h : Quotient.mk (inducedSetoid n P) ⁻¹' (Quotient.mk (inducedSetoid n P) '' U) =
      ⋃ h : orthogonalGroup (Fin n) ℝ, (fun x => (x.1 * (toGL h)⁻¹, h • x.2)) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    refine ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨g, hg⟩ =>
      ⟨_, hg, (Quotient.sound (s := inducedSetoid n P) ⟨g, rfl, rfl⟩).symm⟩⟩
    obtain ⟨g, h₁, h₂⟩ := Quotient.exact h.symm
    exact ⟨g, by rwa [h₁, h₂]⟩
  rw [h]
  exact isOpen_iUnion fun h => hU.preimage (by fun_prop)

end Induced

variable {P}

/-- The class, under the orthogonal group, of a frame `b` and the point `[g, p]` of the induced
space: that of the point `p` of `P` and the frame `b g`. -/
def classOf (b : PlaneFrame n (Ambient n)) :
    Induced n P → Quotient (structureClassSetoid (n := n) P) :=
  Quotient.lift (fun y => Quotient.mk _ (y.2, (y.1⁻¹ • b).1)) <| by
    rintro x y ⟨h, h₁, h₂⟩
    refine Quotient.sound ⟨h, h₂, ?_⟩
    rw [← val_toGL_smul, ← h₁, smul_smul]
    simp

variable [TopologicalSpace P]

/-- Every structured plane has a frame that goes with the unit matrix. -/
theorem exists_eq_mk {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (x : structuredPlanes n (Induced n P) W) :
    ∃ (b : PlaneFrame n W) (p : P), structuredPlanes.mk b (Induced.mk 1 p) = x := by
  induction x using Quotient.inductionOn with | _ x =>
  obtain ⟨b, y⟩ := x
  induction y using Quotient.inductionOn with | _ y =>
  obtain ⟨g, p⟩ := y
  refine ⟨g⁻¹ • b, p, (Quotient.sound (s := MulAction.orbitRel (GL (Fin n) ℝ) _)
    ⟨g, Prod.ext (smul_inv_smul g b) ?_⟩).symm⟩
  exact congrArg (fun h => Induced.mk h p) (mul_one g)

variable [ContinuousConstSMul (orthogonalGroup (Fin n) ℝ) P]

/-- The value of `Canon.Bordism.structureClassType n P` that belongs to a plane with a structure of
type `GL(n) ×_{O(n)} P`. -/
def toClass : structuredPlanes n (Induced n P) (Ambient n) → (structureClassType n P).Value :=
  Quotient.lift (fun x => classOf x.1 x.2) <| by
    rintro _ ⟨b, y⟩ ⟨g, rfl⟩
    induction y using Quotient.inductionOn with | _ y =>
    refine congrArg (Quotient.mk (structureClassSetoid P)) (Prod.ext rfl ?_)
    change ((g * y.1)⁻¹ • g • b).1 = (y.1⁻¹ • b).1
    rw [smul_smul, _root_.mul_inv_rev, inv_mul_cancel_right]

/-- The value that belongs to the class of a frame and a point of `P`. -/
theorem toClass_mk (b : PlaneFrame n (Ambient n)) (p : P) :
    toClass (structuredPlanes.mk b (Induced.mk 1 p)) =
      Quotient.mk (structureClassSetoid P) (p, b.1) :=
  congrArg (fun c : PlaneFrame n (Ambient n) => Quotient.mk (structureClassSetoid P) (p, c.1))
    (by rw [inv_one, one_smul])

/-- Different structured planes have different values. -/
theorem toClass_injective : Function.Injective (toClass (n := n) (P := P)) := by
  intro x y h
  obtain ⟨b, p, rfl⟩ := exists_eq_mk x
  obtain ⟨c, q, rfl⟩ := exists_eq_mk y
  rw [toClass_mk, toClass_mk] at h
  obtain ⟨g, h₁, h₂⟩ := Quotient.exact h.symm
  refine Quotient.sound ⟨toGL g, Prod.ext (Subtype.ext ((val_toGL_smul g c).trans h₂)) ?_⟩
  exact Quotient.sound (s := inducedSetoid n P) ⟨g, by simp, h₁⟩

/-- The space of structured planes is a subspace of the space of values. -/
theorem isEmbedding_toClass : IsEmbedding (toClass (n := n) (P := P)) := by
  have hc : Continuous (toClass (n := n) (P := P)) := by
    refine Continuous.quotient_lift ?_ _
    refine (IsOpenQuotientMap.id.prodMap Induced.isOpenQuotientMap_mk).continuous_comp_iff.1 ?_
    refine continuous_quotient_mk'.comp ((continuous_snd.comp continuous_snd).prodMk
      (continuous_pi fun j => ?_))
    change Continuous fun x : PlaneFrame n (Ambient n) × GL (Fin n) ℝ × P =>
      ∑ i, ((x.2.1⁻¹)⁻¹).1 i j • x.1.1 i
    simp only [inv_inv]
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((Units.continuous_val.comp (continuous_fst.comp continuous_snd)).matrix_elem i j).smul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  refine ⟨⟨le_antisymm hc.le_induced fun U hU => ?_⟩, toClass_injective⟩
  have hj : IsInducing fun x : PlaneFrame n (Ambient n) × P => (x.2, x.1.1) :=
    (Homeomorph.prodComm _ _).isInducing.comp (IsInducing.subtypeVal.prodMap .id)
  have hΦ : Continuous fun x : PlaneFrame n (Ambient n) × P =>
      (structuredPlanes.mk x.1 (Induced.mk 1 x.2) : structuredPlanes n (Induced n P) _) :=
    continuous_quotient_mk'.comp (continuous_fst.prodMk
      (continuous_quotient_mk'.comp (continuous_const.prodMk continuous_snd)))
  obtain ⟨O, hO, hOU⟩ := hj.isOpen_iff.1 (hU.preimage hΦ)
  refine ⟨_, Canon.Bordism.isOpenQuotientMap_class.isOpenMap O hO, ?_⟩
  ext x
  obtain ⟨b, p, rfl⟩ := exists_eq_mk x
  constructor
  · rintro ⟨⟨q, v⟩, hv, h⟩
    obtain ⟨g, -, rfl⟩ := Quotient.exact ((toClass_mk b p).symm.trans h.symm)
    have h₁ : (toGL g • b, q) ∈ (fun x : PlaneFrame n (Ambient n) × P => (x.2, x.1.1)) ⁻¹' O := by
      rwa [mem_preimage, val_toGL_smul]
    rw [hOU] at h₁
    rw [← val_toGL_smul, ← toClass_mk] at h
    exact toClass_injective h ▸ h₁
  · intro h
    have h₁ : (b, p) ∈ (fun x : PlaneFrame n (Ambient n) × P => (x.2, x.1.1)) ⁻¹' O := hOU ▸ h
    exact ⟨(p, b.1), h₁, (toClass_mk b p).symm⟩

/-- **`Canon.Bordism.structureClassType` agrees with `Published.Bordism.structuredPlanes`.** Let `P`
be a space with an action of the orthogonal group. The values of
`Canon.Bordism.structureClassType n P` that are admissible for a subspace `W` are those that belong
to the elements of `Published.Bordism.structuredPlanes`, for the space `GL(n) ×_{O(n)} P`, with the
plane `W`. -/
theorem isAdmissible_structureClassType_iff {W : Submodule ℝ (Ambient n)}
    {c : (structureClassType n P).Value} :
    (structureClassType n P).IsAdmissible W c ↔
      ∃ x, structuredPlanes.plane x = W ∧ toClass x = c := by
  constructor
  · intro h
    induction c using Quotient.inductionOn with | _ x =>
    obtain ⟨h₁, h₂⟩ := h x.1 x.2 rfl
    exact ⟨structuredPlanes.mk ⟨x.2, h₁⟩ (Induced.mk 1 x.1), h₂, toClass_mk _ _⟩
  · rintro ⟨x, rfl, rfl⟩ q v h
    obtain ⟨b, p, rfl⟩ := exists_eq_mk x
    rw [toClass_mk] at h
    obtain ⟨g, -, rfl⟩ := Quotient.exact h
    rw [← val_toGL_smul]
    exact ⟨(toGL g • b).2, b.span_smul _⟩

/-- A linear map of the ambient space that is injective on a subspace `V` moves the planes in `V`
with their structures in the same way in both descriptions. -/
theorem map_toClass {V : Submodule ℝ (Ambient n)} (x : structuredPlanes n (Induced n P) V)
    {L : Ambient n →ₗ[ℝ] Ambient n} (hL : Function.Injective (L.domRestrict V)) :
    (structureClassType n P).map L
        (toClass (structuredPlanes.map V.subtype V.injective_subtype x)) =
      toClass (structuredPlanes.map (L.domRestrict V) hL x) := by
  obtain ⟨b, p, rfl⟩ := exists_eq_mk x
  exact (congrArg _ (toClass_mk (b.map V.subtype V.injective_subtype) p)).trans
    (toClass_mk (b.map (L.domRestrict V) hL) p).symm

end Published.Links.StructureClass
