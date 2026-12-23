import Canon.Lemmas.FurtherNotions.FredholmK.Group
import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Basic
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Even

/-!
# Product bundles as locally trivial bundles

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.toLocal`: a product bundle as a locally trivial one.
* `FurtherNotions.FredholmK.toLocal`: the map to the group of families on locally trivial bundles.
* `FurtherNotions.LocalHilbertBundle.Embedding`: embeddings of a locally trivial bundle in a product.
-/

noncomputable section

open KTheory Topology
open scoped InnerProductSpace

namespace FurtherNotions

variable {τ : EquivariantTwist}

namespace LocalFredholmK

/-- Homotopic families have one class. -/
lemma mk_eq_of_homotopic {P Q : LocalFredholm τ} (h : P.Homotopic Q) : mk P = mk Q :=
  eq_of_sub_eq_zero ((QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.subset_closure (Or.inl (Or.inl ⟨P, Q, h, rfl⟩))))

/-- The class of a direct sum. -/
lemma mk_eq_add {P Q R : LocalFredholm τ} (h : P.IsDirectSum Q R) : mk P = mk Q + mk R := by
  rw [← sub_eq_zero, ← sub_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.subset_closure (Or.inl (Or.inr ⟨P, Q, R, h, rfl⟩)))

/-- A family of involutions has class zero. -/
lemma mk_eq_zero {P : LocalFredholm τ}
    (h : ∀ x, P.operator.toFun x * P.operator.toFun x = 1) : mk P = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨P, h, rfl⟩))

variable {G : Type*} [AddCommGroup G]

/-- The homomorphism of an additive homotopy invariant that vanishes on families of involutions. -/
def lift (f : LocalFredholm τ → G) (h₁ : ∀ P Q, P.Homotopic Q → f P = f Q)
    (h₂ : ∀ P Q R, P.IsDirectSum Q R → f P = f Q + f R)
    (h₃ : ∀ P, (∀ x, P.operator.toFun x * P.operator.toFun x = 1) → f P = 0) :
    LocalFredholmK τ →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) ((AddSubgroup.closure_le _).2 (by
    rintro _ ((⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩) | ⟨P, h, rfl⟩)
    · simp [h₁ P Q h]
    · simp [h₂ P Q R h]
    · simp [h₃ P h]))

lemma lift_mk (f : LocalFredholm τ → G) (h₁ : ∀ P Q, P.Homotopic Q → f P = f Q)
    (h₂ : ∀ P Q R, P.IsDirectSum Q R → f P = f Q + f R)
    (h₃ : ∀ P, (∀ x, P.operator.toFun x * P.operator.toFun x = 1) → f P = 0)
    (P : LocalFredholm τ) : lift f h₁ h₂ h₃ (mk P) = f P :=
  FreeAbelianGroup.lift_apply_of f P

end LocalFredholmK

namespace TwistedHilbertBundle

/-- A product bundle without its topology. -/
def discrete (H : TwistedHilbertBundle τ) : TwistedHilbertBundle τ.discrete where
  fiber := H.fiber
  op e := ⟨H.op e, continuous_of_discreteTopology⟩
  op_mul := H.op_mul
  op_inl := H.op_inl
  op_lift := H.op_lift
  inner_op := H.inner_op
  grading := ⟨H.grading, continuous_of_discreteTopology⟩
  isSelfAdjoint_grading := H.isSelfAdjoint_grading
  grading_grading := H.grading_grading
  op_grading := H.op_grading

/-- The product topology on a total space. -/
abbrev productTopology (X V : Type) [TopologicalSpace X] [TopologicalSpace V] :
    TopologicalSpace (Total X V) :=
  .induced (fun p => (p.proj, p.snd)) inferInstance

lemma continuous_productTopology_iff {X V Z : Type} [TopologicalSpace X] [TopologicalSpace V]
    [TopologicalSpace Z] {f : Z → Total X V} : Continuous[_, productTopology X V] f ↔
      Continuous (fun z => (f z).proj) ∧ Continuous fun z => (f z).snd :=
  continuous_induced_rng.trans continuous_prodMk

/-- A product bundle as a locally trivial one. -/
def toLocal (H : TwistedHilbertBundle τ) : LocalHilbertBundle τ :=
  letI : TopologicalSpace (Total τ.space H.discrete.fiber) := productTopology τ.space H.fiber
  have h := continuous_productTopology_iff.1 (continuous_id (X := Total τ.space H.discrete.fiber))
  { toTwistedHilbertBundle := H.discrete
    exists_chart := fun x => ⟨Set.univ, fun _ => .refl ℂ _, Set.mem_univ x, isOpen_univ,
      fun p _ => nhds_induced _ p⟩
    continuous_op := fun e => continuous_productTopology_iff.2
      ⟨(τ.act _).continuous.comp h.1, ((H.op e).continuous.comp h.1).clm_apply h.2⟩
    continuous_grading := continuous_productTopology_iff.2
      ⟨h.1, (H.grading.continuous.comp h.1).clm_apply h.2⟩ }

variable {H : TwistedHilbertBundle τ}

/-- Maps to the total space of a product bundle. -/
lemma continuous_toLocal_iff {Z : Type} [TopologicalSpace Z] {f : Z → τ.space} {s : Z → H.fiber} :
    (Continuous fun z => (⟨f z, s z⟩ : Total τ.space H.toLocal.fiber)) ↔
      Continuous f ∧ Continuous s :=
  continuous_productTopology_iff

/-- The position and the vector are continuous on the total space of a product bundle. -/
lemma continuous_toLocal_proj :
    (Continuous fun p : Total τ.space H.toLocal.fiber => p.proj) ∧
      Continuous fun p : Total τ.space H.toLocal.fiber => (p.snd : H.fiber) :=
  continuous_toLocal_iff.1 continuous_id

/-- Norm continuous families on a product bundle are continuous. -/
lemma isContinuous_toLocal {T : Type} [TopologicalSpace T]
    {F : T → τ.space → H.fiber →L[ℂ] H.fiber} (hF : Continuous fun p : T × τ.space => F p.1 p.2) :
    H.toLocal.IsContinuous F where
  continuous := by
    have h := continuous_toLocal_proj (H := H)
    have h₁ := h.1.comp (continuous_snd (X := T))
    exact continuous_toLocal_iff.2 ⟨h₁, (hF.comp (continuous_fst.prodMk h₁)).clm_apply
      (h.2.comp continuous_snd)⟩
  continuousAt_sq t x := ⟨Set.univ, fun _ => .refl ℂ _, Set.mem_univ x, ⟨isOpen_univ,
    fun p _ => nhds_induced _ p⟩, ((hF.mul hF).sub continuous_const).continuousAt⟩

/-- A family on a product bundle as one on a locally trivial bundle. -/
def OddFredholm.toLocal (F : H.OddFredholm) : H.toLocal.OddFredholm where
  toFun := ⟨F.toFun, continuous_of_discreteTopology⟩
  isSelfAdjoint := F.isSelfAdjoint
  odd := F.odd
  isCompactOperator := F.isCompactOperator
  op_toFun := F.op_toFun
  isContinuous := isContinuous_toLocal (F.toFun.continuous.comp continuous_snd)

end TwistedHilbertBundle

/-- A family on a product bundle as one on a locally trivial bundle. -/
def TwistedFredholm.toLocal (P : TwistedFredholm τ) : LocalFredholm τ :=
  ⟨P.bundle.toLocal, P.operator.toLocal⟩

open TwistedHilbertBundle

variable (τ) in
/-- The map from the group of families on product bundles to that of families on locally trivial
ones. -/
def FredholmK.toLocal : FredholmK τ →+ LocalFredholmK τ :=
  FredholmK.lift (fun P => LocalFredholmK.mk P.toLocal)
    (fun P Q ⟨H, F, hF, hP, hQ⟩ => LocalFredholmK.mk_eq_of_homotopic
      ⟨H.toLocal, fun t => (F t).toLocal, isContinuous_toLocal hF, by rw [hP]; rfl,
        by rw [hQ]; rfl⟩)
    (fun P Q R ⟨f, h₁, h₂, h₃, h₄⟩ => by
      have h := continuous_toLocal_proj (H := P.bundle)
      have h₅ := (f.continuous.comp h.1).clm_apply h.2
      exact LocalFredholmK.mk_eq_add ⟨f, h₁,
        continuous_toLocal_iff.2 ⟨h.1, (WithLp.fstL 2 ℂ _ _).continuous.comp h₅⟩,
        continuous_toLocal_iff.2 ⟨h.1, (WithLp.sndL 2 ℂ _ _).continuous.comp h₅⟩, h₂, h₃, h₄⟩)
    fun _ h => LocalFredholmK.mk_eq_zero h

lemma FredholmK.toLocal_mk (P : TwistedFredholm τ) :
    toLocal τ (mk P) = LocalFredholmK.mk P.toLocal :=
  lift_mk _ _ _ _ P

/-- An equivariant even isometric embedding of a locally trivial bundle in a product bundle. -/
structure LocalHilbertBundle.Embedding (E : LocalHilbertBundle τ) (H : TwistedHilbertBundle τ) where
  /-- The maps. -/
  toFun : τ.space → E.fiber →L[ℂ] H.fiber
  isEven : E.toTwistedHilbertBundle.IsEven H.discrete ⟨toFun, continuous_of_discreteTopology⟩
  norm_map : ∀ x v, ‖toFun x v‖ = ‖v‖
  continuous : Continuous fun p : Total τ.space E.fiber => toFun p.proj p.snd

end FurtherNotions
