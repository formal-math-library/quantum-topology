import Canon.Lemmas.FreeFermion.RangeBundle
import Canon.Lemmas.FreeFermion.Relative
import Canon.Lemmas.KTheory.RealBundleClasses

/-!
# Complex bundles and phases of class A

Over a compact Hausdorff space the phases without symmetry form the group `K` of the space,
naturally in the space.

## Main definitions

* `FreeFermion.ComplexPhases.phasesEquiv`: phases of class A are `K`.

## Main results

* `FreeFermion.ComplexPhases.phasesEquiv_map`: naturality.
-/

namespace FreeFermion.ComplexPhases

open Matrix Bundle Topology KTheory
open Algebra (GrothendieckAddGroup)

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {n m : Type} [Fintype n]
  [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Without symmetry nothing acts. -/
abbrev act (X : Type) [TopologicalSpace X] : noSymm.ι → C(X, X) :=
  momAct noSymm (ContinuousMap.id X)

/-- The sign condition is empty. -/
theorem c_eq_one (i : noSymm.ι) : noSymm.c i = 1 := rfl

/-- The only representation. -/
def emptyRep (n : Type) [Fintype n] [DecidableEq n] : Rep noSymm n where
  U i := i.elim
  unitary i := i.elim
  sq_mul i := i.elim
  comm i := i.elim

/-- All representations agree. -/
theorem rep_eq (R S : Rep noSymm n) : R = S :=
  Rep.ext (funext fun i => i.elim)

/-- The empty action on a bundle. -/
def bundleAct (ξ : ComplexVectorBundle X) (i : noSymm.ι) (x : X) (_ : ξ.E x) :
    ξ.E (act X i x) :=
  i.elim

/-- An empty action is surjective. -/
theorem bundleAct_surjective (ξ : ComplexVectorBundle X) (i : noSymm.ι) (x : X) :
    Function.Surjective (bundleAct ξ i x) :=
  i.elim

/-- Every embedding is equivariant. -/
theorem isEquivariant {ξ : ComplexVectorBundle X} (e : Embedding ξ n) :
    e.IsEquivariant (τ := act X) (emptyRep n) (bundleAct ξ) :=
  fun i => i.elim

variable {R : Rep noSymm n} {S : Rep noSymm m} {P : X → Matrix n n ℂ} {Q : X → Matrix m m ℂ}

/-- Isomorphic fields have isomorphic bundles. -/
theorem rangeBundle_iso (h : ProjField R (act X) P) (h' : ProjField S (act X) Q)
    {a : X → Matrix m n ℂ} {b : X → Matrix n m ℂ} (hi : ProjField.Iso R S (act X) P Q a b) :
    (rangeBundle P h.continuous h.idem).Isomorphic (rangeBundle Q h'.continuous h'.idem) := by
  have hd := (rangeBundle_isInducing (hc := h.continuous) (hP := h.idem))
  have hd' := (rangeBundle_isInducing (hc := h'.continuous) (hP := h'.idem))
  refine ⟨fun x => rangeEquiv (hc := h.continuous) (hP := h.idem) (hc' := h'.continuous)
    (hQ := h'.idem) (hi.range x).1 (hi.range_inv x).1 (hi.left x) (hi.right x),
    hd'.continuous_iff.2 ?_, hd.continuous_iff.2 ?_⟩
  · exact (continuous_fst.comp hd.continuous).prodMk
      ((hi.continuous.comp (continuous_fst.comp hd.continuous)).matrix_mulVec
        (continuous_snd.comp hd.continuous))
  · exact (continuous_fst.comp hd'.continuous).prodMk
      ((hi.continuous_inv.comp (continuous_fst.comp hd'.continuous)).matrix_mulVec
        (continuous_snd.comp hd'.continuous))

/-- The bundle of a sum of fields is the sum of the bundles. -/
theorem rangeBundle_sum (h : ProjField R (act X) P) (h' : ProjField S (act X) Q) :
    Vect.mk (rangeBundle _ (h.sum h').continuous (h.sum h').idem) =
      Vect.mk (rangeBundle P h.continuous h.idem) +
        Vect.mk (rangeBundle Q h'.continuous h'.idem) :=
  Quotient.sound
    ⟨fun x => rangeSumEquiv x, continuous_rangeSumEquiv.1, continuous_rangeSumEquiv.2⟩

variable (X) in
/-- The class in `K` of the bundle of a field. -/
noncomputable def invariant : FieldInvariant noSymm (act X) (ComplexKTheory X) where
  val {n _ _ R P} h := GrothendieckAddGroup.of (Vect.mk (rangeBundle P h.continuous h.idem))
  iso h h' _ _ hi := congrArg _ (Quotient.sound (rangeBundle_iso h h' hi))
  sum h h' := by rw [rangeBundle_sum h h', map_add]

omit [TopologicalSpace W] in
/-- Equal fields have the same phase. -/
theorem cls_data_congr {R S : Rep noSymm n} {P Q : X → Matrix n n ℂ}
    (h : ProjField R (act X) P) (h' : ProjField S (act X) Q) (e : ∀ x, P x = Q x) :
    Phases.cls (h.data c_eq_one) = Phases.cls (h'.data c_eq_one) := by
  obtain rfl : P = Q := funext e
  obtain rfl := rep_eq R S
  rfl

variable [CompactSpace X] [T2Space X]

/-- The phase of a bundle, through an embedding. -/
noncomputable def phase (ξ : ComplexVectorBundle X) : Phases noSymm (act X) ∅ :=
  Phases.cls ((Embedding.projField (bundleAct_surjective ξ)
    (isEquivariant (exists_embedding ξ).choose_spec.some)).data c_eq_one)

/-- Any embedding computes the phase. -/
theorem phase_eq (ξ : ComplexVectorBundle X) (e : Embedding ξ n) :
    phase ξ = Phases.cls ((Embedding.projField (bundleAct_surjective ξ)
      (isEquivariant e)).data c_eq_one) :=
  Embedding.cls_data_eq c_eq_one (bundleAct_surjective ξ) (isEquivariant _) (isEquivariant e)

/-- Isomorphic bundles have the same phase. -/
theorem phase_congr (ξ η : ComplexVectorBundle X) (h : ξ.Isomorphic η) :
    phase ξ = phase η := by
  obtain ⟨k, k₁, -⟩ := h
  rw [phase_eq ξ ((exists_embedding η).choose_spec.some.congr k k₁)]
  exact cls_data_congr _ _ (Embedding.proj_congr _ k k₁)

/-- The phase of a class in `Vect`. -/
noncomputable def vectPhase : Vect X →+ Phases noSymm (act X) ∅ :=
  AddMonoidHom.mk' (Quotient.lift phase phase_congr) fun a b =>
    Quotient.inductionOn₂ a b fun ξ η => by
      set e := (exists_embedding ξ).choose_spec.some
      set f := (exists_embedding η).choose_spec.some
      show phase (ξ.whitneySum η) = phase ξ + phase η
      rw [phase_eq ξ e, phase_eq η f, phase_eq _ (e.sum f), ← Phases.cls_sum,
        cls_data_congr _ ((Embedding.projField (bundleAct_surjective ξ) (isEquivariant e)).sum
          (Embedding.projField (bundleAct_surjective η) (isEquivariant f)))
          (Embedding.proj_sum e f)]
      refine congrArg Phases.cls (Data.ext' rfl (fun x => ?_) fun x => ?_)
      · simp [ProjField.data, Data.sum, fromBlocks_smul, ← fromBlocks_one, sub_eq_add_neg,
          fromBlocks_neg, fromBlocks_add]
      · simp [ProjField.data, Data.sum, ← fromBlocks_one, fromBlocks_neg]

variable (X) in
/-- **The phases of class A are `K`.** -/
noncomputable def phasesEquiv : Phases noSymm (act X) ∅ ≃+ ComplexKTheory X :=
  (invariant X).equiv c_eq_one (GrothendieckAddGroup.lift vectPhase)
    (fun {n _ _ R P} h => by
      refine (DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply vectPhase) _).trans ?_
      show phase _ = _
      rw [phase_eq _ (rangeEmbedding P h.continuous h.idem)]
      exact cls_data_congr _ h (rangeEmbedding_proj h.herm))
    fun a => by
      refine (AddSubgroup.closure_le _).2 ?_ (complexKTheory_mem_closure a)
      have key : ∀ ξ : ComplexVectorBundle X, GrothendieckAddGroup.of (Vect.mk ξ) ∈
          AddSubgroup.closure {a | ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k)
            (R : Rep noSymm k) (P : X → Matrix k k ℂ) (h : ProjField R (act X) P),
            (invariant X).val h = a} := fun ξ => by
        set e := (exists_embedding ξ).choose_spec.some
        refine AddSubgroup.subset_closure ⟨_, inferInstance, inferInstance, _, _,
          Embedding.projField (bundleAct_surjective ξ) (isEquivariant e), ?_⟩
        refine congrArg GrothendieckAddGroup.of ?_
        exact Quotient.sound ((ComplexVectorBundle.isoSetoid X).symm
          ⟨fun x => e.rangeEquiv x, e.continuous_rangeEquiv.1,
          e.continuous_rangeEquiv.2⟩)
      rintro _ ⟨ξ, rfl⟩
      exact key ξ

omit [CompactSpace X] [T2Space X] in
/-- Bundles of fields pull back. -/
theorem pullback_rangeBundle (f : C(W, X)) {hc : Continuous P} {hP : ∀ x, P x * P x = P x} :
    (ComplexVectorBundle.pullback f (rangeBundle P hc hP)).Isomorphic
      (rangeBundle (fun w => P (f w)) (hc.comp f.continuous) fun w => hP (f w)) := by
  have hd := RealBundle.pullback_isInducing f (rangeBundle P hc hP)
  have hb := (rangeBundle_isInducing (hc := hc) (hP := hP)).continuous.comp
    (continuous_snd.comp hd.continuous)
  have hd' := rangeBundle_isInducing (P := fun w => P (f w)) (hc := hc.comp f.continuous)
    (hP := fun w => hP (f w))
  refine ⟨fun x => (LinearEquiv.refl ℂ ((rangeBundle P hc hP).E (f x)) :
      (ComplexVectorBundle.pullback f (rangeBundle P hc hP)).E x ≃ₗ[ℂ]
        (rangeBundle (fun w => P (f w)) (hc.comp f.continuous) fun w => hP (f w)).E x),
    hd'.continuous_iff.2 ((continuous_fst.comp hd.continuous).prodMk (continuous_snd.comp hb)),
    hd.continuous_iff.2 ((continuous_fst.comp hd'.continuous).prodMk
      ((rangeBundle_isInducing (hc := hc) (hP := hP)).continuous_iff.2
        ((f.continuous.comp (continuous_fst.comp hd'.continuous)).prodMk
          (continuous_snd.comp hd'.continuous))))⟩

omit [CompactSpace X] [T2Space X] in
/-- A map is a map of the spaces without symmetry. -/
theorem isMap_act (f : C(W, X)) : Data.IsMap (act W) (∅ : Set W) (act X) ∅ f :=
  ⟨fun i => i.elim, fun _ h => h.elim⟩

/-- **Naturality of the comparison with `K`.** -/
theorem phasesEquiv_map [CompactSpace W] [T2Space W] (f : C(W, X))
    (z : Phases noSymm (act X) ∅) :
    complexKPullback f (phasesEquiv X z) = phasesEquiv W (Phases.map f (isMap_act f) z) := by
  refine DFunLike.congr_fun (f := (complexKPullback f).comp ((invariant X).hom c_eq_one))
    (g := ((invariant W).hom c_eq_one).comp (Phases.map f (isMap_act f)))
    (Phases.hom_ext fun {k} d => ?_) z
  have h : ∀ ξ : ComplexVectorBundle X,
      complexKPullback f (GrothendieckAddGroup.of (Vect.mk ξ)) =
        GrothendieckAddGroup.of (Vect.mk (ComplexVectorBundle.pullback f ξ)) := fun ξ =>
    DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply
      (GrothendieckAddGroup.of.comp (Vect.pullback f))) (Vect.mk ξ)
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Phases.map_cls, FieldInvariant.hom_cls,
    FieldInvariant.hom_cls, map_sub]
  exact congrArg₂ (· - ·) ((h _).trans (congrArg _ (Quotient.sound (pullback_rangeBundle f))))
    ((h _).trans (congrArg _ (Quotient.sound (pullback_rangeBundle f))))

end FreeFermion.ComplexPhases
