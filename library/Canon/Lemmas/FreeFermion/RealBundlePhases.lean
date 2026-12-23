import Canon.Lemmas.FreeFermion.RangeBundle
import Canon.Lemmas.FreeFermion.Relative
import Canon.Lemmas.KTheory.RealBundleClasses

/-!
# Real bundles and phases of class AI

Over a compact Hausdorff Real space the phases of one antiunitary symmetry of square one covering
the involution form the group `KR` of the space, naturally in the space.

## Main definitions

* `FreeFermion.RealPhases.fieldBundle`: the Real bundle of a symmetric field of projections.
* `FreeFermion.RealPhases.phasesEquiv`: phases of class AI are `KR`.

## Main results

* `FreeFermion.RealPhases.phasesEquiv_map`: naturality.
-/

namespace FreeFermion.RealPhases

open Matrix Bundle Topology KTheory

variable {X W : RealSpace} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The action of the symmetry of class AI on a Real space. -/
abbrev act (X : RealSpace) : (timeSymm 1).ι → C(X.carrier, X.carrier) :=
  momAct (timeSymm 1) X.conj

/-- The sign of the Hamiltonian in class AI. -/
theorem c_eq_one (i : (timeSymm 1).ι) : (timeSymm 1).c i = 1 := rfl

/-- The symmetry applied twice to a vector gives it back. -/
theorem mulVec_star_mulVec_star (R : Rep (timeSymm 1) n) (v : n → ℂ) :
    R.U () *ᵥ star (R.U () *ᵥ star v) = v := by
  have h : R.U () * cj true (R.U ()) = 1 := by simpa using R.sq_mul ()
  have e : star (R.U () *ᵥ star v) = cj true (R.U ()) *ᵥ v := by
    simpa [cjVec] using (cj_mulVec true (R.U ()) (star v)).symm
  rw [e, mulVec_mulVec, h, one_mulVec]

section FieldBundle

variable {R : Rep (timeSymm 1) n} {S : Rep (timeSymm 1) m} {P : X.carrier → Matrix n n ℂ}
  {Q : X.carrier → Matrix m m ℂ}

/-- The symmetry maps fixed vectors to fixed vectors. -/
theorem fixed_conj (h : ProjField R (act X) P) {x : X.carrier} {v : n → ℂ} (hv : P x *ᵥ v = v) :
    P (X.conj x) *ᵥ (R.U () *ᵥ star v) = R.U () *ᵥ star v := by
  have he : R.U () * cj true (P x) = P (X.conj x) * R.U () := h.equiv () x
  have hs : cj true (P x) *ᵥ star v = star v := by
    simpa [cjVec, hv] using cj_mulVec true (P x) v
  rw [mulVec_mulVec, ← he, ← mulVec_mulVec, hs]

/-- The Real bundle of the ranges of a symmetric field of projections. -/
noncomputable def fieldBundle (h : ProjField R (act X) P) : RealBundle X where
  bundle := rangeBundle P h.continuous h.idem
  conjMap {x y} e :=
    { toFun := fun v => ⟨R.U () *ᵥ star v.1, (mem_range_mulVecLin_iff (h.idem y)).2
        (by rw [e]; exact fixed_conj h (rangeBundle_fixed v))⟩
      map_add' := fun v w => Subtype.ext (by
        show R.U () *ᵥ star (v.1 + w.1) = R.U () *ᵥ star v.1 + R.U () *ᵥ star w.1
        rw [star_add, mulVec_add])
      map_smul' := fun c v => Subtype.ext (by
        show R.U () *ᵥ star (c • v.1) = (starRingEnd ℂ) c • (R.U () *ᵥ star v.1)
        rw [star_smul, mulVec_smul]
        rfl) }
  conjMap_conjMap _ _ v := Subtype.ext (mulVec_star_mulVec_star R v.1)
  continuous_conjMap := by
    have hd := (rangeBundle_isInducing (hc := h.continuous) (hP := h.idem)).continuous
    exact rangeBundle_isInducing.continuous_iff.2
      ((X.conj.continuous.comp (continuous_fst.comp hd)).prodMk
        (continuous_const.matrix_mulVec (continuous_snd.comp hd).star))

/-- Isomorphic fields have isomorphic bundles. -/
theorem fieldBundle_iso (h : ProjField R (act X) P) (h' : ProjField S (act X) Q)
    {a : X.carrier → Matrix m n ℂ} {b : X.carrier → Matrix n m ℂ}
    (hi : ProjField.Iso R S (act X) P Q a b) :
    (fieldBundle h).Isomorphic (fieldBundle h') := by
  have hd := (rangeBundle_isInducing (hc := h.continuous) (hP := h.idem)).continuous
  have hd' := (rangeBundle_isInducing (hc := h'.continuous) (hP := h'.idem)).continuous
  refine ⟨fun x => rangeEquiv (hc := h.continuous) (hP := h.idem) (hc' := h'.continuous)
    (hQ := h'.idem) (hi.range x).1 (hi.range_inv x).1 (hi.left x) (hi.right x), ?_, ?_,
    fun {x y} e v => Subtype.ext ?_⟩
  · exact (rangeBundle_isInducing (hc := h'.continuous) (hP := h'.idem)).continuous_iff.2
      ((continuous_fst.comp hd).prodMk
      ((hi.continuous.comp (continuous_fst.comp hd)).matrix_mulVec (continuous_snd.comp hd)))
  · exact (rangeBundle_isInducing (hc := h.continuous) (hP := h.idem)).continuous_iff.2
      ((continuous_fst.comp hd').prodMk
      ((hi.continuous_inv.comp (continuous_fst.comp hd')).matrix_mulVec
        (continuous_snd.comp hd')))
  · show a y *ᵥ (R.U () *ᵥ star v.1) = S.U () *ᵥ star (a x *ᵥ v.1)
    have he : S.U () * cj true (a x) = a (X.conj x) * R.U () := hi.equiv () x
    have hs : star (a x *ᵥ v.1) = cj true (a x) *ᵥ star v.1 := by
      simpa [cjVec] using (cj_mulVec true (a x) v.1).symm
    rw [hs, mulVec_mulVec, mulVec_mulVec, he, e]

/-- The bundle of a sum of fields is the sum of the bundles. -/
theorem fieldBundle_sum (h : ProjField R (act X) P) (h' : ProjField S (act X) Q) :
    (fieldBundle (h.sum h')).Isomorphic ((fieldBundle h).whitneySum (fieldBundle h')) := by
  refine ⟨fun x => rangeSumEquiv (hc := h.continuous) (hP := h.idem) (hc' := h'.continuous)
      (hQ := h'.idem) (hc'' := (h.sum h').continuous) (hPQ := (h.sum h').idem) x,
    continuous_rangeSumEquiv.1, continuous_rangeSumEquiv.2,
    fun {x y} e v => Prod.ext (Subtype.ext (funext fun i => ?_))
      (Subtype.ext (funext fun i => ?_))⟩
  · show ((R.sum S).U () *ᵥ star v.1) (Sum.inl i) = (R.U () *ᵥ star (v.1 ∘ Sum.inl)) i
    simp [Rep.sum, fromBlocks_mulVec, Function.comp_def, Pi.star_def]
  · show ((R.sum S).U () *ᵥ star v.1) (Sum.inr i) = (S.U () *ᵥ star (v.1 ∘ Sum.inr)) i
    simp [Rep.sum, fromBlocks_mulVec, Function.comp_def, Pi.star_def]

end FieldBundle

/-- The action of the symmetry on a Real bundle. -/
def bundleAct (ξ : RealBundle X) (i : (timeSymm 1).ι) (x : X.carrier) (v : ξ.bundle.E x) :
    ξ.bundle.E (act X i x) :=
  ξ.conjMap (x := x) (y := act X i x) rfl v

/-- The action on a Real bundle is surjective. -/
theorem bundleAct_surjective (ξ : RealBundle X) (i : (timeSymm 1).ι) (x : X.carrier) :
    Function.Surjective (bundleAct ξ i x) := fun w =>
  ⟨ξ.conjMap (X.conj_conj x).symm w, ξ.conjMap_conjMap (X.conj_conj x).symm rfl w⟩

/-- The exchange of two copies of a space. -/
noncomputable def swapRep (n : Type) [Fintype n] [DecidableEq n] : Rep (timeSymm 1) (n ⊕ n) where
  U _ := fromBlocks 0 1 1 0
  unitary _ := by simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  sq_mul _ := by simp [cj_fromBlocks, fromBlocks_multiply]
  comm _ _ := by simp [cj_fromBlocks, fromBlocks_multiply]

/-- An embedding and its conjugate. -/
noncomputable def realEmbedding (ξ : RealBundle X) (e : Embedding ξ.bundle n) :
    Embedding ξ.bundle (n ⊕ n) where
  map x :=
    { toFun := fun v => Sum.elim (e.map x v) (star (e.map (X.conj x) (ξ.conjMap rfl v)))
      map_add' := fun v w => by
        ext (i | i) <;> simp
      map_smul' := fun c v => by
        ext (i | i) <;> simp }
  inj x v w h := e.inj x (funext fun i => congrFun h (Sum.inl i))
  continuous := continuous_pi fun i => by
    rcases i with i | i
    · exact (continuous_apply i).comp e.continuous
    · exact ((continuous_apply i).comp (e.continuous.comp ξ.continuous_conjMap)).star

/-- The doubled embedding is equivariant. -/
theorem isEquivariant_realEmbedding (ξ : RealBundle X) (e : Embedding ξ.bundle n) :
    (realEmbedding ξ e).IsEquivariant (τ := act X) (swapRep n) (bundleAct ξ) := by
  intro i x v
  have key : ∀ {y z : X.carrier} (hy : y = X.conj x) (hz : z = X.conj y),
      e.map z (ξ.conjMap hz (ξ.conjMap hy v)) = e.map x v := fun {y z} hy hz => by
    obtain rfl : z = x := by rw [hz, hy, X.conj_conj]
    rw [ξ.conjMap_conjMap]
  show Sum.elim (e.map (act X i x) (bundleAct ξ i x v))
      (star (e.map (X.conj (act X i x)) (ξ.conjMap rfl (bundleAct ξ i x v)))) =
    fromBlocks 0 1 1 0 *ᵥ star (Sum.elim (e.map x v) (star (e.map (X.conj x) (ξ.conjMap rfl v))))
  rw [show e.map (X.conj (act X i x)) (ξ.conjMap rfl (bundleAct ξ i x v)) = e.map x v from
    key rfl rfl]
  ext (j | j)
  · simp [fromBlocks_mulVec, Function.comp_def, bundleAct]
    rfl
  · simp [fromBlocks_mulVec, Function.comp_def]

variable [CompactSpace X.carrier] [T2Space X.carrier]

/-- The phase of a Real bundle, through an equivariant embedding. -/
noncomputable def phase (ξ : RealBundle X) : Phases (timeSymm 1) (act X) ∅ :=
  Phases.cls ((Embedding.projField (bundleAct_surjective ξ)
    (isEquivariant_realEmbedding ξ (exists_embedding ξ.bundle).choose_spec.some)).data c_eq_one)

/-- Any equivariant embedding computes the phase. -/
theorem phase_eq (ξ : RealBundle X) {e : Embedding ξ.bundle n} {R : Rep (timeSymm 1) n}
    (he : e.IsEquivariant R (bundleAct ξ)) :
    phase ξ = Phases.cls ((Embedding.projField (bundleAct_surjective ξ) he).data c_eq_one) :=
  Embedding.cls_data_eq c_eq_one (bundleAct_surjective ξ) (isEquivariant_realEmbedding ξ _) he

omit [CompactSpace X.carrier] [T2Space X.carrier] in
/-- Equal fields have the same phase. -/
theorem cls_data_congr {R : Rep (timeSymm 1) n} {P Q : X.carrier → Matrix n n ℂ}
    (h : ProjField R (act X) P) (h' : ProjField R (act X) Q) (e : ∀ x, P x = Q x) :
    Phases.cls (h.data c_eq_one) = Phases.cls (h'.data c_eq_one) := by
  obtain rfl : P = Q := funext e
  rfl

/-- The phase is additive. -/
theorem phase_add (ζ ξ η : RealBundle X) (h : ζ.Isomorphic (ξ.whitneySum η)) :
    phase ζ = phase ξ + phase η := by
  obtain ⟨k, k₁, k₂, k₃⟩ := h
  have hξ := isEquivariant_realEmbedding ξ (exists_embedding ξ.bundle).choose_spec.some
  have hη := isEquivariant_realEmbedding η (exists_embedding η.bundle).choose_spec.some
  set e := (realEmbedding ξ (exists_embedding ξ.bundle).choose_spec.some).sum
    (realEmbedding η (exists_embedding η.bundle).choose_spec.some) with he
  have hs : (e.congr k k₁).IsEquivariant (τ := act X) ((swapRep _).sum (swapRep _))
      (bundleAct ζ) := fun i x v => by
    refine (congrArg (e.map (act X i x)) (k₃ (x := x) (y := act X i x) rfl v)).trans ?_
    ext (j | j)
    · refine (congrFun (hξ i x (k x v).1) j).trans ?_
      simp [Rep.sum, fromBlocks_mulVec, cjVec, Function.comp_def, he, Embedding.sum,
        Embedding.congr]
      rfl
    · refine (congrFun (hη i x (k x v).2) j).trans ?_
      simp [Rep.sum, fromBlocks_mulVec, cjVec, Function.comp_def, he, Embedding.sum,
        Embedding.congr]
      rfl
  rw [phase_eq ξ hξ, phase_eq η hη, phase_eq ζ hs, ← Phases.cls_sum,
    cls_data_congr _ ((Embedding.projField (bundleAct_surjective ξ) hξ).sum
      (Embedding.projField (bundleAct_surjective η) hη))
      fun x => (Embedding.proj_congr e k k₁ x).trans (Embedding.proj_sum _ _ x)]
  refine congrArg Phases.cls (Data.ext' rfl (fun x => ?_) fun x => ?_)
  · simp [ProjField.data, Data.sum, fromBlocks_smul, ← fromBlocks_one, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_add]
  · simp [ProjField.data, Data.sum, ← fromBlocks_one, fromBlocks_neg]

/-- The phase of a class in `KR`. -/
noncomputable def phaseHom : KR X →+ Phases (timeSymm 1) (act X) ∅ :=
  KR.liftHom phase phase_add

variable (X) in
/-- The class in `KR` of the bundle of a field. -/
noncomputable def invariant : FieldInvariant (timeSymm 1) (act X) (KR X) where
  val h := KR.of (fieldBundle h)
  iso h h' _ _ hi := KR.of_congr (fieldBundle_iso h h' hi)
  sum h h' := KR.of_add (fieldBundle_sum h h')

/-- The phase of the bundle of a field is that of the field. -/
theorem phase_fieldBundle {R : Rep (timeSymm 1) n} {P : X.carrier → Matrix n n ℂ}
    (h : ProjField R (act X) P) : phase (fieldBundle h) = Phases.cls (h.data c_eq_one) := by
  have he : (rangeEmbedding P h.continuous h.idem).IsEquivariant R
      (bundleAct (fieldBundle h)) := fun _ _ _ => rfl
  rw [phase_eq (fieldBundle h) (e := rangeEmbedding P h.continuous h.idem) he]
  exact cls_data_congr _ h (rangeEmbedding_proj h.herm)

variable (X) in
/-- **The phases of class AI are `KR`.** -/
noncomputable def phasesEquiv : Phases (timeSymm 1) (act X) ∅ ≃+ KR X :=
  (invariant X).equiv c_eq_one phaseHom
    (fun h => (KR.liftHom_of phase phase_add _).trans (phase_fieldBundle h))
    fun a => by
      induction a using QuotientAddGroup.induction_on with
      | _ a =>
        induction a using FreeAbelianGroup.induction_on with
        | zero => exact zero_mem _
        | neg ξ h => exact neg_mem h
        | add a b ha hb => exact add_mem ha hb
        | of ξ =>
          refine AddSubgroup.subset_closure ⟨_, inferInstance, inferInstance, _, _,
            Embedding.projField (bundleAct_surjective ξ)
              (isEquivariant_realEmbedding ξ (exists_embedding ξ.bundle).choose_spec.some),
            KR.of_congr (RealBundle.Isomorphic.inverse ?_)⟩
          set e := realEmbedding ξ (exists_embedding ξ.bundle).choose_spec.some
          exact ⟨fun x => e.rangeEquiv x, e.continuous_rangeEquiv.1, e.continuous_rangeEquiv.2,
            fun {x y} h v => Subtype.ext (by
              subst h
              exact isEquivariant_realEmbedding ξ _ () x v)⟩

omit [CompactSpace X.carrier] [T2Space X.carrier] in
/-- Bundles of fields pull back. -/
theorem pullback_fieldBundle (f : C(W.carrier, X.carrier)) (hf : ∀ w, f (W.conj w) = X.conj (f w))
    {R : Rep (timeSymm 1) n} {P : X.carrier → Matrix n n ℂ} (h : ProjField R (act X) P)
    (h' : ProjField R (act W) fun w => P (f w)) :
    (RealBundle.pullback f hf (fieldBundle h)).Isomorphic (fieldBundle h') := by
  have hd := RealBundle.pullback_isInducing f (fieldBundle h).bundle
  have hb := (rangeBundle_isInducing (hc := h.continuous) (hP := h.idem)).continuous.comp
    (continuous_snd.comp hd.continuous)
  have hd' := (rangeBundle_isInducing (hc := h'.continuous) (hP := h'.idem))
  refine ⟨fun x => (LinearEquiv.refl ℂ ((fieldBundle h).bundle.E (f x)) :
    (RealBundle.pullback f hf (fieldBundle h)).bundle.E x ≃ₗ[ℂ] (fieldBundle h').bundle.E x),
    hd'.continuous_iff.2 ?_, hd.continuous_iff.2
    ((continuous_fst.comp hd'.continuous).prodMk
      ((rangeBundle_isInducing (hc := h.continuous) (hP := h.idem)).continuous_iff.2
      ((f.continuous.comp (continuous_fst.comp hd'.continuous)).prodMk
        (continuous_snd.comp hd'.continuous)))), fun _ _ => rfl⟩
  exact (continuous_fst.comp hd.continuous).prodMk (continuous_snd.comp hb)

omit [CompactSpace X.carrier] [T2Space X.carrier] in
/-- An equivariant map is a map of the symmetric spaces. -/
theorem isMap_act (f : C(W.carrier, X.carrier)) (hf : ∀ w, f (W.conj w) = X.conj (f w)) :
    Data.IsMap (act W) (∅ : Set W.carrier) (act X) ∅ f :=
  ⟨fun _ w => hf w, fun _ h => h.elim⟩

/-- **Naturality of the comparison with `KR`.** -/
theorem phasesEquiv_map [CompactSpace W.carrier] [T2Space W.carrier]
    (f : C(W.carrier, X.carrier)) (hf : ∀ w, f (W.conj w) = X.conj (f w))
    (z : Phases (timeSymm 1) (act X) ∅) :
    KR.pullback f hf (phasesEquiv X z) = phasesEquiv W (Phases.map f (isMap_act f hf) z) := by
  refine DFunLike.congr_fun (f := (KR.pullback f hf).comp ((invariant X).hom c_eq_one))
    (g := ((invariant W).hom c_eq_one).comp (Phases.map f (isMap_act f hf)))
    (Phases.hom_ext fun {k} d => ?_) z
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Phases.map_cls, FieldInvariant.hom_cls,
    FieldInvariant.hom_cls, map_sub]
  exact congrArg₂ (· - ·)
    (KR.of_congr (pullback_fieldBundle f hf (ProjField.of_isHam d.ham c_eq_one)
      (ProjField.of_isHam (d.ham.comp f (isMap_act f hf).1) c_eq_one)))
    (KR.of_congr (pullback_fieldBundle f hf (ProjField.of_isHam d.ham₀ c_eq_one)
      (ProjField.of_isHam (d.ham₀.comp f (isMap_act f hf).1) c_eq_one)))

end FreeFermion.RealPhases
