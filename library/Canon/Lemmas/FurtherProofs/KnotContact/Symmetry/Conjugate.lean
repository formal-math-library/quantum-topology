/-
Linear problems of discs in other constant frames.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.ClassSum
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.KnotContact.HalfPlane.StripBound
import Canon.Lemmas.KnotContact.HalfPlane.Transform
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Basic

/-!
# Linear problems in other frames

A complex automorphism of `ℂ³` carries the linear problem of a disc to another one.  Solutions,
right-hand sides, forms and changes of frame correspond, so regularity, framings and signs are the
same.

## Main results

* `KnotContact.DiscProblem.isRegular_conj_iff`, `KnotContact.DiscProblem.isFramedBy_conj_iff`,
  `KnotContact.DiscProblem.hasSign_conj_iff`.
-/

open Set Filter Topology SingularInstanton
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- Exponential decay is kept by linear equivalences. -/
theorem IsExpDecaying.equiv_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {τ : ℝ} {g : ℂ → F} (h : IsExpDecaying τ g)
    (L : F ≃L[ℝ] G) : IsExpDecaying τ fun w => L (g w) := by
  intro n
  obtain ⟨δ, hδ, C, r, hC⟩ := h n
  refine ⟨δ, hδ, ‖(L : F →L[ℝ] G)‖ * C, r, fun w hw hr => ?_⟩
  have e := L.iteratedFDerivWithin_comp_left g uniqueDiffOn_endStrip hw n
  rw [Function.comp_def] at e
  rw [e, mul_assoc]
  exact ((L : F →L[ℝ] G).norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hC w hw hr) (norm_nonneg _))

section Values

variable {k : ℕ} {x : Fin k → ℝ} (R : Vec ≃L[ℂ] Vec) (E : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))

/-- An automorphism of `ℂ³` applied to the values of functions. -/
def valueEquiv : (ℂ → Vec) ≃ₗ[ℝ] (ℂ → Vec) :=
  .piCongrRight fun _ => R.toLinearEquiv.restrictScalars ℝ

/-- Derivatives in another frame. -/
theorem fderivWithin_valueEquiv (ξ : ℂ → Vec) {z : ℂ} (hz : z ∈ upperHalf) (v : ℂ) :
    fderivWithin ℝ (valueEquiv R ξ) upperHalf z v = R (fderivWithin ℝ ξ upperHalf z v) :=
  congrArg (fun L : ℂ →L[ℝ] Vec => L v)
    ((R.restrictScalars ℝ).comp_fderivWithin (f := ξ) (uniqueDiffOn_upperHalf z hz))

/-- The inverse automorphism gives the inverse map. -/
theorem valueEquiv_symm : valueEquiv R.symm = (valueEquiv R).symm :=
  rfl

/-- The operator in another frame. -/
theorem dbarOperator_valueEquiv {B B' : ℂ → Vec →L[ℝ] Vec}
    (h : ∀ z ∈ puncturedHalf x, ∀ v, B' z (R v) = R (B z v)) (ξ : ℂ → Vec) :
    dbarOperator x B' (valueEquiv R ξ) = valueEquiv R (dbarOperator x B ξ) := by
  funext z
  change dbarOperator x B' (valueEquiv R ξ) z = R (dbarOperator x B ξ z)
  by_cases hz : z ∈ puncturedHalf x
  · rw [dbarOperator, dbarOperator, if_pos hz, if_pos hz, fderivWithin_valueEquiv R ξ hz.1,
      fderivWithin_valueEquiv R ξ hz.1, map_add, map_add, map_smul, ← h z hz]
    rfl
  · rw [dbarOperator, dbarOperator, if_neg hz, if_neg hz, map_zero]

/-- Right-hand sides in another frame. -/
theorem valueEquiv_mem_discTargets {f : ℂ → Vec} (hf : f ∈ discTargets x) :
    valueEquiv R f ∈ discTargets x := by
  obtain ⟨h0, h1, h2, h3⟩ := hf
  refine ⟨fun z hz => ?_, (R.restrictScalars ℝ).contDiff.comp_contDiffOn h1, fun i => ?_, ?_⟩
  · exact (congrArg R (h0 z hz)).trans (map_zero R)
  · change IsExpDecaying (-1) fun w =>
      (starRingEnd ℂ) (Complex.exp w) • R (f (x i + Complex.exp w))
    simp only [← map_smul]
    exact (h2 i).equiv_comp (R.restrictScalars ℝ)
  · change IsExpDecaying 1 fun w => (starRingEnd ℂ) (Complex.exp w) • R (f (Complex.exp w))
    simp only [← map_smul]
    exact h3.equiv_comp (R.restrictScalars ℝ)

/-- Sections in another frame. -/
theorem valueEquiv_mem_discSections {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {r : Vec}
    (h : ∀ s : ℝ, ∀ v, ∃ w, F' s w = R (F s v)) {ξ : ℂ → Vec} (hξ : ξ ∈ discSections x F r) :
    valueEquiv R ξ ∈ discSections x F' (R r) := by
  obtain ⟨h0, h1, h2, h3, a, h4⟩ := hξ
  refine ⟨fun z hz => ?_, (R.restrictScalars ℝ).contDiff.comp_contDiffOn h1, fun s hs => ?_,
    fun i => (h3 i).equiv_comp (R.restrictScalars ℝ), a, ?_⟩
  · exact (congrArg R (h0 z hz)).trans (map_zero R)
  · obtain ⟨v, hv⟩ := h2 s hs
    obtain ⟨w, hw⟩ := h s v
    exact ⟨w, hw.trans (congrArg R hv)⟩
  · have e (w : ℂ) : R (ξ (Complex.exp w)) - a • R r = R (ξ (Complex.exp w) - a • r) := by
      rw [map_sub]
      exact congrArg _ ((R.restrictScalars ℝ).map_smul a r).symm
    change IsExpDecaying 1 fun w => R (ξ (Complex.exp w)) - a • R r
    simp only [e]
    exact h4.equiv_comp (R.restrictScalars ℝ)

/-- Forms in another frame. -/
theorem comp_valueEquiv_mem_discForms {q : (ℂ → Vec) → ℝ} (hq : q ∈ discForms x) :
    (fun ξ => q (valueEquiv R ξ)) ∈ discForms x := by
  refine (Submodule.span_le (p := (Submodule.span ℝ _).comap
    (LinearMap.funLeft ℝ ℝ (valueEquiv R)))).2 ?_ hq
  rintro _ ⟨z, hz, ℓ, rfl⟩
  exact Submodule.subset_span ⟨z, hz, ℓ.comp (R.restrictScalars ℝ : Vec →L[ℝ] Vec), rfl⟩

open FarTopology.InstantonClosed in
/-- The unknowns and right-hand sides of a problem and of the problem in other frames. -/
def frameEquiv (x : Fin k → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (r : Vec) :
    BorderEquiv (discSections x F r) (discTargets x) (discForms x)
      (discSections x (fun s => ((R : Vec →L[ℂ] Vec).restrictScalars ℝ).comp
        ((F s).comp (E : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ))) (R r)) (discTargets x) (discForms x) where
  unknown := valueEquiv R
  rhs := valueEquiv R
  mem_unknown u := by
    refine ⟨fun h => ?_, valueEquiv_mem_discSections R fun s v => ⟨E.symm v, by simp⟩⟩
    have h' := valueEquiv_mem_discSections R.symm (F' := F) (fun s v => ⟨E v, by simp⟩) h
    rwa [valueEquiv_symm, LinearEquiv.symm_apply_apply, R.symm_apply_apply] at h'
  mem_rhs w := by
    refine ⟨fun h => ?_, valueEquiv_mem_discTargets R⟩
    have h' := valueEquiv_mem_discTargets R.symm h
    rwa [valueEquiv_symm, LinearEquiv.symm_apply_apply] at h'
  mem_form q := by
    refine ⟨fun h => ?_, comp_valueEquiv_mem_discForms R.symm⟩
    have h' := comp_valueEquiv_mem_discForms R h
    simpa using h'

/-- Changes of frame in another frame. -/
def gaugeEquiv : (ℂ → Vec →L[ℂ] Vec) ≃ (ℂ → Vec →L[ℂ] Vec) :=
  .piCongrRight fun _ => (R.arrowCongr R).toEquiv

/-- The values of a change of frame in another frame. -/
theorem gaugeEquiv_apply (Φ : ℂ → Vec →L[ℂ] Vec) (z : ℂ) (v : Vec) :
    gaugeEquiv R Φ z v = R (Φ z (R.symm v)) :=
  rfl

/-- The inverse of a change of frame in another frame. -/
theorem inverse_gaugeEquiv (Φ : ℂ → Vec →L[ℂ] Vec) (z : ℂ) (v : Vec) :
    (gaugeEquiv R Φ z).inverse (R v) = R ((Φ z).inverse v) := by
  have h : gaugeEquiv R Φ z = (R : Vec →L[ℂ] Vec).comp ((Φ z).comp (R.symm : Vec →L[ℂ] Vec)) := rfl
  rw [h, ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv]
  simp

/-- Terms of order zero after a change of frame, in another frame. -/
theorem gaugePotential_gaugeEquiv (Φ : ℂ → Vec →L[ℂ] Vec) {B B' : ℂ → Vec →L[ℝ] Vec} {z : ℂ}
    (hz : z ∈ upperHalf) (h : ∀ v, B' z (R v) = R (B z v)) (v : Vec) :
    gaugePotential (gaugeEquiv R Φ) B' z (R v) = R (gaugePotential Φ B z v) := by
  let Λ := (R.restrictScalars ℝ).arrowCongr (R.restrictScalars ℝ)
  have e (w : ℂ) : fderivWithin ℝ (fun w => (gaugeEquiv R Φ w).restrictScalars ℝ) upperHalf z w =
      Λ (fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf z w) :=
    congrArg (fun L : ℂ →L[ℝ] Vec →L[ℝ] Vec => L w)
      (Λ.comp_fderivWithin (f := fun w => (Φ w).restrictScalars ℝ) (uniqueDiffOn_upperHalf z hz))
  have e' (M : Vec →L[ℝ] Vec) : Λ M (R v) = R (M v) := by
    simp [Λ]
  simp only [gaugePotential, ContinuousLinearMap.comp_apply, add_apply, smul_apply, e, e',
    ContinuousLinearMap.coe_restrictScalars', gaugeEquiv_apply, h, R.symm_apply_apply]
  rw [← map_smul R, ← map_add R, ← map_add R, inverse_gaugeEquiv]

end Values

/-- Two borders without matrix are equal when their vectors and their equations are. -/
theorem border_eq {U T : Type*} {m n n' : ℕ} (e : n = n') {ψ ψ' : Fin m → T} {Q : U → Fin n → ℝ}
    {Q' : U → Fin n' → ℝ} (hψ : ∀ j, ψ j = ψ' j) (h : ∀ u i, Q u i = Q' u (Fin.cast e i)) :
    (⟨m, n, ψ, Q, 0⟩ : Border U T) = ⟨m, n', ψ', Q', 0⟩ := by
  subst e
  obtain rfl := funext hψ
  obtain rfl := funext fun u => funext (h u)
  rfl

section Border

open FarTopology.InstantonClosed

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 U0' : Set U} {T0 T0' : Set T} {Q0 Q0' : Set (U → ℝ)}

/-- Equivalences of unknowns and right-hand sides carry transported signs forward. -/
theorem transportSign_push (C : BorderEquiv U0 T0 Q0 U0' T0' Q0') {D D' : ℝ → U → T}
    (hD : ∀ t u, D' t (C.unknown u) = C.rhs (D t u)) {f g : Border U T} {s : ℤ}
    (h : TransportSign D U0 T0 Q0 f g s) :
    TransportSign D' U0' T0' Q0' (C.push f) (C.push g) s := by
  obtain ⟨-, F, rfl⟩ := h.1 0 (left_mem_Icc.2 zero_le_one)
  exact C.transportSign_push (fun _ hw _ hw' => F.sub_mem hw hw') F.zero_mem hD h

/-- Transported signs correspond under equivalences of unknowns and right-hand sides. -/
theorem transportSign_push_iff (C : BorderEquiv U0 T0 Q0 U0' T0' Q0') {D D' : ℝ → U → T}
    (hD : ∀ t u, D' t (C.unknown u) = C.rhs (D t u)) {f g : Border U T} {s : ℤ} :
    TransportSign D' U0' T0' Q0' (C.push f) (C.push g) s ↔ TransportSign D U0 T0 Q0 f g s := by
  let C' : BorderEquiv U0' T0' Q0' U0 T0 Q0 :=
    { unknown := C.unknown.symm
      rhs := C.rhs.symm
      mem_unknown := fun u => by rw [← C.mem_unknown, LinearEquiv.apply_symm_apply]
      mem_rhs := fun w => by rw [← C.mem_rhs, LinearEquiv.apply_symm_apply]
      mem_form := fun q => by rw [← C.mem_form]; simp }
  have hC (b : Border U T) : C'.push (C.push b) = b := by
    obtain ⟨m, n, ψ, Q, M⟩ := b
    change (⟨m, n, fun j => C.rhs.symm (C.rhs (ψ j)), fun u => Q (C.unknown.symm (C.unknown u)),
      M⟩ : Border U T) = ⟨m, n, ψ, Q, M⟩
    simp only [LinearEquiv.symm_apply_apply]
  refine ⟨fun h => ?_, transportSign_push C hD⟩
  have h' := transportSign_push C' (D' := D) (fun t u => ?_) h
  · rwa [hC, hC] at h'
  · change D t (C.unknown.symm u) = C.rhs.symm (D' t u)
    rw [LinearEquiv.eq_symm_apply, ← hD, LinearEquiv.apply_symm_apply]

end Border

namespace DiscProblem

variable (P : DiscProblem) (R : Vec ≃L[ℂ] Vec) (E : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) {n : ℕ}
  (Q : Fin n → (ℂ → Vec) → ℝ)

/-- The operator of the problem in other frames. -/
theorem operator_conj (ξ : ℂ → Vec) :
    (P.conj R E).operator (valueEquiv R ξ) = valueEquiv R (P.operator ξ) :=
  dbarOperator_valueEquiv R (fun z _ v => by simp [conj]) ξ

/-- **Regularity does not depend on the frames.** -/
theorem isRegular_conj_iff : (P.conj R E).IsRegular ↔ P.IsRegular := by
  let C := frameEquiv R E P.puncture P.frame P.radial
  have h (ξ : ℂ → Vec) (v : Fin P.unknowns → ℝ) (f : ℂ → Vec) :
      (P.conj R E).operator (valueEquiv R ξ) + ∑ j, v j • (P.conj R E).image j = valueEquiv R f ↔
        P.operator ξ + ∑ j, v j • P.image j = f := by
    have e : (∑ j, v j • (P.conj R E).image j) = valueEquiv R (∑ j, v j • P.image j) := by
      simp only [map_sum, map_smul]
      rfl
    rw [operator_conj, e, ← map_add]
    exact (valueEquiv R).injective.eq_iff
  refine (valueEquiv R).surjective.forall.trans (forall_congr' fun f => ?_)
  refine imp_congr (C.mem_rhs f) ((valueEquiv R).surjective.exists.trans (exists_congr fun ξ => ?_))
  exact and_congr (C.mem_unknown ξ) (exists_congr fun v => h ξ v f)

/-- **Framings correspond in other frames.** -/
theorem isFramedBy_conj_iff :
    (P.conj R E).IsFramedBy (fun i ξ => Q i fun z => R.symm (ξ z)) ↔ P.IsFramedBy Q :=
  (frameEquiv R E P.puncture P.frame P.radial).isFraming_push_iff (P.operator_conj R E)
    ⟨P.unknowns, n, P.image, fun ξ i => Q i ξ, 0⟩

variable (top : EndOperator) (C : Fin P.arity → EndOperator) (ε : ℝ)

/-- The boundary condition with inserted operators, in other frames. -/
theorem cappedFrame_conj (s : ℝ) (v : Fin 3 → ℝ) :
    (P.conj R E).cappedFrame (top.conj R E) (fun i => (C i).conj R E) ε s v =
      R (P.cappedFrame top C ε s (E v)) := by
  have hR (r : ℝ) (v : Vec) : R (r • v) = r • R v := (R.restrictScalars ℝ).map_smul r v
  have hC (C : EndOperator) (s : ℝ) : (C.conj R E).frame s v = R (C.frame s (E v)) := rfl
  simp [cappedFrame, conj, hC, hR]
  rfl

/-- The term of order zero with inserted operators, in other frames. -/
theorem cappedPotential_conj (z : ℂ) (v : Vec) :
    (P.conj R E).cappedPotential (top.conj R E) (fun i => (C i).conj R E) ε z (R v) =
      R (P.cappedPotential top C ε z v) := by
  have hR (r : ℝ) (v : Vec) : R (r • v) = r • R v := (R.restrictScalars ℝ).map_smul r v
  have hC (C : EndOperator) (z : ℂ) : (C.conj R E).potential z (R v) = R (C.potential z v) :=
    congrArg (fun w => R (C.potential z w)) (R.symm_apply_apply v)
  simp [cappedPotential, conj, insertedPotential, hC, hR]
  rfl

/-- Changes of frame correspond. -/
theorem isGauge_conj_iff (Φ : ℂ → Vec →L[ℂ] Vec) :
    (P.conj R E).IsGauge (top.conj R E) (fun i => (C i).conj R E) ε (gaugeEquiv R Φ) ↔
      P.IsGauge top C ε Φ := by
  refine and_congr ?_ (and_congr (forall₂_congr fun z hz => ?_) (and_congr (exists_congr fun r =>
    forall₃_congr fun z _ _ => ?_) (forall_congr' fun s => ?_)))
  · exact ((R.arrowCongr R).restrictScalars ℝ).comp_contDiffOn_iff
  · exact (R.bijective.of_comp_iff' _).trans (Function.Bijective.of_comp_iff _ R.symm.bijective)
  · refine (R.arrowCongr R).injective.eq_iff' (ContinuousLinearMap.ext fun v => ?_)
    simp
  · refine (forall_congr' fun v => ?_).trans E.surjective.forall.symm
    have h : (top.conj R E).frame s v = R (top.frame s (E v)) := rfl
    rw [cappedFrame_conj, h, gaugeEquiv_apply, R.symm_apply_apply]
    exact R.injective.eq_iff

/-- The forms with those of inserted operators, in other frames. -/
theorem cappedForms_conj : (P.conj R E).cappedForms (fun i => (C i).conj R E)
      (fun i ξ => Q i fun z => R.symm (ξ z)) ε =
    (P.cappedForms C Q ε).map fun q ξ => q fun z => R.symm (ξ z) := by
  rw [cappedForms, cappedForms, List.map_append, List.map_flatten, List.map_ofFn, List.map_ofFn]
  refine congrArg₂ _ rfl (congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_)))
  let g (q : (ℂ → Vec) → ℝ) (ξ : ℂ → Vec) : ℝ := q fun z => R.symm (ξ z)
  exact (List.map_ofFn (g := g) (f := fun l (ξ : ℂ → Vec) =>
    (C i).forms l fun ζ => ξ (insertedPoint (P.puncture i) ε ζ))).symm

/-- **Signs do not depend on the frames.** -/
theorem hasSign_conj_iff (s : ℤˣ) :
    (P.conj R E).HasSign (top.conj R E) (fun i => (C i).conj R E)
      (fun i ξ => Q i fun z => R.symm (ξ z)) s ↔ P.HasSign top C Q s := by
  refine exists_congr fun ε₀ => and_congr_right fun _ => forall₂_congr fun ε _ => and_congr
    ((gaugeEquiv R).surjective.exists.trans (exists_congr (P.isGauge_conj_iff R E top C ε)))
    ((gaugeEquiv R).surjective.forall.trans (forall_congr' fun Φ =>
      imp_congr (P.isGauge_conj_iff R E top C ε Φ) ?_))
  let C₀ := frameEquiv R E (Fin.elim0 : Fin 0 → ℝ) top.frame P.radial
  rw [cappedForms_conj]
  refine Iff.trans (iff_of_eq (congrArg₂ (fun f g => TransportSign _ _ _ _ f g (s : ℤ)) ?_ ?_))
    (transportSign_push_iff C₀ fun t ξ => ?_)
  · refine border_eq (List.length_map _) (fun j => funext fun z => ?_) fun ξ i => ?_
    · exact inverse_gaugeEquiv R Φ z (P.image j z)
    · rw [List.get_eq_getElem, List.getElem_map]
      exact congrArg (P.cappedForms C Q ε)[(i : ℕ)] (funext fun z => R.symm_apply_apply _)
  · exact border_eq rfl (fun j => j.elim0) fun _ _ => rfl
  · refine dbarOperator_valueEquiv R (fun z hz v => ?_) ξ
    have h := gaugePotential_gaugeEquiv R Φ hz.1 (P.cappedPotential_conj R E top C ε z) v
    have hR (r : ℝ) (v : Vec) : R (r • v) = r • R v := (R.restrictScalars ℝ).map_smul r v
    have ht : (top.conj R E).potential z (R v) = R (top.potential z v) :=
      congrArg (fun w => R (top.potential z w)) (R.symm_apply_apply v)
    simp only [add_apply, smul_apply, h, ht, map_add, hR]

end DiscProblem

end KnotContact

end
