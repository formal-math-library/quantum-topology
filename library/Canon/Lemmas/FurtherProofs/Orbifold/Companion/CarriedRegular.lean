/-
Families which are regular on all related bundles, carried along equivalences.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedRelatives
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular

/-!
# Regular families on equivalent bundles

Let two bundles over four-orbifolds be equivalent by a homeomorphism which is the identity on the
ends.  A family of perturbations which is regular on all bundles that are the same near a closed set
is carried to such a family.

## Main results

* `FurtherProofs.Orbifold.Family.isWithin_carry`: the family lies in the closed set.
* `FurtherProofs.Orbifold.Family.isImage_carryFamily`: the families on related bundles correspond.
* `FurtherProofs.Orbifold.Family.IsRegularBelow.carry`: it is regular.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁]
  [OrbifoldSpace I₁ M₁] [T2Space M₁] [MeasurableSpace M₁] [BorelSpace M₁] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {T₁ : MetricFrame I₁ M₁ 4}
  {F₁ : QuaternionBundle T₁} {j : OpenPartialHomeomorph M₁ M} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K : Set M₁}

/-- The perturbation which is carried lies where it came from. -/
theorem QuaternionBundle.IsEquivalence.isWithin_carryTerm (e : F₁.IsEquivalence F j U K) {C : Set M}
    (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C) {P : Perturbation F} (hP : P.IsWithin C) {D : Set M₁}
    (hD : j ⁻¹' C ⊆ D) : (e.carryTerm hC hK hP).IsWithin D where
  support_subset := by
    rw [e.support_carryTerm]
    exact (preimage_mono hP.support_subset).trans hD
  eqOn {f g} hfg x _ := by
    rw [e.majorant_carryTerm, e.majorant_carryTerm]
    refine congrArg (fun p => (j ⁻¹' C).indicator (fun x => P.majorant.toFun p (j x)) x)
      (indicator_congr fun y hy => hfg (hD ?_))
    exact (congrArg (· ∈ C) (e.apply_symm_apply y)).mpr hy

variable {P : Family F Λ} {C C₀ : Set M}

/-- The family which is carried lies where it came from. -/
theorem Family.isWithin_carry (e : F₁.IsEquivalence F j U K) (hP : P.IsWithin C) (hC : IsClosed C)
    (hK : ∀ x ∈ K, j x ∉ C) {D : Set M₁} (hD : j ⁻¹' C ⊆ D) : (P.carry hP e hC hK).IsWithin D :=
  ⟨e.isWithin_carryTerm hC hK hP.fixedTerm hD, fun m =>
    e.isWithin_carryTerm hC hK (hP.localTerm m) hD⟩

omit [I.Boundaryless] [T2Space M] in
/-- Connections which agree on `C` have the same terms. -/
theorem Family.IsWithin.term_eq (hP : P.IsWithin C) {A B : M → FormSpace} (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hAB : EqOn A B C) (l : Λ) : P.term l A = P.term l B :=
  funext fun x => congrArg₂ (· + ·) (congrFun (hP.fixedTerm.toFun_eq hA hB hAB) x)
    (Finset.sum_congr rfl fun m _ =>
      congrArg _ (congrFun ((hP.localTerm m).toFun_eq hA hB hAB) x))

/-- **Families on related bundles** correspond under equivalences of these bundles. -/
theorem Family.isImage_carryFamily (e : F₁.IsEquivalence F j U K) (hC : IsClosed C)
    (hC₀ : IsClosed C₀) (hCC₀ : C₀ ⊆ C) (hP : P.IsWithin C) (hP₀ : P.IsWithin C₀)
    (hKC : ∀ x ∈ K, j x ∉ C₀) (hG : ∀ l x, ((P.metric l).toFun x).PosDef) {T' : MetricFrame I M 4}
    {F' : QuaternionBundle T'} {T₁' : MetricFrame I₁ M₁ 4} {F₁' : QuaternionBundle T₁'}
    {U' : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K' : Set M₁} (h : F'.IsRelative F C)
    (h₁ : F₁'.IsRelative F₁ (j ⁻¹' C)) (e' : F₁'.IsEquivalence F' j U' K')
    (hK' : ∀ x ∈ K', x ∈ K ∨ j x ∉ C) :
    e'.IsImage ((h.carryFamily hC hP).problem fun _ _ => ())
      ((h₁.carryFamily (hC.preimage e.continuous) (isWithin_carry e hP₀ hC₀ hKC
        (preimage_mono hCC₀))).problem fun _ _ => ()) := by
  have hjC := hC.preimage e.continuous
  have hPC := isWithin_carry e hP₀ hC₀ hKC (preimage_mono hCC₀)
  have hK {x : M₁} (hx : j x ∈ C₀) : x ∉ K ∧ x ∉ K' :=
    ⟨fun h => hKC x h hx, fun h => (hK' x h).elim (fun h => hKC x h hx) fun h => h (hCC₀ hx)⟩
  refine ⟨fun l x _ => ?_, fun l A x hA => ?_, fun _ _ => rfl⟩
  · have h1 := h₁.isIdentification_frame.stretch (G := (P.carry hP₀ e hC₀ hKC).metric l)
      (G' := (h₁.carryFamily hjC hPC).metric l) fun _ _ => rfl
    have h2 := h.isIdentification_frame.stretch (G := P.metric l)
      (G' := (h.carryFamily hC hP).metric l) fun _ _ => rfl
    obtain ⟨a, ha, ha'⟩ := h1.isIsometry x (mem_univ x)
    obtain ⟨b, hb, hb'⟩ := isIsometry_carry hP₀ e hC₀ hKC l x (e.mem_source x)
    obtain ⟨c, hc, hc'⟩ := h2.symm.isIsometry (j x) (mem_univ _)
    exact ⟨_, ((ha.trans hb).trans hc).congr fun y _ => ⟨e.mem_source _, rfl⟩,
      (ha'.trans hb').trans hc'⟩
  · -- connections on the given bundles which agree on the closed sets
    obtain ⟨B, hB, hBA⟩ := h.exists_eqOn hC hA
    obtain ⟨A₁, hA₁, hA₁A⟩ := h₁.exists_eqOn hjC (e'.isConnection_carry.2 hA)
    have h1 := h₁.term_carryFamily hjC hPC hA₁ (e'.isConnection_carry.2 hA) hA₁A l
    have h2 := (isWithin_carry e hP₀ hC₀ hKC subset_rfl).term_eq hA₁ (e.isConnection_carry.2 hB)
      (fun y hy => by
        rw [hA₁A (hCC₀ hy), e'.carry_eq (hK hy).2, e.carry_eq (hK hy).1, hBA (hCC₀ hy)]) l
    have h3 := congrFun (h.term_carryFamily hC hP hB hA hBA l) (j x)
    refine (congrFun (h1.trans h2) x).trans ((term_carry hP₀ e hC₀ hKC hB l x).trans ?_)
    by_cases hx : j x ∈ C₀
    · exact h3.symm.trans (congrArg (fun L : _ →L[ℝ] _ => L _) (e'.formMap_turn_eq_id
        (hK hx).2 (metric_carry hP₀ e hC₀ hKC (hK hx).1 (hG l _)))).symm
    · have h4 := hP₀.term_eq_zero hx l B
      exact h4.trans ((map_zero _).symm.trans (congrArg _ (h3.trans h4)).symm)

/-- **Families which are regular on all related bundles** are carried along equivalences which are
the identity on the ends. -/
theorem Family.IsRegularBelow.carry {W : F.Ends N ε} {V : Set Λ} {k : ℤ}
    (h : P.IsRegularBelow W C V k) (e : F₁.IsEquivalence F j U K) {W₁ : F₁.Ends N ε} {R : ℝ}
    (hj : ∀ k t y, R < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hW₁ : ∀ x, 0 < W₁.time x → j x ∈ C) (hKC : ∀ x ∈ K, j x ∉ C₀) (hC₀ : IsClosed C₀)
    (hCC₀ : C₀ ⊆ C) (hP : P.IsWithin C₀) (hG : ∀ l x, ((P.metric l).toFun x).PosDef) :
    (P.carry hP e hC₀ hKC).IsRegularBelow W₁ (j ⁻¹' C) V k := by
  refine ⟨h.isClosed.preimage e.continuous, hW₁, isWithin_carry e hP hC₀ hKC (preimage_mono hCC₀),
    fun {T' F'} h₁ x => ?_⟩
  obtain ⟨T'', F'', U', K', h', e', hK'⟩ := e.exists_isRelative h.isClosed h₁
  have hI := isImage_carryFamily e h.isClosed hC₀ hCC₀ h.isWithin hP hKC hG h' h₁ e' hK'
  exact (hI.isRegularTo_inter_iff (continuous_metric _) (continuous_metric _) hj).2
    (h.isRegularTo h' x)

end FurtherProofs.Orbifold
