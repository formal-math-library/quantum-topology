/-
Perturbations of the Chern-Simons function which are carried along identifications.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Averages
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.InvariantFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CutSections
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticPart

/-!
# Perturbations which are carried along identifications

Let parts of two closed orbifolds of dimension three be identified, with bundles over them.  A
perturbation of the Chern-Simons function over the first orbifold which only depends on the
connections on a closed set in its part gives one over the other orbifold: the connections there are
cut off and carried to the first orbifold.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsCarried`: the two perturbations correspond.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_isCarried`: the second one exists.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (Majorant)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N' : Type*}
  [TopologicalSpace N'] [OrbifoldSpace I' N'] {T : MetricFrame I N 3} {T' : MetricFrame I' N' 3}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {i : OpenPartialHomeomorph N N'} {K : Set N}
  {θ : N' → ℝ}

/-- **The derivative of the gradient of a slice term** vanishes off a closed set if the majorant
only depends on the values in this set. -/
theorem SliceTerm.deriv_eq_zero_of_notMem [I.Boundaryless] [CompactSpace N] [T2Space N]
    (S : SliceTerm F) (hK : IsClosed K) (hS : DependsOn S.majorant.toFun K)
    {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) (ha : F.IsConnection a) {x : N}
    (hx : x ∉ K) : S.deriv A a x = 0 :=
  (S.hasDerivAt_line hA ha x).unique <|
    (hasDerivAt_const (0 : ℝ) (0 : PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).congr_of_eventuallyEq
      (.of_forall fun s => S.toFun_eq_zero_of_notMem hK hS (hA.add (ha.const_smul s)) hx)

/-- The slice term `S` sees the connection on the set `K`, near which the cut-off is one. -/
private structure IsCarrier (S : SliceTerm F) (F' : QuaternionBundle T')
    (i : OpenPartialHomeomorph N N') (K : Set N) (θ : N' → ℝ) : Prop extends IsCutoff I' i θ where
  isIdentification : F.IsIdentification F'.toMetricBundle i
  isClosed : IsClosed K
  subset : K ⊆ i.source
  isClosed_image_set : IsClosed (i '' K)
  dependsOn : DependsOn S.majorant.toFun K
  eventuallyEq : ∀ x ∈ K, θ =ᶠ[𝓝 (i x)] 1

namespace IsCarrier

variable {S : SliceTerm F} (h : IsCarrier S F' i K θ) {A a b : N' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {B D : ℝ → N' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
include h

private theorem cut_eventuallyEq {V : Type*} [AddCommGroup V] [Module ℝ V] (f : N' → V) {x : N}
    (hx : x ∈ K) : cutSection i θ f =ᶠ[𝓝 x] f ∘ i :=
  cutSection_eventuallyEq f (h.subset hx) (h.eventuallyEq x hx)

private theorem cutLine_apply (a : ℝ × N' → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (t : ℝ) {x : N}
    (hx : x ∈ K) : cutSection ((OpenPartialHomeomorph.refl ℝ).prod i) (fun p => θ p.2) a (t, x) =
      a (t, i x) :=
  (cutSection_prod a (t, x)).trans (h.cut_eventuallyEq (fun y => a (t, y)) hx).self_of_nhds

/-- The sizes vanish off the image of the set. -/
private theorem orderSize_eq_zero {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (m : ℕ) (t : ℝ)
    (h0 : ∀ t, ∀ x ∉ K, A t x = 0) {y : N'} (hy : y ∉ i '' K) :
    F'.forms.cylinder.orderSize m (fun p => carrySection i (A p.1) p.2) (t, y) = 0 := by
  refine MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
    (notMem_tsupport_iff_eventuallyEq.2 ?_)
  filter_upwards [(h.isClosed_image_set.isOpen_compl.preimage continuous_snd).mem_nhds hy] with p hp
  exact carrySection_eq_zero (h0 p.1) hp

variable [I.Boundaryless] [I'.Boundaryless]

private theorem isConnectionPath (hB : F'.IsConnectionPath B) :
    F.IsConnectionPath fun t => cutSection i θ (B t) :=
  h.isConnectionPath_cutSection h.isIdentification hB

private theorem isConnection (hA : F'.IsConnection A) : F.IsConnection (cutSection i θ A) :=
  h.isConnection_cutSection h.isIdentification hA

private theorem isConnection_cutLine {a : ℝ × N' → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (ha : F'.cylinder.IsConnection a) : F.cylinder.IsConnection
      (cutSection ((OpenPartialHomeomorph.refl ℝ).prod i) (fun p => θ p.2) a) :=
  h.cylinder.isConnection_cutSection (F := F.cylinder) (F' := F'.cylinder)
    h.isIdentification.cylinder ha

private theorem orderSize_cut (hB : F'.IsConnectionPath B) (m : ℕ) (t : ℝ) {x : N} (hx : x ∈ K) :
    F.forms.cylinder.orderSize m (fun p => cutSection i θ (B p.1) p.2) (t, x) =
      F'.forms.cylinder.orderSize m (fun p => B p.1 p.2) (t, i x) := by
  have h1 := h.isIdentification.forms.cylinder.orderSize_comp m (x := (t, x))
    ⟨mem_univ _, h.subset hx⟩ (hB.isSmooth.isSmoothAt (t, i x))
  refine Eq.trans (MetricBundle.orderSize_congr_of_eventuallyEq m ?_) h1
  filter_upwards [(i.open_source.preimage continuous_snd).mem_nhds (h.subset hx),
    (continuous_snd.continuousAt (x := (t, x))).eventually
      ((i.continuousAt (h.subset hx)).eventually (h.eventuallyEq x hx))] with p hp h2
  refine (cutSection_apply (B p.1) hp).trans ?_
  rw [h2, Pi.one_apply, one_smul]
  rfl

section Compact

variable [CompactSpace N] [T2Space N]

private theorem toFun_eq_zero (hA : F'.IsConnection A) {x : N} (hx : x ∉ K) :
    S.toFun (cutSection i θ A) x = 0 :=
  S.toFun_eq_zero_of_notMem h.isClosed h.dependsOn (h.isConnection hA) hx

private theorem deriv_eq_zero (hA : F'.IsConnection A) (ha : F'.IsConnection a) {x : N}
    (hx : x ∉ K) : S.deriv (cutSection i θ A) (cutSection i θ a) x = 0 :=
  S.deriv_eq_zero_of_notMem h.isClosed h.dependsOn (h.isConnection hA) (h.isConnection ha) hx

private theorem iteratedDeriv_eq_zero (m : ℕ) (hA : F'.IsConnection A) (ha : F'.IsConnection a)
    {x : N} (hx : x ∉ K) : iteratedDeriv (m + 1)
      (fun s : ℝ => S.toFun (cutSection i θ A + s • cutSection i θ a) x) 0 = 0 := by
  simp only [← cutSection_smul, ← cutSection_add, h.toFun_eq_zero (hA.add (ha.const_smul _)) hx]
  simp

end Compact

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N'] [BorelSpace N']

/-- The averages on the other orbifold. -/
private def majorant : Majorant T'.volume :=
  h.isIdentification.toIsIdentification.carryMajorant S.majorant h.isClosed.measurableSet h.subset
    h.isClosed_image_set.measurableSet (image_subset_iff.2 fun _ hx => i.map_source (h.subset hx))

private theorem majorant_apply {f : N' → ℝ≥0∞} {g : N → ℝ≥0∞} (hfg : ∀ x ∈ K, g x = f (i x)) {x : N}
    (hx : x ∈ K) : h.majorant.toFun f (i x) = S.majorant.toFun g x := by
  refine (indicator_of_mem (mem_image_of_mem i hx) _).trans ?_
  rw [Function.comp_apply, i.left_inv (h.subset hx)]
  exact congrFun (h.dependsOn fun z hz => (indicator_of_mem hz _).trans (hfg z hz).symm) x

/-- The averages on the slices of a cylinder. -/
private theorem majorant_slice {f : ℝ × N' → ℝ≥0∞} {g : ℝ × N → ℝ≥0∞}
    (hfg : ∀ t, ∀ x ∈ K, g (t, x) = f (t, i x)) :
    (fun p : ℝ × N' => h.majorant.toFun (fun y => f (p.1, y)) p.2) =
      (Prod.snd ⁻¹' (i '' K)).indicator (carrySection ((OpenPartialHomeomorph.refl ℝ).prod i)
        fun p => S.majorant.toFun (fun x => g (p.1, x)) p.2) := by
  funext p
  by_cases hp : p.2 ∈ i '' K
  · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' (i '' K) from hp), carrySection_prod]
    obtain ⟨x, hx, hxp⟩ := hp
    rw [← hxp, carrySection_apply (h.subset hx)]
    exact h.majorant_apply (hfg p.1) hx
  · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' (i '' K) from hp)]
    exact indicator_of_notMem hp _

private theorem majorant_norm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : N' → V)
    {x : N} (hx : x ∈ K) : h.majorant.toFun (fun y => ‖f y‖ₑ) (i x) =
      S.majorant.toFun (fun z => ‖cutSection i θ f z‖ₑ) x :=
  h.majorant_apply (fun z hz => by rw [(h.cut_eventuallyEq f hz).self_of_nhds]; rfl) hx

variable [CompactSpace N']

/-- A bound of the field on the other orbifold. -/
private def bound : ℝ≥0 :=
  S.bound * (1 + (h.exists_eLpNorm_orderSize_le h.isIdentification 1).choose)

private theorem bound_le : S.bound ≤ h.bound :=
  le_mul_of_one_le_right' (le_add_of_nonneg_right zero_le)

variable [CompactSpace N] [T2Space N]

/-- The field on the other orbifold. -/
private def field : SliceField F' where
  toFun A := carrySection i (S.toFun (cutSection i θ A))
  deriv A a := carrySection i (S.deriv (cutSection i θ A) (cutSection i θ a))
  majorant := h.majorant
  bound := h.bound
  isConnectionPath hB := QuaternionBundle.isConnectionPath_carrySection h.isIdentification
    (S.isConnectionPath (h.isConnectionPath hB)) h.isClosed_image_set h.subset
      fun t _ hx => h.toFun_eq_zero (hB.isConnection t) hx
  isConnectionPath_deriv hB hD := QuaternionBundle.isConnectionPath_carrySection h.isIdentification
    (S.isConnectionPath_deriv (h.isConnectionPath hB) (h.isConnectionPath hD)) h.isClosed_image_set
      h.subset fun t _ hx => h.deriv_eq_zero (hB.isConnection t) (hD.isConnection t) hx
  hasDerivAt {B} t y hB := by
    by_cases hy : y ∈ i.target
    · have h1 := S.hasDerivAt t (i.symm y) (h.isConnectionPath hB)
      rw [deriv_cutSection] at h1
      rw [show carrySection i _ y = _ from indicator_of_mem hy _]
      exact h1.congr_of_eventuallyEq (.of_forall fun s => indicator_of_mem hy _)
    · rw [show carrySection i _ y = _ from indicator_of_notMem hy _]
      exact (hasDerivAt_const t _).congr_of_eventuallyEq
        (.of_forall fun s => indicator_of_notMem hy _)
  deriv_add {A a b} hA ha hb := by
    rw [cutSection_add, S.deriv_add (h.isConnection hA) (h.isConnection ha) (h.isConnection hb),
      carrySection_add]
  deriv_smul {A a} c hA ha := by
    rw [cutSection_smul, S.deriv_smul c (h.isConnection hA) (h.isConnection ha), carrySection_smul]
  enorm_le {A} y hA := by
    by_cases hy : y ∈ i '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [carrySection_apply (h.subset hx)]
      exact (S.enorm_le x (h.isConnection hA)).trans (ENNReal.coe_le_coe.2 h.bound_le)
    · rw [carrySection_eq_zero (fun x hx => h.toFun_eq_zero hA hx) hy, enorm_zero]
      exact zero_le
  enorm_mul_sub_le {A B f} y hA hB hf := by
    by_cases hy : y ∈ i '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [carrySection_apply (h.subset hx), carrySection_apply (h.subset hx)]
      have h1 := S.enorm_mul_sub_le x (h.isConnection hA) (h.isConnection hB)
        (h.isSmooth_cutSection h.isIdentification hf)
      rw [(h.cut_eventuallyEq f hx).self_of_nhds] at h1
      refine h1.trans_eq (h.majorant_apply (fun z hz => congrArg (‖WithLp.toLp 2 ·‖ₑ)
        (funext fun k => ?_)) hx).symm
      rw [MetricBundle.deriv_congr_of_eventuallyEq (h.cut_eventuallyEq f hz),
        h.isIdentification.deriv_comp (h.subset hz) (hf.isDiffAt _),
        (h.cut_eventuallyEq f hz).self_of_nhds, (h.cut_eventuallyEq A hz).self_of_nhds,
        (h.cut_eventuallyEq B hz).self_of_nhds]
      rfl
    · rw [carrySection_eq_zero (fun x hx => h.toFun_eq_zero hA hx) hy,
        carrySection_eq_zero (fun x hx => h.toFun_eq_zero hB hx) hy]
      simp only [PiLp.zero_apply, mul_zero, zero_mul, sub_zero]
      exact enorm_zero.trans_le zero_le
  enorm_deriv_le {A a} y hA ha := by
    by_cases hy : y ∈ i '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [carrySection_apply (h.subset hx), h.majorant_norm _ a hx]
      exact S.enorm_deriv_le x (h.isConnection hA) (h.isConnection ha)
    · rw [carrySection_eq_zero (fun x hx => h.deriv_eq_zero hA ha hx) hy, enorm_zero]
      exact zero_le
  enorm_deriv_sub_le {A a b} y hA ha hb := by
    by_cases hy : y ∈ i '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [carrySection_apply (h.subset hx), carrySection_apply (h.subset hx),
        h.majorant_norm _ a hx, h.majorant_norm _ b hx, cutSection_add]
      exact S.enorm_deriv_sub_le x (h.isConnection hA) (h.isConnection ha) (h.isConnection hb)
    · rw [carrySection_eq_zero (fun x hx => h.deriv_eq_zero hA ha hx) hy,
        carrySection_eq_zero (fun x hx => h.deriv_eq_zero (hA.add hb) ha hx) hy, sub_zero,
        enorm_zero]
      exact zero_le
  enorm_secondDifference_le {A a b c} y hA ha hb hc := by
    by_cases hy : y ∈ i '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [carrySection_apply (h.subset hx), carrySection_apply (h.subset hx),
        carrySection_apply (h.subset hx), carrySection_apply (h.subset hx),
        h.majorant_norm _ a hx, h.majorant_norm _ b hx, h.majorant_norm _ c hx, cutSection_add,
        cutSection_add, cutSection_add]
      exact S.enorm_secondDifference_le x (h.isConnection hA) (h.isConnection ha)
        (h.isConnection hb) (h.isConnection hc)
    · rw [carrySection_eq_zero (fun x hx => h.deriv_eq_zero hA ha hx) hy,
        carrySection_eq_zero (fun x hx => h.deriv_eq_zero (hA.add hb) ha hx) hy,
        carrySection_eq_zero (fun x hx => h.deriv_eq_zero (hA.add hc) ha hx) hy,
        carrySection_eq_zero (fun x hx => h.deriv_eq_zero ((hA.add hb).add hc) ha hx) hy, sub_zero,
        sub_zero, add_zero, enorm_zero]
      exact zero_le
  measurable_majorant {f} hf := by
    rw [h.majorant_slice (g := carrySection ((OpenPartialHomeomorph.refl ℝ).prod i.symm) f)
      fun t x hx => (carrySection_prod f (t, x)).trans
        (indicator_of_mem (show x ∈ i.symm.target from h.subset hx) _)]
    exact (measurable_carrySection (S.measurable_majorant (measurable_carrySection hf))).indicator
      (measurable_snd h.isClosed_image_set.measurableSet)
  majorant_one_le y := by
    by_cases hy : y ∈ i '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [h.majorant_apply (fun _ _ => rfl) hx]
      exact (S.majorant_one_le x).trans (ENNReal.coe_le_coe.2 h.bound_le)
    · exact (indicator_of_notMem hy _).trans_le zero_le
  eLpNorm_six_le {a} ha := by
    have h1 := h.isConnection_cutLine ha
    have h2 := (h.exists_eLpNorm_orderSize_le h.isIdentification 1).choose_spec a ha
    rw [h.majorant_slice (f := fun p => ‖a p‖ₑ) fun t x hx =>
      (F.cylinder.forms.orderSize_zero _ _).trans (congrArg enorm (h.cutLine_apply a t hx))]
    refine (eLpNorm_indicator_le _).trans
      ((h.isIdentification.cylinder.toIsIdentification.symm.eLpNorm_indicator_comp_le subset_rfl
        (S.measurable_majorant (MetricBundle.measurable_orderSize 0 h1.1)) 6).trans
          ((S.eLpNorm_six_le h1).trans ((mul_le_mul_right h2 _).trans ?_)))
    rw [← mul_assoc, ← ENNReal.coe_mul]
    exact mul_le_mul_left
      (ENNReal.coe_le_coe.2 (mul_le_mul_right (le_add_of_nonneg_left zero_le) _)) _
  orderSize_le m := by
    obtain ⟨C, hC⟩ := S.orderSize_le m
    refine ⟨C, fun A t y R hA hR h1 => ?_⟩
    have hA' := h.isConnectionPath hA
    by_cases hy : y ∈ i '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      refine (QuaternionBundle.orderSize_path_carrySection h.isIdentification
        (S.isConnectionPath hA') m t (h.subset hx)).trans_le (hC _ t x R hA' hR fun k hk hkm => ?_)
      exact (h.majorant_apply (fun z hz => h.orderSize_cut hA k t hz) hx).ge.trans (h1 k hk hkm)
    · exact (h.orderSize_eq_zero m t (fun t x hx => h.toFun_eq_zero (hA.isConnection t) hx)
        hy).trans_le zero_le
  orderSize_deriv_le m := by
    obtain ⟨C, hC⟩ := S.orderSize_deriv_le m
    refine ⟨C, fun A a t y R B hA ha hR h1 h2 => ?_⟩
    have hA' := h.isConnectionPath hA
    have ha' := h.isConnectionPath ha
    by_cases hy : y ∈ i '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      refine (QuaternionBundle.orderSize_path_carrySection h.isIdentification
        (S.isConnectionPath_deriv hA' ha') m t (h.subset hx)).trans_le
          (hC _ _ t x R B hA' ha' hR (fun k hk hkm => ?_) fun k hk => ?_)
      · exact (h.majorant_apply (fun z hz => h.orderSize_cut hA k t hz) hx).ge.trans (h1 k hk hkm)
      · exact (h.majorant_apply (fun z hz => h.orderSize_cut ha k t hz) hx).ge.trans (h2 k hk)
    · exact (h.orderSize_eq_zero m t
        (fun t x hx => h.deriv_eq_zero (hA.isConnection t) (ha.isConnection t) hx) hy).trans_le
          zero_le

private theorem iteratedDeriv_eq (m : ℕ) (A a : N' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (y : N') :
    iteratedDeriv (m + 1) (fun s : ℝ => h.field.toFun (A + s • a) y) 0 =
      carrySection i (fun x => iteratedDeriv (m + 1)
        (fun s : ℝ => S.toFun (cutSection i θ A + s • cutSection i θ a) x) 0) y := by
  simp only [← cutSection_smul, ← cutSection_add]
  by_cases hy : y ∈ i.target
  · refine Eq.trans ?_ (indicator_of_mem hy _).symm
    exact congrArg (iteratedDeriv (m + 1) · 0) (funext fun s => indicator_of_mem hy _)
  · refine Eq.trans ?_ (indicator_of_notMem hy _).symm
    rw [show (fun s : ℝ => h.field.toFun (A + s • a) y) = fun _ => 0 from
      funext fun s => indicator_of_notMem hy _]
    simp

private theorem isSmoothTerm (hS : S.IsSmoothTerm) : h.field.IsSmoothTerm where
  isSmoothFamily hA hA' := h.isIdentification.forms.isSmoothFamily_carrySection
    (hS.isSmoothFamily (h.isSmoothFamily_cutSection h.isIdentification.forms hA)
      fun c => h.isConnection (hA' c)) h.isClosed_image_set h.subset
        fun c _ hx => h.toFun_eq_zero (hA' c) hx
  exists_iteratedDeriv_le m := by
    obtain ⟨C, hC⟩ := hS.exists_iteratedDeriv_le m
    refine ⟨C, fun A a y hA ha => ?_⟩
    rw [h.iteratedDeriv_eq]
    by_cases hy : y ∈ i '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [carrySection_apply (h.subset hx)]
      exact (hC _ _ x (h.isConnection hA) (h.isConnection ha)).trans_eq
        (congrArg (fun r => (C : ℝ≥0∞) * r ^ (m + 1)) (h.majorant_norm _ a hx).symm)
    · rw [carrySection_eq_zero (fun x hx => h.iteratedDeriv_eq_zero m hA ha hx) hy, enorm_zero]
      exact zero_le
  exists_gradient_iteratedDeriv_le m := by
    obtain ⟨C, hC⟩ := hS.exists_gradient_iteratedDeriv_le m
    refine ⟨C, fun A a t y hA ha => ?_⟩
    have hA' := h.isConnectionPath hA
    have ha' := h.isConnectionPath ha
    have h1 (p : ℝ × N') := (h.iteratedDeriv_eq m (A p.1) (a p.1) p.2).trans
      (carrySection_prod (fun p : ℝ × N => iteratedDeriv (m + 1)
        (fun s : ℝ => S.toFun (cutSection i θ (A p.1) + s • cutSection i θ (a p.1)) p.2) 0) p).symm
    have h2 := hS.isSmooth_iteratedDeriv hA' ha' (m + 1)
    simp only [h1]
    by_cases hy : y ∈ i '' K
    · obtain ⟨x, hx, rfl⟩ := hy
      refine (congrArg enorm (h.isIdentification.forms.cylinder.gradient_carrySection h2
        (x := (t, x)) ⟨mem_univ _, h.subset hx⟩)).trans_le ((hC _ _ t x hA' ha').trans_eq ?_)
      have h3 := h.majorant_norm _ (a t) hx
      exact congrArg₂ (fun r q => (C : ℝ≥0∞) * r ^ m * q) h3.symm (congrArg₂ (· + ·)
        (h.majorant_apply (fun z hz => h.orderSize_cut ha 1 t hz) hx).symm (congrArg₂ (· * ·)
          (h.majorant_apply (fun z hz => h.orderSize_cut hA 1 t hz) hx).symm h3.symm))
    · rw [MetricBundle.gradient_eq_zero_of_notMem_tsupport, enorm_zero]
      · exact zero_le
      · refine notMem_tsupport_iff_eventuallyEq.2 ?_
        filter_upwards [(h.isClosed_image_set.isOpen_compl.preimage continuous_snd).mem_nhds hy]
          with p hp
        rw [carrySection_prod]
        exact carrySection_eq_zero (fun x hx => h.iteratedDeriv_eq_zero m (hA.isConnection p.1)
          (ha.isConnection p.1) hx) hp
  exists_majorant_le := by
    obtain ⟨C, hC⟩ := hS.exists_majorant_le
    obtain ⟨D, hD⟩ := h.exists_eLpNorm_orderSize_le h.isIdentification 2
    refine ⟨C * D, fun a p ha => ?_⟩
    by_cases hp : p.2 ∈ i '' K
    · obtain ⟨x, hx, hxp⟩ := hp
      rw [← hxp, ENNReal.coe_mul, mul_assoc]
      exact (h.majorant_apply (f := fun y => ‖a (p.1, y)‖ₑ)
        (fun z hz => congrArg enorm (h.cutLine_apply a p.1 hz)) hx).trans_le
          ((hC _ (p.1, x) (h.isConnection_cutLine ha)).trans
            (mul_le_mul_right (hD a ha) _))
    · exact (indicator_of_notMem hp _).trans_le zero_le

variable [T2Space N']

/-- The term on the other orbifold. -/
private def term : SliceTerm F' :=
  have hd {A : ℝ → N' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (t : ℝ) (hA : F'.IsConnectionPath A) :
      HasDerivAt (fun s => S.function (cutSection i θ (A s)))
        (∫ y, ⟪h.field.toFun (A t) y, _root_.deriv (fun s => A s y) t⟫ ∂T'.volume) t := by
    refine (S.hasDerivAt_function t (h.isConnectionPath hA)).congr_deriv ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx => by
        rw [h.toFun_eq_zero (hA.isConnection t) hx, inner_zero_left],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := i '' K) fun y hy => by
        rw [show h.field.toFun (A t) y = 0 from
          carrySection_eq_zero (fun x hx => h.toFun_eq_zero (hA.isConnection t) hx) hy,
          inner_zero_left], h.isIdentification.toIsIdentification.setIntegral_image h.subset]
    refine setIntegral_congr_fun h.isClosed.measurableSet fun x hx => ?_
    have h1 (s : ℝ) : cutSection i θ (A s) x = A s (i x) :=
      (h.cut_eventuallyEq (A s) hx).self_of_nhds
    simp only [h1]
    exact congrArg (⟪·, _⟫) (carrySection_apply (h.subset hx)).symm
  have hb {A : N' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F'.IsConnection A) :
      |S.function (cutSection i θ A)| ≤ h.bound :=
    (S.abs_function_le (h.isConnection hA)).trans (NNReal.coe_le_coe.2 h.bound_le)
  { h.field with
    function := fun A => S.function (cutSection i θ A)
    abs_function_le := hb
    function_gaugeTransform := h.field.apply_gaugeTransform hb hd
    hasDerivAt_function := hd }

end IsCarrier

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N'] [BorelSpace N']

/-- The slice term `S'` is the term `S`, carried over by the map `i`: they only depend on the
connections on a closed set and on its image, and there they agree. -/
structure SliceTerm.IsCarried (S : SliceTerm F) (S' : SliceTerm F') (i : OpenPartialHomeomorph N N')
    (K : Set N) : Prop where
  isClosed : IsClosed K
  subset : K ⊆ i.source
  dependsOn : DependsOn S.majorant.toFun K
  dependsOn_image : DependsOn S'.majorant.toFun (i '' K)
  function_eq {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A' : N' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    F.IsConnection A → F'.IsConnection A' → (∀ x ∈ K, A' (i x) = A x) →
      S'.function A' = S.function A
  toFun_eq {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A' : N' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    F.IsConnection A → F'.IsConnection A' → (∀ x ∈ K, A' (i x) = A x) →
      ∀ x ∈ i.source, S'.toFun A' (i x) = S.toFun A x

namespace SliceTerm.IsCarried

variable {S : SliceTerm F} {S' : SliceTerm F'} (h : S.IsCarried S' i K)
  {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A' a' : N' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
include h

/-- The derivatives of the gradients agree. -/
theorem deriv_eq (hA : F.IsConnection A) (ha : F.IsConnection a) (hA' : F'.IsConnection A')
    (ha' : F'.IsConnection a') (h1 : ∀ x ∈ K, A' (i x) = A x) (h2 : ∀ x ∈ K, a' (i x) = a x) {x : N}
    (hx : x ∈ i.source) : S'.deriv A' a' (i x) = S.deriv A a x :=
  (S'.hasDerivAt_line hA' ha' (i x)).unique <|
    (S.hasDerivAt_line hA ha x).congr_of_eventuallyEq (.of_forall fun s =>
      h.toFun_eq (hA.add (ha.const_smul s)) (hA'.add (ha'.const_smul s))
        (fun y hy => by simp [h1 y hy, h2 y hy]) x hx)

theorem isClosed_image [CompactSpace N] [T2Space N'] : IsClosed (i '' K) :=
  (h.isClosed.isCompact.image_of_continuousOn (i.continuousOn.mono h.subset)).isClosed

end SliceTerm.IsCarried

variable [I.Boundaryless] [I'.Boundaryless] [CompactSpace N] [T2Space N] [CompactSpace N']
  [T2Space N']

/-- **Perturbations of the Chern-Simons function** are carried along identifications, if they only
depend on the connections on a closed part. -/
theorem SliceTerm.exists_isCarried (S : SliceTerm F) (hi : F.IsIdentification F'.toMetricBundle i)
    (hK : IsClosed K) (hKi : K ⊆ i.source) (hS : DependsOn S.majorant.toFun K) :
    ∃ S' : SliceTerm F', S.IsCarried S' i K ∧ (S.IsSmoothTerm → S'.IsSmoothTerm) := by
  have hK' : IsClosed (i '' K) :=
    (hK.isCompact.image_of_continuousOn (i.continuousOn.mono hKi)).isClosed
  obtain ⟨θ, hθ, h1⟩ := exists_isCutoff (I' := I') hK hKi
  have h : IsCarrier S F' i K θ := ⟨hθ, hi, hK, hKi, hK', hS, h1⟩
  refine ⟨h.term, ⟨hK, hKi, hS, fun f g hfg => ?_, fun {A A'} hA hA' h1 => ?_,
    fun {A A'} hA hA' h1 x hx => ?_⟩, h.isSmoothTerm⟩
  · exact congrArg (fun u => (i '' K).indicator (S.majorant.toFun u ∘ i.symm))
      (indicator_congr fun x hx => hfg _ (mem_image_of_mem i hx))
  · exact S.function_congr hK hS (h.isConnection hA') hA fun x hx =>
      (h.cut_eventuallyEq A' hx).self_of_nhds.trans (h1 x hx)
  · exact (carrySection_apply hx).trans (congrFun (toFun_congr_of_dependsOn hS (h.isConnection hA')
      hA fun x hx => (h.cut_eventuallyEq A' hx).self_of_nhds.trans (h1 x hx)) x)

end FurtherProofs.Orbifold
