/-
Regular solutions over a family of cobordisms are regular solutions over an orbifold.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.FramingIndex
import Canon.Lemmas.InstantonFloer.GaugeClass
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoincidingSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FunctionParts
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrderZero
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismLinearised
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismOperator
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyReading
import Canon.Lemmas.FurtherProofs.SingularSigns.Framings
import Canon.Lemmas.InstantonFloer.ConnectionClass

/-!
# Regular solutions over families of cobordisms

A solution over a family of cobordisms with translated pieces is a solution of a family of equations
over the orbifold of one of the cobordisms.  The dimensions agree.  If the variation of the
equations along the translations is the derivative of the family over the orbifold, up to values of
the linearised equations, then regular solutions correspond to regular ones.

## Main results

* `FurtherProofs.Orbifold.IsFamilyReading.term_congr`: the perturbation only depends on the
  connection at the same time.
* `FurtherProofs.Orbifold.IsFamilyReading.isOperator`: the linearised equations.
* `FurtherProofs.Orbifold.IsFamilyReading.hasDimension_iff`: **the dimension.**
* `FurtherProofs.Orbifold.IsFamilyReading.isRegular_iff`: **regular solutions.**
* `FurtherProofs.Orbifold.IsFamilyReading.isIsolated_iff`: **isolated solutions.**
-/

open scoped Manifold ContDiff NNReal Quaternion Topology
open Function Set Filter SingularInstanton TranslationFamily MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open FloerAnalysis.Orientation (Realisation)
open InstantonKnot (ImaginaryForm formMap readPath readValue scalarPart scalarPart_apply timeSlice)

set_option maxSynthPendingDepth 3

/-- Pairs without a two-form. -/
theorem scalarPart_readValue {N : Type*} {R : Gram4} {p : N → ℝ × ℍ[ℝ]} {w : PairPath}
    {y : N} (hw : ∀ a, (w (p y).1).2 a (p y).2 = 0) :
    scalarPart (readValue R p w y) = readValue R p w y := by
  rw [scalarPart_apply]
  refine PiLp.ext (Fin.cases rfl fun i => ?_)
  simp [readValue, hw]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {R : Gram4} {r : X → ℝ × ℍ[ℝ]}

/-- **The index** of the linearised equations over a cobordism is that of the operator over the
orbifold. -/
theorem BordismSpaces.IsOperator.hasIndex_iff [MeasurableSpace X] [BorelSpace X]
    {V : ℝ → Set ℍ[ℝ]} {G : Gram4} {𝒮 : BordismSpaces F V G R r}
    {hr : T.IsExponent fun x => (r x).1} {P : ℝ → Form → Form} {A : PairPath}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (h : 𝒮.IsOperator hr (cobordismOperator V G P A) L) (hL : L.IsFredholm) {d : ℤ} :
    HasIndex V G P A d ↔ L.toLinearMap.index = d := by
  have h1 := h.realises 0
  rw [QuaternionBundle.withWeight_zero hr] at h1
  rw [HasIndex, h.domain_eq, ← 𝒮.coe_values]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact Realisation.index_eq_of_isFraming _ h1 hL hb
  · rintro rfl
    obtain ⟨b, hb, -⟩ := Realisation.exists_isFraming_of_dense h1 hL (Ψ := univ)
      ((𝒮.realisation 0).denseRange_tgt.mono (range_subset_iff.2 fun f => ⟨f, mem_univ _, rfl⟩))
      subset_rfl (𝒮.realisation 0).forms_separate
    exact ⟨b, hb, (Realisation.index_eq_of_isFraming _ h1 hL hb).symm⟩

variable [I.Boundaryless] [T2Space X]

/-- **A static slab** is the whole orbifold at its times. -/
theorem IsStaticSlab.exists_eq {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {A₀ : PairPath}
    (h : IsCobordism W G A₀ R F r) {t₀ : ℝ} {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {g : Gram}
    {M : Form} {R' : Gram} {ρ : N.Slice → ℍ[ℝ]} {c : OpenPartialHomeomorph (ℝ × N.Slice) X}
    {u : ℝ × N.Slice → ℍ[ℝ]} {U : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : ℝ × N.Slice → FormSpace}
    (hs : IsStaticSlab F r t₀ N V g M R' ρ c u U b) (hW : ∀ᶠ t in 𝓝 t₀, W t = V) :
    ∀ᶠ t in 𝓝 t₀, ∀ x, (r x).1 = t → ∃ y, c (t, y) = x := by
  have h0 : Dense {x : X | (r x).2 ∈ W (r x).1} := by
    refine ((isOpenQuotientMap_proj I X).surjective.denseRange.dense_image
      continuous_proj h.dense).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  obtain ⟨J, hJ, hJO, hJc⟩ := local_compact_nhds (hs.mem_source.and hW)
  filter_upwards [interior_mem_nhds.2 hJ] with t ht x hx
  have h1 : IsCompact (c '' (J ×ˢ univ)) := (hJc.prod isCompact_univ).image_of_continuousOn
    (c.continuousOn.mono fun p hp => (hJO hp.1).1 p.2)
  have h2 : {x | (r x).1 ∈ interior J} ∩ {x : X | (r x).2 ∈ W (r x).1} ⊆ c '' (J ×ˢ univ) := by
    rintro z ⟨hz, hz'⟩
    have h3 := hJO (interior_subset hz)
    obtain ⟨y, hy⟩ := hs.isSphere.subset_range (h3.2.subset hz')
    exact ⟨((r z).1, y), ⟨interior_subset hz, mem_univ y⟩,
      h.injective ((hs.apply_eq (h3.1 y)).trans (Prod.ext rfl hy))⟩
  obtain ⟨⟨s, y⟩, hs', rfl⟩ := h1.isClosed.closure_subset_iff.2 h2
    (h0.open_subset_closure_inter (isOpen_interior.preimage (continuous_fst.comp h.continuous))
      (show (r x).1 ∈ interior J by rwa [hx]))
  rw [hs.apply_eq ((hJO hs'.1).1 y)] at hx
  exact ⟨y, hx ▸ rfl⟩

variable [MeasurableSpace X] [BorelSpace X] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {n : ℕ} {K : Finset (Fin n)} {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin n → ℝ) → Gram4}
  {A₀ : (Fin n → ℝ) → PairPath} {P : (Fin n → ℝ) → ℝ → Form → Form} {χ : Fin n → ℍ[ℝ] → ℝ}
  {τ : parameterSpace K} {e : parameterSpace K ≃L[ℝ] Λ} {Q : Family F Λ} {θ : Λ → X → ℝ}

namespace IsFamilyReading

omit [I.Boundaryless] [T2Space X] in
/-- The metric at the parameter `τ` is that of the orbifold. -/
theorem metric_eq (hQ : IsFamilyReading W G P χ τ r e Q θ) : Q.metric (e τ) = 1 := by
  have h := funext hQ.metric_eq_one
  revert h
  cases Q.metric (e τ)
  rintro rfl
  rfl

variable (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r) (hQ : IsFamilyReading W G P χ τ r e Q θ)
include h hQ

/-- At the parameter `τ` the perturbation at a point only depends on the connection at the time of
this point. -/
theorem term_congr ⦃a a' : X → FormSpace⦄ (ha : F.IsConnection a) (ha' : F.IsConnection a') ⦃x : X⦄
    (hx : ∀ y, (r y).1 = (r x).1 → a y = a' y) : Q.term (e τ) a x = Q.term (e τ) a' x := by
  rcases hQ.isStaticTerm (r x).1 with ⟨-, h1⟩ | ⟨N, V, g, M, R', ρ, c, u, U, b, f, S, hs, ht⟩
  · have h2 := h1.self_of_nhds
    rw [h2 a ha x rfl, h2 a' ha' x rfl]
  · have h1 : ∀ᶠ t in 𝓝 (r x).1, W τ t = V :=
      (Continuous.prodMk_right τ).continuousAt.eventually ht.slice_eq
    obtain ⟨y, hy⟩ := (hs.exists_eq h h1).self_of_nhds x rfl
    have h2 := ht.familyTerm_eq.self_of_nhds
    have h3 : timeSlice (fun p => formMap 1 (U p).symm (a (c p)) + b p) (r x).1 =
        timeSlice (fun p => formMap 1 (U p).symm (a' (c p)) + b p) (r x).1 := funext fun y => by
      have h4 := hx (c ((r x).1, y))
        (Prod.ext_iff.1 (hs.apply_eq (hs.mem_source.self_of_nhds y))).1
      simp only [timeSlice, h4]
    rw [← hy, h2 a ha y, h2 a' ha' y, h3]

variable {κ : Type*} [Finite κ] {N : κ → SliceDatum (𝓡 3)} {ς c : κ → ℝ} {Z : F.Ends N ς}
  (hr : Z.IsClock (fun x => (r x).1) c) {a : X → FormSpace} {A : PairPath}
  (hP : IsPathTermOf F (W τ) R (A₀ τ) r (P τ) (Q.term (e τ)))
  (hA : ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r (A - A₀ τ) x)
include hP hA

/-- The linearised equations at the parameter `τ` are those of the cobordism there. -/
theorem isReadAs_operator (Y : F.Ends N ς) (ha : F.theory.IsField a) :
    IsReadAs F (W τ) (G τ) R r (cobordismOperator (W τ) (G τ) (P τ) A) (Q.operator (e τ) a) := by
  have : FiniteDimensional ℝ Λ := e.toLinearEquiv.finiteDimensional
  obtain ⟨C, hC⟩ := Y.exists_isEmbedded
  have h1 := h.isReadAs_operator hC (Q := Q.comp (f := fun _ : Unit => e τ) contDiff_const)
    hQ.metric_eq hP ha hA
  rwa [(Q.agreesAt_comp contDiff_const ()).coincidesAt.operator_eq hC] at h1

/-- **The linearised equations** at the parameter `τ`. -/
theorem isOperator (𝒮 : BordismSpaces F (W τ) (G τ) R r) (ha : F.theory.IsField a) :
    𝒮.IsOperator hr.isExponent (cobordismOperator (W τ) (G τ) (P τ) A) (Q.operator (e τ) a) := by
  have : FiniteDimensional ℝ Λ := e.toLinearEquiv.finiteDimensional
  obtain ⟨C, hC⟩ := Z.exists_isEmbedded
  obtain ⟨B, hB, h1⟩ := Family.exists_operator_eq_diracOperator hC hQ.metric_eq (hQ.term_congr h) ha
  have h2 := hQ.isReadAs_operator h hP hA Z ha
  rw [h1] at h2 ⊢
  exact 𝒮.isOperator h hr hB h2

variable (hZ : Q.IsCylindrical Z) (hN : ∀ k, (N k).term.IsRegular)
  {x : ∀ k, (N k).CriticalClass} (hx : a ∈ Z.withLimits x)
include hr hZ hN hx

/-- **The dimension** at a solution over the family of cobordisms and over the orbifold. -/
theorem hasDimension_iff (ha : F.theory.IsField a) {d : ℤ} :
    HasDimension K W G P τ A d ↔ (Q.problem fun _ _ => ()).HasDimension (e τ, a) d := by
  have : FiniteDimensional ℝ Λ := e.toLinearEquiv.finiteDimensional
  have := Fintype.ofFinite κ
  obtain ⟨C, hC⟩ := Z.exists_isEmbedded
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  obtain ⟨L, hL, h1⟩ := Q.exists_operator_eq (e τ) ha hC
  have h2 := QuaternionBundle.Ends.isFredholm_operator_of_mem_withLimits hZ hN (l := e τ)
    (fun x => by rw [hQ.metric_eq_one]; exact .one) ha hx
  obtain ⟨h3, h4⟩ := InstantonKnot.isFredholm_of_fst_comp_inr h2 fun J => (h1 J).symm
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_zero_of_subsingleton (M := Unit)] at h4
  rw [HasDimension, (hQ.isOperator h hr hP hA 𝒮 ha).hasIndex_iff h2]
  refine ⟨fun h5 => ⟨L, hL, h3, h4.trans (by rw [h5]; simp)⟩, fun ⟨L', hL', _, h5⟩ => ?_⟩
  have h6 := h4.symm.trans ((congrArg (fun L => L.toLinearMap.index) (hL.eq hL')).trans h5)
  simpa [eq_sub_iff_add_eq] using h6

variable [ConnectedSpace X] [Nonempty κ] [∀ k, Nonempty (N k).Slice]
  (ha : (Q.problem fun _ _ => ()).IsSolution (e τ, a)) {𝒮 : BordismSpaces F (W τ) (G τ) R r}
  (hd : ∀ t k, ∀ y ∈ W τ t, DifferentiableAt ℝ (familyEquation K G P χ τ A t k y) 0)
  (hm : ∀ v, AEStronglyMeasurable (valueAt (variationField K W G P χ τ A v)) cylinderMeasure)
  (hv : ∀ v, ∃ hv : toClass (variationField K W G P χ τ A v) ∈ 𝒮.values 0,
    ∀ L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit,
      (Q.problem fun _ _ => ()).IsLinearization (e τ, a) L →
        ∃ J, (L (e v, 0)).1 = (𝒮.realisation 0).tgt ⟨_, hv⟩ + Q.operator (e τ) a J)
  {hK : K.Nonempty} {n₁ n₀ : ℕ} {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} (hf : IsFamilyBetween K hK W G P A₀ a₁ a₀)
  (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
  (hS : IsSolution K hK W G P A₀ a₁ a₀ τ β₁ β₀ A)
include ha hd hm hv hf hβ₁ hβ₀ hS

/-- **Regular solutions** over the family of cobordisms and over the orbifold. -/
theorem isRegular_iff : IsRegular K hK W G P A₀ χ a₁ a₀ τ β₁ β₀ A ↔
    ∃ L, (Q.problem fun _ _ => ()).IsLinearization (e τ, a) L ∧ Surjective L := by
  have : FiniteDimensional ℝ Λ := e.toLinearEquiv.finiteDimensional
  have := Fintype.ofFinite κ
  obtain ⟨C, hC⟩ := Z.exists_isEmbedded
  obtain ⟨L, hL, h1⟩ := Q.exists_operator_eq (e τ) ha.isField hC
  have hO := hQ.isOperator h hr hP hA 𝒮 ha.isField
  have hR := hO.realises 0
  rw [QuaternionBundle.withWeight_zero hr.isExponent] at hR
  have h2 (v : parameterSpace K) : toClass (variationField K W G P χ τ A v) =ᵐ[cylinderMeasure]
      valueAt (variationField K W G P χ τ A v) := by
    rw [toClass, dif_pos (hm v)]
    exact AEEqFun.coeFn_mk _ _
  choose hv hJ using hv
  choose J hJ using fun v => hJ v L hL
  have h3 (v : parameterSpace K) (I : F.imaginaryForms.jets) :
      (L (e v, I)).1 = (𝒮.realisation 0).tgt ⟨_, hv v⟩ + Q.operator (e τ) a (J v + I) := by
    rw [map_add, ← add_assoc, ← hJ, h1, ← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero,
      zero_add]
  constructor
  · rintro ⟨-, -, -, -, hs⟩
    have h4 : IsClosed (range L) := (InstantonKnot.isFredholm_of_fst_comp_inr
      (QuaternionBundle.Ends.isFredholm_operator_of_mem_withLimits hZ hN (l := e τ)
        (fun x => by rw [hQ.metric_eq_one]; exact .one) ha.isField hx)
          fun J => (h1 J).symm).1.closedComplemented_range.isClosed
    have h5 (f : 𝒮.values 0) : ((𝒮.realisation 0).tgt f, ()) ∈ range L := by
      obtain ⟨u, hu, v, huv⟩ := hs f ((𝒮.coe_values 0).subset f.2)
      rw [hO.domain_eq] at hu
      set w₁ := (cobordismSpaces (W τ) (G τ)).extend (cobordismOperator (W τ) (G τ) (P τ) A) 0 u
      set w₂ := toClass (variationField K W G P χ τ A v)
      have h6 : ∀ᵐ p ∂cylinderMeasure, ((f - w₁ - w₂ : SectionClass) p).2 = 0 := by
        filter_upwards [huv, h2 v, AEEqFun.coeFn_sub (f : SectionClass) w₁,
          AEEqFun.coeFn_sub (f - w₁ : SectionClass) w₂] with p h7 h8 h9 h10
        rw [h10, Pi.sub_apply, h9, Pi.sub_apply, h8, Prod.snd_sub, Prod.snd_sub, ← h7,
          add_sub_cancel_left, sub_self]
      obtain ⟨I, hI⟩ := Family.exists_operator_eq_of_scalarPart hZ hQ.metric_eq_one hN ha hx
        (y := (𝒮.realisation 0).tgt (f - ⟨_, hR.mapsTo ⟨u, hu⟩⟩ - ⟨_, hv v⟩)) <| by
          filter_upwards [𝒮.toForm_tgt 0 (f - ⟨_, hR.mapsTo ⟨u, hu⟩⟩ - ⟨_, hv v⟩),
            h.isVolume.quasiMeasurePreserving.ae h6] with x h7 h8
          rw [h7, map_smul]
          exact congrArg _ (scalarPart_readValue fun a => congrFun h8 a)
      refine ⟨(e v, I + (𝒮.realisation 0).emb ⟨u, hu⟩ - J v), Prod.ext ?_ rfl⟩
      rw [h3, add_sub_cancel, map_add, hI, hR.comm, ← map_add, ← map_add]
      exact congrArg _ (by abel)
    exact ⟨L, hL, fun y => (𝒮.realisation 0).denseRange_tgt.induction_on
      (p := fun y => (y, ()) ∈ range L) y.1 (h4.preimage (by fun_prop)) h5⟩
  · rintro ⟨L', hL', hs'⟩
    have hs : Surjective L := hL'.eq hL ▸ hs'
    refine ⟨Supplements.InstantonFamilies.mem_moduliSpace hf hβ₁ hβ₀ hS, hS,
      hQ.isTrivialisation, hd, fun w hw => ?_⟩
    have hw' : w ∈ 𝒮.values 0 := (𝒮.coe_values 0).superset hw
    obtain ⟨⟨l, I⟩, hl⟩ := hs ((𝒮.realisation 0).tgt ⟨w, hw'⟩, ())
    obtain ⟨v, rfl⟩ := e.surjective l
    obtain ⟨u, hu⟩ := 𝒮.surjective_emb 0 (J v + I)
    have h4 : (⟨w, hw'⟩ : 𝒮.values 0) = ⟨_, hv v⟩ + ⟨_, hR.mapsTo u⟩ :=
      (𝒮.realisation 0).tgt_injective (by rw [map_add, ← hR.comm u, hu, ← h3, hl])
    refine ⟨u, (hO.domain_eq 0).superset u.2, v, ?_⟩
    filter_upwards [AEEqFun.coeFn_add (toClass (variationField K W G P χ τ A v))
      ((cobordismSpaces (W τ) (G τ)).extend (cobordismOperator (W τ) (G τ) (P τ) A) 0 u), h2 v]
      with p h5 h6
    rw [show w = _ from congrArg Subtype.val h4]
    refine Eq.trans ?_ (congrArg Prod.snd h5).symm
    rw [Pi.add_apply, h6, Prod.snd_add, add_comm]

/-- **Isolated solutions** over the family of cobordisms are the regular ones over the orbifold. -/
theorem isIsolated_iff : IsIsolated K hK W G P A₀ χ a₁ a₀ τ β₁ β₀ A ↔
    (Q.problem fun _ _ => ()).IsRegular (e τ, a) := by
  have : FiniteDimensional ℝ Λ := e.toLinearEquiv.finiteDimensional
  have : CompleteSpace Λ := FiniteDimensional.complete ℝ Λ
  rw [IsIsolated, hQ.isRegular_iff h hr hP hA hZ hN hx ha hd hm hv hf hβ₁ hβ₀ hS,
    hQ.hasDimension_iff h hr hP hA hZ hN hx ha.isField]
  refine ⟨fun ⟨⟨L, hL, hs⟩, h1⟩ => ?_, fun h1 => ⟨h1.imp fun L hL => hL.imp_right fun h2 =>
    h2.bijective.surjective, h1.hasDimension⟩⟩
  refine Problem.IsRegularTo.isRegular (K := {(e τ, a)}) (k := 0) ?_ ⟨ha, rfl⟩ h1 le_rfl
  rintro _ ⟨-, rfl⟩ L' hL' - -
  rwa [hL'.eq hL]

end IsFamilyReading

end FurtherProofs.Orbifold
