/-
The singular instanton complex as the complex of a slice.
-/
import Canon.Lemmas.InstantonFloer.TangentFieldExists
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Homology
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalDegrees
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.RegularVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.NormalPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TangentPath
import Canon.Lemmas.FurtherProofs.SingularCobordism.Ends
import Canon.Lemmas.FurtherProofs.SingularForms.ExistsData
import Canon.Lemmas.FurtherProofs.SingularForms.Orbits
import Canon.Lemmas.FurtherProofs.SingularForms.RegularSlice
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm
import Canon.Lemmas.FurtherProofs.SingularSigns.Oriented

/-!
# The complex of a link with an arc

The singular instanton complex of a link with an arc is the complex of a slice: the orbifold of the
link.  Its generators are the classes of critical connections, and its differential counts the
trajectories of index one.

## Main results

* `FurtherProofs.Orbifold.IsSphere.exists_isFraming_iff`: **the index** of a trajectory.
* `FurtherProofs.Orbifold.IsSphere.exists_isCountedBy`: **the numbers of trajectories**.
* `FurtherProofs.Orbifold.exists_presents_isCountedBy`: **the generators and the differential**
  for a tame perturbation.
* `FurtherProofs.Orbifold.exists_presents`: **the complex of a link with an arc**.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (lineSign pathForm)
open OrbifoldSpace

set_option maxSynthPendingDepth 3

/-- The numbers of trajectories between different classes are unique. -/
theorem SliceDatum.IsCount.eq_of_ne {N : SliceDatum (𝓡 3)} {o : N.Signs}
    {n n' : N.CriticalClass → N.CriticalClass → ℤ} (h : SliceDatum.IsCount o n)
    (h' : SliceDatum.IsCount o n') {s t : N.CriticalClass} {S : SliceTerm N.bundle}
    (hS : N.IsClock S t) (hst : s ≠ t) : n s t = n' s t := by
  obtain ⟨ρ, h1, h2⟩ := ((h.outgoing hS.isIndicator).and (h'.outgoing hS.isIndicator)).exists
  have h3 := (h1 ρ ⟨by linarith, by linarith⟩ (ρ + 1) (lt_add_one ρ) s t).2
  have h4 := (h2 ρ ⟨by linarith, by linarith⟩ (ρ + 1) (lt_add_one ρ) s t).2
  have h5 := h3.symm.trans h4
  simpa [hst] using h5

/-- Orientations in normal form for the last one-form of a path are so for the first one. -/
private theorem SliceDatum.exists_isNormal_of_path {N : SliceDatum (𝓡 3)} (hN : N.term.IsRegular)
    {f : Icc (0 : ℝ) 1 → N.UnitForm} (h : Continuous fun s => (f s).product)
    (h' : Continuous fun s => (f s).jetStructure) {o : N.Signs}
    (ho : ∃ σ, N.IsNormal (f ⟨1, by simp⟩) o σ) : ∃ σ, N.IsNormal (f ⟨0, by simp⟩) o σ := by
  have h0 : unitInterval.symm ⟨0, by simp⟩ = ⟨1, by simp⟩ := Subtype.ext (sub_zero _)
  have h1 : unitInterval.symm ⟨1, by simp⟩ = ⟨0, by simp⟩ := Subtype.ext (sub_self _)
  rw [← h0] at ho
  rw [← h1]
  obtain ⟨σ, hσ⟩ := ho
  exact (IsNormal.exists_of_path hN (f := f ∘ unitInterval.symm)
    (h.comp unitInterval.continuous_symm) (h'.comp unitInterval.continuous_symm) hσ).imp
      fun _ h => h.1

/-- The signs of all framings of the critical points of one class may be changed. -/
theorem _root_.SingularInstanton.IsOriented.mul_sign {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form}
    {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {θ : Form} {C : Type} {cls : Form → C}
    {σ₀ : Border PairPath PairPath → ℤ} {σ : Form → Border PairPath PairPath → ℤ}
    (h : IsOriented V G A₀ f w θ cls σ₀ σ) {χ : C → ℤ} (hχ : ∀ s, IsUnit (χ s)) :
    IsOriented V G A₀ f w θ cls σ₀ fun β b => χ (cls β) * σ β b where
  __ := h
  isUnit hβ ho := (hχ _).mul (h.isUnit hβ ho)
  hasRelSign {β o u} hβ ho hu := by
    have h1 : χ (cls β) * σ β o * (χ (cls β) * σ β u) = σ β o * σ β u := by
      linear_combination σ β o * σ β u * Int.isUnit_mul_self (hχ (cls β))
    exact h1 ▸ h.hasRelSign hβ ho hu
  transport {β β' g o} hβ hβ' hg hgβ ho := by
    obtain ⟨h1, h2⟩ := h.transport hβ hβ' hg hgβ ho
    rw [(h.cls_eq_iff hβ hβ').2 ⟨g, hg, hgβ⟩, h2]
    exact ⟨h1, rfl⟩

private theorem isUnit_neg_lineSign : IsUnit (-lineSign) := by
  rw [IsUnit.neg_iff, Int.isUnit_iff]
  exact InstantonKnot.lineSign_eq_one_or

namespace IsSphere

section

variable {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)] {V : Set ℍ[ℝ]} {G R : Gram}
  {A₀ : Form} {r : N.Slice → ℍ[ℝ]}

/-- The orbits of singular connections tell those of paths over the orbifold apart. -/
theorem isOrbitMap (h : IsSphere V G A₀ R N.bundle r) : N.IsOrbitMap fun a =>
    trajectoryOrbit V fun t => A₀ + ofForm V R r (a t) := by
  intro a a' ha ha'
  rw [h.trajectoryOrbit_eq_iff (fun t => h.add_ofForm_mem (ha.isConnection t))
    fun t => h.add_ofForm_mem (ha'.isConnection t)]
  simp only [add_sub_cancel_left, h.toForm_ofForm (ha.isConnection _),
    h.toForm_ofForm (ha'.isConnection _), funext_iff]

/-- The orbit of a path of singular connections, from its forms over the orbifold. -/
theorem trajectoryOrbit_ofForm_toForm (h : IsSphere V G A₀ R N.bundle r) {A : ℝ → Form}
    (hA : ∀ t, A t ∈ configurationSpace V G A₀) :
    (trajectoryOrbit V fun t => A₀ + ofForm V R r (toForm V R r N.bundle (A t - A₀))) =
      trajectoryOrbit V A := by
  have h1 (t : ℝ) := h.isConnection_toForm (hA t)
  refine (h.trajectoryOrbit_eq_iff (fun t => h.add_ofForm_mem (h1 t)) hA).2
    ⟨1, one_mem _, 0, fun t => ?_⟩
  rw [add_zero, add_sub_cancel_left, h.toForm_ofForm (h1 t), QuaternionBundle.gaugeTransform_one]

end

variable {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice] [CompactSpace (Cover (𝓡 3) N.Slice)]
  {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : SimpleFunction}
  {j : OpenPartialHomeomorph N.Slice (ConeSphere ζ)} {G R : Gram} {A₀ : Form} {f : Form → ℝ}
  (hζ : IsDefiningFunction Γ ζ.toFun) (hj : ∀ x, ∃ e, IsLift (I := 𝓡 3) (I' := 𝓡 3) j x e)
  (h : IsSphere Γ.complement G A₀ R N.bundle fun x => (j x).1)
  (hf : IsTermOf Γ.complement R (fun x => (j x).1) G A₀ f N.term) (hN : N.term.IsRegular)

include hζ hj h hf hN

/-- **The framings of a trajectory** have the index of the linearised equation over the orbifold. -/
theorem exists_isFraming_iff {α β : Form} (hα : α ∈ criticalSet Γ.complement G A₀ f)
    (hβ : β ∈ criticalSet Γ.complement G A₀ f) {A : ℝ → Form}
    (hA : IsFlowLine Γ.complement G A₀ f α β A) (k : ℤ) :
    (∃ b : Border PairPath PairPath, (b.n : ℤ) - b.m = k ∧
      (cylinderData Γ.complement G).IsFraming (linearizedOperator Γ.complement G f A) b) ↔
        (N.operator (pathForm fun t => toForm Γ.complement R (fun x => (j x).1) N.bundle
          (A t - A₀))).toLinearMap.index = k := by
  obtain ⟨J⟩ := nonempty_tangentField Γ.link
  obtain ⟨u, -, hu, -⟩ := SliceDatum.exists_unitForm_readField hζ hj h J
  obtain ⟨𝒮, h𝒮⟩ := h.exists_weightedSpaces
  obtain ⟨⟨b, hb⟩, h1⟩ := h𝒮.index_eq h hf hN
    (h.isReading.smoothOn_unitField (fun q hq => (h.eq_inter_sphere.le hq).2) J) hu hα hβ hA
  exact ⟨fun ⟨b, hk, hb⟩ => (h1 b hb).symm.trans hk, fun hk => ⟨b, (h1 b hb).trans hk, hb⟩⟩

variable {cls : Form → N.CriticalClass} (hcls : ∀ β ∈ criticalSet Γ.complement G A₀ f,
  ∀ X : {B // N.term.IsCritical B},
    X.1 = toForm Γ.complement R (fun x => (j x).1) N.bundle (β - A₀) → cls β = ⟦X⟧)

include hcls

/-- A trajectory of index one of singular connections is one over the orbifold. -/
private theorem mem_isolatedTrajectories {s t : N.CriticalClass} {α β : Form} {A : ℝ → Form}
    (hA : IsIsolated Γ.complement G A₀ f cls s t α β A) :
    (fun t => toForm Γ.complement R (fun x => (j x).1) N.bundle (A t - A₀)) ∈
      N.isolatedTrajectories s t := by
  obtain ⟨hα, hβ, rfl, rfl, hA, hb⟩ := hA
  have h1 {β : Form} (hβ : β ∈ criticalSet Γ.complement G A₀ f) :=
    (h.isCritical_toForm_iff hf hβ.1).2 hβ.2
  exact ⟨(exists_isFraming_iff hζ hj h hf hN hα hβ hA 1).1 hb, ⟨_, h1 hα⟩, ⟨_, h1 hβ⟩,
    (hcls α hα _ rfl).symm, (hcls β hβ _ rfl).symm, h.isTrajectory_toForm hf hα.1 hβ.1 hA⟩

/-- **The orbits of trajectories** of index one are those over the orbifold. -/
theorem isolatedOrbits_eq (s t : N.CriticalClass) :
    isolatedOrbits Γ.complement G A₀ f cls s t =
      (fun a => trajectoryOrbit Γ.complement fun t =>
        A₀ + ofForm Γ.complement R (fun x => (j x).1) (a t)) '' N.isolatedTrajectories s t := by
  ext O
  constructor
  · rintro ⟨α, β, A, hA, rfl⟩
    exact ⟨_, mem_isolatedTrajectories hζ hj h hf hN hcls hA,
      h.trajectoryOrbit_ofForm_toForm hA.2.2.2.2.1.2.2.1⟩
  · rintro ⟨a, ⟨h1, X, Y, rfl, rfl, ha⟩, rfl⟩
    have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    obtain ⟨hX, hl⟩ := ha.exists_orderSize_left_le hE
    obtain ⟨hY, hl'⟩ := ha.exists_orderSize_right_le hE
    have h2 := h.isFlowLine_ofForm hf ha.isFlowLine hX.1 hY.1 hl hl'
    have hα := h.add_ofForm_mem_criticalSet hf hX
    have hβ := h.add_ofForm_mem_criticalSet hf hY
    refine ⟨_, _, _, ⟨hα, hβ, hcls _ hα X ?_, hcls _ hβ Y ?_, h2,
      (exists_isFraming_iff hζ hj h hf hN hα hβ h2 1).2 ?_⟩, rfl⟩
    · rw [add_sub_cancel_left, h.toForm_ofForm hX.1]
    · rw [add_sub_cancel_left, h.toForm_ofForm hY.1]
    · simp only [add_sub_cancel_left,
        h.toForm_ofForm (ha.isFlowLine.isConnectionPath.isConnection _)]
      exact h1

variable {w : Fin 3 → ℍ[ℝ] → ℝ} {θ : Form} {v : N.UnitForm} {σ : SliceDatum.LabelSigns v}
  {σ₀ : Border PairPath PairPath → ℤ} {σ' : Form → Border PairPath PairPath → ℤ}

/-- **The trajectories of singular connections** of index one are counted by the trajectories over
the orbifold. -/
theorem exists_isCountedBy
    (ho : IsOrientedBy N Γ.complement G R A₀ (fun x => (j x).1) f w θ cls
      (fun Y X => σ (.inl Y) (.inl X)) σ₀ σ')
    (hr : N.cylinder.IsRegularUpTo N.perturbation 1) (hc : ∀ s, ∃ S, N.IsClock S s)
    {d : N.CriticalClass → ZMod 2}
    (hd : N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0)))
    {o : N.Signs} (hσ : SliceDatum.IsNormal v o σ) (hi : ∀ x, (o x).IsInvariant)
    {m : N.CriticalClass → N.CriticalClass → ℤ} (hm : SliceDatum.IsCount o m)
    (hm0 : ∀ s, m s s = 0) :
    IsOriented Γ.complement G A₀ f w θ cls σ₀ (fun β b => (-lineSign) ^ (d (cls β)).val * σ' β b) ∧
      ∃ ε, IsCountedBy Γ.complement G A₀ f w cls
        (fun β b => (-lineSign) ^ (d (cls β)).val * σ' β b) ε m := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hl := isUnit_neg_lineSign
  obtain ⟨ε, hfin, hε, hm'⟩ := h.isOrbitMap.exists_isCount hE hr hc hd hi
  have hI := isolatedOrbits_eq hζ hj h hf hN hcls
  have hsign {s t : N.CriticalClass} {a} (ha : a ∈ N.isolatedTrajectories s t) :
      ∃ ς, SliceDatum.IsVelocitySign (o (SliceDatum.limits s t)) a ς ∧ IsUnit ς := by
    obtain ⟨h1, X, Y, rfl, rfl, ha⟩ := ha
    obtain ⟨ς, hς⟩ := SliceDatum.exists_isVelocitySign_of_mem hE hr ⟨h1, Y, rfl, ha⟩ o
    refine ⟨ς, hς, ?_⟩
    obtain ⟨j, S, hS, hK, rfl⟩ := hς 0
    exact Int.isUnit_iff.2 ((o _).sign_eq_one_or hS.corner_eq hS.isInvertible)
  refine ⟨ho.toIsOriented.mul_sign (χ := fun s => (-lineSign) ^ (d s).val)
    fun s => hl.pow _, ε, fun s t => hI s t ▸ hfin s t, fun {s t O} hO => ?_,
      fun {s t α β A b b' τ} hA hb hb' => ?_, fun s t => ?_⟩
  · rw [hI] at hO
    obtain ⟨a, ha, rfl⟩ := hO
    obtain ⟨ς, hς, hς'⟩ := hsign ha
    exact hε s t a ha ς hς ▸ hl.mul hς'
  · have ha := mem_isolatedTrajectories hζ hj h hf hN hcls hA
    obtain ⟨ς, hς, -⟩ := hsign ha
    have h1 := hε s t _ ha ς hς
    have h2 := SliceDatum.degree_add_degree_eq_one hE hr hd o ha
    obtain ⟨hα, hβ, rfl, rfl, hA, -⟩ := hA
    have h3 {β : Form} (hβ : β ∈ criticalSet Γ.complement G A₀ f) :=
      (h.isCritical_toForm_iff hf hβ.1).2 hβ.2
    rw [h.trajectoryOrbit_ofForm_toForm hA.2.2.1] at h1
    have h4 := hcls α hα ⟨_, h3 hα⟩ rfl
    have h5 := hcls β hβ ⟨_, h3 hβ⟩ rfl
    rw [h4, h5] at hς
    rw [h1, ho.isTrajectorySign_iff_of_isVelocitySign h hf hσ hα hβ rfl rfl hA hb hb' hς]
    have h6 : (-lineSign) ^ (d (cls α)).val * (-lineSign) ^ (d (cls β)).val = -lineSign := by
      rw [← pow_add, (by decide : ∀ a b : ZMod 2, a + b = 1 → a.val + b.val = 1) _ _ h2, pow_one]
    have h7 := Int.isUnit_mul_self hl
    refine iff_of_eq (congrArg _ ?_)
    linear_combination -(σ' α b * σ' β b' * ς) * ((-lineSign) * h6 + h7)
  · rcases eq_or_ne s t with rfl | hst
    · have h3 : isolatedOrbits Γ.complement G A₀ f cls s s = ∅ := by
        rw [hI, image_eq_empty]
        refine eq_empty_of_forall_notMem fun a ha => ?_
        have h3 := SliceDatum.degree_add_degree_eq_one hE hr hd o ha
        rw [CharTwo.add_self_eq_zero] at h3
        exact zero_ne_one h3
      simp [h3, hm0]
    · obtain ⟨S, hS⟩ := hc t
      rw [hI]
      exact hm.eq_of_ne hm' hS hst

end IsSphere

/-- Without critical points there are no chains. -/
theorem _root_.SingularInstanton.subsingleton_chain {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form}
    {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {θ : Form} (h : ¬(criticalSet V G A₀ f).Nonempty) :
    Subsingleton (Chain V G A₀ f w θ) :=
  have : IsEmpty (Generator V G A₀ f w θ) := ⟨fun p => h ⟨_, p.mem_criticalSet⟩⟩
  (QuotientAddGroup.mk'_surjective _).subsingleton

/-- The slice `K` has the complex of singular connections: the critical points fall into the classes
`cls`, and the signs `σ` of their framings belong to the orientations of `K`, with degrees for which
complex linear limits have the degree zero.  With a sign for the degree they are the signs with
which the differential of `K` counts the trajectories.  The framings of the base point have the
signs `σ₀`. -/
structure FloerSlice.IsComplexOf (K : FloerSlice) (V : Set ℍ[ℝ]) (G R : Gram) (A₀ : Form)
    (r : K.datum.Slice → ℍ[ℝ]) (f : Form → ℝ) (w : Fin 3 → ℍ[ℝ] → ℝ) (θ : Form)
    (cls : Form → K.Generator) (σ₀ : Border PairPath PairPath → ℤ)
    (σ : Form → Border PairPath PairPath → ℤ) : Prop where
  cls_eq : ∀ β ∈ criticalSet V G A₀ f, ∀ X : {B // K.datum.term.IsCritical B},
    X.1 = toForm V R r K.bundle (β - A₀) → cls β = ⟦X⟧
  exists_isFramedBy : ∃ D, K.HasNormalSigns D ∧ IsFramedBy K.datum V G R A₀ r f w D σ
  isOriented : IsOriented V G A₀ f w θ cls σ₀
    fun β b => (-lineSign) ^ (K.degree (cls β)).val * σ β b
  exists_isCountedBy : ∃ ε, IsCountedBy V G A₀ f w cls
    (fun β b => (-lineSign) ^ (K.degree (cls β)).val * σ β b) ε K.differential

/-- A slice with the data of a link has its complex. -/
private theorem FloerSlice.exists_isComplexOf {K : FloerSlice} {N : SliceDatum (𝓡 3)}
    {D : N.NormalSigns} {d : N.CriticalClass → ZMod 2} {o : N.Signs}
    (hK : (⟨K.datum, K.degree, K.signs⟩ : Σ N : SliceDatum (𝓡 3),
      (N.CriticalClass → ZMod 2) × N.Signs) = ⟨N, d, o⟩)
    (hd : D.Gives d o) [ConnectedSpace N.Slice] [CompactSpace (Cover (𝓡 3) N.Slice)] {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : SimpleFunction}
    {j : OpenPartialHomeomorph N.Slice (ConeSphere ζ)} {G R : Gram} {A₀ : Form} {f : Form → ℝ}
    {J : TangentField Γ.link} {θ : Form} (hθ : θ ∈ configurationSpace Γ.complement G A₀)
    (hζ : IsDefiningFunction Γ ζ.toFun) (hj : ∀ x, ∃ e, IsLift (I := 𝓡 3) (I' := 𝓡 3) j x e)
    (h : IsSphere Γ.complement G A₀ R N.bundle fun x => (j x).1)
    (hf : IsTermOf Γ.complement R (fun x => (j x).1) G A₀ f N.term)
    (hD : ∀ x, (j x).1 ∈ Γ.complement → D.unitForm.toFun x =
      -readField G R (fun x => (j x).1) (unitField G J.toFun) x) :
    ∃ r, (⟨K.datum, r⟩ : Σ N : SliceDatum (𝓡 3), N.Slice → ℍ[ℝ]) = ⟨N, fun x => (j x).1⟩ ∧
      (Nonempty N.CriticalClass → ∃ cls σ₀ σ,
        K.IsComplexOf Γ.complement G R A₀ r f (unitField G J.toFun) θ cls σ₀ σ) := by
  classical
  cases hK
  refine ⟨_, rfl, fun _ => ?_⟩
  let cls (β : Form) : K.Generator :=
    if hβ : K.datum.term.IsCritical (toForm Γ.complement R (fun x => (j x).1) K.bundle (β - A₀))
      then ⟦⟨_, hβ⟩⟧ else Classical.arbitrary _
  have hcls : ∀ β ∈ criticalSet Γ.complement G A₀ f, ∀ X : {B // K.datum.term.IsCritical B},
      X.1 = toForm Γ.complement R (fun x => (j x).1) K.bundle (β - A₀) → cls β = ⟦X⟧ :=
    fun β _ X hX => by
      have h3 := hX ▸ X.2
      exact (dif_pos h3).trans (congrArg _ (Subtype.ext hX.symm))
  obtain ⟨σ₀, σ', hO, hF⟩ := h.exists_isFramedBy hf K.isRegular J hD hθ hcls
  obtain ⟨h1, h2⟩ := IsSphere.exists_isCountedBy hζ hj h hf K.isRegular hcls hO
    (K.isRegularUpTo.mono one_le_two)
    (fun s => (K.exists_isSmoothTerm_isClock s).imp fun _ h => h.2) K.hasParity_cylinder hd.isNormal
    (QuaternionBundle.Ends.IsCoherent.isInvariant K.isCoherent) K.isCount K.differential_self
  exact ⟨cls, σ₀, σ', hcls, ⟨D, hd, hF⟩, h1, h2⟩

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}

/-- **The complex of tame data** is that of a slice which counts it. -/
theorem FloerSlice.exists_equiv_of_isCountedBy (K : FloerSlice) {a : AuxData Γ A₀}
    (ha : IsTame Γ.complement a.metric A₀ a.perturbation) {J : TangentField Γ.link}
    {cls : Form → K.Generator} {σ₀ : Border PairPath PairPath → ℤ}
    {σ : Form → Border PairPath PairPath → ℤ} {ε : Set (ℝ → Form) → ℤ}
    (h : IsOriented Γ.complement a.metric A₀ a.perturbation (unitField a.metric J.toFun) a.basepoint
      cls σ₀ σ)
    (hε : IsCountedBy Γ.complement a.metric A₀ a.perturbation (unitField a.metric J.toFun) cls σ ε
      K.differential) :
    ∃ e : FloerChain a J ≃+ K.Chain,
      (∀ p : SingularInstanton.Generator _ _ _ _ _ _, e (QuotientAddGroup.mk (Finsupp.single p 1)) =
        Finsupp.single (cls p.1.1) (p.sign σ₀ σ)) ∧
      ∀ x, e (floerDifferential a J x) = K.boundary (e x) := by
  have h1 (b : AuxData Γ A₀) (hb : b = a) : ∃ e : SingularInstanton.Chain Γ.complement b.metric A₀
      b.perturbation (unitField b.metric J.toFun) b.basepoint ≃+ K.Chain,
      (∀ p : SingularInstanton.Generator _ _ _ _ _ _, e (QuotientAddGroup.mk (Finsupp.single p 1)) =
        Finsupp.single (cls p.1.1) (p.sign σ₀ σ)) ∧
      ∀ x, e (SingularInstanton.boundary Γ.complement b.metric A₀ b.perturbation
        (unitField b.metric J.toFun) b.basepoint x) = K.boundary (e x) := by
    subst hb
    obtain ⟨e, he⟩ := h.exists_equiv
    exact ⟨e, he, h.apply_boundary hε
      (fun x hx => GaugeAnalysis.InstantonChain.posDef_metric b hx) he⟩
  exact h1 _ (a.tame_eq ha)

/-- **The complex of tame data** is that of the slice. -/
theorem FloerSlice.IsComplexOf.exists_equiv {K : FloerSlice} {a : AuxData Γ A₀} {R : Gram}
    {r : K.datum.Slice → ℍ[ℝ]} {J : TangentField Γ.link} {cls : Form → K.Generator}
    {σ₀ : Border PairPath PairPath → ℤ} {σ : Form → Border PairPath PairPath → ℤ}
    (h : K.IsComplexOf Γ.complement a.metric R A₀ r a.perturbation (unitField a.metric J.toFun)
      a.basepoint cls σ₀ σ) (ha : IsTame Γ.complement a.metric A₀ a.perturbation) :
    ∃ e : FloerChain a J ≃+ (K.Generator →₀ ℤ),
      (∀ p : SingularInstanton.Generator _ _ _ _ _ _, e (QuotientAddGroup.mk (Finsupp.single p 1)) =
        Finsupp.single (cls p.1.1)
          (p.sign σ₀ fun β b => (-lineSign) ^ (K.degree (cls β)).val * σ β b)) ∧
      ∀ x, e (floerDifferential a J x) = K.boundary (e x) :=
  h.exists_isCountedBy.elim fun _ => K.exists_equiv_of_isCountedBy ha h.isOriented

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

/-- **The orbifold of a link with an arc**, with a smooth perturbation, is a slice which has the
complex of singular connections. -/
theorem IsSphere.exists_isComplexOf (a : AuxData Γ A₀) {ζ : SimpleFunction}
    {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T} {R : Gram}
    (hζ : IsDefiningFunction Γ ζ.toFun)
    (h : IsSphere Γ.complement a.metric A₀ R F fun x : ConeSphere ζ => x.1) {P : SliceTerm F}
    (hP : P.IsSmoothTerm)
    (hf : IsTermOf Γ.complement R (fun x : ConeSphere ζ => x.1) a.metric A₀ a.perturbation P)
    (J : TangentField Γ.link) :
    ∃ (K : FloerSlice) (r : K.datum.Slice → ℍ[ℝ]),
      (⟨K.datum, r⟩ : Σ N : SliceDatum (𝓡 3), N.Slice → ℍ[ℝ]) =
        ⟨sliceDatum P, fun x : ConeSphere ζ => x.1⟩ ∧
      ((criticalSet Γ.complement a.metric A₀ a.perturbation).Nonempty →
        ∃ cls σ₀ σ, K.IsComplexOf Γ.complement a.metric R A₀ r a.perturbation
          (unitField a.metric J.toFun) a.basepoint cls σ₀ σ) := by
  obtain ⟨h1, h2, -, -, -, -, hθ⟩ := a.isAdmissible
  have hr : IsSphere Γ.complement a.metric A₀ R (sliceDatum P).bundle
    fun x : ConeSphere ζ => x.1 := h
  have : ConnectedSpace (sliceDatum P).Slice := inferInstanceAs (ConnectedSpace (ConeSphere ζ))
  have hN : (sliceDatum P).term.IsRegular := h.isRegular hf fun β hβ => (h1 β hβ).1
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨U, o', e', -, hU⟩ := h.exists_isPart fun y => mem_regular_coneSphere hζ
  have hj (x : (sliceDatum P).Slice) : ∃ e, IsLift (I := 𝓡 3) (I' := 𝓡 3)
      (OpenPartialHomeomorph.refl (ConeSphere ζ)) x e :=
    ⟨.refl _, contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl, fun _ => mem_univ _, fun _ => rfl,
      fun _ => Iff.rfl⟩
  obtain ⟨u, hu, hu', h3, -, h4⟩ := SliceDatum.exists_unitForm_readField (N := sliceDatum P)
    (j := .refl _) hζ hj hr J
  obtain ⟨D, d, o, hDu, hD, ho, hdp⟩ := SliceDatum.exists_normalSigns hN (u ⟨1, by simp⟩)
  have hn := SliceDatum.exists_isNormal_of_path hN h3 h4
    ((congrArg (fun v => ∃ σ, SliceDatum.IsNormal v o σ) hDu).mp ⟨D.signs, hD.isNormal⟩)
  have : SecondCountableTopology (sliceDatum P).Slice :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℍ[ℝ]) 1))
  obtain ⟨𝓣, h5, h6, h7⟩ := hU.exists_countable_detects
  have hl : IsLocallyDouble (𝓡 3) (ConeSphere ζ) := IsInvolutive.isLocallyDouble
  obtain ⟨K, hK⟩ := SliceDatum.exists_floerSlice_of_isNormal (N := sliceDatum P) hl hP hN
    (SliceDatum.isRegularTo hE hN fun hb _ hK _ hC _ =>
      (hb.isOntoAlong_iff_surjective hE hN hK hC).1 (by
        obtain ⟨hX, hl⟩ := hb.exists_orderSize_left_le hE
        obtain ⟨hY, hl'⟩ := hb.exists_orderSize_right_le hE
        exact hr.isOntoAlong hf h2 hb.isFlowLine hX hY hl hl'))
    ⟨𝓣, h5, h6, fun a ha hi b hb hd => h7 a b ha hb hi hd⟩
    (QuaternionBundle.IsPart.exists_isClock (N := sliceDatum P) hU hN) hu hdp hn ho
  have hK' : (⟨K.datum, K.degree, K.signs⟩ : Σ N : SliceDatum (𝓡 3),
      (N.CriticalClass → ZMod 2) × N.Signs) = ⟨sliceDatum P, d, o⟩ :=
    congrArg (fun K : Σ N : SliceDatum (𝓡 3), N.UnitForm × (N.CriticalClass → ZMod 2) × N.Signs =>
      (⟨K.1, K.2.2⟩ : Σ N : SliceDatum (𝓡 3), (N.CriticalClass → ZMod 2) × N.Signs)) hK
  obtain ⟨r, hr', h6⟩ : ∃ r, (⟨K.datum, r⟩ : Σ N : SliceDatum (𝓡 3), N.Slice → ℍ[ℝ]) =
      ⟨sliceDatum P, fun x : ConeSphere ζ => x.1⟩ ∧
        (Nonempty (sliceDatum P).CriticalClass → ∃ cls σ₀ σ, K.IsComplexOf Γ.complement a.metric R
          A₀ r a.perturbation (unitField a.metric J.toFun) a.basepoint cls σ₀ σ) :=
    FloerSlice.exists_isComplexOf hK' hD hθ hζ hj hr hf (by rwa [hDu])
  exact ⟨K, r, hr', fun ⟨β, hβ⟩ => h6 ⟨⟦⟨_, (hr.isCritical_toForm_iff hf hβ.1).2 hβ.2⟩⟧⟩⟩

/-- **The complex of singular connections** is counted over an orbifold: the generators are the
classes of critical points, and the differential counts the trajectories of index one. -/
theorem exists_presents_isCountedBy (a : AuxData Γ A₀)
    (ha : IsTame Γ.complement a.metric A₀ a.perturbation) (J : TangentField Γ.link) :
    ∃ M : FloerSlice, M.bundle.Presents Γ ∧
      (Nonempty M.Generator ↔ (criticalSet Γ.complement a.metric A₀ a.perturbation).Nonempty) ∧
      (Nonempty M.Generator → ∃ (cls : Form → M.Generator) (σ₀ : Border PairPath PairPath → ℤ)
        (σ : Form → Border PairPath PairPath → ℤ) (ε : Set (ℝ → Form) → ℤ),
          IsOriented Γ.complement a.metric A₀ a.perturbation (unitField a.metric J.toFun)
            a.basepoint cls σ₀ σ ∧
          IsCountedBy Γ.complement a.metric A₀ a.perturbation (unitField a.metric J.toFun) cls σ ε
            M.differential) := by
  obtain ⟨-, -, hG, -, -, hA, -⟩ := a.isAdmissible
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hA
  obtain ⟨P, hP, hf⟩ := h.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) ha
  obtain ⟨K, r, hK, h1⟩ := h.exists_isComplexOf a hζ hP (h.isTermOf hf) J
  have hK' : K.datum = sliceDatum P := congrArg Sigma.fst hK
  have h2 : Nonempty K.Generator ↔
      (criticalSet Γ.complement a.metric A₀ a.perturbation).Nonempty := by
    rw [FloerSlice.Generator, hK']
    exact ⟨fun ⟨s⟩ => ⟨_, h.add_ofForm_mem_criticalSet (h.isTermOf hf) s.out.2⟩, fun ⟨β, hβ⟩ =>
      ⟨⟦⟨_, (h.isCritical_toForm_iff (h.isTermOf hf) hβ.1).2 hβ.2⟩⟧⟩⟩
  refine ⟨K, (congrArg (fun N : SliceDatum (𝓡 3) => N.bundle.Presents Γ) hK').mpr
    (IsSphere.presents hζ hA h), h2, fun h3 => ?_⟩
  obtain ⟨cls, σ₀, σ, h4⟩ := h1 (h2.1 h3)
  obtain ⟨ε, h5⟩ := h4.exists_isCountedBy
  exact ⟨cls, σ₀, _, ε, h4.isOriented, h5⟩

/-- **The complex of singular connections** is that of a slice. -/
theorem exists_presents_of_isTame (a : AuxData Γ A₀)
    (ha : IsTame Γ.complement a.metric A₀ a.perturbation) (J : TangentField Γ.link) :
    ∃ N : FloerSlice, N.bundle.Presents Γ ∧
      ∃ e : Chain Γ.complement a.metric A₀ a.perturbation (unitField a.metric J.toFun)
          a.basepoint ≃+ (N.Generator →₀ ℤ),
        ∀ x, e (boundary Γ.complement a.metric A₀ a.perturbation (unitField a.metric J.toFun)
            a.basepoint x) =
          Finsupp.liftAddHom (fun s => zmultiplesHom (N.Generator →₀ ℤ)
            (Finsupp.equivFunOnFinite.symm (N.differential s))) (e x) := by
  obtain ⟨N, hN, h1, h2⟩ := exists_presents_isCountedBy a ha J
  refine ⟨N, hN, ?_⟩
  rcases isEmpty_or_nonempty N.Generator with h3 | h3
  · have h5 : Subsingleton (N.Generator →₀ ℤ) := inferInstance
    have h6 : Subsingleton (Chain Γ.complement a.metric A₀ a.perturbation
        (unitField a.metric J.toFun) a.basepoint) :=
      subsingleton_chain fun h => not_isEmpty_iff.2 (h1.2 h) h3
    exact ⟨⟨⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
  · obtain ⟨cls, σ₀, σ, ε, hO, hn⟩ := h2 h3
    exact exists_equiv_chain (fun x hx => GaugeAnalysis.InstantonChain.posDef_metric a hx) hO hn

/-- **The singular instanton complex** is that of a slice. -/
theorem exists_presents (a : AuxData Γ A₀) (J : TangentField Γ.link) :
    ∃ N : FloerSlice, N.bundle.Presents Γ ∧
      ∃ e : FloerChain a J ≃+ (N.Generator →₀ ℤ), ∀ x, e (floerDifferential a J x) =
        Finsupp.liftAddHom (fun s => zmultiplesHom (N.Generator →₀ ℤ)
          (Finsupp.equivFunOnFinite.symm (N.differential s))) (e x) := by
  refine exists_presents_of_isTame a.tame ?_ J
  have h : ∃ b : AuxData Γ A₀, IsTame Γ.complement b.metric A₀ b.perturbation := by
    obtain ⟨-, -, hG, -, -, hA, -⟩ := a.isAdmissible
    obtain ⟨f, hf, h⟩ := hG.exists_isTame hA
    exact ⟨⟨_, f, A₀, h⟩, hf⟩
  rw [AuxData.tame]
  split_ifs with h1
  · exact h1
  · exact h.choose_spec

end FurtherProofs.Orbifold

/-- **The signs and numbers of trajectories** of a tame perturbation with critical points. -/
theorem SingularInstanton.IsTame.exists_isCountedBy {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form} {a : AuxData Γ A₀}
    (ha : IsTame Γ.complement a.metric A₀ a.perturbation)
    (h : (criticalSet Γ.complement a.metric A₀ a.perturbation).Nonempty) (J : TangentField Γ.link) :
    ∃ (C : Type) (_ : Finite C) (cls : Form → C) (σ₀ : Border PairPath PairPath → ℤ)
      (σ : Form → Border PairPath PairPath → ℤ) (ε : Set (ℝ → Form) → ℤ) (m : C → C → ℤ),
        IsOriented Γ.complement a.metric A₀ a.perturbation (unitField a.metric J.toFun) a.basepoint
          cls σ₀ σ ∧
        IsCountedBy Γ.complement a.metric A₀ a.perturbation (unitField a.metric J.toFun) cls σ ε
          m := by
  obtain ⟨N, -, h1, h2⟩ := FurtherProofs.Orbifold.exists_presents_isCountedBy a ha J
  obtain ⟨cls, σ₀, σ, ε, h3⟩ := h2 (h1.2 h)
  exact ⟨N.Generator, inferInstance, cls, σ₀, σ, ε, _, h3⟩
