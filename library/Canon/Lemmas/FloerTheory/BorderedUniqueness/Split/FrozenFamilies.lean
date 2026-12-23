/-
Families over the triangle that are the complex structure at given times and given points.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCountable
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSetting

/-!
# Frozen families over the triangle

For a set `W` of points of the triangle and a set `Cs` of tuples, the families over the triangle
that are the complex structure at every tuple over `W` and on `Cs` over the whole triangle form a
first countable Baire space, and finitely many directions that vanish there give continuous smooth
families inside it.

## Main results

* `FloerAnalysis.baireSpace_frozenFamilySpace`: the Baire property.
* `FloerAnalysis.exists_frozenDirectionFamily`: the families in given directions.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The family is the complex structure at all tuples over `W` and on `Cs` over the whole
triangle. -/
def IsFrozenFamily (W : Set ℂ) (Cs : Set (SymmetricProductSpace S d))
    (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop :=
  ∀ z ∈ puncturedTriangle, ∀ x, z ∈ W ∨ x ∈ Cs → ∀ v : Fin d → ℂ, J z x v = Complex.I • v

/-- The families over the triangle of a corner size that are frozen on `W` and `Cs`. -/
abbrev FrozenFamilySpace (a b c : Fin d → Set S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (T : ℝ)
    (W : Set ℂ) (Cs : Set (SymmetricProductSpace S d)) :=
  {J : TriangleFamilySpace a b c B V g Jab Jbc Jac T // IsFrozenFamily W Cs J.1}

variable [CompactSpace S] {a b c : Fin d → Set S} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
  {W : Set ℂ} {Cs : Set (SymmetricProductSpace S d)}

/-- The frozen families form a Baire space. -/
theorem baireSpace_frozenFamilySpace
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g) :
    BaireSpace (FrozenFamilySpace a b c B V g Jab Jbc Jac T W Cs) := by
  let A : ℂ → SymmetricProductSpace S d → Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := fun z x =>
    triangleValues V Jab Jbc Jac T z x ∩ {L | z ∈ W ∨ x ∈ Cs → ∀ v, L v = Complex.I • v}
  have hA : ∀ z ∈ puncturedTriangle, ∀ x, IsClosed (A z x) := fun z _ x => by
    refine (isClosed_triangleValues z x).inter ?_
    by_cases h : z ∈ W ∨ x ∈ Cs
    · simp only [h, forall_const, Set.ofPred_forall]
      exact isClosed_iInter fun v =>
        isClosed_eq (ContinuousLinearMap.apply ℝ (Fin d → ℂ) v).continuous continuous_const
    · simp [h]
  set Q := FamilySpace.smoothFamilies (Fin d → ℂ) A
  set Q₀ := FamilySpace.smoothFamilies (Fin d → ℂ) (triangleValues V Jab Jbc Jac T)
  have hQQ : Q ⊆ Q₀ := fun J hJ => ⟨hJ.1, fun z hz x => (hJ.2 z hz x).1⟩
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : BaireSpace Q := FamilySpace.baireSpace_smoothFamilies hA
  have ho : IsOpen {J : Q | IsTriangleFamily a b c B V g Jab Jbc Jac T J.1} :=
    isOpen_iff_mem_nhds.2 fun J hJ => by
      have h := nhdsWithin_mono J.1 hQQ (eventually_isTriangleFamily hdab hdbc hJ)
      rwa [nhdsWithin_eq_map_subtype_coe J.2] at h
  have : BaireSpace {J : Q | IsTriangleFamily a b c B V g Jab Jbc Jac T J.1} := ho.baireSpace
  let e : {J : Q | IsTriangleFamily a b c B V g Jab Jbc Jac T J.1} ≃ₜ
      FrozenFamilySpace a b c B V g Jab Jbc Jac T W Cs :=
    { toFun := fun J => ⟨⟨J.1.1, J.2⟩, fun z hz x hx => (J.1.2.2 z hz x).2 hx⟩
      invFun := fun J => ⟨⟨J.1.1, ((isTriangleFamily_iff hdab hdbc).1 J.1.2).1.1, fun z hz x =>
        ⟨((isTriangleFamily_iff hdab hdbc).1 J.1.2).1.2 z hz x, J.2 z hz x⟩⟩, J.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  exact e.baireSpace

/-- The frozen families form a first countable space. -/
theorem firstCountableTopology_frozenFamilySpace
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g) :
    FirstCountableTopology (FrozenFamilySpace a b c B V g Jab Jbc Jac T W Cs) := by
  have := firstCountableTopology_isTriangleFamily (Jab := Jab) (Jbc := Jbc) (Jac := Jac) (T := T)
    hdab hdbc
  exact Topology.IsInducing.subtypeVal.firstCountableTopology

/-- **Frozen families in given directions.**  Directions that vanish over `W` and on `Cs`
give through every frozen family a continuous smooth family of frozen families with
derivative `∑ cᵢ ψᵢ [Yᵢ, J]`. -/
theorem exists_frozenDirectionFamily
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    (J : FrozenFamilySpace a b c B V g Jab Jbc Jac T W Cs) {m : ℕ}
    (y : Fin m → {Y : TriangleDirection V T //
      (∀ z ∈ W, Y.cutoff z = 0) ∧ ∀ x ∈ Cs, Y.field 0 x = 0}) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m)))
      (F : EuclideanSpace ℝ (Fin m) → FrozenFamilySpace a b c B V g Jab Jbc Jac T W Cs),
      IsOpen U ∧ 0 ∈ U ∧ F 0 = J ∧ ContinuousAt F 0 ∧
      (∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin m) × (ℂ × (Fin d → ℂ)) =>
          coefficients (fun _ => (F q.1).1.1 q.2.1) x₀ (0, q.2.2))
        (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))) ∧
      ∀ (x₀ : SymmetricProductSpace S d) (q : ℂ × (Fin d → ℂ)),
        q ∈ puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
        ∀ r : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun t : ℝ => coefficients (fun _ => (F (t • r)).1.1 q.1) x₀ (0, q.2))
            (∑ i, (r i * (y i).1.cutoff q.1) • ((coefficients (y i).1.field x₀ (0, q.2)).comp
                (coefficients (fun _ => J.1.1 q.1) x₀ (0, q.2)) -
              (coefficients (fun _ => J.1.1 q.1) x₀ (0, q.2)).comp
                (coefficients (y i).1.field x₀ (0, q.2)))) 0 := by
  classical
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨⟨hc₀, hv₀⟩, -⟩ := (isTriangleFamily_iff hdab hdbc).1 J.1.2
  obtain ⟨U, Jt, hU, hU0, h0, hsq, hfix, hsm, hder⟩ :=
    exists_conjugate_family (ι := Fin m) (J := J.1.1) (D := puncturedTriangle)
      (fun z hz x v => ((hv₀ z hz x).1 v).1) hc₀ (fun i => (y i).1.contDiffOn_field)
      (fun i => (y i).1.contDiff_cutoff) fun i => (y i).1.cutoff_mem
  -- the members are smooth families with the frozen values
  have hvals : ∀ r ∈ U, Jt r ∈
      FamilySpace.smoothFamilies (Fin d → ℂ) (triangleValues V Jab Jbc Jac T) ∧
        IsFrozenFamily W Cs (Jt r) := by
    intro r hr
    refine ⟨⟨fun x₀ => ?_, fun z hz x => ⟨fun v => ⟨hsq r hr z hz x v, fun hx => ?_⟩, ?_⟩⟩,
      fun z hz x hx v => ?_⟩
    · have := ((hsm x₀).comp ((contDiff_const (c := r)).prodMk
        (contDiff_id : ContDiff ℝ ∞ (id : ℂ × (Fin d → ℂ) → _))).contDiffOn
        fun q hq => mk_mem_prod hr hq)
      exact this
    · rw [hfix r z x fun i => Or.inr ((y i).1.field_eq_zero x hx)]
      exact ((hv₀ z hz x).1 v).2 hx
    · exact ⟨fun h => (hfix r z x fun i => Or.inl ((y i).1.cutoff_eq_zero z hz (Or.inl h))).trans
          ((hv₀ z hz x).2.1 h),
        fun h => (hfix r z x fun i => Or.inl ((y i).1.cutoff_eq_zero z hz
          (Or.inr (Or.inl h)))).trans ((hv₀ z hz x).2.2.1 h),
        fun h => (hfix r z x fun i => Or.inl ((y i).1.cutoff_eq_zero z hz
          (Or.inr (Or.inr h)))).trans ((hv₀ z hz x).2.2.2 h)⟩
    · rw [hfix r z x fun i => hx.imp ((y i).2.1 z) ((y i).2.2 x)]
      exact J.2 z hz x hx v
  set e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  let Jf : (Fin m → ℝ) → FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) := Jt
  have hcJ : ContinuousAt Jf 0 :=
    (continuousOn_familyTopology hU hsm).continuousAt (hU.mem_nhds hU0)
  have hev : ∀ᶠ r in 𝓝 (0 : Fin m → ℝ),
      r ∈ U ∧ IsTriangleFamily a b c B V g Jab Jbc Jac T (Jt r) :=
    Filter.Eventually.and (hU.mem_nhds hU0)
      ((tendsto_nhdsWithin_iff.2 ⟨hcJ, eventually_of_mem (hU.mem_nhds hU0)
        fun r hr => (hvals r hr).1⟩).eventually
        (show ∀ᶠ K : FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) in
          𝓝[FamilySpace.smoothFamilies (Fin d → ℂ) (triangleValues V Jab Jbc Jac T)] (Jf 0),
            IsTriangleFamily a b c B V g Jab Jbc Jac T K by
          simpa only [Jf, h0] using eventually_isTriangleFamily hdab hdbc J.1.2))
  obtain ⟨O, hO, hOo, hO0⟩ := _root_.eventually_nhds_iff.1 hev
  let F : EuclideanSpace ℝ (Fin m) → FrozenFamilySpace a b c B V g Jab Jbc Jac T W Cs :=
    fun r => if h : e r ∈ O then ⟨⟨Jt (e r), (hO _ h).2⟩, (hvals _ (hO _ h).1).2⟩ else J
  have hF : ∀ r, e r ∈ O → (F r).1.1 = Jt (e r) := fun r hr => by simp only [F, dif_pos hr]; rfl
  have he0 : e 0 ∈ O := by rwa [map_zero]
  refine ⟨e ⁻¹' O, F, hOo.preimage e.continuous, he0,
    Subtype.ext (Subtype.ext (by rw [hF 0 he0, map_zero, h0])), ?_, fun x₀ => ?_,
    fun x₀ q hq r => ?_⟩
  · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 ((hcJ.comp_of_eq
        e.continuous.continuousAt (map_zero e)).congr ?_))
    filter_upwards [(hOo.preimage e.continuous).mem_nhds he0] with r hr
    exact (hF r hr).symm
  · refine ((hsm x₀).comp ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨(hO _ hq.1).1, hq.2⟩).congr fun q hq => ?_
    simp only [Function.comp_apply, hF q.1 hq.1]
  · refine (hder x₀ q hq (e r)).congr_of_eventuallyEq ?_
    have ht : ∀ᶠ t : ℝ in 𝓝 0, t • r ∈ e ⁻¹' O :=
      (continuous_id.smul continuous_const).continuousAt.eventually_mem
        ((hOo.preimage e.continuous).mem_nhds (by simpa using hO0))
    filter_upwards [ht] with t ht
    rw [hF _ ht, map_smul]

end FloerAnalysis
