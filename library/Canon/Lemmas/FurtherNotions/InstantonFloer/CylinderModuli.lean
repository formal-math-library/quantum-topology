/-
The moduli space of trajectories as gauge classes of instantons on the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalKernel
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.DegreeLowering
import Canon.Lemmas.FurtherNotions.InstantonFloer.CylinderGauge
import Canon.Lemmas.FurtherNotions.InstantonFloer.IndexOneOperator

/-!
# Instantons on the cylinder modulo gauge transformations

The moduli space of unparametrised trajectories between two critical classes consists of the
perturbed anti-self-dual connections on `ℝ × M` with these ends, modulo the gauge transformations of
`ℝ × M` and the translations of time.  Every one of them has a temporal gauge in which it starts at
a given connection of the first class; as this connection is irreducible, the gauge is unique up to
the sign, which acts trivially.  So the moduli space is that of the paths of connections.

## Main definitions

* `FurtherNotions.InstantonFloer.IsCylinderSolution P π oY X`: perturbed anti-self-dual connections.
* `FurtherNotions.InstantonFloer.IsCylinderInstanton P π oY α β X`: those with the ends `α` and `β`.
* `FurtherNotions.InstantonFloer.cylinderOperator P π X`: the linearised equation with gauge fixing.
* `FurtherNotions.InstantonFloer.cylinderInstantons P π a b`: the instantons of index one, in any gauge.

## Main results

* `FurtherNotions.InstantonFloer.isCylinderInstanton_temporal_iff`: the notion in temporal gauge.
* `FurtherNotions.InstantonFloer.IsCylinderInstanton.exists_temporal`: the temporal gauge.
* `FurtherNotions.InstantonFloer.exists_moduliEquiv`: the moduli space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherNotions.InstantonFloer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {u : ℝ → M → ℍ[ℝ]} {X w : PairPath M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Conjugation by a family of gauge transformations, as a linear equivalence. -/
def timeConjEquiv (hug : ∀ t, u t ∈ gaugeGroup M) : PairPath M ≃ₗ[ℝ] PairPath M where
  toFun := timeConj u
  map_add' := timeConj_add u
  map_smul' := timeConj_smul u
  invFun := timeConj fun t x => star (u t x)
  left_inv w := (timeConj_star_cancel hug w).2
  right_inv w := (timeConj_star_cancel hug w).1

variable [MeasurableSpace M] [BorelSpace M] (P : PerturbationFamily e) (π : P.Element)

/-- The connection `X = φ dt + A` on `ℝ × M` is smooth and satisfies the equation
`F_X (∂/∂t, ·) + ⋆F_A + grad f_π = 0` of perturbed anti-self-duality, where `M` has the orientation
`oY`. -/
structure IsCylinderSolution (oY : Manifold.Orientation (𝓡 3) M) (X : PairPath M) : Prop where
  /-- The component along the time is smooth. -/
  smooth_fst : IsSmoothFamily fun t => (X t).1
  /-- The components along the frame are smooth. -/
  smooth_snd : ∀ a, IsSmoothFamily fun t => (X t).2 a
  /-- The values lie in the Lie algebra. -/
  re_eq_zero : ∀ t x, ((X t).1 x).re = 0 ∧ ∀ a, ((X t).2 a x).re = 0
  /-- The equation. -/
  antiSelfDual : ∀ t a x, timeCurvature e X t a x + orientedField P π oY (X t).2 a x = 0

/-- The connection `X` on `ℝ × M`, in any gauge, is a perturbed instanton from `α` to `β`: it solves
the equation and approaches `α` at `-∞` and `β` at `+∞` exponentially with all derivatives. -/
structure IsCylinderInstanton (oY : Manifold.Orientation (𝓡 3) M) (α β : Form M)
    (X : PairPath M) : Prop extends IsCylinderSolution P π oY X where
  /-- The end at `-∞`. -/
  atBot : IsExpSmall e (Iic 0) fun t => X t - (0, α)
  /-- The end at `+∞`. -/
  atTop : IsExpSmall e (Ici 0) fun t => X t - (0, β)

/-- The linearisation at `X = φ dt + A` of the equation of perturbed instantons on `ℝ × M`, with the
gauge condition: `w ↦ ∂w/∂t + [φ, w] - L_A w`, where `L` is the extended Hessian. -/
def cylinderOperator (X w : PairPath M) : PairPath M :=
  linearizedOperator P π (fun t => (X t).2) w + timeBracket (fun t => (X t).1) w

/-- The perturbed instantons of index one on `ℝ × M` from the class `a` to the class `b`, where `M`
has the orientation opposite to that of the frame: the connections which in some gauge approach
connections of these classes. -/
def cylinderInstantons (a b : IrreducibleCriticalClass P π) : Set (PairPath M) :=
  {X | ∃ (α β : IrreducibleCriticalPoint P π) (u : ℝ → M → ℍ[ℝ]),
    IrreducibleCriticalClass.mk α = a ∧ IrreducibleCriticalClass.mk β = b ∧ IsSmoothFamily u ∧
      (∀ t x, ‖u t x‖ = 1) ∧ IsCylinderInstanton P π (-o) α.1 β.1 (cylinderTransform e u X) ∧
      IsIndexOneOperator e (cylinderOperator P π (cylinderTransform e u X))}

variable {P π}

/-- The slices of a solution are connections. -/
theorem IsCylinderSolution.isConnection {oY : Manifold.Orientation (𝓡 3) M}
    (h : IsCylinderSolution P π oY X) (t : ℝ) : IsConnection (X t).2 := fun a =>
  ⟨contMDiff_slice (F := fun s => (X s).2 a) (h.smooth_snd a) t, fun x => (h.re_eq_zero t x).2 a⟩

/-- In temporal gauge the linearisation is the linearised operator of the path. -/
theorem cylinderOperator_temporal (A : ℝ → Form M) :
    cylinderOperator P π (fun t => (0, A t)) = linearizedOperator P π A := by
  funext w t
  have h : timeBracket (fun _ => (0 : M → ℍ[ℝ])) w = 0 :=
    funext fun t => Prod.ext (funext fun x => by simp [timeBracket, Ring.lie_def])
      (funext fun a => funext fun x => by simp [timeBracket, Ring.lie_def])
  simp [cylinderOperator, h]

/-- In temporal gauge the instantons on the cylinder are the paths of connections with
`FurtherNotions.InstantonFloer.IsInstanton`. -/
theorem isCylinderInstanton_temporal_iff {oY : Manifold.Orientation (𝓡 3) M} {α β : Form M}
    {A : ℝ → Form M} :
    IsCylinderInstanton P π oY α β (fun t => (0, A t)) ↔ IsInstanton P π oY α β A := by
  have hs : ∀ (γ : Form M) t, (((0 : M → ℍ[ℝ]), A t) : Pair M) - (0, γ) = (0, A t - γ) :=
    fun γ t => by simp
  constructor
  · intro h
    have h3 := h.antiSelfDual
    have h4 := h.atBot
    have h5 := h.atTop
    simp only [hs, timeCurvature_temporal] at h3 h4 h5
    exact ⟨h.isConnection, h.smooth_snd, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨contMDiff_const, h2, fun t x => ⟨rfl, fun a => (h1 t a).2 x⟩, ?_⟩, ?_, ?_⟩
    · simpa only [timeCurvature_temporal] using h3
    · simpa only [hs] using h4
    · simpa only [hs] using h5

variable [CompactSpace M]

/-- The linearisation is carried by conjugation to that at the transform. -/
theorem cylinderOperator_cylinderTransform (hu : IsSmoothFamily u) (hug : ∀ t, u t ∈ gaugeGroup M)
    (hX : ∀ t, IsConnection (X t).2) (hw : w ∈ sections e) :
    cylinderOperator P π (cylinderTransform e u X) (timeConj u w) =
      timeConj u (cylinderOperator P π X w) := by
  funext t
  have hinv : ∀ s x, (u s x)⁻¹ = star (u s x) := fun s => inv_eq_star_of_mem_gaugeGroup (hug s)
  have h2 := mul_star_of_mem_gaugeGroup (hug t)
  have hsu := isSmoothFamily_star hu
  have hd : ∀ {f : ℝ → M → ℍ[ℝ]}, IsSmoothFamily f → ∀ x,
      deriv (fun s => star (u s x) * f s x * u s x) t +
        ⁅star (u t x) * deriv (fun s => u s x) t, star (u t x) * f t x * u t x⁆ =
      star (u t x) * deriv (fun s => f s x) t * u t x := fun {f} hf x => by
    have h := congrFun₂ (familyTimeDeriv_mul (isSmoothFamily_mul hsu hf) hu) t x
    rw [congrFun₂ (familyTimeDeriv_mul hsu hf) t x, familyTimeDeriv_star hu hug] at h
    rw [show deriv (fun s => star (u s x) * f s x * u s x) t = _ from h, Ring.lie_def,
      mul_assoc _ (u t x) (star (u t x) * _), ← mul_assoc (u t x), h2, one_mul]
    simp only [familyTimeDeriv]
    noncomm_ring
  have hb : ∀ (p q : ℍ[ℝ]) x, ⁅star (u t x) * p * u t x, star (u t x) * q * u t x⁆ =
      star (u t x) * ⁅p, q⁆ * u t x := fun p q x => by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
    simp only [← mul_assoc (u t x), h2, one_mul]
  have ht : timeConj u w t = (fun x => star (u t x) * (w t).1 x * u t x,
      fun a x => star (u t x) * (w t).2 a x * u t x) := by simp [timeConj, gaugeConj, hinv]
  simp only [cylinderOperator, linearizedOperator, Pi.add_apply, timeBracket, ht]
  rw [show hessian P π (cylinderTransform e u X t).2 _ = _ from
    hessian_gaugeTransform P π (hug t) (hX t) (isSmoothPair_of_mem_sections hw t)]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp only [timeDeriv, timeConj, gaugeConj, hinv, cylinderTransform, Prod.fst_add, Prod.fst_sub,
      Pi.add_apply, Pi.sub_apply, linearizedOperator, timeBracket]
    linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring))
      hd (f := fun s => (w s).1) hw.1 x + hb ((X t).1 x) ((w t).1 x) x
  · simp only [timeDeriv, timeConj, gaugeConj, hinv, cylinderTransform, Prod.snd_add, Prod.snd_sub,
      Pi.add_apply, Pi.sub_apply, linearizedOperator, timeBracket]
    linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring))
      hd (f := fun s => (w s).2 a) (hw.2.1 a) x + hb ((X t).1 x) ((w t).2 a x) x

/-- **Index one is gauge invariant**, for gauge transformations of the cylinder with bounded
derivatives. -/
theorem isIndexOneOperator_cylinderTransform (hu : IsSmoothFamily u)
    (hug : ∀ t, u t ∈ gaugeGroup M) (hub : ∀ n, IsFamilyBounded e univ (fun _ => 1) n u)
    (hX : ∀ t, IsConnection (X t).2) (h : IsIndexOneOperator e (cylinderOperator P π X)) :
    IsIndexOneOperator e (cylinderOperator P π (cylinderTransform e u X)) :=
  h.congr (timeConjEquiv hug) (fun _ hw => timeConj_mem_sections hu hug hub hw)
    (fun _ hw => timeConj_mem_sections (isSmoothFamily_star hu)
      (fun t => star_mem_gaugeGroup (hug t)) (fun n => (hub n).star hu) hw)
    fun _ hw => cylinderOperator_cylinderTransform hu hug hX hw

variable [T2Space M]

/-- **The temporal gauge**: a gauge transformation with bounded derivatives carries an instanton to
a trajectory with the same start. -/
theorem IsCylinderInstanton.exists_temporal {α β : Form M}
    (h : IsCylinderInstanton P π (-o) α β X) (hα : IsConnection α) (hβ : IsConnection β) :
    ∃ (u : ℝ → M → ℍ[ℝ]) (g : M → ℍ[ℝ]) (A : ℝ → Form M), IsSmoothFamily u ∧
      (∀ t, u t ∈ gaugeGroup M) ∧ (∀ n, IsFamilyBounded e univ (fun _ => 1) n u) ∧
      g ∈ gaugeGroup M ∧ cylinderTransform e u X = (fun t => (0, A t)) ∧
      IsFlowLine P π α (gaugeTransform e g β) A := by
  have hz : IsSmoothFamily fun (_ : ℝ) (_ : M) => (0 : ℍ[ℝ]) := contMDiff_const
  have hsplit : ∀ {S : Set ℝ} {γ : Form M}, IsConnection γ →
      IsExpSmall e S (fun t => X t - (0, γ)) →
      IsExpSmall e S (fun t => ((X t).1, (0 : Form M))) ∧
        IsExpSmall e S fun t => (0, (X t).2 - γ) := fun {S γ} hγ hS => by
    have h1 : IsSmoothFamily fun t => (X t - (0, γ)).1 := by simpa using h.smooth_fst
    have h2 : ∀ a, IsSmoothFamily fun t => (X t - (0, γ)).2 a := fun a =>
      (h.smooth_snd a).sub ((hγ a).1.comp contMDiff_snd)
    obtain ⟨δ, hδ, hb⟩ := (isExpSmall_iff_isFamilyBounded h1 h2).1 hS
    exact ⟨(isExpSmall_iff_isFamilyBounded (u := fun t => ((X t).1, (0 : Form M))) h.smooth_fst
        fun _ => hz).2 ⟨δ, hδ, fun n => ⟨(hb n).1.congr fun t x => by simp,
          fun _ => isFamilyBounded_zero _ _ n⟩⟩,
      (isExpSmall_iff_isFamilyBounded (u := fun t => (0, (X t).2 - γ)) hz h2).2
        ⟨δ, hδ, fun n => ⟨isFamilyBounded_zero _ _ n, (hb n).2⟩⟩⟩
  obtain ⟨hbot, hbot'⟩ := hsplit hα h.atBot
  obtain ⟨htop, htop'⟩ := hsplit hβ h.atTop
  have hφ : IsExpSmall e univ fun t => ((X t).1, (0 : Form M)) := by
    simpa only [Iic_union_Ici] using isExpSmall_union hbot htop
  obtain ⟨u, g, hu, hug, hg, hud, -, hflow⟩ := exists_isFlowLine_of_gaugedFlow (P := P) (π := π)
    hα hβ h.isConnection h.smooth_snd h.smooth_fst (fun t x => (h.re_eq_zero t x).1) hφ
    (fun t a x => by
      have h1 := h.antiSelfDual t a x
      simp only [orientedField_opposite, Pi.neg_apply, timeCurvature] at h1
      linear_combination (norm := module) h1) hbot' htop'
  refine ⟨u, g, _, hu, hug, isFamilyBounded_temporalGauge (v := fun t => ((X t).1, (0 : Form M)))
    ⟨h.smooth_fst, fun _ => hz, fun t x => ⟨(h.re_eq_zero t x).1, fun _ => rfl⟩, hφ⟩ hu hud, hg,
    funext fun t => Prod.ext (funext fun x => ?_) rfl, hflow⟩
  simp only [cylinderTransform, (hud t x).deriv, Pi.zero_apply]
  noncomm_ring

variable {a b : IrreducibleCriticalClass P π} (d : OrientationData P π)

/-- Every instanton of index one from `a` to `b` is gauge equivalent to a trajectory from the
representative of `a`. -/
theorem exists_trajectory_of_mem (hX : X ∈ cylinderInstantons P π a b) :
    ∃ p ∈ indexOneTrajectories d a b, IsTranslateEquivalent e X fun t => (0, p.1 t) := by
  obtain ⟨α, β, v, hαa, hβb, hv, hv1, hX, hone⟩ := hX
  have hXv : IsTranslateEquivalent e X (cylinderTransform e v X) := ⟨0, v, hv, hv1, by simp⟩
  have h1 : ∀ γ : Form M, gaugeTransform e (fun _ => 1) γ = γ := fun γ =>
    funext fun i => funext fun x => by simp [gaugeTransform, deriv_of_const]
  obtain ⟨B, hB, hBa⟩ := exists_point_gaugeTransform P π d a one_mem_gaugeGroup
  obtain ⟨B', hB', hBb⟩ := exists_point_gaugeTransform P π d b one_mem_gaugeGroup
  rw [h1] at hB hB'
  obtain ⟨k, hk, hkα⟩ := exists_gauge_of_mk_eq P π (hαa.trans hBa.symm)
  obtain ⟨l, hl, hlβ⟩ := exists_gauge_of_mk_eq P π (hBb.trans hβb.symm)
  obtain ⟨u, g, A, hu, hug, hub, hg, hA, hflow⟩ := hX.exists_temporal α.2.1.1 β.2.1.1
  have hks : IsSmoothFamily fun (_ : ℝ) x => k x := hk.1.comp contMDiff_snd
  have hAk : cylinderTransform e (fun t x => u t x * k x) (cylinderTransform e v X) =
      fun t => (0, gaugeTransform e k (A t)) := by
    rw [cylinderTransform_mul hu hug hks (fun _ => hk), hA]
    funext t
    exact Prod.ext (funext fun x => by simp [cylinderTransform]) rfl
  refine ⟨(fun t => gaugeTransform e k (A t), fun x => l x * g x * k x),
    ⟨mul_mem_gaugeGroup (mul_mem_gaugeGroup hl hg) hk, ?_, ?_⟩,
    hXv.trans ⟨0, _, isSmoothFamily_mul hu hks,
      fun t x => by rw [norm_mul, (hug t).2, hk.2, one_mul], by simpa using hAk.symm⟩⟩
  · rw [← hB, hkα, gaugeTransform_mul e (mul_mem_gaugeGroup hl hg) hk, gaugeTransform_mul e hl hg,
      ← hB', ← hlβ]
    exact isFlowLine_gaugeTransform hk α.2.1.1 (isConnection_gaugeTransform e hg β.2.1.1) hflow
  · have h := isIndexOneOperator_cylinderTransform (isSmoothFamily_mul hu hks)
      (fun t => mul_mem_gaugeGroup (hug t) hk) (fun n => ((hub n).mul (fun _ => zero_le_one) hu hks
        (isFamilyBounded_const_time hk.1 univ n)).mono subset_rfl fun t _ => by simp)
      hX.isConnection hone
    rw [hAk, cylinderOperator_temporal] at h
    exact h

variable {d}

omit [T2Space M] in
/-- The trajectories from the representative of `a` that are equivalent to an instanton are the
translates of one. -/
theorem setOf_equivalent_eq {p : (ℝ → Form M) × (M → ℍ[ℝ])} (hp : p ∈ indexOneTrajectories d a b)
    (h : IsTranslateEquivalent e X fun t => (0, p.1 t)) :
    {A | IsExpSmall e (Iic 0) (fun t => (0, A t - d.rep a)) ∧
      IsTranslateEquivalent e X fun t => (0, A t)} = translationOrbit p.1 := by
  have hs := fun {A : ℝ → Form M} (hA : IsExpSmall e (Iic 0) fun t => (0, A t - d.rep a)) =>
    tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hA
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hirr : IsIrreducible e (d.rep a) := (show B.1 = d.rep a from hB) ▸ B.2.2
  ext A
  constructor
  · rintro ⟨hA, hXA⟩
    exact (h.symm.trans hXA).exists_eq_translate hirr (hs hp.2.1.2.2.2.1) (hs hA)
  · rintro ⟨c, rfl⟩
    refine ⟨(isFlowLine_translate hp.2.1 (isConnection_rep d a)
      (isConnection_gaugeTransform e hp.1 (isConnection_rep d b)) c).2.2.2.1, h.trans
      ⟨c, fun _ _ => 1, contMDiff_const, fun _ _ => norm_one, ?_⟩⟩
    rw [cylinderTransform_one]

variable (d a b)

/-- **The moduli space of trajectories is the space of gauge classes of instantons modulo
translation.**  The classes of the perturbed instantons of index one from `a` to `b` on `ℝ × M`, in
any gauge, under the gauge transformations of `ℝ × M` and the translations of time correspond to the
points of `trajectoryOrbits d a b`: the point of a class is the set of its members in temporal gauge
which start at the representative of `a`. -/
theorem exists_moduliEquiv :
    ∃ Φ : Quot (fun X Y : cylinderInstantons P π a b => IsTranslateEquivalent e X.1 Y.1) ≃
        trajectoryOrbits d a b,
      ∀ X A, A ∈ (Φ (Quot.mk _ X)).1 ↔ IsExpSmall e (Iic 0) (fun t => (0, A t - d.rep a)) ∧
        IsTranslateEquivalent e X.1 fun t => (0, A t) := by
  have hone : ∀ X : cylinderInstantons P π a b, ∃ O : trajectoryOrbits d a b,
      {A | IsExpSmall e (Iic 0) (fun t => (0, A t - d.rep a)) ∧
        IsTranslateEquivalent e X.1 fun t => (0, A t)} = O.1 := fun X => by
    obtain ⟨p, hp, h⟩ := exists_trajectory_of_mem d X.2
    exact ⟨⟨_, mem_trajectoryOrbits_iff.2 ⟨p, hp, rfl⟩⟩, setOf_equivalent_eq hp h⟩
  choose F hF using hone
  have hmem : ∀ X A, A ∈ (F X).1 ↔ IsExpSmall e (Iic 0) (fun t => (0, A t - d.rep a)) ∧
      IsTranslateEquivalent e X.1 fun t => (0, A t) := fun X A => by rw [← hF]; rfl
  refine ⟨Equiv.ofBijective (Quot.lift F fun X Y h => Subtype.ext (Set.ext fun A => ?_))
    ⟨?_, fun O => ?_⟩, hmem⟩
  · rw [hmem, hmem]
    exact and_congr_right fun _ => ⟨h.symm.trans, h.trans⟩
  · rintro ⟨X⟩ ⟨Y⟩ h
    obtain ⟨p, hp, hX⟩ := exists_trajectory_of_mem d X.2
    have h' : p.1 ∈ (F Y).1 := (show F X = F Y from h) ▸ (hmem X p.1).2 ⟨hp.2.1.2.2.2.1, hX⟩
    exact Quot.sound (hX.trans ((hmem Y p.1).1 h').2.symm)
  · obtain ⟨p, hp, hO⟩ := mem_trajectoryOrbits_iff.1 O.2
    obtain ⟨α, hα, hαa⟩ := exists_point_gaugeTransform P π d a one_mem_gaugeGroup
    obtain ⟨β, hβ, hβb⟩ := exists_point_gaugeTransform P π d b hp.1
    rw [show gaugeTransform e (fun _ => 1) (d.rep a) = d.rep a from
      funext fun i => funext fun x => by simp [gaugeTransform, deriv_of_const]] at hα
    refine ⟨Quot.mk _ ⟨fun t => (0, p.1 t), α, β, fun _ _ => 1, hαa, hβb, contMDiff_const,
      fun _ _ => norm_one, ?_, ?_⟩, Subtype.ext ?_⟩
    · rw [cylinderTransform_one, hα, hβ, isCylinderInstanton_temporal_iff, isInstanton_opposite_iff]
      exact hp.2.1
    · rw [cylinderTransform_one, cylinderOperator_temporal]
      exact hp.2.2
    · exact (hF _).symm.trans ((setOf_equivalent_eq hp (.refl _)).trans hO)

end FurtherNotions.InstantonFloer

end
