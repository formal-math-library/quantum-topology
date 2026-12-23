/-
Solutions of class `L²_k` over the cylinder are carried to trajectories by gauge transformations.
-/
import Canon.Lemmas.ComplementaryLemmas.InstantonFamilies.FramingForms
import Canon.Lemmas.InstantonFloer.Instanton
import Canon.Lemmas.InstantonFloer.SobolevSections.TrajectorySolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.OfSolution
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevLimits
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevSolutions
import Canon.Lemmas.FurtherProofs.SingularCobordism.WeakGauge
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge
import Canon.Lemmas.FurtherProofs.SingularForms.RegularSlice

/-!
# Solutions of class `L²_k` over the cylinder

Let the critical points of the perturbed Chern-Simons functional be non-degenerate.  A gauge
transformation carries a solution of class `L²_k`, with `k ≥ 3`, of the equation of
anti-self-duality over the cylinder to a trajectory: to a smooth solution without `dt` part, which
tends exponentially to critical points.

## Main results

* `FurtherProofs.Orbifold.IsSphere.exists_isSolutionOn_of_mem_cylinderSolutions`: a gauge
  transformation carries them to smooth solutions over the orbifold.
* `SingularInstanton.exists_isFlowLine_of_mem_cylinderSolutions`: **the solutions.**
* `SingularInstanton.IsFlowLine.mem_cylinderSolutions`: the converse.
-/

open scoped Manifold Quaternion
open Set Filter Module SingularInstanton
open FurtherProofs.InstantonKnot (pathForm readPath readPath_productGram)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace SingularInstanton

variable {V W : Set ℍ[ℝ]} {G : Gram} {A₀ α α' β β' : Form} {f : Form → ℝ}

/-- Exponential decay only depends on the values on an open part of the sphere. -/
private theorem IsExpSmall.congr_restrict (hW : IsOpen W) (hV : V = W ∩ Metric.sphere 0 1)
    {s : Set ℝ} {u u' : PairPath} (h : IsExpSmall V G A₀ s u)
    (e : ∀ t, restrict V (u' t) = restrict V (u t)) : IsExpSmall V G A₀ s u' := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun j l => (h j l).imp fun C hC t ht x hx => ?_⟩
  have h1 : restrict V (timeDeriv^[j] u' t) = restrict V (timeDeriv^[j] u t) := by
    have h2 := congrFun (iterate_timeDeriv_restrict V u' j) t
    have h3 := congrFun (iterate_timeDeriv_restrict V u j) t
    rw [funext e] at h2
    exact h2.symm.trans h3
  have h4 {x : ℍ[ℝ]} (hx : x ∈ V) : (timeDeriv^[j] u' t).1 x = (timeDeriv^[j] u t).1 x ∧
      ∀ a, (timeDeriv^[j] u' t).2 a x = (timeDeriv^[j] u t).2 a x := by
    have h5 := congrFun (congrArg Prod.fst h1) x
    have h6 (a : Fin 3) := congrFun (congrFun (congrArg Prod.snd h1) a) x
    simp only [restrict, indicator_of_mem hx] at h5 h6
    exact ⟨h5, h6⟩
  obtain ⟨h5, h6⟩ := ComplementaryLemmas.iterate_extendedHessian_congr_of_eqOn hW hV G A₀ l
    (fun x hx => (h4 hx).1) fun a x hx => (h4 hx).2 a
  simpa only [pairNorm, h5 hx, h6 _ hx] using hC t ht x hx

/-- The limits of a trajectory only matter on the open part of the sphere. -/
theorem IsFlowLine.congr (hW : IsOpen W) (hV : V = W ∩ Metric.sphere 0 1) {A : ℝ → Form}
    (h : IsFlowLine V G A₀ f α β A) (hα : ∀ a, EqOn (α' a) (α a) V)
    (hβ : ∀ a, EqOn (β' a) (β a) V) : IsFlowLine V G A₀ f α' β' A := by
  have h1 {α α' : Form} (hα : ∀ a, EqOn (α' a) (α a) V) (t : ℝ) :
      restrict V (0, A t - α') = restrict V (0, A t - α) :=
    Prod.ext rfl (funext fun a => indicator_congr fun x hx => congrArg (A t a x - ·) (hα a hx))
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.congr_restrict hW hV (h1 hα),
    h.2.2.2.2.congr_restrict hW hV (h1 hβ)⟩

end SingularInstanton

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice] [CompactSpace (Cover (𝓡 3) N.Slice)]
  {V : Set ℍ[ℝ]} {G R : Gram} {A₀ α β : Form} {r : N.Slice → ℍ[ℝ]} {f : Form → ℝ} {A : PairPath}
  {k : ℕ}

omit [ConnectedSpace N.Slice] in
/-- The difference from the joining connection over the orbifold. -/
private theorem exists_mem_limitSpace (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) (hα : α ∈ criticalSet V G A₀ f)
    (hβ : β ∈ criticalSet V G A₀ f) {b : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : N.bundle.IsConnectionPath b) (hbα : ∀ t ≤ -2, b t = toForm V R r N.bundle (α - A₀))
    (hbβ : ∀ t, 2 ≤ t → b t = toForm V R r N.bundle (β - A₀))
    (hbr : ∀ p : ℝ × N.Slice, r p.2 ∈ V → pathForm b p = readPath (fun _ x => productGram (R x))
      (Prod.map id r) (joiningConnection A₀ α β - fun _ => (0, A₀)) p) (hk : 3 ≤ k)
    (hA : A ∈ cylinderSolutions V G A₀ f α β k) :
    ∃ J ∈ limitSpace N.cylinder.formJet (N.cylinder.formSize k), ∀ᵐ p ∂N.frame.cylinder.volume,
      InstantonKnot.toForm (N.bundle.cylinder.imaginaryForms.jetValue J p) = readPath
        (fun _ x => productGram (R x)) (Prod.map id r) (A - joiningConnection A₀ α β) p := by
  let X : {B // N.term.IsCritical B} := ⟨_, (h.isCritical_toForm_iff hf hα.1).2 hα.2⟩
  let Y : {B // N.term.IsCritical B} := ⟨_, (h.isCritical_toForm_iff hf hβ.1).2 hβ.2⟩
  obtain ⟨hbc, L, hL⟩ := SliceDatum.pathForm_mem_constant (X := X) (Y := Y) hb hbα hbβ
  refine ((Supplements.isCobordism_cylinder h).mem_sobolevForms_iff (W := N.cylinder) hbc hbr
    (𝒯 := cylinderForms V G A₀) ⟨L, ?_⟩ (fun u => h.mem_cylinderForms_iff) (by omega)).1 hA.1
  exact fun e y s t hs ht => (hL e s y hs).trans (hL e t y ht).symm

/-- Solutions over the orbifold, with the smooth connections which tend to them. -/
private theorem exists_isSolutionOn (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) (hN : N.term.IsRegular) (hα : α ∈ criticalSet V G A₀ f)
    (hβ : β ∈ criticalSet V G A₀ f) {X Y : {B // N.term.IsCritical B}}
    (hX : X.1 = toForm V R r N.bundle (α - A₀)) (hY : Y.1 = toForm V R r N.bundle (β - A₀))
    (hk : 3 ≤ k) (hA : A ∈ cylinderSolutions V G A₀ f α β k) :
    ∃ (b : ℕ → ℝ × N.Slice → FormSpace) (b₀ c : ℝ × N.Slice → FormSpace) (u : ℝ × N.Slice → ℍ[ℝ]),
      (c ∈ N.cylinder.near fun | .inl _ => X | .inr _ => Y) ∧ N.term.IsSolutionOn univ c ∧
        N.bundle.cylinder.IsWeakGauge b₀ c u ∧
        (∀ n, N.bundle.cylinder.IsConnection (b n)) ∧ TendstoUniformly b b₀ atTop ∧
          ∀ᵐ p ∂N.frame.cylinder.volume, b₀ p = readPath (fun _ x => productGram (R x))
            (Prod.map id r) (A - fun _ => (0, A₀)) p := by
  have h0 := Supplements.isCobordism_cylinder h
  obtain ⟨b, hb, hbα, hbβ, hbr⟩ := h.exists_isConnectionPath_joining hα.1 hβ.1
  let B : ∀ e, {B // (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) e).term.IsCritical B}
    | .inl _ => X
    | .inr _ => Y
  have hB (e : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) e).bundle.IsIrreducible (B e).1 := by
    rcases e with e | e
    exacts [fun φ hφ h0 => hN.eq_zero_of_covForm X.2 ⟨hφ, .of_compactSpace _, h0⟩,
      fun φ hφ h0 => hN.eq_zero_of_covForm Y.2 ⟨hφ, .of_compactSpace _, h0⟩]
  have hW (U : Set (ℝ × N.Slice)) (hU : IsClopen U) (hne : U.Nonempty) :
      ∃ y ∈ U, 0 < N.cylinder.time y := by
    obtain rfl := (isClopen_iff.1 hU).resolve_left hne.ne_empty
    obtain ⟨y⟩ : Nonempty N.Slice := inferInstance
    have hy := ((N.cylinder.endAt (.inr 0)).mem_source_map (1, y)).2
      (show (0 : ℝ) < 1 * 1 by norm_num)
    exact ⟨_, mem_univ _, by
      rw [N.cylinder.isEndSystem.apply_map (.inr 0) (1, y) hy]
      exact (show (0 : ℝ) < 1 * 1 by norm_num)⟩
  obtain ⟨c, c₀, d, u, hc, hc₀, hcA, hd, hdB, hu⟩ :=
    h0.exists_isSolution_of_mem_sobolevSolutions (W := N.cylinder) (B := B)
      (h.isPathTermOf_line hf) hW
      (fun e => ⟨0, fun A _ t y _ => by rcases e with e | e <;> exact one_smul ℝ _⟩) hB
      (SliceDatum.pathForm_mem_constant (X := X) (Y := Y) hb
        (fun t ht => (hbα t ht).trans hX.symm) fun t ht => (hbβ t ht).trans hY.symm) hbr
      (fun u hu => by
        obtain ⟨w, hw, hc, rfl⟩ := h.mem_cylinderForms_iff.1 hu
        exact ⟨w, hw, hc, fun x hx => (h0.readPath_ofPath hx).symm⟩) hk hA
  exact ⟨c, c₀, d, u, hdB, ⟨hd.isConnection, fun t _ y i => by
    have h1 := hd.selfDualCurvature_add i (t, y)
    rwa [SliceTerm.line_toFun] at h1⟩, hu, hc, hc₀, hcA⟩

/-- **Solutions of class `L²_k` over the orbifold**: a weak gauge transformation carries them to
smooth solutions. -/
theorem exists_isSolutionOn_of_mem_cylinderSolutions (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) (hN : N.term.IsRegular) (hα : α ∈ criticalSet V G A₀ f)
    (hβ : β ∈ criticalSet V G A₀ f) {X Y : {B // N.term.IsCritical B}}
    (hX : X.1 = toForm V R r N.bundle (α - A₀)) (hY : Y.1 = toForm V R r N.bundle (β - A₀))
    {b : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : N.bundle.IsConnectionPath b)
    (hbX : ∀ t ≤ -2, b t = X.1) (hbY : ∀ t, 2 ≤ t → b t = Y.1)
    (hbr : ∀ p : ℝ × N.Slice, r p.2 ∈ V → pathForm b p = readPath (fun _ x => productGram (R x))
      (Prod.map id r) (joiningConnection A₀ α β - (fun _ => (0, A₀) : PairPath)) p) (hk : 3 ≤ k)
    (hA : A ∈ cylinderSolutions V G A₀ f α β k) :
    ∃ J ∈ limitSpace N.cylinder.formJet (N.cylinder.formSize k),
      (∃ c ∈ N.cylinder.near fun | .inl _ => X | .inr _ => Y, N.term.IsSolutionOn univ c ∧
        ∃ u, N.bundle.cylinder.IsWeakGauge (pathForm b + fun p =>
          InstantonKnot.toForm (N.bundle.cylinder.imaginaryForms.jetValue J p)) c u) ∧
        ∀ᵐ p ∂N.frame.cylinder.volume,
          InstantonKnot.toForm (N.bundle.cylinder.imaginaryForms.jetValue J p) = readPath
            (fun _ x => productGram (R x)) (Prod.map id r) (A - joiningConnection A₀ α β) p := by
  have h0 := Supplements.isCobordism_cylinder h
  have h1 := h.exists_mem_limitSpace hf hα hβ hb (fun t ht => (hbX t ht).trans hX)
    (fun t ht => (hbY t ht).trans hY) hbr hk hA
  have h2 := h.exists_isSolutionOn hf hN hα hβ hX hY hk hA
  obtain ⟨J, hJ, hJA⟩ := h1
  obtain ⟨-, b₀, c, u, hcX, hc, hu, -, -, hb₀⟩ := h2
  refine ⟨J, hJ, ⟨c, hcX, hc, u, hu.congr ?_ .rfl⟩, hJA⟩
  filter_upwards [hb₀, hJA, h0.ae_mem] with p h1 h2 hp
  rw [Pi.add_apply, h1, h2, hbr p hp, ← InstantonKnot.readPath_add, sub_add_sub_cancel']

/-- **Solutions of class `L²_k`** over the cylinder are carried to trajectories by gauge
transformations.  The limit for negative times may be kept. -/
theorem exists_isFlowLine_of_mem_cylinderSolutions (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) (hN : N.term.IsRegular) (hα : α ∈ criticalSet V G A₀ f)
    (hβ : β ∈ criticalSet V G A₀ f) (hk : 3 ≤ k) (hA : A ∈ cylinderSolutions V G A₀ f α β k) :
    ∃ β' ∈ criticalSet V G A₀ f,
      (∃ g ∈ gaugeGroup V, ∀ i, EqOn (β' i) (gaugeTransform g β i) V) ∧
        ∃ a, IsFlowLine V G A₀ f α β' a ∧
          (fun t => (0, a t)) ∈ sobolevGaugeOrbit (fun _ => V) A := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have h0 := Supplements.isCobordism_cylinder h
  let X : {B // N.term.IsCritical B} := ⟨_, (h.isCritical_toForm_iff hf hα.1).2 hα.2⟩
  let Y : {B // N.term.IsCritical B} := ⟨_, (h.isCritical_toForm_iff hf hβ.1).2 hβ.2⟩
  have h1 := h.exists_isSolutionOn hf hN hα hβ (X := X) (Y := Y) rfl rfl hk hA
  obtain ⟨b, b₀, c, u, hcX, hc, hu, hb, hb₀, hbA⟩ := h1
  have hcl : c ∈ N.cylinder.withLimits (SliceDatum.limits ⟦X⟧ ⟦Y⟧) := by
    convert N.cylinder.near_subset _ hcX using 3 with e
    rcases e with e | e <;> rfl
  obtain ⟨Z, a, hZ, ha, g, hg, e⟩ := N.exists_isTrajectory hE hN hc X hcl
  have hβ' := h.add_ofForm_mem_criticalSet hf Z.2
  obtain ⟨hX', hl⟩ := ha.exists_orderSize_left_le hE
  obtain ⟨hY', hr⟩ := ha.exists_orderSize_right_le hE
  refine ⟨_, hβ', ?_, fun t => A₀ + ofForm V R r (a t), ?_, h0.mem_sobolevGaugeOrbit hb hb₀
    ha.isFlowLine.isConnectionPath.isConnection_pathForm
    (hu.trans (e ▸ QuaternionBundle.isWeakGauge_gaugeTransform hg)) hbA fun p hp => ?_⟩
  · obtain ⟨g, hg, h1⟩ := (h.isGaugeEquivalent_toForm_iff hβ.1 hβ'.1).1 (by
      rw [add_sub_cancel_left, h.toForm_ofForm Z.2.1]
      exact Quotient.exact hZ.symm)
    exact ⟨g, hg, fun i q hq => (h1 i q hq).symm⟩
  · refine (h.isFlowLine_ofForm hf ha.isFlowLine hX'.1 hY'.1 hl hr).congr h.isReading.isOpen
      h.eq_inter_sphere (fun i q hq => ?_) fun _ _ _ => rfl
    rw [Pi.add_apply, Pi.add_apply, h.ofForm_toForm _ _ hq, Pi.sub_apply, Pi.sub_apply,
      add_sub_cancel]
  · have h1 : ((fun t => (0, A₀ + ofForm V R r (a t))) - (fun _ => (0, A₀)) : PairPath) p.1 =
        (0, ofForm V R r (a p.1)) := Prod.ext (sub_zero _) (add_sub_cancel_left _ _)
    rw [readPath_productGram, h1]
    exact PiLp.ext (Fin.cases rfl fun i => congrArg (fun v => v i)
      ((congrFun (h.toForm_ofForm (ha.isFlowLine.isConnectionPath.isConnection p.1)) p.2).symm.trans
        (toForm_apply _ hp)))

end FurtherProofs.Orbifold.IsSphere

namespace SingularInstanton

open FurtherProofs.Orbifold OrbifoldSpace

variable {n k : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
  {A₀ α β : Form} {f : Form → ℝ} {A : PairPath}

set_option maxSynthPendingDepth 3 in
/-- **The three-sphere with a tame perturbation** is a closed connected orbifold with a bundle and a
slice term. -/
theorem IsTame.exists_connected_sliceDatum (hf : IsTame Γ.complement G A₀ f)
    (hG : IsOrbifoldMetric Γ G) (hA₀ : IsSingularModel Γ A₀) :
    ∃ (N : SliceDatum (𝓡 3)) (R : Gram) (r : N.Slice → ℍ[ℝ]), ConnectedSpace N.Slice ∧
      CompactSpace (Cover (𝓡 3) N.Slice) ∧ IsSphere Γ.complement G A₀ R N.bundle r ∧
        IsTermOf Γ.complement R r G A₀ f N.term := by
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hA₀
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have _ : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  obtain ⟨P, -, hP⟩ := h.exists_sliceTerm_of_isTame (fun _ => mem_regular_coneSphere hζ) hf
  exact ⟨{ Slice := ConeSphere ζ, frame := T, bundle := F, term := P }, R, fun x => x.1,
    inferInstanceAs (ConnectedSpace (ConeSphere ζ)),
    inferInstanceAs (CompactSpace (Cover (𝓡 3) (ConeSphere ζ))), h, h.isTermOf hP⟩

/-- **Trajectories are solutions of class `L²_k`** over the cylinder. -/
theorem IsFlowLine.mem_cylinderSolutions {a : ℝ → Form} (hf : IsTame Γ.complement G A₀ f)
    (hG : IsOrbifoldMetric Γ G) (hA₀ : IsSingularModel Γ A₀)
    (hα : α ∈ criticalSet Γ.complement G A₀ f) (hβ : β ∈ criticalSet Γ.complement G A₀ f)
    (ha : IsFlowLine Γ.complement G A₀ f α β a) (hk : 3 ≤ k) :
    (fun t => (0, a t)) ∈ cylinderSolutions Γ.complement G A₀ f α β k := by
  obtain ⟨N, R, r, _, _, h, hN⟩ := hf.exists_connected_sliceDatum hG hA₀
  exact h.mem_cylinderSolutions hN hα hβ ha hk

/-- **Solutions of class `L²_k`** over the cylinder, for `k ≥ 3`, are carried to trajectories by
gauge transformations, if the critical points are non-degenerate.  The limit for negative times may
be kept. -/
theorem exists_isFlowLine_of_mem_cylinderSolutions (hf : IsTame Γ.complement G A₀ f)
    (hG : IsOrbifoldMetric Γ G) (hA₀ : IsSingularModel Γ A₀)
    (hi : ∀ β ∈ criticalSet Γ.complement G A₀ f, HasInjectiveHessian Γ.complement G A₀ f β)
    (hα : α ∈ criticalSet Γ.complement G A₀ f) (hβ : β ∈ criticalSet Γ.complement G A₀ f)
    (hk : 3 ≤ k) (hA : A ∈ cylinderSolutions Γ.complement G A₀ f α β k) :
    ∃ β' ∈ criticalSet Γ.complement G A₀ f,
      (∃ g ∈ gaugeGroup Γ.complement, ∀ i, EqOn (β' i) (gaugeTransform g β i) Γ.complement) ∧
        ∃ a, IsFlowLine Γ.complement G A₀ f α β' a ∧
          (fun t => (0, a t)) ∈ sobolevGaugeOrbit (fun _ => Γ.complement) A := by
  obtain ⟨N, R, r, _, _, h, hN⟩ := hf.exists_connected_sliceDatum hG hA₀
  exact h.exists_isFlowLine_of_mem_cylinderSolutions hN (h.isRegular hN hi) hα hβ hk hA

end SingularInstanton
