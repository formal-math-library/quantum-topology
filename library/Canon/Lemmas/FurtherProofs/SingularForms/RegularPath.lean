/-
Regular paths of singular connections over the three-sphere.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Onto
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.SingularForms.Paths
import Canon.Lemmas.FurtherProofs.SingularForms.SphereHessian

/-!
# Regular paths over the three-sphere

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  The linearised
flow equation along a path of singular connections on the complement of the link is onto if the one
along the path of connections over the orbifold is.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsDecayingPath.map`: parallel maps of decaying paths.
* `FurtherProofs.Orbifold.isDecayingPath_imaginaryPairs`: decaying paths of imaginary pairs.
* `FurtherProofs.Orbifold.IsSphere.isRegularPath_iff`: regular paths.
-/

open scoped ContDiff Quaternion NNReal
open SingularInstanton Set
open FurtherProofs.InstantonKnot (readPair readForm pairsIn valuesIn imaginary)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The derivative of a path in a subspace. -/
private theorem hasDerivAt_coe {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {W₀ : Submodule ℝ W} {v : ℝ → W₀} {d : W₀} {t : ℝ} (hv : HasDerivAt v d t) :
    HasDerivAt (fun s => (v s).1) d.1 t := W₀.subtypeL.hasFDerivAt.comp_hasDerivAt t hv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Parallel maps** of decaying paths. -/
theorem MetricBundle.IsDecayingPath.map {n : ℕ} {T : MetricFrame I X n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V' : Type*}
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {F : MetricBundle T V}
    {F' : MetricBundle T V'} {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) (h1 : ∀ v, ‖L v‖ ≤ ‖v‖)
    {u : ℝ → X → V} (hu : F.IsDecayingPath u) : F'.IsDecayingPath fun t x => L (u t x) := by
  have hc : IsParallel F.cylinder F'.cylinder L :=
    { turn := fun {k p} hk v => hL.turn (k := k) (x := p.2) hk v
      form := fun {k p} hk i v =>
        Fin.cases (map_zero L).symm (fun i => hL.form (k := k) (x := p.2) hk i v) i }
  obtain ⟨h2, δ, hδ, h3⟩ := hu
  exact ⟨hc.isSmooth h2, δ, hδ, fun m => (h3 m).imp fun C hC p =>
    (hc.orderSize_le h1 m h2 p).trans (hC p)⟩

variable {T : MetricFrame I X 3} {F : QuaternionBundle T}

/-- Decaying paths of pairs with imaginary values. -/
theorem isDecayingPath_imaginaryPairs {v : ℝ → X → pairsIn imaginary (valuesIn 3 imaginary)} :
    F.imaginaryPairs.IsDecayingPath v ↔ (F.prod F.forms).IsDecayingPath fun t x => (v t x).1 := by
  have h := F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms
  refine ⟨fun hv => hv.map (MetricBundle.isParallel_subtype h) fun v => le_rfl, fun hv => ?_⟩
  have h1 := hv.map (MetricBundle.isParallel_projection h) fun v =>
    Submodule.norm_orthogonalProjectionOnto_apply_le _ v
  simp only [ContinuousLinearMap.coe_coe,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h1
  exact h1

namespace IsSphere

variable {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {R : Gram} {r : X → ℍ[ℝ]} {x : X} {φ : Form → ℝ}

omit [TopologicalSpace X] in
/-- The linearised operator over the complement. -/
private theorem readPair_linearizedOperator (hx : r x ∈ V) (A : ℝ → Form) (u : PairPath) (t : ℝ) :
    readPair R r (linearizedOperator V G φ A u t) x =
      readPair R r (timeDeriv u t) x + readPair R r (perturbedHessian V G φ (A t) (u t)) x := by
  rw [← readPair_add]
  have h1 (w : Pair) : readPair R r (SingularInstanton.restrict V w) x = readPair R r w x := by
    simp only [readPair, readForm, SingularInstanton.restrict, indicator_of_mem hx]
  exact h1 _

/-- The slices of a decaying path. -/
private theorem isOrbifoldSmooth_of_mem {u : PairPath} (hu : u ∈ sections V G A₀) (t : ℝ) :
    IsOrbifoldSmooth V G A₀ (u t) := by
  obtain ⟨h1, h2, h0, δ, hδ, h3⟩ := hu
  refine ⟨h1.comp (contDiff_prodMk_right t).contDiffOn fun _ hq => hq, fun a =>
    (h2 a).comp (contDiff_prodMk_right t).contDiffOn fun _ hq => hq, fun q hq =>
      ⟨(h0 t q).1, fun a => ((h0 t q).2.2 a).1⟩, fun l => ?_⟩
  obtain ⟨C, hC⟩ := h3 0 l
  exact ⟨_, fun q hq => hC t (mem_univ t) q hq⟩

variable [MeasurableSpace E] [BorelSpace E]

omit [I.Boundaryless] in
/-- The derivative in time of a path of pairs. -/
private theorem hasDerivAt_readPair (h : IsSphere V G A₀ R F r) {u : PairPath}
    (hu : u ∈ sections V G A₀) (hx : r x ∈ V) (t : ℝ) :
    HasDerivAt (fun s => readPair R r (u s) x) (readPair R r (timeDeriv u t) x) t := by
  have hn : ‖r x‖⁻¹ • r x = r x := by
    have h0 := h.isReading.norm_eq_one (lift x)
    rw [Function.comp_apply, proj_lift] at h0
    rw [h0, inv_one, one_smul]
  have hd {g : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ V}) :
      HasDerivAt (fun s => g s (r x)) (deriv (fun s => g s (r x)) t) t := by
    have h1 := hg.comp (contDiff_prodMk_left (r x)).contDiffOn (s := univ) fun s _ => by
      rwa [mem_ofPred_eq, hn]
    have h2 := (contDiffOn_univ.1 h1).differentiable (by simp) t
    simp only [Function.comp_def, hn] at h2
    exact h2.hasDerivAt
  have h1 (i : Fin 3) : HasDerivAt (fun s => ∑ a, R (r x) i a • (u s).2 a (r x))
      (∑ a, R (r x) i a • (timeDeriv u t).2 a (r x)) t := HasDerivAt.fun_sum fun a _ =>
    (hd (g := fun s => (u s).2 a) (hu.2.1 a)).const_smul (R (r x) i a)
  have h2 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm.hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_pi.2 h1)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    ).symm.hasFDerivAt.comp_hasDerivAt t ((hd hu.1).prodMk h2)

variable [CompactSpace (Cover I X)]

/-- The sections of a decaying path. -/
private theorem isDecayingPath_toSection (h : IsSphere V G A₀ R F r) {u : PairPath}
    (hu : u ∈ sections V G A₀) :
    (F.prod F.forms).IsDecayingPath fun t => toSection V R r F (u t) := by
  obtain ⟨h1, h2, -, δ, hδ, h3⟩ := hu
  obtain ⟨h4, h5⟩ := h.isSmooth_cylinder_toSection h1 h2 (w := fun t => Real.exp (-δ * |t|))
    (fun t => (Real.exp_pos _).le) (fun K => ⟨1, fun t _ => Real.exp_le_one_iff.2 (by
      nlinarith [abs_nonneg t])⟩) fun j l => (h3 j l).imp fun C hC t => hC t (mem_univ t)
  exact ⟨h4, δ, hδ, h5⟩

/-- Decaying paths of sections as paths of pairs. -/
private theorem ofSection_mem_sections (h : IsSphere V G A₀ R F r)
    {v : ℝ → X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
    (hv : (F.prod F.forms).IsDecayingPath v)
    (h0 : ∀ t x, (v t x).fst.re = 0 ∧ ∀ i, ((v t x).snd i).re = 0) :
    (fun t => ofSection V R r (v t)) ∈ sections V G A₀ := by
  obtain ⟨h1, δ, hδ, h2⟩ := hv
  obtain ⟨h3, h4⟩ := h.contDiffOn_ofSection h1
  refine ⟨h3, h4, fun t q => ?_, δ, hδ, fun j l => (h.exists_pairNorm_ofSection_le h1
    (fun t => (Real.exp_pos _).le) h2 j l).imp fun C hC t _ => hC t⟩
  by_cases hq : q ∈ V
  · have h5 := (h.isOrbifoldSmooth_ofSection (MetricBundle.IsSmooth.slice h1 t) (h0 t)).2.2.1 q hq
    exact ⟨h5.1, fun h => absurd hq h, fun a => ⟨h5.2 a, fun h => absurd hq h⟩⟩
  · have h6 : (ofSection V R r (v t)).1 q = 0 := indicator_of_notMem hq _
    have h7 (a : Fin 3) : (ofSection V R r (v t)).2 a q = 0 := indicator_of_notMem hq _
    exact ⟨by rw [h6]; rfl, fun _ => h6, fun a => ⟨by rw [h7]; rfl, fun _ => h7 a⟩⟩

/-- **Regular paths.** -/
theorem isRegularPath_iff [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {S : SliceTerm F}
    (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ φ S) {A : ℝ → Form}
    (hA : ∀ t, A t ∈ configurationSpace V G A₀)
    (hc : F.IsConnectionPath fun t => toForm V R r F (A t - A₀)) :
    IsRegularPath V G A₀ φ A ↔ S.IsOntoAlong hc := by
  have hu0 {u : PairPath} (hu : u ∈ sections V G A₀) (t : ℝ) := isOrbifoldSmooth_of_mem hu t
  let p {u : PairPath} (hu : u ∈ sections V G A₀) (t : ℝ) : SmoothSection F.imaginaryPairs :=
    .mk F.imaginaryPairs (fun x => ⟨toSection V R r F (u t) x, (h.re_toSection (hu0 hu t) x).1,
      (h.re_toSection (hu0 hu t) x).2⟩)
      ((MetricBundle.isSmooth_restrict _).2 (h.isSmooth_toSection (hu0 hu t)))
  have hp {u : PairPath} (hu : u ∈ sections V G A₀) :
      F.imaginaryPairs.IsDecayingPath fun t => p hu t :=
    isDecayingPath_imaginaryPairs.2 (h.isDecayingPath_toSection hu)
  refine ⟨fun h1 w hw => ?_, fun h1 w hw => ?_⟩
  · obtain ⟨u, hu, e⟩ := h1 _ (h.ofSection_mem_sections (isDecayingPath_imaginaryPairs.1 hw)
      fun t x => ⟨(w t x).2.1, (w t x).2.2⟩)
    refine ⟨p hu, hp hu, fun t x => ?_⟩
    have hv : F.imaginaryPairs.cylinder.IsSmooth fun q : ℝ × X => p hu q.1 q.2 := (hp hu).1
    refine (MetricBundle.hasDerivAt_cylinder (hv.isDiffAt (t, x))).congr_deriv ?_
    have h2 : (fun x => (hv.cylinder_deriv_zero.path t x).1) =
        fun x => ((w t - S.hessian (hc.isConnection t) (p hu t)) x).1 := by
      have hs (s : SmoothSection F.imaginaryPairs) : (F.prod F.forms).IsSmooth fun x => (s x).1 :=
        (MetricBundle.isSmooth_restrict _).1 s.isSmooth
      refine h.eq_of_eqOn (hs _) (hs _) fun x hx => ?_
      have h3 := hasDerivAt_coe (MetricBundle.hasDerivAt_cylinder (hv.isDiffAt (t, x)))
      have h4 := (h.hasDerivAt_readPair hu hx t).congr_of_eventuallyEq
        (.of_forall fun s => toSection_apply (F := F) (u s) hx)
      have h5 := (readPair_linearizedOperator (G := G) (φ := φ) hx A u t).symm.trans
        ((congrArg (fun v : PairPath => readPair R r (v t) x) e).trans (h.readPair_ofSection _ hx))
      rw [← h.coe_hessian hS (hA t) (hc.isConnection t) (hu0 hu t) (s := p hu t) rfl hx] at h5
      exact (h3.unique h4).trans (eq_sub_of_add_eq h5)
    exact Subtype.ext (congrFun h2 x)
  · obtain ⟨u, hu, hd⟩ := h1 (p hw) (hp hw)
    have hu' := h.ofSection_mem_sections (isDecayingPath_imaginaryPairs.1 hu)
      fun t x => ⟨(u t x).2.1, (u t x).2.2⟩
    refine ⟨_, hu', funext fun t => ?_⟩
    set L := linearizedOperator V G φ A (fun t => ofSection V R r fun x => (u t x).1) t with hL
    have h2 (q : ℍ[ℝ]) : L.1 q = (w t).1 q ∧ ∀ a, L.2 a q = (w t).2 a q := by
      by_cases hq : q ∈ V
      · obtain ⟨x, rfl⟩ := h.subset_range hq
        refine (h.readPair_inj hq).1 ?_
        have h3 := (hasDerivAt_coe (hd t x)).unique
          ((h.hasDerivAt_readPair hu' hq t).congr_of_eventuallyEq
            (.of_forall fun s => (h.readPair_ofSection (fun x => (u s x).1) hq).symm))
        have h4 := h.coe_hessian hS (hA t) (hc.isConnection t) (hu0 hu' t) (s := u t)
          (h.toSection_ofSection ((MetricBundle.isSmooth_restrict _).1 (u t).isSmooth)).symm hq
        rw [hL, readPair_linearizedOperator hq, ← h3, ← h4, ← toSection_apply (F := F) (w t) hq]
        exact sub_add_cancel _ _
      · exact ⟨(indicator_of_notMem hq _).trans ((hw.2.2.1 t q).2.1 hq).symm, fun a =>
          (indicator_of_notMem hq _).trans (((hw.2.2.1 t q).2.2 a).2 hq).symm⟩
    exact Prod.ext (funext fun q => (h2 q).1) (funext fun a => funext fun q => (h2 q).2 a)

end IsSphere

end FurtherProofs.Orbifold
