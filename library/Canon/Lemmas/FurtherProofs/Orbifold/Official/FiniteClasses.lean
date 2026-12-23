/-
The generators of the instanton homology of a closed bifold are finitely many.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GradientCovariance
import Canon.Lemmas.GaugeAnalysis.CritFinite.SpinPushSubseq
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Isolated
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FiniteBundles
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CriticalCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularClasses

/-!
# Finitely many generators

The critical connections on all marked bundles over a closed bifold have bounded curvature, so only
finitely many bundles have one.  If each of these has finitely many lifts up to isomorphism, then
there are finitely many marked bundles, and good data have finitely many classes on each of them.

## Main result

* `FurtherProofs.Orbifold.Official.finite_criticalClass`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)

noncomputable section

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {K U w : Set M}

/-- **Finitely many bundles** have critical connections: of infinitely many, infinitely many are
isomorphic to one. -/
private theorem exists_isBundleIso_strictMono {A : BifoldAtlas 3 (𝓡 3) M K} (g : BifoldMetric A)
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (π : InstantonWeb.Perturbation A U w)
    (c : ℕ → MarkedConnection A U w) (hc : ∀ k, (c k).form ∈ criticalForms g π (c k).spin) :
    ∃ (φ : ℕ → ℕ) (Q : BifoldBundle A) (τ : ℕ → FrameZeroForm A), StrictMono φ ∧
      ∀ k, (c (φ k)).bundle.IsBundleIso Q (τ k) := by
  obtain ⟨C, hC⟩ := exists_norm_curvatureForm_le g ho hA π
  obtain ⟨m, hm⟩ := (metricFrame g ho hA).exists_isCovered_of_norm_curvatureForm_le C
  let r : Setoid ℕ := ⟨fun j k => ∃ τ, (c j).bundle.IsBundleIso (c k).bundle τ,
    fun _ => ⟨_, isBundleIso_refl _⟩, fun ⟨_, h⟩ => ⟨_, isBundleIso_star h⟩,
    fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, isBundleIso_trans h h'⟩⟩
  have hr : Finite (Quotient r) := by
    by_contra hcon
    have := not_finite_iff_infinite.1 hcon
    let e (i : Fin m) : ℕ := (Infinite.natEmbedding (Quotient r) i).out
    obtain ⟨i, j, hij, V, hV, h⟩ := hm (fun i => quaternionBundle g ho hA (c (e i)).isConnection)
      0 (fun i => QuaternionBundle.isConnection_zero) fun i => hC _ (hc _)
    have h1 : e i ≈ e j := exists_isBundleIso g ho hA _ _ hV h
    have h2 := Quotient.sound h1
    simp only [e, Quotient.out_eq] at h2
    exact hij (Fin.ext ((Infinite.natEmbedding (Quotient r)).injective h2))
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber fun k => (⟦k⟧ : Quotient r)
  have hinf := Set.infinite_coe_iff.1 hq
  have h (k : ℕ) : ∃ τ, (c (Nat.nth (fun j => (⟦j⟧ : Quotient r) = q) k)).bundle.IsBundleIso
      (c q.out).bundle τ :=
    Quotient.exact ((Nat.nth_mem_of_infinite hinf k).trans q.out_eq.symm)
  choose τ hτ using h
  exact ⟨_, _, τ, Nat.nth_strictMono hinf, hτ⟩

/-- If a bundle has finitely many lifts, it has finitely many markings. -/
private theorem exists_finite_markings {A : BifoldAtlas 3 (𝓡 3) M K} {Q : BifoldBundle A}
    (hfin : ∃ s : Set (SpinLift Q (U \ (K ∪ w))), s.Finite ∧ ∀ L : SpinLift Q (U \ (K ∪ w)),
      ∃ L₀ ∈ s, L.IsCompatible L₀ (U \ (K ∪ w)) fun _ _ => 1) :
    ∃ s : Set (SpinLift Q (U \ (K ∪ w))), s.Finite ∧ (∀ L ∈ s, L.IsMarking U w) ∧
      ∀ L : SpinLift Q (U \ (K ∪ w)), L.IsMarking U w → ∃ L₀ ∈ s,
        L.IsCompatible L₀ (U \ (K ∪ w)) fun _ _ => 1 := by
  obtain ⟨s, hs, h⟩ := hfin
  choose f hf hf' using h
  have : Finite (f '' {L | L.IsMarking U w}) :=
    (hs.subset (image_subset_iff.2 fun L _ => hf L)).to_subtype
  choose p hp hpf using fun d : f '' {L | L.IsMarking U w} => d.2
  refine ⟨range p, finite_range p, ?_, fun L hL =>
    ⟨_, mem_range_self ⟨f L, mem_image_of_mem f hL⟩, ?_⟩⟩
  · rintro _ ⟨d, rfl⟩
    exact hp d
  · have h1 := isCompatible_symm (isBundleIso_refl Q) (hf' (p ⟨f L, mem_image_of_mem f hL⟩))
    rw [hpf] at h1
    simp only [star_one] at h1
    simpa using isCompatible_trans (isBundleIso_refl Q) subset_rfl (hf' L) h1

/-- **There are finitely many generators** if each bundle has finitely many lifts. -/
theorem finite_criticalClass [ConnectedSpace M] {a : FloerData (𝓡 3) K U w}
    (hA : ∀ i, Convex ℝ (a.atlas.domain i)) (hfin : ∀ P : BifoldBundle a.atlas,
      ∃ s : Set (SpinLift P (U \ (K ∪ w))), s.Finite ∧ ∀ L : SpinLift P (U \ (K ∪ w)),
        ∃ L₀ ∈ s, L.IsCompatible L₀ (U \ (K ∪ w)) fun _ _ => 1) : Finite a.CriticalClass := by
  borelize M
  by_contra hcon
  have := not_finite_iff_infinite.1 hcon
  let e := Infinite.natEmbedding a.CriticalClass
  choose c hc using fun k => Quot.exists_rep (e k)
  obtain ⟨φ, Q, τ, hφ, hτ⟩ := exists_isBundleIso_strictMono a.metric a.isOriented hA a.perturbation
    (fun k => (c k).1) fun k => (c k).2
  obtain ⟨ψ, L₀, hψ, hL₀, hL⟩ := exists_subseq_marking (exists_finite_markings (hfin Q))
    (fun k => (c (φ k)).1.spin) (fun k => (c (φ k)).1.isMarking) τ hτ
  choose hcrit c' hc' hcc' using fun k => exists_criticalPoint_of_iso a (c (φ (ψ k))) (hτ (ψ k)) hL₀
    (hL k)
  have hB (k : ℕ) := Marking.isConnection_carriedForm (hτ (ψ k)) (c (φ (ψ k))).1.isConnection
  let c₀ : MarkedConnection a.atlas U w := ⟨Q, _, hB 0, L₀, hL₀⟩
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm a.metric a.isOriented hA a.perturbation L₀ (hB 0)
  have : ConnectedSpace (Bifold a.atlas) := ‹ConnectedSpace M›
  have := S.finite_criticalClass (isRegular (c := c₀) hS a.isGood)
  have hd (k : ℕ) := isOneForm_sub (hB k) (hB 0)
  have hb (k : ℕ) : S.IsCritical (toForm a.metric hA (_ - _)) :=
    (isCritical_toForm_iff a.metric a.isOriented hA (hB 0) hS (hB k)).2 (hcrit k)
  refine not_injective_infinite_finite (fun k => (⟦⟨_, hb k⟩⟧ : S.CriticalClass)) fun j k h => ?_
  have key (k : ℕ) : toClass (c := c₀) hS ⟦⟨_, hb k⟩⟧ = e (φ (ψ k)) := by
    rw [toClass_mk, ← hc, ← hcc']
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    rw [hc']
    have h1 {B B' : FrameOneForm a.atlas} (h : B = B') (hB : Q.IsConnection B)
        (hB' : Q.IsConnection B') : (⟨Q, B, hB, L₀, hL₀⟩ : MarkedConnection a.atlas U w) =
          ⟨Q, B', hB', L₀, hL₀⟩ := by
      subst h
      rfl
    exact h1 ((congrArg _ (ofForm_toForm a.metric hA (hd k))).trans (add_sub_cancel _ _)) _ _
  exact (hφ.comp hψ).injective (e.injective ((key j).symm.trans ((congrArg _ h).trans (key k))))

end FurtherProofs.Orbifold.Official
