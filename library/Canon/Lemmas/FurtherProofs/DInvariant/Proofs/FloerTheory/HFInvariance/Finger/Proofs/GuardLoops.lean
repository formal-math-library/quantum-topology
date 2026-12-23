import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.LoopGuard
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.Guard
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.StageTuples

/-!
# Loops at guarded generators

The domain of a class of index zero from a generator of a `Spinᶜ` structure to itself, taken from
its value `m` at the basepoint, is a periodic domain that pairs to `2 m`.  A guard reads such
domains, so the class vanishes off the circles as soon as it is non-negative at the guard and
zero at the basepoint, and, for a flavour with a negative level, as soon as it is non-negative at
the guard and the basepoint (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Lemmas 4.13 and 4.14).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.hasChernPairing_loop`: the pairing of the domain of a loop.
* `FurtherProofs.DInvariant.FloerTheory.IsGuard.hasLoopGuard`,
  `FurtherProofs.DInvariant.FloerTheory.IsGuard.hasStrongLoopGuard`: guards of loops.
* `FurtherProofs.DInvariant.FloerTheory.IsGuard.hasLoopGuard_spinTuples`,
  `FurtherProofs.DInvariant.FloerTheory.IsGuard.hasStrongLoopGuard_spinTuples`: on the tuples of the
  class of a pair of systems. -/

open scoped Manifold ContDiff

open Set Function Topology Canon HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open _root_.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis _root_.FloerAnalysis.MOV
  FurtherProofs.DInvariant.FloerAnalysis.MOV _root_.FloerAnalysis.Isotopy
  FurtherProofs.DInvariant.FloerAnalysis.Isotopy _root_.FloerAnalysis.SpinAdmissible

open FloerAnalysis.Degeneration

section Surface

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {H₁ H₂ : Set M}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {ι : S → M}

/-- **The pairing of a loop**: for a class of index zero from a generator of the class `s` to
itself with domain `f` and value `m` at the basepoint, the domain `m - f` pairs to `2 m`. -/
theorem hasChernPairing_loop (o : _root_.Manifold.Orientation (𝓡 3) M) {n d k : ℕ}
    (hk1 : k = 1) (hk : n + k - 1 = d) {a b : Fin d → Circle → S} {z : S}
    (hD : Manifold3.IsPointedHeegaardDiagram n k H₁ H₂ (fun i => ι ∘ a (Fin.cast hk i))
      (fun i => ι ∘ b (Fin.cast hk i)) fun _ => ι z)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : IsEmbedding ι)
    (hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) (hrange : range ι = H₁ ∩ H₂)
    (hS : Surface.IsOfType S n 0 0) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {p : Fin d → S} (hp : SymmetricProductSpace.mk p = x)
    {s : _root_.Manifold.VectorFieldClass (𝓡 3) M}
    (hps : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι z) (ι ∘ p) s)
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {f : S → ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ 0)
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a) (Manifold3.circleSet b) {z}
        (fun q => f z - f q) ∧
      HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
        (extend ι (fun q => f z - f q) 0) s (2 * f z) := by
  subst hk1 hk
  simp only [Fin.cast_eq_self] at hD
  have : ConnectedSpace S := hS.connectedSpace
  have : CompactSpace S := hS.compactSpace
  have hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a) (Manifold3.circleSet b) {z}
      (fun q => f z - f q) := by
    have := (hf.isPeriodicDomain_sub_const ha.isClosed_range hb.isClosed_range (B := {z})
      (n := f z) fun q hq => by rw [mem_singleton_iff.1 hq]).neg
    simpa [Pi.neg_def, Manifold3.circleSet, curveUnion] using this
  have : ConnectedSpace M := hD.isHeegaardSplitting.connectedSpace
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame o
  obtain ⟨⟨c, hc, hcx⟩, c', hc', hcx'⟩ := hx
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff c p).1 (hcx.trans hp.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff c' c).1 (hcx'.trans hcx.symm)
  have hcp : c = p ∘ π.symm := funext fun k => by simp [hπ]
  have hcs : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι z) (ι ∘ c) s :=
    hcp ▸ SpinClass.isGeneratorSpinClass_comp_perm π.symm hps
  obtain ⟨w, hw, v, hv, hball, hvs⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hcs
  obtain ⟨K, hK, hKe⟩ := SpinPairing.exists_hasChernPairing_tuple (n := n) hD he ho hι hemb hdι
    hrange ha hb hab hsa hsb hw τ hc (fun k => by simpa [hτ] using hc' (τ k)) hv hball hP
  obtain ⟨ψ, hψ, hg⟩ := exists_class_disc_sub_target ha hb hab
    ⟨⟨c, hc, hcx⟩, c', hc', hcx'⟩ ⟨⟨c, hc, hcx⟩, c', hc', hcx'⟩ ⟨⟨c, hc, hcx⟩, c', hc', hcx'⟩
    hμ hf hμ hf
  rw [sub_self] at hψ
  have hsum := eulerMeasure_add_pointMeasures_eq ha hb hab hsa hsb ⟨⟨c, hc, hcx⟩, c', hc', hcx'⟩
    ⟨⟨c, hc, hcx⟩, c', hc', hcx'⟩ hψ hμ hg hf (f z)
  rw [hS.eulerCharacteristic_eq_of_punctured,
    show (fun q => (f - f) q - f q + f z) = fun q => f z - f q from funext fun q => by
      simp only [Pi.sub_apply]; ring] at hsum
  rw [← IND.pointMeasure_mk, hcx] at hKe
  have h2 : (K : ℚ) = ((2 * f z : ℤ) : ℚ) := by
    push_cast at hsum ⊢
    linear_combination hKe + hsum
  refine ⟨hP, ?_⟩
  rw [← Int.cast_inj.1 h2, ← hvs]
  exact hK

end Surface

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier} {Q : Set A.diagram.Surface}

/-- A loop at a generator of the class gives the lift that a guard reads. -/
theorem IsGuard.exists_lift_loop (hQ : IsGuard o f s A A.diagram.lower A.diagram.upper Q)
    (hside : IsSide A.side) {x : A.diagram.Generator} (hx : x ∈ A.spinSet s)
    {φ : Cls A.diagram.lower A.diagram.upper x x} {g : A.diagram.Surface → ℤ}
    (hμ : IsMaslovIndex (range ∘ A.diagram.lower) (range ∘ A.diagram.upper) φ 0)
    (hg : IsDomain (range ∘ A.diagram.lower) (range ∘ A.diagram.upper) φ g)
    (m : Fin A.diagram.k) :
    (∃ V : A.diagram.Surface → ℝ, (∀ q ∈ Q, V q = g (A.diagram.w m) - g q) ∧
        IsFlavourWitness f (2 * g (A.diagram.w m)) V Q) ∨
      g (A.diagram.w m) = 0 ∧
        ∀ v ∈ offCurves (range ∘ A.diagram.lower) (range ∘ A.diagram.upper), g v = 0 := by
  obtain ⟨hQd, F, G, h, hFu, hGu, hh, hwit⟩ := hQ
  have hι := A.placed.isEmbedding
  have hS := A.closure_inter_compl
  obtain ⟨p, hp, hps⟩ := hx
  obtain rfl : Fin.cast A.k_eq_one.symm 0 = m := by
    have : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
    exact Subsingleton.elim _ _
  set z := A.diagram.w (Fin.cast A.k_eq_one.symm 0)
  have hD := (A.isComplexHeegaardDiagram hside).isPointed
  rw [show A.map ∘ A.diagram.w = fun _ => A.map z from funext fun m => congrArg A.map
    (mem_singleton_iff.1 ((range_w A (Fin.cast A.k_eq_one.symm 0)).le (mem_range_self m)))] at hD
  obtain ⟨hP, hc⟩ := hasChernPairing_loop o A.k_eq_one A.diagram.genus_add_k_sub_one hD
    A.placed.contMDiff hι A.placed.injective_mfderiv hS.symm A.diagram.isOfType
    A.diagram.isCurveFamily_lower A.diagram.isCurveFamily_upper A.diagram.crosses
    A.diagram.contMDiff_lower A.diagram.contMDiff_upper x.2 hp hps hμ hg
  set P : A.diagram.Surface → ℤ := fun q => g z - g q
  have he : extend A.map P 0 ∘ A.map = P := funext fun q => hι.injective.extend_apply P 0 q
  have himg := Diag.isPeriodicDomain_image hι (φ := extend A.map P 0) (by rwa [he])
  rw [image_univ, ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp, image_singleton] at himg
  have hw : z ∉ F.union ∪ G.union := by
    rw [hFu, hGu]
    exact A.diagram.w_notMem _
  obtain ⟨v, u, L, hL, hv⟩ := exists_lift_of_domain hι A.diagram.isCurveFamily_lower
    A.diagram.isCurveFamily_upper A.diagram.crosses hFu hGu hw himg
  have hK := (hh.eq_of_lift hι hS A.diagram.isCurveFamily_lower A.diagram.isCurveFamily_upper
    A.diagram.crosses hFu hGu hL hv).1 hc
  push_cast at hK
  rw [← range_w A (Fin.cast A.k_eq_one.symm 0)] at hL
  have hval : ∀ q ∉ F.union ∪ G.union, liftValue F G v u L q = g z - g q := fun q hq => by
    rw [hv q hq, hι.injective.extend_apply]
    simp [P]
  by_cases hv0 : v = 0
  · rw [hv0, neg_zero, map_zero] at hK
    have hz : g z = 0 := by exact_mod_cast (by linarith : (g z : ℝ) = 0)
    refine .inr ⟨hz, fun q hq => ?_⟩
    have hq' : q ∉ F.union ∪ G.union := by rwa [hFu, hGu]
    by_contra hne
    refine coeff_ne_zero A.isSystemPair_self hGu hL (x := q) ?_ hv0
    rw [hval q hq', hz, Int.cast_zero, zero_sub, neg_ne_zero]
    exact Int.cast_ne_zero.2 hne
  · refine .inl ⟨liftValue F G v u L, fun q hq => hval q ?_, ?_⟩
    · rw [hFu, hGu]
      exact disjoint_left.1 hQd hq
    · have := hwit v u L hL hv0
      rw [hK]
      exact this

/-- **A guard is a guard of loops** at fixed multiplicity at the basepoint, in every flavour. -/
theorem IsGuard.hasLoopGuard (hQ : IsGuard o f s A A.diagram.lower A.diagram.upper Q)
    (hside : IsSide A.side) : HasLoopGuard A.diagram (range A.diagram.w) Q (A.spinSet s) := by
  intro x hx φ g hμ hg hW hpos
  obtain ⟨V, hV, hwit⟩ | ⟨-, h0⟩ :=
    hQ.exists_lift_loop hside hx hμ hg (Fin.cast A.k_eq_one.symm 0)
  · rw [hW _ (mem_range_self _)] at hV hwit
    obtain ⟨q, hq, hlt⟩ : ∃ q ∈ Q, 0 < V q := by
      by_cases hf : (-1 : ℤ) ∈ f.levels
      · simpa using hwit.1 hf 0 (by simp)
      · exact (hwit.2 hf (by simp)).1
    have : (0 : ℝ) ≤ g q := by exact_mod_cast hpos q hq
    rw [hV q hq] at hlt
    simp only [Int.cast_zero] at hlt
    linarith
  · exact h0

/-- **For a flavour with a negative level a guard and the basepoint are a guard of loops** with
nothing prescribed. -/
theorem IsGuard.hasStrongLoopGuard (hQ : IsGuard o f s A A.diagram.lower A.diagram.upper Q)
    (hside : IsSide A.side) (hf : (-1 : ℤ) ∈ f.levels) :
    HasLoopGuard A.diagram ∅ (Q ∪ range A.diagram.w) (A.spinSet s) := by
  intro x hx φ g hμ hg _ hpos
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  obtain ⟨V, hV, hwit⟩ | ⟨-, h0⟩ := hQ.exists_lift_loop hside hx hμ hg m₀
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hpos _ (.inr (mem_range_self m₀)))
    obtain ⟨q, hq, hlt⟩ := hwit.1 hf n (by rw [hn]; simp)
    have : (0 : ℝ) ≤ g q := by exact_mod_cast hpos q (.inl hq)
    rw [hV q hq, hn] at hlt
    simp only [Int.cast_natCast] at hlt
    linarith
  · exact h0

variable {a b : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- The tuples of the class of a pair are generators of the class on its stage. -/
theorem spinTuples_subset_spinSet (g : A.IsSystemPair a b) :
    (Subtype.val ⁻¹' A.spinTuples s a b : Set g.diagram.Generator) ⊆ g.stage.spinSet s := by
  rintro x hx
  obtain ⟨_, _, _, hxs⟩ := (Stage.mem_spinTuples_iff (a := a) (c := b)
    ⟨g.lower.isSmoothEmbedding, g.lower.disjoint, fun k h => g.diagram.w_notMem k (.inl h),
      g.diagram.lower_component⟩
    ⟨g.upper.isSmoothEmbedding, g.upper.disjoint, fun k h => g.diagram.w_notMem k (.inr h),
      g.diagram.upper_component⟩
    g.crosses).1 hx
  exact hxs

/-- A guard of a pair is a guard of its loops at fixed multiplicity at the basepoint. -/
theorem IsGuard.hasLoopGuard_spinTuples (hQ : IsGuard o f s A a b Q) (g : A.IsSystemPair a b)
    (hside : IsSide A.side) :
    HasLoopGuard g.diagram (range A.diagram.w) Q (Subtype.val ⁻¹' A.spinTuples s a b) :=
  fun x hx => IsGuard.hasLoopGuard (A := g.stage) hQ hside x (spinTuples_subset_spinSet g hx)

/-- A guard of a pair and the basepoint guard its loops when a level is negative. -/
theorem IsGuard.hasStrongLoopGuard_spinTuples (hQ : IsGuard o f s A a b Q)
    (g : A.IsSystemPair a b) (hside : IsSide A.side) (hf : (-1 : ℤ) ∈ f.levels) :
    HasLoopGuard g.diagram ∅ (Q ∪ range A.diagram.w) (Subtype.val ⁻¹' A.spinTuples s a b) :=
  fun x hx =>
    IsGuard.hasStrongLoopGuard (A := g.stage) hQ hside hf x (spinTuples_subset_spinSet g hx)

end FurtherProofs.DInvariant.FloerTheory

end
