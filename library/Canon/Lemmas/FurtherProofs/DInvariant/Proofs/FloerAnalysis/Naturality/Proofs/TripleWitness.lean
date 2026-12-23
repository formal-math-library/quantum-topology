import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Naturality.Proofs.TripleAdmissible
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinAdmissible.WindingBound

/-!
# Witnesses for triples

On a Heegaard surface the pairing of a class is one additive function of the coefficients along
one family of cuts.  For a pair admitted for the class a set meeting every region is a witness,
which stays one while a family moves off it; then the triple of the move is admissible.  A family
wound often enough round finitely many others makes with each two of them an admissible triple.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.Isotopy.IsPairingFunction`: the pairing as a function of
  the coefficients.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Isotopy.isPairingWitness_of_admissible`: a witness of an
  admissible pair. -/

open Set Function Filter Topology

open scoped Manifold ContDiff

open HeegaardFloer (Flavour)

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Isotopy

open _root_.FloerAnalysis _root_.FloerAnalysis.Isotopy

open FurtherProofs.DInvariant

open HeegaardFloer.CurveFamily SpinAdmissible MOV

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A lift whose value vanishes off the two families has no coefficient on the first. -/
theorem coeff_eq_zero_of_value_eq_zero {F G : CutFamily X (Fin n)}
    (hF : ∀ i, F.curve i ⊆ closure (F.curve i \ G.union)) {v u : Fin n → ℤ} {L : C(X, ℝ)}
    (h : ∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = 0) : v = 0 := by
  funext i
  obtain ⟨p, hp⟩ := (F.isConnected i).nonempty
  obtain ⟨q, -, hq, hqG⟩ := mem_closure_iff.1 (hF i hp) univ isOpen_univ (mem_univ p)
  refine coeff_eq_of_localLift (F := F) (G := G) (φ := fun _ => 0) (n := v) (n' := 0) (m := u)
    (m' := 0) (E := L) (E' := fun _ => 0) isOpen_univ L.continuous.continuousOn
    continuousOn_const (fun x _ hx => ?_) (fun x _ _ => by simp) hq (mem_univ q) hqG
  have := h x hx
  rw [liftValue] at this
  push_cast
  linarith

/-- A multiple of the sum of the absolute values bounds an additive function. -/
theorem exists_nat_forall_abs_le (h : (Fin n → ℤ) →+ ℝ) :
    ∃ C : ℕ, ∀ v, |h v| ≤ C * ∑ i, |(v i : ℝ)| := by
  classical
  refine ⟨⌈∑ i, |h (Pi.single i 1)|⌉₊, fun v => ?_⟩
  have hsum : h v = ∑ i, (v i : ℝ) * h (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zsmul_eq_mul, ← map_zsmul, ← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hsum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum
    (f := fun i => |h (Pi.single i 1)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (Nat.le_ceil _)) (abs_nonneg _)

variable [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]
  {M : Type} [TopologicalSpace M] {ι : X → M} {f : Flavour} {h : (Fin n → ℤ) →+ ℝ}

section Abstract

variable {a b c : Fin n → Circle → X} {F G : CutFamily X (Fin n)} {w : X} {Q : Set X}

omit [CompactSpace X] [ConnectedSpace X] in
/-- **A set meeting every region of an admissible pair is a witness.** -/
theorem isPairingWitness_of_admissible (hι : IsEmbedding ι) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) (hF : F.union = Manifold3.circleSet a)
    (hG : G.union = Manifold3.circleSet b)
    (hmeet : ∀ x ∉ F.union ∪ G.union,
      ∃ q ∈ Q, q ∈ connectedComponentIn (univ \ (F.union ∪ G.union)) x)
    {R : Set M} (hR : R = ι '' (F.union ∪ G.union)ᶜ) {c₁ : (M → ℤ) → ℤ → Prop}
    (hc : ∀ φ k v u L, IsPeriodicLift F G {w} v u L →
      (∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = φ (ι x)) → c₁ φ k → (k : ℝ) = h v)
    (hex : ∀ φ, Manifold3.IsPeriodicDomain (range ι) (Manifold3.circleSet fun i => ι ∘ a i)
      (Manifold3.circleSet fun i => ι ∘ b i) {ι w} φ → ∃ k, c₁ φ k)
    (hadm : ∀ φ, Manifold3.IsPeriodicDomain (range ι) (Manifold3.circleSet fun i => ι ∘ a i)
      (Manifold3.circleSet fun i => ι ∘ b i) {ι w} φ → (∃ y ∈ R, φ y ≠ 0) → ∀ k, c₁ φ k →
      ((-1 : ℤ) ∈ f.levels → ∀ m : ℕ, k = 2 * m → ∃ y ∈ R, (m : ℤ) < φ y) ∧
      ((-1 : ℤ) ∉ f.levels → k = 0 → (∃ y ∈ R, 0 < φ y) ∧ ∃ y ∈ R, φ y < 0)) :
    IsPairingWitness f h F G {w} Q := by
  classical
  intro v u L hL hv
  obtain ⟨ψ, hψ, hψv⟩ := hL.exists_isPeriodicDomain
  set φ : M → ℤ := Function.extend ι ψ 0
  have hφ : ∀ x, φ (ι x) = ψ x := fun x => hι.injective.extend_apply _ _ x
  have hper : Manifold3.IsPeriodicDomain (range ι) (Manifold3.circleSet fun i => ι ∘ a i)
      (Manifold3.circleSet fun i => ι ∘ b i) {ι w} φ := by
    rw [← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_singleton,
      ← hF, ← hG]
    exact Diag.isPeriodicDomain_image hι ((funext hφ : φ ∘ ι = ψ).symm ▸ hψ)
  obtain ⟨k, hk⟩ := hex φ hper
  have hkv : (k : ℝ) = h v := hc φ k v u L hL (fun x _ => by rw [hφ, hψv]) hk
  have hX := exists_crossingCharts ha hb hab hF hG
  have hne : ∃ y ∈ R, φ y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hv (coeff_eq_zero_of_value_eq_zero (subset_closure_sdiff_union hX) (u := u) (L := L)
      fun x hx => ?_)
    rw [hψv, ← hφ, hcon (ι x) (hR ▸ mem_image_of_mem ι hx), Int.cast_zero]
  have key : ∀ y ∈ R, ∃ q ∈ Q, liftValue F G v u L q = φ y := by
    intro y hy
    rw [hR] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨q, hq, hqx⟩ := hmeet x hx
    exact ⟨q, hq, by rw [hψv, hφ, hψ.1 x ⟨mem_univ x, hx⟩ q hqx]⟩
  obtain ⟨hS, hW⟩ := hadm φ hper hne k hk
  refine ⟨fun hf m hm => ?_, fun hf h0 => ?_⟩
  · obtain ⟨y, hy, hlt⟩ := hS hf m (by rw [← hkv] at hm; exact_mod_cast hm)
    obtain ⟨q, hq, hqy⟩ := key y hy
    exact ⟨q, hq, by rw [hqy]; exact_mod_cast hlt⟩
  · obtain ⟨⟨y, hy, hlt⟩, y', hy', hlt'⟩ := hW hf (by rw [← hkv] at h0; exact_mod_cast h0)
    obtain ⟨q, hq, hqy⟩ := key y hy
    obtain ⟨q', hq', hqy'⟩ := key y' hy'
    exact ⟨⟨q, hq, by rw [hqy]; exact_mod_cast hlt⟩, q', hq', by rw [hqy']; exact_mod_cast hlt'⟩

end Abstract

section Manifold

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- The pairing of the class `s` is `h` of the coefficients of the dual maps on the cuts `F`. -/
def IsPairingFunction (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M) (ι : X → M)
    (F : CutFamily X (Fin n)) (s : Manifold.VectorFieldClass (𝓡 3) M)
    (h : (Fin n → ℤ) →+ ℝ) : Prop :=
  ∀ {α β : Fin n → Circle → M} {φ : M → ℤ} {k : ℤ} {v : Fin n → ℤ},
    HeegaardFloer.HasChernPairing o H₁ H₂ α β φ s k →
      (∀ θ, Continuous θ → (∀ x, ‖θ x‖ = 1) →
        HeegaardFloer.HasChernPairing.IsDual H₁ H₂ α β φ θ → HasCoefficient ι F θ v) →
      (k : ℝ) = h v

omit [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- A family whose combinations are those of `F` up to real functions has the same function. -/
theorem IsPairingFunction.congr {F F' : CutFamily X (Fin n)}
    (hh : IsPairingFunction o H₁ H₂ ι F s h)
    (hF : ∀ v, ∃ g : C(X, ℝ), ∀ x, (F'.combo v x : AddCircle (1 : ℝ)) =
      ((g x + F.combo v x : ℝ) : AddCircle (1 : ℝ))) : IsPairingFunction o H₁ H₂ ι F' s h :=
  fun {_ _ _ _ v} hk hc => hh hk fun θ h1 h2 h3 =>
    let ⟨g, hg⟩ := hF v
    (hc θ h1 h2 h3).of_coe_eq g hg

omit [CompactSpace X] [ConnectedSpace X] in
/-- **The pairings of a pair and of the reversed pair.**  With the lifts against the family that
carries the function they are its values at minus the coefficient and at the coefficient. -/
theorem IsPairingFunction.eq_of_lift {F G : CutFamily X (Fin n)} {a b : Fin n → Circle → X}
    (hh : IsPairingFunction o H₁ H₂ ι F s h) (hι : IsEmbedding ι) (hS : H₁ ∩ H₂ = range ι)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hF : F.union = Manifold3.circleSet a) (hG : G.union = Manifold3.circleSet b)
    {φ : M → ℤ} {k : ℤ} {w : X} {v u : Fin n → ℤ} {L : C(X, ℝ)}
    (hL : IsPeriodicLift F G {w} v u L)
    (hv : ∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = φ (ι x)) :
    (HeegaardFloer.HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) φ s k →
        (k : ℝ) = h (-v)) ∧
      (HeegaardFloer.HasChernPairing o H₁ H₂ (fun i => ι ∘ b i) (fun i => ι ∘ a i) φ s k →
        (k : ℝ) = h v) := by
  have hsurf : ∀ x, ι x ∈ H₁ ∩ H₂ := fun x => hS ▸ mem_range_self x
  have hmem : ∀ {c : Fin n → Circle → X} {U : Set X}, U = Manifold3.circleSet c → ∀ x,
      ι x ∈ Manifold3.circleSet (fun i => ι ∘ c i) ↔ x ∈ U := fun hc x => by
    rw [Manifold3.circleSet_comp, hι.injective.mem_set_image, hc]
  refine ⟨fun hk => hh hk fun θ h1 h2 h3 => (hasCoefficient_of_isDual hι.continuous hsurf
    (hmem hF) (hmem hG) (exists_crossingCharts ha hb hab hF hG) h1 h2 h3 hL hv).1,
    fun hk => hh hk fun θ h1 h2 h3 => (hasCoefficient_of_isDual hι.continuous hsurf
    (hmem hG) (hmem hF) (exists_crossingCharts hb ha (crosses_symm hab) hG hF) h1 h2 h3 hL.swap
      fun x hx => by rw [liftValue_swap]; exact hv x (by rwa [union_comm])).2⟩

end Manifold

end FurtherProofs.DInvariant.FloerAnalysis.Isotopy

end
