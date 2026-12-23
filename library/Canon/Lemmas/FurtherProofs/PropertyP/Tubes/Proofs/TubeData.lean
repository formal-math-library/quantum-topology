/-
Tubes in general position.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.ConstantSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RegularTerm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.TubeSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.TubeEnds

/-!
# Tubes in general position

A tube is a half of a twisted space which joins two parts of its neck.  If the perturbation is a
term of the connections on the slices, up to a short gap, then the tube is in general position, and
for each critical point of the term there is one solution of the smallest index, which has this
limit at both ends.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsTube.exists_forall_isSolution`: solutions on a tube.
* `FurtherProofs.PropertyP.TwistedHalf.IsTube.exists_isRegularData`: general position.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsTube

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MulAction (Fin 2 → ℤˣ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {g : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} (h : R.IsTube f.toFun A c φ τ j)
  (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
  {hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ}
  (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
    (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g (φ s))
  [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {κ : Type*} [Finite κ] {S : SliceTerm f.isFrame pairTwist} {x : κ → Form M} {m : κ → ℝ}
  (hS : S.IsFlatSystem x m) (ht : IsTwist f.toFun pairTwist)
include h hB hφ hS ht

/-- **Solutions on a tube** which tend to given critical points at both ends. -/
theorem exists_forall_isSolution : ∃ a > 0, ∀ ρ (P : Perturbation (I := 𝓡 4) R.toPiece.frame
    pairTwist) (D : Fin 4 → R.toPiece → ℍ[ℝ]) (Y : Fin 3 → N → ℍ[ℝ]) (k : ℤˣ → κ), IsGap a ρ →
      P.IsProductTerm S A j ρ → IsSolution R.toPiece.isLocalFrameOn P D →
      IsAsymptotic pairTwist hg B R.neck D Y →
      (∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x (k s) i y) →
      1 ≤ 2 * charge R.toPiece.isLocalFrameOn D + m (k (-1)) - m (k 1) ∨
        k 1 = k (-1) ∧ charge R.toPiece.isLocalFrameOn D = 0 ∧
          ∀ X, IsConnection (𝓡 4) pairTwist X → (∀ t, IsConstantAt A j X (x (k 1)) t) →
            IsGaugeEquivalent R.toPiece.frame pairTwist D X := by
  obtain ⟨a, ha, H⟩ := hS.exists_forall_isSolution ht h.isProductPart R.toPiece.isTwist
    (he := R.toPiece.isLocalFrameOn)
  refine ⟨a, ha, fun ρ P D Y k hρ hP hD hY hYk => ?_⟩
  have h1 : ∀ s : ℤˣ, ∀ ε > 0, ∀ᶠ t in atTop,
      IsNearSlice pairTwist f.isFrame (productForm A j D) (x (k s)) (-((s : ℤ) : ℝ) * t) ε :=
    fun s ε hε => by
      obtain ⟨r, hr, h2⟩ := hY ε hε
      filter_upwards [eventually_ge_atTop (r + 2)] with t ht
      have h3 := h.isNearSlice hB s (hφ s) hD.isConnection (hYk s) (hf := f.isFrame)
        (t := t - 2) (by linarith) (h2 (t - 2) (by linarith))
      rwa [sub_add_cancel] at h3
  exact H ρ P D (k 1) (k (-1)) hρ hP hD (by simpa using h1 1) (by simpa using h1 (-1))

omit [IsManifold (𝓡 3) ∞ N] hB hφ in
/-- **The constant solutions are regular.** -/
theorem exists_forall_isRegularInsertion [CompactSpace N] [T2Space N] : ∃ a > 0,
    ∀ ρ (P : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist) (D X : Fin 4 → R.toPiece → ℍ[ℝ]) k,
      IsGap a ρ → P.IsProductTerm S A j ρ → IsConnection (𝓡 4) pairTwist X →
      (∀ t, IsConstantAt A j X (x k) t) → IsConnection (𝓡 4) pairTwist D →
      (∃ K, ∀ i x, ‖D i x‖ ≤ K) → IsGaugeEquivalent R.toPiece.frame pairTwist D X →
      ∀ {ι ϑ : Type} [Fintype ι] [IsEmpty ι] [Fintype ϑ]
        (C : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ) (y : ι → R.toPiece), C.IsAdmissible P →
          IsRegularInsertion R.toPiece.isLocalFrameOn P C D y := by
  obtain ⟨P', π, hP'⟩ := hS.isHolonomyGradient.exists_gradient_eq
  have ht' := R.toPiece.isTwist
  choose a ha H using fun k => h.isProductPart.exists_forall_bijective_of_gap (S := S)
    R.toPiece.isLocalFrameOn ht' ht (hS.isCritical k).1 fun a ha =>
      SliceTerm.injective_of_isRegular ht (hS.isCritical k).1
        (fun b hb => SliceTerm.gradientDeriv_eq hP' (hS.isCritical k).1 hb) (hS.isRegular k)
          (((add_assoc _ _ _).symm.trans ha).trans (map_zero _).symm)
  obtain ⟨a₀, ha₀, haa⟩ : ∃ a₀ > 0, ∀ k, a₀ ≤ a k := by
    obtain ⟨s, hs, hsr⟩ := Pi.exists_forall_pos_add_lt ha
    exact ⟨s, hs, fun l => by simpa using (hsr l).le⟩
  obtain ⟨C₁, hC₁⟩ := R.exists_isSobolevPiece_univ
  have hC := R.isExhaustion.isEmbedded R.toPiece.isLocalFrameOn hC₁ pairTwist
  have hd := denseRange_smoothJet (he := R.toPiece.isLocalFrameOn) ht'
    ht'.isIsometricAction_twistForm.isTwistedProjection R.isExhaustion
  obtain ⟨N₀, hN₀⟩ := R.exists_structureFunction_le
  refine ⟨a₀, ha₀, fun ρ P D X k hρ hP hX hXk hD hD' hDX ι ϑ _ _ _ C y hC' => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ i x, ‖X i x‖ ≤ K := h.isProductPart.exists_norm_le_of_sliceForm_eq
    (fun i => ((hS.isCritical k).1 i).1.continuous) (fun t y => (hXk t y).1)
      fun t => funext₂ fun i y => (hXk t y).2 i
  have hm := memLp_top_deformationPotential (he := R.toPiece.isLocalFrameOn)
    (fun i => (hX i).1.continuous) hN₀ hK
  have h1 := isLinearization_sliceDeriv (P := P) ht' hX hm hC hd
  have h2 := h1.isRegularInsertion (H k ρ P X _ (hρ.mono (haa k)) hP hX (fun t y => (hXk t y).1)
    (fun t => funext₂ fun i y => (hXk t y).2 i) h1) C y
  obtain ⟨v, hv, rfl⟩ := hDX.symm
  exact h2.gaugeTransform ht' hC hd hN₀ hC' hX ⟨K, hK⟩ hv hD' (Subsingleton.elim _ _)

/-- **A tube is in general position** if the gap is short, and its solutions of the smallest index
are the constant paths `X k` of critical points. -/
theorem exists_isRegularData [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
    [Nonempty N] [DecidableEq κ] (hφ' : ∀ z, ∃ s y, φ s y = z) {κ' : Type*}
    {Y : κ' → Fin 3 → N → ℍ[ℝ]} {p : κ' → ℤˣ → κ}
    (hY : ∀ k (s : ℤˣ) i y, Y k i (φ s y) = -((s : ℤ) : ℝ) • x (p k s) i y) {l : κ' → ℝ} {a₀ : ℝ}
    (hl : ∀ k, l k = m (p k (-1)) - m (p k 1) + a₀) :
    ∃ X : κ → Fin 4 → R.toPiece → ℍ[ℝ],
      (∀ k, IsConnection (𝓡 4) pairTwist (X k) ∧ ∀ t, IsConstantAt A j (X k) (x k) t) ∧
      ∃ a > 0, ∀ ρ (P : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist), IsGap a ρ →
        P.IsProductTerm S A j ρ → ∀ {ϑ : Type} [Fintype ϑ] (C : Insertions R.toPiece.frame
          (Fin 2 → ℤˣ) (Fin ([] : List (Place R.toPiece)).length) ϑ ℂ),
        (∀ (d : ℝ≥0) (S' : SliceTerm hg pairTwist) V, (R.later d).IsCountData S' V [] P C →
          (R.later d).IsRegularData S' V Y l a₀ [] P C) ∧
        R.IsSolutionSystem hg Y l a₀ P C fun k =>
          if p k 1 = p k (-1) then {(X (p k 1), Fin.elim0)} else ∅ := by
  have : IsEmpty (Fin ([] : List (Place R.toPiece)).length) := inferInstanceAs (IsEmpty (Fin 0))
  have ht' := R.toPiece.isTwist
  choose X hX hXx using fun k => h.isProductPart.exists_isConnection R.toPiece.isLocalFrameOn ht' ht
    h.isProductPart.contMDiff_time.continuous isOpen_univ isClosed_univ subset_rfl
      (hS.isCritical k).1
  have hXs : ∀ k t, sliceForm A j (X k) t = x k := fun k t =>
    funext₂ fun i y => (hXx k t trivial y).2 i
  have hE : ∀ k, energyDensity R.toPiece.isLocalFrameOn (X k) = 0 := fun k =>
    h.isProductPart.energyDensity_eq_zero ht' ht (hX k) (fun t y => (hXx k t trivial y).1) (hXs k)
      (hS.curvature_eq_zero k)
  obtain ⟨a₁, ha₁, H⟩ := h.exists_forall_isSolution hB hφ hS ht (hg := hg)
  obtain ⟨a₂, ha₂, H'⟩ := h.exists_forall_isRegularInsertion hS ht
  refine ⟨X, fun k => ⟨hX k, fun t => hXx k t trivial⟩, min a₁ a₂, lt_min ha₁ ha₂,
    fun ρ P hρ hP ϑ _ C => ?_⟩
  have key : ∀ k D, IsSolution R.toPiece.isLocalFrameOn P D →
      IsAsymptotic pairTwist hg B R.neck D (Y k) →
      1 ≤ 2 * charge R.toPiece.isLocalFrameOn D + l k - a₀ ∨ p k 1 = p k (-1) ∧
        charge R.toPiece.isLocalFrameOn D = 0 ∧
          IsGaugeEquivalent R.toPiece.frame pairTwist D (X (p k 1)) := fun k D hD hDk => by
    refine (H ρ P D (Y k) (p k) (hρ.mono (min_le_left _ _)) hP hD hDk (hY k)).imp (fun h1 => ?_)
      fun h1 => ⟨h1.1, h1.2.1, h1.2.2 _ (hX _) fun t => hXx _ t trivial⟩
    rw [hl]
    linarith
  refine ⟨fun d S' V hC => ⟨hC, ⟨hC.isAdmissible, isEmptyElim, fun y => ?_,
    fun {k D K y} hD hD' hDk _ => ?_⟩, fun {k b z} hb hz => ?_⟩, fun k b hb => ?_⟩
  · rw [eq_empty_of_isEmpty {i | ∃ g : Fin 2 → ℤˣ, g • y ∈ C.region i}, ncard_empty]
    exact Nat.card_pos
  · rw [Finset.eq_empty_of_isEmpty K, Finset.card_empty, Nat.cast_zero, mul_zero]
    rcases key k D hD ((isAsymptotic_later (L := R) hD.isConnection d).1 hDk) with h1 | ⟨h1, h2, -⟩
    · linarith
    · rw [h2, hl, h1]
      linarith
  · obtain ⟨hD, hD', hDk, rfl, -⟩ := hz
    rcases key k z.1 hD ((isAsymptotic_later (L := R) hD.isConnection d).1 hDk) with h1 | h1
    · simp only [List.length_nil, Nat.cast_zero, mul_zero] at hb
      linarith
    · exact H' ρ P z.1 _ (p k 1) (hρ.mono (min_le_right _ _)) hP (hX _) (fun t => hXx _ t trivial)
        hD.isConnection hD' h1.2.2 C z.2 hC.isAdmissible
  · rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero] at hb
    refine ⟨fun z hz => ?_, fun z ⟨hD, _, hDk, hb', _⟩ => ?_⟩
    · beta_reduce at hz
      split_ifs at hz with hk
      · obtain rfl := Finset.mem_singleton.1 hz
        have hc : charge R.toPiece.isLocalFrameOn (X (p k 1)) = 0 := by
          have h1 : ∀ z, chargeDensity R.toPiece.isLocalFrameOn (X (p k 1)) z = 0 := fun z =>
            abs_nonpos_iff.1 ((abs_chargeDensity_le _ _ z).trans_eq (congrFun (hE _) z))
          simp [charge, h1]
        refine ⟨(h.isProductPart.mem_solutionsNear ht' ht (hX _) (fun t y => (hXx _ t trivial y).1)
          (hXs _) (hS.curvature_eq_zero _) hP (hS.toFun_eq_zero _)).1,
            h.isProductPart.exists_norm_le_of_sliceForm_eq
              (fun i => ((hS.isCritical _).1 i).1.continuous) (fun t y => (hXx _ t trivial y).1)
                (hXs _), h.isAsymptotic hB hφ' (hX _) (fun t => hXx _ t trivial) (hE _)
                  fun s i y => ?_, ?_, isEmptyElim, Subsingleton.elim _ _⟩
        · rw [hY]
          rcases Int.units_eq_one_or s with rfl | rfl
          · rfl
          · rw [hk]
        · rw [hl, hk] at hb
          rw [hc]
          linarith
      · exact absurd hz (Finset.notMem_empty z)
    · rcases key k z.1 hD hDk with h1 | ⟨h1, -, h2⟩
      · rw [hb'] at h1
        linarith
      · beta_reduce
        rw [if_pos h1]
        exact ⟨_, ⟨Finset.mem_singleton_self _, h2, Subsingleton.elim _ _⟩, fun w hw =>
          Finset.mem_singleton.1 hw.1⟩

end FurtherProofs.PropertyP.TwistedHalf.IsTube
