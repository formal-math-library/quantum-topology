import Canon.Bridge.Proofs.Surface.DehnLickorish.TwistAction
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Bridge.Proofs.Surface.RiemannSurfaceOrientable
import Canon.Lemmas.FloerApplications.Sutured.TupleLoops
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.HeegaardFloer.MaslovTransport

/-!
# Halving the domains of loops of classes

The boundary of a class from a generator to itself runs some whole numbers of times round the
circles, twice as often as half of its domain jumps if that domain is even.  Half the turns are
homotopic in the symmetric product: on a component with one entry the fundamental group has
unique roots, and on the others it is enough that the additive invariants of paths vanish, as they
do on the jumps of a function of compact support.  So the half jumps like the domain of a class.
This needs neither a connected surface nor more than one circle.

## Main results

* `FurtherProofs.DInvariant.FarFloer.isMulTorsionFree_fundamentalGroup`: roots are unique on a
  Riemann surface.
* `FurtherProofs.DInvariant.FarFloer.exists_class_half_jumps`: the class whose domain jumps as
  half the domain.
* `FurtherProofs.DInvariant.FarFloer.exists_isDomain_half_of_closed`: on a closed connected
  surface, up to a constant. -/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer

open _root_.FarFloer

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Roots are unique** in the fundamental group of a Riemann surface. -/
theorem isMulTorsionFree_fundamentalGroup [SecondCountableTopology S] (x : S) :
    IsMulTorsionFree (FundamentalGroup S x) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  let U : TopologicalSpace.Opens S := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hX := Surface.isOrientableManifold_of_riemannSurface (S := U)
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ U := HeegaardFloer.SmoothEmbedding.isManifold_real U
  have hint : ∀ y : U, (𝓘(ℝ, ℂ)).IsInteriorPoint y := fun _ =>
    BoundarylessManifold.isInteriorPoint
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U :=
    Canon.rechartedSpace (Homeomorph.refl U) hint L
  have : IsManifold (𝓡 2) ∞ U := Canon.isManifold_rechartedSpace (Homeomorph.refl U) hint L
  obtain ⟨o⟩ := hX.isSmoothlyOrientable (n := 2) (M := U)
  have h := (Canon.isMulTorsionFree_and_noncommutingPairsFree_of_surface (by simp)
    (fun _ => BoundarylessManifold.isInteriorPoint) o ⟨x, mem_connectedComponent⟩).1
  refine ⟨fun n hn a b hab => ?_⟩
  have hbij := Canon.bijective_map_val_of_connectedComponent_subset (L := (U : Set S))
    (x := x) mem_connectedComponent subset_rfl
  obtain ⟨a', rfl⟩ := hbij.2 a
  obtain ⟨b', rfl⟩ := hbij.2 b
  simp only [← map_pow] at hab
  exact congrArg _ (h.pow_left_injective hn (hbij.1 hab))

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Two paths along a closed curve whose angles have the same ends are homotopic. -/
theorem homotopic_of_angles {c : Circle → S} (hc : Continuous c) {y z : S} (P Q : Path y z)
    (θ θ' : C(I, ℝ)) (hP : ∀ t, P t = c (Circle.exp (θ t)))
    (hQ : ∀ t, Q t = c (Circle.exp (θ' t))) (h0 : θ 0 = θ' 0) (h1 : θ 1 = θ' 1) :
    P.Homotopic Q :=
  ⟨{ toFun := fun r => c (Circle.exp ((1 - (r.1 : ℝ)) * θ r.2 + r.1 * θ' r.2))
     continuous_toFun := by fun_prop
     map_zero_left := fun t => by simp [hP]
     map_one_left := fun t => by simp [hQ]
     prop' := fun s t ht => by
       rcases ht with rfl | rfl
       · show c (Circle.exp ((1 - (s : ℝ)) * θ 0 + s * θ' 0)) = P 0
         rw [hP, h0]
         congr 2
         ring
       · show c (Circle.exp ((1 - (s : ℝ)) * θ 1 + s * θ' 1)) = P 1
         rw [hP, h1]
         congr 2
         ring }⟩

/-- **Half an even domain jumps like the domain of a class.**  If the domain of a class from a
point to itself is twice a function of compact support, up to a constant, some class from that
point to itself has a domain with the jumps of the function. -/
theorem exists_class_half_jumps [SecondCountableTopology S] [Nonempty S] {d : ℕ}
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {x : SymmetricProductSpace S d} {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x}
    {H : S → ℤ} {e : ℤ} (hdom : IsDomain (range ∘ a) (range ∘ b) φ fun q => 2 * H q + e)
    {K : Set S} (hK : IsCompact K)
    (hHK : ∀ q ∈ offCurves (range ∘ a) (range ∘ b), q ∉ K → H q = 0) :
    ∃ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hv : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x x v),
      ∀ g, IsDomain (range ∘ a) (range ∘ b) (Quot.mk _ ⟨v, hv⟩) g →
        (∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) → HasJump (g - H) (a k) θ 0) ∧
          ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) → HasJump (g - H) (b k) θ 0 := by
  classical
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace ℂ S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hH : ∀ q ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 q, H z = H q := fun q hq =>
    (hdom.eventually_eq ha hb hq).mono fun z hz => by simpa using hz
  -- the boundary angles
  have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have harcA : ∀ t ∈ Icc (-(π / 2)) (π / 2),
      diskExtension u (Complex.exp (t * Complex.I)) ∈ torus (range ∘ a) := fun t ht => by
    rw [diskExtension, dif_pos (hball t)]
    refine hu.2.2.1 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc ht
  have harcB : ∀ t ∈ Icc (π / 2) (3 * π / 2),
      diskExtension u (Complex.exp (t * Complex.I)) ∈ torus (range ∘ b) := fun t ht => by
    rw [diskExtension, dif_pos (hball t)]
    refine hu.2.2.2 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  obtain ⟨va, hva⟩ := exists_isBoundaryLift ha harcA
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift hb harcB
  have hπ := ModelDisk.neg_pi_div_two_le_pi_div_two
  have hπ' := ModelDisk.pi_div_two_le_three_pi_div_two
  have hI : diskExtension u Complex.I = x := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.2.1 _ rfl
  have hmI : diskExtension u (-Complex.I) = x := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.1 _ rfl
  set s : Fin d → ℝ := fun k => va k (-(π / 2)) with hs_def
  set t' : Fin d → ℝ := fun k => vb k (3 * π / 2) with ht'_def
  have hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x := by
    rw [hva.2 _ (left_mem_Icc.2 hπ), ModelDisk.exp_neg_pi_div_two_mul_I, hmI]
  have ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x := by
    rw [hvb.2 _ (right_mem_Icc.2 hπ'), ModelDisk.exp_three_pi_div_two_mul_I, hmI]
  have hturn : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → ∀ (θ θ' : Fin d → ℝ),
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (θ k))) = x →
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (θ' k))) = x →
      ∀ k, ∃ m : ℤ, θ' k = θ k + m * (2 * π) := fun hc θ θ' h h' k => by
    have := (isClosedEmbedding_mk_curves hc).injective (a₁ := fun j => Circle.exp (θ' j))
      (a₂ := fun j => Circle.exp (θ j)) (h'.trans h.symm)
    exact Circle.exp_eq_exp.1 (congrFun this k)
  choose M₂ hM₂ using hturn ha s (fun k => va k (π / 2)) hs
    (by rw [hva.2 _ (right_mem_Icc.2 hπ), ModelDisk.exp_pi_div_two_mul_I', hI])
  choose N₂ hN₂ using hturn hb t' (fun k => vb k (π / 2)) ht'
    (by rw [hvb.2 _ (left_mem_Icc.2 hπ'), ModelDisk.exp_pi_div_two_mul_I', hI])
  have hw := fun w (hwa : ∀ k, w ∉ range (a k)) (hwb : ∀ k, w ∉ range (b k)) =>
    hasWindingAt_of_isDomain hu hdom (w := w) hwa hwb
  -- the numbers of turns are even, and half of them are the jumps of `H`
  have hhalf : ∀ {c : Circle → S} {θ : ℝ} {n : ℤ},
      HasJump (fun q => 2 * H q + e) c θ n → ∃ m, n = 2 * m ∧ HasJump H c θ m := fun {c θ n} h => by
    obtain ⟨ε, hε⟩ := h.exists
    simp only at hε
    refine ⟨H (sidePoint c θ ε) - H (sidePoint c θ (-ε)), by omega, ?_⟩
    filter_upwards [h] with δ hδ
    omega
  have hevenA : ∀ k, ∃ m : ℤ, M₂ k = 2 * m ∧ ∀ θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump H (a k) θ (crossCount θ (s k) (s k + m * (2 * π))) := fun k => by
    have hj : ∀ θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
        ∃ m, M₂ k = 2 * m ∧ HasJump H (a k) θ m := fun θ hθ => hhalf <| by
      have := hasJump_lower ha hb hu hva hw k θ hθ
      rwa [hM₂, DomainDetermines.crossCount_add_int_mul] at this
    obtain ⟨θ₀, hθ₀⟩ := DomainDetermines.exists_angle_notMem ha hb hab k
    obtain ⟨m, hm, -⟩ := hj θ₀ hθ₀
    refine ⟨m, hm, fun θ hθ => ?_⟩
    obtain ⟨m', hm', hjump⟩ := hj θ hθ
    rw [DomainDetermines.crossCount_add_int_mul, show m = m' by omega]
    exact hjump
  have hevenB : ∀ k, ∃ n : ℤ, N₂ k = 2 * n ∧ ∀ θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump H (b k) θ (crossCount θ (t' k + n * (2 * π)) (t' k)) := fun k => by
    have hj : ∀ θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
        ∃ m, -N₂ k = 2 * m ∧ HasJump H (b k) θ m := fun θ hθ => hhalf <| by
      have := hasJump_upper ha hb hu hvb hw k θ hθ
      rwa [crossCount_swap, hN₂, DomainDetermines.crossCount_add_int_mul] at this
    obtain ⟨θ₀, hθ₀⟩ := DomainDetermines.exists_angle_notMem hb ha
      (fun i j r r' h h0 => hab j i r' r h.symm (by
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
        linarith)) k
    obtain ⟨m, hm, -⟩ := hj θ₀ hθ₀
    refine ⟨-m, by omega, fun θ hθ => ?_⟩
    obtain ⟨m', hm', hjump⟩ := hj θ hθ
    rw [crossCount_swap, DomainDetermines.crossCount_add_int_mul, show -(-m) = m' by omega]
    exact hjump
  choose m hm hjA using hevenA
  choose n hn hjB using hevenB
  -- the tuples of loops
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (ht'.trans hs.symm)
  set p : Fin d → S := fun k => a k (Circle.exp (s k)) with hp_def
  have hpq : ∀ k, p k = b (ρ k) (Circle.exp (t' (ρ k))) := fun k => congrFun hρ k
  have hper : ∀ (θ : ℝ) (j : ℤ), Circle.exp (θ + j * (2 * π)) = Circle.exp θ := fun θ j =>
    Circle.exp_eq_exp.2 ⟨j, rfl⟩
  set A : ∀ k, Path (p k) (p k) := fun k =>
    (curvePath (a k) (ha.continuous k) (s k) (s k + m k * (2 * π))).cast rfl
      (by rw [hper])
  set B : ∀ k, Path (p k) (p k) := fun k =>
    (curvePath (b (ρ k)) (hb.continuous _) (t' (ρ k)) (t' (ρ k) + n (ρ k) * (2 * π))).cast
      (hpq k) (by rw [hper]; exact hpq k)
  -- the boundary of the class is twice round
  have hmemA : ∀ t : I, π * ((t : ℝ) - 1 / 2) ∈ Icc (-(π / 2)) (π / 2) := WhitneyPath.angle_mem
  have hmemB : ∀ t : I, π * (3 / 2 - (t : ℝ)) ∈ Icc (π / 2) (3 * π / 2) := fun t => by
    constructor <;> nlinarith [t.2.1, t.2.2, Real.pi_pos]
  let θA : Fin d → C(I, ℝ) := fun k => ⟨fun t => va k (π * ((t : ℝ) - 1 / 2)),
    (hva.1 k).comp_continuous (by fun_prop) hmemA⟩
  let θB : Fin d → C(I, ℝ) := fun k => ⟨fun t => vb k (π * (3 / 2 - (t : ℝ))),
    (hvb.1 k).comp_continuous (by fun_prop) hmemB⟩
  have hA0 : ∀ k, θA k 0 = s k := fun k => by
    show va k (π * (((0 : I) : ℝ) - 1 / 2)) = va k (-(π / 2))
    congr 1; push_cast; ring
  have hA1 : ∀ k, θA k 1 = s k + (2 * m k : ℤ) * (2 * π) := fun k => by
    rw [← hm, ← hM₂]
    show va k (π * (((1 : I) : ℝ) - 1 / 2)) = va k (π / 2)
    congr 1; push_cast; ring
  have hB0 : ∀ k, θB k 0 = t' k := fun k => by
    show vb k (π * (3 / 2 - ((0 : I) : ℝ))) = vb k (3 * π / 2)
    congr 1; push_cast; ring
  have hB1 : ∀ k, θB k 1 = t' k + (2 * n k : ℤ) * (2 * π) := fun k => by
    rw [← hn, ← hN₂]
    show vb k (π * (3 / 2 - ((1 : I) : ℝ))) = vb k (π / 2)
    congr 1; push_cast; ring
  set P : ∀ k, Path (p k) (p k) := fun k =>
    ⟨⟨fun t => a k (Circle.exp (θA k t)), (ha.continuous k).comp (by fun_prop)⟩,
      by simp [hA0, hp_def], by simp only [hA1, hper, hp_def]⟩
  set Q : ∀ k, Path (p k) (p k) := fun k =>
    ⟨⟨fun t => b (ρ k) (Circle.exp (θB (ρ k) t)), (hb.continuous _).comp (by fun_prop)⟩,
      by simp [hB0, hpq], by simp only [hB1, hper, hpq]⟩
  have hQP : (PathHomotopy.tuplePath Q).Homotopic (PathHomotopy.tuplePath P) := by
    refine ⟨{
      toFun := fun r => u (WhitneyPath.strip (r.2, r.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun t => ?_
      map_one_left := fun t => ?_
      prop' := fun r t ht => ?_ }⟩
    · have h := hvb.2 _ (hmemB t)
      rw [← coe_strip_left, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta] at h
      rw [← h]
      exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨ρ, rfl⟩
    · have h := hva.2 _ (hmemA t)
      rw [← coe_strip_right, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta] at h
      exact h.symm
    · have hz : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I ∨ (z : ℂ) = Complex.I →
          u z = SymmetricProductSpace.mk p := fun z hz => by
        rw [show SymmetricProductSpace.mk p = x from hs]
        rcases hz with hz | hz
        exacts [hu.1 z hz, hu.2.1 z hz]
      rcases ht with rfl | rfl
      · exact (hz _ (Or.inl (WhitneyPath.coe_strip_zero r))).trans (by
          simp [PathHomotopy.tuplePath])
      · exact (hz _ (Or.inr (WhitneyPath.coe_strip_one r))).trans (by
          simp [PathHomotopy.tuplePath])
  have hAA : ∀ k, ((A k).trans (A k)).Homotopic (P k) := fun k =>
    homotopic_of_angles (ha.continuous k) _ _
      ⟨fun t : I => s k + t * ((2 * m k : ℤ) * (2 * π)), by fun_prop⟩ (θA k)
      (fun t => by
        rw [Path.trans_apply]
        split_ifs with h
        · simp only [A, Path.cast_coe, curvePath]
          show a k (Circle.exp _) = a k (Circle.exp _)
          congr 2
          simp only [ContinuousMap.coe_mk]
          push_cast
          ring
        · simp only [A, Path.cast_coe, curvePath]
          show a k (Circle.exp _) = a k (Circle.exp _)
          refine congrArg (a k) (Circle.exp_eq_exp.2 ⟨-m k, ?_⟩)
          simp only [ContinuousMap.coe_mk]
          push_cast
          ring)
      (fun t => rfl) (by simp [hA0]) (by simp [hA1])
  have hBB : ∀ k, ((B k).trans (B k)).Homotopic (Q k) := fun k =>
    homotopic_of_angles (hb.continuous (ρ k)) _ _
      ⟨fun t : I => t' (ρ k) + t * ((2 * n (ρ k) : ℤ) * (2 * π)), by fun_prop⟩ (θB (ρ k))
      (fun t => by
        rw [Path.trans_apply]
        split_ifs with h
        · simp only [B, Path.cast_coe, curvePath]
          show b (ρ k) (Circle.exp _) = b (ρ k) (Circle.exp _)
          congr 2
          simp only [ContinuousMap.coe_mk]
          push_cast
          ring
        · simp only [B, Path.cast_coe, curvePath]
          show b (ρ k) (Circle.exp _) = b (ρ k) (Circle.exp _)
          refine congrArg (b (ρ k)) (Circle.exp_eq_exp.2 ⟨-n (ρ k), ?_⟩)
          simp only [ContinuousMap.coe_mk]
          push_cast
          ring)
      (fun t => rfl) (by simp [hB0]) (by simp [hB1])
  -- half round is homotopic
  have halone : ∀ i, (∀ j ≠ i, ConnectedComponents.mk (p j) ≠ ConnectedComponents.mk (p i)) →
      ((A i).trans (B i).symm).Homotopic (Path.refl _) := fun i hi => by
    obtain ⟨Φ, hΦ⟩ := TupleLoops.exists_entryMap hi
    have hmap : ∀ (R : ∀ k, Path (p k) (p k)) (t : I),
        Φ (PathHomotopy.tuplePath R t) = R i t := fun R t => hΦ _ fun k =>
      ConnectedComponents.coe_eq_coe'.2 ((isConnected_range (R k).continuous).isPreconnected
        |>.subset_connectedComponent ⟨0, (R k).source⟩ ⟨t, rfl⟩)
    have hQPi : (Q i).Homotopic (P i) := by
      obtain ⟨F⟩ := hQP
      exact ⟨{
        toFun := fun r => Φ (F r)
        continuous_toFun := Φ.continuous.comp F.continuous
        map_zero_left := fun t => (congrArg Φ (F.apply_zero t)).trans (hmap Q t)
        map_one_left := fun t => (congrArg Φ (F.apply_one t)).trans (hmap P t)
        prop' := fun r t ht => (congrArg Φ (F.eq_fst r ht)).trans (hmap Q t) }⟩
    have hsq : FundamentalGroup.fromPath (.mk (A i)) ^ 2 =
        FundamentalGroup.fromPath (.mk (B i)) ^ 2 := by
      rw [sq, sq, FundamentalGroup.mul_def, FundamentalGroup.mul_def]
      exact congrArg FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.eq.2 (((hAA i).trans hQPi.symm).trans (hBB i).symm))
    have heq : FundamentalGroup.fromPath (.mk (A i)) = FundamentalGroup.fromPath (.mk (B i)) :=
      (isMulTorsionFree_fundamentalGroup (p i)).pow_left_injective two_ne_zero hsq
    exact ((Path.Homotopic.Quotient.eq.1 heq).hcomp (Path.Homotopic.refl _)).trans
      ⟨(Path.Homotopy.reflTransSymm (B i)).symm⟩
  set arr := Sum.elim a b
  have harr : IsArrangement arr := isArrangement_sum_elim ha hb hab
  have hsum : ∀ (G : Type) [AddCommGroup G] (Θ : ∀ ⦃y z : S⦄, Path y z → G),
      IsPathInvariant Θ → ∑ k, Θ ((A k).trans (B k).symm) = 0 := fun G _ Θ hΘ => by
    have hoff : ∀ q, q ∉ ⋃ i, range (arr i) → q ∈ offCurves (range ∘ a) (range ∘ b) := by
      rintro q hq (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exacts [hq (mem_iUnion.2 ⟨Sum.inl k, hk⟩), hq (mem_iUnion.2 ⟨Sum.inr k, hk⟩)]
    have h := harr.sum_curvePath_eq_zero hΘ (f := H) (fun q hq => hH q (hoff q hq))
      (hK.of_isClosed_subset isClosed_closure (closure_minimal (fun q hq => by_contra fun hqK =>
        hq.2 (hHK q (hoff q hq.1) hqK)) hK.isClosed))
      (s := Sum.elim s fun k => t' k + n k * (2 * π))
      (t := Sum.elim (fun k => s k + m k * (2 * π)) t') (by
        rintro (k | k) θ hθ - -
        exacts [hjA k θ fun j => hθ (Sum.inr j) Sum.inr_ne_inl,
          hjB k θ fun j => hθ (Sum.inl j) Sum.inl_ne_inr])
    rw [Fintype.sum_sum_type] at h
    simp only [hΘ.trans, Finset.sum_add_distrib]
    refine Eq.trans ?_ h
    congr 1
    · exact Finset.sum_congr rfl fun k _ => IsPathInvariant.congr Θ _ _ fun _ => rfl
    · refine (Fintype.sum_equiv ρ (fun k => Θ ((B k).symm))
        (fun k => Θ ((curvePath (b k) (hb.continuous k) (t' k)
          (t' k + n k * (2 * π))).symm)) fun k => IsPathInvariant.congr Θ _ _ fun _ => rfl).trans
        (Finset.sum_congr rfl fun k _ => IsPathInvariant.congr Θ _ _ fun r => ?_)
      show b k (Circle.exp _) = b k (Circle.exp _)
      congr 2
      simp only [unitInterval.coe_symm_eq, Sum.elim_inr]
      ring
  have hAB : (PathHomotopy.tuplePath B).Homotopic (PathHomotopy.tuplePath A) := by
    have h := TupleLoops.tupleClass_eq_refl (fun k => (A k).trans (B k).symm) halone hsum
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      PathHomotopy.tupleClass_trans, PathHomotopy.tupleClass_symm,
      PathHomotopy.tupleClass_mk] at h
    refine Path.Homotopic.Quotient.exact ?_
    calc Path.Homotopic.Quotient.mk (PathHomotopy.tuplePath B)
        = ((Path.Homotopic.Quotient.mk (PathHomotopy.tuplePath A)).trans
            (Path.Homotopic.Quotient.mk (PathHomotopy.tuplePath B)).symm).trans
            (Path.Homotopic.Quotient.mk (PathHomotopy.tuplePath B)) := by
          rw [h, Path.Homotopic.Quotient.refl_trans]
      _ = Path.Homotopic.Quotient.mk (PathHomotopy.tuplePath A) := by
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]
  subst hs
  obtain ⟨F⟩ := hAB
  obtain ⟨v, hv, hbd, -⟩ := exists_isWhitneyDisk_of_homotopic (Tα := torus (range ∘ a))
    (Tβ := torus (range ∘ b)) (pa := PathHomotopy.tuplePath A) (pb := PathHomotopy.tuplePath B)
    (fun t => ⟨fun k => A k t, fun k => mem_range_self _, rfl⟩)
    (fun t => ⟨fun l => B (ρ.symm l) t, fun l => by
      simp [B, curvePath], (SymmetricProductSpace.mk_eq_mk_iff _ _).2
        ⟨ρ, funext fun k => congrArg (fun j => B j t) (ρ.symm_apply_apply k).symm⟩⟩) F
  have hliftA : IsBoundaryLift a v (-(π / 2)) (π / 2)
      fun k τ => s k + (τ / π + 1 / 2) * (m k * (2 * π)) := by
    refine ⟨fun k => by fun_prop, fun τ hτ => ?_⟩
    have h1 : τ / π + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, div_add_div _ _ Real.pi_ne_zero two_ne_zero, le_div_iff₀ (by positivity),
        div_le_one (by positivity)]
      constructor <;> nlinarith [hτ.1, hτ.2, Real.pi_pos]
    have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 1) : ℂ) := by
      rw [coe_strip_right]
      congr 3
      field_simp
      ring
    rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd ⟨_, h1⟩).1]
    refine congrArg _ (funext fun k => congrArg (a k) (congrArg Circle.exp ?_))
    ring
  have hliftB : IsBoundaryLift b v (π / 2) (3 * π / 2)
      fun k τ => t' k + (3 / 2 - τ / π) * (n k * (2 * π)) := by
    refine ⟨fun k => by fun_prop, fun τ hτ => ?_⟩
    have h1 : 3 / 2 - τ / π ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, sub_nonneg, div_le_iff₀ Real.pi_pos, sub_le_iff_le_add, ← sub_le_iff_le_add',
        le_div_iff₀ Real.pi_pos]
      constructor <;> linarith [hτ.1, hτ.2]
    have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 0) : ℂ) := by
      rw [coe_strip_left]
      congr 3
      field_simp
      ring
    rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd ⟨_, h1⟩).2]
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨ρ, funext fun k => ?_⟩
    refine congrArg (b (ρ k)) (congrArg Circle.exp ?_)
    ring
  refine ⟨v, hv, fun g hg => ?_⟩
  have hgw := fun w (hwa : ∀ k, w ∉ range (a k)) (hwb : ∀ k, w ∉ range (b k)) =>
    hasWindingAt_of_isDomain hv hg (w := w) hwa hwb
  refine ⟨fun k θ hk => ?_, fun k θ hk => ?_⟩
  · have h := (hasJump_lower ha hb hv hliftA hgw k θ hk).sub (hjA k θ hk)
    rwa [show s k + (-(π / 2) / π + 1 / 2) * ((m k : ℝ) * (2 * π)) = s k by field_simp; ring,
      show s k + (π / 2 / π + 1 / 2) * ((m k : ℝ) * (2 * π)) = s k + m k * (2 * π) by
        field_simp; ring, sub_self] at h
  · have h := (hasJump_upper ha hb hv hliftB hgw k θ hk).sub (hjB k θ hk)
    rwa [show t' k + (3 / 2 - π / 2 / π) * ((n k : ℝ) * (2 * π)) = t' k + n k * (2 * π) by
        field_simp; ring,
      show t' k + (3 / 2 - 3 * π / 2 / π) * ((n k : ℝ) * (2 * π)) = t' k by field_simp; ring,
      sub_self] at h

/-- **Half an even domain on a closed connected surface** is, up to a constant, the domain of a
class at the same point. -/
theorem exists_isDomain_half_of_closed [Nonempty S] [CompactSpace S]
    [PreconnectedSpace S] {d : ℕ} {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {x : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {H : S → ℤ} {e : ℤ}
    (hdom : IsDomain (range ∘ a) (range ∘ b) φ fun q => 2 * H q + e) :
    ∃ (ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (c : ℤ),
      IsDomain (range ∘ a) (range ∘ b) ψ fun q => H q + c := by
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  obtain ⟨v, hv, hjump⟩ := exists_class_half_jumps ha hb hab hdom isCompact_univ
    fun q _ hq => absurd (mem_univ q) hq
  obtain ⟨g, hg⟩ := exists_isDomain (a := range ∘ a) (b := range ∘ b) (Quot.mk _ ⟨v, hv⟩)
  obtain ⟨hja, hjb⟩ := hjump g hg
  have hloc : ∀ r ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 r, (g - H) z = (g - H) r :=
    fun r hr => by
      filter_upwards [hg.eventually_eq ha hb hr, hdom.eventually_eq ha hb hr] with z h1 h2
      simp only [add_left_inj, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at h2
      simp [h1, h2]
  obtain ⟨c, hc⟩ : ∃ c, ∀ q ∈ offCurves (range ∘ a) (range ∘ b), g q = H q + c := by
    rcases eq_empty_or_nonempty (offCurves (range ∘ a) (range ∘ b)) with he | ⟨r, hr⟩
    · exact ⟨0, fun q hq => absurd hq (he ▸ notMem_empty q)⟩
    · refine ⟨g r - H r, fun q hq => ?_⟩
      have := eq_of_forall_hasJump_zero (f := g - H) ha hb hab hloc hja hjb hq hr
      simp only [Pi.sub_apply] at this
      omega
  exact ⟨_, c, hg.congr hc⟩

end Surface

end FurtherProofs.DInvariant.FarFloer

end
