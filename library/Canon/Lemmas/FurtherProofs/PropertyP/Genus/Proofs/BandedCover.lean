/-
Necks around surfaces as cyclic coverings of necks around a surface of genus two.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Model
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckModel
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.OddRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SewnTori
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.DoubleTorusFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameSign
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface

/-!
# Necks around surfaces as coverings

The neck around a surface of genus `k + 1` is a cyclic covering with `k` sheets of the neck around a
surface of genus two with a band.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_isModel`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

/-- The frame with the opposite vectors. -/
theorem IsStableFrame.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R]
    [ChartedSpace H R] [IsManifold J ∞ R] {n : Fin 3 → R → ℝ}
    {u : Fin 3 → (r : R) → TangentSpace J r} (h : IsStableFrame J n u) :
    IsStableFrame J (-n) (-u) where
  contMDiff_normal i := (h.contMDiff_normal i).neg
  contMDiff_tangent i := (h.contMDiff_tangent i).neg_section
  sum_mul_self r := by simpa using h.sum_mul_self r
  sum_smul r := by simpa using h.sum_smul r
  eq_zero r c h1 h2 := h.eq_zero r c (by simpa using h1) (by simpa using h2)
  exists_eq r v := by
    obtain ⟨c, hc⟩ := h.exists_eq r v
    exact ⟨-c, by simpa using hc⟩

/-- The frame of a product for the opposite vectors on the second factor. -/
theorem stableFrame_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R]
    [ChartedSpace H' R] {p : Fin 2 → (z : P) → TangentSpace I z} {n : Fin 3 → R → ℝ}
    {u : Fin 3 → (r : R) → TangentSpace J r} (i : Fin 4) (w : P × R) :
    stableFrame p (-n) (-u) i w =
      (Fin.cons 1 fun _ => -1 : Fin 4 → ℝ) i • stableFrame p n u i w := by
  refine Fin.cases (one_smul ℝ _).symm (fun i => ?_) i
  refine Eq.trans ?_ (neg_one_smul ℝ (stableFrame p n u i.succ w)).symm
  exact Prod.ext (neg_smul _ _) rfl

/-- There is a surface of genus two with a band. -/
theorem nonempty_bandedSurface : Nonempty BandedSurface := by
  obtain ⟨oS⟩ := StableMappingClass.Moduli.exists_orientation_real SewnTori
  obtain ⟨Y, _, _, _, oY, Ψ, -⟩ := oS.exists_overEuclidean Complex.finrank_real_complex
  have hY := isOfType_sewnTori.of_homeomorph Ψ.toHomeomorph
  have := Ψ.toHomeomorph.compactSpace
  have := Ψ.toHomeomorph.t2Space
  obtain ⟨n, u, hn, -⟩ := (isDoubleTorus_sewnTori.comp_diffeomorph Ψ).exists_isStableFrame
  obtain ⟨e, b, he, hc, hb, hb1⟩ := exists_band_hasDegree_one oY hY le_rfl
  exact ⟨⟨Y, hY, oY, n, u, hn, e, he, hc, b, hb, hb1⟩⟩

/-- A map to the circle which has an odd pairing with some map has an odd degree on the core of some
band, and an odd pairing with the map across it. -/
theorem exists_band_hasDegree_odd {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {f b : S → ℂ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f)
    (hf1 : ∀ s, ‖f s‖ = 1) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) {m : ℤ}
    (hm : Odd m) (h : circlePairing o f b = m) :
    ∃ (e : ℝ × ℝ → S) (n k : ℤ), IsAnnularBand (𝓡 2) e ∧ Odd n ∧
      HasDegree b (fun t => e (t, 0)) n ∧ Odd k ∧
        circlePairing o (fun s => (dualMap e s : ℂ)) b = k := by
  let θ : C(S, Circle) := ⟨fun x => ⟨f x, mem_sphere_zero_iff_norm.2 (hf1 x)⟩,
    hf.continuous.subtype_mk _⟩
  obtain ⟨β, -, hr⟩ := Canon.exists_regularValue_offValue
    { carrier := S, orientation := o.toOther } (θ := θ) hf
  obtain ⟨N, e, he, -, -, hsum⟩ := exists_circlePairing_eq_sum o (θ := θ) hf hr hb hb1
  choose k hk using fun c => exists_int_circlePairing_eq o (he c).contMDiff_dualMap
    (fun _ => Circle.norm_coe _) hb hb1
  have h1 : m = ∑ c, k c := by
    have h2 : (m : ℝ) = ∑ c, (k c : ℝ) := by
      rw [← h]
      exact hsum.trans (Finset.sum_congr rfl fun c _ => hk c)
    exact_mod_cast h2
  obtain ⟨c, hc⟩ : ∃ c, Odd (k c) := by
    by_contra! h2
    refine Int.not_even_iff_odd.2 hm (h1 ▸ ?_)
    exact Finset.sum_induction k Even (fun _ _ => Even.add) Even.zero fun c _ =>
      Int.not_odd_iff_even.1 (h2 c)
  obtain ⟨n, hn⟩ := exists_hasDegree (f := b) (c := fun t => e c (t, 0))
    (hb.continuous.comp ((he c).contMDiff.continuous.comp (by fun_prop))) (fun t => hb1 _)
    fun t => (he c).periodic t 0
  have h3 := abs_circlePairing_dualMap o (he c) hb hb1 hn
  rw [hk c] at h3
  exact ⟨e c, n, k c, he c, odd_abs.1 ((show |k c| = |n| by exact_mod_cast h3) ▸ odd_abs.2 hc), hn,
    hc, hk c⟩

/-- Across a band the first map of a neck can be changed such that its pairing with the second one
is odd. -/
theorem SurfaceNeck.exists_odd_mul (K : SurfaceNeck) :
    ∃ (o : Manifold.Orientation (𝓡 2) K) (v : K → ℂ) (m : ℤ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ v ∧
      (∀ s, ‖v s‖ = 1) ∧ Odd m ∧ circlePairing o (fun s => K.left s * v s) K.right = m ∧
      (v = 1 ∨ ∃ (e : ℝ × ℝ → K) (m : ℤ), IsAnnularBand (𝓡 2) e ∧ v = (fun s => (dualMap e s : ℂ)) ∧
        Odd m ∧ HasDegree K.right (fun t => e (t, 0)) m) := by
  obtain ⟨o, u, m, hu, hu1, hm, h⟩ := K.exists_odd
  obtain ⟨l, hl⟩ := exists_int_circlePairing_eq o K.contMDiff_left K.norm_left K.contMDiff_right
    K.norm_right
  rcases Int.even_or_odd l with hl1 | hl1
  · obtain ⟨e, n, k, he, hn, hd, hk, hk1⟩ :=
      exists_band_hasDegree_odd o hu hu1 K.contMDiff_right K.norm_right hm h
    refine ⟨o, _, l + k, he.contMDiff_dualMap, fun _ => Circle.norm_coe _, hl1.add_odd hk, ?_,
      Or.inr ⟨e, n, he, rfl, hn, hd⟩⟩
    rw [circlePairing_mul_left o K.contMDiff_left K.norm_left he.contMDiff_dualMap
      (fun _ => Circle.norm_coe _) K.contMDiff_right K.norm_right, hl, hk1, Int.cast_add]
  · refine ⟨o, 1, l, contMDiff_const, fun _ => norm_one, hl1, ?_, Or.inl rfl⟩
    simpa using hl

/-- Quotients and products of smooth complex functions are smooth. -/
theorem contMDiff_complex_div_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {a b c : M → ℂ} (ha : ContMDiff I 𝓘(ℝ, ℂ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ, ℂ) ∞ b) (hb0 : ∀ x, b x ≠ 0) (hc : ContMDiff I 𝓘(ℝ, ℂ) ∞ c) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => a x / b x * c x := fun x => by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ × ℂ => p.1 / p.2.1 * p.2.2) (a x, b x, c x) :=
    (contDiffAt_fst.mul (contDiffAt_snd.fst.inv (hb0 x))).mul contDiffAt_snd.snd
  exact h1.contMDiffAt.comp x (ha.prodMk_space (hb.prodMk_space hc) x)

namespace BandedSurface

variable (B : BandedSurface) {k : ℕ} [NeZero k]

/-- Without a plug the map across the band does not depend on the point of the plane. -/
theorem hole_one_apply (p : ℂ × B) :
    B.hole isPlaneFun_one p = bandFun B.isAnnularBand p.2 := by
  obtain ⟨ζ, s⟩ := p
  let F : ℂ × ℝ → ℂ := fun p =>
    Canon.Band.phase p.2 * (1 : ℂ → ℂ) (p.2 + planeTime p.1 * Complex.I)
  show bandExtend B.band F (ζ, s) = dualMap B.band s
  by_cases hs : s ∈ range B.band
  · obtain ⟨q, rfl⟩ := hs
    rw [bandExtend_apply B.isAnnularBand, B.isAnnularBand.dualMap_apply]
    exact mul_one _
  · rw [bandExtend_of_notMem _ _ hs]
    exact (congrArg ((↑) : Circle → ℂ)
      (show dualMap B.band s = 1 from extend_apply' _ _ _ hs)).symm

/-- The covering without a plug is the product of the plane and a surface, also if the plane is
turned over the surface. -/
theorem exists_diffeomorph_prod {R : Type*} [TopologicalSpace R]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] [IsManifold (𝓡 2) ∞ R]
    (Θ : RootSpace k (bandFun B.isAnnularBand) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R) {v : R → ℂ}
    (hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ v) (hv0 : ∀ s, v s ≠ 0) :
    ∃ g : RootSpace k (B.hole isPlaneFun_one) ≃ₘ⟮𝓘(ℝ, ℂ).prod (𝓡 2), 𝓘(ℝ, ℂ).prod (𝓡 2)⟯ ℂ × R,
      ∀ p, (g p).1 = p.proj.1 / p.root * v (g p).2 ∧ (Θ.symm (g p).2).proj = p.proj.2 ∧
        (Θ.symm (g p).2).root = p.root := by
  let q : RootSpace k (B.hole isPlaneFun_one) → RootSpace k (bandFun B.isAnnularBand) := fun p =>
    .mk p.proj.2 p.root p.root_ne_zero ((B.hole_one_apply _).symm.trans p.root_pow.symm)
  have hq : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 2) ∞ q := RootSpace.contMDiff_iff.2
    ⟨contMDiff_snd.comp RootSpace.contMDiff_proj, RootSpace.continuous_root⟩
  let h : ℂ × R → RootSpace k (B.hole isPlaneFun_one) := fun y =>
    .mk (y.1 / v y.2 * (Θ.symm y.2).root, (Θ.symm y.2).proj) (Θ.symm y.2).root
      (RootSpace.root_ne_zero _) ((B.hole_one_apply _).trans (RootSpace.root_pow _).symm)
  have h1 (p) : (Θ.symm (Θ (q p))).proj = p.proj.2 := congrArg RootSpace.proj (Θ.symm_apply_apply _)
  have h2 (p) : (Θ.symm (Θ (q p))).root = p.root := congrArg RootSpace.root (Θ.symm_apply_apply _)
  have h3 (y) : Θ (q (h y)) = y.2 :=
    (congrArg Θ (show q (h y) = Θ.symm y.2 from RootSpace.ext rfl rfl)).trans (Θ.apply_symm_apply _)
  have h4 : ContMDiff ((𝓘(ℝ, ℂ)).prod (𝓡 2)) (𝓡 2) ∞ fun y : ℂ × R => Θ.symm y.2 :=
    Θ.symm.contMDiff.comp contMDiff_snd
  refine ⟨⟨⟨fun p => (p.proj.1 / p.root * v (Θ (q p)), Θ (q p)), h, fun p => ?_, fun y => ?_⟩, ?_,
    ?_⟩, fun p => ⟨rfl, h1 p, h2 p⟩⟩
  · refine RootSpace.ext (Prod.ext ?_ (h1 p)) (h2 p)
    show p.proj.1 / p.root * v (Θ (q p)) / v (Θ (q p)) * (Θ.symm (Θ (q p))).root = p.proj.1
    rw [h2, mul_div_cancel_right₀ _ (hv0 _), div_mul_cancel₀ _ p.root_ne_zero]
  · refine Prod.ext ?_ (h3 y)
    show y.1 / v y.2 * (Θ.symm y.2).root / (Θ.symm y.2).root * v (Θ (q (h y))) = y.1
    rw [h3, mul_div_cancel_right₀ _ (RootSpace.root_ne_zero _), div_mul_cancel₀ _ (hv0 _)]
  · exact (contMDiff_complex_div_mul (contMDiff_fst.comp RootSpace.contMDiff_proj)
      (RootSpace.contMDiff_root (B.contMDiff_bandExtend_plane isPlaneFun_one))
      (fun p => p.root_ne_zero) (hv.comp (Θ.contMDiff.comp hq))).prodMk (Θ.contMDiff.comp hq)
  · have h5 : Continuous fun y : ℂ × R => (Θ.symm y.2).root :=
      RootSpace.continuous_root.comp h4.continuous
    refine RootSpace.contMDiff_iff.2 ⟨?_, h5⟩
    exact (contMDiff_complex_div_mul contMDiff_fst (hv.comp contMDiff_snd) (fun y => hv0 _)
      ((RootSpace.contMDiff_root B.isAnnularBand.contMDiff_dualMap).comp h4)).prodMk
        (RootSpace.contMDiff_proj.comp h4)

/-- Diffeomorphisms which preserve the orientation and the labels lift to the coverings. -/
theorem exists_isPart {K : SurfaceNeck}
    (g : RootSpace k (B.hole isPlaneFun_one) ≃ₘ⟮𝓘(ℝ, ℂ).prod (𝓡 2), 𝓘(ℝ, ℂ).prod (𝓡 2)⟯ ℂ × K)
    (hg : ∀ p, ‖(g p).1‖ = ‖p.proj.1‖) {r : Fin 2 → RootSpace k (B.hole isPlaneFun_one) → ℂ}
    (hrc : ∀ i, Continuous (r i))
    (hr : ∀ i p, K.label i (g p) = r i p ^ 2 * B.label isPlaneFun_one k i p)
    (hB : ∀ p, ∃ M : Matrix (Fin 4) (Fin 4) ℝ, 0 < M.det ∧ ∀ i,
      mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) g p
        (VectorField.mpullback (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) RootSpace.proj
          (stableFrame planeFrame B.normal B.tangent i) p) =
        ∑ j, M i j • stableFrame planeFrame K.normal K.tangent j (g p)) :
    ∃ G : B.piece isPlaneFun_one k → K.piece, Piece.IsPart G ∧ Surjective G ∧
      ∀ x, K.base (G x) = g (B.base isPlaneFun_one k x) := by
  have hU (p) : p ∈ B.region isPlaneFun_one k ↔ g p ∈ K.region := by
    show _ ∧ _ ↔ _ ∧ _
    rw [hg]
  have hm : MapsTo g (B.region isPlaneFun_one k) K.region := fun p => (hU p).1
  refine ⟨IsLabelling.map (B.isLabelling isPlaneFun_one k) SurfaceNeck.finrank_neck
    (B.isLocalFrameOn isPlaneFun_one k) K.isLabelling SurfaceNeck.finrank_neck K.isLocalFrameOn hm
    fun i p _ => hr i p, IsLabelling.isPart_map hm (fun i p _ => hr i p) g.contMDiff.contMDiffOn
      (fun i => (hrc i).continuousOn) g.injective.injOn fun p _ => hB p, ?_,
    IsLabelling.base_map hm fun i p _ => hr i p⟩
  refine range_eq_univ.1 ((IsLabelling.range_map hm fun i p _ => hr i p).trans
    (eq_univ_of_forall fun y => ?_))
  obtain ⟨p, hp⟩ := g.surjective (K.base y)
  exact ⟨p, (hU p).2 (hp ▸ SurfaceNeck.base_mem y), hp⟩

end BandedSurface

/-- The surface with the opposite frame. -/
def BandedSurface.neg (B : BandedSurface) : BandedSurface where
  __ := B
  normal := -B.normal
  tangent := -B.tangent
  isStableFrame := B.isStableFrame.neg

/-- **Necks around surfaces as coverings**: the neck around a surface of genus `k + 1` is the cyclic
covering of the neck around a surface of genus two with a band, turned across a band if the pairing
of its two maps is even. The point of the surface does not depend on that of the plane. -/
theorem SurfaceNeck.exists_isModel (K : SurfaceNeck) {k : ℕ} [NeZero k] (hK : K.complexity = 2 * k)
    (B : BandedSurface) : ∃ B' : BandedSurface, (B' = B ∨ B' = B.neg) ∧
      ∃ (G : B'.piece isPlaneFun_one k → K.piece) (v : K → ℂ), K.IsModel B' G v := by
  obtain ⟨o, v, m, hv, hv1, hm, h, hv'⟩ := K.exists_odd_mul
  obtain ⟨n, hn⟩ := exists_isOfType o
  obtain rfl : n = k + 1 := by
    have h1 := hn.eulerCharacteristic_eq_of_compact.2
    have h2 : -AlgebraicTopology.eulerCharacteristic K = 2 * k := hK
    omega
  have hl : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => K.left s * v s :=
    contMDiffOn_univ.1 (contMDiffOn_complex_mul K.contMDiff_left.contMDiffOn hv.contMDiffOn)
  obtain ⟨Θ, r, t, hr, ht, hrt⟩ := exists_diffeomorph_rootSpace_of_odd (k := k) B.orientation
    B.isOfType B.isAnnularBand B.isConnected B.contMDiff_angle B.hasDegree o hn hl
    (fun s => by rw [norm_mul, K.norm_left, hv1, one_mul]) K.contMDiff_right K.norm_right hm h
  obtain ⟨g, hg⟩ := B.exists_diffeomorph_prod Θ hv fun s => norm_ne_zero_iff.1 (hv1 s ▸ one_ne_zero)
  have hg1 (p) : ‖(g p).1‖ = ‖p.proj.1‖ := by
    have h1 := (Θ.symm (g p).2).norm_root (Circle.norm_coe _)
    rw [(hg p).2.2] at h1
    rw [(hg p).1, norm_mul, norm_div, h1, hv1, div_one, mul_one]
  let ρ : Fin 2 → RootSpace k (B.hole isPlaneFun_one) → ℂ :=
    ![fun p => r (Θ.symm (g p).2), fun p => t (Θ.symm (g p).2)]
  have hρ : ∀ i, Continuous (ρ i) := by
    have h1 : Continuous fun p => Θ.symm (g p).2 :=
      Θ.symm.continuous.comp (continuous_snd.comp g.continuous)
    exact Fin.forall_fin_two.2 ⟨hr.continuous.comp h1, ht.continuous.comp h1⟩
  have hρ1 : ∀ i p, K.label i (g p) = ρ i p ^ 2 * B.label isPlaneFun_one k i p := by
    refine Fin.forall_fin_two.2 ⟨fun p => ?_, fun p => ?_⟩ <;> obtain ⟨h1, h2, h3⟩ := hg p <;>
      obtain ⟨h4, h5⟩ := hrt (Θ.symm (g p).2)
    · show K.left (g p).2 * (g p).1 = r (Θ.symm (g p).2) ^ 2 * p.proj.1
      rw [Θ.apply_symm_apply, h3] at h4
      rw [h1, mul_left_comm, ← h4, mul_left_comm, div_mul_cancel₀ _ p.root_ne_zero]
    · show K.right (g p).2 = t (Θ.symm (g p).2) ^ 2 * B.angle p.proj.2
      rw [← h2, h5, Θ.apply_symm_apply]
  have hg2 (p p') (h1 : p.proj.2 = p'.proj.2) (h2 : p.root = p'.root) : (g p).2 = (g p').2 :=
    Θ.symm.injective (RootSpace.ext ((hg p).2.1.trans (h1.trans (hg p').2.1.symm))
      ((hg p).2.2.trans (h2.trans (hg p').2.2.symm)))
  have := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨M, hM1, hM0, hM⟩ := exists_frameMatrix g.isLocalDiffeomorph
    (B.isLocalFrameOn isPlaneFun_one k) K.isLocalFrameOn
  rcases forall_det_pos_or_neg hM1 hM0 with h1 | h1
  · obtain ⟨G, hG, hG1, hG2⟩ := B.exists_isPart g hg1 hρ hρ1 fun p => ⟨M p, h1 p, hM p⟩
    refine ⟨B, .inl rfl, G, v, hG, hG1, fun x => ?_, fun x y h2 h3 => ?_, hv'⟩
    · rw [SurfaceNeck.plane, hG2]
      exact (hg _).1
    · rw [hG2, hG2, hg2 _ _ h2 h3]
  · let c : Fin 4 → ℝ := Fin.cons 1 fun _ => -1
    have h2 (p) : 0 < (Matrix.diagonal c * M p).det := by
      have h3 : ∏ i, c i = -1 := by norm_num [c, Fin.prod_univ_succ]
      rw [Matrix.det_mul, Matrix.det_diagonal, h3, neg_one_mul]
      exact neg_pos.2 (h1 p)
    have h3 (p) (i) : mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) g p
        (VectorField.mpullback (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) RootSpace.proj
          (stableFrame planeFrame (-B.normal) (-B.tangent) i) p) =
        ∑ j, (Matrix.diagonal c * M p) i j •
          stableFrame planeFrame K.normal K.tangent j (g p) := by
      simp only [Matrix.diagonal_mul, mul_smul, ← Finset.smul_sum, ← hM, ← map_smul]
      rw [VectorField.mpullback_apply, VectorField.mpullback_apply, stableFrame_neg, map_smul]
    obtain ⟨G, hG, hG1, hG2⟩ := B.neg.exists_isPart g hg1 hρ hρ1 fun p => ⟨_, h2 p, h3 p⟩
    refine ⟨B.neg, .inr rfl, G, v, hG, hG1, fun x => ?_, fun x y h4 h5 => ?_, hv'⟩
    · rw [SurfaceNeck.plane, hG2]
      exact (hg _).1
    · rw [hG2, hG2]
      exact hg2 _ _ h4 h5

end FurtherProofs.PropertyP
