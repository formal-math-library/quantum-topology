/-
Turning a Seifert surface of a knot about the knot.
-/
import Canon.Lemmas.Knot.FramedWinding
import Canon.Lemmas.Knot.MeridianCrossing
import Canon.Lemmas.Knot.SeifertSurfaceFamily
import Canon.Lemmas.Knot.Signature.PushLinking
import Canon.Lemmas.Knot.TubeAngleLift
import Canon.Lemmas.Knot.TubeIsotopyExtension

/-!
# Turning a Seifert surface about its knot

The conormals of two Seifert surfaces of a knot do not link the knot when pushed off along them,
so the conormal of one winds zero times in the normal frame of the other.  Hence a family of
diffeomorphisms of space that fixes the knot and starts at the identity turns the second surface
to the side of the first on which the conormal of the first points out of it: near the knot the
turned surface stays off a cone about the first surface.

## Main results

* `Knot.exists_turned_surface`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter

noncomputable section

namespace Knot

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F F' : Set (EuclideanSpace ℝ (Fin 3))}
  {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

namespace IsSeifertMatrix.IsOrientedSurface

/-- The conormal along the knot is smooth. -/
theorem contDiff_edgeConormal (h : IsOrientedSurface K F ν) :
    ContDiff ℝ ∞ (edgeConormal ν (K 0)) := by
  have h1 : ContDiff ℝ ∞ fun t => cross (deriv (K 0) t) (ν (K 0 t)) :=
    contDiff_cross (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2 (h.2.2.2.1.comp (K.contDiff 0))
  exact ((h1.norm ℝ fun t => h.cross_deriv_ne_zero 0 t).inv fun t =>
    norm_ne_zero_iff.2 (h.cross_deriv_ne_zero 0 t)).smul h1

/-- The conormal and the normal span the normal plane of the knot. -/
theorem eq_add_of_inner_deriv_eq_zero (h : IsOrientedSurface K F ν) (t : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ⟪u, deriv (K 0) t⟫ = 0) :
    u = ⟪edgeConormal ν (K 0) t, u⟫ • edgeConormal ν (K 0) t +
      ⟪ν (K 0 t), u⟫ • ν (K 0 t) := by
  set e := edgeConormal ν (K 0) t with he
  set n := ν (K 0 t) with hn
  set T := deriv (K 0) t with hT
  have hcross := h.cross_deriv_ne_zero 0 t
  have hne : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_edgeConormal hcross, one_pow]
  have hnn : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, h.2.2.2.2.1 _ (h.apply_mem 0 t), one_pow]
  have hen : ⟪e, n⟫ = 0 := inner_edgeConormal_self ν (K 0) t
  have heT : ⟪e, T⟫ = 0 := by
    rw [he, edgeConormal, real_inner_smul_left, inner_cross_left, mul_zero]
  have hnT : ⟪n, T⟫ = 0 := h.inner_deriv_eq_zero 0 t
  have hn0 : n ≠ 0 := fun h0 => by simp [h0] at hnn
  rw [← sub_eq_zero]
  have hze : ⟪u - (⟪e, u⟫ • e + ⟪n, u⟫ • n), e⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hne,
      real_inner_comm e n, hen, real_inner_comm e u]
    ring
  refine eq_zero_of_inner_cross_eq_zero (K.deriv_ne_zero 0 t) hn0
    (by rw [real_inner_comm, hnT]) ?_ ?_ ?_
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu, heT, hnT]
    ring
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hen, hnn,
      real_inner_comm n u]
    ring
  · rw [he, edgeConormal, inner_smul_right] at hze
    exact (mul_eq_zero.1 hze).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hcross))

/-- Short normal vectors of the knot that lead into the surface point against the conormal. -/
theorem exists_pos_forall_inner_edgeConormal_le (h : IsOrientedSurface K F ν) :
    ∃ δ > 0, ∀ t, ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 → ‖u‖ < δ →
      (⟪u, deriv (K 0) t⟫ = 0 → K 0 t + u ∈ F → ⟪edgeConormal ν (K 0) t, u⟫ ≤ -(‖u‖ / 2)) ∧
      (1 / 4 * ‖u‖ ≤ ⟪edgeConormal ν (K 0) t, u⟫ → K 0 t + u ∉ F) := by
  have hF : IsCompact F := by
    obtain ⟨g, hg⟩ := h.1
    exact isCompact_iff_compactSpace.2 hg.compactSpace
  have hν : Continuous ν := h.2.2.2.1.continuous
  have ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → ⟪ν (γ 0), w⟫ = 0 :=
    fun γ w hγ hw => (h.2.2.2.2.2 γ w hγ hw).1
  obtain ⟨δ₁, hδ₁, hup⟩ := exists_pos_forall_add_notMem_of_cone hF h.2.1 h.2.2.1
    hν.continuousOn ho (κ := 1 / 4) (by norm_num)
  obtain ⟨δ₂, hδ₂, hdown⟩ := exists_pos_forall_add_notMem_of_cone hF h.2.1 h.2.2.1
    (ν := fun x => -ν x) hν.neg.continuousOn
    (fun γ w hγ hw => by rw [inner_neg_left, ho γ w hγ hw, neg_zero]) (κ := 1 / 4) (by norm_num)
  obtain ⟨δ₃, hδ₃, hout⟩ := exists_pos_forall_add_notMem_of_edge_cone h.2.2.1
    (K.contDiff 0).continuous h.contDiff_edgeConormal.continuous
    (fun t => mem_iUnion.2 ⟨0, t, rfl⟩) Real.two_pi_pos (K.periodic 0)
    (periodic_edgeConormal ν (K.periodic 0))
    (fun t γ w hγ h0 hw => h.inner_edgeConormal_nonpos 0 t hγ h0 hw) (κ := 1 / 4) (by norm_num)
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun t u hu0 hu => ?_⟩
  simp only [lt_min_iff] at hu
  refine ⟨fun huT hmem => ?_, hout t u hu0 hu.2.2⟩
  set e := edgeConormal ν (K 0) t
  set n := ν (K 0 t)
  have h1 : ⟪n, u⟫ < 1 / 4 * ‖u‖ := not_le.1 fun h' =>
    hup _ (h.apply_mem 0 t) u hu0 hu.1 h' hmem
  have h2 : -⟪n, u⟫ < 1 / 4 * ‖u‖ := not_le.1 fun h' =>
    hdown _ (h.apply_mem 0 t) u hu0 hu.2.1 (by rwa [inner_neg_left]) hmem
  have h3 : ⟪e, u⟫ < 1 / 4 * ‖u‖ := not_le.1 fun h' => hout t u hu0 hu.2.2 h' hmem
  have hsq : ⟪u, u⟫ = ⟪e, u⟫ ^ 2 + ⟪n, u⟫ ^ 2 := by
    conv_lhs => rw [h.eq_add_of_inner_deriv_eq_zero t huT]
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, inner_smul_right]
    have hee : ⟪e, e⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_edgeConormal (h.cross_deriv_ne_zero 0 t), one_pow]
    have hnn : ⟪n, n⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, h.2.2.2.2.1 _ (h.apply_mem 0 t), one_pow]
    have hen : ⟪e, n⟫ = 0 := inner_edgeConormal_self ν (K 0) t
    rw [hee, hnn, hen, real_inner_comm e n, hen]
    ring
  rw [real_inner_self_eq_norm_sq] at hsq
  by_contra h4
  rw [not_le] at h4
  nlinarith [norm_pos_iff.2 hu0]

/-- The knot pushed along the conormal does not link the knot. -/
theorem exists_pos_linkingIntegral_edgeConormal_eq_zero (h : IsOrientedSurface K F ν) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      linkingIntegral (K 0) (fun t => K 0 t + ε • edgeConormal ν (K 0) t) = 0 := by
  obtain ⟨δ, hδ, hδF⟩ := h.exists_pos_forall_inner_edgeConormal_le
  refine ⟨δ, hδ, fun ε hε hεδ => ?_⟩
  set e := edgeConormal ν (K 0)
  have hn : ∀ t, ‖e t‖ = 1 := fun t => norm_edgeConormal (h.cross_deriv_ne_zero 0 t)
  have hoff : ∀ t, K 0 t + ε • e t ∉ F := fun t => by
    have hne : ‖ε • e t‖ = ε := by rw [norm_smul, Real.norm_of_nonneg hε.le, hn, mul_one]
    refine (hδF t _ (norm_pos_iff.1 (hne.symm ▸ hε)) (hne.symm ▸ hεδ)).2 ?_
    rw [hne, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    linarith
  have hper : Function.Periodic (fun t => K 0 t + ε • e t) (2 * Real.pi) := fun t => by
    simp only [K.periodic 0 t, e, periodic_edgeConormal ν (K.periodic 0) t]
  have hsm : ContDiff ℝ ∞ fun t => K 0 t + ε • e t :=
    (K.contDiff 0).add (h.contDiff_edgeConormal.const_smul ε)
  let γ := curveLoop _ hsm.continuous hper
  have hγF : ∀ z, γ z ∉ F := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [curveLoop_exp]
    exact hoff t
  have hCF : K.carrier ⊆ F := fun x hx => by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    exact h.apply_mem j s
  let i : C(Circle, K.complement) :=
    ⟨fun z => ⟨γ z, fun hz => hγF z (hCF hz)⟩, γ.continuous.subtype_mk _⟩
  have hγK : ∀ z, γ z ∉ range (K 0) := fun z ⟨s, hs⟩ =>
    hγF z (hCF (mem_iUnion.2 ⟨0, s, hs⟩))
  have h0 := componentLinkingHom_map_eq_one_of_notMem (F := F) ⟨h.1, h.2.1, h.2.2.1⟩ i hγF 1
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (FundamentalGroup.circleLoop (ContinuousMap.id Circle))))
  have hlk : linkingWith ((K.contDiff 0).of_le ENat.LEInfty.out) (K.periodic 0) γ hγK = 0 := by
    refine Multiplicative.ofAdd.injective ?_
    rw [ofAdd_zero, ← h0]
    exact (linkingHom_eq_linkingWith _ _ (K.complementInclusion 0) (γ := i)
      (FundamentalGroup.representsLoop_fromPath _ _ fun t => rfl) γ hγK fun z => rfl).symm
  rw [← linkingWith_mul_eq ((K.contDiff 0).of_le ENat.LEInfty.out) (K.periodic 0)
    (hsm.of_le ENat.LEInfty.out) γ hγK (curveLoop_exp _ _ _), hlk, Int.cast_zero, zero_mul]

end IsSeifertMatrix.IsOrientedSurface

/-- In a disc bundle about a closed curve in whose frame the push-off opposite to the first vector
does not link the curve, a loop of directions whose push-off does not link it winds zero times. -/
theorem winding_eq_zero_of_linkingIntegral_eq_zero {C : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ContDiff ℝ 1 C) (hp : Function.Periodic C (2 * Real.pi))
    {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiff ℝ ∞ Φ)
    (hper : ∀ t z, Φ (t + 2 * Real.pi, z) = Φ (t, z)) {ε : ℝ}
    (hne : ∀ u t z, ‖z‖ = ε → C u ≠ Φ (t, z)) (hε : 0 < ε)
    (hmer : linkingIntegral C
      (fun θ : ℝ => Φ (0, ε • Complex.exp ((θ : ℂ) * Complex.I))) ≠ 0)
    (h0 : linkingIntegral C (fun t => Φ (t, ε • Complex.exp ((Real.pi : ℂ) * Complex.I))) = 0)
    {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) {k : ℤ}
    (hαper : ∀ t, α (t + 2 * Real.pi) = α t + k * (2 * Real.pi))
    (h1 : linkingIntegral C (fun t => Φ (t, ε • Complex.exp ((α t : ℂ) * Complex.I))) = 0) :
    k = 0 := by
  set b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p => Φ (p.1, ε • Complex.exp ((p.2 : ℂ) * Complex.I)) with hb
  have hbs : ContDiff ℝ ∞ b := hΦ.comp (contDiff_fst.prodMk
    ((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      contDiff_const)).const_smul ε))
  have hbC : ∀ u p, C u ≠ b p := fun u p => hne u _ _ (by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hε.le])
  have hb2 : ∀ t θ, b (t, θ + 2 * Real.pi) = b (t, θ) := fun t θ => by
    simp only [hb, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  let g : C(ℝ × ℝ, AddCircle (4 * Real.pi)) := ⟨fun p => solidAngleAt C (b p),
    (continuousOn_solidAngleAt hC hp).comp_continuous hbs.continuous
      fun p ⟨u, hu⟩ => hbC u p hu⟩
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (g (0, 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (4 * Real.pi)).existsUnique_continuousMap_lifts g (0, 0) e₀ he₀
  have hGΩ : ∀ p, (G p : AddCircle (4 * Real.pi)) = solidAngleAt C (b p) := fun p => congrFun hG p
  have hshift : ∀ d : ℝ × ℝ, (∀ p, b (p + d) = b p) → ∀ p, G (p + d) - G p = G d - G 0 := by
    intro d hd p
    have h := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 4 * Real.pi) isPreconnected_univ
      (f := fun q : ℝ × ℝ => G (q + d)) (g := G) (by fun_prop) G.continuous.continuousOn (c := 0)
      (fun q _ => by rw [hGΩ, hGΩ, hd, sub_self]) (mem_univ p) (mem_univ 0)
    simp only [zero_add] at h
    linarith
  have halong : ∀ γ : ℝ → ℝ × ℝ, ContDiff ℝ ∞ γ →
      G (γ (2 * Real.pi)) - G (γ 0) = linkingIntegral C fun v => b (γ v) := fun γ hγ =>
    sub_eq_linkingIntegral_of_coe_eq_solidAngleAt hC hp ((hbs.comp hγ).of_le (by simp))
      (fun u t => hbC u _) (G.continuous.comp hγ.continuous) fun v => hGΩ _
  have hA := hshift (2 * Real.pi, 0) fun p => by
    simpa [hb] using hper p.1 (ε • Complex.exp ((p.2 : ℂ) * Complex.I))
  have hB := hshift (0, 2 * Real.pi) fun p => by
    rw [show p + (0, 2 * Real.pi) = (p.1, p.2 + 2 * Real.pi) from Prod.ext (add_zero _) rfl]
    exact hb2 _ _
  have e0 := halong (fun v => (v, Real.pi)) (contDiff_id.prodMk contDiff_const)
  have em := halong (fun v => (0, v)) (contDiff_const.prodMk contDiff_id)
  have e1 := halong (fun v => (v, α v)) (contDiff_id.prodMk hα)
  have hA0 : G (2 * Real.pi, 0) - G 0 = 0 := by
    rw [← hA (0, Real.pi)]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
    exact e0.trans h0
  have hBne : G (0, 2 * Real.pi) - G 0 ≠ 0 := by
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, em]
    exact hmer
  -- the increase along the loop of directions
  have hiter : ∀ n : ℤ, ∀ p : ℝ × ℝ,
      G (p.1, p.2 + n * (2 * Real.pi)) = G p + n * (G (0, 2 * Real.pi) - G 0) := by
    intro n p
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h := hB (p.1, p.2 + n * (2 * Real.pi))
      simp only [Prod.mk_add_mk, add_zero] at h
      push_cast at ih ⊢
      rw [add_mul, one_mul, ← add_assoc]
      linarith
    | pred n ih =>
      have h := hB (p.1, p.2 + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi))
      simp only [Prod.mk_add_mk, add_zero] at h
      push_cast at ih h ⊢
      rw [show p.2 + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
        p.2 + -(n : ℝ) * (2 * Real.pi) by ring] at h
      linarith
  have hk : (k : ℝ) * (G (0, 2 * Real.pi) - G 0) = 0 := by
    have h := hA (0, α 0)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at h
    have h2 := hiter k (2 * Real.pi, α 0)
    rw [← hαper 0, zero_add] at h2
    simp only [hb, h1] at e1
    linarith
  exact_mod_cast (mul_eq_zero.1 hk).resolve_right hBne

/-- **A turned Seifert surface.**  Given two oriented surfaces of a knot, there is a third one
that carries every matrix of the Seifert form of the second and that near the knot stays off a
cone about the first: for each of its points `x` near the knot some point `y` of the knot is such
that no point `p` with `|x - p| ≤ c |p - y|` lies in the first surface. -/
theorem exists_turned_surface (h : IsSeifertMatrix.IsOrientedSurface K F ν)
    (h' : IsSeifertMatrix.IsOrientedSurface K F' ν') :
    ∃ F'' ν'', IsSeifertMatrix.IsOrientedSurface K F'' ν'' ∧
      (∀ {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}, IsSeifertMatrix.OnSurface F' ν' S →
        IsSeifertMatrix.OnSurface F'' ν'' S) ∧
      ∃ (V : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ), IsOpen V ∧ K.carrier ⊆ V ∧ 0 < c ∧
        ∀ x ∈ F'' ∩ V, x ∉ K.carrier → ∃ y ∈ K.carrier,
          ∀ p, ‖x - p‖ ≤ c * ‖p - y‖ → p ∉ F := by
  set C := K 0 with hCdef
  have hCs : ContDiff ℝ ∞ C := K.contDiff 0
  have hC1 : ContDiff ℝ 1 C := hCs.of_le (by simp)
  have hCinj : ∀ s t, C s = C t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t hst =>
    (K.injective' 0 0 s t hst).2
  set a : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => -edgeConormal ν C t with had
  set b : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => ν (C t) with hbd
  have has : ContDiff ℝ ∞ a := h.contDiff_edgeConormal.neg
  have hbs : ContDiff ℝ ∞ b := h.2.2.2.1.comp hCs
  have haa : ∀ t, ⟪a t, a t⟫ = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, norm_neg, norm_edgeConormal (h.cross_deriv_ne_zero 0 t),
      one_pow]
  have hbb : ∀ t, ⟪b t, b t⟫ = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, h.2.2.2.2.1 _ (h.apply_mem 0 t), one_pow]
  have hab : ∀ t, ⟪a t, b t⟫ = 0 := fun t => by
    rw [had, inner_neg_left, inner_edgeConormal_self, neg_zero]
  have haT : ∀ t, ⟪a t, deriv C t⟫ = 0 := fun t => by
    rw [had, inner_neg_left, edgeConormal, real_inner_smul_left, inner_cross_left, mul_zero,
      neg_zero]
  have hbT : ∀ t, ⟪b t, deriv C t⟫ = 0 := fun t => h.inner_deriv_eq_zero 0 t
  have hpos : ∀ t, 0 < tripleProduct (deriv C t) (a t) (b t) := fun t => by
    have h1 : tripleProduct (deriv C t) (a t) (b t) =
        ⟪cross (deriv C t) (b t), -a t⟫ := by
      rw [tripleProduct, Matrix.det_fin_three, inner_eq_three]
      simp [cross]
      ring
    rw [h1, had, neg_neg, edgeConormal, inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (h.cross_deriv_ne_zero 0 t)))
      (real_inner_self_pos.2 (h.cross_deriv_ne_zero 0 t))
  -- the disc bundle of the frame
  set Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun p => C p.1 + p.2.re • a p.1 + p.2.im • b p.1 with hΦd
  have hΦs : ContDiff ℝ ∞ Φ :=
    ((hCs.comp contDiff_fst).add ((Complex.reCLM.contDiff.comp contDiff_snd).smul
      (has.comp contDiff_fst))).add ((Complex.imCLM.contDiff.comp contDiff_snd).smul
        (hbs.comp contDiff_fst))
  have hΦp : ∀ t z, Φ (t + 2 * Real.pi, z) = Φ (t, z) := fun t z => by
    simp only [hΦd, had, hbd, hCdef, K.periodic 0 t, periodic_edgeConormal ν (K.periodic 0) t]
  have hinv : ∀ t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ Φ (t, 0) := by
    intro t
    set D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv C t) +
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (a t) +
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (b t) with hD
    have hd : HasFDerivAt Φ D (t, 0) := by
      have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := ((t, 0) : ℝ × ℂ))
      have h1 := ((hCs.differentiable (by simp) t).hasDerivAt.hasFDerivAt).comp ((t, 0) : ℝ × ℂ)
        hfst
      have h2 := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.smul
        (((has.differentiable (by simp) t).hasFDerivAt).comp ((t, 0) : ℝ × ℂ) hfst)
      have h3 := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.smul
        (((hbs.differentiable (by simp) t).hasFDerivAt).comp ((t, 0) : ℝ × ℂ) hfst)
      refine ((h1.add h2).add h3).congr_fderiv ?_
      ext v <;> simp [hD]
    rw [hd.fderiv]
    have hinj : Function.Injective (D : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p hp
      have hp' : p.1 • deriv C t + p.2.re • a t + p.2.im • b t = 0 := by simpa [hD] using hp
      have i1 := congrArg (inner ℝ (a t)) hp'
      have i2 := congrArg (inner ℝ (b t)) hp'
      simp only [inner_add_right, inner_smul_right, haa, hbb, haT, hbT, hab,
        real_inner_comm (a t) (b t), inner_zero_right, mul_zero, mul_one, zero_add,
        add_zero] at i1 i2
      rw [i1, i2, zero_smul, zero_smul, add_zero, add_zero, smul_eq_zero] at hp'
      exact Prod.ext (hp'.resolve_right (K.deriv_ne_zero 0 t)) (Complex.ext i1 i2)
    have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
        finrank_euclideanSpace_fin]
    exact ⟨(LinearMap.linearEquivOfInjective (D : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
      hfin).toContinuousLinearEquiv, ContinuousLinearMap.ext fun p => rfl⟩
  have hΦ1 : ContDiff ℝ 1 Φ := hΦs.of_le (by simp)
  have hΦ0 : ∀ t, Φ (t, 0) = C t := fun t => by simp [hΦd]
  obtain ⟨εi, hεi, hinjΦ⟩ := ThinTube.exists_pos_forall_eq_imp hΦ1 hΦp hinv
    fun s t hst => hCinj s t (by rwa [hΦ0, hΦ0] at hst)
  obtain ⟨εd, hεd, hdΦ⟩ := ThinTube.exists_pos_forall_fderiv_invertible hΦ1 hΦp hinv
  -- the direction of the second surface
  set e' := edgeConormal ν' C with he'd
  have he'T : ∀ t, ⟪-e' t, deriv C t⟫ = 0 := fun t => by
    rw [inner_neg_left, he'd, edgeConormal, real_inner_smul_left, inner_cross_left, mul_zero,
      neg_zero]
  have hdec : ∀ t u, ⟪u, deriv C t⟫ = 0 → u = ⟪a t, u⟫ • a t + ⟪b t, u⟫ • b t := fun t u hu => by
    have h1 := h.eq_add_of_inner_deriv_eq_zero t hu
    simpa only [had, hbd, inner_neg_left, neg_smul_neg] using h1
  have he'1 : ∀ t, ⟪a t, -e' t⟫ ^ 2 + ⟪b t, -e' t⟫ ^ 2 = 1 := fun t => by
    have h1 := congrArg (fun u => ⟪-e' t, u⟫) (hdec t _ (he'T t))
    simp only [inner_add_right, inner_smul_right] at h1
    rw [real_inner_self_eq_norm_sq, norm_neg, norm_edgeConormal (h'.cross_deriv_ne_zero 0 t),
      real_inner_comm (a t) (-e' t), real_inner_comm (b t) (-e' t)] at h1
    linarith
  have he'p : Function.Periodic e' (2 * Real.pi) := periodic_edgeConormal ν' (K.periodic 0)
  obtain ⟨α, k, hα, hαp, hpolar⟩ := Link.AngularForm.exists_polar_angle
    (x := fun t => ⟪a t, -e' t⟫) (y := fun t => ⟪b t, -e' t⟫)
    (has.inner ℝ h'.contDiff_edgeConormal.neg) (hbs.inner ℝ h'.contDiff_edgeConormal.neg)
    (fun t => by simp only [had, periodic_edgeConormal ν (K.periodic 0) t, he'p t, hCdef])
    (fun t => by simp only [hbd, he'p t, hCdef, K.periodic 0 t])
    (fun t => by rw [he'1]; exact one_pos)
  simp only [he'1, Real.sqrt_one, one_mul] at hpolar
  have he'eq : ∀ t, -e' t = Real.cos (α t) • a t + Real.sin (α t) • b t := fun t => by
    rw [← (hpolar t).1, ← (hpolar t).2]
    exact hdec t _ (he'T t)
  -- it winds zero times
  obtain ⟨ε₁, hε₁, hlk⟩ := h.exists_pos_linkingIntegral_edgeConormal_eq_zero
  obtain ⟨ε₂, hε₂, hlk'⟩ := h'.exists_pos_linkingIntegral_edgeConormal_eq_zero
  obtain ⟨ε₃, hε₃, hmer⟩ := exists_pos_linkingIntegral_circle (hCs.of_le ENat.LEInfty.out)
    (K.periodic 0) hCinj (haa 0) (hbb 0) (hab 0) (haT 0) (hbT 0) (hpos 0)
  obtain ⟨ε, hε, hεi', hε1', hε2', hε3'⟩ :
      ∃ ε > 0, ε < εi ∧ ε < ε₁ ∧ ε < ε₂ ∧ ε < ε₃ := by
    have : 0 < min εi (min ε₁ (min ε₂ ε₃)) := by positivity
    refine ⟨_, half_pos this, ?_⟩
    have h' := half_lt_self this
    simp only [lt_min_iff] at h'
    exact h'
  have hexp : ∀ θ : ℝ, (ε • Complex.exp ((θ : ℂ) * Complex.I)).re = ε * Real.cos θ ∧
      (ε • Complex.exp ((θ : ℂ) * Complex.I)).im = ε * Real.sin θ := fun θ => by
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hk : k = 0 := by
    refine winding_eq_zero_of_linkingIntegral_eq_zero hC1 (K.periodic 0) hΦs hΦp (ε := ε)
      (fun u t z hz heq => ?_) hε ?_ ?_ (α := fun t => α t + Real.pi)
      (hα.add contDiff_const) (fun t => by simp only [hαp t]; ring) ?_
    · obtain ⟨h0, -⟩ := hinjΦ u t 0 z (by rwa [norm_zero]) (hz.symm ▸ hεi') (by rwa [hΦ0])
      rw [← h0, norm_zero] at hz
      exact hε.ne hz
    · rw [show (fun θ : ℝ => Φ (0, ε • Complex.exp ((θ : ℂ) * Complex.I))) =
          fun θ => C 0 + ε • (Real.cos θ • a 0 + Real.sin θ • b 0) from funext fun θ => by
        simp only [hΦd, (hexp θ).1, (hexp θ).2]
        module, hmer ε hε hε3']
      positivity
    · rw [show (fun t => Φ (t, ε • Complex.exp ((Real.pi : ℂ) * Complex.I))) =
          fun t => C t + ε • edgeConormal ν C t from funext fun t => by
        simp only [hΦd, (hexp _).1, (hexp _).2, Real.cos_pi, Real.sin_pi, had]
        module]
      exact hlk ε hε hε1'
    · rw [show (fun t => Φ (t, ε • Complex.exp (((α t + Real.pi : ℝ) : ℂ) * Complex.I))) =
          fun t => C t + ε • e' t from funext fun t => by
        rw [show e' t = -(Real.cos (α t) • a t + Real.sin (α t) • b t) by rw [← he'eq, neg_neg]]
        simp only [hΦd, (hexp _).1, (hexp _).2, Real.cos_add_pi, Real.sin_add_pi]
        module]
      exact hlk' ε hε hε2'
  -- the family of turns
  set R : ℝ → ℝ × ℂ → ℝ × ℂ :=
    fun u p => (p.1, Complex.exp (((u * (Real.pi - α p.1) : ℝ) : ℂ) * Complex.I) * p.2) with hRd
  have hRs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => R q.1 q.2 :=
    (contDiff_fst.comp contDiff_snd).prodMk ((Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
        (contDiff_const.sub (hα.comp (contDiff_fst.comp contDiff_snd))))).mul contDiff_const)).mul
      (contDiff_snd.comp contDiff_snd))
  have hR1 : ∀ u, ContDiff ℝ ∞ (R u) := fun u => hRs.comp (contDiff_const.prodMk contDiff_id)
  have hRn : ∀ u p, ‖(R u p).2‖ = ‖p.2‖ := fun u p => by
    rw [hRd, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hRR : ∀ u p, R (-u) (R u p) = p := fun u p => by
    simp only [hRd, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_mul,
      neg_add_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have hRp : ∀ u t z, R u (t + 2 * Real.pi, z) = ((R u (t, z)).1 + 2 * Real.pi, (R u (t, z)).2) :=
    fun u t z => by simp only [hRd, hαp t, hk, Int.cast_zero, zero_mul, add_zero]
  set εu := min εi εd with hεud
  have hεu : 0 < εu := lt_min hεi hεd
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := exists_diffeomorph_family_of_tubeFamily
    (K := fun u (_ : Fin 1) p => Φ (R u p)) (fun _ => hΦs.comp hRs)
    (fun u _ t z => by simp only [hRp u t z, hΦp]) (half_pos hεu) (half_lt_self hεu)
    (fun u _ i j s t z w hz hw heq => by
      obtain ⟨h1, m, hm⟩ := hinjΦ (R u (s, z)).1 (R u (t, w)).1 (R u (s, z)).2 (R u (t, w)).2
        (by rw [hRn]; exact hz.trans_le (min_le_left _ _))
        (by rw [hRn]; exact hw.trans_le (min_le_left _ _)) heq
      have hst : s = t + m * (2 * Real.pi) := by
        have : s - t = m * (2 * Real.pi) := hm
        linarith
      refine ⟨Subsingleton.elim _ _, ?_, m, hm⟩
      have hper : Function.Periodic α (2 * Real.pi) := fun x => by
        rw [hαp x, hk, Int.cast_zero, zero_mul, add_zero]
      have e1 : α s = α t := by rw [hst]; exact hper.int_mul m t
      simp only [hRd, e1] at h1
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) h1)
    (fun u _ i t z hz => by
      obtain ⟨e, he⟩ := hdΦ (R u (t, z)).1 (R u (t, z)).2
        (by rw [hRn]; exact hz.trans_le (min_le_right _ _))
      have hd1 : HasFDerivAt (R u) (fderiv ℝ (R u) (t, z)) (t, z) :=
        ((hR1 u).differentiable (by simp) _).hasFDerivAt
      have hd2 : HasFDerivAt (R (-u)) (fderiv ℝ (R (-u)) (R u (t, z))) (R u (t, z)) :=
        ((hR1 (-u)).differentiable (by simp) _).hasFDerivAt
      have hl : (fderiv ℝ (R (-u)) (R u (t, z))).comp (fderiv ℝ (R u) (t, z)) =
          ContinuousLinearMap.id ℝ (ℝ × ℂ) := by
        exact (hd2.comp (t, z) hd1).unique ((hasFDerivAt_id (𝕜 := ℝ) _).congr_of_eventuallyEq
          (Eventually.of_forall fun p => hRR u p))
      have hinj : Function.Injective (fderiv ℝ (R u) (t, z)) :=
        Function.LeftInverse.injective (g := fderiv ℝ (R (-u)) (R u (t, z))) fun v => by
          simpa using DFunLike.congr_fun hl v
      let eR := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
      refine ⟨eR.trans e, ?_⟩
      rw [show (fun p => Φ (R u p)) = Φ ∘ R u from rfl,
        fderiv_comp _ (hΦs.differentiable (by simp) _) ((hR1 u).differentiable (by simp) _), ← he]
      exact ContinuousLinearMap.ext fun v => rfl)
    isOpen_univ (fun u _ i t z _ => mem_univ _)
  have hR0 : ∀ p, R 0 p = p := fun p => by simp [hRd]
  have hmove : ∀ t z, ‖z‖ ≤ εu / 2 → ψ 1 (Φ (t, z)) = Φ (R 1 (t, z)) := fun t z hz => by
    simpa only [hR0] using hψ1 0 t z hz
  have hfix : ∀ t, ψ 1 (C t) = C t := fun t => by
    simpa [hRd, hΦ0] using hmove t 0 (by rw [norm_zero]; exact (half_pos hεu).le)
  have hK : K.mapDiffeo (ψ 1) = K := Link.ext fun i t => by
    obtain rfl := Subsingleton.elim i 0
    exact hfix t
  have hsurf := h'.image_of_diffeomorph_family ψ hψ hψ0
  rw [hK] at hsurf
  refine ⟨_, _, hsurf, fun hS => hS.image_of_diffeomorph_family h' ψ hψ hψ0, ?_⟩
  -- the turned surface near the knot
  obtain ⟨δ, hδ, hδF⟩ := h.exists_pos_forall_inner_edgeConormal_le
  obtain ⟨δ', hδ', hδF'⟩ := h'.exists_pos_forall_inner_edgeConormal_le
  set r := min (εu / 2) (min (δ / 4) (δ' / 2)) with hrd
  have hr : 0 < r := lt_min (half_pos hεu) (lt_min (by linarith) (by linarith))
  set U := Φ '' {p | ‖p.2‖ < r}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨e, he⟩ := hdΦ p.1 p.2 (lt_of_lt_of_le hp ((min_le_left _ _).trans
      ((half_le_self hεu.le).trans (min_le_right _ _))))
    have hs : HasStrictFDerivAt Φ (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) p := by
      rw [he]
      exact hΦs.contDiffAt.hasStrictFDerivAt (by simp)
    rw [← hs.map_nhds_eq_of_equiv]
    exact image_mem_map ((isOpen_lt (continuous_norm.comp continuous_snd)
      continuous_const).mem_nhds hp)
  refine ⟨ψ 1 '' U, 1 / 8, (ψ 1).toHomeomorph.isOpenMap U hU, fun x hx => ?_, by norm_num, ?_⟩
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    exact ⟨C t, ⟨(t, 0), by simpa using hr, hΦ0 t⟩, hfix t⟩
  rintro x ⟨⟨y, hy, rfl⟩, y', ⟨⟨t, z⟩, hz, rfl⟩, hyx⟩ hxK
  obtain rfl := (ψ 1).injective hyx
  have hz' : ‖z‖ < r := hz
  obtain ⟨hz1, hz2⟩ := lt_min_iff.1 hz'
  obtain ⟨hz2, hz3⟩ := lt_min_iff.1 hz2
  rw [hmove t z hz1.le] at hxK ⊢
  refine ⟨C t, mem_iUnion.2 ⟨0, t, rfl⟩, fun p hp hpF => ?_⟩
  set v := z.re • a t + z.im • b t with hvd
  have hnorm : ∀ x y : ℝ, ‖x • a t + y • b t‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, inner_smul_right, haa, hbb, hab, real_inner_comm (a t) (b t)]
    ring
  set w := Complex.exp (((Real.pi - α t : ℝ) : ℂ) * Complex.I) * z with hwd
  have hRw : R 1 (t, z) = (t, w) := by simp [hRd, hwd]
  set u := w.re • a t + w.im • b t with hud
  have hz0 : z ≠ 0 := fun h0 => hxK (by
    rw [h0, show R 1 (t, (0 : ℂ)) = (t, 0) by simp [hRd], hΦ0]
    exact mem_iUnion.2 ⟨0, t, rfl⟩)
  have hvn : ‖v‖ = ‖z‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
    rw [hnorm, Complex.sq_norm, Complex.normSq_apply]; ring)
  have hun : ‖u‖ = ‖z‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
    rw [hnorm, ← show ‖w‖ = ‖z‖ by rw [hwd, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul],
      Complex.sq_norm, Complex.normSq_apply]
    ring)
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hv0 : v ≠ 0 := norm_pos_iff.1 (hvn.symm ▸ hzp)
  have hΦv : Φ (t, z) = C t + v := by simp only [hΦd, hvd, add_assoc]
  have hcone := (hδF' t v hv0 (by rw [hvn]; linarith)).1
    (by rw [hvd, inner_add_left, real_inner_smul_left, real_inner_smul_left, haT, hbT]; ring)
    (hΦv ▸ hy)
  -- the turned vector points along the conormal of the first surface
  have hue : ⟪edgeConormal ν C t, u⟫ = -⟪e' t, v⟫ := by
    rw [show edgeConormal ν C t = -a t by rw [had, neg_neg],
      show e' t = -(Real.cos (α t) • a t + Real.sin (α t) • b t) by rw [← he'eq, neg_neg]]
    simp only [hud, hvd, inner_neg_left, inner_add_left, inner_add_right, real_inner_smul_left,
      inner_smul_right, haa, hbb, hab, real_inner_comm (a t) (b t)]
    rw [show w.re = Real.cos (Real.pi - α t) * z.re - Real.sin (Real.pi - α t) * z.im by
      rw [hwd, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im],
      Real.cos_pi_sub, Real.sin_pi_sub]
    ring
  have hxu : Φ (R 1 (t, z)) = C t + u := by rw [hRw]; simp only [hΦd, hud, add_assoc]
  rw [hxu] at hp
  set q := p - C t with hqd
  have hq : ‖u - q‖ ≤ 1 / 8 * ‖q‖ := by
    rwa [hqd, show u - (p - C t) = C t + u - p by abel]
  have h1 := norm_sub_norm_le u q
  have h2 : ‖q‖ - ‖u‖ ≤ ‖u - q‖ := (norm_sub_norm_le q u).trans_eq (norm_sub_rev q u)
  have h3 : |⟪edgeConormal ν C t, u - q⟫| ≤ ‖u - q‖ :=
    (abs_real_inner_le_norm _ _).trans (by
      rw [norm_edgeConormal (h.cross_deriv_ne_zero 0 t), one_mul])
  rw [inner_sub_right] at h3
  have hq0 : q ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at h1 hq
    linarith
  have hcone' : ⟪e' t, v⟫ ≤ -(‖v‖ / 2) := hcone
  have h4 : 1 / 4 * ‖q‖ ≤ ⟪edgeConormal ν C t, q⟫ := by
    linarith [(abs_le.1 h3).2, hue, hvn, hun]
  have h5 : ‖q‖ < δ := by linarith [hun, norm_nonneg q]
  refine (hδF t q hq0 h5).2 h4 ?_
  rwa [hqd, add_sub_cancel]

end Knot
