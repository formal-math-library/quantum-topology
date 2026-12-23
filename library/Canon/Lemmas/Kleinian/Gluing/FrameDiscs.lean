/-
Invariant discs from groups of matrices preserving the image of a univalent map.
-/
import Canon.Lemmas.Kleinian.Gluing.Frame
import Canon.Lemmas.Kleinian.Gluing.JoinPlane
import Canon.Lemmas.Kleinian.Gluing.Short.InvariantDisc
import Canon.Lemmas.Kleinian.SubgroupTranslates.Kernel
import Canon.Lemmas.Kleinian.Uniformisation.HalfPlaneAutomorphism
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain

/-!
# Invariant discs in the frame

A subgroup of a discrete torsion free group of matrices that maps the image of a univalent map of
the disc into itself acts on the half-plane through that map, by real Möbius maps and without
fixed points: the powers of an element fixing a point have bounded entries in the coordinate
about it, so they are finitely many.  Read in the frame at a typical point, a domain with such a
group is an invariant disc, and the two actions correspond by an isometry.

## Main results

* `Kleinian.Gluing.eq_one_of_fixedPoint`: no element fixes a point of such an image.
* `Kleinian.Gluing.exists_invariantDisc`: the action and the invariant disc.
* `Kleinian.Gluing.exists_frameDisc`: the invariant disc in a frame.
-/

open Complex Metric Set Function Kleinian.Deformation Kleinian.Univalent
  Kleinian.SubgroupTranslates
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace Kleinian.Gluing

variable {Γ G : Subgroup SL(2, ℂ)} {k : ℂ → ℂ}

/-- An element of a discrete torsion free group that maps the image of a univalent map of the
disc onto itself and fixes the image of the centre is one. -/
theorem eq_one_of_fixedPoint [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (hk : DifferentiableOn ℂ k (ball 0 1)) (hki : InjOn k (ball 0 1)) {g : SL(2, ℂ)} (hg : g ∈ Γ)
    (hpow : ∀ n : ℕ, (∀ u ∈ ball (0 : ℂ) 1, (g ^ n) 1 0 * k u + (g ^ n) 1 1 ≠ 0) ∧
      moebiusMap (g ^ n) '' (k '' ball 0 1) = k '' ball 0 1 ∧ moebiusMap (g ^ n) (k 0) = k 0) :
    g = 1 := by
  obtain ⟨C, -, hC⟩ := exists_entries_bound (zero_lt_one' ℝ)
  have hd : deriv k 0 ≠ 0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hk hki
    (mem_ball_self one_pos)
  have hfin : (range fun n : ℕ => g ^ n).Finite := by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n i j, ‖(g ^ n) i j‖ ≤ B := by
      set s : ℂ := deriv k 0
      set w := k 0
      refine ⟨(C + C) + (C / ‖s‖ + C / ‖s‖ * ‖w‖) + (C * ‖s‖ + (C / ‖s‖ * ‖w‖ ^ 2 +
        2 * ((C + C / ‖s‖ * ‖w‖) * ‖w‖))), fun n => ?_⟩
      obtain ⟨hp, him, hfix⟩ := hpow n
      obtain ⟨-, hb⟩ := hC k (g ^ n) hk hki hp him 0 (by simp) hfix.symm (Units.mk0 _ hd) rfl
      obtain ⟨e₀, e₁, e₂, e₃⟩ := inCoordinate_apply (k 0) (Units.mk0 _ hd) (g ^ n)
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb 0 0)
      have hc : ‖(g ^ n) 1 0‖ ≤ C / ‖s‖ := by
        rw [le_div_iff₀ (norm_pos_iff.2 hd), ← norm_mul]
        exact (congrArg norm e₂).symm.trans_le (hb 1 0)
      have hcw : ‖(g ^ n) 1 0 * w‖ ≤ C / ‖s‖ * ‖w‖ := by rw [norm_mul]; gcongr
      have h11 : ‖(g ^ n) 1 1‖ ≤ C + C / ‖s‖ * ‖w‖ := by
        have h := norm_sub_le ((g ^ n) 1 0 * w + (g ^ n) 1 1) ((g ^ n) 1 0 * w)
        rw [add_sub_cancel_left] at h
        linarith [(congrArg norm e₃).symm.trans_le (hb 1 1)]
      have h00 : ‖(g ^ n) 0 0‖ ≤ C + C / ‖s‖ * ‖w‖ := by
        have h := norm_add_le ((g ^ n) 0 0 - (g ^ n) 1 0 * w) ((g ^ n) 1 0 * w)
        rw [sub_add_cancel] at h
        linarith [(congrArg norm e₀).symm.trans_le (hb 0 0)]
      have h01 : ‖(g ^ n) 0 1‖ ≤
          C * ‖s‖ + (C / ‖s‖ * ‖w‖ ^ 2 + 2 * ((C + C / ‖s‖ * ‖w‖) * ‖w‖)) := by
        have hQ : ‖fixedPolynomial (g ^ n) w‖ ≤ C * ‖s‖ := by
          have h := (congrArg norm e₁).symm.trans_le (hb 0 1)
          rwa [norm_div, norm_neg, Units.val_mk0, div_le_iff₀ (norm_pos_iff.2 hd)] at h
        rw [show (g ^ n) 0 1 = ((g ^ n) 1 0 * w ^ 2 + ((g ^ n) 1 1 - (g ^ n) 0 0) * w) -
          fixedPolynomial (g ^ n) w by rw [fixedPolynomial]; ring]
        refine (norm_sub_le _ _).trans ((add_comm _ _).trans_le (add_le_add hQ ?_))
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow, ← mul_assoc 2]
        gcongr
        linarith [norm_sub_le ((g ^ n) 1 1) ((g ^ n) 0 0)]
      have p1 : 0 ≤ C / ‖s‖ := by positivity
      have p2 : 0 ≤ C / ‖s‖ * ‖w‖ := by positivity
      have p3 : 0 ≤ C * ‖s‖ + (C / ‖s‖ * ‖w‖ ^ 2 + 2 * ((C + C / ‖s‖ * ‖w‖) * ‖w‖)) := by
        positivity
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp at * <;> linarith
    refine (finite_setOf_entries_le Γ B).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨pow_mem hg n, hB n⟩
  obtain ⟨a, -, b, -, hne, hab⟩ :=
    Set.infinite_univ.exists_ne_map_eq_of_mapsTo (fun n _ => mem_range_self n) hfin
  obtain ⟨m, hm, hm1⟩ : ∃ m : ℕ, 0 < m ∧ g ^ m = 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨b - a, by omega, by rw [pow_sub g h.le, ← hab, mul_inv_cancel]⟩
    · exact ⟨a - b, by omega, by rw [pow_sub g h.le, hab, mul_inv_cancel]⟩
  exact htf g hg m hm hm1

/-- **The invariant disc.**  A subgroup of a discrete torsion free group mapping the image of a
univalent map of the disc into itself acts through it on the half-plane, making it an invariant
disc. -/
theorem exists_invariantDisc [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) (hG : G ≤ Γ)
    (hk : DifferentiableOn ℂ k (ball 0 1)) (hki : InjOn k (ball 0 1))
    (hmap : ∀ g ∈ G, ∀ u ∈ ball (0 : ℂ) 1,
      g 1 0 * k u + g 1 1 ≠ 0 ∧ moebiusMap g (k u) ∈ k '' ball 0 1) :
    ∃ _ : MulAction G ℍ, InvariantDisc G k := by
  have hex : ∀ (g : G) (w : ℍ), ∃ σ : ℍ, k (discCoord UpperHalfPlane.I σ) =
      moebiusMap g (k (discCoord UpperHalfPlane.I w)) := fun g w => by
    obtain ⟨v, hv, he⟩ := (hmap g g.2 _ (discCoord_mem_ball UpperHalfPlane.I w)).2
    obtain ⟨σ, rfl⟩ := exists_discCoord_eq UpperHalfPlane.I hv
    exact ⟨σ, he⟩
  choose act hact using hex
  have hinj : ∀ a b : ℍ, k (discCoord UpperHalfPlane.I a) = k (discCoord UpperHalfPlane.I b) →
      a = b := fun a b h => by
    have h' := congrArg (discChart UpperHalfPlane.I)
      (hki (discCoord_mem_ball _ _) (discCoord_mem_ball _ _) h)
    rw [discChart_discCoord, discChart_discCoord] at h'
    exact UpperHalfPlane.ext h'
  let A : MulAction G ℍ :=
    { smul := act
      one_smul := fun w => hinj _ _ ((hact 1 w).trans (by simp [moebiusMap]))
      mul_smul := fun g h w => hinj _ _ <| by
        show k (discCoord _ (act (g * h) w)) = k (discCoord _ (act g (act h w)))
        rw [hact, hact, hact]
        exact moebiusMap_mul _ _ (hmap h h.2 _ (discCoord_mem_ball _ w)).1 }
  have hsmul : ∀ (g : G) (w : ℍ), g • w = act g w := fun _ _ => rfl
  -- each element is a real Möbius map
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_upperHalf
  have hcoord : ∀ z ∈ {z : ℂ | 0 < z.im},
      (z - UpperHalfPlane.I) / (z - starRingEnd ℂ (UpperHalfPlane.I : ℂ)) ∈ ball (0 : ℂ) 1 :=
    fun z hz => discCoord_mem_ball UpperHalfPlane.I ⟨z, hz⟩
  have hK : DifferentiableOn ℂ (fun z => k ((z - UpperHalfPlane.I) /
      (z - starRingEnd ℂ (UpperHalfPlane.I : ℂ)))) {z : ℂ | 0 < z.im} := by
    refine hk.comp (fun z hz => ?_) hcoord
    refine ((differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const _)
      fun h => ?_).differentiableWithinAt
    have h1 := congrArg Complex.im (sub_eq_zero.1 h)
    simp only [UpperHalfPlane.coe_I, conj_I, neg_im, I_im] at h1
    have hz' : 0 < z.im := hz
    linarith
  have hd : ∀ g : G, DifferentiableOn ℂ
      (fun z => ((act g (UpperHalfPlane.ofComplex z) : ℍ) : ℂ)) {z : ℂ | 0 < z.im} := fun g => by
    refine DifferentiableOn.congr (f := fun z => discChart UpperHalfPlane.I
      (invFunOn k (ball 0 1) (moebiusMap g (k ((z - UpperHalfPlane.I) /
        (z - starRingEnd ℂ (UpperHalfPlane.I : ℂ))))))) ?_ fun z hz => ?_
    · refine DifferentiableOn.comp (t := ball 0 1) (fun u hu => (hasDerivAt_discChart _
          (mem_ball_zero_iff.1 hu)).differentiableAt.differentiableWithinAt) ?_
        fun z hz => invFunOn_mem (hmap g g.2 _ (hcoord z hz)).2
      refine (Uniformisation.differentiableOn_invFunOn isOpen_ball hk hki).comp (fun z hz => ?_)
        fun z hz => (hmap g g.2 _ (hcoord z hz)).2
      exact ((hasDerivAt_moebiusMap (hmap g g.2 _ (hcoord z hz)).1).differentiableAt.comp z
        (hK.differentiableAt (hopen.mem_nhds hz))).differentiableWithinAt
    · rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      have h := hki.leftInvOn_invFunOn (discCoord_mem_ball UpperHalfPlane.I (act g ⟨z, hz⟩))
      rw [hact] at h
      exact ((congrArg (discChart _) h).trans (discChart_discCoord _ _)).symm
  refine ⟨A, hk, hki, fun g u hu => (hmap g g.2 u hu).1, fun g τ => hact g τ, fun g => ?_, ?_⟩
  · let e : ℍ ≃ ℍ := MulAction.toPerm g
    exact Uniformisation.exists_smul_eq_of_differentiableOn e (hd g) (hd g⁻¹)
  -- a fixed point forces the identity
  intro g hg τ hfix
  obtain ⟨hdiff, hpinj, himage⟩ := pointChart_spec hk hki τ
  have hfixn : ∀ n : ℕ, (g ^ n) • τ = τ := fun n => by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, hfix, ih]
  refine hg (Subtype.ext (eq_one_of_fixedPoint htf hdiff hpinj (hG g.2) fun n =>
    ⟨fun u hu => ?_, ?_, ?_⟩))
  · obtain ⟨σ, rfl⟩ := exists_discCoord_eq τ hu
    rw [pointChart_discCoord, ← SubgroupClass.coe_pow]
    exact (hmap _ (g ^ n).2 _ (discCoord_mem_ball _ σ)).1
  · rw [himage, ← SubgroupClass.coe_pow]
    ext v
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact (hmap _ (g ^ n).2 u hu).2
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨σ, rfl⟩ := exists_discCoord_eq UpperHalfPlane.I hu
      refine ⟨_, mem_image_of_mem k
        (discCoord_mem_ball UpperHalfPlane.I ((g ^ n)⁻¹ • σ)), ?_⟩
      rw [← hact, ← hsmul, smul_inv_smul]
  · rw [pointChart_zero, ← SubgroupClass.coe_pow, ← hact, ← hsmul, hfixn]

/-- **The invariant disc in a frame.**  A group acting on the half-plane through a univalent map
`k` of it becomes, in the frame of `h` at `τ` and recentred at `σ`, an invariant disc; an
isometry carrying `i` to `σ` takes one action to the other. -/
theorem exists_frameDisc [DiscreteTopology Γ]
    (htf : ∀ g ∈ Γ, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) (hG : G ≤ Γ) [MulAction G ℍ]
    {h : ℂ → ℂ} {τ : ℍ} (ha : frameScale h τ ≠ 0) (hk : DifferentiableOn ℂ k {z : ℂ | 0 < z.im})
    (hki : InjOn k {z : ℂ | 0 < z.im})
    (hpole : ∀ (g : G) (w : ℍ), (g : SL(2, ℂ)) 1 0 * k w + (g : SL(2, ℂ)) 1 1 ≠ 0)
    (hact : ∀ (g : G) (w : ℍ), moebiusMap g (k w) = k ↑(g • w)) (σ : ℍ) :
    ∃ (_ : MulAction (G.map (frameConj (frameScale h τ) (h τ) ha)) ℍ) (n : ℍ ≃ᵢ ℍ),
      InvariantDisc (G.map (frameConj (frameScale h τ) (h τ) ha)) (frameChart h τ k σ) ∧
      n UpperHalfPlane.I = σ ∧ ∀ (g : G) (w : ℍ),
        n ((⟨_, Subgroup.mem_map_of_mem _ g.2⟩ :
          G.map (frameConj (frameScale h τ) (h τ) ha)) • w) = g • n w := by
  set c := frameConj (frameScale h τ) (h τ) ha
  obtain ⟨P, hP⟩ := exists_frameConj_eq_conj (b := h τ) ha
  have : DiscreteTopology (Γ.map c) := by
    have := Hyperbolic.Jorgensen.discreteTopology_map_conj Γ P
    rwa [← hP] at this
  have htf' : ∀ g' ∈ Γ.map c, ∀ m : ℕ, 0 < m → g' ^ m = 1 → g' = 1 := by
    rintro _ ⟨b, hb, rfl⟩ m hm hpow
    rw [← map_pow, ← c.map_one] at hpow
    rw [htf b hb m hm (injective_frameConj ha hpow), map_one]
  obtain ⟨n, hn, hnc⟩ := exists_isometryEquiv_discCoord σ
  have hk' : DifferentiableOn ℂ (frameChart h τ k σ) (ball 0 1) := differentiableOn_frameChart hk
  have key : ∀ (g : G) (w : ℍ), moebiusMap (c g) (frameChart h τ k σ (discCoord σ w)) =
      frameChart h τ k σ (discCoord σ (g • w)) :=
    fun g w => moebiusMap_frameConj_frameChart ha (hpole g w) (hact g w)
  obtain ⟨A, hA⟩ := exists_invariantDisc htf' (Subgroup.map_mono hG) hk' (injOn_frameChart ha hki)
    (by
      rintro _ ⟨g, hg, rfl⟩ u hu
      obtain ⟨w, rfl⟩ := exists_discCoord_eq σ hu
      refine ⟨?_, key ⟨g, hg⟩ w ▸ mem_image_of_mem _ (discCoord_mem_ball _ _)⟩
      rw [frameConj_denom, frameChart_discCoord, add_mul_toFrame ha]
      exact hpole ⟨g, hg⟩ w)
  refine ⟨A, n, hA, hn, fun g w => UpperHalfPlane.ext ?_⟩
  have h1 := hA.apply_smul ⟨_, Subgroup.mem_map_of_mem _ g.2⟩ w
  rw [← hnc, ← hnc, key] at h1
  have h2 := congrArg (discChart σ)
    (injOn_frameChart ha hki (discCoord_mem_ball _ _) (discCoord_mem_ball _ _) h1)
  rwa [discChart_discCoord, discChart_discCoord] at h2

end Kleinian.Gluing
