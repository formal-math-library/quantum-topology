import Canon.Lemmas.Links2.Proofs.RibbonGraph.Picture
import Canon.Lemmas.Skein.CubeChart
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.SelfLinking

/-!
# Placed ribbon graphs

To move ribbon graphs in space, the proofs place their pieces: a
`Canon.Skein.RibbonLinking.Placement` consists of framed curves for the ribbons and squares for the
coupons.  Its conditions say when the pieces lie as in a ribbon graph: they are embedded
(`IsEmbedded`), one end of an arc lies at a place of a coupon (`IsAt`), all ends do (`IsAttached`).

The official ribbon graphs of space are figures, `RibbonGraphB.InManifold`.  The smooth placements
without free ends that are embedded and attached have exactly the pictures of these.  At a single
end, the official condition `RibbonGraphB.IsLegAt` allows the arc to leave the side of the coupon at
any angle; the condition of the proofs is the case of a right angle, with the framing along the side
and the colour and direction of the place.

## Main results

* `Published2.Links.RibbonGraph.exists_hasPicture_placement`,
  `Published2.Links.RibbonGraph.exists_placement`: embedded and attached placements and official
  ribbon graphs.
* `Published2.Links.RibbonGraph.isAt_iff_isLegAt`: an end of an arc at a place of a coupon.
-/

universe u v

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (TangleEnd EmbeddedRibbonGraph CouponColour differential)
open Canon.Skein (SpacePicture RibbonPicture)
open Canon.Skein.RibbonLinking Canon.Skein.RibbonTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {T : Tangle κ Coupon} {Q : Placement T}

/-- The pieces of a placement are smooth, and its circles have period one. -/
structure IsSmoothPlacement (Q : Placement T) : Prop where
  core : ∀ e, ContDiffOn ℝ ∞ (Q.core e) (T.domain e)
  frame : ∀ e, ContDiffOn ℝ ∞ (Q.frame e) (T.domain e)
  square : ∀ c, ContDiff ℝ ∞ (Q.square c)
  periodic_core : ∀ i, Periodic (Q.core (.inl i)) 1
  periodic_frame : ∀ i, Periodic (Q.frame (.inl i)) 1

/-- A smooth map to space with a smooth field along it is a smooth map to the tangent bundle. -/
theorem contMDiffOn_tangent {s : Set ℝ} {c v : ℝ → Space} (hc : ContDiffOn ℝ ∞ c s)
    (hv : ContDiffOn ℝ ∞ v s) :
    ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ (fun t => (⟨c t, v t⟩ : TangentBundle (𝓡 3) Space)) s :=
  (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (n := ∞)).comp_contMDiffOn
    (contMDiffOn_iff_contDiffOn.2 (hc.prodMk hv) :
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞ _ _)

/-- Every parameter of a circle has the point, velocity and framing of one in the unit interval. -/
theorem IsSmoothPlacement.exists_mem_Ico (hs : IsSmoothPlacement Q) (i : Fin T.numLoops) (t : ℝ) :
    ∃ s ∈ Ico (0 : ℝ) 1, (∃ k : ℤ, t = s + k) ∧ Q.core (.inl i) t = Q.core (.inl i) s ∧
      Q.frame (.inl i) t = Q.frame (.inl i) s ∧
        deriv (Q.core (.inl i)) t = Q.coreVelocity (.inl i) s := by
  have hp : ∀ {f : ℝ → Space}, Periodic f 1 → f t = f (Int.fract t) := fun {f} hf => by
    rw [← Int.self_sub_floor, ← mul_one ((⌊t⌋ : ℤ) : ℝ)]
    exact (hf.sub_int_mul_eq ⌊t⌋).symm
  have hd : Differentiable ℝ (Q.core (.inl i)) :=
    (contDiffOn_univ.1 (hs.core (.inl i))).differentiable (by simp)
  have hd' : Periodic (deriv (Q.core (.inl i))) 1 := fun t => by
    rw [← deriv_comp_add_const (Q.core (.inl i)) 1 t]
    exact congrArg (deriv · t) (funext (hs.periodic_core i))
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
    ⟨⌊t⌋, (Int.fract_add_floor t).symm⟩, hp (hs.periodic_core i), hp (hs.periodic_frame i),
    (hp hd').trans ?_⟩
  exact ((hd _).derivWithin (uniqueDiffOn_Icc zero_lt_one _
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)).symm

/-- The differential of a square of a placement. -/
theorem IsSmoothPlacement.differential_square (hs : IsSmoothPlacement Q) (c : Fin T.numCoupons)
    {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Q.square c) q : ℝ × ℝ → Space) = Q.squareDeriv c q := by
  have hd : DifferentiableAt ℝ (Q.square c) q := (hs.square c).differentiable (by simp) q
  funext w
  show _ = fderivWithin ℝ (Q.square c) (Icc 0 1) q w
  rw [hd.fderivWithin (PlacedFamily.uniqueDiffOn_square q hq), differential, mfderiv_eq_fderiv]

/-- The ribbon graph made of the pieces of an embedded and attached placement. -/
def placedGraph (hT : T.numEnds = 0) (hs : IsSmoothPlacement Q) (hE : Q.IsEmbedded)
    (hA : Q.IsAttached) : Tangle κ Coupon where
  numLoops := T.numLoops
  numEdges := T.numEdges
  numCoupons := T.numCoupons
  numEnds := T.numEnds
  loop i t := ⟨Q.core (.inl i) t, Q.frame (.inl i) t⟩
  edge i t := ⟨Q.core (.inr i) t, Q.frame (.inr i) t⟩
  coupon := Q.square
  loopColour := T.loopColour
  edgeColour := T.edgeColour
  label := T.label
  endpoint := T.endpoint
  isFramedLinkBand :=
    { smooth := fun i =>
        contMDiffOn_univ.1 (contMDiffOn_tangent (hs.core (.inl i)) (hs.frame (.inl i)))
      periodic := fun i t => by
        show (⟨Q.core (.inl i) (t + 1), Q.frame (.inl i) (t + 1)⟩ : TangentBundle (𝓡 3) Space) = _
        rw [hs.periodic_core i t, hs.periodic_frame i t]
      injective := fun i j s t h => by
        obtain ⟨s', hs', ⟨k, rfl⟩, h1, -⟩ := hs.exists_mem_Ico i s
        obtain ⟨t', ht', ⟨l, rfl⟩, h2, -⟩ := hs.exists_mem_Ico j t
        obtain ⟨hij, hst⟩ := hE.core_eq _ _ _ (Ico_subset_Icc_self hs') _
          (Ico_subset_Icc_self ht') (h1.symm.trans (h.trans h2))
        refine ⟨Sum.inl_injective hij, l - k, ?_⟩
        rcases hst with rfl | ⟨-, -, ⟨-, h⟩ | ⟨h, -⟩⟩
        · push_cast
          ring
        · exact absurd h ht'.2.ne
        · exact absurd h hs'.2.ne
      independent := fun i t => by
        obtain ⟨s, hs', -, -, h2, h3⟩ := hs.exists_mem_Ico i t
        have h := hE.independent (.inl i) s (Ico_subset_Icc_self hs')
        rw [← h3, ← h2] at h
        have hv : Canon.curveVelocity (𝓡 3) (Q.core (.inl i)) t = deriv (Q.core (.inl i)) t := by
          rw [Canon.curveVelocity, mfderiv_eq_fderiv]
          rfl
        show LinearIndependent ℝ
          ![Canon.curveVelocity (𝓡 3) (Q.core (.inl i)) t, Q.frame (.inl i) t]
        rw [hv]
        exact h }
  smooth_edge i := contMDiffOn_tangent (hs.core (.inr i)) (hs.frame (.inr i))
  independent_edge i t ht := by
    show LinearIndependent ℝ (M := Space) ![mfderivWithin 𝓘(ℝ) (𝓡 3) (Q.core (.inr i)) (Icc 0 1) t
      (1 : ℝ), Q.frame (.inr i) t]
    rw [mfderivWithin_eq_fderivWithin]
    exact hE.independent (.inr i) t ht
  smooth_coupon c := contMDiff_iff_contDiff.2 (hs.square c)
  immersed_coupon c p hp := by
    show Injective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Q.square c) p : ℝ × ℝ → Space)
    rw [hs.differential_square c hp]
    exact hE.injective_squareDeriv c p hp
  injOn_edge := fun ⟨i, s⟩ hs' ⟨j, t⟩ ht h => by
    obtain ⟨hij, hst⟩ := hE.core_eq (.inr i) (.inr j) s hs' t ht h
    rcases hst with rfl | ⟨_, h, -⟩
    · rw [Sum.inr_injective hij]
    · exact absurd h Sum.inr_ne_inl
  injOn_coupon := hE.injOn_square
  loop_ne_edge i j s t ht h := by
    obtain ⟨s', hs', -, h1, -⟩ := hs.exists_mem_Ico i s
    exact Sum.inl_ne_inr (hE.core_eq _ _ _ (Ico_subset_Icc_self hs') _ ht (h1.symm.trans h)).1
  loop_notMem_coupon i s c := by
    rintro ⟨q, hq, h⟩
    obtain ⟨s', hs', -, h1, -⟩ := hs.exists_mem_Ico i s
    obtain ⟨j, hj, -⟩ := hE.core_eq_square _ _ (Ico_subset_Icc_self hs') c q hq
      (h1.symm.trans h.symm)
    exact Sum.inl_ne_inr hj
  edge_notMem_coupon i t ht c := by
    rintro ⟨q, hq, h⟩
    obtain ⟨-, -, h0 | h1⟩ := hE.core_eq_square _ _ (Ioo_subset_Icc_self ht) c q hq h.symm
    exacts [ht.1.ne' h0, ht.2.ne h1]
  end_notMem_coupon i b e := (hT ▸ e).elim0
  attached i b c p h := by
    obtain ⟨h1, h2, h3, a, e, h4, h5, h6, h7⟩ := hA i b ⟨c, p⟩ h
    have hd := hs.differential_square c ((T.label c).portPoint_mem p)
    refine ⟨h1, h2, h3, a, e, h4, h5, ?_, ?_⟩
    · show (mfderivWithin 𝓘(ℝ) (𝓡 3) (Q.core (.inr i)) (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ) : Space) =
        a • (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Q.square c) ((T.label c).portPoint p) : ℝ × ℝ → Space)
          (0, 1)
      rw [mfderivWithin_eq_fderivWithin, hd]
      exact h6
    · show Q.frame (.inr i) ((b : ℕ) : ℝ) =
        e • (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Q.square c) ((T.label c).portPoint p) : ℝ × ℝ → Space)
          (1, 0)
      rw [hd]
      exact h7

/-- The picture of a placement: every point of every core with its framing vector, each positive
multiple of its velocity and its colour, and every square with its label. -/
def placementPicture (Q : Placement T) : SpacePicture κ Coupon :=
  ({d | ∃ e, ∃ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      d = (⟨Q.core e t, Q.frame e t⟩, ⟨Q.core e t, r • Q.coreVelocity e t⟩, T.strandColour e)},
    range fun c => (fun p : Icc (0 : ℝ × ℝ) 1 => Q.square c p, T.label c))

/-- The picture of a graph is that of its own placement. -/
theorem placementPicture_ownPlacement (T : Tangle κ Coupon) :
    placementPicture (ownPlacement T) = RibbonPicture.ofGraph T := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
  · rintro ⟨e, t, ht, r, hr, rfl⟩
    have hd : t ∈ T.domain e := by
      rcases e with i | i
      exacts [trivial, ht]
    refine ⟨e, t, hd, r, hr, ?_⟩
    rw [ownPlacement_coreVelocity e ht]
    rfl
  · rintro ⟨e, t, ht, r, hr, rfl⟩
    obtain ⟨s, hs, h1, h2, h3, -⟩ := exists_paramSet T e ht
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      rcases e with i | i
      exacts [Ico_subset_Icc_self hs, hs]
    have h4 : T.velocity e t = (ownPlacement T).coreVelocity e s :=
      h3.symm.trans (ownPlacement_coreVelocity e hs').symm
    refine ⟨e, s, hs', r, hr, ?_⟩
    rw [h4, ← h1, ← h2]
    rfl

/-- The graph made of the pieces of a placement has the picture of the placement. -/
theorem ofGraph_placedGraph (hT : T.numEnds = 0) (hs : IsSmoothPlacement Q) (hE : Q.IsEmbedded)
    (hA : Q.IsAttached) :
    RibbonPicture.ofGraph (placedGraph hT hs hE hA) = placementPicture Q := by
  rw [← placementPicture_ownPlacement]
  refine Prod.ext (Set.ext fun d => ?_) rfl
  constructor
  · rintro ⟨i | i, t, ht, r, hr, rfl⟩
    exacts [⟨.inl i, t, ht, r, hr, rfl⟩, ⟨.inr i, t, ht, r, hr, rfl⟩]
  · rintro ⟨i | i, t, ht, r, hr, rfl⟩
    exacts [⟨.inl i, t, ht, r, hr, rfl⟩, ⟨.inr i, t, ht, r, hr, rfl⟩]

section Leg

open RibbonGraphB (det3 level outward IsLegAt)
open RibbonSkein.OtherBridge (det3_smul_swap)

/-- The conditions on the directions at an attached end, for an end that leaves at right angles to
the side, with the framing along the side. -/
theorem exists_directions_iff {u₁ u₂ w f n : ℝ × ℝ × ℝ} (hn : 0 < det3 w f n) {up E top : Bool}
    (hE : E = (up != top)) :
    (∃ a e : ℝ, 0 < (if up then a else -a) ∧ a * e < 0 ∧ w = a • u₂ ∧ f = e • u₁) ↔
      ((∃ a : ℝ, ∃ b > 0, -outward E • w = a • u₁ + (b * outward top) • u₂) ∧ 0 < det3 u₁ u₂ n) ∧
        (∃ a : ℝ, w = a • u₂) ∧ ∃ e : ℝ, f = e • u₁ := by
  subst hE
  constructor
  · rintro ⟨a, e, ha, hae, rfl, rfl⟩
    rw [det3_smul_swap] at hn
    refine ⟨⟨⟨0, if up then a else -a, ha, ?_⟩, pos_of_mul_pos_right hn (neg_nonneg.2 hae.le)⟩,
      ⟨a, rfl⟩, e, rfl⟩
    cases up <;> cases top <;> simp [outward]
  · rintro ⟨⟨⟨a', b, hb, h⟩, hu⟩, ⟨a, rfl⟩, e, rfl⟩
    rw [det3_smul_swap] at hn
    refine ⟨a, e, ?_, neg_pos.1 (pos_of_mul_pos_left hn hu.le), rfl, rfl⟩
    have h' : -outward (up != top) * a * det3 u₁ u₂ n = b * outward top * det3 u₁ u₂ n := by
      have h0 := congrArg (fun x => det3 u₁ x n) h
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at h0 ⊢
      linear_combination h0
    have h1 := mul_right_cancel₀ hu.ne' h'
    cases up <;> cases top <;> simp [outward] at h1 ⊢ <;> linarith

open _root_.Skein (ofCoords3 ofCoords3_apply ofCoords3_coords3 coords3_ofCoords3)
open Canon.GaussIntegral (triple triple_def)

/-- The triple product of vectors of space is the determinant of their coordinates. -/
theorem triple_ofCoords3 (a b c : ℝ × ℝ × ℝ) :
    triple (ofCoords3 a) (ofCoords3 b) (ofCoords3 c) = det3 a b c := by
  simp [triple_def, ofCoords3_apply, det3]

/-- **Ends of arcs at coupons.**  Let `ν` complete the velocity and the framing of an arc at its end
`b` to a positive frame.  The end lies at the place `x` as in the proofs exactly when the arc has
the colour and the direction of the place, is attached there with the normal `ν` as in the official
`RibbonGraphB.IsLegAt`, leaves the side at a right angle in the square and is framed along the
side. -/
theorem isAt_iff_isLegAt {i : Fin T.numEdges} {b : Fin 2} {x : Σ c, (T.label c).Port}
    {γ ν : ℝ → ℝ × ℝ × ℝ} {σ : ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (hσ : Differentiable ℝ σ) (hcore : EqOn (Q.core (.inr i)) (ofCoords3 ∘ γ) (Icc 0 1))
    (hsquare : EqOn (Q.square x.1) (ofCoords3 ∘ σ) (Icc 0 1))
    (hν : 0 < triple (Q.coreVelocity (.inr i) ((b : ℕ) : ℝ)) (Q.frame (.inr i) ((b : ℕ) : ℝ))
      (ofCoords3 (ν ((b : ℕ) : ℝ)))) :
    Q.IsAt i b x ↔ (T.edgeColour i = ((T.label x.1).portEnd x.2).1 ∧
      decide (b = 1) = (T.label x.1).arrives x.2) ∧
      IsLegAt γ ν σ (decide (b = 1)) x.2.isRight ((T.label x.1).portPoint x.2).1 ∧
      (∃ a : ℝ, Q.coreVelocity (.inr i) ((b : ℕ) : ℝ) =
        a • Q.squareDeriv x.1 ((T.label x.1).portPoint x.2) (0, 1)) ∧
      ∃ e : ℝ, Q.frame (.inr i) ((b : ℕ) : ℝ) =
        e • Q.squareDeriv x.1 ((T.label x.1).portPoint x.2) (1, 0) := by
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have hp := (T.label x.1).portPoint_mem x.2
  have h1 : Q.coreVelocity (.inr i) ((b : ℕ) : ℝ) = ofCoords3 (deriv γ ((b : ℕ) : ℝ)) := by
    have h : HasDerivAt (ofCoords3 ∘ γ) (ofCoords3 (deriv γ ((b : ℕ) : ℝ))) ((b : ℕ) : ℝ) :=
      ofCoords3.hasFDerivAt.comp_hasDerivAt _ (hγ _).hasDerivAt
    exact (derivWithin_congr hcore (hcore hb)).trans
      (h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hb))
  have h2 (w : ℝ × ℝ) : Q.squareDeriv x.1 ((T.label x.1).portPoint x.2) w =
      ofCoords3 (fderiv ℝ σ ((T.label x.1).portPoint x.2) w) := by
    have h : HasFDerivAt (ofCoords3 ∘ σ) _ ((T.label x.1).portPoint x.2) :=
      ofCoords3.hasFDerivAt.comp _ (hσ _).hasFDerivAt
    exact congrArg (· w) ((fderivWithin_congr hsquare (hsquare hp)).trans
      (h.hasFDerivWithinAt.fderivWithin (PlacedFamily.uniqueDiffOn_square _ hp)))
  have hinj : Injective ofCoords3 := (LeftInverse.injective coords3_ofCoords3)
  obtain ⟨f, hf⟩ : ∃ f, Q.frame (.inr i) ((b : ℕ) : ℝ) = ofCoords3 f :=
    ⟨_, (ofCoords3_coords3 _).symm⟩
  rw [h1, hf, triple_ofCoords3] at hν
  have hpt : ((((T.label x.1).portPoint x.2).1, level x.2.isRight) : ℝ × ℝ) =
      (T.label x.1).portPoint x.2 := by
    obtain ⟨c, j | j⟩ := x <;> simp [Canon.CouponLabel.portPoint, level]
  have hpos : Q.core (.inr i) ((b : ℕ) : ℝ) = Q.square x.1 ((T.label x.1).portPoint x.2) ↔
      γ ((b : ℕ) : ℝ) = σ ((T.label x.1).portPoint x.2) := by
    rw [hcore hb, hsquare hp]
    exact hinj.eq_iff
  have hsmul (y z : ℝ × ℝ × ℝ) (a : ℝ) : ofCoords3 y = a • ofCoords3 z ↔ y = a • z := by
    rw [← map_smul, hinj.eq_iff]
  unfold IsLegAt
  simp only [hpt, RibbonSkein.OtherBridge.level_decide, h1, h2, hf, hsmul]
  have harr : (T.label x.1).arrives x.2 = (((T.label x.1).portEnd x.2).2 != x.2.isRight) := by
    obtain ⟨c, j | j⟩ := x <;> simp [Canon.CouponLabel.arrives, Canon.CouponLabel.portEnd]
  constructor
  · rintro ⟨hc, ha, hx, hd⟩
    simp only [h1, h2, hf, hsmul] at hd
    have := (exists_directions_iff hν (ha.trans harr)).1 hd
    exact ⟨⟨hc, ha⟩, ⟨hpos.1 hx, this.1⟩, this.2⟩
  · rintro ⟨⟨hc, ha⟩, ⟨hx, hd⟩, hv, he⟩
    refine ⟨hc, ha, hpos.2 hx, ?_⟩
    simp only [h1, h2, hf, hsmul]
    exact (exists_directions_iff hν (ha.trans harr)).2 ⟨hd, hv, he⟩

end Leg

section Official

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- **Embedded and attached placements are ribbon graphs.**  A smooth placement of a graph without
free ends whose pieces are embedded and attached has the picture of an official ribbon graph. -/
theorem exists_hasPicture_placement {T : Tangle V (CouponColour V)} {Q : Placement T}
    (hT : T.numEnds = 0) (hs : IsSmoothPlacement Q) (hE : Q.IsEmbedded) (hA : Q.IsAttached) :
    ∃ X : RibbonGraphB.InManifold V (Manifold.Orientation.euclidean 3),
      HasPicture X (placementPicture Q) :=
  ofGraph_placedGraph hT hs hE hA ▸ exists_hasPicture_closedGraph ⟨placedGraph hT hs hE hA, hT⟩

/-- **Every ribbon graph of space is an embedded and attached placement**: it has the picture of
one. -/
theorem exists_placement (X : RibbonGraphB.InManifold V (Manifold.Orientation.euclidean 3)) :
    ∃ (T : Tangle V (CouponColour V)) (Q : Placement T), T.numEnds = 0 ∧ IsSmoothPlacement Q ∧
      Q.IsEmbedded ∧ Q.IsAttached ∧ HasPicture X (placementPicture Q) := by
  obtain ⟨G, hG⟩ := exists_closedGraph X
  refine ⟨G.1, ownPlacement G.1, G.2, ?_, ownPlacement_isEmbedded, ownPlacement_isAttached, ?_⟩
  · exact ⟨contDiffOn_curve G.1, contDiffOn_framing G.1,
      fun c => contMDiff_iff_contDiff.1 (G.1.smooth_coupon c), periodic_curve G.1,
      periodic_framing G.1⟩
  · rwa [placementPicture_ownPlacement]

end Official

end Published2.Links.RibbonGraph
