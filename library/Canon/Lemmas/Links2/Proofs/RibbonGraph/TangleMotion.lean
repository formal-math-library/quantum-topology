/-
Motions of ribbon graphs with free ends as isotopies of ribbon diagrams.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.IsotopyRead
import Canon.Lemmas.Links2.Proofs.RibbonGraph.SlabDrawing
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.MotionBand
import Canon.Published2.RibbonIsotopy

/-!
# Motions of ribbon graphs with free ends are smooth isotopies

A motion of ribbon graphs in the cube (`Canon.Skein.RibbonTangle.Motion`) moves their strands and
coupons smoothly and keeps the strands near the free ends at rest.  When its coupons stay upward it
is a smooth isotopy of coloured ribbon diagrams
(`Published2.RibbonIsotopy.IsSmoothIsotopy`) at rest near the free ends.

The converse is shown in `Canon.Lemmas.Links2.Proofs.RibbonGraph.RestingIsotopy`.

## Main definitions

* `Published2.Links.RibbonGraph.StaysUpward`: the coupons of a motion stay upward.
* `Published2.Links.RibbonGraph.IsRestingIsotopy`: smooth isotopies at rest near the free ends.

## Main results

* `Published2.Links.RibbonGraph.exists_isRestingIsotopy`: a motion whose coupons stay upward is such
  an isotopy.
* `Published2.Links.RibbonGraph.exists_motion_not_isSlabGraph`: a motion can turn a coupon upside
  down, and then it ends at a graph that is no ribbon diagram.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (CouponColour)
open Canon.Skein.RibbonTangle (Tangle Space Motion speed framing IsFreeEnd)
open RibbonGraphB (det3 cross3 level unitSquare openCube IsSameCoupon)
open RibbonSkein.OtherBridge (slabInv labelArrow)

/-! ### The graphs of a motion -/

section Stage

variable {κ : Type u} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v}
  {G G' : Tangle κ Coupon} (m : Motion G G')

/-- The graph of a motion at a time, with the ends numbered as those of the first graph. -/
def stage (s : ℝ) : Tangle κ Coupon :=
  { m.tangleAt s with
    numEnds := G.numEnds
    endpoint := G.endpoint
    end_notMem_coupon := fun i k e he =>
      (m.isValid_pieces s).free_notMem (i, k) ((m.not_isAttached_iff s i k).2 ⟨e, he⟩)
    attached := fun i k c p hp => by
      have h0 : (m.pieces 0).endPoint (i, k) = (m.pieces 0).portAt ⟨c, p⟩ := by
        have h1 := (G.attached i k c p hp).2.2.1
        rw [← m.edge_zero i _ (Canon.arcEnd_mem_Icc k),
          ← m.coupon_zero c _ ((G.label c).portPoint_mem p)] at h1
        exact h1
      have hs := m.endPoint_eq_portAt_of 0 s (i, k) ⟨c, p⟩ h0
      obtain ⟨h1, h2, h3⟩ := (m.isValid_pieces s).attached i k c p hs
      exact ⟨h1, h2, hs, h3⟩ }

/-- The framed points of the strands of a motion with smooth extensions beyond their ends. -/
theorem exists_strand_family (e : G.Strand) :
    ∃ g : ℝ × ℝ → Space × Space, ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (e.isLeft = true → ∀ s, Periodic (fun t => g (s, t)) 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ G.domain e,
        g (s, t) = ((m.band e (s, t)).proj, (m.band e (s, t)).2) := by
  have hsm : ContDiffOn ℝ ∞ (fun p => ((m.band e p).proj, ((m.band e p).2 : Space)))
      (univ ×ˢ G.domain e) := by
    have hp : ContMDiff (𝓡 3).tangent (𝓡 3) ∞ fun b : TangentBundle (𝓡 3) Space => b.proj :=
      Bundle.contMDiff_proj (TangentSpace (𝓡 3) : Space → Type _)
    have hq : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Space) ∞ fun b : TangentBundle (𝓡 3) Space => b.2 :=
      contMDiff_snd_tangentBundle_modelSpace Space (𝓡 3)
    exact (contMDiffOn_iff_contDiffOn.1 (hp.comp_contMDiffOn (m.contMDiffOn_band e))).prodMk
      (contMDiffOn_iff_contDiffOn.1 (hq.comp_contMDiffOn (m.contMDiffOn_band e)))
  rcases e with i | i
  · refine ⟨_, hsm.mono (prod_mono (subset_univ _) subset_rfl), fun _ s t => ?_,
      fun s _ t _ => rfl⟩
    have hper : m.loop i (s, t + 1) = m.loop i (s, t) :=
      (m.isValid_pieces s).isFramedLinkBand.periodic i t
    show ((m.loop i (s, t + 1)).proj, ((m.loop i (s, t + 1)).2 : Space)) = _
    rw [hper]
    rfl
  · obtain ⟨g, hg, hge⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
      (convex_Icc (0 : ℝ) 1) (by rw [interior_Icc]; exact nonempty_Ioo.2 zero_lt_one) isClosed_Icc
      zero_lt_one (hsm.mono (prod_mono (subset_univ (Icc (0 : ℝ) 1)) subset_rfl))
    exact ⟨g, hg, fun h => by simp at h, hge⟩

/-- Near its free ends the strands of a motion have the velocity and the framing of the first
graph. -/
theorem exists_near_free {i : Fin G.numEdges} {k : Fin 2} (hk : IsFreeEnd G i k) :
    ∃ δ > 0, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, |t - ((k : ℕ) : ℝ)| < δ →
      (stage m s).band (Sum.inr i) t = G.band (Sum.inr i) t ∧
        speed (stage m s) (Sum.inr i) t = speed G (Sum.inr i) t := by
  obtain ⟨δ, hδ, h⟩ := m.fixed_ends
  refine ⟨δ, hδ, fun s t ht htk => ⟨h i k hk s t ht htk, ?_⟩⟩
  rw [Canon.Skein.RibbonTangle.speed_eq_derivWithin, Canon.Skein.RibbonTangle.speed_eq_derivWithin]
  refine Filter.EventuallyEq.derivWithin_eq ?_
    (congrArg Bundle.TotalSpace.proj (h i k hk s t ht htk))
  have hn : {t : ℝ | |t - ((k : ℕ) : ℝ)| < δ} ∈ 𝓝 t :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds htk
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with u hu huk
  exact congrArg Bundle.TotalSpace.proj (h i k hk s u hu huk)

end Stage

/-! ### Normals with prescribed values near the free ends -/

/-- Normals along a family of bands can be given a constant value near one parameter. -/
theorem exists_normal_near {S : Set ℝ} {τ β n : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hn : ContDiffOn ℝ ∞ n (S ×ˢ univ))
    (hpos : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, 0 < det3 (τ (s, t)) (β (s, t)) (n (s, t)))
    {p δ : ℝ} (hδ : 0 < δ) {w : ℝ × ℝ × ℝ}
    (hw : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, |t - p| < δ → 0 < det3 (τ (s, t)) (β (s, t)) w) :
    ∃ n' : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiffOn ℝ ∞ n' (S ×ˢ univ) ∧
      (∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, 0 < det3 (τ (s, t)) (β (s, t)) (n' (s, t))) ∧
      (∀ s t, |t - p| ≤ δ / 2 → n' (s, t) = w) ∧ ∀ s t, δ ≤ |t - p| → n' (s, t) = n (s, t) := by
  let χ : ContDiffBump p := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hχ : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => χ x.2) (S ×ˢ univ) :=
    (χ.contDiff.comp contDiff_snd).contDiffOn
  refine ⟨fun x => (1 - χ x.2) • n x + χ x.2 • w,
    ((contDiffOn_const.sub hχ).smul hn).add (hχ.smul contDiffOn_const), fun s hs t ht => ?_,
    fun s t hst => ?_, fun s t hst => ?_⟩
  · have e : det3 (τ (s, t)) (β (s, t)) ((1 - χ t) • n (s, t) + χ t • w) =
        (1 - χ t) * det3 (τ (s, t)) (β (s, t)) (n (s, t)) +
          χ t * det3 (τ (s, t)) (β (s, t)) w := by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e]
    have h1 := hpos s hs t ht
    rcases (χ.nonneg (x := t)).eq_or_lt with h0 | h0
    · simpa [← h0] using h1
    · have h2 := hw s hs t ht (by
        by_contra hle
        exact h0.ne' (χ.zero_of_le_dist (not_lt.1 hle)))
      have h3 := mul_nonneg (sub_nonneg.2 (χ.le_one (x := t))) h1.le
      have h4 := mul_pos h0 h2
      linarith
  · have h1 : χ t = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall.2 hst)
    simp [h1]
  · have h1 : χ t = 0 := χ.zero_of_le_dist hst
    simp [h1]

/-- Normals along a family of bands can be given constant values near some of the ends. -/
theorem exists_normal_ends {S : Set ℝ} {τ β n : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hn : ContDiffOn ℝ ∞ n (S ×ˢ univ))
    (hpos : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, 0 < det3 (τ (s, t)) (β (s, t)) (n (s, t)))
    {P : Fin 2 → Prop} {w : Fin 2 → ℝ × ℝ × ℝ}
    (hw : ∀ k, P k → ∃ δ > 0, ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, |t - ((k : ℕ) : ℝ)| < δ →
      0 < det3 (τ (s, t)) (β (s, t)) (w k)) :
    ∃ n' : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiffOn ℝ ∞ n' (S ×ˢ univ) ∧
      (∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, 0 < det3 (τ (s, t)) (β (s, t)) (n' (s, t))) ∧
      (∀ k, P k → ∃ δ > 0, ∀ s t, |t - ((k : ℕ) : ℝ)| ≤ δ → n' (s, t) = w k) ∧
      ∀ t, (∀ k, P k → 1 / 2 ≤ |t - ((k : ℕ) : ℝ)|) → ∀ s, n' (s, t) = n (s, t) := by
  have key : ∀ (k : Fin 2) (n : ℝ × ℝ → ℝ × ℝ × ℝ), ContDiffOn ℝ ∞ n (S ×ˢ univ) →
      (∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, 0 < det3 (τ (s, t)) (β (s, t)) (n (s, t))) →
      ∃ n' : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiffOn ℝ ∞ n' (S ×ˢ univ) ∧
        (∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, 0 < det3 (τ (s, t)) (β (s, t)) (n' (s, t))) ∧
        (P k → ∃ δ > 0, ∀ s t, |t - ((k : ℕ) : ℝ)| ≤ δ → n' (s, t) = w k) ∧
        ∀ t, (P k → 1 / 2 ≤ |t - ((k : ℕ) : ℝ)|) → ∀ s, n' (s, t) = n (s, t) :=
      fun k n hn hpos => by
    by_cases hk : P k
    · obtain ⟨δ, hδ, h⟩ := hw k hk
      obtain ⟨n', h1, h2, h3, h4⟩ := exists_normal_near hn hpos (lt_min hδ one_half_pos)
        fun s hs t ht hst => h s hs t ht (hst.trans_le (min_le_left _ _))
      exact ⟨n', h1, h2, fun _ => ⟨_, half_pos (lt_min hδ one_half_pos), h3⟩,
        fun t ht s => h4 s t ((min_le_right _ _).trans (ht hk))⟩
    · exact ⟨n, hn, hpos, fun h => absurd h hk, fun _ _ _ => rfl⟩
  obtain ⟨n₀, h1, h2, h3, h4⟩ := key 0 n hn hpos
  obtain ⟨n₁, h1', h2', h3', h4'⟩ := key 1 n₀ h1 h2
  refine ⟨n₁, h1', h2', Fin.forall_fin_two.2 ⟨fun hk => ?_, h3'⟩,
    fun t ht s => (h4' t (ht 1) s).trans (h4 t (ht 0) s)⟩
  obtain ⟨δ, hδ, h⟩ := h3 hk
  refine ⟨min δ (1 / 2), lt_min hδ one_half_pos, fun s t hst => ?_⟩
  refine (h4' t (fun _ => ?_) s).trans (h s t (hst.trans (min_le_left _ _)))
  have := hst.trans (min_le_right _ _)
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, abs_le] at this ⊢
  rw [le_abs]
  right
  linarith

/-! ### The isotopy of a motion -/

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : RibbonGraphB.Boundary V} {a b : ℝ} {G G' : Tangle V (CouponColour V)} (m : Motion G G')

/-- The free ends of a motion stay vertical ends at the same points of the boundaries. -/
theorem IsEndAt.stage {i : Fin G.numEdges} {k : Fin 2} (hk : IsFreeEnd G i k) {top : Bool}
    {p : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (h : IsEndAt a b G i k top p) (s : ℝ) :
    IsEndAt a b (stage m s) i k top p := by
  obtain ⟨δ, hδ, hn⟩ := exists_near_free m hk
  have h0 := hn s ((k : ℕ) : ℝ) (Canon.arcEnd_mem_Icc k) (by simpa using hδ)
  have hc : ∀ {t}, (RibbonGraph.stage m s).band (Sum.inr i) t = G.band (Sum.inr i) t →
      (RibbonGraph.stage m s).curve (Sum.inr i) t = G.curve (Sum.inr i) t :=
    congrArg Bundle.TotalSpace.proj
  refine ⟨h.colour_eq, h.upward_eq, (congrArg _ (hc h0.1)).trans h.curve_eq, ?_, ?_⟩
  · have hm : {t : ℝ | |t - ((k : ℕ) : ℝ)| < δ} ∈ 𝓝 ((k : ℕ) : ℝ) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hδ)
    filter_upwards [h.vertical, self_mem_nhdsWithin, nhdsWithin_le_nhds hm] with t h1 h2 h3
    rw [hc (hn s t h2 h3).1]
    exact h1
  · have hf : framing (RibbonGraph.stage m s) (Sum.inr i) ((k : ℕ) : ℝ) =
        framing G (Sum.inr i) ((k : ℕ) : ℝ) :=
      congrArg (fun b : TangentBundle (𝓡 3) Space => (b.2 : Space)) h0.1
    rw [h0.2, hf]
    exact h.framing_pos

/-- Near a free end the framing vector of the point of the boundary is a normal of the band. -/
theorem exists_free_normal {i : Fin G.numEdges} {k : Fin 2} (hk : IsFreeEnd G i k)
    {top : Bool} {p : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (he : IsEndAt a b G i k top p) :
    ∃ δ > 0, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, |t - ((k : ℕ) : ℝ)| < δ →
      0 < det3 (slabVector a b (speed (stage m s) (Sum.inr i) t))
        (slabVector a b (framing (stage m s) (Sum.inr i) t)) (p.2.1.1, p.2.1.2, 0) := by
  obtain ⟨δ, hδ, hn⟩ := exists_near_free m hk
  have hL : Continuous (slabVector a b) := (slabVector a b).continuous_of_finiteDimensional
  have hs : ContinuousOn (fun t => slabVector a b (speed G (Sum.inr i) t)) (Icc (0 : ℝ) 1) :=
    hL.comp_continuousOn (Canon.Skein.RibbonTangle.continuousOn_speed G (Sum.inr i))
  have hf : ContinuousOn (fun t => slabVector a b (framing G (Sum.inr i) t)) (Icc (0 : ℝ) 1) :=
    hL.comp_continuousOn (Canon.Skein.RibbonTangle.contDiffOn_framing G (Sum.inr i)).continuousOn
  have hdet : Continuous fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      det3 q.1 q.2 (p.2.1.1, p.2.1.2, 0) := by
    unfold det3
    fun_prop
  have hc : ContinuousOn (fun t => det3 (slabVector a b (speed G (Sum.inr i) t))
      (slabVector a b (framing G (Sum.inr i) t)) (p.2.1.1, p.2.1.2, 0)) (Icc (0 : ℝ) 1) :=
    hdet.comp_continuousOn (hs.prodMk hf)
  obtain ⟨δ', hδ', hpos⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((hc _ (Canon.arcEnd_mem_Icc k)).eventually (lt_mem_nhds he.framing_pos)))
  refine ⟨min δ δ', lt_min hδ hδ', fun s t ht htk => ?_⟩
  obtain ⟨h1, h2⟩ := hn s t ht (htk.trans_le (min_le_left _ _))
  have h3 : framing (stage m s) (Sum.inr i) t = framing G (Sum.inr i) t :=
    congrArg (fun b : TangentBundle (𝓡 3) Space => (b.2 : Space)) h1
  rw [h2, h3]
  exact hpos (htk.trans_le (min_le_right _ _)) ht

/-- **The curves and normals of a strand during a motion.** -/
theorem exists_normal_family (h : a < b) (hG : IsSlabGraph a b G A B) (e : G.Strand) :
    ∃ γ ν : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiffOn ℝ ∞ γ (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ ν (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (e.isLeft = true → ∀ s ∈ Icc (0 : ℝ) 1, Periodic (fun t => γ (s, t)) 1 ∧
        Periodic (fun t => ν (s, t)) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ G.domain e, γ (s, t) = slabInv a b ((stage m s).curve e t) ∧
        0 < det3 (slabVector a b (speed (stage m s) e t))
          (slabVector a b (framing (stage m s) e t)) (ν (s, t))) ∧
      ∀ i (k : Fin 2), e = Sum.inr i → IsFreeEnd G i k → ∃ top,
        ∃ p ∈ (if top then B else A).pts, IsEndAt a b G i k top p ∧
          ∃ δ > 0, ∀ s t, |t - ((k : ℕ) : ℝ)| ≤ δ → ν (s, t) = (p.2.1.1, p.2.1.2, 0) := by
  obtain ⟨g, hg, hper, hge⟩ := exists_strand_family m e
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  set γ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => slabInv a b (g p).1 with hγdef
  set β : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => slabVector a b (g p).2 with hβdef
  have hγ : ContDiffOn ℝ ∞ γ S := contDiff_slabInv.comp_contDiffOn hg.fst
  have hβ : ContDiffOn ℝ ∞ β S :=
    (slabVector a b).toContinuousLinearMap.contDiff.comp_contDiffOn hg.snd
  have hin : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiffOn ℝ ∞ f S → ∀ s ∈ Icc (0 : ℝ) 1,
      ContDiff ℝ ∞ fun x => f (s, x) :=
    fun hf s hs => hf.comp_contDiff (contDiff_prodMk_right s) fun x => ⟨hs, mem_univ _⟩
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      deriv (fun y => γ (s, y)) x = fderivWithin ℝ γ S (s, x) (0, 1) := fun s hs x =>
    (RibbonSkein.OtherBridge.hasDerivAt_slice hγ hs x).deriv
  have hcurve : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ G.domain e,
      γ (s, t) = slabInv a b ((stage m s).curve e t) := fun s hs t ht => by
    rw [hγdef]
    dsimp only
    rw [hge s hs t ht]
    rcases e with i | i <;> rfl
  have hvec : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ G.domain e,
      β (s, t) = slabVector a b (framing (stage m s) e t) := fun s hs t ht => by
    rw [hβdef]
    dsimp only
    rw [hge s hs t ht]
    rcases e with i | i <;> rfl
  have hdom : ∀ s, (stage m s).domain e = G.domain e := fun s => by rcases e with i | i <;> rfl
  have hspeed : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ G.domain e,
      fderivWithin ℝ γ S (s, t) (0, 1) = slabVector a b (speed (stage m s) e t) :=
    fun s hs t ht => (hderiv s hs t).symm.trans (deriv_eq_slabVector h.ne (hin hγ s hs)
      (fun u hu => hcurve s hs u (hdom s ▸ hu)) ((hdom s).symm ▸ ht))
  set n : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => cross3 (fderivWithin ℝ γ S p (0, 1)) (β p) with hndef
  have hn : ContDiffOn ℝ ∞ n S :=
    (RibbonGraphB.ContDiff.cross3 contDiff_fst contDiff_snd).comp_contDiffOn
      (((hγ.fderivWithin hu le_rfl).clm_apply contDiffOn_const).prodMk hβ)
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ G.domain e,
      0 < det3 (slabVector a b (speed (stage m s) e t))
        (slabVector a b (framing (stage m s) e t)) (n (s, t)) := fun s hs t ht => by
    rw [hndef]
    dsimp only
    rw [hspeed s hs t ht, hvec s hs t ht]
    have ht' : t ∈ (stage m s).domain e := (hdom s).symm ▸ ht
    have h1 := (isReading_slabInv h.ne (stage m s)).linearIndependent e ht'
    rw [deriv_strand_slabInv h.ne _ _ ht', vectors_slabInv h.ne _ _ ht'] at h1
    exact RibbonGraphB.det3_cross3_pos h1
  rcases e with i | i
  · refine ⟨γ, n, hγ, hn, fun _ s hs => ?_, fun s hs t ht => ⟨hcurve s hs t ht, hpos s hs t ht⟩,
      fun j k hj => by simp at hj⟩
    have h1 : Periodic (fun t => γ (s, t)) 1 := fun t =>
      congrArg (fun z : Space × Space => slabInv a b z.1) (hper rfl s t)
    refine ⟨h1, fun t => ?_⟩
    have hd : deriv (fun y => γ (s, y)) (t + 1) = deriv (fun y => γ (s, y)) t := by
      rw [← deriv_comp_add_const (fun y => γ (s, y)) 1 t]
      exact congrArg (deriv · t) (funext h1)
    have hb : β (s, t + 1) = β (s, t) :=
      congrArg (fun z : Space × Space => slabVector a b z.2) (hper rfl s t)
    simp only [hndef]
    rw [← hderiv s hs (t + 1), ← hderiv s hs t, hd, hb]
  have hw : ∀ k, ∃ w : ℝ × ℝ × ℝ, IsFreeEnd G i k → ∃ top, ∃ p ∈ (if top then B else A).pts,
      IsEndAt a b G i k top p ∧ w = (p.2.1.1, p.2.1.2, 0) := fun k => by
    by_cases hk : IsFreeEnd G i k
    · obtain ⟨top, p, hp, he⟩ := hG.free_end i k hk
      exact ⟨_, fun _ => ⟨top, p, hp, he, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose w hw using hw
  obtain ⟨ν, hν, hνpos, hend, -⟩ := exists_normal_ends (S := Icc (0 : ℝ) 1)
    (τ := fun p => slabVector a b (speed (stage m p.1) (Sum.inr i) p.2))
    (β := fun p => slabVector a b (framing (stage m p.1) (Sum.inr i) p.2)) hn hpos
    (P := IsFreeEnd G i) (w := w) fun k hk => by
      obtain ⟨top, p, -, he, hwp⟩ := hw k hk
      obtain ⟨δ, hδ, hpos⟩ := exists_free_normal m hk he
      exact ⟨δ, hδ, fun s _ t ht htk => hwp ▸ hpos s t ht htk⟩
  refine ⟨γ, ν, hγ, hν, fun hl => by simp at hl, fun s hs t ht =>
    ⟨hcurve s hs t ht, hνpos s hs t ht⟩, fun j k hj hk => ?_⟩
  obtain rfl := Sum.inr_injective hj
  obtain ⟨top, p, hp, he, hwp⟩ := hw k hk
  obtain ⟨δ, hδ, hδw⟩ := hend k hk
  exact ⟨top, p, hp, he, δ, hδ, fun s t hst => (hδw s t hst).trans hwp⟩

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The open cube of the proofs is the open cube between the heights `-1` and `1`. -/
theorem slabInv_mem_openCube {z : Space} (hz : z ∈ Canon.Skein.modelBox) :
    slabInv (-1) 1 z ∈ openCube := by
  have h : ∀ i, |z i| < 1 := hz
  simp only [abs_lt] at h
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [slabInv] <;>
    linarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]

/-- The coupons of a motion **stay upward**: they have parametrisations, smooth in the time and the
point together, for which at every time the height grows from the bottom base to the top base. -/
def StaysUpward {G G' : Tangle V (CouponColour V)} (m : Motion G G') : Prop :=
  ∀ c, ∃ K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiffOn ℝ ∞ K (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (∀ q ∈ unitSquare, Injective (fderiv ℝ (fun q => K (s, q)) q) ∧
      0 < (fderiv ℝ (fun q => K (s, q)) q (0, 1)).2.2) ∧
      IsSameCoupon (fun q : unitSquare => slabInv (-1) 1 (m.coupon c (s, q)))
        (unitSquare.domRestrict fun q => K (s, q))

/-- **At every time the graph of a motion is drawn by smooth families of maps.** -/
theorem exists_isSlabDrawing (hG : IsSlabGraph (-1) 1 G A B) (hm : StaysUpward m) :
    ∃ (γ ν : G.Strand → ℝ × ℝ → ℝ × ℝ × ℝ) (K : Fin G.numCoupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      (∀ e, ContDiffOn ℝ ∞ (γ e) (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      (∀ e, ContDiffOn ℝ ∞ (ν e) (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      (∀ c, ContDiffOn ℝ ∞ (K c) (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsSlabDrawing (-1) 1 (stage m s) A B (fun e t => γ e (s, t))
        (fun e t => ν e (s, t)) fun c q => K c (s, q) := by
  choose γ ν hγ hν hper heq hfree using exists_normal_family m (by norm_num) hG
  choose K hK hKs using hm
  refine ⟨γ, ν, K, hγ, hν, hK, fun s hs => ?_⟩
  have hin : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × W → ℝ × ℝ × ℝ},
      ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1 ×ˢ univ) → ContDiff ℝ ∞ fun x => f (s, x) :=
    fun hf => hf.comp_contDiff (contDiff_prodMk_right s) fun x => ⟨hs, mem_univ _⟩
  have hdom : ∀ e, (stage m s).domain e = G.domain e := fun e => by rcases e with i | i <;> rfl
  refine ⟨fun e => hin (hγ e), fun e => hin (hν e), fun c => hin (hK c),
    fun i => hper (Sum.inl i) rfl s hs, fun e t ht => (heq e s hs t (hdom e ▸ ht)).1,
    fun e t ht => (heq e s hs t (hdom e ▸ ht)).2, fun c q hq => ((hKs c s hs).1 q hq).1,
    fun c q hq => ((hKs c s hs).1 q hq).2, fun c => (hKs c s hs).2, fun e t ht hfr => ?_,
    fun c q hq => slabInv_mem_openCube
      (m.coupon_mem c s q (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)),
    fun i k hk => ?_, fun top p hp => ?_⟩
  · rw [(heq e s hs t (hdom e ▸ ht)).1]
    refine slabInv_mem_openCube ?_
    rw [show (stage m s).curve e t = (m.band e (s, t)).proj by rcases e with i | i <;> rfl]
    exact m.band_proj_mem (hdom e ▸ ht) (fun ⟨i, k, he, hk, hf⟩ => hfr i k hf he hk) s
  · obtain ⟨top, p, hp, he, δ, hδ, hw⟩ := hfree (Sum.inr i) i k rfl hk
    refine ⟨top, p, hp, he.stage m hk s, nhdsWithin_le_nhds ?_⟩
    have hm : {t : ℝ | |t - ((k : ℕ) : ℝ)| < δ} ∈ 𝓝 ((k : ℕ) : ℝ) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hδ)
    exact mem_of_superset hm fun t ht => hw s t (le_of_lt ht)
  · obtain ⟨i, k, hk, he⟩ := hG.exists_free_end top p hp
    refine ⟨i, k, hk, (heq (Sum.inr i) s hs _ (Canon.arcEnd_mem_Icc k)).1.trans ?_⟩
    obtain ⟨δ, hδ, hn⟩ := exists_near_free m hk
    have h1 := (hn s ((k : ℕ) : ℝ) (Canon.arcEnd_mem_Icc k) (by simpa using hδ)).1
    exact (congrArg (fun z : TangentBundle (𝓡 3) Space => slabInv (-1) 1 z.proj) h1).trans he

omit m in
/-- Graphs with the same strands and coupons, in another numbering, are the same ribbon diagrams. -/
def SlabMatch.congr {T : Tangle V (CouponColour V)} {D : RibbonGraphB.Diagram A B}
    (M : SlabMatch a b T D) (f : G.Strand ≃ T.Strand) (g : Fin G.numCoupons ≃ Fin T.numCoupons)
    (hf : ∀ e, (f e).isLeft = e.isLeft) (hcol : ∀ e, T.strandColour (f e) = G.strandColour e)
    (hband : ∀ e, ∀ t ∈ G.domain e, T.band (f e) t = G.band e t)
    (hlab : ∀ c, T.label (g c) = G.label c)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, T.coupon (g c) q = G.coupon c q) : SlabMatch a b G D := by
  have hdom : ∀ e, T.domain (f e) = G.domain e := fun e => by
    have := hf e
    rcases e with i | i <;> rcases h : f _ with j | j <;> simp_all <;> rfl
  have hcurve : ∀ e, ∀ t ∈ G.domain e, T.curve (f e) t = G.curve e t := fun e t ht =>
    congrArg Bundle.TotalSpace.proj (hband e t ht)
  exact {
    ribbon := f.trans M.ribbon
    coupon := g.trans M.coupon
    annular_eq := fun e => (M.annular_eq _).trans (hf e)
    colour_eq := fun e => (M.colour_eq _).trans (hcol e)
    strand_eq := fun e t ht =>
      (M.strand_eq _ t ((hdom e).symm ▸ ht)).trans (congrArg _ (hcurve e t ht))
    framing_pos := fun e t ht => by
      have h1 := M.framing_pos (f e) t ((hdom e).symm ▸ ht)
      have h2 : speed T (f e) t = speed G e t := by
        rw [Canon.Skein.RibbonTangle.speed_eq_derivWithin,
          Canon.Skein.RibbonTangle.speed_eq_derivWithin, hdom e]
        exact derivWithin_congr (hcurve e) (hcurve e t ht)
      have h3 : framing T (f e) t = framing G e t :=
        congrArg (fun b : TangentBundle (𝓡 3) Space => (b.2 : Space)) (hband e t ht)
      rw [h2, h3] at h1
      exact h1
    arrow_eq := fun c => (M.arrow_eq _).trans (congrArg labelArrow (hlab c))
    isSameCoupon := fun c => by
      have h1 : (fun q : unitSquare => slabInv a b (G.coupon c q)) =
          fun q : unitSquare => slabInv a b (T.coupon (g c) q) :=
        funext fun q => congrArg _ (hcoupon c q q.2).symm
      rw [h1]
      exact M.isSameCoupon (g c) }

/-- The diagram `D'` is reached from the diagram `D` by a smooth isotopy **at rest near the free
ends**: there the curves of the ribbons do not depend on the time. -/
def IsRestingIsotopy (D D' : RibbonGraphB.Diagram A B) : Prop :=
  ∃ F : RibbonGraphB.Diagram.Family A B (Icc (0 : ℝ) 1),
    D.shape = F.shapeAt 0 ∧ D'.shape = F.shapeAt 1 ∧
      ∀ x, F.graph.IsFree x → ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        |t - level x.2| < δ → F.strand x.1 (s, t) = F.strand x.1 (0, t)

/-- An isotopy at rest near the free ends is a smooth isotopy. -/
theorem IsRestingIsotopy.isSmoothIsotopy {D D' : RibbonGraphB.Diagram A B}
    (h : IsRestingIsotopy D D') : Published2.RibbonIsotopy.IsSmoothIsotopy D D' :=
  RibbonGraphB.Diagram.isDeformationStep_iff_exists_family.2
    (h.imp fun _ h => ⟨h.1, h.2.1⟩)

/-- **A motion of ribbon graphs whose coupons stay upward is a smooth isotopy**, at rest near the
free ends. -/
theorem exists_isRestingIsotopy (hG : IsSlabGraph (-1) 1 G A B) (hm : StaysUpward m) :
    ∃ D D' : RibbonGraphB.Diagram A B, Nonempty (SlabMatch (-1) 1 G D) ∧
      Nonempty (SlabMatch (-1) 1 G' D') ∧ IsRestingIsotopy D D' := by
  obtain ⟨γ, ν, K, hγ, hν, hK, hd⟩ := exists_isSlabDrawing m hG hm
  have h : (-1 : ℝ) < 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsq : ∀ {q : ℝ × ℝ}, q ∈ unitSquare → q ∈ Icc (0 : ℝ × ℝ) 1 := fun hq =>
    RibbonSkein.OtherBridge.unitSquare_eq ▸ hq
  refine ⟨(hd 0 h0).diagram h, (hd 1 h1).diagram h, ⟨((hd 0 h0).slabMatch h).congr (Equiv.refl _)
    (Equiv.refl _) (fun _ => rfl) (fun e => ?_) (fun e t ht => ?_) (fun _ => rfl)
    fun c q hq => m.coupon_zero c q (hsq hq)⟩, ?_, ?_⟩
  · rcases e with i | i <;> rfl
  · rw [← m.band_zero e ht]
    rcases e with i | i <;> rfl
  · obtain ⟨eL, eE, eC, hκl, hκ, hlab, hl, he, hc, -⟩ := m.exists_equiv_one
    refine ⟨((hd 1 h1).slabMatch h).congr (eL.sumCongr eE).symm eC.symm ?_ ?_ ?_ ?_ ?_⟩
    · rintro (i | i) <;> rfl
    · rintro (i | i)
      · exact (hκl _).symm.trans (congrArg G'.loopColour (eL.apply_symm_apply i))
      · exact (hκ _).symm.trans (congrArg G'.edgeColour (eE.apply_symm_apply i))
    · rintro (i | i) t ht
      · exact (hl _ t).symm.trans (congrArg (G'.loop · t) (eL.apply_symm_apply i))
      · exact (he _ t ht).symm.trans (congrArg (G'.edge · t) (eE.apply_symm_apply i))
    · exact fun c => (hlab _).symm.trans (congrArg G'.label (eC.apply_symm_apply c))
    · exact fun c q hq => (hc _ q (hsq hq)).symm.trans
        (congrArg (G'.coupon · q) (eC.apply_symm_apply c))
  · let F : RibbonGraphB.Diagram.Family A B (Icc (0 : ℝ) 1) :=
      { graph := G.openGraph
        colouring := labellingEquivColouring V _ (openLabelling G)
        strand := fun ρ => γ (G.ribbonEquiv.symm ρ)
        framing := fun ρ => ν (G.ribbonEquiv.symm ρ)
        plaque := K
        strand_contDiffOn := fun ρ => hγ _
        framing_contDiffOn := fun ρ => hν _
        plaque_contDiffOn := hK
        exists_diagram := fun t ht => ⟨(hd t ht).diagram h, rfl⟩ }
    refine ⟨F, rfl, rfl, fun x hx => ?_⟩
    obtain ⟨i, k, j, rfl, hj⟩ := G.exists_end_of_isFree hx
    obtain ⟨δ, hδ, hn⟩ := exists_near_free m ⟨j, hj⟩
    refine ⟨δ, hδ, fun s hs t ht htk => ?_⟩
    rw [RibbonSkein.OtherBridge.level_decide] at htk
    have key : ∀ s ∈ Icc (0 : ℝ) 1, F.strand (G.ribbonEquiv (Sum.inr i)) (s, t) =
        slabInv (-1) 1 (G.curve (Sum.inr i) t) := fun s hs => by
      show γ (G.ribbonEquiv.symm (G.ribbonEquiv (Sum.inr i))) (s, t) = _
      rw [Equiv.symm_apply_apply]
      exact ((hd s hs).strand_eq (Sum.inr i) t ht).trans
        (congrArg (fun z : TangentBundle (𝓡 3) Space => slabInv (-1) 1 z.proj) (hn s t ht htk).1)
    exact (key s hs).trans (key 0 h0).symm

/-! ### A motion whose coupons do not stay upward -/

section TurnedCoupon

/-- A square in the plane of the drawing, turned about one of its corners by the angle `π s`. -/
private def turnedSquare (s : ℝ) : ℝ × ℝ →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (WithLp.toLp 2 ![Real.cos (Real.pi * s) / 4, Real.sin (Real.pi * s) / 4, 0]) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (WithLp.toLp 2 ![-Real.sin (Real.pi * s) / 4, Real.cos (Real.pi * s) / 4, 0])

/-- The first coordinate of the turned square. -/
private theorem turnedSquare_zero (s : ℝ) (q : ℝ × ℝ) : turnedSquare s q 0 =
    (q.1 * Real.cos (Real.pi * s) - q.2 * Real.sin (Real.pi * s)) / 4 := by
  simp [turnedSquare]
  ring

/-- The height of the turned square. -/
private theorem turnedSquare_one (s : ℝ) (q : ℝ × ℝ) : turnedSquare s q 1 =
    (q.1 * Real.sin (Real.pi * s) + q.2 * Real.cos (Real.pi * s)) / 4 := by
  simp [turnedSquare]
  ring

/-- The turned square lies in the plane of the drawing. -/
private theorem turnedSquare_two (s : ℝ) (q : ℝ × ℝ) : turnedSquare s q 2 = 0 := by
  simp [turnedSquare]

/-- The square turns smoothly. -/
private theorem contDiff_turnedSquare :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => turnedSquare p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => turnedSquare p.1 p.2 0
    simp only [turnedSquare_zero]
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => turnedSquare p.1 p.2 1
    simp only [turnedSquare_one]
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => turnedSquare p.1 p.2 2
    simp only [turnedSquare_two]
    fun_prop

/-- The turned square is embedded. -/
private theorem injective_turnedSquare (s : ℝ) : Function.Injective (turnedSquare s) := by
  refine (injective_iff_map_eq_zero _).2 fun q h => ?_
  have h0 := turnedSquare_zero s q
  have h1 := turnedSquare_one s q
  rw [h] at h0 h1
  have h2 := Real.sin_sq_add_cos_sq (Real.pi * s)
  have h0' : q.1 * Real.cos (Real.pi * s) - q.2 * Real.sin (Real.pi * s) = 0 := by
    simpa using h0.symm
  have h1' : q.1 * Real.sin (Real.pi * s) + q.2 * Real.cos (Real.pi * s) = 0 := by
    simpa using h1.symm
  refine Prod.ext ?_ ?_
  · show q.1 = 0
    linear_combination Real.cos (Real.pi * s) * h0' + Real.sin (Real.pi * s) * h1' - q.1 * h2
  · show q.2 = 0
    linear_combination Real.cos (Real.pi * s) * h1' - Real.sin (Real.pi * s) * h0' - q.2 * h2

variable (V)

/-- The ribbon graph that consists of the turned square as a coupon without legs. -/
private def turnedCoupon (s : ℝ) : Tangle V (CouponColour V) where
  numLoops := 0
  numEdges := 0
  numCoupons := 1
  numEnds := 0
  loop i := i.elim0
  edge i := i.elim0
  coupon _ := turnedSquare s
  loopColour i := i.elim0
  edgeColour i := i.elim0
  label _ := ⟨[], [], 𝟙 _⟩
  endpoint :=
    have : IsEmpty ((Σ _ : Fin 1, Canon.CouponLabel.Port
        (⟨[], [], 𝟙 _⟩ : Canon.CouponLabel V (CouponColour V))) ⊕ Fin 0) :=
      ⟨fun q => q.elim (fun x => x.2.elim Fin.elim0 Fin.elim0) Fin.elim0⟩
    Equiv.equivOfIsEmpty _ _
  isFramedLinkBand := Canon.FramedLink.isFramedLinkBand_elim0
  smooth_edge i := i.elim0
  independent_edge i := i.elim0
  smooth_coupon _ := (turnedSquare s).contDiff.contMDiff
  immersed_coupon _ p _ := by
    show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (turnedSquare s) p)
    rw [mfderiv_eq_fderiv, (turnedSquare s).fderiv]
    exact injective_turnedSquare s
  injOn_edge p := p.1.elim0
  injOn_coupon _ _ _ _ e :=
    Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (injective_turnedSquare s e)
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon i := i.elim0
  end_notMem_coupon i := i.elim0
  attached i := i.elim0

/-- The square stays in the open cube. -/
private theorem turnedSquare_mem {s : ℝ} {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    turnedSquare s q ∈ Canon.Skein.modelBox := by
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hq
  have hc := Real.abs_cos_le_one (Real.pi * s)
  have hs := Real.abs_sin_le_one (Real.pi * s)
  have key : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |(q.1 * a + q.2 * b) / 4| < 1 := fun a b ha hb => by
    rw [abs_lt]
    rw [abs_le] at ha hb
    constructor <;> nlinarith
  intro i
  fin_cases i
  · show |turnedSquare s q 0| < 1
    rw [turnedSquare_zero, sub_eq_add_neg, ← mul_neg]
    exact key _ _ hc ((abs_neg _).trans_le hs)
  · show |turnedSquare s q 1| < 1
    rw [turnedSquare_one]
    exact key _ _ hs hc
  · show |turnedSquare s q 2| < 1
    rw [turnedSquare_two]
    simp

/-- The half turn of the coupon is a motion. -/
private def turnMotion : Motion (turnedCoupon V 0) (turnedCoupon V 1) where
  loop i := i.elim0
  edge i := i.elim0
  coupon _ p := turnedSquare p.1 p.2
  smooth_loop i := i.elim0
  smooth_edge i := i.elim0
  smooth_coupon _ := contDiff_turnedSquare.contMDiff
  exists_tangle s := ⟨turnedCoupon V s, rfl, Equiv.refl _, Equiv.refl _, Equiv.refl _,
    fun i => i.elim0, fun i => i.elim0, fun _ => rfl, fun i => i.elim0, fun i => i.elim0,
    fun _ _ _ => rfl⟩
  loop_zero i := i.elim0
  edge_zero i := i.elim0
  coupon_zero _ _ _ := rfl
  numEnds_eq := rfl
  hasPieces_one := ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _,
    fun i => i.elim0, fun i => i.elim0, fun _ => rfl, fun i => i.elim0, fun i => i.elim0,
    fun _ _ _ => rfl⟩
  loop_mem i := i.elim0
  edge_mem i := i.elim0
  coupon_mem _ _ _ hp := turnedSquare_mem ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩
  fixed_ends := ⟨1, one_pos, fun i => i.elim0⟩

/-- **Coupons need not stay upward.**  A motion can turn a coupon upside down: it starts at a ribbon
diagram and ends at a graph that is none. -/
theorem exists_motion_not_isSlabGraph :
    ∃ (G G' : Tangle V (CouponColour V)) (_ : Motion G G'),
      IsSlabGraph (-1) 1 G (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary V) .empty ∧
        ¬ IsSlabGraph (-1) 1 G' (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary V) .empty := by
  refine ⟨_, _, turnMotion V, ?_, fun h => ?_⟩
  · refine ⟨fun e => e.elim (fun i => i.elim0) fun i => i.elim0,
      fun c q hq => slabInv_mem_openCube (turnedSquare_mem hq),
      fun c => ⟨fun q => slabInv (-1) 1 (turnedSquare 0 q),
        contDiff_slabInv.comp (turnedSquare 0).contDiff, fun q _ => ?_, .refl _⟩,
      fun i => i.elim0, fun top p hp => ?_⟩
    · have h1 : HasFDerivAt (fun q => slabInv (-1) 1 (turnedSquare 0 q))
          ((slabVector (-1) 1).toContinuousLinearMap.comp (turnedSquare 0)) q :=
        (hasFDerivAt_slabInv _).comp q (turnedSquare 0).hasFDerivAt
      rw [h1.fderiv]
      refine ⟨(Function.LeftInverse.injective (slabLinear_slabVector (by norm_num))).comp
        (injective_turnedSquare 0), ?_⟩
      show 0 < turnedSquare 0 (0, 1) 1 / (1 - -1)
      rw [turnedSquare_one]
      norm_num
    · cases top <;> exact hp.elim
  · obtain ⟨K, hK, hup, ρ, hρ, hbase, -⟩ := h.exists_upward (0 : Fin 1)
    have hd : ∀ y, HasDerivAt (fun y : ℝ => (K (0, y)).2.2) (fderiv ℝ K (0, y) (0, 1)).2.2 y :=
      fun y => by
        have h1 : HasDerivAt (fun y : ℝ => ((0 : ℝ), y)) (0, 1) y :=
          (hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y)
        have h2 := ((hK.differentiable (by simp)) (0, y)).hasFDerivAt.comp_hasDerivAt y h1
        exact h2.snd.snd
    have hmono : StrictMonoOn (fun y : ℝ => (K (0, y)).2.2) (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => by
          rw [(hd y).deriv]
          rw [interior_Icc] at hy
          exact (hup (0, y) ⟨⟨le_rfl, zero_le_one⟩, hy.1.le, hy.2.le⟩).2
    have hlt := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    have e0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    have e1 : ((0 : ℝ), (1 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, zero_le_one, le_rfl⟩
    have hK' : ∀ q : unitSquare, (K q).2.2 = (-(ρ q : ℝ × ℝ).2 / 4 + 1) / 2 := fun q => by
      have h1 : K q = slabInv (-1) 1 (turnedSquare 1 (ρ q)) := hρ q
      rw [h1]
      show (turnedSquare 1 (ρ q) 1 - -1) / (1 - -1) = _
      rw [turnedSquare_one]
      simp
      ring
    have h0 := hK' ⟨_, e0⟩
    have h1 := hK' ⟨_, e1⟩
    rw [((hbase ⟨_, e0⟩).1).2 rfl] at h0
    rw [((hbase ⟨_, e1⟩).2).2 rfl] at h1
    simp only at hlt h0 h1
    linarith

end TurnedCoupon

end Published2.Links.RibbonGraph

end
