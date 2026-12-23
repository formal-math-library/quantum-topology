/-
The class of a relative framed link after a push away from the boundary.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Common
import Canon.Lemmas.FurtherNotions.TransverseEnds.Reparam
import Canon.Lemmas.Skein.Relative.Directed

/-!
# From links that may touch the boundary to transverse links

Let `N` be a region which can be pushed inwards near its framed points.  Every system of directed
bands, which may be tangent to the boundary in its ends, is isotopic to a transverse one, and
isotopic transverse links are isotopic through transverse links.  So there is a map from the isotopy
classes of the wider systems to those of relative framed links which sends the class of a transverse
link to its class.

## Main definitions

* `FurtherNotions.TransverseEnds.IsPushable I N K`: the region `N` can be pushed inwards near `K`.

## Main results

* `FurtherNotions.TransverseEnds.IsPushable.exists_classMap`: the map of the isotopy classes.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N K : Set W} {P : ℝ × W → W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {δ : Fin k → ℝ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

variable (I) in
/-- The region `N` *can be pushed inwards* near the part `K` of its boundary: there is an inward
push, and the rectangles of a relative framed link with ends in `K` which leave the boundary
strictly inwards are transverse to it. -/
structure IsPushable (N K : Set W) : Prop where
  /-- There is an inward push. -/
  exists_isInwardPush : ∃ P : ℝ × W → W, IsInwardPush I N K P
  /-- Rectangles that leave the boundary strictly inwards are transverse to it. -/
  isTransverseToBoundary : ∀ {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W}, (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) → IsRelLinkParam I N ξ b a →
    LeavesInwards I N a → IsTransverseToBoundary I N a

/-- Framed points, some of them run through backwards, are framed points. -/
theorem isFramedPoints_turn (hξ : IsFramedPoints I N ξ) (hδ : ∀ i, |δ i| = 1) :
    IsFramedPoints I N fun i t => ξ i (δ i * t) := by
  have hmem : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, δ i * t ∈ Icc (-1 : ℝ) 1 := fun i t ht =>
    abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht)
  have hne : ∀ i, δ i ≠ 0 := fun i h0 => by simpa [h0] using hδ i
  have hlin : ∀ i, ContDiff ℝ ∞ fun t : ℝ => δ i * t := fun i => contDiff_const.mul contDiff_id
  refine ⟨fun i => (hξ.1 i).comp (hlin i).contMDiff.contMDiffOn (hmem i), fun i t ht h0 => ?_,
    fun i j t ht t' ht' h => ?_, fun i t ht => hξ.2.2.2 i _ (hmem i t ht)⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
      (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => δ i * t) (Icc (-1) 1) t
        (δ i • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasDerivAt_id t).const_mul
        (δ i)).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt.congr_mfderiv
        (by ext; simp)
    have h2 :=
      ((hξ.1 i _ (hmem i t ht)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp t h1
      (hmem i)
    have h3 := h2.mfderivWithin hu
    refine hξ.2.1 i _ (hmem i t ht) (ContinuousLinearMap.ext fun v => ?_)
    have h4 : mfderivWithin 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) (δ i * t) (δ i • (δ i)⁻¹ • v) = 0 :=
      DFunLike.congr_fun (h3.symm.trans h0) ((δ i)⁻¹ • v)
    rwa [smul_inv_smul₀ (hne i)] at h4
  · obtain ⟨rfl, h1⟩ := hξ.2.2.1 i j _ (hmem i t ht) _ (hmem j t' ht') h
    exact ⟨rfl, mul_left_cancel₀ (hne i) h1⟩

/-! ### The class of the pushed links -/

/-- A link of transverse directed bands is a relative framed link. -/
theorem isRelLink_of_turn (hδ : ∀ i, |δ i| = 1)
    (h : IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a) (ht : IsTransverseToBoundary I N a) :
    IsRelLink I N ξ (bandSet b ∪ arcSet a) :=
  ⟨n, m, b, a, ⟨⟨δ, hδ, h⟩, ht⟩, rfl⟩

/-- Links joined through transverse links of directed bands are isotopic relative framed links. -/
theorem JoinedThrough.exists_mk_eq (hδ : ∀ i, |δ i| = 1) {L L' : Set W}
    (h : JoinedThrough I N
      (fun i t => ξ i (δ i * t)) (fun _ a => IsTransverseToBoundary I N a) L L') :
    ∃ (hL : IsRelLink I N ξ L) (hL' : IsRelLink I N ξ L'),
      (Quot.mk _ ⟨L, hL⟩ : RelLinkClass I N ξ) = Quot.mk _ ⟨L', hL'⟩ := by
  obtain ⟨n, m, b, a, hba, ht, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  exact ⟨isRelLink_of_turn hδ (hba.2.2 0 h0) (ht 0 h0),
    isRelLink_of_turn hδ (hba.2.2 1 h1) (ht 1 h1),
    Quot.sound (Relation.EqvGen.rel _ _ ⟨n, m, b, a, hba.1, hba.2.1,
      fun u hu => ⟨⟨δ, hδ, hba.2.2 u hu⟩, ht u hu⟩, rfl, rfl⟩)⟩

variable (I N ξ) in
/-- The relative framed links obtained from the link `M` by the push `P` for small times, with the
function `r`, are in the isotopy class `c`. -/
def IsPushedClass (P : ℝ × W → W) (r : W → ℝ) (M : Set W) (c : RelLinkClass I N ξ) : Prop :=
  ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ h : IsRelLink I N ξ (pushBy P w r '' M), Quot.mk _ ⟨_, h⟩ = c

/-- The pushes of a link of directed bands are in one isotopy class, which is that of the link if
the link is transverse to the boundary. -/
theorem IsPushable.exists_isPushedClass (hN : IsPushable I N K) (hP : IsInwardPush I N K P)
    (hδ : ∀ i, |δ i| = 1) (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i (δ i * t) ∈ K)
    (h : IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a) {r : W → ℝ}
    (hr : GrowsAt I (bandSet b)ᶜ b a univ r) :
    ∃ c, IsPushedClass I N ξ P r (bandSet b ∪ arcSet a) c ∧ ∀ ht : IsTransverseToBoundary I N a,
      c = Quot.mk _ ⟨_, isRelLink_of_turn hδ h ht⟩ := by
  obtain ⟨ε, hε, -, hjoin⟩ := hP.exists_joinedThrough_pushBy hK
    (T := fun _ a => IsTransverseToBoundary I N a) (fun _ _ _ _ h ha =>
      hN.isTransverseToBoundary hK h ha) h hr
  have hτ : ∀ u, 0 ≤ Real.smoothTransition u ∧ 0 ≤ 1 - Real.smoothTransition u := fun u =>
    ⟨Real.smoothTransition.nonneg u, sub_nonneg.2 (Real.smoothTransition.le_one u)⟩
  -- the path of times from `w` to `ε`
  have hpath : ∀ w ∈ Icc 0 ε, (0 < w ∨ IsTransverseToBoundary I N a) →
      JoinedThrough I N (fun i t => ξ i (δ i * t)) (fun _ a => IsTransverseToBoundary I N a)
        (pushBy P w r '' (bandSet b ∪ arcSet a)) (pushBy P ε r '' (bandSet b ∪ arcSet a)) := by
    intro w hw hwT
    have h1 := hjoin (fun u => (1 - Real.smoothTransition u) * w + Real.smoothTransition u * ε)
      (((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
        (Real.smoothTransition.contDiff.mul contDiff_const))
      (fun u => (convex_Icc 0 ε) hw (right_mem_Icc.2 hε.1.le) (hτ u).2 (hτ u).1 (by ring))
      fun u _ hu => hwT.resolve_left fun hw0 => by
        rcases (hτ u).1.eq_or_lt with h2 | h2
        · rw [← h2, sub_zero, one_mul, zero_mul, add_zero] at hu
          exact hw0.ne' hu
        · exact (add_pos_of_nonneg_of_pos (mul_nonneg (hτ u).2 hw0.le) (mul_pos h2 hε.1)).ne' hu
    beta_reduce at h1
    rwa [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_mul,
      zero_mul, add_zero,
      sub_self, zero_mul, one_mul, zero_add] at h1
  obtain ⟨hε', -, -⟩ := (hpath ε (right_mem_Icc.2 hε.1.le) (Or.inl hε.1)).exists_mk_eq hδ
  refine ⟨Quot.mk _ ⟨_, hε'⟩, ?_, fun ht => ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hε.1] with w hw
    obtain ⟨hw', h2, h3⟩ := (hpath w (Ioc_subset_Icc_self hw) (Or.inl hw.1)).exists_mk_eq hδ
    exact ⟨hw', h3⟩
  · obtain ⟨h1, h2, h3⟩ := (hpath 0 (left_mem_Icc.2 hε.1.le) (Or.inr ht)).exists_mk_eq hδ
    refine h3.symm.trans (congrArg (Quot.mk _) (Subtype.ext ?_))
    show pushBy P 0 r '' _ = _
    rw [pushBy_zero hP.zero, image_id]

/-- The pushes of two links joined by a smooth family are in the same isotopy class. -/
theorem IsPushable.isPushedClass_unique (hN : IsPushable I N K) (hP : IsInwardPush I N K P)
    (hδ : ∀ i, |δ i| = 1) (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i (δ i * t) ∈ K)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (h : IsRelFamily I N (fun i t => ξ i (δ i * t)) b a) {r r' : W → ℝ}
    (hr : GrowsAt I (bandSet (b 0))ᶜ (b 0) (a 0) univ r)
    (hr' : GrowsAt I (bandSet (b 1))ᶜ (b 1) (a 1) univ r') {c c' : RelLinkClass I N ξ}
    (hc : IsPushedClass I N ξ P r (bandSet (b 0) ∪ arcSet (a 0)) c)
    (hc' : IsPushedClass I N ξ P r' (bandSet (b 1) ∪ arcSet (a 1)) c') : c = c' := by
  obtain ⟨ε, hε, hjoin⟩ := hP.exists_joinedThrough_of_isRelFamily hK
    (T := fun _ a => IsTransverseToBoundary I N a) (fun _ _ _ _ h ha =>
      hN.isTransverseToBoundary hK h ha) h hr hr'
  have hmem : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioc 0 ε := Ioc_mem_nhdsGT hε.1
  obtain ⟨w, hw, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩ := (hmem.and (hc.and hc')).exists
  obtain ⟨_, _, h3⟩ := (hjoin w hw).exists_mk_eq hδ
  exact h3

/-- **From links that may touch the boundary to transverse links.**  Let the region `N` be pushable
near its framed points.  There is a map from the isotopy classes of the links of bands which respect
the directions `δ` of the framed points, whatever their contact with the boundary, to the isotopy
classes of relative framed links, which sends the class of each transverse link to its class. -/
theorem IsPushable.exists_classMap [FiniteDimensional ℝ E] (hN : IsPushable I N K)
    (hξ : IsFramedPoints I N ξ) (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) (hδ : ∀ i, |δ i| = 1) :
    ∃ f : Directed.RelLinkClass I N (fun i t => ξ i (δ i * t)) → RelLinkClass I N ξ,
      ∀ (L : Directed.RelLink I N fun i t => ξ i (δ i * t)) (hL : IsRelLink I N ξ L.1),
        f (Quot.mk _ L) = Quot.mk _ ⟨L.1, hL⟩ := by
  have hη := isFramedPoints_turn hξ hδ
  have hKη : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i (δ i * t) ∈ K := fun i t ht => hK i _ <|
    abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht)
  obtain ⟨P, hP⟩ := hN.exists_isInwardPush
  have hex : ∀ M : Directed.RelLink I N fun i t => ξ i (δ i * t),
      ∃ (c : RelLinkClass I N ξ) (r : W → ℝ),
      IsDepth I N (fun i t => ξ i (δ i * t)) M.1 r ∧ IsPushedClass I N ξ P r M.1 c ∧
        ∀ hL : IsRelLink I N ξ M.1, c = Quot.mk _ ⟨M.1, hL⟩ := by
    rintro ⟨_, n, m, b, a, h, rfl⟩
    obtain ⟨r, hr⟩ := exists_isDepth hη h
    obtain ⟨c, hc, hct⟩ := hN.exists_isPushedClass hP hδ hKη h (hr n m b a h rfl)
    refine ⟨c, r, hr, hc, fun hL => ?_⟩
    obtain ⟨n', m', b', a', ⟨⟨δ', -, h'⟩, ht'⟩, hL'⟩ := id hL
    exact hct (ht'.of_union_eq h' h hL'.symm)
  choose f r hr hf hft using hex
  refine ⟨Quot.lift f fun M M' hMM' => ?_, fun L hL => hft L hL⟩
  induction hMM' with
  | rel M M' h =>
    obtain ⟨n, m, b, a, hb, ha, hba, hM, hM'⟩ := h
    have h0 := hba 0 (left_mem_Icc.2 zero_le_one)
    have h1 := hba 1 (right_mem_Icc.2 zero_le_one)
    exact hN.isPushedClass_unique hP hδ hKη ⟨hb, ha, hba⟩ (hr M n m _ _ h0 hM)
      (hr M' n m _ _ h1 hM')
      (hM ▸ hf M) (hM' ▸ hf M')
  | refl M => rfl
  | symm M M' _ ih => exact ih.symm
  | trans M M' M'' _ _ ih ih' => exact ih.trans ih'

end FurtherNotions.TransverseEnds
