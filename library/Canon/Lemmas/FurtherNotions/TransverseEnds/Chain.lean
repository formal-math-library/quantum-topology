/-
Isotopies of relative framed links pushed away from the boundary at their ends.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Families
import Canon.Lemmas.Skein.Relative.SameSide

/-!
# Isotopies of relative framed links, pushed away from the boundary

A relative framed link is pushed away from the boundary by the maps which move a point `x` for the
time `w * r x`, where `r` is a function that grows from the ends of the link.  The pushed links
leave the boundary strictly inwards, they are joined to the given link and to each other by smooth
families, and the pushes of two links that are joined by a smooth family are joined by smooth
families of links which leave the boundary strictly inwards.

The last property is replaced by a condition `T` on the rectangles here, which holds for all
rectangles of relative framed links that leave the boundary strictly inwards.

## Main definitions

* `FurtherNotions.TransverseEnds.JoinedThrough I N ξ T L L'`: the links `L` and `L'` are joined by a
  smooth family of links whose rectangles satisfy `T`.
* `FurtherNotions.TransverseEnds.pushBy P w r`: the map which moves the point `x` for the time
  `w * r x`.
* `FurtherNotions.TransverseEnds.IsDepth I N ξ L r`: the function `r` grows from the ends of the link
  `L` and vanishes near its annuli.

## Main results

* `FurtherNotions.TransverseEnds.IsInwardPush.exists_joinedThrough_pushBy`: the pushes of one link.
* `FurtherNotions.TransverseEnds.IsInwardPush.exists_joinedThrough_of_isRelFamily`: the pushes of two
  links joined by a smooth family.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {N K U : Set W} {P : ℝ × W → W} {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W} {r r' : W → ℝ} {w : ℝ}

/-- The map which moves the point `x` by the push `P` for the time `w * r x`. -/
def pushBy (P : ℝ × W → W) (w : ℝ) (r : W → ℝ) (x : W) : W :=
  P (w * r x, x)

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The push for the time `0` does not move anything. -/
theorem pushBy_zero (hP : ∀ x, P (0, x) = x) : pushBy P 0 r = id := by
  funext x
  rw [pushBy, zero_mul, hP, id]

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The image of a relative framed link under the push, if the annuli do not move. -/
theorem image_pushBy (hP : ∀ x, P (0, x) = x) (hr : ∀ x ∈ bandSet b, r x = 0) :
    pushBy P w r '' (bandSet b ∪ arcSet a) =
      bandSet b ∪ arcSet (pushArcs P w (fun j p => r (a j p)) a) := by
  have h1 : pushBy P w r '' bandSet b = bandSet b := by
    have h2 : EqOn (pushBy P w r) id (bandSet b) := fun x hx => by
      rw [pushBy, hr x hx, mul_zero, hP, id]
    rw [h2.image_eq, image_id]
  have h3 : pushBy P w r '' arcSet a = arcSet (pushArcs P w (fun j p => r (a j p)) a) := by
    ext x
    constructor
    · rintro ⟨_, ⟨j, s, t, hs, hs', ht, rfl⟩, rfl⟩
      exact ⟨j, s, t, hs, hs', ht, rfl⟩
    · rintro ⟨j, s, t, hs, hs', ht, rfl⟩
      exact ⟨_, ⟨j, s, t, hs, hs', ht, rfl⟩, rfl⟩
  rw [image_union, h1, h3]

/-- A function that grows from the ends vanishes there. -/
theorem GrowsAt.apply_eq_zero {S : Set W} (hr : GrowsAt I U b a S r) (j : Fin m) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (hp1 : p.1 = 0 ∨ p.1 = 1) : r (a j p) = 0 := by
  obtain ⟨s, t⟩ := p
  rcases hp1 with h | h <;> simp only at h <;> subst h
  · have h1 := hr.zero j false (-t) ⟨neg_le_neg hp.2.2, neg_le.1 hp.2.1⟩
    rwa [endGerm_false, neg_neg] at h1
  · have h1 := hr.zero j true t hp.2
    rwa [endGerm_true, sub_zero] at h1

/-- A function that grows from the ends and has support off the annuli vanishes on the annuli. -/
theorem GrowsAt.apply_band_eq_zero {S : Set W} (hr : GrowsAt I (bandSet b)ᶜ b a S r) {x : W}
    (hx : x ∈ bandSet b) : r x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hr.tsupport_subset h hx

variable [T2Space W] [IsManifold I ∞ W]

/-- A function that grows from the ends, read along the rectangles, is smooth. -/
theorem GrowsAt.contDiffOn_comp {S : Set W} (hr : GrowsAt I U b a S r)
    (h : IsRelLinkParam I N ξ b a) (j : Fin m) : ContDiffOn ℝ ∞ (fun p => r (a j p)) bandRect :=
  contMDiffOn_iff_contDiffOn.1 (hr.contMDiff.comp_contMDiffOn (h.2.2.1 j))

/-! ### Depth functions of a link -/

variable (I N ξ) in
/-- The function `r` is a *depth function* of the relative framed link `L`: for all parametrisations
of `L` it grows from the ends of the rectangles and has support off the annuli. -/
def IsDepth (L : Set W) (r : W → ℝ) : Prop :=
  ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W), IsRelLinkParam I N ξ b a →
    L = bandSet b ∪ arcSet a → GrowsAt I (bandSet b)ᶜ b a univ r

/-- The annuli of a relative framed link are a closed set which misses the framed points. -/
theorem isClosed_bandSet_and_notMem (hξ : IsFramedPoints I N ξ) (h : IsRelLinkParam I N ξ b a) :
    IsClosed (bandSet b) ∧ ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ bandSet b := by
  refine ⟨?_, fun i t ht => ?_⟩
  · rw [bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => h.1.isCompact_band i).isClosed
  · obtain ⟨j, e, hj⟩ := h.exists_endGerm_eq hξ i
    rintro ⟨i', s, t', ht', heq⟩
    exact h.band_ne_endGerm i' j e s t' ht' (p := (0, t)) ⟨left_mem_Icc.2 zero_le_one, ht⟩
      (heq.trans (hj t ht).symm)

/-- The annuli of a relative framed link do not depend on the parametrisation. -/
theorem bandSet_eq_of_union_eq (h : IsRelLinkParam I N ξ b a) {n' m' : ℕ}
    {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} (h' : IsRelLinkParam I N ξ b' a')
    (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') : bandSet b = bandSet b' := by
  have hd : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}, IsRelLinkParam I N ξ b a →
      (bandSet b ∪ arcSet a) \ arcSet a = bandSet b := fun {n m b a} h => by
    refine union_sdiff_cancel_right ?_
    rintro x ⟨⟨i, s, t, ht, rfl⟩, hx⟩
    obtain ⟨j, p, hp, hjp⟩ := exists_of_mem_arcSet hx
    exact h.2.2.2.2.2.1 i j s t ht p hp hjp.symm
  have h1 := h.arcSet_eq_of_diff_eq (fun _ => rfl) h' (B := ∅) isCompact_empty
    (disjoint_empty _) (by rw [hL])
  rw [← hd h, ← hd h', hL, h1]

/-- A function that grows from the ends in one parametrisation and has support off the annuli is a
depth function. -/
theorem GrowsAt.isDepth (hξ : IsFramedPoints I N ξ) (h : IsRelLinkParam I N ξ b a)
    (hr : GrowsAt I U b a univ r) (hU : Disjoint U (bandSet b)) :
    IsDepth I N ξ (bandSet b ∪ arcSet a) r := by
  intro n' m' b' a' h' hL
  obtain ⟨hc, hn⟩ := isClosed_bandSet_and_notMem hξ h
  rw [← bandSet_eq_of_union_eq h h' hL]
  exact GrowsAt.of_inter_eq hξ h
    { hr with tsupport_subset := hr.tsupport_subset.trans hU.subset_compl_right } hc.isOpen_compl hn
    h' (by rw [hL])

/-- For a relative framed link and a closed set `C` that misses the framed points there is a
function with support off `C` that grows from all ends. -/
theorem exists_growsAt_compl [FiniteDimensional ℝ E] (h : IsRelLinkParam I N ξ b a) {C : Set W}
    (hC : IsClosed C) (hCξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ C) :
    ∃ r : W → ℝ, GrowsAt I Cᶜ b a univ r :=
  exists_growsAt h fun j e t ht => by
    obtain ⟨i, hi⟩ := h.exists_endGerm_zero_eq j e
    rw [hi t ht]
    exact hC.isOpen_compl.mem_nhds (hCξ i t ht)

/-- Every relative framed link has a depth function. -/
theorem exists_isDepth [FiniteDimensional ℝ E] (hξ : IsFramedPoints I N ξ)
    (h : IsRelLinkParam I N ξ b a) : ∃ r : W → ℝ, IsDepth I N ξ (bandSet b ∪ arcSet a) r := by
  obtain ⟨hc, hn⟩ := isClosed_bandSet_and_notMem hξ h
  obtain ⟨r, hr⟩ := exists_growsAt_compl h hc hn
  exact ⟨r, hr.isDepth hξ h disjoint_compl_left⟩

/-! ### Pushed links -/

variable (I N ξ) in
/-- The sets `L` and `L'` are *joined through* relative framed links whose rectangles satisfy `T`:
they are the first and the last member of a smooth family of such links. -/
def JoinedThrough (T : ∀ m : ℕ, (Fin m → ℝ × ℝ → W) → Prop) (L L' : Set W) : Prop :=
  ∃ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W),
    IsRelFamily I N ξ b a ∧ (∀ u ∈ Icc (0 : ℝ) 1, T m (a u)) ∧
    L = bandSet (b 0) ∪ arcSet (a 0) ∧ L' = bandSet (b 1) ∪ arcSet (a 1)

/-- **The pushes of one link.**  For small times `w` the push of a relative framed link is a
relative framed link whose rectangles leave the boundary strictly inwards if `0 < w`, and the pushes
for the times `γ 0` and `γ 1` are joined through the pushes for the times `γ u`. -/
theorem IsInwardPush.exists_joinedThrough_pushBy (hP : IsInwardPush I N K P)
    (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) {T : ∀ m : ℕ, (Fin m → ℝ × ℝ → W) → Prop}
    (hT : ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W), IsRelLinkParam I N ξ b a →
      LeavesInwards I N a → T m a)
    (h : IsRelLinkParam I N ξ b a) (hr : GrowsAt I (bandSet b)ᶜ b a univ r) :
    ∃ ε ∈ Ioc (0 : ℝ) 1,
      (∀ w ∈ Ioc 0 ε, IsRelLinkParam I N ξ b (pushArcs P w (fun j p => r (a j p)) a) ∧
        LeavesInwards I N (pushArcs P w (fun j p => r (a j p)) a)) ∧
      ∀ γ : ℝ → ℝ, ContDiff ℝ ∞ γ → (∀ u, γ u ∈ Icc 0 ε) → (∀ u ∈ Icc (0 : ℝ) 1, γ u = 0 → T m a) →
        JoinedThrough I N ξ T (pushBy P (γ 0) r '' (bandSet b ∪ arcSet a))
          (pushBy P (γ 1) r '' (bandSet b ∪ arcSet a)) := by
  have hweight : IsWeight fun (_ : ℝ) j p => r (a j p) :=
    ⟨fun j => (hr.contDiffOn_comp h j).comp contDiff_snd.contDiffOn fun q hq => hq.2,
      fun _ j p hp => hr.mem_Icc _ (Or.inr (mem_arcSet_of_mem_rect a j hp)),
      fun _ j p hp hp1 => hr.apply_eq_zero j hp hp1⟩
  have hμp : ∀ j e, ∀ t ∈ Icc (-1 : ℝ) 1,
      0 < derivWithin (fun s => endGerm (fun p => r (a j p)) e (s, t)) (Icc 0 1) 0 := by
    intro j e t ht
    have h1 := hr.pos j e t ht (mem_univ _)
    have h2 : ∀ s, endGerm (fun p => r (a j p)) e (s, t) = r (endGerm (a j) e (s, t)) := fun s => by
      cases e <;> rfl
    simpa only [h2] using h1
  obtain ⟨ε, hε, hfam⟩ := hP.exists_isRelFamily_pushArcs h.isRelFamily_const hweight
  have hlink : ∀ w ∈ Icc 0 ε, IsRelLinkParam I N ξ b (pushArcs P w (fun j p => r (a j p)) a) :=
    fun w hw => (hfam w hw).2.2 0 (left_mem_Icc.2 zero_le_one)
  have hin : ∀ w ∈ Ioc 0 ε, LeavesInwards I N (pushArcs P w (fun j p => r (a j p)) a) :=
    fun w hw => hP.leavesInwards_pushArcs h hK (hr.contDiffOn_comp h) (hweight.mem_Icc 0)
      (hweight.zero 0) hμp ⟨hw.1, hw.2.trans hε.2⟩
  have hzero : pushArcs P 0 (fun j p => r (a j p)) a = a := by
    funext j p
    rw [pushArcs, zero_mul, hP.zero]
  refine ⟨ε, hε, fun w hw => ⟨hlink w (Ioc_subset_Icc_self hw), hin w hw⟩, fun γ hγ hγI hTa =>
    ⟨n, m, fun _ => b, fun u => pushArcs P (γ u) (fun j p => r (a j p)) a,
      ⟨fun i => (h.1.1 i).comp contDiff_snd.contMDiff, fun j => ?_, fun u _ => hlink _ (hγI u)⟩,
      fun u hu => ?_, image_pushBy hP.zero fun x hx => hr.apply_band_eq_zero hx,
      image_pushBy hP.zero fun x hx => hr.apply_band_eq_zero hx⟩⟩
  · have h1 := hP.contMDiffOn_pushArcs (a := fun _ => a) h.isRelFamily_const.2.1 hweight hγ
      (fun v => ⟨(hγI v).1, (hγI v).2.trans hε.2⟩) j
    have hρ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞
        fun q : ℝ × ℝ × ℝ => (((q.1, 0), q.2) : (ℝ × ℝ) × (ℝ × ℝ)) :=
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contMDiff
    exact h1.comp hρ.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩
  · beta_reduce
    rcases (hγI u).1.eq_or_lt with h1 | h1
    · rw [← h1, hzero]
      exact hTa u hu h1.symm
    · exact hT n m b _ (hlink _ (hγI u)) (hin _ ⟨h1, (hγI u).2⟩)

/-- **The pushes of two links joined by a smooth family.**  If the relative framed links `L` and
`L'` are joined by a smooth family, then for all small times `w` their pushes are joined through
links that satisfy `T`. -/
theorem IsInwardPush.exists_joinedThrough_of_isRelFamily (hP : IsInwardPush I N K P)
    (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) {T : ∀ m : ℕ, (Fin m → ℝ × ℝ → W) → Prop}
    (hT : ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W), IsRelLinkParam I N ξ b a →
      LeavesInwards I N a → T m a)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} (h : IsRelFamily I N ξ b a)
    (hr : GrowsAt I (bandSet (b 0))ᶜ (b 0) (a 0) univ r)
    (hr' : GrowsAt I (bandSet (b 1))ᶜ (b 1) (a 1) univ r') :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ w ∈ Ioc 0 ε,
      JoinedThrough I N ξ T (pushBy P w r '' (bandSet (b 0) ∪ arcSet (a 0)))
        (pushBy P w r' '' (bandSet (b 1) ∪ arcSet (a 1))) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the weights of the family
  set μ : ℝ → Fin m → ℝ × ℝ → ℝ := fun u j p =>
    (1 - Real.smoothTransition u) * r (a 0 j p) + Real.smoothTransition u * r' (a 1 j p) with hμdef
  have hτ : ∀ u, 0 ≤ Real.smoothTransition u ∧ 0 ≤ 1 - Real.smoothTransition u := fun u =>
    ⟨Real.smoothTransition.nonneg u, sub_nonneg.2 (Real.smoothTransition.le_one u)⟩
  have hμ : IsWeight μ := by
    refine ⟨fun j => ?_, fun u j p hp => ?_, fun u j p hp hp1 => ?_⟩
    · have hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.smoothTransition q.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      exact ((contDiff_const.sub hsm).contDiffOn.mul ((hr.contDiffOn_comp (h.2.2 0 h0) j).comp
        contDiff_snd.contDiffOn fun q hq => hq.2)).add (hsm.contDiffOn.mul
        ((hr'.contDiffOn_comp (h.2.2 1 h1) j).comp contDiff_snd.contDiffOn fun q hq => hq.2))
    · have h2 := hr.mem_Icc _ (Or.inr (mem_arcSet_of_mem_rect (a 0) j hp))
      have h3 := hr'.mem_Icc _ (Or.inr (mem_arcSet_of_mem_rect (a 1) j hp))
      exact (convex_Icc (0 : ℝ) 1) h2 h3 (hτ u).2 (hτ u).1 (by ring)
    · rw [hμdef]
      beta_reduce
      rw [hr.apply_eq_zero j hp hp1, hr'.apply_eq_zero j hp hp1, mul_zero, mul_zero, add_zero]
  have hμp : ∀ u j e, ∀ t ∈ Icc (-1 : ℝ) 1,
      0 < derivWithin (fun s => endGerm (μ u j) e (s, t)) (Icc 0 1) 0 := by
    intro u j e t ht
    have h2 : (fun s => endGerm (μ u j) e (s, t)) = fun s =>
        (1 - Real.smoothTransition u) * r (endGerm (a 0 j) e (s, t)) +
          Real.smoothTransition u * r' (endGerm (a 1 j) e (s, t)) := by
      funext s
      cases e <;> rfl
    have hd := differentiableWithinAt_comp_endGerm (h.2.2 0 h0) hr.contMDiff j e ht h0
    have hd' := differentiableWithinAt_comp_endGerm (h.2.2 1 h1) hr'.contMDiff j e ht h0
    rw [h2, derivWithin_fun_add (hd.const_mul _) (hd'.const_mul _), derivWithin_const_mul_field,
      derivWithin_const_mul_field]
    have h3 := hr.pos j e t ht (mem_univ _)
    have h4 := hr'.pos j e t ht (mem_univ _)
    rcases (hτ u).1.eq_or_lt with h5 | h5
    · rw [← h5, sub_zero, one_mul, zero_mul, add_zero]
      exact h3
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hτ u).2 h3.le) (mul_pos h5 h4)
  obtain ⟨ε, hε, hfam⟩ := hP.exists_isRelFamily_pushArcs h hμ
  refine ⟨ε, hε, fun w hw => ⟨n, m, _, _, hfam w (Ioc_subset_Icc_self hw), fun u hu => ?_, ?_, ?_⟩⟩
  · refine hT n m (b u) _ ((hfam w (Ioc_subset_Icc_self hw)).2.2 u hu) (hP.leavesInwards_pushArcs
      (h.2.2 u hu) hK (fun j => ?_) (hμ.mem_Icc u) (hμ.zero u) (hμp u) ⟨hw.1, hw.2.trans hε.2⟩)
    exact (hμ.contDiffOn j).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp =>
      ⟨mem_univ u, hp⟩
  · rw [image_pushBy hP.zero fun x hx => hr.apply_band_eq_zero hx]
    congr 3
    funext j p
    rw [hμdef]
    beta_reduce
    rw [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
  · rw [image_pushBy hP.zero fun x hx => hr'.apply_band_eq_zero hx]
    congr 3
    funext j p
    rw [hμdef]
    beta_reduce
    rw [Real.smoothTransition.one, sub_self, one_mul, zero_mul, zero_add]

end FurtherNotions.TransverseEnds
