/-
Circles round the holes of a banded graph, above level zero, moved to each other.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatAnnuli
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LoopCurves
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.VerticalMoves
import Canon.Lemmas.FurtherNotions.KirbySlide.Components
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.PunctureIsotopy
import Canon.Lemmas.Skein.SameBands.Cores

/-!
# Moved circles

In a thickened surface flat annuli round the holes of the loops of a banded graph lie at different
positive levels.  Inside the rounded product they are moved to any others, equally many round each
hole, while a set at level zero stays: they are made thin, lowered, and moved to standard annuli
near their loops, each near its level.  The standard annuli of different loops are disjoint, so they
change their levels freely.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsHoleAnnulus G e B`: the set `B` is an annulus round the hole of the
  loop `e`.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_opens_isMoved`: annuli round one hole are moved to each other.
* `FurtherTheorems.GraphLikeBasis.isMoved_holeAnnuli`: annuli round all the holes are.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

section Levels

variable {o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} {O : Set (F × ℝ)}

/-- Sets at different levels are moved one after the other, each near its level. -/
theorem isMoved_biUnion {ι : Type*} {s : Finset ι} {l : ι → ℝ} (hinj : InjOn l s)
    {B B' U : ι → Set F}
    (hU : ∀ q ∈ s, ∃ ε > 0, U q ×ˢ Ioo (l q - ε) (l q + ε) ⊆ O)
    (h : ∀ q ∈ s, ∀ ε > 0,
      IsMoved o (U q ×ˢ Ioo (l q - ε) (l q + ε)) (B q ×ˢ {l q}) (B' q ×ˢ {l q}))
    {A : Set (F × ℝ)} {L : Finset ℝ} (hA : A ⊆ univ ×ˢ (L : Set ℝ)) (hL : ∀ q ∈ s, l q ∉ L) :
    IsMoved o O (A ∪ ⋃ q ∈ s, B q ×ˢ {l q}) (A ∪ ⋃ q ∈ s, B' q ×ˢ {l q}) := by
  classical
  induction s using Finset.induction_on generalizing A L with
  | empty => simpa using IsMoved.refl o O A
  | insert a s ha ih =>
    have hsub := Finset.subset_insert a s
    have haL : l a ∉ L ∪ s.image l := fun hm => by
      rcases Finset.mem_union.1 hm with hm | hm
      · exact hL a (Finset.mem_insert_self a s) hm
      · obtain ⟨q, hq, he⟩ := Finset.mem_image.1 hm
        exact ha (hinj (hsub hq) (Finset.mem_insert_self a s) he ▸ hq)
    obtain ⟨ε₁, hε₁, h1⟩ := hU a (Finset.mem_insert_self a s)
    obtain ⟨ε₂, hε₂, h2⟩ := Metric.mem_nhds_iff.1
      ((L ∪ s.image l).finite_toSet.isClosed.isOpen_compl.mem_nhds haL)
    have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    have h3 := (h a (Finset.mem_insert_self a s) _ hε).union (O' := O)
      (A := A ∪ ⋃ q ∈ s, B q ×ˢ {l q}) ((prod_mono subset_rfl (Ioo_subset_Ioo
        (sub_le_sub_left (min_le_left _ _) _) (add_le_add_right (min_le_left _ _) _))).trans h1) ?_
    · have h4 := ih (hinj.mono (by simp)) (fun q hq => hU q (hsub hq)) (fun q hq => h q (hsub hq))
        (A := A ∪ B' a ×ˢ {l a}) (L := insert (l a) L) (fun x hx => ?_) fun q hq hm => ?_
      · rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, union_comm (B a ×ˢ _),
          ← union_assoc, ← union_assoc]
        refine h3.trans ?_
        rwa [union_right_comm]
      · rcases hx with hx | hx
        · exact ⟨trivial, Finset.mem_coe.2 (Finset.mem_insert_of_mem (hA hx).2)⟩
        · exact ⟨trivial, Finset.mem_coe.2 (hx.2 ▸ Finset.mem_insert_self _ _)⟩
      · rcases Finset.mem_insert.1 hm with hm | hm
        · exact ha (hinj (hsub hq) (Finset.mem_insert_self a s) hm ▸ hq)
        · exact hL q (hsub hq) hm
    · refine disjoint_left.2 fun x hx hx' => h2 (a := x.2) ?_ ?_
      · rw [Real.ball_eq_Ioo]
        exact Ioo_subset_Ioo (sub_le_sub_left (min_le_right _ _) _)
          (add_le_add_right (min_le_right _ _) _) hx'.2
      · rcases hx with hx | hx
        · exact Finset.mem_coe.2 (Finset.mem_union_left _ (hA hx).2)
        · obtain ⟨q, hq, -, he⟩ := mem_iUnion₂.1 hx
          exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, hq, he.symm⟩))

end Levels

section Loops

variable [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {e : Fin nE} {v : Fin nV} {B B' : Set F}

/-- The set `B` is an **annulus round the hole** of the loop `e` of the graph `G`: its core is a
state of the loop coloured one. -/
def IsHoleAnnulus (G : StripGraph F nV nE) (e : Fin nE) (B : Set F) : Prop :=
  ∃ (b : Fin 1 → ℝ × ℝ → F) (D : ∀ e', TemperleyLiebB.Diagram ((Pi.single e 1 : Fin nE → ℕ) e')
    ((Pi.single e 1 : Fin nE → ℕ) e')), IsBandFamily (𝓡 2) b ∧ bandSet b = B ∧
      G.IsTangleState (Pi.single e 1) D (range fun s => b 0 (s, 0))

/-- An annulus round a hole is moved to a thinner one near the loop. -/
theorem IsHoleAnnulus.exists_thin (h : IsHoleAnnulus G e B) (hv : ∀ b, G.ends e b = v)
    {V : Set F} (hV : IsOpen V) (hS : G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ V)
    (hD : G.disc v ⊆ V) : ∃ B' ⊆ B, B' ⊆ V ∧ IsHoleAnnulus G e B' ∧
      ∀ (o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) {U : Set F}, IsOpen U → B ⊆ U →
        ∀ l, ∀ ε > 0, IsMoved o (U ×ˢ Ioo (l - ε) (l + ε)) (B ×ˢ {l}) (B' ×ˢ {l}) := by
  obtain ⟨b, D, hb, rfl, hZ⟩ := h
  have hcore : ∀ s, b 0 (s, 0) ∈ V := fun s =>
    union_subset hS hD (subset_of_isState_single hv (isState_of_isTangleState_single hv hZ)
      (mem_range_self s))
  obtain ⟨ε, hε, hεV⟩ := exists_pos_forall_mem_of_core_mem (F := fun _ => b)
    (fun i => (hb.1 i).continuous.comp continuous_snd) (fun _ _ => hb.2.1) hV
    fun _ _ i s => Subsingleton.elim i 0 ▸ hcore s
  have hw : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hw1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  refine ⟨_, FurtherNotions.KirbySlide.bandSet_thinBand_subset b hw hw1, ?_,
    ⟨_, D, hb.thinBand hw hw1, rfl, ?_⟩,
    fun o U hU hBU l δ hδ => isMoved_thinBand o (V := ⟨U, hU⟩) hb hBU hw hw1 l hδ⟩
  · rintro _ ⟨i, s, t, ht, rfl⟩
    rw [thinBand_apply]
    refine hεV 0 (by simp) i s _ ?_
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le ht).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))
  · simpa [thinBand_apply] using hZ

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- An annulus round a hole is compact. -/
theorem IsHoleAnnulus.isCompact (h : IsHoleAnnulus G e B) : IsCompact B := by
  obtain ⟨b, D, hb, rfl, -⟩ := h
  rw [bandSet_eq_iUnion]
  exact isCompact_iUnion fun i => hb.isCompact_band i

omit [IsManifold (𝓡 2) ∞ F] in
/-- An annulus round a hole has a parametrisation whose core starts at an end of the strip and runs
through it first. -/
theorem IsHoleAnnulus.exists_isCutLoop (h : IsHoleAnnulus G e B) (hv : ∀ b, G.ends e b = v) :
    ∃ b : Fin 1 → ℝ × ℝ → F, IsBandFamily (𝓡 2) b ∧ bandSet b = B ∧
      IsCutLoop (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (G.disc v) (G.strip e (0, 0))
        (G.strip e (1, 0)) fun s => b 0 (s, 0) := by
  obtain ⟨b, D, hb, rfl, hZ⟩ := h
  obtain ⟨t₀, ε, hε, hcut⟩ := exists_isCutLoop_of_isState hv (isState_of_isTangleState_single hv hZ)
    (γ := fun s => b 0 (s, 0)) ((hb.1 0).continuous.comp (by fun_prop)) (fun s => hb.2.1 0 s 0)
    (fun s s' h => (hb.2.2.2.1 0 0 s 0 s' 0 (by simp) (by simp) h).2.2) rfl
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hθ : ContDiff ℝ ∞ fun s => t₀ + ε * s := by fun_prop
  refine ⟨_, Fibred.isBandFamily_reparam hb (Equiv.refl _) (θ := fun _ s => t₀ + ε * s)
    (fun _ => hθ) (fun _ s => ?_) (fun _ s => ?_) (fun _ s s' => ?_), ?_, hcut⟩
  · simpa using hε0
  · rcases hε with rfl | rfl
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨-1, by push_cast; ring⟩
  · rintro ⟨k, hk⟩
    rcases hε with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  · ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, t₀ + ε * s, t, ht, rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      refine ⟨i, (s - t₀) / ε, t, ht, ?_⟩
      show b i (t₀ + ε * ((s - t₀) / ε), t) = b i (s, t)
      rw [mul_div_cancel₀ _ hε0, add_sub_cancel]

/-- **Annuli round one hole** are moved to each other near the loop. -/
theorem exists_opens_isMoved [NormalSpace F] (hv : ∀ b, G.ends e b = v) {U : Set F}
    (hU : IsOpen U) (hS : G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ U) (hD : G.disc v ⊆ U) :
    ∃ V ⊆ U, IsOpen V ∧ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ V ∧ G.disc v ⊆ V ∧
      ∀ (o : Manifold.Orientation (𝓡 2) F) {B B' : Set F}, IsHoleAnnulus G e B →
        IsHoleAnnulus G e B' → B ⊆ V → B' ⊆ V → ∀ l, ∀ ε > 0,
          IsMoved (thickenedOrientation o) (V ×ˢ Ioo (l - ε) (l + ε)) (B ×ˢ {l}) (B' ×ˢ {l}) := by
  obtain ⟨V, hSV, hDV, hVU, hV⟩ := exists_opens_of_loop e v hU hS hD
  refine ⟨V, hVU, V.isOpen, hSV, hDV, fun o B B' hB hB' hBV hBV' l ε hε => ?_⟩
  obtain ⟨b, hb, rfl, hc⟩ := hB.exists_isCutLoop hv
  obtain ⟨b', hb', rfl, hc'⟩ := hB'.exists_isCutLoop hv
  obtain ⟨h1, h2⟩ := hV (fun s => ⟨b 0 (s, 0), hBV ⟨0, s, 0, by simp, rfl⟩⟩) hc
  exact isMoved_annulus o hb hb' hBV hBV' (fun _ => rfl) (fun _ => rfl) h1
    (h2 (fun s => ⟨b' 0 (s, 0), hBV' ⟨0, s, 0, by simp, rfl⟩⟩) hc') l hε

variable {ρ : F → ℝ} {ι : Type*} {s : Finset ι} {f : ι → Fin nE} {C : ι → Set F} {l : ι → ℝ}
  {T₀ : Set (F × ℝ)}

/-- Annuli round the holes at different positive levels are lowered and moved to given annuli, with
a set at level zero fixed. -/
theorem exists_isMoved_lower (o : Manifold.Orientation (𝓡 2) F)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (hf : ∀ q ∈ s, ∀ b, G.ends (f q) b = G.ends (f q) false)
    (hC : ∀ q ∈ s, IsHoleAnnulus G (f q) (C q)) (hl : ∀ q ∈ s, 0 < l q) (hinj : InjOn l s)
    (hO : ∀ q ∈ s, ∀ x ∈ C q, l q ^ 2 < ρ x) (hT₀ : T₀ ⊆ univ ×ˢ {0}) {h : ℝ} (hh : 0 < h)
    {V R : Fin nE → Set F} (hV : ∀ q ∈ s, IsOpen (V (f q)) ∧ (∀ x ∈ V (f q), h ^ 2 < ρ x) ∧
      G.strip (f q) '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ V (f q) ∧ G.disc (G.ends (f q) false) ⊆ V (f q) ∧
      ∀ B ⊆ V (f q), IsHoleAnnulus G (f q) B → ∀ t, ∀ ε > 0, IsMoved (thickenedOrientation o)
        (V (f q) ×ˢ Ioo (t - ε) (t + ε)) (B ×ˢ {t}) (R (f q) ×ˢ {t})) :
    ∃ c > 0, (∀ q ∈ s, c * l q < h) ∧ IsMoved (thickenedOrientation o) {q | q.2 ^ 2 < ρ q.1}
      (T₀ ∪ ⋃ q ∈ s, C q ×ˢ {l q}) (T₀ ∪ ⋃ q ∈ s, R (f q) ×ˢ {c * l q}) := by
  have hthin := fun q (hq : q ∈ s) =>
    (hC q hq).exists_thin (hf q hq) (hV q hq).1 (hV q hq).2.2.1 (hV q hq).2.2.2.1
  choose! C₁ hC₁C hC₁V hC₁ hm using hthin
  have hT₀' : T₀ ⊆ univ ×ˢ (({0} : Finset ℝ) : Set ℝ) := by simpa using hT₀
  -- thinner annuli
  have hU : ∀ q ∈ s, ∃ a, l q ^ 2 < a ∧ ∀ x ∈ C q, a < ρ x := fun q hq => by
    obtain ⟨b, hb, hbC⟩ :=
      (hC q hq).isCompact.exists_forall_le' hρ.continuous.continuousOn (hO q hq)
    obtain ⟨a, ha, hab⟩ := exists_between hb
    exact ⟨a, ha, fun x hx => hab.trans_le (hbC x hx)⟩
  choose! a ha haC using hU
  have h1 := isMoved_biUnion (o := thickenedOrientation o) (O := {q | q.2 ^ 2 < ρ q.1}) hinj
    (B := C) (B' := C₁) (U := fun q => {x | a q < ρ x}) (fun q hq => ?_)
    (fun q hq ε hε => hm q hq _ (isOpen_lt continuous_const hρ.continuous) (haC q hq) _ ε hε) hT₀'
    fun q hq => by simpa using (hl q hq).ne'
  swap
  · obtain ⟨ε, hε, hεa⟩ := Metric.isOpen_iff.1 (isOpen_lt (continuous_pow 2) continuous_const :
      IsOpen {t : ℝ | t ^ 2 < a q}) (l q) (ha q hq)
    rw [Real.ball_eq_Ioo] at hεa
    exact ⟨ε, hε, fun x hx => show x.2 ^ 2 < ρ x.1 from
      (show x.2 ^ 2 < a q from hεa hx.2).trans hx.1⟩
  -- lower levels
  obtain ⟨c, hc0, hc1, hch⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ q ∈ s, c * l q < h := by
    have h0 : ∀ q ∈ s, ∀ᶠ c in 𝓝 (0 : ℝ), c * l q < h := fun q _ =>
      (by fun_prop : Continuous fun c => c * l q).continuousAt.eventually_lt continuousAt_const
        (by simpa using hh)
    obtain ⟨c, ⟨h1, h2⟩, h3⟩ := ((((Finset.eventually_all s).2 h0).and
      (eventually_le_nhds one_pos)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi 0))).exists
    exact ⟨c, h3, h2, h1⟩
  obtain ⟨K, Θ, hK, hKO, hΘo, hΘK, hΘB, hΘ0⟩ := exists_lowering (thickenedOrientation o) hρ hc
    (B := ⋃ q ∈ s, C₁ q ×ˢ {l q}) (s.isCompact_biUnion fun q hq =>
      (hC₁ q hq).isCompact.prod isCompact_singleton) (iUnion₂_subset fun q hq x hx => by
        show x.2 ^ 2 < ρ x.1
        rw [show x.2 = l q from hx.2]
        exact hO q hq _ (hC₁C q hq hx.1)) hc0 hc1
  have h2 : IsMoved (thickenedOrientation o) {q | q.2 ^ 2 < ρ q.1}
      (T₀ ∪ ⋃ q ∈ s, C₁ q ×ˢ {l q}) (T₀ ∪ ⋃ q ∈ s, C₁ q ×ˢ {c * l q}) := by
    refine ⟨K, Θ, hK, hKO, hΘo, hΘK, ?_⟩
    rw [image_union]
    congr 1
    · refine (image_congr fun x hx => ?_).trans (image_id _)
      obtain ⟨x, t⟩ := x
      obtain rfl : t = 0 := (hT₀ hx).2
      exact hΘ0 x
    · rw [image_congr hΘB, image_iUnion₂]
      refine iUnion₂_congr fun q hq => ?_
      ext ⟨x, t⟩
      constructor
      · rintro ⟨⟨y, r⟩, ⟨hy, hr⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨hy, congrArg (c * ·) hr⟩
      · rintro ⟨hx, ht⟩
        exact ⟨(x, l q), ⟨hx, rfl⟩, Prod.ext rfl (mem_singleton_iff.1 ht).symm⟩
  -- the given annuli
  have h3 := isMoved_biUnion (o := thickenedOrientation o) (O := {q | q.2 ^ 2 < ρ q.1})
    (l := fun q => c * l q) (s := s)
    (fun q hq q' hq' he => hinj hq hq' (mul_left_cancel₀ hc0.ne' he))
    (B := C₁) (B' := fun q => R (f q)) (U := fun q => V (f q)) (fun q hq => ?_)
    (fun q hq ε hε => (hV q hq).2.2.2.2 _ (hC₁V q hq) (hC₁ q hq) _ ε hε) hT₀'
    fun q hq hm => (mul_pos hc0 (hl q hq)).ne' (Finset.mem_singleton.1 hm)
  · exact ⟨c, hc0, hch, h1.trans (h2.trans h3)⟩
  · have h4 : 0 < c * l q := mul_pos hc0 (hl q hq)
    refine ⟨min (c * l q) (h - c * l q), lt_min h4 (sub_pos.2 (hch q hq)), fun x hx => ?_⟩
    have h5 := min_le_left (c * l q) (h - c * l q)
    have h6 := min_le_right (c * l q) (h - c * l q)
    exact (pow_lt_pow_left₀ (by linarith [hx.2.2]) (by linarith [hx.2.1]) two_ne_zero).trans
      ((hV q hq).2.1 _ hx.1)

/-- **Circles round the holes at positive levels** are moved to any others, equally many round each
hole, inside the rounded product and with a set at level zero fixed. -/
theorem isMoved_holeAnnuli (o : Manifold.Orientation (𝓡 2) F)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (hf : ∀ q ∈ s, G.ends (f q) false = G.ends (f q) true)
    (hpos : ∀ q ∈ s, ∀ x ∈ G.strip (f q) '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ G.disc (G.ends (f q) false),
      0 < ρ x) {C' : ι → Set F} {l' : ι → ℝ}
    (hC : ∀ q ∈ s, IsHoleAnnulus G (f q) (C q)) (hC' : ∀ q ∈ s, IsHoleAnnulus G (f q) (C' q))
    (hl : ∀ q ∈ s, 0 < l q) (hl' : ∀ q ∈ s, 0 < l' q) (hinj : InjOn l s) (hinj' : InjOn l' s)
    (hO : ∀ q ∈ s, ∀ x ∈ C q, l q ^ 2 < ρ x) (hO' : ∀ q ∈ s, ∀ x ∈ C' q, l' q ^ 2 < ρ x)
    (hT₀ : T₀ ⊆ univ ×ˢ {0}) :
    IsMoved (thickenedOrientation o) {q | q.2 ^ 2 < ρ q.1} (T₀ ∪ ⋃ q ∈ s, C q ×ˢ {l q})
      (T₀ ∪ ⋃ q ∈ s, C' q ×ˢ {l' q}) := by
  classical
  have hσ : SigmaCompactSpace F := ⟨fun n : ℕ => {x | -(n : ℝ) ≤ ρ x}, fun n => hc _,
    eq_univ_of_forall fun x => mem_iUnion.2 ((exists_nat_ge (-ρ x)).imp fun n hn => by
      show -(n : ℝ) ≤ ρ x
      linarith)⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) F
  let J := {i : Fin nE // ∃ q ∈ s, f q = i}
  let K : J → Set F := fun i => G.strip i '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ G.disc (G.ends i false)
  have hv : ∀ (i : J) b, G.ends i b = G.ends i false := fun ⟨_, q, hq, he⟩ b => by
    subst he
    cases b
    exacts [rfl, (hf q hq).symm]
  have hK : ∀ i, IsCompact (K i) := fun i => by
    obtain ⟨g⟩ := G.disc_homeomorph (G.ends i false)
    have := g.symm.compactSpace
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (G.contMDiffOn_strip i).continuousOn).union (isCompact_iff_compactSpace.2 this)
  have hKd : Pairwise (Disjoint on K) := fun i j hij =>
    disjoint_of_loops (fun h => hij (Subtype.ext h)) (hv i) (hv j)
  obtain ⟨W, hW, hKW, hWd⟩ := exists_pairwise_disjoint_isOpen_of_isCompact hK hKd
  obtain ⟨h, hh, hKh⟩ : ∃ h > 0, ∀ i, ∀ x ∈ K i, h ^ 2 < ρ x := by
    obtain ⟨b, hb, hbK⟩ := (isCompact_iUnion hK).exists_forall_le' hρ.continuous.continuousOn
      (a := 0) (fun x hx => by
        obtain ⟨⟨_, q, hq, rfl⟩, hi⟩ := mem_iUnion.1 hx
        exact hpos q hq x hi)
    refine ⟨√(b / 2), by positivity, fun i x hx => ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    exact (half_lt_self hb).trans_le (hbK x (mem_iUnion.2 ⟨i, hx⟩))
  -- a neighbourhood and a thin annulus for each loop
  have hV : ∀ i : Fin nE, ∃ V R : Set F, ∀ hi : ∃ q ∈ s, f q = i,
      V ⊆ W ⟨i, hi⟩ ∩ {x | h ^ 2 < ρ x} ∧ IsHoleAnnulus G i R ∧ R ⊆ V ∧ IsOpen V ∧
      G.strip i '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ V ∧ G.disc (G.ends i false) ⊆ V ∧
      ∀ B ⊆ V, IsHoleAnnulus G i B → ∀ t, ∀ ε > 0, IsMoved (thickenedOrientation o)
        (V ×ˢ Ioo (t - ε) (t + ε)) (B ×ˢ {t}) (R ×ˢ {t}) := fun i => by
    by_cases hi : ∃ q ∈ s, f q = i
    · obtain ⟨V, hVU, hVo, hSV, hDV, hm⟩ := exists_opens_isMoved (hv ⟨i, hi⟩)
        ((hW ⟨i, hi⟩).inter (isOpen_lt continuous_const hρ.continuous))
        (fun x hx => ⟨hKW _ (.inl hx), hKh ⟨i, hi⟩ x (.inl hx)⟩)
        (fun x hx => ⟨hKW _ (.inr hx), hKh ⟨i, hi⟩ x (.inr hx)⟩)
      obtain ⟨q, hq, rfl⟩ := id hi
      obtain ⟨R, -, hRV, hR, -⟩ := (hC q hq).exists_thin (hv ⟨_, hi⟩) hVo hSV hDV
      exact ⟨V, R, fun _ => ⟨hVU, hR, hRV, hVo, hSV, hDV, fun B hBV hB => hm o hB hR hBV hRV⟩⟩
    · exact ⟨∅, ∅, fun h => absurd h hi⟩
  choose V R hV using hV
  have hV' : ∀ q ∈ s, IsOpen (V (f q)) ∧ (∀ x ∈ V (f q), h ^ 2 < ρ x) ∧
      G.strip (f q) '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ V (f q) ∧ G.disc (G.ends (f q) false) ⊆ V (f q) ∧
      ∀ B ⊆ V (f q), IsHoleAnnulus G (f q) B → ∀ t, ∀ ε > 0, IsMoved (thickenedOrientation o)
        (V (f q) ×ˢ Ioo (t - ε) (t + ε)) (B ×ˢ {t}) (R (f q) ×ˢ {t}) := fun q hq => by
    obtain ⟨h1, -, -, h2, h3, h4, h5⟩ := hV _ ⟨q, hq, rfl⟩
    exact ⟨h2, fun x hx => (h1 hx).2, h3, h4, h5⟩
  have hf' : ∀ q ∈ s, ∀ b, G.ends (f q) b = G.ends (f q) false := fun q hq => hv ⟨_, q, hq, rfl⟩
  obtain ⟨c, hc0, hch, h1⟩ := exists_isMoved_lower o hρ hc hf' hC hl hinj hO hT₀ hh hV'
  obtain ⟨c', hc0', hch', h2⟩ := exists_isMoved_lower o hρ hc hf' hC' hl' hinj' hO' hT₀ hh hV'
  -- the thin annuli round each hole
  have hset : ∀ (m : ι → ℝ), (⋃ q ∈ s, R (f q) ×ˢ {m q}) =
      ⋃ i : J, R i ×ˢ (((s.filter fun q => f q = i).image m : Finset ℝ) : Set ℝ) := fun m => by
    ext ⟨x, t⟩
    simp only [mem_iUnion, mem_prod, mem_singleton_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨q, hq, hx, rfl⟩
      exact ⟨⟨_, q, hq, rfl⟩, hx, q, ⟨hq, rfl⟩, rfl⟩
    · rintro ⟨i, hx, q, ⟨hq, he⟩, rfl⟩
      exact ⟨q, hq, he ▸ hx, rfl⟩
  have hcard : ∀ {m : ι → ℝ}, InjOn m s → ∀ {c : ℝ}, 0 < c → ∀ i : J,
      ((s.filter fun q => f q = i).image fun q => c * m q).card =
        (s.filter fun q => f q = i).card := fun hm c hc i =>
    Finset.card_image_of_injOn fun q hq q' hq' he => hm (Finset.mem_filter.1 hq).1
      (Finset.mem_filter.1 hq').1 (mul_left_cancel₀ hc.ne' he)
  rw [hset] at h1 h2
  refine (h1.trans (isMoved_levels _ hρ hc (fun i => (hV i.1 i.2).2.1.isCompact) (fun i j hij =>
    (hWd hij).mono (((hV i.1 i.2).2.2.1.trans (hV i.1 i.2).1).trans inter_subset_left)
      (((hV j.1 j.2).2.2.1.trans (hV j.1 j.2).1).trans inter_subset_left)) hh
    (fun i x hx => ((hV i.1 i.2).1 ((hV i.1 i.2).2.2.1 hx)).2) (fun i t ht => ?_) (fun i t ht => ?_)
    (fun i => (hcard hinj hc0 i).trans (hcard hinj' hc0' i).symm) hT₀)).trans h2.symm
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ht
    have hq := (Finset.mem_filter.1 hq).1
    exact ⟨mul_pos hc0 (hl q hq), hch q hq⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ht
    have hq := (Finset.mem_filter.1 hq).1
    exact ⟨mul_pos hc0' (hl' q hq), hch' q hq⟩

end Loops

end FurtherTheorems.GraphLikeBasis
