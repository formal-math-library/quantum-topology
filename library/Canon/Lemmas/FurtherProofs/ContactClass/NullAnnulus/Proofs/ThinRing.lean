/-
Thin rings about a closed curve in a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.GraphCut
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.RelatedBooks
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.InnerPage

/-!
# Thin rings in a page

Near its core the tube about a closed curve in a page meets the page in a ring.  When the curve
crosses one strip once, the rest of the page reaches the binding off the ring.  So the ring is an
inner page, and a common piece of the pages of two open books with the same tube.

## Main definitions

* `FurtherProofs.ContactClass.ringPart Λ I`: the ring of heights `I` in the tube `Λ`.
* `FurtherProofs.ContactClass.IsThinRing L ρ F i s₀ Λ r`: up to the distance `r` from its core the
  tube is embedded and meets the page and its strips in the expected way.

## Main results

* `FurtherProofs.ContactClass.IsThinRing.exists_reaching`: the rest of the page reaches the
  binding.
* `FurtherProofs.ContactClass.IsThinRing.isInnerPage`: rings are inner pages.
* `FurtherProofs.ContactClass.IsThinRing.isCommonPiece`: rings are common pieces.
-/

open Set Function Filter Topology FarFloer.Contact HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n d : ℕ}

/-- The ring of the heights `I` in the tube `Λ`. -/
def ringPart (Λ : ℝ × ℂ → M) (I : Set ℝ) : Set M :=
  (fun p : ℝ × ℝ => Λ (p.1, (p.2 : ℂ) * Complex.I)) '' (univ ×ˢ I)

/-- The tube `Λ` is *thin* up to the distance `r` from its core: it is embedded and misses the
binding, its real direction turns the pages, its imaginary direction is that of the first coordinate
of the strip `F i`, which it crosses at `s₀`, and it misses the middle halves of the other strips.
-/
structure IsThinRing (L : Knot.Link (𝓡 3) M n) (ρ : M → ℂ) (F : Fin d → ℝ × ℝ → M) (i : Fin d)
    (s₀ : ℝ) (Λ : ℝ × ℂ → M) (r : ℝ) : Prop where
  continuous : Continuous Λ
  periodic : ∀ β z, Λ (β + 2 * π, z) = Λ (β, z)
  pos : 0 < r
  lt_pi : r < π
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Λ {p | ‖p.2‖ ≤ r}
  eq_of_apply_eq : ∀ β β' z z', ‖z‖ ≤ r → ‖z'‖ ≤ r → Λ (β, z) = Λ (β', z') →
    z = z' ∧ ∃ k : ℤ, β - β' = k * (2 * π)
  notMem : ∀ β z, ‖z‖ ≤ r → Λ (β, z) ∉ ⋃ i, range (L i)
  angle : ∀ β z, ‖z‖ ≤ r → ρ (Λ (β, z)) = -Complex.exp (z.re * Complex.I)
  add_mem_Ioo : ∀ y : ℝ, |y| ≤ r → s₀ + y ∈ Ioo (0 : ℝ) 1
  strip : ∀ y : ℝ, |y| ≤ r → ∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4),
    Λ (β, (y : ℂ) * Complex.I) = F i (s₀ + y, 2 * β)
  eq_of_mem : ∀ y : ℝ, |y| ≤ r → ∀ β j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
    F j p = Λ (β, (y : ℂ) * Complex.I) → j = i ∧ p.1 = s₀ + y

variable {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {F : Fin d → ℝ × ℝ → M} {i : Fin d}
  {s₀ r a b : ℝ} {Λ : ℝ × ℂ → M} {I : Set ℝ}

/-- The norm of a height. -/
theorem norm_height (y : ℝ) : ‖(y : ℂ) * Complex.I‖ = |y| := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

namespace IsThinRing

variable (h : IsThinRing L ρ F i s₀ Λ r)

include h

/-- The page meets the tube in the ring. -/
theorem mem_openPage_iff {β : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) : Λ (β, z) ∈ openPage L ρ ↔ z.re = 0 := by
  have hp := Real.pi_pos
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans (hz.trans h.lt_pi.le))
  refine ⟨fun hx => ?_, fun h0 => ⟨?_, h.notMem β z hz⟩⟩
  · have h2 : -Complex.exp (z.re * Complex.I) = -1 := (h.angle β z hz).symm.trans hx.1
    have h3 := congrArg Complex.re (neg_injective h2)
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h3
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h3
  · rw [mem_ofPred_eq, h.angle β z hz, h0]
    simp

/-- The ring lies in the page. -/
theorem ringPart_subset (hI : I ⊆ Icc (-r) r) : ringPart Λ I ⊆ openPage L ρ := by
  rintro _ ⟨⟨β, y⟩, ⟨-, hy⟩, rfl⟩
  exact (h.mem_openPage_iff ((norm_height y).trans_le (abs_le.2 (hI hy)))).2 (by simp)

/-- Images of open sets near the core are open. -/
theorem isOpen_image {V : Set (ℝ × ℂ)} (hV : IsOpen V) (hVr : ∀ p ∈ V, ‖p.2‖ ≤ r) :
    IsOpen (Λ '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  rw [← h.isLocalDiffeomorphOn.isLocalHomeomorphOn.map_nhds_eq (hVr p hp)]
  exact image_mem_map (hV.mem_nhds hp)

/-- The angle along the core counts up to full turns. -/
theorem exists_eq_of_mem (β c : ℝ) (z : ℂ) : ∃ β' ∈ Ico c (c + 2 * π), Λ (β', z) = Λ (β, z) := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos β c
  refine ⟨_, hm, ?_⟩
  rw [zsmul_eq_mul]
  exact Periodic.int_mul (f := fun β => Λ (β, z)) (fun β => h.periodic β z) m β

/-- Closed parts of the tube are compact. -/
theorem isCompact_image {V : Set ℂ} (hV : IsCompact V) : IsCompact (Λ '' (univ ×ˢ V)) := by
  convert (isCompact_Icc (a := (0 : ℝ)) (b := 0 + 2 * π)).prod hV |>.image h.continuous using 1
  refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
  rintro _ ⟨⟨β, z⟩, ⟨-, hz⟩, rfl⟩
  obtain ⟨β', hβ', he⟩ := h.exists_eq_of_mem β 0 z
  exact ⟨(β', z), ⟨Ico_subset_Icc_self hβ', hz⟩, he⟩

/-- Closed rings are compact. -/
theorem isCompact_ringPart : IsCompact (ringPart Λ (Icc a b)) := by
  have h1 := h.isCompact_image ((isCompact_Icc (a := a) (b := b)).image
    (f := fun y : ℝ => (y : ℂ) * Complex.I) (by fun_prop))
  convert h1 using 1
  ext x
  constructor
  · rintro ⟨⟨β, y⟩, ⟨-, hy⟩, rfl⟩
    exact ⟨(β, (y : ℂ) * Complex.I), ⟨trivial, y, hy, rfl⟩, rfl⟩
  · rintro ⟨⟨β, _⟩, ⟨-, y, hy, rfl⟩, rfl⟩
    exact ⟨(β, y), ⟨trivial, hy⟩, rfl⟩

/-- The height in the ring is determined. -/
theorem mem_ringPart_iff (hI : I ⊆ Icc (-r) r) {β y : ℝ} (hy : |y| ≤ r) :
    Λ (β, (y : ℂ) * Complex.I) ∈ ringPart Λ I ↔ y ∈ I := by
  refine ⟨?_, fun hyI => ⟨(β, y), ⟨trivial, hyI⟩, rfl⟩⟩
  rintro ⟨⟨β', y'⟩, ⟨-, hy'⟩, he⟩
  have h1 := (h.eq_of_apply_eq β' β _ _ ((norm_height y').trans_le (abs_le.2 (hI hy')))
    ((norm_height y).trans_le hy) he).1
  have h2 : y' = y := by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h1
  exact h2 ▸ hy'

/-- The strip near the core in the coordinates of the tube. -/
theorem strip_eq {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (hpr : |p.1 - s₀| ≤ r) :
    Λ (p.2 / 2, ((p.1 - s₀ : ℝ) : ℂ) * Complex.I) = F i p := by
  rw [h.strip _ hpr _ ⟨by linarith [hp.1], by linarith [hp.2]⟩, add_sub_cancel,
    mul_div_cancel₀ _ two_ne_zero]

/-- The ring crosses the strip at the given heights. -/
theorem strip_mem_ringPart_iff (hI : I ⊆ Icc (-r) r) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) :
    F i p ∈ ringPart Λ I ↔ p.1 - s₀ ∈ I := by
  constructor
  · rintro ⟨⟨β, y⟩, ⟨-, hy⟩, he⟩
    rw [(h.eq_of_mem y (abs_le.2 (hI hy)) β i p hp he.symm).2, add_sub_cancel_left]
    exact hy
  · exact fun hy => ⟨(p.2 / 2, p.1 - s₀), ⟨trivial, hy⟩, h.strip_eq hp.2 (abs_le.2 (hI hy))⟩

variable {T : Knot.Tube L} {δ : ℝ}

/-- Points of the page beside the ring reach the binding along the ring and the strip. -/
theorem exists_reaching_beside (hF : IsStripSystem ρ T δ F) (ha : -r ≤ a) (hb : b ≤ r) {β y : ℝ}
    (hy : |y| ≤ r) (hyab : y ∉ Icc a b) :
    ∃ S ⊆ ((⋃ i, range (L i)) ∪ {q | ρ q = -1}) \ ringPart Λ (Icc a b), IsPreconnected S ∧
      Λ (β, (y : ℂ) * Complex.I) ∈ S ∧ (S ∩ ⋃ i, range (L i)).Nonempty := by
  have hI : Icc a b ⊆ Icc (-r) r := Icc_subset_Icc ha hb
  have hy0 := h.add_mem_Ioo y hy
  obtain ⟨J, hJ, hyJ, hJ1, hJab, s, hsJ, hs⟩ : ∃ J : Set ℝ, IsPreconnected J ∧ s₀ + y ∈ J ∧
      J ⊆ Icc 0 1 ∧ (∀ s ∈ J, s - s₀ ∉ Icc a b) ∧ ∃ s ∈ J, s = 0 ∨ s = 1 := by
    rcases not_and_or.1 hyab with h1 | h1 <;> rw [not_le] at h1
    · exact ⟨Icc 0 (s₀ + y), isPreconnected_Icc, ⟨hy0.1.le, le_rfl⟩, Icc_subset_Icc_right hy0.2.le,
        fun s hs hs' => by linarith [hs.2, hs'.1], 0, ⟨le_rfl, hy0.1.le⟩, Or.inl rfl⟩
    · exact ⟨Icc (s₀ + y) 1, isPreconnected_Icc, ⟨le_rfl, hy0.2.le⟩, Icc_subset_Icc_left hy0.1.le,
        fun s hs hs' => by linarith [hs.1, hs'.2], 1, ⟨hy0.2.le, le_rfl⟩, Or.inr rfl⟩
  have hbox : ∀ s ∈ J, (s, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨hJ1 hs, by norm_num⟩
  have hc : Continuous fun β : ℝ => Λ (β, (y : ℂ) * Complex.I) := h.continuous.comp (by fun_prop)
  refine ⟨range (fun β => Λ (β, (y : ℂ) * Complex.I)) ∪ (fun s => F i (s, 0)) '' J,
    union_subset ?_ ?_, ?_, Or.inl ⟨β, rfl⟩, F i (s, 0), Or.inr ⟨s, hsJ, rfl⟩,
    (strip_mem_binding_iff hF i (hbox s hsJ)).2 hs⟩
  · rintro _ ⟨β', rfl⟩
    exact ⟨Or.inr ((h.mem_openPage_iff ((norm_height y).trans_le hy)).2 (by simp)).1,
      fun h' => hyab ((h.mem_ringPart_iff hI hy).1 h')⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, fun h' => hJab s hs ((h.strip_mem_ringPart_iff hI ⟨hJ1 hs, by norm_num⟩).1 h')⟩
    by_cases h2 : s = 0 ∨ s = 1
    · exact Or.inl ((strip_mem_binding_iff hF i (hbox s hs)).2 h2)
    · rw [not_or] at h2
      exact Or.inr (hF.mem_page i (s, 0)
        ⟨⟨(hJ1 hs).1.lt_of_ne' h2.1, (hJ1 hs).2.lt_of_ne h2.2⟩, by norm_num⟩).1
  · refine (isPreconnected_range hc).union (F i (s₀ + y, 0)) ⟨0, ?_⟩ ⟨s₀ + y, hyJ, rfl⟩
      (hJ.image _ ((hF.continuousOn i).comp (by fun_prop) hbox))
    dsimp only
    rw [h.strip y hy 0 (by norm_num), mul_zero]

/-- **The rest of the page reaches the binding** off a closed ring. -/
theorem exists_reaching [T2Space M] (hF : IsStripSystem ρ T δ F)
    (hP : IsPathConnected (openPage L ρ)) (ha : -r < a) (hb : b < r) {x : M}
    (hx : x ∈ openPage L ρ \ ringPart Λ (Icc a b)) :
    ∃ S ⊆ ((⋃ i, range (L i)) ∪ {q | ρ q = -1}) \ ringPart Λ (Icc a b), IsPreconnected S ∧ x ∈ S ∧
      (S ∩ ⋃ i, range (L i)).Nonempty := by
  have hI : Icc a b ⊆ Icc (-r) r := Icc_subset_Icc ha.le hb.le
  have key : ∀ p ∈ openPage L ρ, p ∈ Λ '' (univ ×ˢ Metric.closedBall 0 r) →
      ∃ β y : ℝ, |y| ≤ r ∧ Λ (β, (y : ℂ) * Complex.I) = p := by
    rintro _ hp ⟨⟨β, z⟩, ⟨-, hz⟩, rfl⟩
    have hz' : ‖z‖ ≤ r := mem_closedBall_zero_iff.1 hz
    have h1 : z.re = 0 := (h.mem_openPage_iff hz').1 hp
    refine ⟨β, z.im, (Complex.abs_im_le_norm z).trans hz', congrArg (fun w => Λ (β, w)) ?_⟩
    exact Complex.ext (by simp [h1]) (by simp)
  set O := Λ '' {p | ‖p.2‖ < r} with hOdef
  have hO : IsOpen O := h.isOpen_image (isOpen_lt (by fun_prop) continuous_const) fun p hp => hp.le
  have hOr : O ⊆ Λ '' (univ ×ˢ Metric.closedBall 0 r) :=
    image_mono fun p hp => ⟨trivial, mem_closedBall_zero_iff.2 hp.le⟩
  by_cases hxO : x ∈ O
  · obtain ⟨β, y, hy, rfl⟩ := key x hx.1 (hOr hxO)
    exact h.exists_reaching_beside hF ha.le hb.le hy fun h' =>
      hx.2 ((h.mem_ringPart_iff hI hy).2 h')
  · obtain ⟨p, hp, hxp⟩ := exists_joinedIn_of_notMem hO.isClosed_compl
      (hP.joinedIn x hx.1 (Λ (0, 0)) ((h.mem_openPage_iff (by simpa using h.pos.le)).2 rfl)) hxO
      fun h' => h' ⟨(0, 0), by simpa using h.pos, rfl⟩
    rw [compl_compl] at hp
    have hpO := hxp.target_mem
    obtain ⟨β, y, hy, rfl⟩ := key p hpO.2
      (closure_minimal hOr (h.isCompact_image (isCompact_closedBall 0 r)).isClosed hp)
    obtain ⟨S, hS, hSc, hpS, hSB⟩ := h.exists_reaching_beside (β := β) hF ha.le hb.le hy fun h' =>
      hpO.1 ⟨(β, (y : ℂ) * Complex.I), (norm_height y).trans_lt
        (abs_lt.2 ⟨ha.trans_le h'.1, h'.2.trans_lt hb⟩), rfl⟩
    refine ⟨pathComponentIn (Oᶜ ∩ openPage L ρ) x ∪ S, union_subset (fun q hq => ?_) hS,
      (isPathConnected_pathComponentIn hxp.source_mem).isConnected.isPreconnected.union _ hxp hpS
        hSc,
      Or.inl (mem_pathComponentIn_self hxp.source_mem),
      hSB.mono (inter_subset_inter_left _ subset_union_right)⟩
    have hq' := pathComponentIn_subset hq
    refine ⟨Or.inr hq'.2.1, fun h' => hq'.1 ?_⟩
    obtain ⟨⟨β', y'⟩, ⟨-, h1⟩, rfl⟩ := h'
    exact ⟨(β', (y' : ℂ) * Complex.I), (norm_height y').trans_lt
      (abs_lt.2 ⟨ha.trans_le h1.1, h1.2.trans_lt hb⟩), rfl⟩

/-- The height is a smooth function near the core. -/
theorem exists_height : ∃ f : M → ℝ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (Λ '' {p | ‖p.2‖ < r}) ∧
    ∀ β z, ‖z‖ < r → f (Λ (β, z)) = z.im := by
  let f : M → ℝ := fun x => (invFunOn Λ {p | ‖p.2‖ < r} x).2.im
  have hf : ∀ p : ℝ × ℂ, ‖p.2‖ < r → f (Λ p) = p.2.im := fun p hp => by
    have hx : Λ p ∈ Λ '' {p | ‖p.2‖ < r} := ⟨p, hp, rfl⟩
    have h1 : ‖(invFunOn Λ {p | ‖p.2‖ < r} (Λ p)).2‖ < r := invFunOn_mem hx
    exact congrArg Complex.im (h.eq_of_apply_eq _ _ _ _ h1.le hp.le (invFunOn_eq hx)).1
  refine ⟨f, ?_, fun β z hz => hf (β, z) hz⟩
  rintro _ ⟨p, hp : ‖p.2‖ < r, rfl⟩
  have h1 := h.isLocalDiffeomorphOn ⟨p, hp.le⟩
  have h2 : h1.localInverse (Λ p) = p := h1.localInverse_left_inv h1.localInverse_mem_target
  have h3 : ∀ᶠ x in 𝓝 (Λ p), ‖(h1.localInverse x).2‖ < r :=
    h1.localInverse_contMDiffAt.continuousAt.snd.norm.eventually_lt_const
      (lt_of_eq_of_lt (congrArg (fun q : ℝ × ℂ => ‖q.2‖) h2) hp)
  have h4 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (h1.localInverse x).2.im) (Λ p) :=
    ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).contMDiff.contMDiffAt).comp _
      h1.localInverse_contMDiffAt
  refine (h4.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h3, h1.localInverse_eventuallyEq_right] with x hx hx'
  rw [← hf _ hx]
  exact congrArg f hx'.symm

/-- **Rings are inner pages.** -/
theorem isInnerPage [T2Space M] (hF : IsStripSystem ρ T δ F) (hP : IsPathConnected (openPage L ρ))
    (ha : -r < a) (hab : a < b) (hb : b < r) {c : ℝ} (hc : |c| < 1 / 4) {σ : ℝ → ℝ}
    (hσ : IsStripChange σ) (h0 : crossShift c (σ 0) = s₀ + a) (h1 : crossShift c (σ 1) = s₀ + b) :
    IsInnerPage L ρ (fun j => contactStrip c (F j)) (fun _ : Unit => i) (fun _ => σ)
      (ringPart Λ (Ioo a b)) := by
  have hI : Icc a b ⊆ Icc (-r) r := Icc_subset_Icc ha.le hb.le
  have hI' : Ioo a b ⊆ Icc (-r) r := Ioo_subset_Icc_self.trans hI
  have hmono := (crossShift_spec hc).1
  have h01 : σ 0 ∈ Icc (0 : ℝ) 1 ∧ σ 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨hσ.mapsTo (by simp), hσ.mapsTo (by simp)⟩
  have hcl : closure (ringPart Λ (Ioo a b)) = ringPart Λ (Icc a b) := by
    refine Subset.antisymm (closure_minimal (image_mono (prod_mono_right Ioo_subset_Icc_self))
      h.isCompact_ringPart.isClosed) ?_
    rintro _ ⟨⟨β, y⟩, ⟨-, hy⟩, rfl⟩
    refine map_mem_closure (f := fun y : ℝ => Λ (β, (y : ℂ) * Complex.I))
      (h.continuous.comp (by fun_prop)) (s := Ioo a b) ?_ fun y hy => ⟨(β, y), ⟨trivial, hy⟩, rfl⟩
    rwa [closure_Ioo hab.ne]
  refine ⟨⟨Λ '' {p | ‖p.2‖ < r ∧ p.2.im ∈ Ioo a b}, h.isOpen_image ?_ fun p hp => hp.1.le, ?_⟩,
    hcl.trans_subset (h.ringPart_subset hI), injective_of_subsingleton _, fun _ => hσ,
    fun _ p hp => ?_, fun _ p hp hx => ?_, fun j hj p hp hx => ?_, ?_, fun x hx => ?_⟩
  · exact (isOpen_lt (f := fun p : ℝ × ℂ => ‖p.2‖) (by fun_prop) continuous_const).inter
      (isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_snd))
  · ext x
    constructor
    · intro hx
      refine ⟨?_, h.ringPart_subset hI' hx⟩
      obtain ⟨⟨β, y⟩, ⟨-, hy⟩, rfl⟩ := hx
      exact ⟨(β, (y : ℂ) * Complex.I), ⟨(norm_height y).trans_lt
        (abs_lt.2 ⟨ha.trans hy.1, hy.2.trans hb⟩), by simpa using hy⟩, rfl⟩
    · rintro ⟨⟨⟨β, z⟩, ⟨hz, hy⟩, rfl⟩, hx⟩
      have h2 : z.re = 0 := (h.mem_openPage_iff (le_of_lt hz)).1 hx
      exact ⟨(β, z.im), ⟨trivial, hy⟩, congrArg (fun w => Λ (β, w))
        (Complex.ext (by simp [h2]) (by simp))⟩
  · refine (h.strip_mem_ringPart_iff hI' (contactStrip_coord_mem hc hp)).trans ?_
    rw [mem_Ioo, mem_Ioo, ← hmono.lt_iff_lt h01.1 hp.1, ← hmono.lt_iff_lt hp.1 h01.2, h0, h1,
      lt_sub_iff_add_lt', sub_lt_iff_lt_add']
  · have h2 := (h.strip_mem_ringPart_iff hI (contactStrip_coord_mem hc hp)).1 (hcl.le hx)
    rwa [mem_Icc, le_sub_iff_add_le', sub_le_iff_le_add', ← h0, ← h1, hmono.le_iff_le h01.1 hp.1,
      hmono.le_iff_le hp.1 h01.2] at h2
  · obtain ⟨⟨β, y⟩, ⟨-, hy⟩, he⟩ := hcl.le hx
    exact hj ⟨(), (h.eq_of_mem y (abs_le.2 (hI hy)) β j _ (contactStrip_coord_mem hc hp)
      he.symm).1.symm⟩
  · have hv := abs_lt.1 (abs_stripHeight_lt_half (hc.trans (by norm_num)))
    set v := stripHeight c
    have hβ : v / 2 ∈ Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩
    have h2 : ringPart Λ (Ioo a b) \ ⋃ _ : Unit, IsContactDiagram.arc (contactStrip c (F i)) =
        (fun p : ℝ × ℝ => Λ (p.1, (p.2 : ℂ) * Complex.I)) ''
          (Ioo (v / 2) (v / 2 + 2 * π) ×ˢ Ioo a b) := by
      rw [iUnion_const, arc_contactStrip hc]
      ext x
      constructor
      · rintro ⟨⟨⟨β, y⟩, ⟨-, hy⟩, rfl⟩, hx⟩
        obtain ⟨β', hβ', he⟩ := h.exists_eq_of_mem β (v / 2) ((y : ℂ) * Complex.I)
        refine ⟨(β', y), ⟨⟨hβ'.1.lt_of_ne fun h3 => hx ?_, hβ'.2⟩, hy⟩, he⟩
        have hy' := abs_le.2 (hI' hy)
        refine ⟨s₀ + y, Ioo_subset_Icc_self (h.add_mem_Ioo y hy'), ?_⟩
        dsimp only
        rw [← he, ← h3, h.strip y hy' _ hβ, mul_div_cancel₀ _ two_ne_zero]
      · rintro ⟨⟨β, y⟩, ⟨hβ', hy⟩, rfl⟩
        refine ⟨⟨(β, y), ⟨trivial, hy⟩, rfl⟩, ?_⟩
        rintro ⟨s, hs, he⟩
        have hy' := abs_le.2 (hI' hy)
        have h3 := (h.eq_of_mem y hy' β i (s, v) ⟨hs, by linarith, by linarith⟩ he).2
        have h4 := h.strip y hy' _ hβ
        rw [mul_div_cancel₀ _ two_ne_zero, ← h3] at h4
        obtain ⟨-, k, hk⟩ := h.eq_of_apply_eq _ _ _ _ ((norm_height y).trans_le hy')
          ((norm_height y).trans_le hy') (he.symm.trans h4.symm)
        have hp := Real.two_pi_pos
        have h5 : (0 : ℝ) < k := pos_of_mul_pos_left (by linarith [hβ'.1]) hp.le
        have h6 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith [hβ'.2]) hp.le
        norm_cast at h5 h6
        omega
    rw [h2]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      (h.continuous.comp (by fun_prop)).continuousOn
  · rw [hcl] at hx ⊢
    by_cases hxB : x ∈ ⋃ i, range (L i)
    · exact ⟨{x}, singleton_subset_iff.2 ⟨Or.inl hxB, hx.2⟩, isPreconnected_singleton, rfl, x, rfl,
        hxB⟩
    · exact h.exists_reaching hF hP ha hb ⟨⟨hx.1, hxB⟩, hx.2⟩

omit h in
/-- **Rings are common pieces** of the pages of two open books with the same tube. -/
theorem isCommonPiece [T2Space M] {n' d' : ℕ} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'}
    {ρ' : M → ℂ} {δ' : ℝ} {F' : Fin d' → ℝ × ℝ → M} {i' : Fin d'} {s₀' : ℝ}
    (h : IsThinRing L ρ F i s₀ Λ r) (h' : IsThinRing L' ρ' F' i' s₀' Λ r)
    (hF : IsStripSystem ρ T δ F) (hF' : IsStripSystem ρ' T' δ' F')
    (hP : IsPathConnected (openPage L ρ)) (hP' : IsPathConnected (openPage L' ρ'))
    (hρ : ∀ x ∉ ⋃ i, range (L i), MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ρ x) {s : ℝ} (hs : 0 < s)
    (hsr : s < r) : IsCommonPiece L ρ L' ρ' (ringPart Λ (Icc (-s) s)) := by
  have hI : Icc (-s) s ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) hsr.le
  have hO : IsOpen (Λ '' {p | ‖p.2‖ < r}) :=
    h.isOpen_image (isOpen_lt (by fun_prop) continuous_const) fun p hp => hp.le
  have hIO : ringPart Λ (Icc (-s) s) ⊆ Λ '' {p | ‖p.2‖ < r} := by
    rintro _ ⟨⟨β, y⟩, ⟨-, hy⟩, rfl⟩
    exact ⟨(β, (y : ℂ) * Complex.I), (norm_height y).trans_lt ((abs_le.2 hy).trans_lt hsr), rfl⟩
  obtain ⟨f, hf, hfΛ⟩ := h.exists_height
  have hm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => 2 - (f x / s) ^ 2) (Λ '' {p | ‖p.2‖ < r}) :=
    contMDiffOn_const.sub ((hf.div_const s).pow 2)
  refine ⟨h.isCompact_ringPart.isClosed, h.ringPart_subset hI, h'.ringPart_subset hI, ?_,
    ⟨_, _, hO, hIO, hm, ?_, ?_⟩,
    fun x hx => h.exists_reaching hF hP (by linarith) hsr hx,
    fun x hx => h'.exists_reaching hF' hP' (by linarith) hsr hx⟩
  · filter_upwards [hO.mem_nhdsSet.2 hIO]
    rintro _ ⟨⟨β, z⟩, hz, rfl⟩
    rw [h.angle β z (le_of_lt hz), h'.angle β z (le_of_lt hz)]
  · rintro _ ⟨⟨⟨β, z⟩, hz : ‖z‖ < r, rfl⟩, hx⟩
    have h2 : z = (z.im : ℂ) * Complex.I :=
      Complex.ext (by simp [(h.mem_openPage_iff hz.le).1 hx]) (by simp)
    have h3 : Λ (β, z) ∈ ringPart Λ (Icc (-s) s) ↔ z.im ∈ Icc (-s) s := by
      conv_lhs => rw [h2]
      exact h.mem_ringPart_iff hI ((Complex.abs_im_le_norm z).trans hz.le)
    rw [h3, hfΛ β z hz, mem_Icc, ← abs_le, le_sub_comm, show (2 : ℝ) - 1 = 1 by norm_num,
      sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hs, div_le_one hs]
  · rintro _ ⟨⟨β, y⟩, ⟨-, hy⟩, rfl⟩ h1
    have hyr : ‖(y : ℂ) * Complex.I‖ < r := (norm_height y).trans_lt ((abs_le.2 hy).trans_lt hsr)
    let γ : ℝ → M := fun t => Λ (β, (t : ℂ) * Complex.I)
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ y :=
      ((h.isLocalDiffeomorphOn ⟨_, hyr.le⟩).mdifferentiableAt (by simp)).comp y
        (f := fun t : ℝ => (β, (t : ℂ) * Complex.I))
        (by fun_prop : DifferentiableAt ℝ _ _).mdifferentiableAt
    have hev : ∀ᶠ t : ℝ in 𝓝 y, ‖(t : ℂ) * Complex.I‖ < r :=
      (by fun_prop : ContinuousAt (fun t : ℝ => ‖(t : ℂ) * Complex.I‖) y).eventually_lt_const hyr
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ y (1 : ℝ), ?_, fun h0 => ?_⟩
    · refine (mfderiv_comp_apply y (hρ _ (h.notMem β _ hyr.le)) hγ (1 : ℝ)).symm.trans ?_
      have he : ρ ∘ γ =ᶠ[𝓝 y] fun _ => -1 := by
        filter_upwards [hev] with t ht using ((h.mem_openPage_iff ht.le).2 (by simp)).1
      rw [he.mfderiv_eq, mfderiv_const]
      rfl
    · have h2 := (mfderiv_comp_apply y ((hm.contMDiffAt (hO.mem_nhds
        (hIO ⟨(β, y), ⟨trivial, hy⟩, rfl⟩))).mdifferentiableAt (by simp)) hγ (1 : ℝ)).trans h0
      have he : (fun x => 2 - (f x / s) ^ 2) ∘ γ =ᶠ[𝓝 y] fun t => 2 - (t / s) ^ 2 := by
        filter_upwards [hev] with t ht
        simp [γ, hfΛ β _ ht]
      rw [he.mfderiv_eq, mfderiv_eq_fderiv] at h2
      have h3 : deriv (fun t : ℝ => 2 - (t / s) ^ 2) y = 0 := h2
      have h4 : (2 : ℝ) - (y / s) ^ 2 = 1 := he.self_of_nhds.symm.trans h1
      have h5 : HasDerivAt (fun t : ℝ => 2 - (t / s) ^ 2) (-(2 * (y / s) * (1 / s))) y := by
        simpa using (((hasDerivAt_id y).div_const s).pow 2).const_sub 2
      rw [h5.deriv, neg_eq_zero, mul_eq_zero, mul_eq_zero] at h3
      rcases h3 with (h3 | h3) | h3
      · norm_num at h3
      · norm_num [h3] at h4
      · exact hs.ne' (by simpa using h3)

end IsThinRing

end FurtherProofs.ContactClass
