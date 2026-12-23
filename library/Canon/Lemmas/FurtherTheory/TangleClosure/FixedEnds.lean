/-
Isotopy extension for families of tangles whose ends are at rest after a change of the levels.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.MovingEnds
import Canon.Lemmas.IsotopyExtension.ClosedCurves

/-!
# Families of tangles with fixed ends

A smooth family of balanced tangles, followed by level preserving diffeomorphisms of the cylinder
that bring the ends to rest, is an ambient isotopy relative to the boundary.

## Main results

* `FurtherTheory.TangleClosure.isotopicRelBoundary_of_isAmbientIsotopyRel`: ambient isotopies
  relative to the cylinder are isotopies relative to the boundary.
* `FurtherTheory.TangleClosure.exists_isotopy_of_levelled`: the ambient isotopy.
-/

open Set Metric Topology Filter Function
open scoped ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot IsotopyExtension FloerLinks.GrigsbyNi

variable {n c : ℕ}

/-- An ambient isotopy relative to the cylinder that carries the points of a tangle to those of
another is an isotopy relative to the boundary. -/
theorem isotopicRelBoundary_of_isAmbientIsotopyRel {T T' : BalancedTangle n c}
    {H : ℝ → ℂ × ℝ → ℂ × ℝ} (hH : IsAmbientIsotopyRel cylinder H)
    (h : H 1 '' T.carrier = T'.carrier) : T.IsotopicRelBoundary T' := by
  refine ⟨fun q => H q.2 q.1, (hH.1.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn,
    fun u _ => ?_, fun x _ => hH.2.1 x,
    fun u _ x hx => (hH.2.2 u).2.1 x (by rwa [frontier_cylinder]), h⟩
  obtain ⟨⟨K, hK, hl, hr⟩, -, hB, hC⟩ := hH.2.2 u
  refine ⟨(contDiff_stage hH u).contDiffOn, hB, K, hK.contDiffOn, fun x hx => ?_,
    fun x _ => hl x, fun x _ => hr x⟩
  by_contra hc
  have := hC hc
  rw [hr x] at this
  exact this hx

/-- The curves of a tangle: its arcs and its circles. -/
def curve (T : BalancedTangle n c) : Fin n ⊕ Fin c → ℝ → ℂ × ℝ :=
  Sum.elim T.arc T.circle

/-- The parameters of the curves of a tangle. -/
def curveDomain (n c : ℕ) : Fin n ⊕ Fin c → Set ℝ :=
  Sum.elim (fun _ => Icc 0 1) fun _ => univ

/-- The points of a tangle are those of its curves. -/
theorem carrier_eq_iUnion_curve (T : BalancedTangle n c) :
    T.carrier = ⋃ i, curve T i '' curveDomain n c i := by
  simp [BalancedTangle.carrier, curve, curveDomain, iUnion_sum]

/-- The points of a curve of a tangle are compact. -/
theorem isCompact_curve (T : BalancedTangle n c) (i : Fin n ⊕ Fin c) :
    IsCompact (curve T i '' curveDomain n c i) := by
  rcases i with i | j
  · exact isCompact_Icc.image (T.arc_contDiff i).continuous
  · simp only [curve, curveDomain, Sum.elim_inr, image_univ]
    exact (T.circle_periodic j).compact_of_continuous one_ne_zero (T.circle_contDiff j).continuous

/-- Near a point of a tangle only nearby parameters of the same curve occur; on a circle up to
whole numbers. -/
theorem exists_nhds_curve (T : BalancedTangle n c) (i : Fin n ⊕ Fin c) {t₁ : ℝ}
    (ht₁ : t₁ ∈ curveDomain n c i) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (curve T i t₁), ∀ j, ∀ t ∈ curveDomain n c j, curve T j t ∈ U →
      j = i ∧ ∃ k : ℤ, |t - k - t₁| < ε ∧ (k ≠ 0 → i.isRight) := by
  rcases i with i | i
  · obtain ⟨U, hU, h⟩ := exists_separating_nhds (fun i => (T.arc_contDiff i).continuous)
      (T.arc_injective) i ht₁ hε
    have hC : IsClosed (⋃ j, range (T.circle j)) := isClosed_iUnion_of_finite fun j =>
      ((T.circle_periodic j).compact_of_continuous one_ne_zero
        (T.circle_contDiff j).continuous).isClosed
    refine ⟨U ∩ (⋃ j, range (T.circle j))ᶜ, inter_mem hU (hC.isOpen_compl.mem_nhds ?_), ?_⟩
    · simp only [mem_compl_iff, mem_iUnion, mem_range, not_exists]
      exact fun j t ht => T.arc_ne_circle i j t₁ ht₁ t ht.symm
    · rintro (j | j) t ht ⟨hU', hc⟩
      · obtain ⟨rfl, hlt⟩ := h j t ht hU'
        exact ⟨rfl, 0, by simpa using hlt, fun h => absurd rfl h⟩
      · exact absurd (mem_iUnion_of_mem j (mem_range_self t)) hc
  · obtain ⟨U, hU, h⟩ := exists_nhds_forall_eq_add_period one_pos
      (fun j => (T.circle_contDiff j).continuous) T.circle_periodic (fun j j' s t he => by
        have hs := T.circle_periodic j
        have ht := T.circle_periodic j'
        have h1 : T.circle j (Int.fract s) = T.circle j s := by
          rw [← Int.self_sub_floor, ← mul_one (⌊s⌋ : ℝ), hs.sub_int_mul_eq]
        have h2 : T.circle j' (Int.fract t) = T.circle j' t := by
          rw [← Int.self_sub_floor, ← mul_one (⌊t⌋ : ℝ), ht.sub_int_mul_eq]
        obtain ⟨hj, hf⟩ := T.circle_injective j j' _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ _
          ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ (h1.trans (he.trans h2.symm))
        refine ⟨hj, ⌊s⌋ - ⌊t⌋, ?_⟩
        rw [Int.fract, Int.fract] at hf
        push_cast
        linarith) i t₁ hε
    have hC : IsClosed (⋃ j, T.arc j '' Icc (0 : ℝ) 1) := isClosed_iUnion_of_finite fun j =>
      (isCompact_Icc.image (T.arc_contDiff j).continuous).isClosed
    refine ⟨U ∩ (⋃ j, T.arc j '' Icc (0 : ℝ) 1)ᶜ, inter_mem hU (hC.isOpen_compl.mem_nhds ?_), ?_⟩
    · simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
      exact fun j t ht => T.arc_ne_circle j i t ht t₁
    · rintro (j | j) t ht ⟨hU', hc⟩
      · exact absurd (mem_iUnion_of_mem j (mem_image_of_mem _ ht)) hc
      · obtain ⟨rfl, k, hk⟩ := h j t hU'
        exact ⟨rfl, k, by simpa using hk, fun _ => rfl⟩

/-- **Tangles in motion whose ends are brought to rest.**  Let `E` be a smooth family of balanced
tangles and `Λ` a smooth family of level preserving diffeomorphisms that keep the open cylinder.  If
the ends of the tangles `Λ s (E s)` do not move, then an ambient isotopy relative to the cylinder
carries the first tangle to the last with its parameters. -/
theorem exists_isotopy_of_levelled (E : ℝ → BalancedTangle n c)
    (hE : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => curve (E p.1) i p.2)
    {Λ Λ' : ℝ → ℂ × ℝ → ℂ × ℝ} (hΛ : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => Λ p.1 p.2)
    (hΛ' : ∀ s, ContDiff ℝ ∞ (Λ' s)) (hl : ∀ s, LeftInverse (Λ' s) (Λ s))
    (hlev : ∀ s x, (Λ s x).2 = x.2)
    (hball : ∀ s x, ‖(Λ s x).1‖ < 1 ↔ ‖x.1‖ < 1)
    (hend : ∀ i, ∀ t, t = 0 ∨ t = 1 → ∀ s s', Λ s ((E s).arc i t) = Λ s' ((E s').arc i t)) :
    ∃ H : ℝ → ℂ × ℝ → ℂ × ℝ, IsAmbientIsotopyRel cylinder H ∧
      ∀ i, ∀ t ∈ curveDomain n c i, H 1 (Λ 0 (curve (E 0) i t)) = Λ 1 (curve (E 1) i t) := by
  have hΛs : ∀ s, ContDiff ℝ ∞ (Λ s) := fun s => hΛ.comp (contDiff_const.prodMk contDiff_id)
  have hcs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Λ p.1 (curve (E p.1) i p.2) := fun i =>
    hΛ.comp (contDiff_fst.prodMk (hE i))
  have hcurve : ∀ s i, ContDiff ℝ ∞ (curve (E s) i) := fun s i =>
    (hE i).comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ s i t, deriv (fun t => Λ s (curve (E s) i t)) t =
      fderiv ℝ (Λ s) (curve (E s) i t) (deriv (curve (E s) i) t) := fun s i t =>
    (((hΛs s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hcurve s i).differentiable (by simp) t).hasDerivAt).deriv
  have hd0 : ∀ s i t, deriv (curve (E s) i) t ≠ 0 → deriv (fun t => Λ s (curve (E s) i t)) t ≠ 0 :=
    fun s i t hne h0 => hne (injective_fderiv_of_leftInverse (hΛs s) (hΛ' s) (hl s) _
      ((hd s i t).symm.trans h0 |>.trans (map_zero _).symm))
  have hopen : ∀ s x, x ∈ openCylinder → Λ s x ∉ frontier cylinder := fun s x hx h => by
    rw [frontier_cylinder] at h
    refine h.2 ⟨mem_ball_zero_iff.2 ((hball s x).2 (mem_ball_zero_iff.1 hx.1)), ?_⟩
    rw [hlev]
    exact hx.2
  refine exists_isAmbientIsotopyRel_of_family isClosed_cylinder (curveDomain n c)
    (fun i s t => Λ s (curve (E s) i t)) hcs (fun s => isCompact_iUnion fun i => ?_)
    (fun s i t₁ ht₁ ε hε => ?_) fun s i t₁ ht₁ => ?_
  · rw [← image_image (g := Λ s)]
    exact (isCompact_curve (E s) i).image (hΛs s).continuous
  · obtain ⟨U, hU, h⟩ := exists_nhds_curve (E s) i ht₁ hε
    refine ⟨Λ' s ⁻¹' U, (hΛ' s).continuous.continuousAt.preimage_mem_nhds (by rwa [hl s]),
      fun j t ht htU => ?_⟩
    rw [mem_preimage, hl s] at htU
    obtain ⟨rfl, k, hk, hk0⟩ := h j t ht htU
    refine ⟨t - k, hk, fun s' => ?_⟩
    rcases eq_or_ne k 0 with rfl | hne
    · simp
    rcases j with j | j
    · exact absurd (hk0 hne) (by simp)
    · congr 1
      simpa [curve] using ((E s').circle_periodic j).sub_int_mul_eq (x := t) k |>.symm
  · rcases i with i | j
    · by_cases he : t₁ = 0 ∨ t₁ = 1
      · have hmem : (E s).arc i t₁ ∈ endDiscs := by
          rcases he with rfl | rfl
          exacts [(E s).arc_zero_mem i, (E s).arc_one_mem i]
        have hn := (hball s _).2 (mem_ball_zero_iff.1 hmem.1)
        refine Or.inr ⟨ContinuousLinearMap.snd ℝ ℂ ℝ, ?_, ?_, fun s' => hend i t₁ he s' s⟩
        · show (deriv (fun t => Λ s ((E s).arc i t)) t₁).2 ≠ 0
          rw [deriv_snd_comp_level (hΛs s) (hlev s) ((E s).arc_contDiff i)]
          rcases he with rfl | rfl
          exacts [(E s).arc_zero_transverse i, (E s).arc_one_transverse i]
        · have h2 : (Λ s ((E s).arc i t₁)).2 = 0 ∨ (Λ s ((E s).arc i t₁)).2 = 1 := by
            rw [hlev]
            exact hmem.2
          show ∀ᶠ x in 𝓝 (Λ s ((E s).arc i t₁)), x ∈ frontier cylinder →
            x.2 = (Λ s ((E s).arc i t₁)).2
          have h3 : ∀ᶠ x in 𝓝 (Λ s ((E s).arc i t₁)), |x.2 - (Λ s ((E s).arc i t₁)).2| < 1 :=
            (continuous_snd.sub continuous_const).abs.continuousAt.eventually
              (eventually_lt_nhds (by simp))
          filter_upwards [continuous_fst.norm.continuousAt.eventually (eventually_lt_nhds hn), h3]
            with x hx hx' hxf
          rw [frontier_cylinder] at hxf
          by_contra hne
          have hx0 : x.2 ≠ 0 ∧ x.2 ≠ 1 := by
            rw [abs_lt] at hx'
            have h4 := hxf.1.2
            rcases h2 with h | h <;> rw [h] at hne hx'
            · exact ⟨hne, by linarith [hx'.2]⟩
            · exact ⟨fun h0 => by rw [h0] at hx'; linarith [hx'.1], hne⟩
          exact hxf.2 ⟨mem_ball_zero_iff.2 hx, lt_of_le_of_ne hxf.1.2.1 hx0.1.symm,
            lt_of_le_of_ne hxf.1.2.2 hx0.2⟩
      · rw [not_or] at he
        exact Or.inl ⟨hd0 s _ _ ((E s).arc_deriv_ne_zero i t₁ ht₁), hopen s _
          ((E s).arc_mem_openCylinder i t₁ ⟨lt_of_le_of_ne ht₁.1 (Ne.symm he.1),
            lt_of_le_of_ne ht₁.2 he.2⟩)⟩
    · exact Or.inl ⟨hd0 s _ _ ((E s).circle_deriv_ne_zero j t₁),
        hopen s _ ((E s).circle_mem_openCylinder j t₁)⟩

end TangleClosure

end FurtherTheory
