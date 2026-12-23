/-
The standard links of rectangles as standard tangles of connectors.
-/
import Canon.Lemmas.Links2.Proofs.StandardTangle.Crossing
import Canon.Lemmas.Links2.Proofs.StandardTangle.Flat
import Canon.Lemmas.Links2.Proofs.StandardTangle.Width
import Canon.Lemmas.Skein.RelKauffman.Base
import Canon.Lemmas.Skein.RelKauffman.StackBand
import Canon.Published2.DescendingTangle

/-!
# The standard links of rectangles are standard tangles

For a matching of framed points on the side of the cylinder the proofs use a link of rectangles, one
for each pair.  The rectangles lie in slabs one above the other, in the order of the smaller points,
and the bands may make any numbers of full turns.  For one choice of these numbers this is, up to
isotopy, the official standard tangle for a numbering of the points that begins with the smaller
points of the pairs, from the last one to the first one.  An isotopy is needed, as the middle parts
of the rectangles stand upright on the axis of the cylinder, so that the strands have no proper
diagram.

## Main results

* `Published2.Links.StandardTangle.exists_strictAnti`: the numbering.
* `Published2.Links.StandardTangle.exists_isStandard`: the isotopy.
* `Published2.Links.StandardTangle.exists_isStandard_smul`: the other numbers of full turns.
-/

open Set Skein Skein.RelKauffmanCylinder
open scoped Manifold ContDiff Topology

namespace Published2.Links.StandardTangle

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} (m : Matching n)

/-- The rectangles of a relative link may be numbered in any order. -/
theorem isRelLinkParam_comp {N : Set E3} {k l : ℕ} {ξ : Fin k → ℝ → E3} {b : Fin l → ℝ × ℝ → E3}
    {a : Fin n → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a) (e : Fin n ≃ Fin n) :
    IsRelLinkParam 𝓘(ℝ, E3) N ξ b fun j => a (e j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, fun j => h3 _, fun j => h4 _, fun j j' p hp p' hp' h => ?_,
    fun i j => h6 i _, fun j => h7 _, fun j => h8 _, fun i => ?_⟩
  · exact (h5 _ _ p hp p' hp' h).imp (fun h => e.injective h) id
  · obtain ⟨j, hj⟩ := h9 i
    exact ⟨e.symm j, by simpa using hj⟩

/-- The framed points of a relative link may be numbered in any order. -/
theorem isRelLinkParam_comp_points {N : Set E3} {k k' l : ℕ} {ξ : Fin k → ℝ → E3}
    {b : Fin l → ℝ × ℝ → E3} {a : Fin n → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a)
    (e : Fin k' ≃ Fin k) : IsRelLinkParam 𝓘(ℝ, E3) N (fun i => ξ (e i)) b a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    fun j => by simpa only [e.surjective.exists] using h8 j, fun i => h9 (e i)⟩

/-- Numbering the rectangles in another order does not change their union. -/
theorem arcSet_comp (a : Fin n → ℝ × ℝ → E3) (e : Fin n ≃ Fin n) :
    arcSet (fun j => a (e j)) = arcSet a := by
  ext x
  exact ⟨fun ⟨j, h⟩ => ⟨e j, h⟩, fun ⟨j, h⟩ => ⟨e.symm j, by simpa using h⟩⟩

/-- The points have a numbering that begins with the smaller points of the pairs of a matching, from
the last one to the first one. -/
theorem exists_strictAnti (m : Matching n) : ∃ σ : Equiv.Perm (Fin (2 * n)),
    (StrictAnti fun j : Fin n => σ (j.castLE (by omega))) ∧
      ∀ j : Fin n, σ (j.castLE (by omega)) < m.1 (σ (j.castLE (by omega))) := by
  obtain ⟨e, he, hlt, -⟩ := exists_pairs m
  have hc : (Finset.univ.image e).card = n := by
    rw [Finset.card_image_of_injective _ he, Finset.card_fin]
  have hb : StrictAnti fun j : Fin n => (Finset.univ.image e).orderEmbOfFin hc j.rev :=
    fun j j' h => (OrderEmbedding.strictMono _) (Fin.rev_lt_rev.2 h)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _
    (Fin.strictMono_castLE (by omega : n ≤ 2 * n)).injective hb.injective
  refine ⟨σ, fun j j' h => by simpa only [hσ] using hb h, fun j => ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((Finset.univ.image e).orderEmbOfFin_mem hc j.rev)
  rw [hσ, ← hi]
  exact hlt i

/-- Seen from above, the standard rectangles with the flat twist angles are injective after a small
push, when they have been made narrow away from their ends. -/
theorem eventually_exists_isTaper (hθ : IsStdAngles θ w) (j : Fin n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ c v, IsTaper c v ∧ InjOn (fun p =>
      (pushMap θ m ε (modelArcs θ w m (fun g => canonTwist (θ g) (θ (m.1 g)) (-1)) j
        (p.1, v p.1 * p.2)) 0,
      pushMap θ m ε (modelArcs θ w m (fun g => canonTwist (θ g) (θ (m.1 g)) (-1)) j
        (p.1, v p.1 * p.2)) 1)) (Icc 0 1 ×ˢ Icc (-1) 1) := by
  have hγ (g : Fin (2 * n)) (_ : g < m.1 g) := isTwistAngle_canonTwist (θ g) (θ (m.1 g)) (-1)
  have hg := pairLo_lt m j
  filter_upwards [eventually_isRelLinkParam m hθ hγ, eventually_strictMono m hθ hg
    (canonTwist (θ (pairLo m j)) (θ (m.1 (pairLo m j))) (-1)), eventually_exists_injOn m hθ hg]
    with ε h2 h3 h5
  set A : ℝ × ℝ → E3 := fun p =>
    pushMap θ m ε (modelArcs θ w m (fun g => canonTwist (θ g) (θ (m.1 g)) (-1)) j p) with hA
  have hsm : Continuous A := ((contDiff_pushMap_right θ m ε).comp
    (contDiff_modelArcs_of_lt θ w m (fun g hg => (hγ g hg).1) j)).continuous
  have hsmi (i : Fin 3) : Continuous fun p => A p i :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp hsm
  -- near its ends the rectangle is horizontal
  have hhalf {p : ℝ × ℝ} (hp : p.1 < 1 / 8 ∨ 7 / 8 < p.1) : A p 2 = 1 / 2 := by
    rw [hA, pushMap_apply_two, modelArcs_apply_two]
    rcases hp with hp | hp
    · exact canonHeight_of_le _ _ (by linarith)
    · exact canonHeight_of_ge _ _ (by linarith)
  have hnear {p p' : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h : p.1 < 1 / 8 ∨ 7 / 8 < p.1)
      (h' : p'.1 < 1 / 8 ∨ 7 / 8 < p'.1) (e : (A p 0, A p 1) = (A p' 0, A p' 1)) : p = p' := by
    refine (h2.2.2.2.2.1 j j p hp p' hp' (?_ : A p = A p')).2
    obtain ⟨e0, e1⟩ := Prod.mk.injEq .. ▸ e
    ext i
    fin_cases i
    exacts [e0, e1, (hhalf h).trans (hhalf h').symm]
  refine exists_isTaper (F := fun p => (A p 0, A p 1))
    ((hsmi 0).prodMk (hsmi 1)).continuousOn rfl ?_ ?_
  · -- an end of the rectangle lies on the boundary of the cylinder, and nothing else does
    have hend {p p' : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h : p.1 = 0 ∨ p.1 = 1)
        (e : (A p 0, A p 1) = (A p' 0, A p' 1)) : p = p' := by
      have h8 {x : ℝ} (h : x = 0 ∨ x = 1) : x < 1 / 8 ∨ 7 / 8 < x :=
        h.imp (fun h => by rw [h]; norm_num) fun h => by rw [h]; norm_num
      obtain ⟨e0, e1⟩ := Prod.mk.injEq .. ▸ e
      have h6 := ((StackBand.mem_regionBoundary_cyl_iff _).1
        ((h2.2.2.2.2.2.2.1 j p hp).2.2 h)).2.resolve_right (by
          change ¬ (A p 2 = 0 ∨ A p 2 = 1)
          rw [hhalf (h8 h)]
          norm_num)
      have h7 : A p' 0 ^ 2 + A p' 1 ^ 2 = 1 := by rwa [← e0, ← e1]
      have h9 := h2.2.2.2.2.2.2.1 j p' hp'
      exact hnear hp hp' (h8 h)
        (h8 (h9.2.1 ((StackBand.mem_regionBoundary_cyl_iff _).2 ⟨h9.1, .inl h7⟩))) e
    rintro p ⟨hp, h⟩ p' ⟨hp', h'⟩ e
    rcases h with h | h
    · rcases h' with h' | h'
      · have hp0 {p : ℝ × ℝ} (h : p.2 = 0) : A p =
            canonBand (θ (pairLo m j)) (θ (m.1 (pairLo m j))) w n (pairLo m j)
              (canonTwist (θ (pairLo m j)) (θ (m.1 (pairLo m j))) (-1))
              (-(3 / 8) + 7 / 4 * p.1, 0) +
            ε • push θ m (canonHeight n (pairLo m j) (-(3 / 8) + 7 / 4 * p.1)) := by
          rw [hA]
          beta_reduce
          rw [pushMap, modelArcs_apply_two, modelArcs, h]
        obtain ⟨e0, e1⟩ := Prod.mk.injEq .. ▸ e
        rw [hp0 h, hp0 h'] at e0 e1
        have := h3.injective (a₁ := -(3 / 8) + 7 / 4 * p.1) (a₂ := -(3 / 8) + 7 / 4 * p'.1)
          (by simp only [along, e0, e1])
        exact Prod.ext (by linarith) (h.trans h'.symm)
      · exact (hend hp' hp h' e.symm).symm
    · exact hend hp hp' h e
  · rintro q ⟨hq, h⟩
    by_cases h8 : q.1 < 1 / 8 ∨ 7 / 8 < q.1
    · refine ⟨(Icc 0 1 ×ˢ Icc (-1) 1) ∩ {p | p.1 < 1 / 8 ∨ 7 / 8 < p.1},
        inter_mem_nhdsWithin _ (IsOpen.mem_nhds ?_ h8),
        fun p hp p' hp' e => hnear hp.1 hp'.1 hp.2 hp'.2 e⟩
      exact (isOpen_lt continuous_fst continuous_const).union
        (isOpen_lt continuous_const continuous_fst)
    · have h0 : q.2 = 0 := h.resolve_right fun h => h8 (h.imp (fun h => by rw [h]; norm_num)
        fun h => by rw [h]; norm_num)
      obtain ⟨u, hu, hui⟩ := h5 (-(3 / 8) + 7 / 4 * q.1)
        ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have hc : Continuous fun p : ℝ × ℝ => (-(3 / 8) + 7 / 4 * p.1, p.2) := by fun_prop
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds (h0 ▸ hu)),
        fun p hp p' hp' e => ?_⟩
      obtain ⟨e0, e1⟩ := Prod.mk.injEq .. ▸ hui hp hp' e
      exact Prod.ext (by linarith) e1

/-- The link of rectangles of the proofs for a matching, with the flat twist angles, is isotopic to
an official standard tangle of the matching.  Its strands run from the smaller points of the pairs,
from the last one to the first one, to the larger ones. -/
theorem exists_isStandard (hθ : IsStdAngles θ w) {σ : Equiv.Perm (Fin (2 * n))}
    (hσ : StrictAnti fun j : Fin n => σ (j.castLE (by omega)))
    (hlo : ∀ j : Fin n, σ (j.castLE (by omega)) < m.1 (σ (j.castLE (by omega)))) :
    ∃ L : Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w),
      Directed.RelIsotopic 𝓘(ℝ, E3) cyl (stdPts θ w)
        (modelLink hθ m (isTwistAngle_canonTwists θ m fun _ => -1)) L ∧
      Published2.DescendingTangle.IsStandard (fun i => stdPts θ w (σ i))
        (fun i => σ.symm (m.1 (σ i))) L.1 := by
  obtain ⟨β, hβσ⟩ : ∃ β : Fin n → Fin (2 * n), ∀ j, σ (j.castLE (by omega)) = β j :=
    ⟨_, fun _ => rfl⟩
  have hβ : StrictAnti β := by simpa only [hβσ] using hσ
  simp only [hβσ] at hlo
  have hn : n ≤ 2 * n := by omega
  have hm (i : Fin (2 * n)) : m.1 (m.1 i) = i := by
    simpa using congrArg (fun e : Equiv.Perm (Fin (2 * n)) => e i) m.2.1
  -- the larger points of the pairs come after all the smaller ones
  have hup (j : Fin n) : Fin.castLE hn j < σ.symm (m.1 (σ (Fin.castLE hn j))) := by
    rw [hβσ]
    by_contra h
    have hk : (σ.symm (m.1 (β j))).1 < n :=
      lt_of_le_of_lt (Fin.le_def.1 (not_lt.1 h)) j.2
    have h1 : β ⟨_, hk⟩ = m.1 (β j) :=
      (hβσ ⟨_, hk⟩).symm.trans (σ.apply_symm_apply (m.1 (β j)))
    have h2 := hlo ⟨_, hk⟩
    rw [h1, hm] at h2
    exact lt_asymm h2 (hlo j)
  have hγ := isTwistAngle_canonTwists θ m fun _ => -1
  set γ : Fin (2 * n) → ℝ → ℝ := fun g => canonTwist (θ g) (θ (m.1 g)) (-1) with hγd
  choose f hf using fun j => (Classical.choose_spec (exists_pairs m)).2.2 _ (hlo j)
  have hfi : Function.Injective f := fun j j' h =>
    hβ.injective ((hf j).symm.trans ((congrArg _ h).trans (hf j')))
  let e : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
  have he (j : Fin n) : pairLo m (e j) = β j := hf j
  obtain ⟨ε, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((eventually_relBandIsotopic m hθ hγ).and
    (eventually_isRelLinkParam m hθ hγ)).and (Filter.eventually_all.2 fun j : Fin n =>
      eventually_exists_isTaper m hθ j)).and
    (Filter.eventually_all.2 fun q : {q : Fin n × Fin n // q.1 < q.2} =>
      eventually_height_lt m hθ (hlo q.1.1) (hlo q.1.2) (hβ q.2) (γ (β q.1.1))
        (γ (β q.1.2))) |>.exists
  choose c v hv hinj using h3
  have h5 := h2.narrow one_pos le_rfl (fun j => (hv j).contDiff) (fun j => (hv j).width_pos)
    (fun j => (hv j).width_le_one) fun j => ⟨(hv j).width_zero, (hv j).width_one⟩
  have h6 := h2.relBandIsotopic_narrow one_pos le_rfl (fun j => (hv j).contDiff)
    (fun j => (hv j).width_pos) (fun j => (hv j).width_le_one)
    fun j => ⟨(hv j).width_zero, (hv j).width_one⟩
  have hb (b : Fin 0 → ℝ × ℝ → E3) (a : Fin n → ℝ × ℝ → E3) : bandSet b ∪ arcSet a = arcSet a :=
    union_eq_right.2 fun x ⟨i, _⟩ => i.elim0
  rw [hb, hb] at h6
  rw [Subsingleton.elim (thinBand 1 _) fun i : Fin 0 => i.elim0] at h5
  have hL : arcSet (fun j p => pushMap θ m ε (modelArcs θ w m γ j p)) =
      pushMap θ m ε '' arcSet (modelArcs θ w m γ) := arcSet_map _ _
  rw [← hL] at h1
  set A : Fin n → ℝ × ℝ → E3 := KRel.narrowArc v fun j p =>
    pushMap θ m ε (modelArcs θ w m γ j p) with hAd
  have hA (j : Fin n) (s : ℝ) : A (e j) (s, 0) =
      canonBand (θ (β j)) (θ (m.1 (β j))) w n (β j) (γ (β j)) (-(3 / 8) + 7 / 4 * s, 0) +
        ε • push θ m (canonHeight n (β j) (-(3 / 8) + 7 / 4 * s)) := by
    rw [hAd, KRel.narrowArc_apply, mul_zero, pushMap, modelArcs_apply_two, modelArcs, he]
  let L₁ : Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w) := ⟨_, isRelLink_arcSet h2⟩
  let L : Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w) := ⟨arcSet A, isRelLink_arcSet h5⟩
  have hp := isRelLinkParam_comp_points (isRelLinkParam_comp h5 e) σ
  refine ⟨L, .trans _ L₁ _ (.rel _ L₁ h1) (.rel L₁ L h6),
    fun i => ⟨by simp [hm], fun h => m.2.2 (σ i) ((Equiv.symm_apply_eq σ).1 h)⟩,
    fun i t _ => by simp [stdPts, collar], Fin.castLE hn, fun j => A (e j),
    ⟨Fin.strictMono_castLE hn, hup⟩, hp, (arcSet_comp A e).symm, fun j => ⟨?_, ?_⟩, ?_,
    fun j => hinj (e j)⟩
  · beta_reduce
    rw [hβσ, hAd, KRel.narrowArc_apply, mul_zero, modelArcs_zero, he, neg_zero]
    exact pushMap_of_half θ m ε (by simp [stdPts, collar])
  · beta_reduce
    rw [σ.apply_symm_apply, hβσ, hAd, KRel.narrowArc_apply, mul_zero, modelArcs_one, he]
    exact pushMap_of_half θ m ε (by simp [stdPts, collar])
  · rintro ⟨j, s⟩ ⟨j', s'⟩ ⟨hs, hs', hne, h⟩ hlt
    rcases Prod.Lex.toLex_lt_toLex.1 hlt with hj | ⟨hj, hss⟩
    · have h2 (j : Fin n) (s : ℝ) :
          A (e j) (s, 0) 2 = canonHeight n (β j) (-(3 / 8) + 7 / 4 * s) := by
        rw [hAd, KRel.narrowArc_apply, pushMap_apply_two, modelArcs_apply_two, he]
      simp only [hA, Prod.mk.injEq] at h
      simp only [h2]
      exact h4 ⟨(j, j'), hj⟩ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _
        ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ h.1 h.2
    · obtain rfl : j = j' := hj
      have h7 : (s, (0 : ℝ)) = (s', 0) := hinj (e j) ⟨hs, by simp⟩ ⟨hs', by simp⟩ h
      exact absurd (congrArg Prod.fst h7) hss.ne

/-- In the skein module the link of rectangles of the proofs for a matching, with any numbers of
full turns of its bands, is a power of `a` times the official standard tangle of the matching. -/
theorem exists_isStandard_smul (hθ : IsStdAngles θ w) {σ : Equiv.Perm (Fin (2 * n))}
    (hσ : StrictAnti fun j : Fin n => σ (j.castLE (by omega)))
    (hlo : ∀ j : Fin n, σ (j.castLE (by omega)) < m.1 (σ (j.castLE (by omega))))
    {R : Type*} [CommRing R] (a x : Rˣ) :
    ∃ L : Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w),
      Published2.DescendingTangle.IsStandard (fun i => stdPts θ w (σ i))
        (fun i => σ.symm (m.1 (σ i))) L.1 ∧
      ∀ {γ : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g)),
        ∃ z : ℤ, qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (modelLink hθ m hγ) =
          ((a ^ z : Rˣ) : R) • qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x L := by
  obtain ⟨L, hL, hs⟩ := exists_isStandard m hθ hσ hlo
  refine ⟨L, hs, fun hγ => ?_⟩
  rw [← qmk_eq_of_relIsotopic _ a x hL]
  exact exists_zpow_smul_modelArcs a x hθ m hγ (isTwistAngle_canonTwists θ m fun _ => -1)

end Published2.Links.StandardTangle
