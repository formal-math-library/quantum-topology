/-
The ends of a limit of tautological maps of twisted curves are generators.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Cells
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitEdge

/-!
# Ends of the limit of twisted curves

As the tuples of the curves are near crossings away from boundedly many heights, so are those of the
limit far out.  The crossings are finitely many, so the limit converges at both ends, and as it has
a point on each circle over the edges its value there is the tuple of a generator.

## Main results

* `BorderedFloer.Isotopy.IsLimitMap.exists_far`: far out the limit is near crossings.
* `BorderedFloer.Isotopy.IsLimitMap.exists_end`: the end is a generator.
* `BorderedFloer.Isotopy.IsLimitMap.exists_ends`: both ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.IsLimitMap

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {M : ℕ} {V : Set H.Surface}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- Finite sets of boundedly many heights have a subsequence whose late sets are farther than two
from each height that is large. -/
private theorem exists_subseq_far {K : ℕ} {T : ℕ → Set ℝ} (hT : ∀ n, (T n).Finite)
    (hK : ∀ n, (T n).ncard ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| →
      ∀ᶠ n in atTop, ∀ t ∈ T (φ n), 2 ≤ |s - t| := by
  obtain ⟨φ, S, hφ, hS, -, hmiss⟩ := FiniteSets.exists_subseq_disjoint hT hK
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  refine ⟨φ, hφ, R + 3, fun s hs => ?_⟩
  have hout : ∀ t ∈ Icc (s - 2) (s + 2), ∃ U ∈ 𝓝 t, ∀ᶠ n in atTop, Disjoint U (T (φ n)) :=
    fun t ht => hmiss t fun htS => by
      have h1 := mem_closedBall_zero_iff.1 (hR htS)
      rw [Real.norm_eq_abs] at h1
      have : |s - t| ≤ 2 := abs_sub_le_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith [abs_sub_abs_le_abs_sub s t]
  have hev : ∀ᶠ n in atTop, Disjoint (Icc (s - 2) (s + 2)) (T (φ n)) :=
    isCompact_Icc.induction_on (p := fun A => ∀ᶠ n in atTop, Disjoint A (T (φ n)))
      (.of_forall fun _ => empty_disjoint _)
      (fun A A' hA hA' => hA'.mono fun n hn => hn.mono_left hA)
      (fun A A' hA hA' => (hA.and hA').mono fun n hn => hn.1.union_left hn.2)
      fun t ht => let ⟨U, hU, hUev⟩ := hout t ht; ⟨U, mem_nhdsWithin_of_mem_nhds hU, hUev⟩
  refine hev.mono fun n hn t ht => ?_
  by_contra! hlt
  obtain ⟨h1, h2⟩ := abs_lt.1 hlt
  exact disjoint_left.1 hn ⟨by linarith, by linarith⟩ ht

/-- **Far out the tuples of the limit are near crossings**, and at heights at which the twist moves
something they are near crossings close to which it moves nothing. -/
theorem exists_far (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {O O' : Set (SymmetricProductSpace H.Surface H.genus)} (hO : IsOpen O)
    (hF : crossingTuples H.1 ⊆ O) (hO' : IsOpen O')
    (hF' : {Q ∈ crossingTuples H.1 | ∀ a ∈ SymmetricProductSpace.points Q,
      ∀ᶠ b in 𝓝 a, ∀ z, H.twist z b = b} ⊆ O') :
    ∃ R : ℝ, ∀ p ∈ closedStrip, R ≤ |p.2| → W p ∈ closure O ∧
      ∀ (z : ℂ) (b : H.Surface), z.im = p.2 → H.twist z b ≠ b → W p ∈ closure O' := by
  obtain ⟨D, r, hr, hc⟩ := h.curves
  have hconst : ∀ z b, Tendsto (fun n => D.twist (z - r n * Complex.I) b) atTop
      (𝓝 (H.twist z b)) := fun z b => by
    have h1 := (hr z b).comp (tendsto_id.prodMk (tendsto_const_nhds (x := (z, b))))
    exact h1
  obtain ⟨K, hK⟩ := TwistedDiagram.IsBirth.exists_quiet_cells_below (H := D.twisted) ⟨_, D, rfl⟩ hJ
    M hO hF hO' fun Q hQ => hF' ⟨hQ.1, fun a ha => by
      filter_upwards [D.twist.isClosed_support.isOpen_compl.mem_nhds (hQ.2 a ha)] with b hb z
      exact tendsto_nhds_unique (hconst z b) (tendsto_const_nhds.congr fun n =>
        (D.twist.toFun_of_notMem _ b hb).symm)⟩
  choose x y ρs hc using hc
  choose T hTK hT using fun n => hK (x n) (y n) (ρs n) (translate (r n) (w n))
    ((hc n).translate_of_eq fun z => rfl)
  obtain ⟨φ, hφ, R, hR⟩ := exists_subseq_far (K := K)
    (T := fun n => (· + r n) '' (T n : Set ℝ)) (fun n => (T n).finite_toSet.image _)
    fun n => (ncard_image_le (T n).finite_toSet).trans ((ncard_coe_finset (T n)).trans_le (hTK n))
  refine ⟨R, fun p hp hpR => ?_⟩
  have hlate : ∀ᶠ n in atTop, stripForm (w (φ n)) p ∈ O ∧
      (p.2 - r (φ n) < D.twist.height → stripForm (w (φ n)) p ∈ O') :=
    (hR p.2 hpR).mono fun n hn => by
      have h1 := hT (φ n) (p.1, p.2 - r (φ n)) ⟨hp.1, mem_univ _⟩ fun t ht => by
        rw [sub_sub, add_comm]
        exact hn _ ⟨t, ht, rfl⟩
      rwa [NICE.stripForm_translate (q := (p.1, p.2 - r (φ n))) _ _ ⟨hp.1, trivial⟩, sub_add_cancel]
        at h1
  have hlim := (h.tendsto_point hp).comp hφ.tendsto_atTop
  refine ⟨mem_closure_of_tendsto hlim (hlate.mono fun n hn => hn.1), fun z b hz hne =>
    mem_closure_of_tendsto hlim ?_⟩
  -- where the twist moves points the late curves are below the top of their moving part
  filter_upwards [hlate, ((hconst z b).comp hφ.tendsto_atTop).eventually_ne hne] with n hn hnb
  refine hn.2 (lt_of_not_ge fun hge => hnb ?_)
  exact (congrFun (D.twist.apply_eq_top (by simpa [hz] using hge)) b).trans (D.twist_top _ b)

/-- A tuple to which the limit converges along both edges is that of a generator. -/
theorem exists_generator_of_tendsto (h : IsLimitMap H J M w W B) {l : Filter ℝ} [l.NeBot]
    {Q : SymmetricProductSpace H.Surface H.genus} (h0 : Tendsto (fun s => W (0, s)) l (𝓝 Q))
    (h1 : Tendsto (fun s => W (1, s)) l (𝓝 Q)) :
    ∃ y : H.Generator, (SymmetricProductSpace.points Q).Nodup ∧
      ∀ a, a ∈ SymmetricProductSpace.points Q ↔ a ∈ y.1 := by
  classical
  obtain ⟨hcl, hcov, huniq⟩ := alphaPiece_spec H.1
  have hex : ∀ (f : ℝ → SymmetricProductSpace H.Surface H.genus), Tendsto f l (𝓝 Q) →
      ∀ C, IsClosed C → (∀ s, ∃ a ∈ SymmetricProductSpace.points (f s), a ∈ C) →
      ∃ a ∈ SymmetricProductSpace.points Q, a ∈ C := fun f hf C hC hall => by
    by_contra hno
    obtain ⟨s, hs⟩ := (hf.eventually ((SymmetricProductSpace.isOpen_setOf_forall_mem
      hC.isOpen_compl).mem_nhds (show Q ∈ {s | ∀ a ∈ SymmetricProductSpace.points s, a ∈ Cᶜ} from
        fun a ha haC => hno ⟨a, ha, haC⟩))).exists
    obtain ⟨a, ha, haC⟩ := hall s
    exact hs a ha haC
  have hbeta : ∀ j, ∃ a ∈ SymmetricProductSpace.points Q, a ∈ range (H.beta j) := fun j =>
    hex _ h0 _ (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed
      fun s => h.exists_mem_beta s j
  have halpha : ∀ i, ∃ a ∈ SymmetricProductSpace.points Q, a ∈ range (H.alpha i) := fun i =>
    hex _ h1 _ (isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed
      fun s => h.exists_mem_alpha s i
  obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective Q
  have hα : ∀ i, P i ∈ H.alphaSet := fun i => by
    by_contra hi
    set Ω : Set (Fin H.genus → H.Surface) := {Q | Q i ∈ H.alphaSetᶜ}
    obtain ⟨s, Q', hQ', hsQ⟩ := (h1.eventually ((SymmetricProductSpace.isOpenMap_mk _
      ((DomainFiniteness.isClosed_alphaSet H.1).isOpen_compl.preimage
        (continuous_apply (A := fun _ : Fin H.genus => H.Surface) i) : IsOpen Ω)).mem_nhds
      ⟨P, hi, rfl⟩)).exists
    exact hQ' (h.mem_alphaSet s (hsQ ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩))
  choose b hb hbj using hbeta
  choose f hf using fun j => SymmetricProductSpace.mem_points_mk.1 (hb j)
  have hfinj : Function.Injective f := fun j j' e' => by
    by_contra hne
    exact disjoint_left.1 (H.circle_spec.2.2.1 hne) (hbj j)
      (by rw [← hf j, e', hf j']; exact hbj j')
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.1 hfinj
  have hβ : ∀ i, ∃ j, P i ∈ range (H.beta j) ∧ f j = i := fun i => by
    obtain ⟨j, rfl⟩ := hfsurj i
    exact ⟨j, hf j ▸ hbj j, rfl⟩
  have hPinj : Function.Injective P := fun i i' e' => by
    obtain ⟨j, hj, rfl⟩ := hβ i
    obtain ⟨j', hj', rfl⟩ := hβ i'
    by_contra hne
    exact disjoint_left.1 (H.circle_spec.2.2.1 fun e'' => hne (congrArg f e'')) hj (e' ▸ hj')
  have hne : ∀ i, P i ≠ H.puncture := fun i e' => by
    obtain ⟨j, hj, -⟩ := hβ i
    exact puncture_notMem_betaSet H.1 (mem_iUnion.2 ⟨j, e' ▸ hj⟩)
  have hpiece : ∀ a, {i | P i ∈ alphaPiece H.1 a ∧ P i ≠ H.puncture}.Subsingleton := by
    intro a i hi j hj
    by_contra hij
    set O : Set H.Surface := (({H.puncture} : Set H.Surface) ∪
      ⋃ c ∈ {c | c ≠ a}, alphaPiece H.1 c)ᶜ
    have hO : IsOpen O := (isClosed_singleton.union
      ((toFinite {c | c ≠ a}).isClosed_biUnion fun c _ => hcl c)).isOpen_compl
    have hPO : ∀ l, P l ∈ alphaPiece H.1 a → P l ∈ O := by
      rintro l hl (e' | e')
      · exact hne l e'
      · obtain ⟨c, hc, hm⟩ := mem_iUnion₂.1 e'
        exact hc (huniq c a _ hm hl (hne l))
    set Ω : Set (Fin H.genus → H.Surface) := {Q | Q i ∈ O ∧ Q j ∈ O}
    obtain ⟨s, Q', ⟨hQi, hQj⟩, hsQ⟩ := (h1.eventually ((SymmetricProductSpace.isOpenMap_mk _
      ((hO.preimage (continuous_apply (A := fun _ : Fin H.genus => H.Surface) i)).inter
        (hO.preimage (continuous_apply (A := fun _ : Fin H.genus => H.Surface) j)) :
          IsOpen Ω)).mem_nhds ⟨P, ⟨hPO i hi.1, hPO j hj.1⟩, rfl⟩)).exists
    have hin : ∀ l, Q' l ∈ O → Q' l ∈ alphaPiece H.1 a ∧ Q' l ≠ H.puncture := fun l hl => by
      have hne' : Q' l ≠ H.puncture := fun e' => hl (.inl e')
      obtain ⟨c, hc⟩ := hcov _ (h.mem_alphaSet s
        (hsQ ▸ SymmetricProductSpace.mem_points_mk.2 ⟨l, rfl⟩)) hne'
      by_cases hca : c = a
      · exact ⟨hca ▸ hc, hne'⟩
      · exact absurd (mem_biUnion (show c ∈ {c | c ≠ a} from hca) hc) fun h' => hl (.inr h')
    exact hij (h.subsingleton_piece hsQ a (hin i hQi) (hin j hQj))
  refine ⟨⟨range P, range_subset_iff.2 fun i => ⟨⟨hα i, hne i⟩, ?_⟩, fun j => ?_, fun i => ?_,
    fun i => ?_⟩, SymmetricProductSpace.nodup_points_mk.2 hPinj,
    fun a => SymmetricProductSpace.mem_points_mk⟩
  · obtain ⟨j, hj, -⟩ := hβ i
    exact mem_iUnion.2 ⟨j, hj⟩
  · refine ⟨P (f j), ⟨mem_range_self _, hf j ▸ hbj j⟩, ?_⟩
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    obtain ⟨j', hj', rfl⟩ := hβ i
    by_contra hne'
    exact disjoint_left.1 (H.circle_spec.2.2.1 fun e'' => hne' (congrArg (P ∘ f) e'')) hj' hi
  · obtain ⟨a, ha, hai⟩ := halpha i
    obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    refine ⟨P l, ⟨mem_range_self _, hai⟩, ?_⟩
    rintro _ ⟨⟨l', rfl⟩, hl'⟩
    exact congrArg P (hpiece (.inl i) ⟨hl', hne l'⟩ ⟨hai, hne l⟩)
  · rintro _ ⟨⟨l, rfl⟩, hl⟩ _ ⟨⟨l', rfl⟩, hl'⟩
    exact congrArg P (hpiece (.inr i) ⟨hl, hne l⟩ ⟨hl', hne l'⟩)

/-- **The ends are generators.**  Along a filter of heights tending to infinity with small
connected sets the limit converges, uniformly across the strip, to a generator near the points of
which the twist moves nothing there. -/
theorem exists_end (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {l : Filter ℝ}
    [l.NeBot] (hl : ∀ R : ℝ, ∀ᶠ s in l, R ≤ |s|)
    (hconn : ∀ t ∈ l, ∃ t' ∈ l, t' ⊆ t ∧ IsPreconnected t') :
    ∃ (y : H.Generator) (Q : SymmetricProductSpace H.Surface H.genus),
      (SymmetricProductSpace.points Q).Nodup ∧
      (∀ a, a ∈ SymmetricProductSpace.points Q ↔ a ∈ y.1) ∧
      Tendsto W (comap Prod.snd l ⊓ 𝓟 closedStrip) (𝓝 Q) ∧
      ∀ a ∈ y.1, ∀ᶠ b in 𝓝 a, ∀ᶠ s in l, ∀ z : ℂ, z.im = s → H.twist z b = b := by
  set L := comap Prod.snd l ⊓ 𝓟 closedStrip
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hF := finite_crossingTuples H.1
  have hfar : ∀ O : Set (SymmetricProductSpace H.Surface H.genus), IsOpen O →
      crossingTuples H.1 ⊆ O → ∀ᶠ p in L, W p ∈ closure O := fun O hO hFO => by
    obtain ⟨R, hR⟩ := h.exists_far hJ hO hFO isOpen_univ (subset_univ _)
    exact mem_inf_of_inter (preimage_mem_comap (hl R)) (mem_principal_self _)
      fun p hp => (hR p hp.2 hp.1).1
  -- far out the limit is near one crossing
  have hnear : ∀ O : Set (SymmetricProductSpace H.Surface H.genus), IsOpen O →
      crossingTuples H.1 ⊆ O → ∀ᶠ p in L, W p ∈ O := fun O hO hFO => by
    obtain ⟨O', hO', hFO', hcl⟩ := normal_exists_closure_subset hF.isClosed hO hFO
    exact (hfar O' hO' hFO').mono fun p hp => hcl hp
  obtain ⟨N, hN, hdisj⟩ := hF.t2_separation
  obtain ⟨t, ht, htW⟩ : ∃ t ∈ l, ∀ s ∈ t, ∀ a ∈ Icc (0 : ℝ) 1,
      W (a, s) ∈ ⋃ Q ∈ crossingTuples H.1, N Q := by
    obtain ⟨t, ht, htW⟩ := mem_comap.1 (mem_inf_principal.1 (hnear _
      (isOpen_biUnion fun Q _ => (hN Q).2) fun Q hQ => mem_biUnion hQ (hN Q).1))
    exact ⟨t, ht, fun s hs a ha => htW (show ((a, s) : ℝ × ℝ).2 ∈ t from hs) ⟨ha, mem_univ _⟩⟩
  obtain ⟨t', ht', ht't, htc⟩ := hconn t ht
  obtain ⟨s₀, hs₀⟩ := Filter.nonempty_of_mem ht'
  obtain ⟨Q₀, hQ₀, hmem₀⟩ := mem_iUnion₂.1 (htW s₀ (ht't hs₀) 0 (by simp))
  have himg : IsPreconnected (W '' (Icc (0 : ℝ) 1 ×ˢ t')) := (isPreconnected_Icc.prod htc).image _
    (h.continuousOn.mono (prod_mono le_rfl (subset_univ _)))
  have hone : W '' (Icc (0 : ℝ) 1 ×ˢ t') ⊆ N Q₀ := by
    refine himg.subset_left_of_subset_union (hN Q₀).2 (v := ⋃ Q ∈ crossingTuples H.1 \ {Q₀}, N Q)
      (isOpen_biUnion fun Q _ => (hN Q).2) (disjoint_iUnion₂_right.2 fun Q hQ =>
        hdisj hQ₀ hQ.1 fun e' => hQ.2 e'.symm) ?_ ⟨_, ⟨(0, s₀), ⟨by simp, hs₀⟩, rfl⟩, hmem₀⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Q, hQ, hpQ⟩ := mem_iUnion₂.1 (htW p.2 (ht't hp.2) p.1 hp.1)
    by_cases hQQ : Q = Q₀
    · exact .inl (hQQ ▸ hpQ)
    · exact .inr (mem_biUnion ⟨hQ, hQQ⟩ hpQ)
  have hevN : ∀ᶠ p in L, W p ∈ N Q₀ := mem_inf_of_inter (preimage_mem_comap ht')
    (mem_principal_self _) fun p hp => hone ⟨p, ⟨hp.2.1, hp.1⟩, rfl⟩
  have hlim : Tendsto W L (𝓝 Q₀) := fun U hU => by
    obtain ⟨U', hU'U, hU', hQU'⟩ := mem_nhds_iff.1 hU
    filter_upwards [hevN, hnear (U' ∪ ⋃ Q ∈ crossingTuples H.1 \ {Q₀}, N Q)
      (hU'.union (isOpen_biUnion fun Q _ => (hN Q).2)) fun Q hQ => by
        by_cases hQQ : Q = Q₀
        · exact .inl (hQQ ▸ hQU')
        · exact .inr (mem_biUnion ⟨hQ, hQQ⟩ (hN Q).1)] with p h1 h2
    refine hU'U (h2.resolve_right fun h3 => ?_)
    obtain ⟨Q, hQ, hpQ⟩ := mem_iUnion₂.1 h3
    exact disjoint_left.1 (hdisj hQ.1 hQ₀ hQ.2) hpQ h1
  have hedge : ∀ c ∈ Icc (0 : ℝ) 1, Tendsto (fun s => W (c, s)) l (𝓝 Q₀) := fun c hc =>
    hlim.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
      tendsto_principal.2 (.of_forall fun s => ⟨hc, mem_univ _⟩)⟩)
  obtain ⟨y, hy1, hy2⟩ :=
    h.exists_generator_of_tendsto (hedge 0 (by simp)) (hedge 1 (by simp))
  refine ⟨y, Q₀, hy1, hy2, hlim, fun a ha => ?_⟩
  by_cases hmov : ∃ᶠ s in l, ∃ (z : ℂ) (b : H.Surface), z.im = s ∧ H.twist z b ≠ b
  · -- if the twist moves something far out, then nothing near the points of the generator
    suffices hQ : Q₀ ∈ {Q ∈ crossingTuples H.1 | ∀ a ∈ SymmetricProductSpace.points Q,
        ∀ᶠ b in 𝓝 a, ∀ z, H.twist z b = b} from
      (hQ.2 a ((hy2 a).2 ha)).mono fun b hb => .of_forall fun s z _ => hb z
    by_contra hno
    obtain ⟨U, O', hU, hO', hQU, hFO', hd⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_singleton (x := Q₀)) (hF.subset (sep_subset _ _)).isCompact
        (disjoint_singleton_left.2 hno)
    obtain ⟨R, hR⟩ := h.exists_far hJ isOpen_univ (subset_univ _) hO' hFO'
    obtain ⟨s, ⟨z, b, hz, hne⟩, hsR, hsU⟩ := (hmov.and_eventually ((hl R).and
      ((hedge 0 (by simp)).eventually (hU.mem_nhds (hQU rfl))))).exists
    exact disjoint_left.1 (hd.closure_right hU) hsU
      ((hR (0, s) ⟨by simp, mem_univ _⟩ hsR).2 z b hz hne)
  · exact .of_forall fun b => (not_frequently.1 hmov).mono fun s hs z hz =>
      by_contra fun hne => hs ⟨z, b, hz, hne⟩

/-- **Both ends.**  At both ends of the strip the limit converges to tuples of generators. -/
theorem exists_ends (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ (x y : H.Generator) (Qx Qy : SymmetricProductSpace H.Surface H.genus),
      (((SymmetricProductSpace.points Qx).Nodup ∧
          ∀ a, a ∈ SymmetricProductSpace.points Qx ↔ a ∈ x.1) ∧
        (SymmetricProductSpace.points Qy).Nodup ∧
          ∀ a, a ∈ SymmetricProductSpace.points Qy ↔ a ∈ y.1) ∧
      Tendsto W (comap Prod.snd atBot ⊓ 𝓟 closedStrip) (𝓝 Qx) ∧
      Tendsto W (comap Prod.snd atTop ⊓ 𝓟 closedStrip) (𝓝 Qy) := by
  obtain ⟨x, Qx, hnx, hx, hbot, -⟩ := h.exists_end hJ (l := atBot)
    (fun R => (eventually_le_atBot (-R)).mono fun s hs => (le_neg.1 hs).trans (neg_le_abs s))
    fun t ht => (mem_atBot_sets.1 ht).elim fun a ha =>
      ⟨Iic a, Iic_mem_atBot a, ha, isPreconnected_Iic⟩
  obtain ⟨y, Qy, hny, hy, htop, -⟩ := h.exists_end hJ (l := atTop)
    (fun R => (eventually_ge_atTop R).mono fun s hs => hs.trans (le_abs_self s))
    fun t ht => (mem_atTop_sets.1 ht).elim fun a ha =>
      ⟨Ici a, Ici_mem_atTop a, ha, isPreconnected_Ici⟩
  exact ⟨x, y, Qx, Qy, ⟨⟨hnx, hx⟩, hny, hy⟩, hbot, htop⟩

end BorderedFloer.Isotopy.IsLimitMap
