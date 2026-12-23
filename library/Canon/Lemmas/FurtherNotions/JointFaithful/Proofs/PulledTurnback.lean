/-
A turnback pulled out of the seam of a gluing.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.Flat
import Canon.Lemmas.FurtherNotions.JointFaithful.Proofs.SeamBands
import Canon.Lemmas.FurtherNotions.JointFaithful.PushedTurnback
import Canon.Lemmas.FurtherNotions.PointAction.FlatSeam
import Canon.Lemmas.FurtherNotions.PointAction.ThinCharts

/-!
# A turnback pulled out of the seam of a gluing

Let a 3-manifold with a turnback at a banded point be glued with a 3-manifold with a tangle.  The
union of the two tangles is isotopic to a framed link which crosses the surface along which the two
are glued in two strands less at this point.

## Main results

* `FurtherNotions.JointFaithful.exists_runsThrough_of_hasTurnback`
-/

open scoped Manifold ContDiff Topology
open BordismB Function Manifold Set Skein WRT FurtherNotions.FlatCrossing

noncomputable section

namespace FurtherNotions.JointFaithful

open PointAction

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The number of strands of a banded point that are left when two strands are taken away. -/
theorem ncard_strands {i₀ : Fin P.count} {k k' : Fin (P.colour i₀)} (hk : (k : ℕ) + 1 = k')
    (i : Fin P.count) :
    {l : Fin P.strandCount | (finSigmaFinEquiv.symm l).1 = i ∧ l ≠ finSigmaFinEquiv ⟨i₀, k⟩ ∧
      l ≠ finSigmaFinEquiv ⟨i₀, k'⟩}.ncard = update P.colour i₀ (P.colour i₀ - 2) i := by
  have hkk' : k ≠ k' := fun e => by
    rw [e] at hk
    omega
  let f : (Σ i, Fin (P.colour i)) → Fin P.strandCount := finSigmaFinEquiv
  have hf : Injective f := finSigmaFinEquiv.injective
  have h1 : {l : Fin P.strandCount | (finSigmaFinEquiv.symm l).1 = i ∧
      l ≠ finSigmaFinEquiv ⟨i₀, k⟩ ∧ l ≠ finSigmaFinEquiv ⟨i₀, k'⟩} =
        f '' (range (Sigma.mk i) \ {⟨i₀, k⟩, ⟨i₀, k'⟩}) := by
    ext l
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨finSigmaFinEquiv.symm l, ⟨⟨h1 ▸ (finSigmaFinEquiv.symm l).2, ?_⟩, ?_⟩,
        finSigmaFinEquiv.apply_symm_apply l⟩
      · subst h1
        rfl
      · rintro (h | h)
        · exact h2 ((finSigmaFinEquiv.apply_symm_apply l).symm.trans (congrArg f h))
        · exact h3 ((finSigmaFinEquiv.apply_symm_apply l).symm.trans (congrArg f h))
    · rintro ⟨_, ⟨⟨a, rfl⟩, h⟩, rfl⟩
      exact ⟨congrArg Sigma.fst (finSigmaFinEquiv.symm_apply_apply ⟨i, a⟩),
        fun e => h (Or.inl (hf e)), fun e => h (Or.inr (hf e))⟩
  rw [h1, ncard_image_of_injective _ hf]
  have h2 : (range (Sigma.mk (β := fun i => Fin (P.colour i)) i)).ncard = P.colour i := by
    rw [← image_univ, ncard_image_of_injective _ sigma_mk_injective, ncard_univ, Nat.card_fin]
  rcases eq_or_ne i i₀ with rfl | hi
  · have h3 : (⟨i, k⟩ : Σ i, Fin (P.colour i)) ≠ ⟨i, k'⟩ := fun e =>
      hkk' (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
    rw [update_self, ncard_sdiff (by rintro _ (rfl | rfl) <;> exact mem_range_self _), h2,
      ncard_pair h3]
  · rw [update_of_ne hi, sdiff_eq_left.2, h2]
    rw [disjoint_left]
    rintro _ ⟨a, rfl⟩ (h | h) <;> exact hi (congrArg Sigma.fst h)

/-- **A turnback is pulled out of the seam.**  Let a 3-manifold `F` with a turnback be glued with a
3-manifold with a tangle.  An isotopy away from a closed part of the surface that the intervals miss
moves the union of the tangles to a framed link which crosses the seam in two strands less. -/
theorem exists_runsThrough_of_hasTurnback {F : PointFilling P} (hF : F.HasTurnback)
    {R : ClosedOrientedManifold 2} {W₂ : BordismB S.surface R} {X : BordismB F.1.1.surface R}
    {j₁ : F.2.1.toBordismB.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing F.2.1.toBordismB W₂ X j₁ j₂) {K : Set W₂.carrier}
    (hK : P.IsTangle W₂.inCollar K) {J : FramedLink (𝓡∂ (2 + 1)) X.carrier}
    (hJ : (J : Set X.carrier) = j₁ '' F.2.2.1 ∪ j₂ '' K) {A : Set S.surface.carrier}
    (hA : IsClosed A) (hAP : Disjoint A (intervalSet P)) :
    ∃ i, 2 ≤ P.colour i ∧ ∃ (T : Set X.carrier) (J' : FramedLink (𝓡∂ (2 + 1)) X.carrier),
      (∀ z, ∀ y ∈ A, bicollar F.2.1.toBordismB W₂ j₁ j₂ (z, y) ∉ T) ∧ MovesIn T J J' ∧
      RunsThrough { P with colour := update P.colour i (P.colour i - 2) }
        (bicollar F.2.1.toBordismB W₂ j₁ j₂) (J' : Set X.carrier) := by
  obtain ⟨i₀, k, k', δ, hk, hδ, -, U, hU, hLU⟩ := hF
  obtain ⟨E, hE, hEi, hEd, hEA, hEt⟩ :=
    exists_thinCharts P hA hAP (1 / 2) (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨B, C, G, hB, hCc, hfix, hmove, hback, hoff⟩ :=
    exists_push_turnback hk hδ hU hLU h hK hJ (hE i₀) (hEi i₀) (hEt i₀) rfl
  obtain ⟨n, c, hc, hcJ, hcross, hall⟩ := exists_bands_union h F.2.2.2 hK
  rw [← hJ] at hcJ
  set β := bicollar F.2.1.toBordismB W₂ j₁ j₂ with hβ
  let e : Fin P.count → ℂ × ℝ → X.carrier := fun i q => β (q.2, E i q.1)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hcoreJ : ∀ j τ, c j (τ, 0) ∈ (J : Set X.carrier) := fun j τ =>
    hcJ ▸ ⟨j, τ, 0, by simp, rfl⟩
  -- the crossings of the pushed bands with the surface
  have hpushed : ∀ j τ y, G (c j (τ, 0)) = β (0, y) → ∃ l v g, l ≠ finSigmaFinEquiv ⟨i₀, k⟩ ∧
      l ≠ finSigmaFinEquiv ⟨i₀, k'⟩ ∧ P.cable l 0 = y ∧ c j (τ, 0) = β (0, y) ∧ v ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((τ, 0) : ℝ × ℝ), G (c j q) = β (v * (q.1 - τ), P.cable l (g * q.2)) := by
    intro j τ y hy
    obtain ⟨hx, l, t, ht, hl, hl', rfl⟩ := hback _ (hcoreJ j τ) 0 y (by simpa using hB) hy
    rw [hfix _ hx] at hy
    obtain ⟨l', v, g, hv, -, hev⟩ := hcross j τ _ hy
    have h1 := hy.symm.trans hev.self_of_nhds
    simp only [sub_self, mul_zero] at h1
    obtain ⟨rfl, rfl⟩ := BandedPoints.cable_eq_cable ht h0 (Prod.mk.inj (h.injective_bicollar h1)).2
    refine ⟨l, v, g, hl, hl', rfl, hy, hv, ?_⟩
    filter_upwards [hev, (hCc.isOpen_compl.preimage (hc.1 j).continuous).mem_nhds hx] with q h2 h3
    rw [hfix _ h3, h2]
  -- the pushed link crosses the tubes over the strands
  have hstrand : ∀ l, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ u ∈ Icc (-1 : ℝ) 1,
      P.cable l t = E (finSigmaFinEquiv.symm l).1 (1 / 2 + 1 / 4 * u : ℝ) := fun l t ht =>
    ⟨_, cableStrand_mem_Icc _ ht, (hEt _ _ (cableStrand_mem_Icc _ ht)).symm⟩
  have hEe : ∀ {i i' v v'}, E i v = E i' v' → i = i' ∧ v = v' := fun {i i' v v'} hv => by
    obtain rfl : i = i' := by_contra fun hne =>
      disjoint_left.1 (hEd hne) (mem_range_self v) ⟨v', hv.symm⟩
    exact ⟨rfl, hEi i hv⟩
  let Q : Set ℂ := (fun u : ℝ => ((1 / 2 + 1 / 4 * u : ℝ) : ℂ)) '' Icc (-1) 1
  have hQ : IsCompact Q := isCompact_Icc.image (by fun_prop)
  have hQD : Q ⊆ annulus := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 : 0 < 1 / 2 + 1 / 4 * u := by linarith [hu.1]
    rw [annulus, mem_ofPred, Complex.norm_real, Real.norm_of_nonneg h1.le]
    exact ⟨h1, by linarith [hu.2]⟩
  have hset : G '' (J : Set X.carrier) = bandSet fun j q => G (c j q) := by
    rw [← hcJ]
    exact (TangleStack.bandSet_comp G c).symm
  have hG := isBandFamily_comp_diffeomorph hc G
  let J₁ : FramedLink (𝓡∂ (2 + 1)) X.carrier := ⟨G '' (J : Set X.carrier), n, _, hG, hset⟩
  have hlevel : ∀ z y, |z| < B → β (z, y) ∈ (J₁ : Set X.carrier) → ∃ i, ∃ v ∈ Q, E i v = y := by
    rintro z y hz ⟨x, hx, hGx⟩
    obtain ⟨-, l, t, ht, -, -, rfl⟩ := hback x hx z y hz hGx
    obtain ⟨u, hu, h1⟩ := hstrand l t ht
    exact ⟨_, _, ⟨u, hu, rfl⟩, h1.symm⟩
  have htrans : IsTransverse annulus e 0 fun j q => G (c j q) := by
    intro i v hv j τ g g' hb hg hev hd
    obtain ⟨l, w, s, -, -, -, -, hw, hev'⟩ := hpushed j τ _ hb
    have h1 : ∀ᶠ τ' in 𝓝 τ, (g τ').2 = w * (τ' - τ) := by
      have h2 := (Continuous.tendsto (by fun_prop : Continuous fun τ' : ℝ => ((τ', 0) : ℝ × ℝ))
        τ).eventually hev'
      filter_upwards [hev, h2] with τ' h3 h4
      exact (Prod.mk.inj (h.injective_bicollar (h3.symm.trans h4))).1
    have h2 : HasDerivAt (fun τ' => (g τ').2) g'.2 τ := hd.snd
    have h3 : HasDerivAt (fun τ' => w * (τ' - τ)) w τ := by
      simpa using ((hasDerivAt_id τ).sub_const τ).const_mul w
    exact (h2.unique (h3.congr_of_eventuallyEq h1)).trans_ne hw
  obtain ⟨C₂, J₂, hC₂, hC₂O, hmove₂, hflat⟩ := exists_isFlat_of_isTransverse (half_pos hB)
    (half_lt_self hB) (show (0 : ℝ) ∈ Ioo (-B) B from ⟨neg_neg_of_pos hB, hB⟩)
    (isTubes_bicollar h hE hEi hEd (annulus ×ˢ Ioo (-B) B)) (m := 1 / 2) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (L := J₁) hG hset htrans hQ hQD
    fun i v _ z hz hv => by
      obtain ⟨i', v', hv', h1⟩ := hlevel z _ (abs_lt.2 hz) hv
      obtain ⟨-, rfl⟩ := hEe h1
      exact hv'
  -- the number of the crossings
  choose band time hbt using hall
  have hbt' : ∀ l, c (band l) (Int.fract (time l), 0) = β (0, P.cable l 0) := fun l => by
    have hper : Periodic (fun s => c (band l) (s, 0)) 1 := fun s => hc.2.1 _ s 0
    have h1 := hper.sub_int_mul_eq (x := time l) ⌊time l⌋
    rw [mul_one, Int.self_sub_floor] at h1
    exact h1.trans (hbt l)
  have hcable : ∀ {l l'}, β (0, P.cable l 0) = β (0, P.cable l' 0) → l = l' := fun hl =>
    (BandedPoints.cable_eq_cable h0 h0 (Prod.mk.inj (h.injective_bicollar hl)).2).1
  have hN : (fun i => (crossings annulus e 0 (fun j q => G (c j q)) i).ncard) =
      update P.colour i₀ (P.colour i₀ - 2) := by
    funext i
    have hf : Injective fun l => (band l, Int.fract (time l)) := fun l l' hl => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hl
      exact hcable (by rw [← hbt', ← hbt', h1, h2])
    rw [← ncard_strands hk i, ← ncard_image_of_injective _ hf]
    congr 1
    ext ⟨j, τ⟩
    constructor
    · rintro ⟨hτ, v, hv, hb⟩
      obtain ⟨l, -, -, hl, hl', h1, h2, -⟩ := hpushed j τ _ hb
      obtain ⟨u, hu, h3⟩ := hstrand l 0 h0
      refine ⟨l, ⟨(hEe (h3.symm.trans h1)).1, hl, hl'⟩, ?_⟩
      rw [← h1, ← hbt l] at h2
      obtain ⟨rfl, -, m, h4⟩ := hc.2.2.2.1 _ _ _ _ _ _ (by simp) (by simp) h2
      exact congrArg (Prod.mk (band l))
        (by rw [h4, Int.fract_add_intCast, Int.fract_eq_self.2 hτ])
    · rintro ⟨l, ⟨rfl, hl, hl'⟩, h1⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨u, hu, h3⟩ := hstrand l 0 h0
      refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, _, hQD ⟨u, hu, rfl⟩, ?_⟩
      simp only [hbt' l, e]
      rw [hfix _ (hoff 0 l hl hl' 0 h0), h3]
  rw [hN] at hflat
  refine ⟨i₀, ?_, _, J₂, ?_, (hmove J J₁ rfl).trans hmove₂, runsThrough_of_isFlat
    (P := { P with colour := update P.colour i₀ (P.colour i₀ - 2) }) (half_pos hB)
    (fun _ _ _ _ _ => rfl) (fun u hu => hQD ⟨u, hu, rfl⟩) hEt hflat (fun z hz y hy => ?_)
    h.injective_bicollar⟩
  · have h1 := k.2
    have h2 := k'.2
    omega
  · rintro z y hy (⟨q, -, h1⟩ | h1)
    · exact disjoint_left.1 (hEA i₀) hy ⟨_, (Prod.mk.inj (h.injective_bicollar h1)).2⟩
    · obtain ⟨i, q, -, h1⟩ := mem_iUnion.1 h1
      exact disjoint_left.1 (hEA i) hy ⟨_, (Prod.mk.inj (h.injective_bicollar h1)).2⟩
  · rcases hmove₂.1 hy with h1 | h1
    · obtain ⟨i, v, hv, h2⟩ := hlevel z y (by linarith) h1
      exact ⟨i, v, hQD hv, h2⟩
    · obtain ⟨i, q, hq, h1⟩ := mem_iUnion.1 h1
      exact ⟨i, _, (hC₂O hq).1, (Prod.mk.inj (h.injective_bicollar h1)).2⟩

end FurtherNotions.JointFaithful
