/-
Joint embeddings of the relative skein modules for all directions of the framed points.
-/
import Canon.Lemmas.FurtherNotions.LinkDirections.Turn
import Canon.Lemmas.Skein.Relative.StandardPosition

/-!
# The relative skein modules for all directions of the framed points

Framed points can be run through in either direction, and each choice of directions has its relative
skein module.  These modules *embed jointly* in a module `V` if there are injective linear maps to
`V` which agree at every link that respects two choices of directions.  Whether they do does not
change when a framed point is replaced by a sub-arc.  For one inclusion, a link is replaced by a
sub-band, which respects the same directions.  For the other one, a link which ends on the sub-arcs
has to be *widened*: it is isotopic to a sub-band of a link for the whole framed points.

## Main definitions

* `FurtherNotions.LinkDirections.EmbedJointly`: joint embeddings.
* `FurtherNotions.LinkDirections.CanWiden`: links which end on sub-arcs can be widened.

## Main results

* `FurtherNotions.LinkDirections.isSubBandParam_turn`: sub-bands of rectangles turned over.
* `FurtherNotions.LinkDirections.canWiden_trimPoints`: links can be widened when the end of a framed
  point has been cut off, inside one chart.
* `FurtherNotions.LinkDirections.embedJointly_subArc_iff`: joint embeddings and sub-arcs.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherNotions.LinkDirections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {k n m : ℕ} {ξ ξ' : Fin k → ℝ → W}
  {δ δ' : Fin k → ℝ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {ν : Fin m → ℝ × ℝ → ℝ}
  {R : Type*} [CommRing R] {A : Rˣ} {V : Type*} [AddCommGroup V] [Module R V]

variable (I) in
/-- The relative skein modules of the framed points `ξ` run through in all directions **embed
jointly** in the module `V`: there are injective linear maps to `V` which agree at every set which
is a relative framed link for two choices of directions. -/
def EmbedJointly (o : Manifold.Orientation I W) (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R]
    (A : Rˣ) (V : Type*) [AddCommGroup V] [Module R V] : Prop :=
  ∃ Φ : ∀ δ : Fin k → ℝ, Directed.RelSkeinModule o univ (fun i t => ξ i (δ i * t)) R A →ₗ[R] V,
    (∀ δ, (∀ i, |δ i| = 1) → Function.Injective (Φ δ)) ∧
    ∀ δ δ', (∀ i, |δ i| = 1) → (∀ i, |δ' i| = 1) → ∀ L,
      Directed.IsRelLink I univ (fun i t => ξ i (δ i * t)) L →
      Directed.IsRelLink I univ (fun i t => ξ i (δ' i * t)) L →
      Φ δ (Directed.RelSkeinModule.mk o univ _ R A L) =
        Φ δ' (Directed.RelSkeinModule.mk o univ _ R A L)

/-- Joint embeddings are carried along injective linear maps which take a link that respects two
choices of directions to such a link. -/
theorem EmbedJointly.comap (h : EmbedJointly I o ξ' R A V)
    (f : ∀ δ : Fin k → ℝ, Directed.RelSkeinModule o univ (fun i t => ξ i (δ i * t)) R A →ₗ[R]
      Directed.RelSkeinModule o univ (fun i t => ξ' i (δ i * t)) R A)
    (hf : ∀ δ, (∀ i, |δ i| = 1) → Function.Injective (f δ))
    (hL : ∀ δ δ', (∀ i, |δ i| = 1) → (∀ i, |δ' i| = 1) → ∀ L,
      Directed.IsRelLink I univ (fun i t => ξ i (δ i * t)) L →
      Directed.IsRelLink I univ (fun i t => ξ i (δ' i * t)) L → ∃ L',
        Directed.IsRelLink I univ (fun i t => ξ' i (δ i * t)) L' ∧
        Directed.IsRelLink I univ (fun i t => ξ' i (δ' i * t)) L' ∧
        f δ (Directed.RelSkeinModule.mk o univ _ R A L) =
          Directed.RelSkeinModule.mk o univ _ R A L' ∧
        f δ' (Directed.RelSkeinModule.mk o univ _ R A L) =
          Directed.RelSkeinModule.mk o univ _ R A L') :
    EmbedJointly I o ξ R A V := by
  obtain ⟨Φ, hinj, hcom⟩ := h
  refine ⟨fun δ => Φ δ ∘ₗ f δ, fun δ hδ => (hinj δ hδ).comp (hf δ hδ),
    fun δ δ' hδ hδ' L h h' => ?_⟩
  obtain ⟨L', h1, h2, e1, e2⟩ := hL δ δ' hδ hδ' L h h'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e1, e2]
  exact hcom δ δ' hδ hδ' L' h1 h2

/-- Joint embeddings of the relative skein modules do not depend on the directions of the framed
points. -/
theorem EmbedJointly.of_comp_neg (h : EmbedJointly I o (fun i t => ξ i (-t)) R A V) :
    EmbedJointly I o ξ R A V := by
  obtain ⟨Φ, hinj, hcom⟩ := h
  have e : ∀ δ : Fin k → ℝ, (fun (i : Fin k) (t : ℝ) => ξ i (-(-δ i * t))) =
      fun i t => ξ i (δ i * t) := fun δ => by
    funext i t
    rw [neg_mul, neg_neg]
  have key : ∀ δ : Fin k → ℝ, ∃ Ψ : Directed.RelSkeinModule o univ
      (fun i t => ξ i (δ i * t)) R A →ₗ[R] V, ((∀ i, |δ i| = 1) → Function.Injective Ψ) ∧
      ∀ L, Ψ (Directed.RelSkeinModule.mk o univ _ R A L) =
        Φ (fun i => -δ i) (Directed.RelSkeinModule.mk o univ _ R A L) := fun δ => by
    rw [← e δ]
    exact ⟨Φ fun i => -δ i, fun hδ => hinj _ fun i => by rw [abs_neg, hδ], fun L => rfl⟩
  choose Ψ hΨ hΨL using key
  refine ⟨Ψ, hΨ, fun δ δ' hδ hδ' L hL hL' => ?_⟩
  rw [hΨL, hΨL]
  exact hcom _ _ (fun i => by rw [abs_neg, hδ]) (fun i => by rw [abs_neg, hδ']) L
    ((e δ).symm ▸ hL) ((e δ').symm ▸ hL')

/-- Framed points run through in other directions are framed points. -/
theorem isFramedPoints_turn (hξ : IsFramedPoints I univ ξ) (hδ : ∀ i, |δ i| = 1) :
    IsFramedPoints I univ fun i t => ξ i (δ i * t) := by
  have h := isFramedPoints_univ_iff.1 hξ
  have h' := isFramedPoints_univ_iff.1 hξ.comp_neg_univ
  refine isFramedPoints_univ_iff.2 ⟨fun i => ?_, fun i j hij t ht t' ht' =>
    h.2 i j hij _ (sign_mul_mem (hδ i) ht) _ (sign_mul_mem (hδ j) ht')⟩
  rcases eq_or_eq_neg_of_abs_eq (hδ i) with e | e
  · simpa only [e, one_mul] using h.1 i
  · simpa only [e, neg_one_mul] using h'.1 i

/-- Joint embeddings depend on the framed points on `[-1, 1]` only. -/
theorem EmbedJointly.of_eqOn (h : EmbedJointly I o ξ' R A V) (hξ : IsFramedPoints I univ ξ)
    (he : ∀ i, EqOn (ξ i) (ξ' i) (Icc (-1) 1)) : EmbedJointly I o ξ R A V := by
  have he' : ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) → ∀ i,
      EqOn (fun t => ξ i (δ i * t)) (fun t => ξ' i (δ i * t)) (Icc (-1) 1) :=
    fun δ hδ i t ht => he i (sign_mul_mem (hδ i) ht)
  have key : ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) → ∃ f : Directed.RelSkeinModule o univ
      (fun i t => ξ i (δ i * t)) R A →ₗ[R] Directed.RelSkeinModule o univ
      (fun i t => ξ' i (δ i * t)) R A, Function.Injective f ∧
      ∀ L, Directed.IsRelLink I univ (fun i t => ξ i (δ i * t)) L →
        f (Directed.RelSkeinModule.mk o univ _ R A L) =
          Directed.RelSkeinModule.mk o univ _ R A L := fun δ hδ =>
    let ⟨e, he⟩ := exists_linearEquiv_of_eqOn o (isFramedPoints_turn hξ hδ) (he' δ hδ) R A
    ⟨e.toLinearMap, e.injective, he⟩
  choose! f hf hfL using key
  have hL : ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) → ∀ L,
      Directed.IsRelLink I univ (fun i t => ξ i (δ i * t)) L →
      Directed.IsRelLink I univ (fun i t => ξ' i (δ i * t)) L := fun δ hδ L hL =>
    hL.reparam (isFramedPoints_turn hξ hδ) (fun _ => KRel.isEndReparam_id)
      fun i t ht => (he' δ hδ i ht).symm
  exact h.comap f hf fun δ δ' hδ hδ' L h1 h2 =>
    ⟨L, hL δ hδ L h1, hL δ' hδ' L h2, hfL δ hδ L h1, hfL δ' hδ' L h2⟩

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The sub-bands of rectangles turned over are the sub-bands, turned over. -/
theorem subRect_turn (a : Fin m → ℝ × ℝ → W) (ν : Fin m → ℝ × ℝ → ℝ) {σ : Fin m → ℝ}
    (hσ : ∀ j, |σ j| = 1) :
    subRect (fun j p => a j (p.1, σ j * p.2)) (fun j q => σ j * ν j (q.1, σ j * q.2)) =
      fun j p => subRect a ν j (p.1, σ j * p.2) := by
  funext j q
  simp only [subRect, ← mul_assoc, mul_self_eq_one_of_abs_eq_one (hσ j), one_mul]

/-- **Sub-bands of rectangles turned over.**  Let `ν` cut sub-bands out of the rectangles of a
parametrised relative framed link for the directions `δ`.  When some of the rectangles are turned
over, the sub-bands turned over are sub-bands for all directions `δ'`. -/
theorem isSubBandParam_turn (hξ : IsFramedPoints I univ ξ) (hδ : ∀ i, |δ i| = 1)
    (h : IsRelLinkParam I univ (fun i t => ξ i (δ i * t)) b a)
    (hν : IsSubBandParam (fun i t => ξ i (δ i * t)) (fun i t => ξ' i (δ i * t)) a ν)
    {σ : Fin m → ℝ} (hσ : ∀ j, |σ j| = 1) (hδ' : ∀ i, |δ' i| = 1) :
    IsSubBandParam (fun i t => ξ i (δ' i * t)) (fun i t => ξ' i (δ' i * t))
      (fun j p => a j (p.1, σ j * p.2)) fun j q => σ j * ν j (q.1, σ j * q.2) := by
  have hmaps : ∀ j, MapsTo (fun q : ℝ × ℝ => ((q.1, σ j * q.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun j q hq => ⟨hq.1, sign_mul_mem (hσ j) hq.2⟩
  have hsm : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => σ j * ν j (q.1, σ j * q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j =>
    contDiffOn_const.mul ((hν.contDiffOn j).comp (by fun_prop) (hmaps j))
  refine ⟨hsm, fun j q hq => ?_, fun j q hq => sign_mul_mem (hσ j) (hν.mem j _ (hmaps j hq)),
    fun j i i' hii t ht => ?_⟩
  · obtain ⟨s, t⟩ := q
    have h1 := KRel.hasDerivWithinAt_snd_of_rect hq.1
      ((hsm j).differentiableOn (by simp) (s, t) hq)
    have hq' : (s, σ j * t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := hmaps j hq
    have h2 := KRel.hasDerivWithinAt_snd_of_rect hq'.1
      ((hν.contDiffOn j).differentiableOn (by simp) _ hq')
    have h3 : HasDerivWithinAt (fun t => σ j * t) (σ j) (Icc (-1) 1) t := by
      simpa using (hasDerivWithinAt_id t (Icc (-1 : ℝ) 1)).const_mul (σ j)
    have h4 := (HasDerivWithinAt.comp t h2 h3 fun t ht => sign_mul_mem (hσ j) ht).const_mul (σ j)
    rw [(uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t hq.2).eq_deriv _ h1 h4,
      mul_comm _ (σ j), ← mul_assoc, mul_self_eq_one_of_abs_eq_one (hσ j), one_mul]
    exact hν.deriv_pos j _ (hmaps j hq)
  · obtain ⟨l, l', hl⟩ := h.2.2.2.2.2.2.2.1 j
    have hs := mul_self_eq_one_of_abs_eq_one (hσ j)
    have hii' : Joins ξ (fun i => σ j * δ' i) (a j) i i' := fun t ht => by
      have h1 := hii _ (sign_mul_mem (hσ j) ht)
      simp only [← mul_assoc, hs, one_mul] at h1
      exact ⟨h1.1.trans (congrArg _ (by ring)), h1.2.trans (congrArg _ (by ring))⟩
    obtain ⟨⟨rfl, e0⟩, rfl, e1⟩ := Joins.eq hξ hδ
      (fun i => by rw [abs_mul, hσ, hδ', one_mul]) hl hii'
    have h1 := hν.ends j i i' hl _ (sign_mul_mem (hσ j) ht)
    rw [← e0, ← e1] at h1
    have e : ∀ x y : ℝ, σ j * x * -(σ j * y) = x * -y := fun x y => by
      linear_combination (-(x * y)) * hs
    have e' : ∀ x y : ℝ, σ j * x * (σ j * y) = x * y := fun x y => by
      linear_combination (x * y) * hs
    rw [e, e'] at h1
    exact ⟨h1.1.trans (congrArg _ (by ring)), h1.2.trans (congrArg _ (by ring))⟩

variable (I) in
/-- The framed points `ξ'`, sub-arcs of the framed points `ξ`, **can be widened** to `ξ`: every
relative framed link for `ξ'` is isotopic, in two steps, to a sub-band of a link for `ξ`. -/
def CanWiden (ξ ξ' : Fin k → ℝ → W) : Prop :=
  ∀ L', Directed.IsRelLink I univ ξ' L' → ∃ (L₁ : Set W) (n m : ℕ) (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) (ν : Fin m → ℝ × ℝ → ℝ), Directed.RelBandIsotopic I univ ξ' L' L₁ ∧
    Directed.RelBandIsotopic I univ ξ' L₁ (bandSet b ∪ arcSet (subRect a ν)) ∧
    IsRelLinkParam I univ ξ b a ∧ IsSubBandParam ξ ξ' a ν

/-- The reparametrisation of a sub-arc, read in another direction. -/
theorem isSubArcParam_turn {φ : ℝ → ℝ} (hφ : IsSubArcParam φ) {ε : ℝ} (hε : |ε| = 1) :
    IsSubArcParam fun t => ε * φ (ε * t) := by
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
  · simpa only [one_mul] using hφ
  · simpa only [neg_one_mul] using hφ.neg_comp_neg

/-- An increasing reparametrisation of the interval, read in another direction. -/
theorem isEndReparam_turn {τ : ℝ → ℝ} (hτ : KRel.IsEndReparam τ) {ε : ℝ} (hε : |ε| = 1) :
    KRel.IsEndReparam fun t => ε * τ (ε * t) := by
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
  · simpa only [one_mul] using hτ
  · simpa only [neg_one_mul] using hτ.flip

/-- Framed points can be widened to the same framed points run through by other increasing
reparametrisations of the interval. -/
theorem canWiden_of_isEndReparam (hξ : IsFramedPoints I univ ξ) {τ : Fin k → ℝ → ℝ}
    (hτ : ∀ i, KRel.IsEndReparam (τ i)) (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (τ i t)) :
    CanWiden I ξ ξ' := by
  intro L' hL'
  choose ψ hψ hτψ using fun i => (hτ i).exists_inverse
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL'.reparam (hξ.reparam hτ hξ') hψ
    fun i t ht => by rw [hξ' i _ ((hψ i).mapsTo ht), hτψ i t ht]
  obtain ⟨ν, hν, -, hset⟩ := hp.exists_isSubBandParam hξ
    (fun i => ⟨(hτ i).contDiffOn, (hτ i).derivWithin_pos, (hτ i).mapsTo⟩) hξ'
  have hset' := hset fun i => ⟨(hτ i).apply_neg_one, (hτ i).apply_one⟩
  have h := (hν.isRelLinkParam hp hξ).isRelFamily_const.relBandIsotopic
  rw [hset'] at h
  exact ⟨_, n, m, b, a, ν, h, by rwa [hset'], hp, hν⟩

/-- Widening does not depend on the directions of the framed points. -/
theorem CanWiden.of_comp_neg (h : CanWiden I (fun i t => ξ i (-t)) fun i t => ξ' i (-t)) :
    CanWiden I ξ ξ' := by
  intro L' hL'
  obtain ⟨L₁, n, m, b, a, ν, hi, hi', hp, hν⟩ := h L' hL'.comp_neg
  have hi := hi.comp_neg
  have hi' := hi'.comp_neg
  have hp := hp.comp_neg
  have hν := hν.comp_neg
  simp only [neg_neg] at hi hi' hp hν
  refine ⟨L₁, n, m, b, _, _, hi, ?_, hp, hν⟩
  rwa [← arcSet_reverse] at hi'

/-- **Widening a trimmed framed point.**  Let the piece `[c, 1]` of the framed point `ξ i` lie in
the domain of one chart, and let `c < t₃ < 1`.  The framed points with `ξ i` trimmed to its part
below `t₃` can be widened to `ξ`: every link for the trimmed points is isotopic to a collared one,
to which a wing is added. -/
theorem canWiden_trimPoints (o : Manifold.Orientation I W) (hξ : IsFramedPoints I univ ξ)
    (i : Fin k) (x₀ : W) {c t₃ : ℝ} (hc : -1 ≤ c) (hct : c < t₃) (ht₃ : t₃ < 1)
    (hs : ∀ t ∈ Icc c 1, ξ i t ∈ (chartAt H x₀).source) : CanWiden I ξ (trimPoints ξ i t₃) := by
  intro L' hL'
  obtain ⟨G, hG⟩ := exists_isChartCollar hξ i x₀ (hct.trans ht₃) hc le_rfl hs
  have ht₃' : -1 < t₃ := hc.trans_lt hct
  have h0 : 0 < t₃ + 1 := by linarith
  have hξ₁ : IsFramedPoints I univ (trimPoints ξ i t₃) := hξ.trimPoints i ht₃' ht₃.le
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = (c + t₃) / 2 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = (c₁ + t₃) / 2 := ⟨_, rfl⟩
  have hEN := hasEndNormalForm_of_isChartCollar o hξ₁ (hG.trim hct ht₃.le)
    (c₁ := (2 * c₁ - (t₃ - 1)) / (t₃ + 1)) (div_lt_div_of_pos_right (by linarith) h0) ℤ 1 ℤ
  obtain ⟨ε₀, L₁, hε₀, -, hL₁, hi⟩ := hEN.exists_isCollaredLink hξ₁ hL'
  obtain ⟨ε, hε, -, hwl⟩ := hL₁.exists_isWingedLink hξ hc hG.contMDiffOn_collarMap
    (fun q hq => hG.injective_mfderivWithin_collarMap hq) hG.injOn_collarMap
    (fun q hq => hG.collarMap_mem_boundary_iff hξ hq) (fun t ht => hG.collarMap_zero ht)
    (by linarith) (by linarith) (by linarith : c' < t₃) ht₃ hε₀
  obtain ⟨hε4, hcl, hcut⟩ := hwl.relBandIsotopic_cutSet_wingSet hξ₁ hG.injOn_collarMap
    (fun t ht => hG.collarMap_zero ht) (by linarith) (by linarith) (by linarith) (by linarith) ht₃
  obtain ⟨n, m, b, a, j, e, hp, hset, hcA⟩ := hcl
  refine ⟨L₁, n, m, b, a, cutSubBand m j e t₃ (ε / 4), hi, ?_, hp,
    hp.isSubBandParam_cutSubBand hξ hcA.1 ht₃' ht₃.le hε4.1 hε4.2.le⟩
  rw [subRect_cutSubBand _ _ _ hε4.1, hcA.bandSet_union_arcSet_cutParam_cutEdge hp hε4.1 hε4.2
    le_rfl (by linarith) (by linarith) ht₃.le hε4.1 le_rfl, ← hset]
  obtain ⟨n, m, b, a, hb, ha, hp, e0, e1⟩ := hcut
  rw [e0, e1]
  simpa using (IsRelFamily.symm ⟨hb, ha, hp⟩).relBandIsotopic

/-- **Joint embeddings and sub-arcs.**  Let the sub-arcs `ξ i ∘ φ i` of the framed points `ξ` be
such that links which end on them can be widened, for all directions.  Then the relative skein
modules for the framed points embed jointly if and only if those for the sub-arcs do. -/
theorem embedJointly_subArcs_iff (hξ : IsFramedPoints I univ ξ) {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ i, IsSubArcParam (φ i))
    (hW : ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) →
      CanWiden I (fun i t => ξ i (δ i * t)) fun i t => ξ i (φ i (δ i * t))) :
    EmbedJointly I o ξ R A V ↔ EmbedJointly I o (fun i t => ξ i (φ i t)) R A V := by
  have hξ' : IsFramedPoints I univ fun i t => ξ i (φ i t) := hξ.comp_univ hφ
  -- the equivalences which take links to their sub-bands
  have key : ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) → ∃ (e : Directed.RelSkeinModule o univ
      (fun i t => ξ i (δ i * t)) R A →ₗ[R] Directed.RelSkeinModule o univ
      (fun i t => ξ i (φ i (δ i * t))) R A) (f : Directed.RelSkeinModule o univ
      (fun i t => ξ i (φ i (δ i * t))) R A →ₗ[R] Directed.RelSkeinModule o univ
      (fun i t => ξ i (δ i * t)) R A), (∀ x, f (e x) = x) ∧ (∀ x, e (f x) = x) ∧
      ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (ν : Fin m → ℝ × ℝ → ℝ),
        IsRelLinkParam I univ (fun i t => ξ i (δ i * t)) b a →
        IsSubBandParam (fun i t => ξ i (δ i * t)) (fun i t => ξ i (φ i (δ i * t))) a ν →
        e (Directed.RelSkeinModule.mk o univ _ R A (bandSet b ∪ arcSet a)) =
          Directed.RelSkeinModule.mk o univ _ R A (bandSet b ∪ arcSet (subRect a ν)) :=
    fun δ hδ => by
    have h := subBandEquivalent_subArcs_of o R A
      (fun ξ hξ i φ hφ => subBandEquivalent_subArc o R A hξ i hφ) (isFramedPoints_turn hξ hδ)
      fun i => isSubArcParam_turn (hφ i) (hδ i)
    have e : (fun i => (fun t => ξ i (δ i * t)) ∘ fun t => δ i * φ i (δ i * t)) =
        fun i t => ξ i (φ i (δ i * t)) := by
      funext i t
      simp only [Function.comp_apply, ← mul_assoc, mul_self_eq_one_of_abs_eq_one (hδ i), one_mul]
    rw [e] at h
    obtain ⟨e, he⟩ := h
    exact ⟨e.toLinearMap, e.symm.toLinearMap, e.symm_apply_apply, e.apply_symm_apply, he⟩
  choose! e f hfe hef he using key
  -- sub-bands of a link which respects two choices of directions
  have hcom : ∀ δ δ' : Fin k → ℝ, (∀ i, |δ i| = 1) → (∀ i, |δ' i| = 1) →
      ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (ν : Fin m → ℝ × ℝ → ℝ),
      IsRelLinkParam I univ (fun i t => ξ i (δ i * t)) b a →
      IsSubBandParam (fun i t => ξ i (δ i * t)) (fun i t => ξ i (φ i (δ i * t))) a ν →
      Directed.IsRelLink I univ (fun i t => ξ i (δ' i * t)) (bandSet b ∪ arcSet a) →
      Directed.IsRelLink I univ (fun i t => ξ i (φ i (δ' i * t)))
        (bandSet b ∪ arcSet (subRect a ν)) ∧
      e δ' (Directed.RelSkeinModule.mk o univ _ R A (bandSet b ∪ arcSet a)) =
        Directed.RelSkeinModule.mk o univ _ R A (bandSet b ∪ arcSet (subRect a ν)) := by
    intro δ δ' hδ hδ' n m b a ν h hν hL
    obtain ⟨σ, hσ, hj⟩ := exists_turn hξ hδ hδ' h hL
    have h1 := isRelLinkParam_turn hξ hδ h hσ hj
    have hν1 := isSubBandParam_turn (ξ' := fun i t => ξ i (φ i t)) hξ hδ h hν hσ hδ'
    have h2 := he δ' hδ' n m b _ _ h1 hν1
    have h3 := hν1.isRelLinkParam h1 (isFramedPoints_turn hξ hδ')
    rw [subRect_turn _ _ hσ] at h2 h3
    rw [arcSet_turn _ hσ, arcSet_turn _ hσ] at h2
    exact ⟨⟨n, m, b, _, h3, by rw [arcSet_turn _ hσ]⟩, h2⟩
  constructor
  · intro h
    refine h.comap f (fun δ hδ => Function.LeftInverse.injective (hef δ hδ))
      fun δ δ' hδ hδ' L' hL' hL'' => ?_
    obtain ⟨L₁, n, m, b, a, ν, hi, hi', hp, hν⟩ := hW δ hδ L' hL'
    have hj := relBandIsotopic_of_isRelLink hξ' hδ hδ' hi hL''
    have hj' := relBandIsotopic_of_isRelLink hξ' hδ hδ' hi' hj.isRelLink_snd
    -- the widened link respects the directions `δ'` as well
    obtain ⟨σ, hσ, hσj⟩ := exists_turn hξ' hδ hδ'
      (hν.isRelLinkParam hp (isFramedPoints_turn hξ hδ)) hj'.isRelLink_snd
    have h1 := isRelLinkParam_turn hξ hδ hp hσ fun j i i' hii => hσj j i i' fun t ht =>
      ⟨(hii _ (hν.mem j (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩)).1.trans
        (hν.ends j i i' hii t ht).1.symm,
        (hii _ (hν.mem j (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩)).2.trans
        (hν.ends j i i' hii t ht).2.symm⟩
    have hL : Directed.IsRelLink I univ (fun i t => ξ i (δ' i * t)) (bandSet b ∪ arcSet a) :=
      ⟨n, m, b, _, h1, by rw [arcSet_turn _ hσ]⟩
    refine ⟨bandSet b ∪ arcSet a, ⟨n, m, b, a, hp, rfl⟩, hL, ?_, ?_⟩
    · rw [Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A hi,
        Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A hi',
        ← he δ hδ n m b a ν hp hν, hfe δ hδ]
    · rw [Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A hj,
        Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A hj',
        ← (hcom δ δ' hδ hδ' n m b a ν hp hν hL).2, hfe δ' hδ']
  · intro h
    refine h.comap e (fun δ hδ => Function.LeftInverse.injective (hfe δ hδ))
      fun δ δ' hδ hδ' L hL hL' => ?_
    obtain ⟨n, m, b, a, hp, rfl⟩ := hL
    obtain ⟨ν, hν, -, -⟩ := hp.exists_isSubBandParam (isFramedPoints_turn hξ hδ)
      (fun i => isSubArcParam_turn (hφ i) (hδ i)) (ξ' := fun i t => ξ i (φ i (δ i * t)))
      fun i t _ => by
        rw [← mul_assoc, mul_self_eq_one_of_abs_eq_one (hδ i), one_mul]
    obtain ⟨h1, h2⟩ := hcom δ δ' hδ hδ' n m b a ν hp hν hL'
    exact ⟨_, ⟨n, m, b, _, hν.isRelLinkParam hp (isFramedPoints_turn hξ hδ), rfl⟩, h1,
      he δ hδ n m b a ν hp hν, h2⟩

/-- **Joint embeddings and trimmed framed points.**  Let the piece `[c, 1]` of the framed point
`ξ i` lie in the domain of one chart, and let `c < t₃ < 1`.  The relative skein modules for all
directions of the framed points `ξ` embed jointly in `V` if and only if those for the framed points
with `ξ i` trimmed to its part below `t₃` do. -/
theorem embedJointly_trimPoints_iff (hξ : IsFramedPoints I univ ξ) (i : Fin k) (x₀ : W) {c t₃ : ℝ}
    (hc : -1 ≤ c) (hct : c < t₃) (ht₃ : t₃ < 1)
    (hs : ∀ t ∈ Icc c 1, ξ i t ∈ (chartAt H x₀).source) :
    EmbedJointly I o ξ R A V ↔ EmbedJointly I o (trimPoints ξ i t₃) R A V := by
  have ht₃' : -1 < t₃ := hc.trans_lt hct
  have h1 : ∀ δ : Fin k → ℝ, (∀ j, |δ j| = 1) → δ i = 1 → CanWiden I (fun j t => ξ j (δ j * t))
      fun j t => ξ j (Function.update (fun _ t => t) i (edgeMap t₃) j (δ j * t)) := by
    intro δ hδ hi
    have h := canWiden_trimPoints o (isFramedPoints_turn hξ hδ) i x₀ hc hct ht₃
      fun t ht => by rw [hi, one_mul]; exact hs t ht
    have e : trimPoints (fun j t => ξ j (δ j * t)) i t₃ =
        fun j t => ξ j (Function.update (fun _ t => t) i (edgeMap t₃) j (δ j * t)) := by
      funext j t
      by_cases hj : j = i
      · subst hj
        rw [trimPoints_self, Function.update_self, hi, one_mul, one_mul]
      · rw [trimPoints_of_ne _ hj, Function.update_of_ne hj]
    rwa [e] at h
  have e : trimPoints ξ i t₃ =
      fun j t => ξ j (Function.update (fun _ t => t) i (edgeMap t₃) j t) := by
    funext j t
    exact update_comp_apply ξ i _ j t
  rw [e]
  refine embedJointly_subArcs_iff hξ (isSubArcParam_update i (isSubArcParam_edgeMap ht₃' ht₃.le))
    fun δ hδ => ?_
  rcases eq_or_eq_neg_of_abs_eq (hδ i) with hi | hi
  · exact h1 δ hδ hi
  · have h := h1 (fun j => -δ j) (fun j => by rw [abs_neg, hδ]) (by rw [hi, neg_neg])
    refine CanWiden.of_comp_neg ?_
    simpa only [neg_mul, mul_neg] using h

/-- **Joint embeddings and sub-arcs of one framed point.**  The relative skein modules for all
directions of the framed points `ξ` embed jointly in `V` if and only if those for the framed points
with `ξ i` replaced by a sub-arc do. -/
theorem embedJointly_subArc_iff (hξ : IsFramedPoints I univ ξ) (i : Fin k) {φ : ℝ → ℝ}
    (hφ : IsSubArcParam φ) :
    EmbedJointly I o ξ R A V ↔ EmbedJointly I o (Function.update ξ i (ξ i ∘ φ)) R A V := by
  have hneg : ∀ ξ : Fin k → ℝ → W, EmbedJointly I o ξ R A V ↔
      EmbedJointly I o (fun i t => ξ i (-t)) R A V := fun ξ =>
    ⟨fun h => EmbedJointly.of_comp_neg (by simpa only [neg_neg] using h), fun h => h.of_comp_neg⟩
  refine rel_subArc_of_trim (I := I)
    (r := fun ξ ξ' => EmbedJointly I o ξ R A V ↔ EmbedJointly I o ξ' R A V)
    (fun _ _ _ h h' => h.trans h') (fun ξ ξ' h => (hneg ξ).trans (h.trans (hneg ξ').symm))
    (fun ξ hξ i τ hτ => ?_)
    (fun ξ hξ i x₀ c t₃ hc hct ht₃ hs => embedJointly_trimPoints_iff hξ i x₀ hc hct ht₃ hs) hξ i hφ
  have hτ' := isEndReparam_update i hτ
  have e : (Function.update ξ i fun t => ξ i (τ t)) =
      fun j t => ξ j (Function.update (fun _ t => t) i τ j t) := by
    funext j t
    exact update_comp_apply ξ i τ j t
  rw [e]
  exact embedJointly_subArcs_iff hξ (fun j => (hτ' j).isSubArcParam) fun δ hδ =>
    canWiden_of_isEndReparam (isFramedPoints_turn hξ hδ) (fun j => isEndReparam_turn (hτ' j) (hδ j))
      fun j t _ => by rw [← mul_assoc, mul_self_eq_one_of_abs_eq_one (hδ j), one_mul]

end FurtherNotions.LinkDirections
