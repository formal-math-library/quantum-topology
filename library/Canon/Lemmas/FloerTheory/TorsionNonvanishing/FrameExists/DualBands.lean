/-
Bands about dual circles which hold all crossings of the circles they are dual to.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Position
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.CrossingBands
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.RadiusSlide
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.StripComplement
import Canon.Lemmas.FloerAnalysis.INV.CrossingSlide

/-!
# Dual bands with all crossings in the middle

Let the circles `μ` be dual to some circles of a system `b`.  There are bands about them, after
slides along their partners in `b`, whose middles hold all crossings of these partners with a second
system, and whose closed middles together with `b` do not separate the surface.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_crossingBands`: the bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery FloerTheory.GradingAgreement
open FloerAnalysis.Isotopy (IsBand bandDeriv)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d k : ℕ} {a b : Fin d → Circle → S} {μ : Fin k → Circle → S} {z : S}

/-- Disjoint bands about disjoint circles, off a closed set. -/
theorem exists_curveBands {c : Fin k → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcd : Pairwise (onFun Disjoint (range ∘ c))) {K : Set S} (hK : IsClosed K)
    (hcK : ∀ i, Disjoint (range (c i)) K) :
    ∃ G : Fin k → ℝ × ℝ → S, (∀ i, IsBand (G i)) ∧ (∀ i s, G i (s, 0) = c i (Circle.exp s)) ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ K) ∧
      ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j := by
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hc hcd
  refine Isotopy.exists_isBand (γ := fun i θ => c i (Circle.exp θ))
    (fun i => (hc i).contMDiff.comp contMDiff_circleExp)
    (fun i θ => by simp only [Circle.periodic_exp θ])
    (fun i s => RegionIndex.curveVelocity_comp_exp (hfam.contMDiff i) s ▸
      hfam.velocity_ne_zero _ _)
    (fun i s t e => ?_) (fun i j hij => ?_) hK fun i => ?_
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective _ e)
    exact ⟨m, by linarith⟩
  · simp only [← comp_def (c _), Circle.exp_surjective.range_comp]
    exact hcd hij
  · simp only [← comp_def (c _), Circle.exp_surjective.range_comp]
    exact hcK i

/-- Disjoint bands about some circles of a system, off a closed set. -/
theorem exists_familyBands (hb : IsAttachingFamily b z) (idx : Fin k ↪ Fin d) {K : Set S}
    (hK : IsClosed K) (hbK : ∀ i, Disjoint (range (b (idx i))) K) :
    ∃ G : Fin k → ℝ × ℝ → S, (∀ i, IsBand (G i)) ∧
      (∀ i s, G i (s, 0) = b (idx i) (Circle.exp s)) ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ K) ∧
      ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j :=
  exists_curveBands (fun i => hb.1 (idx i)) (fun _ _ h => hb.2.1 (idx.injective.ne h)) hK hbK

/-- Bands about circles dual to some circles of a system, in which the circles they are dual to are
the radii at the angle zero. -/
theorem exists_radiusBands (hb : IsAttachingFamily b z) (idx : Fin k ↪ Fin d)
    (hμ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (μ i))
    (hμd : Pairwise (onFun Disjoint (range ∘ μ))) (hd : IsDualPair (b ∘ idx) μ)
    (hbμ : ∀ i, ∀ j ∉ range idx, Disjoint (range (b j)) (range (μ i))) {K : Set S}
    (hK : IsClosed K) (hμK : ∀ i, Disjoint (range (μ i)) K) :
    ∃ G : Fin k → ℝ × ℝ → S, (∀ i, IsBand (G i)) ∧
      (∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ K) ∧
      (∀ i (p : ℝ × ℝ) j, |p.2| < 1 → G i p ∈ range (b j) → j = idx i) ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 →
        (G i p ∈ range (b (idx i)) ↔ ∃ l : ℤ, p.1 = l * (2 * π))) ∧
      ∀ i, (range fun s => G i (s, 0)) = range (μ i) := by
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hμ hμd
  have hdisj i j (hj : j ≠ idx i) : Disjoint (range (b j)) (range (μ i)) := by
    by_cases h : j ∈ range idx
    · obtain ⟨l, rfl⟩ := h
      exact hd.disjoint l i fun h => hj (congrArg idx h)
    · exact hbμ i j h
  obtain ⟨G₁, hG₁, hG₁0, hG₁K, hG₁d⟩ := exists_curveBands hμ hμd hK hμK
  have hcore : ∀ i, graphCircle (G₁ i) 0 = μ i := fun i => funext fun u => by
    obtain ⟨s, rfl, e⟩ := exists_graphCircle_zero_eq (hG₁ i) u
    rw [e, hG₁0]
  have key : ∀ i, ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ G₂ : ℝ × ℝ → S, IsBand G₂ ∧
      (∀ s, G₂ (s, 0) = G₁ i (s, 0)) ∧
      (∃ σ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s t, σ (s + 2 * π, t) = σ (s, t) + 2 * π) ∧
        (∀ s, σ (s, 0) = s) ∧ ∀ p : ℝ × ℝ, |p.2| < 1 → G₂ p = G₁ i (σ p, η * p.2)) ∧
      IsRadialFamily G₂ b fun j => {s | G₁ i (s, 0) ∈ range (b j)} := fun i =>
    (hG₁ i).exists_straighten hb.1
      (fun j l s hj hl => by
        by_contra h
        exact disjoint_left.1 (hb.2.1 h) hj hl)
      fun j u s e => by
        rw [← velocity_graphCircle_zero (hG₁ i), hcore]
        have e' : b j u = μ i (Circle.exp s) := e.trans (hG₁0 i s)
        obtain rfl : j = idx i := by
          by_contra hj
          exact disjoint_left.1 (hdisj i j hj) ⟨u, e'⟩ (mem_range_self _)
        exact hd.transverse.crosses i i u (Circle.exp s) e'
  choose η hη hη1 G₂ hG₂ hG₂0 hσ hrad using key
  choose σ hσ hσ2 hσ0 hG₂σ using hσ
  choose p hp using hd.meet_once
  have hmem : ∀ i, ∃ s₀, μ i (Circle.exp s₀) = p i := fun i => by
    obtain ⟨-, u, hu⟩ := (hp i).symm.subset rfl
    obtain ⟨s₀, rfl⟩ := Circle.exp_surjective u
    exact ⟨s₀, hu⟩
  choose s₀ hs₀ using hmem
  have hiff : ∀ i j s, G₁ i (s, 0) ∈ range (b j) ↔ j = idx i ∧ ∃ l : ℤ, s = s₀ i + l * (2 * π) := by
    intro i j s
    rw [hG₁0]
    refine ⟨fun h => ?_, ?_⟩
    · obtain rfl : j = idx i := by
        by_contra hj
        exact disjoint_left.1 (hdisj i j hj) h (mem_range_self _)
      have e : μ i (Circle.exp s) ∈ ({p i} : Set S) := (hp i).subset ⟨h, mem_range_self _⟩
      obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (hfam.injective i (e.trans (hs₀ i).symm))
      exact ⟨rfl, l, hl⟩
    · rintro ⟨rfl, l, rfl⟩
      rw [Circle.exp_eq_exp.2 ⟨l, rfl⟩, hs₀]
      exact ((hp i).symm.subset rfl).1
  have hGr : ∀ i (q : ℝ × ℝ) j, |q.2| < 1 → (G₂ i (q.1 + s₀ i, q.2) ∈ range (b j) ↔
      j = idx i ∧ ∃ l : ℤ, q.1 = l * (2 * π)) := fun i q j hq => by
    rw [(hrad i).mem_iff j (q.1 + s₀ i, q.2) hq, mem_ofPred_eq, hiff]
    exact and_congr_right fun _ => exists_congr fun l => by constructor <;> intro h <;> linarith
  have hsmall : ∀ i (t : ℝ), |t| < 1 → |η i * t| < 1 := fun i t ht =>
    abs_mul_lt (hη i) (hη1 i).le ht
  refine ⟨fun i q => G₂ i (q.1 + s₀ i, q.2), fun i => INV.isBand_shift (hG₂ i) _,
    fun i j q q' hq hq' e => ?_, fun i q hq => ?_, fun i q j hq h => ((hGr i q j hq).1 h).1,
    fun i q hq => (hGr i q (idx i) hq).trans (and_iff_right rfl), fun i => ?_⟩
  · simp only [hG₂σ i (q.1 + s₀ i, q.2) hq, hG₂σ j (q'.1 + s₀ j, q'.2) hq'] at e
    exact hG₁d i j (σ i (q.1 + s₀ i, q.2), η i * q.2) (σ j (q'.1 + s₀ j, q'.2), η j * q'.2)
      (hsmall i _ hq) (hsmall j _ hq') e
  · dsimp only
    rw [hG₂σ i (q.1 + s₀ i, q.2) hq]
    exact hG₁K i (σ i (q.1 + s₀ i, q.2), η i * q.2) (hsmall i _ hq)
  · simp only [hG₂0, hG₁0]
    exact ((Circle.exp_surjective.comp (Equiv.addRight (s₀ i)).surjective).range_comp (μ i))

/-- **Dual bands with all crossings in the middle**, with cores isotopic to given dual circles and
off a given point. -/
theorem exists_crossingBands [ConnectedSpace S] (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (idx : Fin k ↪ Fin d)
    (hμ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (μ i))
    (hμd : Pairwise (onFun Disjoint (range ∘ μ))) (hd : IsDualPair (b ∘ idx) μ)
    (hbμ : ∀ i, ∀ j ∉ range idx, Disjoint (range (b j)) (range (μ i))) (hμz : z ∉ circleSet μ)
    (hμab : Disjoint (circleSet a ∩ circleSet b) (circleSet μ)) {z' : S} (hbz' : z' ∉ circleSet b)
    (hμz' : z' ∉ circleSet μ) :
    ∃ G, IsCrossingBands a b z idx (4 / 5) G ∧ (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ z') ∧
      IsPreconnected (circleSet b ∪ ⋃ i, G i '' (univ ×ˢ Icc (-(9 / 10)) (9 / 10)))ᶜ ∧
      ∀ i, ∃ f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, Manifold.IsSmoothlyIsotopicRefl f ∧
        f '' range (μ i) = range fun s => G i (s, 0) := by
  classical
  have hcl : ∀ {c : Fin d → Circle → S}, IsAttachingFamily c z → IsClosed (circleSet c) :=
    fun hc => isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hc.1 i).isEmbedding.continuous).isClosed
  obtain ⟨G₁, hG₁, hG₁d, hG₁K, hG₁j, hG₁r, hG₁μ⟩ := exists_radiusBands hb idx hμ hμd hd hbμ
    (K := {z, z'} ∪ circleSet a ∩ circleSet b)
    ((toFinite {z, z'}).isClosed.union ((hcl ha).inter (hcl hb))) fun i => by
      rw [disjoint_union_right, disjoint_insert_right, disjoint_singleton_right]
      exact ⟨⟨fun h => hμz (mem_iUnion_of_mem _ h), fun h => hμz' (mem_iUnion_of_mem _ h)⟩,
        (hμab.mono_right (subset_iUnion (fun l => range (μ l)) _)).symm⟩
  set G₀ : Fin k → ℝ × ℝ → S := fun i p => G₁ i (p.1, 1 / 2 * p.2) with hG₀'
  have hG₀ : ∀ i, IsBand (G₀ i) := fun i => isBand_scale (hG₁ i) (by norm_num) (by norm_num)
  have hhalf : ∀ {t : ℝ}, |t| < 1 → |1 / 2 * t| < 1 := fun ht =>
    abs_mul_lt (by norm_num) (by norm_num) ht
  have hG₀r : ∀ i (p : ℝ × ℝ), |p.2| < 1 →
      (G₀ i p ∈ range (b (idx i)) ↔ ∃ l : ℤ, p.1 = l * (2 * π)) := fun i p hp =>
    hG₁r i (p.1, 1 / 2 * p.2) (hhalf hp)
  -- the bands about the circles to be wound
  set M : Fin k → Set S := fun i => G₁ i '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)) with hM
  have hG₀M : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G₀ i p ∈ M i := fun i p hp => by
    refine ⟨(p.1, 1 / 2 * p.2), ⟨mem_univ _, ?_, ?_⟩, rfl⟩ <;>
      linarith [(abs_lt.1 hp).1, (abs_lt.1 hp).2]
  obtain ⟨H₁, hH₁, hH₁0, hH₁K, hH₁d⟩ := exists_familyBands hb idx
    (K := {z, z'} ∪ ⋃ j ∈ {j | j ∉ range idx}, range (b j))
    ((toFinite {z, z'}).isClosed.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_range (hb.1 j).isEmbedding.continuous).isClosed))
    fun i => by
      simp only [disjoint_union_right, disjoint_insert_right, disjoint_singleton_right,
        disjoint_iUnion_right]
      exact ⟨⟨fun h => hb.2.2.2 (mem_iUnion_of_mem _ h), fun h => hbz' (mem_iUnion_of_mem _ h)⟩,
        fun j hj => hb.2.1 fun e => hj ⟨i, e⟩⟩
  have hH₁c : ∀ i, (range fun s => H₁ i (s, 0)) = range (b (idx i)) := fun i => by
    simp only [hH₁0]
    exact Circle.exp_surjective.range_comp _
  have hthin : ∀ i, ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧ ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      H₁ i (p.1, w * p.2) ∉ ⋃ l ∈ {l | l ≠ i}, M l := fun i => by
    obtain ⟨w, hw, hw1, h⟩ := exists_strips_notMem (B := fun _ : Fin 1 => H₁ i)
      (fun _ => hH₁ i)
      ((Set.toFinite {l | l ≠ i}).isClosed_biUnion fun l _ => (hG₁ l).isClosed_image_middle)
      one_pos fun _ s h => by
        obtain ⟨l, hl, q, ⟨-, hq⟩, e⟩ := mem_iUnion₂.1 h
        exact hl (idx.injective (hG₁j l q (idx i) ((abs_le.2 hq).trans_lt one_half_lt_one)
          (e ▸ hH₁c i ▸ mem_range_self s)).symm)
    exact ⟨w, hw, hw1, fun p hp => h 0 p hp⟩
  choose w hw hw1 hwM using hthin
  have hlift : ∀ i, ∃ (H : ℝ × ℝ → S) (u : ℝ → ℝ), IsBand H ∧
      (∀ p, ∃ q : ℝ × ℝ, q.2 = p.2 ∧ H p = H₁ i (q.1, w i * q.2)) ∧
      (range fun s => H (s, 0)) = range (b (idx i)) ∧ ContinuousOn u (Ioo (-1) 1) ∧
      StrictMonoOn u (Ioo (-1) 1) ∧ ∀ t ∈ Ioo (-1 : ℝ) 1, H (u t, 0) = G₀ i (0, t) := fun i => by
    have e : (range fun s => H₁ i (s, w i * 0)) = range (b (idx i)) := by
      simp only [mul_zero]
      exact hH₁c i
    obtain ⟨H, u, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_increasingLift (hG₀ i)
      (isBand_scale (hH₁ i) (hw i) ((hw1 i).trans (by norm_num))) fun t ht => by
        obtain ⟨s, hs⟩ : G₀ i (0, t) ∈ range fun s => H₁ i (s, w i * 0) :=
          e ▸ (hG₀r i (0, t) ht).2 ⟨0, by simp⟩
        exact ⟨s, hs⟩
    exact ⟨H, u, h₁, h₂, h₃.trans e, h₄, h₅, h₆⟩
  choose H u hH hHq hHc huc hu hueq using hlift
  have hwsmall : ∀ i (t : ℝ), |t| < 1 → |w i * t| < 1 := fun i t ht =>
    abs_mul_lt (hw i) ((hw1 i).trans (by norm_num)) ht
  have hHd : ∀ i l (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → H i p = H l q → i = l := by
    intro i l p q hp hq e
    obtain ⟨p', hp', ep⟩ := hHq i p
    obtain ⟨q', hq', eq⟩ := hHq l q
    exact hH₁d i l (p'.1, w i * p'.2) (q'.1, w l * q'.2) (hwsmall i _ (hp' ▸ hp))
      (hwsmall l _ (hq' ▸ hq)) (ep.symm.trans (e.trans eq))
  have hHG : ∀ i l (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → H i p = G₀ l q → l = i := by
    intro i l p q hp hq e
    by_contra hl
    obtain ⟨p', hp', ep⟩ := hHq i p
    exact hwM i p' (hp' ▸ hp.le) (mem_biUnion hl (ep ▸ e ▸ hG₀M l q hq))
  have hHbase : ∀ i (p : ℝ × ℝ), |p.2| < 1 →
      H i p ∉ ({z, z'} : Set S) ∪ ⋃ j ∈ {j | j ∉ range idx}, range (b j) := fun i p hp => by
    obtain ⟨p', hp', ep⟩ := hHq i p
    rw [ep]
    exact hH₁K i (p'.1, w i * p'.2) (hwsmall i _ (hp' ▸ hp))
  have hHj : ∀ i (p : ℝ × ℝ) j, |p.2| < 1 → H i p ∈ range (b j) → j = idx i := by
    intro i p j hp h
    by_cases hj : j ∈ range idx
    · obtain ⟨l, rfl⟩ := hj
      rw [← hHc l] at h
      obtain ⟨s, hs⟩ := h
      rw [hHd l i (s, 0) p (by simp) hp hs]
    · exact absurd (mem_union_right {z, z'} (mem_biUnion (show j ∈ {j | j ∉ range idx} from hj) h))
        (hHbase i p hp)
  -- the slides
  choose ψ u' hψi hψout hψH hψc hu'c hu' hu'eq hψcov using fun i =>
    exists_radiusSlide (hG₀ i) (hH i) (huc i) (hu i) (hueq i)
      (r := 4 / 5) (by norm_num) (by norm_num)
  have hψz : ∀ i, ψ i z = z := fun i => hψout i z fun p hp e =>
    hHbase i p hp (Or.inl (Or.inl e))
  have hψz' : ∀ i, ψ i z' = z' := fun i => hψout i z' fun p hp e =>
    hHbase i p hp (Or.inl (Or.inr e))
  have hψb : ∀ i j, ψ i '' range (b j) = range (b j) := fun i j => by
    rcases eq_or_ne j (idx i) with rfl | hj
    · rw [← hHc i]
      exact hψc i
    · exact EqOn.image_eq_self fun x hx => hψout i x fun p hp e => hj (hHj i p j hp (e ▸ hx))
  set G : Fin k → ℝ × ℝ → S := fun i => ψ i ∘ G₀ i with hG
  have hG₀eq : ∀ i (p : ℝ × ℝ) j, |p.2| < 1 →
      (G i p ∈ range (b j) ↔ G₀ i p ∈ range (b j)) := fun i p j hp => by
    conv_lhs => rw [← hψb i j]
    exact (ψ i).injective.mem_set_image
  have hpos : ∀ i (p : ℝ × ℝ), |p.2| < 1 →
      (∃ q : ℝ × ℝ, |q.2| < 1 ∧ G i p = H i q) ∨ G i p = G₀ i p := fun i p hp => by
    by_cases h : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ H i q = G₀ i p
    · obtain ⟨q, hq, e⟩ := h
      obtain ⟨q', hq', e'⟩ := hψH i q hq
      exact Or.inl ⟨q', hq', by show ψ i (G₀ i p) = _; rw [← e, e']⟩
    · push Not at h
      exact Or.inr (hψout i _ h)
  have hGC : IsCrossingBands a b z idx (4 / 5) G := by
    refine ⟨fun i => ⟨(ψ i).contMDiff.comp (hG₀ i).contMDiff,
        fun s t => congrArg (ψ i) ((hG₀ i).periodic s t),
        fun p hp => ((hG₀ i).isLocalDiffeomorphAt p hp).comp _ _
          ((ψ i).isLocalDiffeomorph _),
        fun p q hp hq e => (hG₀ i).injective p q hp hq ((ψ i).injective e)⟩,
      fun i l p q hp hq e => ?_, fun i p hp e => ?_, fun i p j hp h => ?_, fun i p hp => ?_,
      fun i x hx => ?_⟩
    · rcases hpos i p hp with ⟨p', hp', ep⟩ | ep <;> rcases hpos l q hq with ⟨q', hq', eq⟩ | eq
      · exact hHd i l p' q' hp' hq' (ep.symm.trans (e.trans eq))
      · exact (hHG i l p' q hp' hq (ep.symm.trans (e.trans eq))).symm
      · exact hHG l i q' p hq' hp (eq.symm.trans (e.symm.trans ep))
      · exact hG₁d i l (p.1, 1 / 2 * p.2) (q.1, 1 / 2 * q.2) (hhalf hp) (hhalf hq)
          (ep.symm.trans (e.trans eq))
    · exact hG₁K i (p.1, 1 / 2 * p.2) (hhalf hp)
        (Or.inl (Or.inl ((ψ i).injective (e.trans (hψz i).symm))))
    · exact hG₁j i (p.1, 1 / 2 * p.2) j (hhalf hp) ((hG₀eq i p j hp).1 h)
    · exact (hG₀eq i p _ hp).trans (hG₀r i p hp)
    · obtain ⟨t, ht, e⟩ := hψcov i x (hHc i ▸ hx.1) fun t ht e => hG₁K i (0, 1 / 2 * t)
        (hhalf (ht.trans_lt (by norm_num)))
          (Or.inr (show G₀ i (0, t) ∈ circleSet a ∩ circleSet b from
          e.symm ▸ ⟨hx.2, mem_iUnion_of_mem _ hx.1⟩))
      exact ⟨t, ht, e.symm⟩
  have hGz' : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ z' := fun i p hp e =>
    hG₁K i (p.1, 1 / 2 * p.2) (hhalf hp)
      (Or.inl (Or.inr ((ψ i).injective (e.trans (hψz' i).symm))))
  refine ⟨G, hGC, hGz', ?_, fun i => ⟨ψ i, hψi i, ?_⟩⟩
  swap
  · rw [← hG₁μ i, ← range_comp]
    simp [hG, hG₀', comp_def]
  -- the closed middles are cut away one after another
  suffices h : ∀ s : Finset (Fin k), IsPreconnected
      (circleSet b ∪ ⋃ i ∈ s, G i '' (univ ×ˢ Icc (-(9 / 10)) (9 / 10)))ᶜ by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using hb.2.2.1
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, union_comm (G i '' _), ← union_assoc]
    refine isPreconnected_diff_strip (hGC.isBand i) (hH i) ih (fun p hp => ⟨?_, fun h => ?_⟩)
      (fun x => Or.inl (mem_iUnion_of_mem (idx i) (hHc i ▸ mem_range_self x)))
      (fun p hp => ?_) (hu'c i) (hu' i) (hu'eq i) (by norm_num) (by norm_num)
    · rintro (h | h)
      · exact (hGC.mem_circleSet_iff hp).1 h
      · obtain ⟨l, hl, q, ⟨-, hq⟩, e⟩ := mem_iUnion₂.1 h
        exact absurd (hGC.disjoint l i q p ((abs_le.2 hq).trans_lt (by norm_num)) hp e ▸ hl) hi
    · exact Or.inl ((hGC.mem_circleSet_iff hp).2 h)
    · rintro (h | h)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        obtain rfl := hHj i p j hp hj
        rw [← hHc i] at hj
        obtain ⟨x, hx⟩ := hj
        exact ((hH i).injective p (x, 0) hp (by simp) hx.symm).1
      · obtain ⟨l, hl, q, ⟨-, hq⟩, e⟩ := mem_iUnion₂.1 h
        have hli : l ≠ i := fun h => hi (h ▸ hl)
        have hq1 : |q.2| < 1 := (abs_le.2 hq).trans_lt (by norm_num)
        rcases hpos l q hq1 with ⟨q', hq', eq⟩ | eq
        · exact absurd (hHd l i q' p hq' hp (eq.symm.trans e)) hli
        · exact absurd (hHG i l p q hp hq1 (e.symm.trans eq)) hli

end FloerTheory.TorsionNonvanishing

end
