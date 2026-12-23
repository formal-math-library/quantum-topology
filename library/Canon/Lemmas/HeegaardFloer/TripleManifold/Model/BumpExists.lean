/-
Bump functions about the sheets of a family of paths of tuples.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.BumpFields
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Meeting
import Mathlib.Topology.UrysohnsLemma

/-!
# Bump functions about the sheets

The sheets of a family of paths of tuples are closed and disjoint from the parts of the handlebodies
where the fields along the rays are not defined, so there are bump functions about them.

## Main result

* `FloerAnalysis.TripleManifold.exists_isBumpFamily`: the bump functions.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.IsRayChart

variable {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] {k : S × ℝ → V}
  {w : ∀ y : V, TangentSpace (𝓡 3) y} {K : Set S} {c : V} {n : ℕ}
  {e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))} {p : S}

/-- The zero does not lie on the end. -/
theorem center_notMem_range (h : IsRayChart k w K c n e) (hk : IsInducing k) (hp : p ∈ K) :
    c ∉ range k := by
  rintro ⟨q, rfl⟩
  have h1 : Tendsto (fun t => Real.exp t • e (k (p, 0))) atBot (𝓝 (e (k q))) := by
    rw [h.apply_center]
    simpa using Real.tendsto_exp_atBot.smul_const (e (k (p, 0)))
  have h2 : Tendsto (fun t => k (p, t)) atBot (𝓝 (k q)) := by
    have h3 := (e.tendsto_symm h.mem_source).comp h1
    refine h3.congr' ((eventually_le_atBot 1).mono fun t ht => ?_)
    exact (congrArg e.symm (h.apply_end p hp t ht).symm).trans
      (e.left_inv (h.end_mem_source p hp t ht))
  have h4 : Tendsto (fun t : ℝ => (p, t)) atBot (𝓝 q) := hk.tendsto_nhds_iff.2 h2
  exact not_tendsto_nhds_of_tendsto_atBot tendsto_id q.2 ((continuous_snd.tendsto q).comp h4)

/-- The rays are compact. -/
theorem isCompact_ray (h : IsRayChart k w K c n e) (hk : Continuous k) (hp : p ∈ K) :
    IsCompact (ray e (e (k (p, 0)))) :=
  isCompact_Icc.image_of_continuousOn ((h.continuousOn_ray hk).comp
    (f := fun t : ℝ => (t, p)) (by fun_prop) fun _ ht => ⟨ht, hp⟩)

/-- A point of a ray that lies on the end lies on the trajectory. -/
theorem eq_of_mem_ray (h : IsRayChart k w K c n e) (hk : IsEmbedding k) (hp : p ∈ K)
    {q : S × ℝ} (hq : k q ∈ ray e (e (k (p, 0)))) : q.1 = p ∧ q.2 ≤ 0 := by
  rcases (h.mem_ray_iff hp).1 hq with h1 | ⟨t, ht, h1⟩
  · exact (h.center_notMem_range hk.isInducing hp ⟨q, h1⟩).elim
  · exact hk.injective h1 ▸ ⟨rfl, ht⟩

end Manifold3.IsRayChart

namespace FloerAnalysis.TripleManifold

open Manifold3

variable {S : Type} {V : Fin 3 → Type} [∀ i, TopologicalSpace (V i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)] {X : Type} [TopologicalSpace X]
  [CompactSpace X] [T2Space X] {k : ∀ i, S × ℝ → V i} {j : ∀ i, unitInterval × V i → X}
  [∀ i, IsManifold (𝓡 3) ∞ (V i)] [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {f : ℂ × S → X} {d : ℕ} {g : Fin 3 → Fin d → Circle → S} {z : S}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)}
  {w : ∀ i, ∀ y : V i, TangentSpace (𝓡 3) y} {c : Option (Fin d) → V 0}
  {e : ∀ i, Option (Fin d) → OpenPartialHomeomorph (V i) (EuclideanSpace ℝ (Fin 3))}
  {Ω₁ : Option (Fin d) → Set (V 1)} {Ω₂ : Option (Fin d) → Set (V 2)}
  {U₁ : Option (Fin d) → ∀ y : V 1, TangentSpace (𝓡 3) y}
  {U₂ : Option (Fin d) → ∀ y : V 2, TangentSpace (𝓡 3) y} {θ₀ θ₁ : Fin d → Circle}

/-- **Bump functions about the sheets exist**, and vanish off a given neighbourhood of them. -/
theorem exists_isBumpFamily (h : IsGluing k j f)
    (hV : ∀ i, IsOpenHandlebody oS (oV i) (g i) (k i)) (hg : ∀ i, Continuous (g 0 i))
    (h₀ : IsHandlebodyField (g 0) z (k 0) (w 0) c (e 0))
    (h₁ : IsMeeting (k 0) (k 1) (w 1) (e 0) (pointedTuple (g 0) z θ₀) (e 1) Ω₁ U₁)
    (h₂ : IsMeeting (k 0) (k 2) (w 2) (e 0) (pointedTuple (g 0) z θ₁) (e 2) Ω₂ U₂)
    (θ : C(unitInterval × unitInterval, Fin d → Circle))
    (hθ : ∀ s, θ (s, 0) = θ₀ ∧ θ (s, 1) = θ₁) {O : Set X} (hO : IsOpen O)
    (hOs : ∀ s i, sheet k j e (fun r => pointedTuple (g 0) z (θ (s, r))) i ⊆ O) :
    ∃ G : Option (Fin d) → unitInterval → X → ℝ,
      IsBumpFamily k j e Ω₁ Ω₂ (fun s r => pointedTuple (g 0) z (θ (s, r))) G ∧
        ∀ i s, ∀ x ∉ O, G i s x = 0 := by
  have hk (i : Fin 3) : IsOpenEmbedding (k i) :=
    (hV i).isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective (hV i).injective
  have hj (i : Fin 3) : Continuous (j i) := (h.isOpenEmbedding i).continuous
  have hji (i : Fin 3) : Injective (j i) := (h.isOpenEmbedding i).injective
  let core (i : Fin 3) : Set (V i) := (k i '' (univ ×ˢ Ioi 0))ᶜ
  suffices H : ∀ i, ∃ F : C(unitInterval × X, ℝ), (∀ q, F q ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, ∀ x ∈ sheet k j e (fun r => pointedTuple (g 0) z (θ (s, r))) i, F (s, x) = 1) ∧
      (∀ s r, ∀ y ∈ core 0, (s, j 0 (r, y)) ∈ tsupport F → y ∈ (e 0 i).source) ∧
      (∀ s, ∀ y ∈ core 1, (s, j 1 (1, y)) ∈ tsupport F → y ∈ Ω₁ i) ∧
      (∀ s, ∀ y ∈ core 2, (s, j 2 (0, y)) ∈ tsupport F → y ∈ Ω₂ i) ∧
      ∀ s, ∀ x ∉ O, F (s, x) = 0 by
    choose F h1 h2 h3 h4 h5 h6 using H
    exact ⟨fun i s x => F i (s, x),
      ⟨fun i => (F i).continuous, fun i s x => h1 i _, h2, h3, h4, h5⟩, h6⟩
  intro i
  -- the points of the tuples with the number `i`
  let P (q : unitInterval × unitInterval) : S := pointedTuple (g 0) z (θ q) i
  have hP : Continuous P := by
    cases i with
    | none => exact continuous_const
    | some l => exact (hg l).comp ((continuous_apply l).comp θ.continuous)
  have hP0 (s) : P (s, 0) = pointedTuple (g 0) z θ₀ i :=
    congrArg (fun a => pointedTuple (g 0) z a i) (hθ s).1
  have hP1 (s) : P (s, 1) = pointedTuple (g 0) z θ₁ i :=
    congrArg (fun a => pointedTuple (g 0) z a i) (hθ s).2
  have hc₀ := h₀.isRayChart i
  have hPK (q) : P q ∈ (i.elim {z} fun i => range (g 0 i) : Set S) := by
    cases i with
    | none => exact rfl
    | some l => exact ⟨_, rfl⟩
  obtain ⟨K₁, c₁, n₁, hc₁, hp₁⟩ := h₁.exists_isRayChart i
  obtain ⟨K₂, c₂, n₂, hc₂, hp₂⟩ := h₂.exists_isRayChart i
  rw [← hP0 0] at hp₁
  rw [← hP1 0] at hp₂
  have hΩ₁ : Manifold3.ray (e 1 i) (e 1 i (k 1 (P (0, 0), 0))) ⊆ Ω₁ i := hP0 0 ▸ h₁.ray_subset i
  have hΩ₂ : Manifold3.ray (e 2 i) (e 2 i (k 2 (P (0, 1), 0))) ⊆ Ω₂ i := hP1 0 ▸ h₂.ray_subset i
  have hP0' (s) : P (s, 0) = P (0, 0) := (hP0 s).trans (hP0 0).symm
  have hP1' (s) : P (s, 1) = P (0, 1) := (hP1 s).trans (hP1 0).symm
  have hsrc (q) : Manifold3.ray (e 0 i) (e 0 i (k 0 (P q, 0))) ⊆ (e 0 i).source := fun y hy => by
    rcases (hc₀.mem_ray_iff (hPK q)).1 hy with rfl | ⟨t, ht, rfl⟩
    exacts [hc₀.mem_source, hc₀.end_mem_source _ (hPK q) _ (ht.trans zero_le_one)]
  -- the sheets
  let A₀ : Set (unitInterval × X) := (fun q : (unitInterval × unitInterval) × ℝ =>
    (q.1.1, j 0 (q.1.2, (e 0 i).symm (q.2 • e 0 i (k 0 (P q.1, 0)))))) '' (univ ×ˢ Icc 0 1)
  let A₁ : Set (unitInterval × X) := (fun q : unitInterval × V 1 => (q.1, j 1 (1, q.2))) ''
    (univ ×ˢ Manifold3.ray (e 1 i) (e 1 i (k 1 (P (0, 0), 0))))
  let A₂ : Set (unitInterval × X) := (fun q : unitInterval × V 2 => (q.1, j 2 (0, q.2))) ''
    (univ ×ˢ Manifold3.ray (e 2 i) (e 2 i (k 2 (P (0, 1), 0))))
  have hA₀ : IsCompact A₀ := by
    refine (isCompact_univ.prod isCompact_Icc).image_of_continuousOn ?_
    have h3 : ContinuousOn (fun q : (unitInterval × unitInterval) × ℝ =>
        (e 0 i).symm (q.2 • e 0 i (k 0 (P q.1, 0)))) (univ ×ˢ Icc 0 1) :=
      (hc₀.continuousOn_ray (hk 0).continuous).comp
        (f := fun q : (unitInterval × unitInterval) × ℝ => (q.2, P q.1)) (by fun_prop)
        fun q hq => ⟨hq.2, hPK q.1⟩
    exact continuous_fst.fst.continuousOn.prodMk
      ((hj 0).comp_continuousOn (continuous_fst.snd.continuousOn.prodMk h3))
  have hA₁ : IsCompact A₁ :=
    (isCompact_univ.prod (hc₁.isCompact_ray (hk 1).continuous hp₁)).image (by fun_prop)
  have hA₂ : IsCompact A₂ :=
    (isCompact_univ.prod (hc₂.isCompact_ray (hk 2).continuous hp₂)).image (by fun_prop)
  -- the points where the fields along the rays are not defined
  let B₀ : Set (unitInterval × X) :=
    (fun q : (unitInterval × unitInterval) × V 0 => (q.1.1, j 0 (q.1.2, q.2))) ''
      (univ ×ˢ (core 0 \ (e 0 i).source))
  let B₁ : Set (unitInterval × X) :=
    (fun q : unitInterval × V 1 => (q.1, j 1 (1, q.2))) '' (univ ×ˢ (core 1 \ Ω₁ i))
  let B₂ : Set (unitInterval × X) :=
    (fun q : unitInterval × V 2 => (q.1, j 2 (0, q.2))) '' (univ ×ˢ (core 2 \ Ω₂ i))
  have hB₀ : IsCompact B₀ :=
    (isCompact_univ.prod ((hV 0).isCompact.diff (e 0 i).open_source)).image (by fun_prop)
  have hB₁ : IsCompact B₁ :=
    (isCompact_univ.prod ((hV 1).isCompact.diff (h₁.isOpen i))).image (by fun_prop)
  have hB₂ : IsCompact B₂ :=
    (isCompact_univ.prod ((hV 2).isCompact.diff (h₂.isOpen i))).image (by fun_prop)
  have hrc₀ (q) : Manifold3.ray (e 0 i) (e 0 i (k 0 (P q, 0))) ⊆ core 0 :=
    fun y hy ⟨q', ⟨_, hq'⟩, h3⟩ =>
      not_lt.2 (hc₀.eq_of_mem_ray (hk 0).isEmbedding (hPK q) (h3 ▸ hy)).2 hq'
  have hrc₁ : Manifold3.ray (e 1 i) (e 1 i (k 1 (P (0, 0), 0))) ⊆ core 1 :=
    fun y hy ⟨q', ⟨_, hq'⟩, h3⟩ =>
      not_lt.2 (hc₁.eq_of_mem_ray (hk 1).isEmbedding hp₁ (h3 ▸ hy)).2 hq'
  have hrc₂ : Manifold3.ray (e 2 i) (e 2 i (k 2 (P (0, 1), 0))) ⊆ core 2 :=
    fun y hy ⟨q', ⟨_, hq'⟩, h3⟩ =>
      not_lt.2 (hc₂.eq_of_mem_ray (hk 2).isEmbedding hp₂ (h3 ▸ hy)).2 hq'
  have hA {s x} (hx : x ∈ sheet k j e (fun r => pointedTuple (g 0) z (θ (s, r))) i) :
      (s, x) ∈ A₀ ∪ A₁ ∪ A₂ := by
    rcases hx with (⟨r, _, ⟨t, ht, rfl⟩, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · exact .inl (.inl ⟨((s, r), t), ⟨trivial, ht⟩, rfl⟩)
    · exact .inl (.inr ⟨(s, y), ⟨trivial, hP0' s ▸ hy⟩, rfl⟩)
    · exact .inr ⟨(s, y), ⟨trivial, hP1' s ▸ hy⟩, rfl⟩
  have hsub : A₀ ∪ A₁ ∪ A₂ ⊆ (B₀ ∪ B₁ ∪ B₂ ∪ univ ×ˢ Oᶜ)ᶜ := by
    refine union_subset (union_subset ?_ ?_) ?_
    · rintro _ ⟨⟨⟨s, r⟩, t⟩, ⟨-, ht⟩, rfl⟩
      have hy : (e 0 i).symm (t • e 0 i (k 0 (P (s, r), 0))) ∈
          Manifold3.ray (e 0 i) (e 0 i (k 0 (P (s, r), 0))) := ⟨t, ht, rfl⟩
      rintro (((⟨⟨⟨s', r'⟩, y'⟩, ⟨-, hy', hy''⟩, he⟩ | ⟨⟨s', y'⟩, ⟨-, hy', hy''⟩, he⟩) |
        ⟨⟨s', y'⟩, ⟨-, hy', hy''⟩, he⟩) | ⟨-, hx⟩)
      · obtain rfl := congrArg Prod.snd (hji 0 (congrArg Prod.snd he))
        exact hy'' (hsrc _ hy)
      · obtain ⟨rfl, p, h3, rfl⟩ := h.eq_of_fst_snd (hrc₀ _ hy) hy' (congrArg Prod.snd he).symm
        obtain rfl := (hc₀.eq_of_mem_ray (hk 0).isEmbedding (hPK _) (h3 ▸ hy)).1
        exact hy'' (hΩ₁ ((hc₁.mem_ray_iff hp₁).2 (.inr ⟨0, le_rfl, by rw [hP0' s]⟩)))
      · obtain ⟨rfl, p, h3, rfl⟩ := h.eq_of_fst_trd (hrc₀ _ hy) hy' (congrArg Prod.snd he).symm
        obtain rfl := (hc₀.eq_of_mem_ray (hk 0).isEmbedding (hPK _) (h3 ▸ hy)).1
        exact hy'' (hΩ₂ ((hc₂.mem_ray_iff hp₂).2 (.inr ⟨0, le_rfl, by rw [hP1' s]⟩)))
      · exact hx (hOs s i (.inl (.inl ⟨r, _, hy, rfl⟩)))
    · rintro _ ⟨⟨s, y⟩, ⟨-, hy⟩, rfl⟩
      rintro (((⟨⟨⟨s', r'⟩, y'⟩, ⟨-, hy', hy''⟩, he⟩ | ⟨⟨s', y'⟩, ⟨-, hy', hy''⟩, he⟩) |
        ⟨⟨s', y'⟩, ⟨-, hy', hy''⟩, he⟩) | ⟨-, hx⟩)
      · obtain ⟨rfl, p, rfl, rfl⟩ := h.eq_of_fst_snd hy' (hrc₁ hy) (congrArg Prod.snd he)
        obtain rfl := (hc₁.eq_of_mem_ray (hk 1).isEmbedding hp₁ hy).1
        exact hy'' (hc₀.end_mem_source _ (hPK _) _ zero_le_one)
      · obtain rfl := congrArg Prod.snd (hji 1 (congrArg Prod.snd he))
        exact hy'' (hΩ₁ hy)
      · exact h.snd_ne_trd _ _ (congrArg Prod.snd he).symm
      · refine hx (hOs s i (.inl (.inr ⟨y, ?_, rfl⟩)))
        exact (congrArg (fun q => y ∈ Manifold3.ray (e 1 i) (e 1 i (k 1 (q, 0)))) (hP0' s)).mpr hy
    · rintro _ ⟨⟨s, y⟩, ⟨-, hy⟩, rfl⟩
      rintro (((⟨⟨⟨s', r'⟩, y'⟩, ⟨-, hy', hy''⟩, he⟩ | ⟨⟨s', y'⟩, ⟨-, hy', hy''⟩, he⟩) |
        ⟨⟨s', y'⟩, ⟨-, hy', hy''⟩, he⟩) | ⟨-, hx⟩)
      · obtain ⟨rfl, p, rfl, rfl⟩ := h.eq_of_fst_trd hy' (hrc₂ hy) (congrArg Prod.snd he)
        obtain rfl := (hc₂.eq_of_mem_ray (hk 2).isEmbedding hp₂ hy).1
        exact hy'' (hc₀.end_mem_source _ (hPK _) _ zero_le_one)
      · exact h.snd_ne_trd _ _ (congrArg Prod.snd he)
      · obtain rfl := congrArg Prod.snd (hji 2 (congrArg Prod.snd he))
        exact hy'' (hΩ₂ hy)
      · refine hx (hOs s i (.inr ⟨y, ?_, rfl⟩))
        exact (congrArg (fun q => y ∈ Manifold3.ray (e 2 i) (e 2 i (k 2 (q, 0)))) (hP1' s)).mpr hy
  obtain ⟨F, hF, h1, hF'⟩ := exists_tsupport_one_of_isOpen_isClosed
    (((hB₀.union hB₁).union hB₂).isClosed.union (isClosed_univ.prod hO.isClosed_compl)).isOpen_compl
    isClosed_closure.isCompact ((hA₀.union hA₁).union hA₂).isClosed hsub
  refine ⟨F, hF', fun s x hx => h1 (hA hx), fun s r y hy h3 => ?_, fun s y hy h3 => ?_,
    fun s y hy h3 => ?_, fun s x hx => ?_⟩
  · by_contra hy'
    exact hF h3 (.inl (.inl (.inl ⟨((s, r), y), ⟨trivial, hy, hy'⟩, rfl⟩)))
  · by_contra hy'
    exact hF h3 (.inl (.inl (.inr ⟨(s, y), ⟨trivial, hy, hy'⟩, rfl⟩)))
  · by_contra hy'
    exact hF h3 (.inl (.inr ⟨(s, y), ⟨trivial, hy, hy'⟩, rfl⟩))
  · exact image_eq_zero_of_notMem_tsupport fun h3 => hF h3 (.inr ⟨trivial, hx⟩)

end FloerAnalysis.TripleManifold
