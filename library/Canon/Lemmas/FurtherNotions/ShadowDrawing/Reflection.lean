/-
A bicollared sphere in the 3-sphere is the mirror of a reflection.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Schoenflies.SphereBall
import Canon.Lemmas.Topology.RadialExtension

/-!
# Reflections of the 3-sphere

By the generalised Schoenflies theorem a bicollared 2-sphere in the 3-sphere is the common boundary
of two balls, and a reflection in it exchanges them.

## Main results

* `FurtherNotions.ShadowDrawing.exists_reflection`: if the boundary of a closed set is a bicollared
  sphere and the rest of the set is open and connected, a reflection exchanges the set with the rest
  of the 3-sphere.
-/

noncomputable section

open Metric Set Topology Module

namespace FurtherNotions.ShadowDrawing

/-- Two copies of a compact space that cover a space and meet in the same points are exchanged by an
involution. -/
theorem exists_exchange {X S : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace S]
    [T2Space S] (up down : C(X, S)) {R : Set X} (hup : Function.Injective up)
    (hdown : Function.Injective down) (hcov : range up ∪ range down = univ)
    (hR : ∀ p q, up p = down q ↔ p = q ∧ p ∈ R) :
    ∃ ρ : C(S, S), (∀ p, ρ (up p) = down p) ∧ ∀ p, ρ (down p) = up p := by
  let f : C(Bool × X, S) :=
    ⟨fun x => (if x.1 then up else down) x.2, continuous_prod_of_discrete_left.2 fun b => by
      cases b <;> simp only [if_true, Bool.false_eq_true, if_false] <;> fun_prop⟩
  have hf : IsQuotientMap f := f.continuous.isClosedMap.isQuotientMap f.continuous fun s => by
    rcases hcov.ge (mem_univ s) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    exacts [⟨(true, p), rfl⟩, ⟨(false, p), rfl⟩]
  have hR' : ∀ {p q}, up p = down q → up q = down p := fun {p q} h => by
    obtain ⟨rfl, -⟩ := (hR _ _).1 h
    exact h
  let f' := f.comp (⟨fun x => (!x.1, x.2), by fun_prop⟩ : C(Bool × X, Bool × X))
  have hf' : Function.FactorsThrough f' f := by
    rintro ⟨b, p⟩ ⟨b', q⟩ h
    cases b <;> cases b'
    exacts [congrArg up (hdown h), hR' h.symm, (hR' h).symm, congrArg down (hup h)]
  have h : ∀ x, hf.lift f' hf' (f x) = f' x := DFunLike.congr_fun (hf.lift_comp f' hf')
  exact ⟨hf.lift f' hf', fun p => h (true, p), fun p => h (false, p)⟩

/-- Invariance of domain for maps into the 3-sphere. -/
theorem isOpen_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = 3) {U : Set E} (hU : IsOpen U)
    {f : E → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) := by
  have h := Brouwer.isOpenMap_of_continuous_of_injective (N := U)
    (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (H := EuclideanSpace ℝ (Fin 3))
    (E := E) (F := EuclideanSpace ℝ (Fin 3)) (by rw [hE, finrank_euclideanSpace_fin])
    continuous_id Function.injective_id (fun p => ?_)
    (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) hf.domRestrict hi.injective
  · have h1 := h.isOpen_range
    rwa [range_domRestrict] at h1
  · have : Nonempty U := ⟨p⟩
    exact ⟨hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private abbrev B3 : Type := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Balls of dimension three in the 3-sphere have open interiors. -/
theorem isOpen_image_ball {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : IsEmbedding f) :
    IsOpen (f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
  classical
  let g : EuclideanSpace ℝ (Fin 3) → S3 := fun x =>
    if h : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then f ⟨x, h⟩ else f ⟨0, by simp⟩
  have hg : ∀ x h, g x = f ⟨x, h⟩ := fun x h => dif_pos h
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have h := isOpen_image (f := g) (finrank_euclideanSpace_fin (𝕜 := ℝ)) isOpen_ball (U := ball 0 1)
    ?_ ?_
  · convert h using 1
    ext s
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, mem_ball_zero_iff.2 hq, hg _ q.2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hsub hx⟩, mem_ball_zero_iff.1 hx, (hg _ _).symm⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hf.continuous.comp (continuous_inclusion hsub)).congr fun x => ?_
    exact (hg x.1 (hsub x.2)).symm
  · intro x hx y hy h
    rw [hg x (hsub hx), hg y (hsub hy)] at h
    exact congrArg Subtype.val (hf.injective h)

/-- The interior of a ball is connected. -/
theorem isPreconnected_image_ball {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : IsEmbedding f) :
    IsPreconnected (f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
  refine IsPreconnected.image ?_ f hf.continuous.continuousOn
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have h : {q : B3 | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} = range (inclusion hsub) := by
    ext q
    constructor
    · exact fun hq => ⟨⟨q, mem_ball_zero_iff.2 hq⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact mem_ball_zero_iff.1 x.2
  rw [h]
  have := isPreconnected_iff_preconnectedSpace.1
    (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
  exact isPreconnected_range (continuous_inclusion _)

/-- A ball consists of its interior and its boundary. -/
theorem range_eq_union {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    range f = f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} ∪
      f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
  rw [← image_union, ← image_univ]
  congr 1
  ext q
  exact ⟨fun _ => lt_or_eq_of_le (mem_closedBall_zero_iff.1 q.2), fun _ => trivial⟩

/-- The boundary of a ball belongs to the closure of its interior. -/
theorem image_sphere_subset_closure {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : IsEmbedding f) :
    range f ⊆ closure (f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
  rintro _ ⟨q, rfl⟩
  refine image_closure_subset_closure_image hf.continuous (mem_image_of_mem f ?_)
  let γ : ℝ → B3 := fun t => ⟨(max 0 (min 1 t)) • q.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
    exact mul_le_one₀ (max_le zero_le_one (min_le_left _ _)) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 q.2)⟩
  have hγ : Continuous γ := by fun_prop
  have h1 : γ 1 = q := Subtype.ext (by simp [γ])
  have h2 : γ '' Ioo 0 1 ⊆ {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
    rintro _ ⟨t, ht, rfl⟩
    have h3 : max 0 (min 1 t) = t := by rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
    change ‖(max 0 (min 1 t)) • q.1‖ < 1
    rw [h3, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_lt_one_of_nonneg_of_lt_one_left ht.1.le ht.2 (mem_closedBall_zero_iff.1 q.2)
  refine closure_mono h2 (h1 ▸ image_closure_subset_closure_image hγ (mem_image_of_mem γ ?_))
  rw [closure_Ioo zero_ne_one]
  exact right_mem_Icc.2 zero_le_one

/-- Two balls with the same bicollared boundary and disjoint interiors fill the 3-sphere. -/
theorem range_union_range_eq_univ
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsOpenEmbedding c) {f₁ f₂ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h₁ : IsEmbedding f₁) (h₂ : IsEmbedding f₂)
    (hb₁ : f₁ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0))
    (hb₂ : f₂ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0))
    (hd : Disjoint (f₁ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1})
      (f₂ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1})) :
    range f₁ ∪ range f₂ = univ := by
  have hS : IsPreconnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere (E := EuclideanSpace ℝ (Fin 3))
        (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    exact isPreconnected_univ
  have hS4 : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (E := EuclideanSpace ℝ (Fin 4))
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  obtain ⟨s₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  -- the two sides of the collar
  let side : Set ℝ → Set S3 := fun J => c '' (univ ×ˢ J)
  have hside : ∀ J, IsPreconnected J → IsPreconnected (side J) := fun J hJ =>
    (hS.prod hJ).image c hc.continuous.continuousOn
  -- each ball contains a side
  have key : ∀ f : B3 → S3, IsEmbedding f →
      f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} = (range fun s => c (s, 0)) →
      side (Ioi 0) ⊆ f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} ∨
        side (Iio 0) ⊆ f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
    intro f hf hb
    have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
    have hin : ∀ J, IsPreconnected J → (0 : ℝ) ∉ J →
        (side J ∩ f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1}).Nonempty →
        side J ⊆ f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
      intro J hJ h0 hne
      refine (hside J hJ).subset_left_of_subset_union (isOpen_image_ball hf) hcl.isOpen_compl ?_ ?_
        hne
      · exact disjoint_compl_right.mono_left (image_subset_range _ _)
      · rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
        by_cases h : c (s, t) ∈ range f
        · rw [range_eq_union, hb] at h
          refine Or.inl (h.resolve_right ?_)
          rintro ⟨s', hs'⟩
          have h1 := (Prod.mk.inj (hc.injective hs')).2
          exact h0 (h1 ▸ ht)
        · exact Or.inr h
    have hp : c (s₀, 0) ∈ closure (f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
      refine image_sphere_subset_closure hf ?_
      rw [range_eq_union, hb]
      exact Or.inr ⟨s₀, rfl⟩
    obtain ⟨x, ⟨⟨s, t⟩, rfl⟩, hx⟩ := mem_closure_iff.1 hp _ hc.isOpen_range ⟨(s₀, 0), rfl⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact Or.inr (hin _ isPreconnected_Iio self_notMem_Iio ⟨_, ⟨(s, t), ⟨trivial, ht⟩, rfl⟩, hx⟩)
    · exfalso
      obtain ⟨q, hq, h⟩ := hx
      have h1 : c (s, 0) ∈ f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} := hb ▸ ⟨s, rfl⟩
      obtain ⟨q', hq', h'⟩ := h1
      rw [hf.injective (h.trans h'.symm)] at hq
      exact hq.ne hq'
    · exact Or.inl (hin _ isPreconnected_Ioi self_notMem_Ioi ⟨_, ⟨(s, t), ⟨trivial, ht⟩, rfl⟩, hx⟩)
  have hmem : ∀ J t, t ∈ J → c (s₀, t) ∈ side J := fun J t ht => ⟨(s₀, t), ⟨trivial, ht⟩, rfl⟩
  have hsides : side (Ioi 0) ∪ side (Iio 0) ⊆ range f₁ ∪ range f₂ := by
    have h3 := hmem (Ioi 0) 1 (mem_Ioi.2 one_pos)
    have h4 := hmem (Iio 0) (-1) (mem_Iio.2 (neg_lt_zero.2 one_pos))
    rcases key f₁ h₁ hb₁ with h | h <;> rcases key f₂ h₂ hb₂ with h' | h'
    · exact absurd (h' h3) (disjoint_left.1 hd (h h3))
    · exact union_subset_union (h.trans (image_subset_range _ _))
        (h'.trans (image_subset_range _ _))
    · rw [union_comm]
      exact union_subset_union (h.trans (image_subset_range _ _))
        (h'.trans (image_subset_range _ _))
    · exact absurd (h' h4) (disjoint_left.1 hd (h h4))
  have hrange : range c ⊆ range f₁ ∪ range f₂ := by
    rintro _ ⟨⟨s, t⟩, rfl⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact hsides (Or.inr ⟨(s, t), ⟨trivial, ht⟩, rfl⟩)
    · refine Or.inl ?_
      rw [range_eq_union, hb₁]
      exact Or.inr ⟨s, rfl⟩
    · exact hsides (Or.inl ⟨(s, t), ⟨trivial, ht⟩, rfl⟩)
  refine IsClopen.eq_univ ⟨?_, ?_⟩ ⟨_, Or.inl ⟨⟨0, by simp⟩, rfl⟩⟩
  · exact (isCompact_range h₁.continuous).isClosed.union (isCompact_range h₂.continuous).isClosed
  · have h : range f₁ ∪ range f₂ = f₁ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} ∪
        f₂ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} ∪ range c := by
      refine subset_antisymm ?_ (union_subset (union_subset_union (image_subset_range _ _)
        (image_subset_range _ _)) hrange)
      rw [range_eq_union, range_eq_union, hb₁, hb₂]
      have h1 : (range fun s => c (s, 0)) ⊆ range c := range_subset_iff.2 fun s => ⟨_, rfl⟩
      exact union_subset
        (union_subset (fun x hx => Or.inl (Or.inl hx)) (h1.trans subset_union_right))
        (union_subset (fun x hx => Or.inl (Or.inr hx)) (h1.trans subset_union_right))
    rw [h]
    exact ((isOpen_image_ball h₁).union (isOpen_image_ball h₂)).union hc.isOpen_range

/-- A ball with the boundary sphere, as a homeomorphism of the boundaries. -/
private theorem exists_boundary_homeomorph {f₁ f₂ : B3 → S3} (h₁ : IsEmbedding f₁)
    (h₂ : IsEmbedding f₂) (hb : f₁ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} =
      f₂ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1}) :
    ∃ H : B3 ≃ₜ B3, (∀ q, ‖(H q : EuclideanSpace ℝ (Fin 3))‖ = ‖(q : EuclideanSpace ℝ (Fin 3))‖) ∧
      ∀ q : B3, ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1 → f₂ (H q) = f₁ q := by
  let i : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → B3 := inclusion sphere_subset_closedBall
  have hi : IsEmbedding i := IsEmbedding.inclusion _
  have hr : range i = {q : B3 | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_sphere_zero_iff_norm.1 x.2
    · exact fun hq => ⟨⟨q, mem_sphere_zero_iff_norm.2 hq⟩, rfl⟩
  have hr' : range (f₁ ∘ i) = range (f₂ ∘ i) := by rw [range_comp, range_comp, hr, hb]
  let h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ((h₁.comp hi).toHomeomorph.trans (Homeomorph.setCongr hr')).trans (h₂.comp hi).toHomeomorph.symm
  have hh : ∀ x, f₂ (i (h x)) = f₁ (i x) := fun x =>
    congrArg Subtype.val ((h₂.comp hi).toHomeomorph.apply_symm_apply
      (((h₁.comp hi).toHomeomorph.trans (Homeomorph.setCongr hr')) x))
  refine ⟨Homeomorph.radialExtensionClosedBall h, fun q => Homeomorph.norm_radialExtension h _,
    fun q hq => ?_⟩
  have h1 := Homeomorph.radialExtension_of_mem_sphere h ⟨q, mem_sphere_zero_iff_norm.2 hq⟩
  have h2 : Homeomorph.radialExtensionClosedBall h q = i (h ⟨q, mem_sphere_zero_iff_norm.2 hq⟩) :=
    Subtype.ext h1
  rw [h2, hh]

/-- **Reflections of the 3-sphere.**  Let the closed set `K` consist of a bicollared sphere `B` and
a connected open set.  Then a reflection in `B` exchanges `K` with the rest of the 3-sphere. -/
theorem exists_reflection
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsOpenEmbedding c) {K B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hB : (range fun s => c (s, 0)) = B) (hBK : B ⊆ K) (hK : IsClosed K) (ho : IsOpen (K \ B))
    (hconn : IsPreconnected (K \ B)) (hne : (K \ B).Nonempty) :
    ∃ ρ : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ s, ρ (ρ s) = s) ∧ (∀ s, s ∈ K ∨ ρ s ∈ K) ∧
        ∀ s ∈ K, ∀ s' ∈ K, ρ s = s' ↔ s = s' ∧ s ∈ B := by
  subst hB
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨f₂, h₂, hb₂, hd₂⟩ := Schoenflies.exists_ball_sphere_disjoint (n := 3)
    (F := EuclideanSpace ℝ (Fin 4)) (by norm_num) hc hconn hne disjoint_sdiff_right
  have hne₂ : (f₂ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1}).Nonempty :=
    ⟨_, ⟨0, by simp⟩, by simp, rfl⟩
  have hB₂ : Disjoint (range fun s => c (s, 0))
      (f₂ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
    rw [← hb₂, disjoint_image_iff h₂.injective, disjoint_left]
    exact fun q hq hq' => hq'.ne hq
  obtain ⟨f₁, h₁, hb₁, hd₁⟩ := Schoenflies.exists_ball_sphere_disjoint (n := 3)
    (F := EuclideanSpace ℝ (Fin 4)) (by norm_num) hc (isPreconnected_image_ball h₂) hne₂ hB₂
  have hcov := range_union_range_eq_univ hc h₁ h₂ hb₁ hb₂
    (hd₁.mono_left (image_subset_range _ _))
  -- the first ball is the closed set
  have hK₁ : range f₁ = K := by
    have h3 : K \ (range fun s => c (s, 0)) ⊆ f₁ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
      intro x hx
      have h4 := (hcov.ge (mem_univ x)).resolve_right fun h => disjoint_left.1 hd₂ h hx
      rw [range_eq_union, hb₁] at h4
      exact h4.resolve_right hx.2
    have h4 : f₁ '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} ⊆ K \ (range fun s => c (s, 0)) := by
      refine (isPreconnected_image_ball h₁).subset_left_of_subset_union ho hK.isOpen_compl
        (disjoint_compl_right.mono_left sdiff_subset) ?_ ?_
      · intro x hx
        by_cases h5 : x ∈ K
        · refine Or.inl ⟨h5, fun h6 => ?_⟩
          rw [← hb₁] at h6
          obtain ⟨q, hq, rfl⟩ := hx
          obtain ⟨q', hq', h⟩ := h6
          rw [← h₁.injective h] at hq
          exact hq.ne hq'
        · exact Or.inr h5
      · obtain ⟨x, hx⟩ := hne
        exact ⟨x, h3 hx, hx⟩
    rw [range_eq_union, hb₁, subset_antisymm h4 h3, sdiff_union_of_subset hBK]
  obtain ⟨H, hH, hHb⟩ := exists_boundary_homeomorph h₁ h₂ (hb₁.trans hb₂.symm)
  have hdisj : ∀ p q, f₂ (H p) = f₁ q ↔ p = q ∧ ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    intro p q
    constructor
    · intro h
      have hp : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        refine (lt_or_eq_of_le (mem_closedBall_zero_iff.1 p.2)).resolve_left fun hp => ?_
        exact disjoint_left.1 hd₁ ⟨q, rfl⟩ ⟨H p, (hH p).trans_lt hp, h⟩
      exact ⟨h₁.injective ((hHb p hp).symm.trans h), hp⟩
    · rintro ⟨rfl, hp⟩
      exact hHb p hp
  obtain ⟨ρ, hup, hdown⟩ := exists_exchange (⟨f₂ ∘ H, h₂.continuous.comp H.continuous⟩ : C(B3, S3))
    ⟨f₁, h₁.continuous⟩ (R := {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1})
    (h₂.injective.comp H.injective) h₁.injective (by
      change range (f₂ ∘ H) ∪ range f₁ = univ
      rw [range_comp, H.range_coe, image_univ, union_comm, hcov]) hdisj
  have hx : ∀ x, x ∈ K ∨ ∃ p, f₂ (H p) = x := fun x => by
    rcases hcov.ge (mem_univ x) with h | ⟨q, rfl⟩
    · exact Or.inl (hK₁ ▸ h)
    · exact Or.inr ⟨H.symm q, by rw [H.apply_symm_apply]⟩
  refine ⟨ρ, fun s => ?_, fun s => ?_, fun s hs s' hs' => ?_⟩
  · rcases hx s with h | ⟨p, rfl⟩
    · rw [← hK₁] at h
      obtain ⟨q, rfl⟩ := h
      exact (congrArg ρ (hdown q)).trans (hup q)
    · exact (congrArg ρ (hup p)).trans (hdown p)
  · refine (hx s).imp id ?_
    rintro ⟨p, rfl⟩
    rw [← hK₁]
    exact ⟨p, (hup p).symm⟩
  · rw [← hK₁] at hs hs'
    obtain ⟨p, rfl⟩ := hs
    obtain ⟨q, rfl⟩ := hs'
    rw [← hb₁, h₁.injective.mem_set_image, h₁.injective.eq_iff]
    exact (congrArg (· = f₁ q) (hdown p)).to_iff.trans (hdisj p q)

end FurtherNotions.ShadowDrawing
