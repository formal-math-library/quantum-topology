/-
Fields of the handlebodies of a triple without zeros, from paths of tuples.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Boundary
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.SideFields
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.Manifold3.MeetingTuple

/-!
# Fields of the handlebodies from paths of tuples

Take gradient-like fields of the three handlebodies of a Heegaard triple and a path of tuples of
points on the circles of the first one, that ends in tuples on the circles of the two others.  The
trajectories of the fields through these points and the basepoint sweep a sheet in the four-manifold
for every circle and one for the basepoint.  The fields less their multiples by bump functions about
the sheets have no zeros.

## Main definitions and result

* `FloerAnalysis.TripleManifold.sheet k j e p i`: the sheets.
* `FloerAnalysis.TripleManifold.IsBumpFamily k j e Ω₁ Ω₂ p G`: bump functions about them.
* `FloerAnalysis.TripleManifold.bumpFields k j w e U₁ U₂ p G`: the fields.
* `FloerAnalysis.TripleManifold.isSideFamily_bumpFields`: they have no zeros.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

open Manifold3

variable {S : Type} {V : Fin 3 → Type} [∀ i, TopologicalSpace (V i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)] {X ι : Type} [TopologicalSpace X]
  (k : ∀ i, S × ℝ → V i) (j : ∀ i, unitInterval × V i → X)
  (e : ∀ i, ι → OpenPartialHomeomorph (V i) (EuclideanSpace ℝ (Fin 3)))

/-- The sheet with the number `i` of the path `p` of tuples: the rays through the points of the path
in the first handlebody, and those through its first and last point in the two others. -/
def sheet (p : unitInterval → ι → S) (i : ι) : Set X :=
  {x | ∃ r, ∃ y ∈ Manifold3.ray (e 0 i) (e 0 i (k 0 (p r i, 0))), j 0 (r, y) = x} ∪
    (fun y => j 1 (1, y)) '' Manifold3.ray (e 1 i) (e 1 i (k 1 (p 0 i, 0))) ∪
      (fun y => j 2 (0, y)) '' Manifold3.ray (e 2 i) (e 2 i (k 2 (p 1 i, 0)))

/-- The functions `G i` are one on the sheets of a family of paths of tuples and zero near the
points of the handlebodies where the fields along the rays are not defined. -/
structure IsBumpFamily (Ω₁ : ι → Set (V 1)) (Ω₂ : ι → Set (V 2))
    (p : unitInterval → unitInterval → ι → S) (G : ι → unitInterval → X → ℝ) : Prop where
  /-- The functions are continuous. -/
  continuous : ∀ i, Continuous fun q : unitInterval × X => G i q.1 q.2
  /-- Their values lie between zero and one. -/
  mem_Icc : ∀ i s x, G i s x ∈ Icc (0 : ℝ) 1
  /-- They are one on the sheets. -/
  eq_one : ∀ i s, ∀ x ∈ sheet k j e (p s) i, G i s x = 1
  /-- In the first handlebody their supports lie in the charts. -/
  fst_mem : ∀ i s r, ∀ y ∈ (k 0 '' (univ ×ˢ Ioi 0))ᶜ,
    (s, j 0 (r, y)) ∈ tsupport (fun q : unitInterval × X => G i q.1 q.2) → y ∈ (e 0 i).source
  /-- In the second handlebody they lie in the sets `Ω₁ i`. -/
  snd_mem : ∀ i s, ∀ y ∈ (k 1 '' (univ ×ˢ Ioi 0))ᶜ,
    (s, j 1 (1, y)) ∈ tsupport (fun q : unitInterval × X => G i q.1 q.2) → y ∈ Ω₁ i
  /-- In the third handlebody they lie in the sets `Ω₂ i`. -/
  trd_mem : ∀ i s, ∀ y ∈ (k 2 '' (univ ×ˢ Ioi 0))ᶜ,
    (s, j 2 (0, y)) ∈ tsupport (fun q : unitInterval × X => G i q.1 q.2) → y ∈ Ω₂ i

/-- The gradient-like fields less multiples of the fields along the rays. -/
def bumpFields [Fintype ι] (w : ∀ i, ∀ y : V i, TangentSpace (𝓡 3) y)
    (U₁ : ι → ∀ y : V 1, TangentSpace (𝓡 3) y) (U₂ : ι → ∀ y : V 2, TangentSpace (𝓡 3) y)
    (p : unitInterval → ι → S) (G : ι → X → ℝ) : SideFields V where
  fst r y := w 0 y - ∑ i, G i (j 0 (r, y)) • rayField (e 0 i) (e 0 i (k 0 (p r i, 0))) y
  snd y := -w 1 y - ∑ i, G i (j 1 (1, y)) • U₁ i y
  trd y := -w 2 y - ∑ i, G i (j 2 (0, y)) • U₂ i y

variable {k j e} [∀ i, IsManifold (𝓡 3) ∞ (V i)] [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {f : ℂ × S → X} {d : ℕ} {g : Fin 3 → Fin d → Circle → S} {z : S}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)}
  {w : ∀ i, ∀ y : V i, TangentSpace (𝓡 3) y} {c : Option (Fin d) → V 0}
  {e : ∀ i, Option (Fin d) → OpenPartialHomeomorph (V i) (EuclideanSpace ℝ (Fin 3))}
  {Ω₁ : Option (Fin d) → Set (V 1)} {Ω₂ : Option (Fin d) → Set (V 2)}
  {U₁ : Option (Fin d) → ∀ y : V 1, TangentSpace (𝓡 3) y}
  {U₂ : Option (Fin d) → ∀ y : V 2, TangentSpace (𝓡 3) y} {θ₀ θ₁ : Fin d → Circle}
  {G : Option (Fin d) → unitInterval → X → ℝ}

/-- A vector less multiples of vectors, of which at most one is not zero, is not zero if it is not
one of these multiples. -/
private theorem sub_sum_ne_zero {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] {v : E}
    {G : ι → ℝ} {R : ι → E} {P : ι → Prop} (hG : ∀ i, G i ≠ 0 → P i)
    (hP : ∀ i l, P i → P l → i = l) (hv : v = 0 → ∃ i, P i) (hR : ∀ i, P i → v ≠ G i • R i) :
    v - ∑ i, G i • R i ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  by_cases h0 : ∃ i, G i ≠ 0
  · obtain ⟨i, hi⟩ := h0
    refine hR i (hG i hi) (h.trans (Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)))
    by_contra h1
    exact hl (hP l i (hG l fun h2 => h1 (by rw [h2, zero_smul])) (hG i hi))
  · push Not at h0
    simp only [h0, zero_smul, Finset.sum_const_zero] at h
    obtain ⟨i, hi⟩ := hv h
    exact hR i hi (by rw [h0, zero_smul, h])

/-- A field along a map less multiples of fields, by functions whose supports lie where these are
continuous, is continuous. -/
private theorem continuousOn_sub_sum {Q Y M ι : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    [Fintype ι] {D : Set Q} {π : Q → M} {ψ : Q → Y} (hψ : Continuous ψ)
    {w : ∀ q, TangentSpace (𝓡 3) (π q)}
    (hw : Continuous fun q => (⟨π q, w q⟩ : TangentBundle (𝓡 3) M)) {G : ι → Y → ℝ}
    (hG : ∀ i, Continuous (G i)) {R : ι → ∀ q, TangentSpace (𝓡 3) (π q)}
    (hR : ∀ i, ∀ q ∈ D, ψ q ∈ tsupport (G i) →
      ContinuousWithinAt (fun q => (⟨π q, R i q⟩ : TangentBundle (𝓡 3) M)) D q) :
    ContinuousOn (fun q => (⟨π q, w q - ∑ i, G i (ψ q) • R i q⟩ : TangentBundle (𝓡 3) M)) D := by
  have hπ : Continuous π := (FiberBundle.continuous_proj _ _).comp hw
  have h1 (i : ι) :
      ContinuousOn (fun q => (⟨π q, G i (ψ q) • R i q⟩ : TangentBundle (𝓡 3) M)) D := by
    intro q hq
    by_cases h : ψ q ∈ tsupport (G i)
    · simpa using Manifold.continuousWithinAt_tangent_smul_add_smul (hR i q hq h) (hR i q hq h)
        (((hG i).comp hψ).continuousWithinAt) (continuousWithinAt_const (b := (0 : ℝ)))
    · refine (Manifold.continuous_tangent_zero hπ).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hψ.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport (G i)).isOpen_compl.mem_nhds h))] with q' hq'
        rw [image_eq_zero_of_notMem_tsupport hq', zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
  have h2 : ContinuousOn (fun q => (⟨π q, ∑ i, G i (ψ q) • R i q⟩ : TangentBundle (𝓡 3) M)) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Manifold.continuous_tangent_finset_sum Finset.univ (hπ.comp continuous_subtype_val)
      (σ := fun i (q : D) => G i (ψ q) • R i q)
      fun i _ => continuousOn_iff_continuous_domRestrict.1 (h1 i)
  simpa [sub_eq_add_neg] using Manifold.continuousOn_tangent_smul_add_smul hw.continuousOn h2
    (continuousOn_const (c := (1 : ℝ))) (continuousOn_const (c := (-1 : ℝ)))

/-- Two fields on the two sides of a surface less multiples of fields that agree there agree. -/
private theorem exists_sub_sum_eq {ι E F₁ F₂ : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂] {L₁ : E × ℝ →ₗ[ℝ] F₁}
    {L₂ : E × ℝ →ₗ[ℝ] F₂} {G : ι → ℝ} {R : ι → F₁} {U : ι → F₂}
    (h : ∀ i, G i ≠ 0 → ∃ Z α, R i = L₁ (Z, α) ∧ U i = L₂ (Z, -α)) :
    ∃ Z α, L₁ (0, 1) - ∑ i, G i • R i = L₁ (Z, α) ∧ -L₂ (0, 1) - ∑ i, G i • U i = L₂ (Z, -α) := by
  have h' (i) : ∃ Z α, G i • R i = L₁ (Z, α) ∧ G i • U i = L₂ (Z, -α) := by
    by_cases h0 : G i = 0
    · rw [h0, zero_smul, zero_smul]
      exact ⟨0, 0, (map_zero L₁).symm, by rw [neg_zero]; exact (map_zero L₂).symm⟩
    · obtain ⟨Z, α, h1, h2⟩ := h i h0
      refine ⟨G i • Z, G i • α, ?_, ?_⟩
      · rw [h1, ← map_smul, Prod.smul_mk]
      · rw [h2, ← map_smul, Prod.smul_mk, smul_neg]
  choose Z α h1 h2 using h'
  refine ⟨-∑ i, Z i, 1 - ∑ i, α i, ?_, ?_⟩
  · simp only [h1, ← map_sum, ← map_sub]
    refine congrArg L₁ (Prod.ext ?_ ?_) <;> simp [Prod.fst_sum, Prod.snd_sum]
  · simp only [h2, ← map_sum, ← map_sub, ← map_neg]
    refine congrArg L₂ (Prod.ext ?_ ?_) <;> simp [Prod.fst_sum, Prod.snd_sum]
    ring

/-- **The fields of a family of paths of tuples have no zeros.** -/
theorem isSideFamily_bumpFields (h : IsGluing k j f)
    (hV : ∀ i, IsOpenHandlebody oS (oV i) (g i) (k i)) (hg : ∀ i, Continuous (g 0 i))
    (h₀ : IsHandlebodyField (g 0) z (k 0) (w 0) c (e 0))
    (hw : ∀ i, Continuous fun y => (⟨y, w i y⟩ : TangentBundle (𝓡 3) (V i)))
    (hwk : ∀ i q, w i (k i q) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k i) q ((0 : ℂ), (1 : ℝ)))
    (h₁ : IsMeeting (k 0) (k 1) (w 1) (e 0) (pointedTuple (g 0) z θ₀) (e 1) Ω₁ U₁)
    (h₂ : IsMeeting (k 0) (k 2) (w 2) (e 0) (pointedTuple (g 0) z θ₁) (e 2) Ω₂ U₂)
    (θ : C(unitInterval × unitInterval, Fin d → Circle))
    (hθ : ∀ s, θ (s, 0) = θ₀ ∧ θ (s, 1) = θ₁)
    (hG : IsBumpFamily k j e Ω₁ Ω₂ (fun s r => pointedTuple (g 0) z (θ (s, r))) G) :
    IsSideFamily k fun s =>
      bumpFields k j e w U₁ U₂ (fun r => pointedTuple (g 0) z (θ (s, r))) fun i => G i s := by
  let H (i : Option (Fin d)) (q : unitInterval × X) : ℝ := G i q.1 q.2
  let p (s r : unitInterval) := pointedTuple (g 0) z (θ (s, r))
  have hk (i) : Continuous (k i) := (hV i).isLocalDiffeomorph.contMDiff.continuous
  have hj (i) : Continuous (j i) := (h.isOpenEmbedding i).continuous
  have hmem {i s x} (h0 : G i s x ≠ 0) : (s, x) ∈ tsupport (H i) := subset_tsupport (H i) h0
  have hp (s r i) : p s r i ∈ i.elim {z} fun l => range (g 0 l) := by
    cases i
    exacts [rfl, mem_range_self _]
  -- the three parts of the boundary surface
  have hc₁ (q : S) : j 0 (0, k 0 (q, 0)) = j 1 (1, k 1 (q, 0)) := by
    have h1 := toPlane_zero_eq 2 q 0
    rw [neg_zero] at h1
    exact (h.apply_end 0 (0, q, 0)).trans ((congrArg f h1).trans (h.apply_end 1 (1, q, 0)).symm)
  have hc₂ (q : S) : j 0 (1, k 0 (q, 0)) = j 2 (0, k 2 (q, 0)) := by
    have h1 := toPlane_zero_eq 1 q 0
    rw [neg_zero] at h1
    exact (h.apply_end 0 (1, q, 0)).trans
      ((congrArg f h1).symm.trans (h.apply_end 2 (0, q, 0)).symm)
  have hcore (i) (q : S) : k i (q, 0) ∈ (k i '' (univ ×ˢ Ioi 0))ᶜ := by
    rintro ⟨q', hq', h1⟩
    rw [(hV i).injective h1] at hq'
    exact lt_irrefl (0 : ℝ) hq'.2
  have hcont {l : Fin 3} {Ω : Set (V l)} {U : ∀ y : V l, TangentSpace (𝓡 3) y} (hΩ : IsOpen Ω)
      (hU : ContinuousOn (fun y => (⟨y, U y⟩ : TangentBundle (𝓡 3) (V l)))
        (Ω ∩ (k l '' (univ ×ˢ Ioi 0))ᶜ)) (q : unitInterval × V l)
      (hq : q.2 ∈ (k l '' (univ ×ˢ Ioi 0))ᶜ) (hq' : q.2 ∈ Ω) :
      ContinuousWithinAt (fun q : unitInterval × V l => (⟨q.2, U q.2⟩ : TangentBundle (𝓡 3) (V l)))
        (univ ×ˢ (k l '' (univ ×ˢ Ioi 0))ᶜ) q :=
    ((hU q.2 ⟨hq', hq⟩).mono_of_mem_nhdsWithin (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
      (hΩ.mem_nhds hq')) self_mem_nhdsWithin)).comp continuous_snd.continuousWithinAt
        fun q hq => hq.2
  refine {
    continuousOn_fst := ?_
    continuousOn_snd := ?_
    continuousOn_trd := ?_
    fst_ne_zero := fun s r y hy => ?_
    snd_ne_zero := fun s y hy => ?_
    trd_ne_zero := fun s y hy => ?_
    exists_snd := fun s q => ?_
    exists_trd := fun s q => ?_ }
  · refine continuousOn_sub_sum (Q := (unitInterval × unitInterval) × V 0)
      (ψ := fun q => (q.1.1, j 0 (q.1.2, q.2))) (w := fun q => w 0 q.2) (G := H)
      (R := fun i q => rayField (e 0 i) (e 0 i (k 0 (p q.1.1 q.1.2 i, 0))) q.2) ?_
      ((hw 0).comp continuous_snd) hG.continuous fun i q hq hi => ?_
    · exact (continuous_fst.comp continuous_fst).prodMk
        ((hj 0).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    · have hq' := hG.fst_mem i q.1.1 q.1.2 q.2 hq.2 hi
      have h1 : Continuous fun q : (unitInterval × unitInterval) × V 0 => p q.1.1 q.1.2 i := by
        cases i
        exacts [continuous_const, (hg _).comp ((continuous_apply _).comp
          (θ.continuous.comp continuous_fst))]
      have h2 : ContinuousAt (fun q : (unitInterval × unitInterval) × V 0 =>
          e 0 i (k 0 (p q.1.1 q.1.2 i, 0))) q :=
        ContinuousAt.comp (f := fun q : (unitInterval × unitInterval) × V 0 =>
          k 0 (p q.1.1 q.1.2 i, 0)) ((e 0 i).continuousAt ((h₀.isRayChart i).end_mem_source _
            (hp _ _ i) 0 zero_le_one)) ((hk 0).comp (h1.prodMk continuous_const)).continuousAt
      exact (((continuousOn_rayField (h₀.isRayChart i).mem_maximalAtlas).continuousAt
        ((isOpen_univ.prod (e 0 i).open_source).mem_nhds ⟨trivial, hq'⟩)).comp
          (h2.prodMk continuousAt_snd)).continuousWithinAt
  · refine continuousOn_sub_sum (Q := unitInterval × V 1) (ψ := fun q => (q.1, j 1 (1, q.2)))
      (w := fun q => -w 1 q.2) (G := H) (R := fun i q => U₁ i q.2) ?_
      (Manifold.continuous_tangent_neg ((hw 1).comp continuous_snd)) hG.continuous
      fun i q hq hi => ?_
    · exact continuous_fst.prodMk ((hj 1).comp (continuous_const.prodMk continuous_snd))
    · exact hcont (h₁.isOpen i) (h₁.continuousOn i) q hq.2 (hG.snd_mem i q.1 q.2 hq.2 hi)
  · refine continuousOn_sub_sum (Q := unitInterval × V 2) (ψ := fun q => (q.1, j 2 (0, q.2)))
      (w := fun q => -w 2 q.2) (G := H) (R := fun i q => U₂ i q.2) ?_
      (Manifold.continuous_tangent_neg ((hw 2).comp continuous_snd)) hG.continuous
      fun i q hq hi => ?_
    · exact continuous_fst.prodMk ((hj 2).comp (continuous_const.prodMk continuous_snd))
    · exact hcont (h₂.isOpen i) (h₂.continuousOn i) q hq.2 (hG.trd_mem i q.1 q.2 hq.2 hi)
  · refine sub_sum_ne_zero (P := fun i => y ∈ (e 0 i).source)
      (fun i hi => hG.fst_mem i s r y hy (hmem hi)) (fun i l hi hl => ?_) (fun h0 => ?_)
      fun i hi h0 => ?_
    · by_contra hil
      exact (h₀.disjoint hil).ne_of_mem hi hl rfl
    · obtain ⟨i, rfl⟩ := h₀.exists_eq_of_eq_zero y h0
      exact ⟨i, (h₀.isRayChart i).mem_source⟩
    · obtain ⟨h1, h2⟩ := (h₀.isRayChart i).lt_one_of_apply_eq (hp s r i) hi hy
        (hG.mem_Icc i s _).1 h0
      exact h2.ne (hG.eq_one i s _ (.inl (.inl ⟨r, y, h1, rfl⟩)))
  · refine sub_sum_ne_zero (P := fun i => y ∈ Ω₁ i)
      (fun i hi => hG.snd_mem i s y hy (hmem hi)) (fun i l hi hl => ?_) (fun h0 => ?_)
      fun i hi h0 => ?_
    · by_contra hil
      exact (h₁.disjoint hil).ne_of_mem hi hl rfl
    · exact h₁.exists_mem y (neg_eq_zero.1 h0)
    · obtain ⟨h1, h2⟩ := h₁.lt_one i y ⟨hi, hy⟩ _ (hG.mem_Icc i s _) h0
      rw [← (hθ s).1] at h1
      exact h2.ne (hG.eq_one i s _ (.inl (.inr ⟨y, h1, rfl⟩)))
  · refine sub_sum_ne_zero (P := fun i => y ∈ Ω₂ i)
      (fun i hi => hG.trd_mem i s y hy (hmem hi)) (fun i l hi hl => ?_) (fun h0 => ?_)
      fun i hi h0 => ?_
    · by_contra hil
      exact (h₂.disjoint hil).ne_of_mem hi hl rfl
    · exact h₂.exists_mem y (neg_eq_zero.1 h0)
    · obtain ⟨h1, h2⟩ := h₂.lt_one i y ⟨hi, hy⟩ _ (hG.mem_Icc i s _) h0
      rw [← (hθ s).2] at h1
      exact h2.ne (hG.eq_one i s _ (.inr ⟨y, h1, rfl⟩))
  · have h3 := exists_sub_sum_eq
      (L₁ := (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 0) (q, 0)).toLinearMap)
      (L₂ := (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 1) (q, 0)).toLinearMap)
      (G := fun i => G i s (j 0 (0, k 0 (q, 0))))
      (R := fun i => rayField (e 0 i) (e 0 i (k 0 (p s 0 i, 0))) (k 0 (q, 0)))
      (U := fun i => U₁ i (k 1 (q, 0))) fun i hi => by
        rw [hc₁] at hi
        obtain ⟨-, h4⟩ := h₁.exists_eq i q (hG.snd_mem i s _ (hcore 1 q) (hmem hi))
        rw [← (hθ s).1] at h4
        exact h4
    rw [hc₁] at h3
    show ∃ Z α, w 0 _ - _ = _ ∧ -w 1 _ - _ = _
    rw [hwk, hwk, hc₁]
    exact h3
  · have h3 := exists_sub_sum_eq
      (L₁ := (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 0) (q, 0)).toLinearMap)
      (L₂ := (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 2) (q, 0)).toLinearMap)
      (G := fun i => G i s (j 0 (1, k 0 (q, 0))))
      (R := fun i => rayField (e 0 i) (e 0 i (k 0 (p s 1 i, 0))) (k 0 (q, 0)))
      (U := fun i => U₂ i (k 2 (q, 0))) fun i hi => by
        rw [hc₂] at hi
        obtain ⟨-, h4⟩ := h₂.exists_eq i q (hG.trd_mem i s _ (hcore 2 q) (hmem hi))
        rw [← (hθ s).2] at h4
        exact h4
    rw [hc₂] at h3
    show ∃ Z α, w 0 _ - _ = _ ∧ -w 2 _ - _ = _
    rw [hwk, hwk, hc₂]
    exact h3

end FloerAnalysis.TripleManifold
