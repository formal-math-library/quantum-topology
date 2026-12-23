/-
A reglued 3-manifold as a manifold and a mapping torus, glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SmoothRegluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CrossGluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Stretch
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Regluing as a crosswise gluing

A closed 3-manifold is cut along a surface and glued again after a diffeomorphism of the surface.
The result is also made of the manifold and of the mapping torus of the diffeomorphism, both cut
along the surface and glued crosswise.  So excision compares the two manifolds.

## Main results

* `InstantonKnot.IsSmoothlyReglued.exists_isCrossGluing`: the crosswise gluing.
-/

open scoped Manifold ContDiff
open Set Topology Function

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A bijection is changed on the image of an injective map. -/
theorem exists_equiv_extend {A X Y Z : Type*} {v : A → Z} (hv : Injective v) {R : A → X}
    (hR : Injective R) {i : Y → X} (hi : Injective i) (Ψ : Y ≃ Z)
    (h : ∀ y, Ψ y ∈ range v ↔ i y ∈ range R) (hs : ∀ x ∉ range R, x ∈ range i) :
    ∃ Φ : X ≃ Z, (∀ a, Φ (R a) = v a) ∧ ∀ y, i y ∉ range R → Φ (i y) = Ψ y := by
  have h1 : ∀ a, extend v R (fun z => i (Ψ.symm z)) (v a) = R a := fun a => hv.extend_apply _ _ a
  have h2 : ∀ z ∉ range v, extend v R (fun z => i (Ψ.symm z)) z = i (Ψ.symm z) :=
    fun z hz => extend_apply' _ _ _ hz
  have h3 : ∀ z ∉ range v, i (Ψ.symm z) ∉ range R := fun z hz h4 =>
    hz (by simpa using (h (Ψ.symm z)).2 h4)
  have hb : Bijective (extend v R fun z => i (Ψ.symm z)) := by
    refine ⟨fun z z' e => ?_, fun x => ?_⟩
    · by_cases hz : z ∈ range v <;> by_cases hz' : z' ∈ range v
      · obtain ⟨a, rfl⟩ := hz
        obtain ⟨b, rfl⟩ := hz'
        rw [h1, h1] at e
        rw [hR e]
      · obtain ⟨a, rfl⟩ := hz
        rw [h1, h2 _ hz'] at e
        exact absurd ⟨a, e⟩ (h3 _ hz')
      · obtain ⟨b, rfl⟩ := hz'
        rw [h1, h2 _ hz] at e
        exact absurd ⟨b, e.symm⟩ (h3 _ hz)
      · rw [h2 _ hz, h2 _ hz'] at e
        exact Ψ.symm.injective (hi e)
    · by_cases hx : x ∈ range R
      · obtain ⟨a, rfl⟩ := hx
        exact ⟨v a, h1 a⟩
      · obtain ⟨y, rfl⟩ := hs x hx
        exact ⟨Ψ y, by rw [h2 _ fun h4 => hx ((h y).1 h4), Equiv.symm_apply_apply]⟩
  refine ⟨(Equiv.ofBijective _ hb).symm, fun a => ?_, fun y hy => ?_⟩
  · rw [Equiv.symm_apply_eq]
    exact (h1 a).symm
  · rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, h2 _ fun h4 => hy ((h y).1 h4),
      Equiv.symm_apply_apply]

/-- A stretch of the line which is a translation by one at the beginning and the identity at the
end. -/
theorem exists_stretch : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ s, 0 < deriv g s) ∧
    (∀ s ≤ 5 / 4, g s = s - 1) ∧ ∀ s, 2 ≤ s → g s = s := by
  have hc : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition ((4 * s - 5) / 3) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun s => s - 1 + Real.smoothTransition ((4 * s - 5) / 3),
    (contDiff_id.sub contDiff_const).add hc, fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have h1 := ((hasDerivAt_id s).sub_const 1).add
      (hc.differentiable (by simp) s).hasDerivAt
    have h2 : 0 ≤ deriv (fun s : ℝ => Real.smoothTransition ((4 * s - 5) / 3)) s :=
      Monotone.deriv_nonneg fun a b hab => Real.smoothTransition.monotone (by linarith)
    exact (by linarith : (0 : ℝ) < _).trans_eq h1.deriv.symm
  · simp only [Real.smoothTransition.zero_of_nonpos (show (4 * s - 5) / 3 ≤ 0 by linarith),
      add_zero]
  · simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ (4 * s - 5) / 3 by linarith),
      sub_add_cancel]

/-- The points of a reglued space are those of the space and those of a mapping torus, which is put
in between after the middle of the collar. -/
theorem IsReglued.exists_equiv_sum {S Y M Z : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace Z] {u : S × ℝ → Y} {v : S × ℝ → Z} {φ : S ≃ₜ S} {Ψ : Y ≃ Z}
    (h : IsReglued u v φ Ψ) {q : S × ℝ → M} (hq : InjOn q {p | p.2 ∈ Ioc 0 1})
    (hq' : ∀ m, ∃ p, ∃ t ∈ Ioc (0 : ℝ) 1, q (p, t) = m) {g : ℝ → ℝ}
    (hg : BijOn g (Ioi 1) (Ioi 0)) :
    ∃ Φ : Y ⊕ M ≃ Z, (∀ y ∉ range u, Φ (.inl y) = Ψ y) ∧
      (∀ p, ∀ t ≤ 0, Φ (.inl (u (p, t))) = v (p, t)) ∧
      (∀ p, ∀ t > 1, Φ (.inl (u (p, g t))) = v (φ p, t)) ∧
      ∀ p, ∀ t ∈ Ioc (0 : ℝ) 1, Φ (.inr (q (p, t))) = v (p, t) := by
  let R : S × ℝ → Y ⊕ M := fun p =>
    if p.2 ≤ 0 then .inl (u p) else if p.2 ≤ 1 then .inr (q p) else .inl (u (φ.symm p.1, g p.2))
  have hui := h.isOpenEmbedding_source.injective
  have key : ∀ w, (w.2 ≤ 0 ∧ R w = .inl (u w)) ∨ (w.2 ∈ Ioc (0 : ℝ) 1 ∧ R w = .inr (q w)) ∨
      (w.2 ∈ Ioi (1 : ℝ) ∧ R w = .inl (u (φ.symm w.1, g w.2))) := fun w => by
    rcases le_or_gt w.2 0 with h0 | h0
    · exact .inl ⟨h0, if_pos h0⟩
    · rcases le_or_gt w.2 1 with h1 | h1
      · exact .inr (.inl ⟨⟨h0, h1⟩, (if_neg h0.not_ge).trans (if_pos h1)⟩)
      · exact .inr (.inr ⟨h1, (if_neg h0.not_ge).trans (if_neg h1.not_ge)⟩)
  have hR : Injective R := fun w w' e => by
    have hpos : ∀ {a b : S × ℝ}, a.2 ≤ 0 → b.2 ∈ Ioi (1 : ℝ) → a ≠ (φ.symm b.1, g b.2) :=
      fun ha hb e => (hg.mapsTo hb).not_ge ((congrArg Prod.snd e).ge.trans ha)
    rcases key w with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
      rcases key w' with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
      simp only [e1, e2, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, hui.eq_iff] at e
    · exact e
    · exact absurd e (hpos h1 h2)
    · exact hq h1 h2 e
    · exact absurd e.symm (hpos h2 h1)
    · exact Prod.ext (φ.symm.injective (congrArg Prod.fst e))
        (hg.injOn h1 h2 (congrArg Prod.snd e))
  have r1 : ∀ p, ∀ t ≤ 0, R (p, t) = .inl (u (p, t)) := fun p t ht => if_pos ht
  have r2 : ∀ p, ∀ t ∈ Ioc (0 : ℝ) 1, R (p, t) = .inr (q (p, t)) := fun p t ht =>
    (if_neg ht.1.not_ge).trans (if_pos ht.2)
  have r3 : ∀ p, ∀ t > 1, R (φ p, t) = .inl (u (p, g t)) := fun p t ht => by
    refine ((if_neg (zero_lt_one.trans ht).not_ge).trans (if_neg ht.not_ge)).trans ?_
    rw [φ.symm_apply_apply]
  have hur : ∀ y, Sum.inl y ∈ range R ↔ y ∈ range u := fun y => by
    constructor
    · rintro ⟨w, hw⟩
      rcases key w with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hw
      · exact ⟨_, Sum.inl_injective hw⟩
      · exact absurd hw Sum.inr_ne_inl
      · exact ⟨_, Sum.inl_injective hw⟩
    · rintro ⟨⟨p, t⟩, rfl⟩
      rcases le_or_gt t 0 with ht | ht
      · exact ⟨_, r1 p t ht⟩
      · obtain ⟨s, hs, rfl⟩ := hg.surjOn ht
        exact ⟨_, r3 p s hs⟩
  have hvr : ∀ y, Ψ y ∈ range v ↔ y ∈ range u := fun y => by
    constructor
    · rintro ⟨⟨p, t⟩, hp⟩
      rcases le_or_gt t 0 with ht | ht
      · exact ⟨_, Ψ.injective ((h.apply_of_nonpos p t ht).trans hp)⟩
      · refine ⟨(φ.symm p, t), Ψ.injective ((h.apply_of_pos _ t ht).trans ?_)⟩
        rw [φ.apply_symm_apply, hp]
    · rintro ⟨⟨p, t⟩, rfl⟩
      rcases le_or_gt t 0 with ht | ht
      · exact ⟨_, (h.apply_of_nonpos p t ht).symm⟩
      · exact ⟨_, (h.apply_of_pos p t ht).symm⟩
  obtain ⟨Φ, h1, h2⟩ := exists_equiv_extend h.isOpenEmbedding_target.injective hR
    Sum.inl_injective Ψ (fun y => (hvr y).trans (hur y).symm) fun x hx => by
      rcases x with y | m
      · exact ⟨y, rfl⟩
      · obtain ⟨p, t, ht, rfl⟩ := hq' m
        exact absurd ⟨_, r2 p t ht⟩ hx
  exact ⟨Φ, fun y hy => h2 y ((hur y).not.2 hy), fun p t ht => by rw [← r1 p t ht, h1],
    fun p t ht => by rw [← r3 p t ht, h1], fun p t ht => by rw [← r2 p t ht, h1]⟩

variable {S Y₁ Y₂ Z : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) 1 Y₁]
  [TopologicalSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) 1 Y₂]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) 1 Z]
  {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o₂ : Manifold.Orientation (𝓡 3) Y₂}
  {o : Manifold.Orientation (𝓡 3) Z} {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z}
  {Φ : Y₁ ⊕ Y₂ ≃ Z}

/-- The inverse of a bijection is continuous where the bijection is a local diffeomorphism. -/
theorem continuousAt_symm_of_isLocalDiffeomorphAt {Y Z : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {Φ : Y ≃ Z} {y : Y}
    (h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ y) : ContinuousAt Φ.symm (Φ y) :=
  h.localInverse_contMDiffAt.continuousAt.congr <| h.localInverse_eventuallyEq_right.mono
    fun _ hz => (Φ.symm_apply_eq.2 hz.symm).symm

/-- A bijection glues crosswise if it does so on the collars and is a local diffeomorphism off their
middles. -/
theorem isCrossGluing_of_isLocalDiffeomorphAt
    (hu₁ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u₁) (hu₁' : Injective u₁)
    (hu₂ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u₂) (hu₂' : Injective u₂)
    (hv₁ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v₁)
    (hv₂ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v₂) (hv : Injective (Sum.elim v₁ v₂))
    (h₁ : ∀ p, ∀ t ≤ 0, Φ (.inl (u₁ (p, t))) = v₁ (p, t))
    (h₁' : ∀ p, ∀ t > 0, Φ (.inl (u₁ (p, t))) = v₂ (p, t))
    (h₂ : ∀ p, ∀ t ≤ 0, Φ (.inr (u₂ (p, t))) = v₂ (p, t))
    (h₂' : ∀ p, ∀ t > 0, Φ (.inr (u₂ (p, t))) = v₁ (p, t))
    (hl : ∀ y ∉ range (fun p => u₁ (p, 0)), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun x => Φ (.inl x)) y ∧ o₁.PreservesAt o (fun x => Φ (.inl x)) y)
    (hr : ∀ y ∉ range (fun p => u₂ (p, 0)), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun x => Φ (.inr x)) y ∧ o₂.PreservesAt o (fun x => Φ (.inr x)) y) :
    IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Φ := by
  have hΦ : ∀ y ∉ range (fun p : S ⊕ S => Sum.map (fun p => u₁ (p, 0)) (fun p => u₂ (p, 0)) p),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ y := by
    rintro (y | y) hy
    · exact isLocalDiffeomorphAt_comp_inl_iff.1
        (hl y fun ⟨p, hp⟩ => hy ⟨.inl p, congrArg Sum.inl hp⟩).1
    · exact isLocalDiffeomorphAt_comp_inr_iff.1
        (hr y fun ⟨p, hp⟩ => hy ⟨.inr p, congrArg Sum.inr hp⟩).1
  refine ⟨⟨?_, ?_, ?_, ?_, fun y hy => (hΦ y hy).contMDiffAt.continuousAt, fun z hz => ?_⟩,
    hu₁, hu₂, hv₁, hv₂, fun y hy => (hl y hy).1, fun y hy => (hr y hy).1,
    fun y hy => (hl y hy).2, fun y hy => (hr y hy).2⟩
  · convert (IsOpenEmbedding.sumElim
      (IsOpenEmbedding.inl.comp (hu₁.isLocalHomeomorph.isOpenEmbedding_of_injective hu₁'))
      (IsOpenEmbedding.inr.comp (hu₂.isLocalHomeomorph.isOpenEmbedding_of_injective hu₂'))
      (Sum.map_injective.2 ⟨hu₁', hu₂'⟩)).comp Homeomorph.sumProdDistrib.isOpenEmbedding using 1
    ext ⟨p | p, t⟩ <;> rfl
  · convert (IsOpenEmbedding.sumElim
      (hv₁.isLocalHomeomorph.isOpenEmbedding_of_injective (hv.comp Sum.inl_injective))
      (hv₂.isLocalHomeomorph.isOpenEmbedding_of_injective (hv.comp Sum.inr_injective)) hv).comp
      Homeomorph.sumProdDistrib.isOpenEmbedding using 1
    ext ⟨p | p, t⟩ <;> rfl
  · rintro (p | p)
    exacts [h₁ p, h₂ p]
  · rintro (p | p)
    exacts [h₁' p, h₂' p]
  · obtain ⟨y, rfl⟩ := Φ.surjective z
    refine continuousAt_symm_of_isLocalDiffeomorphAt (hΦ y ?_)
    rintro ⟨p | p, rfl⟩
    · exact hz ⟨.inl p, (h₁ p 0 le_rfl).symm⟩
    · exact hz ⟨.inr p, (h₂ p 0 le_rfl).symm⟩

section MappingTorus

variable {S Y Z M : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oS : Manifold.Orientation (𝓡 2) S} {oY : Manifold.Orientation (𝓡 3) Y}
  {oZ : Manifold.Orientation (𝓡 3) Z} {oM : Manifold.Orientation (𝓡 3) M}
  {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {u : S × ℝ → Y} {v : S × ℝ → Z} {Ψ : Y ≃ Z} {q : S × ℝ → M}

/-- Every point of a mapping torus is the image of one whose height is between zero and one. -/
theorem exists_mem_Ioc_apply_eq (hq : Manifold3.IsMappingTorusMap oS f oM q) (m : M) :
    ∃ p, ∃ t ∈ Ioc (0 : ℝ) 1, q (p, t) = m := by
  obtain ⟨⟨p, t⟩, rfl⟩ := hq.surjective m
  refine ⟨_, _, ⟨?_, ?_⟩, (hq.apply_eq_iff.2 ⟨1 - ⌈t⌉, rfl⟩).symm⟩ <;> push_cast <;>
    linarith [Int.ceil_lt_add_one t, Int.le_ceil t]

/-- Points of the product of the fibre with the line have different images in a mapping torus if
their heights differ by less than one. -/
theorem eq_of_apply_eq (hq : Manifold3.IsMappingTorusMap oS f oM q) {w w' : S × ℝ}
    (h : |w'.2 - w.2| < 1) (e : q w = q w') : w = w' := by
  obtain ⟨n, rfl⟩ := hq.apply_eq_iff.1 e
  obtain rfl : n = 0 := by
    rw [add_sub_cancel_left] at h
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  simp

/-- After the middle the collar of a reglued manifold keeps the orientation once it is turned. -/
theorem IsSmoothlyReglued.preservesAt_comp (h : IsSmoothlyReglued oY oZ u v f Ψ)
    (hu : (oS.prod Manifold3.realLine).Preserves oY u) (p : S) {t : ℝ} (ht : 0 < t) :
    (oS.prod Manifold3.realLine).PreservesAt oZ (v ∘ Prod.map f id) (p, t) := by
  have h1 : u (p, t) ∉ range fun p => u (p, 0) := fun ⟨p', hp⟩ =>
    ht.ne (congrArg Prod.snd (h.isOpenEmbedding_source.injective hp))
  have h2 := (h.preservesAt _ h1).comp (hu (p, t))
    ((h.isLocalDiffeomorphAt _ h1).mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorph_source _).mdifferentiableAt (by simp))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds
    (show (p, t).2 ∈ Ioi (0 : ℝ) from ht)] with w hw
  exact h.apply_of_pos w.1 w.2 hw

/-- After the middle the collar of a reglued manifold keeps the orientation if the diffeomorphism of
the surface does so. -/
theorem IsSmoothlyReglued.preservesAt_target (h : IsSmoothlyReglued oY oZ u v f Ψ)
    (hu : (oS.prod Manifold3.realLine).Preserves oY u) (hf : oS.Preserves oS f) (p : S) {t : ℝ}
    (ht : 0 < t) : (oS.prod Manifold3.realLine).PreservesAt oZ v (p, t) := by
  have hid : ∀ s : ℝ, 0 < deriv id s := fun s => by simp
  have h1 := Manifold.Orientation.PreservesAt.of_comp_right
    (preserves_stretch hf contDiff_id hid (f.symm p, t)) (h.preservesAt_comp hu (f.symm p) ht)
    ((h.isLocalDiffeomorph_target _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_stretch f contDiff_id hid _).mdifferentiableAt (by simp))
  simpa using h1

/-- A manifold cut along a surface and glued again after `f` is made of the manifold and the mapping
torus of `f`, both cut along the surface and glued crosswise. -/
theorem IsSmoothlyReglued.exists_isCrossGluing [CompactSpace S] [T2Space Y]
    (h : IsSmoothlyReglued oY oZ u v f Ψ) (hu : (oS.prod Manifold3.realLine).Preserves oY u)
    (hq : Manifold3.IsMappingTorusMap oS f oM q) :
    ∃ (a : ℝ → ℝ) (Φ : Y ⊕ M ≃ Z), ContDiff ℝ ∞ a ∧ (∀ t, 0 < deriv a t) ∧ a 0 = 0 ∧
      (∀ t, |a t| < 1 / 4) ∧ IsCrossGluing oY oM oZ (fun p => u (p.1, a p.2))
        (fun p => q (p.1, a p.2)) (fun p => v (p.1, a p.2)) (fun p => v (f p.1, 1 + a p.2)) Φ ∧
      (∀ y ∉ range u, Φ (.inl y) = Ψ y) ∧ (∀ p, ∀ t ≤ 0, Φ (.inl (u (p, t))) = v (p, t)) ∧
      (∀ p, ∀ t > 0, ∃ s, Φ (.inl (u (p, t))) = v (f p, s)) ∧
      ∀ p, ∀ t ∈ Ioc (0 : ℝ) 1, Φ (.inr (q (p, t))) = v (p, t) := by
  obtain ⟨g, hg, hgd, hg1, hg2⟩ := exists_stretch
  obtain ⟨a, ha, had, ha0, has⟩ := exists_short
  have hgm : StrictMono g := strictMono_of_deriv_pos hgd
  have ham : StrictMono a := strictMono_of_deriv_pos had
  have hg0 : g 1 = 0 := by rw [hg1 1 (by norm_num), sub_self]
  have hgb : BijOn g (Ioi 1) (Ioi 0) := by
    refine ⟨fun s hs => hg0 ▸ hgm hs, hgm.injective.injOn, fun t (ht : 0 < t) => ?_⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioc (show (1 : ℝ) ≤ t + 2 by linarith)
      hg.continuous.continuousOn ⟨hg0.trans_lt ht, by rw [hg2 _ (by linarith)]; linarith⟩
    exact ⟨s, hs.1, rfl⟩
  have hui := h.isOpenEmbedding_source.injective
  have hvi := h.isOpenEmbedding_target.injective
  obtain ⟨Φ, k1, k2, k3, k4⟩ := h.exists_equiv_sum (fun w hw w' hw' => eq_of_apply_eq hq
    (abs_sub_lt_iff.2 ⟨by linarith [hw.1, hw'.2], by linarith [hw'.1, hw.2]⟩))
    (exists_mem_Ioc_apply_eq hq) hgb
  have hid : ∀ s : ℝ, 0 < deriv id s := fun s => by simp
  have k5 : ∀ y ∉ u '' (univ ×ˢ Icc 0 2), Ψ y = Φ (.inl y) := fun y hy => by
    by_cases hyu : y ∈ range u
    · obtain ⟨⟨p, t⟩, rfl⟩ := hyu
      rcases le_or_gt t 0 with ht | ht
      · rw [k2 p t ht, h.apply_of_nonpos p t ht]
      · have ht2 : 2 < t := lt_of_not_ge fun h2 => hy ⟨(p, t), ⟨trivial, ht.le, h2⟩, rfl⟩
        have h3 := k3 p t (one_lt_two.trans ht2)
        rw [hg2 t ht2.le] at h3
        exact (h.apply_of_pos p t ht).trans h3.symm
    · exact (k1 y hyu).symm
  have hl : ∀ y ∉ range (fun p => u (p, 0)), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun x => Φ (.inl x)) y ∧ oY.PreservesAt oZ (fun x => Φ (.inl x)) y := fun y hy => by
    by_cases hyK : y ∈ u '' (univ ×ˢ Icc 0 2)
    · obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hyK
      have ht0 : 0 < t := ht.1.lt_of_ne fun e => hy ⟨p, by rw [e]⟩
      obtain ⟨s, hs, rfl⟩ := hgb.surjOn ht0
      refine isLocalDiffeomorphAt_and_preservesAt (p := (p, s))
        (isLocalDiffeomorph_comp_stretch h.isLocalDiffeomorph_source (.refl _ _ _) hg hgd)
        (isLocalDiffeomorph_comp_stretch h.isLocalDiffeomorph_target f contDiff_id hid)
        ((hu _).comp (preserves_stretch (.id oS) hg hgd _)
          ((h.isLocalDiffeomorph_source _).mdifferentiableAt (by simp))
          ((isLocalDiffeomorph_stretch (.refl _ _ _) hg hgd _).mdifferentiableAt (by simp)))
        (h.preservesAt_comp hu p (zero_lt_one.trans hs)) ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds hs] with w hw
      exact k3 w.1 w.2 hw
    · have hK : ∀ᶠ x in 𝓝 y, Ψ x = Φ (.inl x) :=
        (((isCompact_univ.prod isCompact_Icc).image
          h.isOpenEmbedding_source.continuous).isClosed.isOpen_compl.eventually_mem hyK).mono k5
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h.isLocalDiffeomorphAt y hy) hK,
        (h.preservesAt y hy).congr_of_eventuallyEq hK⟩
  have hr : ∀ m ∉ range (fun p => q (p, 0)), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun x => Φ (.inr x)) m ∧ oM.PreservesAt oZ (fun x => Φ (.inr x)) m := fun m hm => by
    obtain ⟨p, t, ht, rfl⟩ := exists_mem_Ioc_apply_eq hq m
    have ht1 : t < 1 := ht.2.lt_of_ne fun e => hm ⟨f.symm p,
      (hq.apply_apply_add_one (f.symm p) 0).symm.trans (by rw [f.apply_symm_apply, zero_add, e])⟩
    refine isLocalDiffeomorphAt_and_preservesAt (p := (p, t)) hq.isLocalDiffeomorph
      h.isLocalDiffeomorph_target (hq.preserves _)
      (h.preservesAt_target hu hq.preserves_self p ht.1) ?_
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show (p, t).2 ∈ Ioo (0 : ℝ) 1 from ⟨ht.1, ht1⟩)] with w hw
    exact k4 w.1 w.2 ⟨hw.1, hw.2.le⟩
  refine ⟨a, Φ, ha, had, ha0, has, ?_, k1, k2, fun p t ht => ?_, k4⟩
  · have has' : ∀ t, -(1 / 4) < a t ∧ a t < 1 / 4 := fun t => abs_lt.1 (has t)
    refine isCrossGluing_of_isLocalDiffeomorphAt
      (isLocalDiffeomorph_comp_stretch h.isLocalDiffeomorph_source (.refl _ _ _) ha had)
      (hui.comp (injective_id.prodMap ham.injective))
      (isLocalDiffeomorph_comp_stretch hq.isLocalDiffeomorph (.refl _ _ _) ha had) ?_
      (isLocalDiffeomorph_comp_stretch h.isLocalDiffeomorph_target (.refl _ _ _) ha had)
      (isLocalDiffeomorph_comp_stretch h.isLocalDiffeomorph_target f (contDiff_const.add ha)
        fun t => by rw [deriv_const_add]; exact had t)
      ?_ (fun p t ht => k2 p _ (ha0 ▸ ham.monotone ht)) (fun p t ht => ?_) (fun p t ht => ?_)
      (fun p t ht => k4 p _ ⟨ha0 ▸ ham ht, by linarith [has' t]⟩) (by simpa only [ha0] using hl)
      (by simpa only [ha0] using hr)
    · refine fun w w' e => injective_id.prodMap ham.injective (eq_of_apply_eq hq ?_ e)
      exact abs_sub_lt_iff.2 ⟨by simp only [Prod.map_snd]; linarith [has' w.2, has' w'.2],
        by simp only [Prod.map_snd]; linarith [has' w.2, has' w'.2]⟩
    · refine Injective.sumElim (hvi.comp (injective_id.prodMap ham.injective))
        (hvi.comp (f.injective.prodMap ((add_right_injective 1).comp ham.injective)))
        fun w w' e => ?_
      have h1 : a w.2 = 1 + a w'.2 := congrArg Prod.snd (hvi e)
      linarith [has' w.2, has' w'.2]
    · have h1 := k3 p (1 + a t) (by linarith [ha0 ▸ ham ht])
      rwa [hg1 _ (by linarith [has' t]), add_sub_cancel_left] at h1
    · have h1 := k4 (f p) (a t + 1) ⟨by linarith [has' t], by linarith [ha0 ▸ ham.monotone ht]⟩
      rwa [hq.apply_apply_add_one, add_comm] at h1
  · obtain ⟨s, hs, rfl⟩ := hgb.surjOn ht
    exact ⟨s, k3 p s hs⟩

end MappingTorus

end FurtherProofs.InstantonKnot
