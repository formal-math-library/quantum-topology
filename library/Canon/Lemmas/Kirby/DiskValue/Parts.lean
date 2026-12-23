/-
Diagrams with rings in place of disks in two parts of the cube.
-/
import Canon.Lemmas.Kirby.DiskValue.Separation
import Canon.Lemmas.Kirby.DiskValue.Ringed

/-!
# Two parts of the cube

A diagram of strands with disks consists of two such diagrams, which are embedded into the cube by
maps that keep the levels.  Rings take the place of the disks in both parts.

## Main definitions

* `Kirby.DiskValue.IsPart`: embeddings of the cube that keep the levels.

## Main results

* `Kirby.DiskValue.IsRinged.sup`: rings in two parts of the cube.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB Manifold
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff

universe w v u

noncomputable section

namespace Kirby.DiskValue

/-- The map `φ` embeds the open cube into itself and keeps the levels. -/
structure IsPart (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  injective : Function.Injective φ
  mapsTo : MapsTo φ openCube openCube
  det_pos : ∀ x, 0 < det3 (fderiv ℝ φ x (1, 0, 0)) (fderiv ℝ φ x (0, 1, 0)) (fderiv ℝ φ x (0, 0, 1))
  level : ∃ h r : ℝ, 0 < r ∧ ∀ x, (φ x).2.2 = h + r * x.2.2

section Figures

variable {V : Type u} [Category.{v} V] {T U E : Figure V} {Δ : Set (ℝ × ℝ × ℝ)}
  {Ω φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : Boundary V}

/-- Another figure that misses a cube does not change what a figure is in this cube. -/
theorem _root_.FurtherNotions.CubeReplace.MeetsIn.sup (h : MeetsIn T Ω E)
    (hU : ∀ z ∈ U.1, z.1 ∉ Ω '' Icc 0 1) (hU' : ∀ w ∈ U.2, ∀ q, w.1 q ∉ Ω '' Icc 0 1) :
    MeetsIn (T ⊔ U) Ω E := by
  refine ⟨Eq.trans (Set.ext fun z => ⟨?_, fun hz => ⟨Or.inl hz.1, hz.2⟩⟩) h.1,
    Eq.trans (Set.ext fun w => ⟨?_, fun hw => ⟨Or.inl hw.1, hw.2⟩⟩) h.2⟩
  · rintro ⟨hz | hz, hz'⟩
    exacts [⟨hz, hz'⟩, absurd hz' (hU z hz)]
  · rintro ⟨hw | hw, _, ⟨q, rfl⟩, hq⟩
    exacts [⟨hw, _, ⟨q, rfl⟩, hq⟩, absurd hq (hU' w hw q)]

/-- A window is carried to a window. -/
theorem IsWindow.map (h : IsWindow T Δ Ω X) (hφ : IsPart φ) :
    IsWindow (T.map φ) (φ '' Δ) (φ ∘ Ω) X where
  contDiff := hφ.contDiff.comp h.contDiff
  injOn := hφ.injective.comp_injOn h.injOn
  mem_openCube x hx := hφ.mapsTo (h.mem_openCube x hx)
  det_pos x hx := by
    rw [fderiv_comp x (hφ.contDiff.differentiable (by simp) _)
      (h.contDiff.differentiable (by simp) _)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    exact mul_pos (hφ.det_pos _) (h.det_pos x hx)
  level := by
    obtain ⟨a, r, hr, h1⟩ := h.level
    obtain ⟨b, s, hs, h2⟩ := hφ.level
    exact ⟨b + s * a, s * r, mul_pos hs hr, fun x => by rw [Function.comp_apply, h2, h1]; ring⟩
  isCentred := h.isCentred
  meetsIn := h.meetsIn.map (h.contDiff.differentiable (by simp))
    (hφ.contDiff.differentiable (by simp)) hφ.injective
  disk := by
    obtain ⟨r, hr, hΔ, hX⟩ := h.disk
    exact ⟨r, hr, by rw [image_comp, ← hΔ], hX⟩

/-- A window of a part of a figure is a window of the figure. -/
theorem IsWindow.sup (h : IsWindow T Δ Ω X) (hU : ∀ z ∈ U.1, z.1 ∉ Ω '' Icc 0 1)
    (hU' : ∀ w ∈ U.2, ∀ q, w.1 q ∉ Ω '' Icc 0 1) : IsWindow (T ⊔ U) Δ Ω X :=
  { h with meetsIn := h.meetsIn.sup hU hU' }

end Figures

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B A₁ B₁ A₂ B₂ : Boundary E.Obj} {D R : Diagram A B}
  {D₁ R₁ : Diagram A₁ B₁} {D₂ R₂ : Diagram A₂ B₂} {𝒟 𝒟₁ 𝒟₂ : Set (Set (ℝ × ℝ × ℝ))}
  {φ₁ φ₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The disks may be numbered by any finite type. -/
theorem isRinged_of_finite {ι : Type} [Finite ι] (hD : D.graph.coupons = 0)
    (hc : IsColoured ⟨strand⟩ D) (Δ : ι → Set (ℝ × ℝ × ℝ)) (Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (X : ι → Boundary E.Obj) (F : ∀ i, Diagram (X i) (X i)) (h𝒟 : 𝒟 = range Δ)
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
    (hout : outside (⋃ i, Ω i '' Icc 0 1) R.figure = outside (⋃ i, Ω i '' Icc 0 1) D.figure)
    (h : ∀ i, MeetsIn R.figure (Ω i) (F i).figure ∧ ∃ h : IsWindow D.figure (Δ i) (Ω i) (X i),
      (F i).presentedVal (E.isRibbon_twistIso isRibbon_twist) h.isCentred h.isCentred =
        E.rings.ring (X i).evalObj) : IsRinged D R 𝒟 := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨hD, hc, n, Δ ∘ e.symm, fun i => Ω (e.symm i), fun i => X (e.symm i),
    fun i => F (e.symm i), ?_, hdisj.comp_of_injective e.symm.injective, ?_, fun i => h (e.symm i)⟩
  · rw [h𝒟, e.symm.surjective.range_comp]
  · simpa only [e.symm.surjective.iUnion_comp fun i => Ω i '' Icc 0 1] using hout

/-- **Rings in two parts of the cube.** The diagrams `D` and `R` consist of two parts, and in each
part `R` has rings in place of disks. -/
theorem IsRinged.sup (h₁ : IsRinged D₁ R₁ 𝒟₁) (h₂ : IsRinged D₂ R₂ 𝒟₂) (hφ₁ : IsPart φ₁)
    (hφ₂ : IsPart φ₂) (hne : ∀ p ∈ openCube, ∀ q ∈ Icc 0 1, φ₁ p ≠ φ₂ q)
    (hne' : ∀ p ∈ Icc 0 1, ∀ q ∈ openCube, φ₁ p ≠ φ₂ q)
    (hD : D.figure = D₁.figure.map φ₁ ⊔ D₂.figure.map φ₂)
    (hR : R.figure = R₁.figure.map φ₁ ⊔ R₂.figure.map φ₂) :
    IsRinged D R ((φ₁ '' ·) '' 𝒟₁ ∪ (φ₂ '' ·) '' 𝒟₂) := by
  obtain ⟨hc₁, hs₁, n₁, Δ₁, Ω₁, X₁, F₁, rfl, hd₁, ho₁, h₁⟩ := h₁
  obtain ⟨hc₂, hs₂, n₂, Δ₂, Ω₂, X₂, F₂, rfl, hd₂, ho₂, h₂⟩ := h₂
  have hΩ₁ := fun i => (h₁ i).2.choose
  have hΩ₂ := fun i => (h₂ i).2.choose
  -- the windows of one part miss the other one
  have hmiss : ∀ {A B : Boundary E.Obj} (T : Diagram A B) {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {K : Set (ℝ × ℝ × ℝ)}, (∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, φ q ∉ K) →
      (∀ z ∈ (T.figure.map φ).1, z.1 ∉ K) ∧ ∀ w ∈ (T.figure.map φ).2, ∀ q, w.1 q ∉ K := by
    intro A B T φ K h
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      exact h _ (T.mem_Icc_of_mem_figure.1 z hz)
    · rintro _ ⟨w, hw, rfl⟩ q
      exact h _ (T.mem_Icc_of_mem_figure.2 w hw q)
  have h12 : ∀ i, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, φ₂ q ∉ (φ₁ ∘ Ω₁ i) '' Icc 0 1 := by
    rintro i q hq ⟨x, hx, e⟩
    exact hne _ ((hΩ₁ i).mem_openCube x hx) q hq e
  have h21 : ∀ i, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, φ₁ q ∉ (φ₂ ∘ Ω₂ i) '' Icc 0 1 := by
    rintro i q hq ⟨x, hx, e⟩
    exact hne' q hq _ ((hΩ₂ i).mem_openCube x hx) e.symm
  have hW₁ : ∀ i, IsWindow D.figure (φ₁ '' Δ₁ i) (φ₁ ∘ Ω₁ i) (X₁ i) := fun i =>
    hD ▸ ((hΩ₁ i).map hφ₁).sup (hmiss D₂ (h12 i)).1 (hmiss D₂ (h12 i)).2
  have hW₂ : ∀ i, IsWindow D.figure (φ₂ '' Δ₂ i) (φ₂ ∘ Ω₂ i) (X₂ i) := fun i =>
    hD ▸ sup_comm (D₂.figure.map φ₂) _ ▸
      ((hΩ₂ i).map hφ₂).sup (hmiss D₁ (h21 i)).1 (hmiss D₁ (h21 i)).2
  have hM₁ : ∀ i, MeetsIn R.figure (φ₁ ∘ Ω₁ i) (F₁ i).figure := fun i =>
    hR ▸ ((h₁ i).1.map ((hΩ₁ i).contDiff.differentiable (by simp))
      (hφ₁.contDiff.differentiable (by simp)) hφ₁.injective).sup
        (hmiss R₂ (h12 i)).1 (hmiss R₂ (h12 i)).2
  have hM₂ : ∀ i, MeetsIn R.figure (φ₂ ∘ Ω₂ i) (F₂ i).figure := fun i =>
    hR ▸ sup_comm (R₂.figure.map φ₂) _ ▸ ((h₂ i).1.map ((hΩ₂ i).contDiff.differentiable (by simp))
      (hφ₂.contDiff.differentiable (by simp)) hφ₂.injective).sup
        (hmiss R₁ (h21 i)).1 (hmiss R₁ (h21 i)).2
  refine isRinged_of_finite (ι := Fin n₁ ⊕ Fin n₂) ?_ ?_
    (Sum.elim (fun i => φ₁ '' Δ₁ i) fun i => φ₂ '' Δ₂ i)
    (Sum.elim (fun i => φ₁ ∘ Ω₁ i) fun i => φ₂ ∘ Ω₂ i) (Sum.elim X₁ X₂)
    (Sum.rec F₁ F₂) ?_ ?_ ?_ ?_
  · rw [Diagram.coupons_eq_zero_iff_figure] at hc₁ hc₂ ⊢
    rw [hD]
    simp [Figure.map, hc₁, hc₂]
  · rw [IsColoured, hD]
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    exacts [hs₁ z hz, hs₂ z hz]
  · rw [Sum.elim_range, ← range_comp, ← range_comp]
    rfl
  · have hd : ∀ i j, Disjoint ((φ₁ ∘ Ω₁ i) '' Icc 0 1) ((φ₂ ∘ Ω₂ j) '' Icc 0 1) := fun i j => by
      rw [disjoint_left]
      rintro _ hx ⟨y, hy, rfl⟩
      exact h12 i _ (openCube_subset_Icc ((hΩ₂ j).mem_openCube y hy)) hx
    rintro (i | i) (j | j) hij
    · simp only [Sum.elim_inl, image_comp]
      exact (disjoint_image_iff hφ₁.injective).2 (hd₁ fun h => hij (congrArg _ h))
    · exact hd i j
    · exact (hd j i).symm
    · simp only [Sum.elim_inr, image_comp]
      exact (disjoint_image_iff hφ₂.injective).2 (hd₂ fun h => hij (congrArg _ h))
  · have hK : (⋃ i, Sum.elim (fun i => φ₁ ∘ Ω₁ i) (fun i => φ₂ ∘ Ω₂ i) i '' Icc 0 1) =
        φ₁ '' (⋃ i, Ω₁ i '' Icc 0 1) ∪ φ₂ '' ⋃ i, Ω₂ i '' Icc 0 1 := by
      simp only [iUnion_sum, Sum.elim_inl, Sum.elim_inr, image_comp, image_iUnion]
    have ho : ∀ {A B : Boundary E.Obj} (T : Diagram A B) {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
        {K L : Set (ℝ × ℝ × ℝ)}, Function.Injective φ → (∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, φ q ∉ L) →
          outside (φ '' K ∪ L) (T.figure.map φ) = (outside K T.figure).map φ := by
      intro A B T φ K L hφ hL
      rw [← outside_outside, outside_eq_self (hmiss T hL).1 fun w hw => disjoint_left.2 ?_,
        outside_map hφ.injOn (subset_univ _) ⟨fun _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩]
      rintro _ ⟨q, rfl⟩
      exact (hmiss T hL).2 w hw q
    have h12' : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, φ₂ q ∉ φ₁ '' ⋃ i, Ω₁ i '' Icc 0 1 := fun q hq h => by
      simp only [image_iUnion, ← image_comp, mem_iUnion] at h
      exact h12 _ q hq h.choose_spec
    have h21' : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, φ₁ q ∉ φ₂ '' ⋃ i, Ω₂ i '' Icc 0 1 := fun q hq h => by
      simp only [image_iUnion, ← image_comp, mem_iUnion] at h
      exact h21 _ q hq h.choose_spec
    rw [hK, hD, hR, outside_sup, outside_sup, ho R₁ hφ₁.injective h21', ho D₁ hφ₁.injective h21',
      ho₁, union_comm, ho R₂ hφ₂.injective h12', ho D₂ hφ₂.injective h12', ho₂]
  · rintro (i | i)
    exacts [⟨hM₁ i, hW₁ i, (h₁ i).2.choose_spec⟩, ⟨hM₂ i, hW₂ i, (h₂ i).2.choose_spec⟩]

end Kirby.DiskValue

end
