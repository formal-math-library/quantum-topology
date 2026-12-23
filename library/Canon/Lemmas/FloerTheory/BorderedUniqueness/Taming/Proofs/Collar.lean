/-
A collar of the handlebody added to the other piece of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.BallCut
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Basic
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.CollarRestriction
import Canon.Lemmas.TopManifold.FlatSide
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The collar

The handlebody of a bordered diagram is shrunk by half of a collar of its boundary.  The new
surface is bicollared, the new piece at the boundary is a manifold, and it is cut into the open
ball of the diagram by the half collar, the torus, the discs and the annuli.

## Main results

* `FloerTheory.BorderedUniqueness.exists_pushedSurface`: the surface pushed into a handlebody.
* `FloerTheory.BorderedUniqueness.exists_ballCut`: the collar of a bordered diagram.
-/

open Set Metric Topology BorderedFloer
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- The line is carried backwards onto the open unit interval. -/
theorem exists_isOpenEmbedding_backwards :
    ∃ ρ : ℝ → I, IsOpenEmbedding ρ ∧ range ρ = {r : I | (r : ℝ) ∈ Ioo (0 : ℝ) 1} ∧
      (ρ 0 : ℝ) = 1 / 2 ∧ ∀ t, (1 / 2 : ℝ) ≤ ρ t ↔ t ≤ 0 := by
  let β : ℝ ≃ₜ ball (0 : ℝ) 1 := Homeomorph.unitBall
  have hβ : ∀ t, (β t : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun t => by
    have := (β t).2
    rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at this
  have hm : ∀ t, 1 / 2 - (β t : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := fun t => by
    obtain ⟨h1, h2⟩ := hβ t
    constructor <;> linarith
  let ρ : ℝ → I := fun t => ⟨_, hm t⟩
  let L : ℝ ≃ₜ ℝ :=
    { toFun := fun y => 1 / 2 - y / 2
      invFun := fun y => 1 - 2 * y
      left_inv := fun y => by ring
      right_inv := fun y => by ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hemb : IsEmbedding ρ :=
    (L.isEmbedding.comp (IsEmbedding.subtypeVal.comp β.isEmbedding)).codRestrict _ hm
  have hrange : range ρ = {r : I | (r : ℝ) ∈ Ioo (0 : ℝ) 1} := by
    ext r
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨h1, h2⟩ := hβ t
      exact ⟨show 0 < 1 / 2 - (β t : ℝ) / 2 by linarith,
        show 1 / 2 - (β t : ℝ) / 2 < 1 by linarith⟩
    · intro hr
      obtain ⟨h1, h2⟩ := hr
      obtain ⟨t, ht⟩ := β.surjective ⟨1 - 2 * (r : ℝ), by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; constructor <;> linarith⟩
      exact ⟨t, Subtype.ext (show 1 / 2 - (β t : ℝ) / 2 = r by rw [ht]; ring)⟩
  refine ⟨ρ, ⟨hemb, hrange ▸ isOpen_Ioo.preimage continuous_subtype_val⟩, hrange, ?_, fun t => ?_⟩
  · show 1 / 2 - (β 0 : ℝ) / 2 = 1 / 2
    simp [β]
  · show (1 / 2 : ℝ) ≤ 1 / 2 - (β t : ℝ) / 2 ↔ t ≤ 0
    have h : (β t : ℝ) = (√(1 + t ^ 2))⁻¹ * t := by
      show (√(1 + ‖t‖ ^ 2))⁻¹ • t = _
      rw [Real.norm_eq_abs, sq_abs, smul_eq_mul]
    have hp : 0 < (√(1 + t ^ 2))⁻¹ := by positivity
    rw [h]
    constructor <;> intro ht <;> nlinarith

/-- **The surface is pushed into the handlebody** along a collar: the new piece `U'` is a
homeomorphic image of `U` by a map which agrees with the collar on the surface, the new surface
has a bicollar off `C`, and the part of the collar before it is embedded. -/
theorem exists_pushedSurface {C U : Set M} (hC : IsClosed C) (hcov : C ∪ U = univ) {m : ℕ}
    (e : U ≃ₜ Manifold3.handlebody m)
    (he : ∀ x : U, (x : M) ∈ C ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody m)) :
    ∃ (U' : Set M) (f : U ≃ₜ U') (k : C(↥(C ∩ U) × I, M)) (c : ↥(C ∩ U) × ℝ → M),
      IsClosed U' ∧ U' ⊆ U ∧ Disjoint U' C ∧ IsClosedEmbedding k ∧ range k ⊆ U ∧
      (∀ x, k (x, 0) = x) ∧ (∀ p, k p ∈ C ↔ p.2 = 0) ∧ (∀ p, k p ∈ U' ↔ p.2 = 1) ∧
      U \ range k ⊆ U' ∧ (∀ x : U, (f x : M) ∈ range k ↔ (x : M) ∈ C) ∧
      (∀ (x : ↥(C ∩ U)), (f ⟨x, x.2.2⟩ : M) = k (x, 1)) ∧
      IsOpenEmbedding c ∧ range c ⊆ U \ C ∧ (∀ x, c (x, 0) = k (x, 1)) ∧
      (∀ p, c p ∈ U' ↔ p.2 ≤ 0) ∧ ∀ p, c p ∈ range k ∪ C ↔ 0 ≤ p.2 := by
  have : CompactSpace (Manifold3.handlebody m) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody m)
  have : CompactSpace U := e.symm.compactSpace
  have hUc : IsClosed U := (isCompact_iff_compactSpace.2 this).isClosed
  have hU3 : TopManifold.IsTopologicalManifold 3 U :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      Manifold3.exists_halfSpaceChart_of_homeomorph_handlebody e x
  have hY : ∀ x : U, x ∈ TopManifold.boundary 3 U ↔ (x : M) ∈ C := fun x =>
    (Manifold3.mem_boundary_iff_of_homeomorph_handlebody e x).trans (he x).symm
  obtain ⟨k₀, hk₀, hk₀0, hk₀Y, hop⟩ := TopManifold.exists_boundaryCollar hU3
  let η : ↥(C ∩ U) ≃ₜ TopManifold.boundary 3 U :=
    { toFun := fun x => ⟨⟨x, x.2.2⟩, (hY _).2 x.2.1⟩
      invFun := fun y => ⟨y.1.1, (hY _).1 y.2, y.1.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let k₁ : C(↥(C ∩ U) × I, U) := k₀.comp ⟨fun p => (η p.1, p.2), by fun_prop⟩
  have hk₁ : IsClosedEmbedding k₁ :=
    hk₀.comp ((η.prodCongr (Homeomorph.refl I)).isClosedEmbedding)
  have hop₁ : IsOpen (k₁ '' {p | (p.2 : ℝ) < 1}) := by
    convert hop using 1
    ext y
    exact ⟨fun ⟨p, hp, h⟩ => ⟨(η p.1, p.2), hp, h⟩,
      fun ⟨p, hp, h⟩ => ⟨(η.symm p.1, p.2), hp, by
        show k₀ (η (η.symm p.1), p.2) = y
        rw [η.apply_symm_apply]; exact h⟩⟩
  have hk₁0 : ∀ x, (k₁ (x, 0) : M) = x := fun x => congrArg Subtype.val (hk₀0 (η x))
  have hk₁C : ∀ p, (k₁ p : M) ∈ C ↔ p.2 = 0 := fun p =>
    ⟨fun h => hk₀Y _ _ ((hY _).2 h), fun h => by
      obtain ⟨x, r⟩ := p
      subst h
      rw [hk₁0]
      exact x.2.1⟩
  -- the half of the collar, and the map squeezing the handlebody
  let half : I := ⟨1 / 2, by norm_num⟩
  obtain ⟨sh, hsh⟩ : ∃ sh : C(I, I), ∀ r, (sh r : ℝ) = r / 2 :=
    ⟨⟨fun r => ⟨(r : ℝ) / 2, by linarith [r.2.1], by linarith [r.2.2]⟩, by fun_prop⟩, fun r => rfl⟩
  let φ : C(I × I, I) :=
    ⟨fun p => ⟨p.1 + p.2 * (1 - p.1) / 2, by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1],
      by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]⟩, by fun_prop⟩
  obtain ⟨G, hGk₀, hGout₀⟩ := TopManifold.exists_collarPush_map hk₀ hop φ
    fun s => Subtype.ext (by simp [φ])
  have hGk : ∀ x τ s, G (k₁ (x, τ), s) = k₁ (x, φ (τ, s)) := fun x τ s => hGk₀ (η x) τ s
  have hGout : ∀ y, y ∉ range k₁ → ∀ s, G (y, s) = y := fun y hy => hGout₀ y fun ⟨p, hp⟩ =>
    hy ⟨(η.symm p.1, p.2), by
      show k₀ (η (η.symm p.1), p.2) = y
      rw [η.apply_symm_apply]; exact hp⟩
  have hG1 : ∀ x, ∀ r r' : I, (r' : ℝ) = (1 + r) / 2 → G (k₁ (x, r), 1) = k₁ (x, r') :=
    fun x r r' hr' => by
      rw [hGk]
      refine congrArg (fun r => k₁ (x, r)) (Subtype.ext ?_)
      show (r : ℝ) + ((1 : I) : ℝ) * (1 - r) / 2 = r'
      rw [hr', show ((1 : I) : ℝ) = 1 from rfl]
      ring
  let O : Set U := k₁ '' {p | (p.2 : ℝ) < 1 / 2}
  have hO : IsOpen O := by
    obtain ⟨V, hV, hVO⟩ := hk₁.isInducing.isOpen_iff.1
      ((isOpen_Iio (a := (1 / 2 : ℝ))).preimage
        (continuous_subtype_val.comp (continuous_snd (X := ↥(C ∩ U)) (Y := I))))
    have : O = V ∩ k₁ '' {p | (p.2 : ℝ) < 1} := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' : (p.2 : ℝ) < 1 / 2 := hp
        refine ⟨?_, p, show (p.2 : ℝ) < 1 by linarith, rfl⟩
        show p ∈ k₁ ⁻¹' V
        rw [hVO]
        exact hp'
      · rintro ⟨hy, p, -, rfl⟩
        have hy' : p ∈ k₁ ⁻¹' V := hy
        rw [hVO] at hy'
        exact ⟨p, hy', rfl⟩
    rw [this]
    exact hV.inter hop₁
  have hkO : ∀ p, k₁ p ∈ O ↔ (p.2 : ℝ) < 1 / 2 := fun p => hk₁.injective.mem_set_image
  let U' : Set M := Subtype.val '' Oᶜ
  have hmem : ∀ y : U, (y : M) ∈ U' ↔ y ∉ O := fun y => Subtype.val_injective.mem_set_image
  have hGU : ∀ y, G (y, 1) ∉ O := fun y => by
    by_cases hy : y ∈ range k₁
    · obtain ⟨⟨x, r⟩, rfl⟩ := hy
      rw [hG1 x r ⟨(1 + r) / 2, by linarith [r.2.1], by linarith [r.2.2]⟩ rfl, hkO]
      exact not_lt.2 (show (1 : ℝ) / 2 ≤ (1 + r) / 2 by linarith [r.2.1])
    · rw [hGout y hy]
      exact fun h => hy (image_subset_range _ _ h)
  let F : U → U' := fun y => ⟨G (y, 1), (hmem _).2 (hGU y)⟩
  have hFinj : Function.Injective F := fun y y' h => by
    have h' : G (y, 1) = G (y', 1) := Subtype.ext (congrArg (fun z : U' => (z : M)) h)
    by_cases hy : y ∈ range k₁ <;> by_cases hy' : y' ∈ range k₁
    · obtain ⟨⟨x, r⟩, rfl⟩ := hy
      obtain ⟨⟨x', r'⟩, rfl⟩ := hy'
      rw [hG1 x r ⟨(1 + r) / 2, by linarith [r.2.1], by linarith [r.2.2]⟩ rfl,
        hG1 x' r' ⟨(1 + r') / 2, by linarith [r'.2.1], by linarith [r'.2.2]⟩ rfl] at h'
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hk₁.injective h')
      have h2' : (1 + (r : ℝ)) / 2 = (1 + r') / 2 := congrArg Subtype.val h2
      rw [show x = x' from h1, show r = r' from Subtype.ext (by linarith)]
    · obtain ⟨⟨x, r⟩, rfl⟩ := hy
      rw [hGk, hGout y' hy'] at h'
      exact absurd ⟨_, h'⟩ hy'
    · obtain ⟨⟨x, r⟩, rfl⟩ := hy'
      rw [hGk, hGout y hy] at h'
      exact absurd ⟨_, h'.symm⟩ hy
    · rwa [hGout y hy, hGout y' hy'] at h'
  have hFsurj : Function.Surjective F := by
    rintro ⟨_, y, hy, rfl⟩
    by_cases hyr : y ∈ range k₁
    · obtain ⟨⟨x, r⟩, rfl⟩ := hyr
      have hr : (1 : ℝ) / 2 ≤ r := not_lt.1 fun h => hy ((hkO (x, r)).2 h)
      let r₂ : I := ⟨2 * r - 1, by linarith, by linarith [r.2.2]⟩
      exact ⟨k₁ (x, r₂), Subtype.ext (congrArg (fun z : U => (z : M))
        (hG1 x r₂ r (by show (r : ℝ) = (1 + (2 * (r : ℝ) - 1)) / 2; ring)))⟩
    · exact ⟨y, Subtype.ext (congrArg (fun z : U => (z : M)) (hGout y hyr 1))⟩
  let f : U ≃ₜ U' :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFinj, hFsurj⟩)
      (show Continuous F by fun_prop)
  have hfx : ∀ x, (f x : M) = G (x, 1) := fun x => rfl
  let k : C(↥(C ∩ U) × I, M) :=
    ⟨fun p => k₁ (p.1, sh p.2), by fun_prop⟩
  have hsh' : Function.Injective sh := fun r r' h => by
    have := congrArg Subtype.val h
    rw [hsh, hsh] at this
    exact Subtype.ext (by linarith)
  have hkr : ∀ y : U, (y : M) ∈ range k ↔ ∃ p, k₁ p = y ∧ (p.2 : ℝ) ≤ 1 / 2 := fun y => by
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨(p.1, sh p.2), Subtype.ext hp, by rw [hsh]; linarith [p.2.2.2]⟩
    · rintro ⟨⟨x, r⟩, rfl, hr⟩
      refine ⟨(x, ⟨2 * r, by linarith [r.2.1], by linarith [show (r : ℝ) ≤ 1 / 2 from hr]⟩), ?_⟩
      exact congrArg (fun r => (k₁ (x, r) : M)) (Subtype.ext (by rw [hsh]; simp))
  -- the bicollar
  obtain ⟨ρ, hρ, hρr, hρ0, hρle⟩ := exists_isOpenEmbedding_backwards
  let c : ↥(C ∩ U) × ℝ → M := fun p => k₁ (p.1, ρ p.2)
  have hρpos : ∀ t, ρ t ≠ 0 := fun t h => by
    have := hρr.subset (mem_range_self t)
    rw [h] at this
    exact lt_irrefl (0 : ℝ) this.1
  have hc : IsOpenEmbedding c := by
    refine ⟨IsEmbedding.subtypeVal.comp
      (hk₁.isEmbedding.comp (IsEmbedding.id.prodMap hρ.isEmbedding)), ?_⟩
    let P : Set (↥(C ∩ U) × I) := {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}
    have hP : IsOpen P := isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
    obtain ⟨V, hV, hVP⟩ := hk₁.isInducing.isOpen_iff.1 hP
    obtain ⟨V', hV', hV'V⟩ := isOpen_induced_iff.1 (hV.inter hop₁)
    have : range c = V' ∩ Cᶜ := by
      ext y
      constructor
      · rintro ⟨⟨x, t⟩, rfl⟩
        have hp : (x, ρ t) ∈ P := hρr.subset (mem_range_self t)
        refine ⟨(hV'V ▸ ⟨(hVP ▸ hp : (x, ρ t) ∈ k₁ ⁻¹' V), (x, ρ t), hp.2, rfl⟩ :
          k₁ (x, ρ t) ∈ Subtype.val ⁻¹' V'), fun hC' => hρpos t ((hk₁C _).1 hC')⟩
      · rintro ⟨hy, hyC⟩
        have hyU : y ∈ U := (hcov.symm ▸ mem_univ y : y ∈ C ∪ U).resolve_left hyC
        obtain ⟨hyV, ⟨x, r⟩, -, hxr⟩ : (⟨y, hyU⟩ : U) ∈ V ∩ k₁ '' {p | (p.2 : ℝ) < 1} :=
          hV'V ▸ hy
        have : (x, r) ∈ P := by
          rw [← hVP]
          show k₁ (x, r) ∈ V
          rw [hxr]; exact hyV
        obtain ⟨t, rfl⟩ := hρr.symm.subset this
        exact ⟨(x, t), congrArg Subtype.val hxr⟩
    rw [this]
    exact hV'.inter hC.isOpen_compl
  refine ⟨U', f, k, c, hUc.isClosedEmbedding_subtypeVal.isClosedMap _ hO.isClosed_compl,
    by rintro _ ⟨y, -, rfl⟩; exact y.2, ?_, 
    hUc.isClosedEmbedding_subtypeVal.comp
      (hk₁.comp (IsClosedEmbedding.id.prodMap (sh.continuous.isClosedEmbedding hsh'))),
    ?_, fun x => ?_,
    fun p => ?_, fun p => ?_, ?_, fun x => ?_, fun x => ?_, hc, ?_, fun x => ?_, fun p => ?_,
    fun p => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hyC
    exact hy ⟨(η.symm ⟨y, (hY y).2 hyC⟩, 0), show ((0 : I) : ℝ) < 1 / 2 by norm_num,
      Subtype.ext (hk₁0 _)⟩
  · rintro _ ⟨p, rfl⟩
    exact (k₁ (p.1, sh p.2)).2
  · show (k₁ (x, sh 0) : M) = x
    rw [show sh 0 = 0 from Subtype.ext (by rw [hsh]; simp)]
    exact hk₁0 x
  · show (k₁ (p.1, sh p.2) : M) ∈ C ↔ _
    rw [hk₁C]
    refine ⟨fun h => Subtype.ext ?_, fun h => Subtype.ext ?_⟩
    · have := congrArg Subtype.val h
      rw [hsh] at this
      show (p.2 : ℝ) = 0
      simpa using this
    · show (sh p.2 : ℝ) = 0
      rw [hsh, h]; simp
  · show (k₁ (p.1, sh p.2) : M) ∈ U' ↔ _
    rw [hmem, hkO, hsh, not_lt]
    refine ⟨fun h => Subtype.ext (le_antisymm p.2.2.2 ?_), fun h => by rw [h]; simp⟩
    show (1 : ℝ) ≤ p.2
    linarith
  · rintro y ⟨hyU, hyk⟩
    refine (hmem ⟨y, hyU⟩).2 fun hyO => hyk ?_
    obtain ⟨p, hp, hpy⟩ := hyO
    exact (hkr ⟨y, hyU⟩).2 ⟨p, hpy, hp.le⟩
  · refine (hkr (G (x, 1))).trans ?_
    constructor
    · rintro ⟨⟨x', r'⟩, h, hr'⟩
      have h' : k₁ (x', r') = G (x, 1) := h
      by_cases hx : x ∈ range k₁
      · obtain ⟨⟨x₁, r⟩, rfl⟩ := hx
        rw [hG1 x₁ r ⟨(1 + r) / 2, by linarith [r.2.1], by linarith [r.2.2]⟩ rfl] at h'
        have h2 : (r' : ℝ) = (1 + r) / 2 :=
          congrArg Subtype.val (Prod.ext_iff.1 (hk₁.injective h')).2
        exact (hk₁C _).2 (Subtype.ext (le_antisymm (show (r : ℝ) ≤ 0 by linarith) r.2.1))
      · rw [hGout x hx] at h'
        exact absurd ⟨_, h'⟩ hx
    · intro hx
      obtain ⟨⟨x₁, r⟩, rfl⟩ : x ∈ range k₁ :=
        ⟨(η.symm ⟨x, (hY x).2 hx⟩, 0), Subtype.ext (hk₁0 _)⟩
      obtain rfl : r = 0 := (hk₁C _).1 hx
      exact ⟨(x₁, half), (hG1 x₁ 0 half (by simp [half])).symm, le_rfl⟩
  · show (G (⟨x, x.2.2⟩, 1) : M) = k₁ (x, sh 1)
    rw [show (⟨(x : M), x.2.2⟩ : U) = k₁ (x, 0) from Subtype.ext (hk₁0 x).symm,
      hG1 x 0 (sh 1) (by rw [hsh]; simp)]
  · rintro _ ⟨⟨x, t⟩, rfl⟩
    exact ⟨(k₁ (x, ρ t)).2, fun h => hρpos t ((hk₁C _).1 h)⟩
  · exact congrArg (fun r => (k₁ (x, r) : M))
      (Subtype.ext (by rw [hρ0, hsh]; norm_num : (ρ 0 : ℝ) = sh 1))
  · show (k₁ (p.1, ρ p.2) : M) ∈ U' ↔ _
    rw [hmem, hkO, not_lt]
    exact hρle p.2
  · show (k₁ (p.1, ρ p.2) : M) ∈ range k ∪ C ↔ _
    rw [mem_union, hkr, or_iff_left fun h => hρpos p.2 ((hk₁C _).1 h)]
    constructor
    · rintro ⟨q, hq, hq'⟩
      rw [hk₁.injective hq] at hq'
      by_contra hneg
      have h1 := (hρle p.2).2 (not_le.1 hneg).le
      have h2 : (ρ p.2 : ℝ) = ρ 0 := by rw [hρ0]; exact le_antisymm hq' h1
      exact hneg (hρ.injective (Subtype.ext h2)).ge
    · intro hpos
      refine ⟨_, rfl, ?_⟩
      rcases hpos.eq_or_lt with h | h
      · show (ρ p.2 : ℝ) ≤ 1 / 2
        rw [← h, hρ0]
      · exact (lt_of_not_ge fun h' => absurd ((hρle p.2).1 h') (not_le.2 h)).le

/-- **A piece on the nonnegative side of a bicollar**, open off the surface, is a manifold
bounded by the surface and the part of the boundary in it. -/
theorem isTopologicalManifold_and_boundary_of_collar (hM : TopManifold.IsTopologicalManifold 3 M)
    {C S : Set M} {c : ↥S × ℝ → M} (hc : IsOpenEmbedding c) (hc0 : ∀ x, c (x, 0) = x)
    (hcC : ∀ p, c p ∈ C ↔ 0 ≤ p.2) (hsub : S ⊆ C) (hopen : IsOpen (C \ S))
    (hS : ∀ x : S, ∃ χ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ χ.source) :
    TopManifold.IsTopologicalManifold 3 C ∧
      Subtype.val '' TopManifold.boundary 3 C = S ∪ (TopManifold.boundary 3 M ∩ C) := by
  have := hM.secondCountableTopology
  have hflat : ∀ x : C, (x : M) ∈ S → ∃ Φ : OpenPartialHomeomorph C (EuclideanHalfSpace 3),
      x ∈ Φ.source ∧ (Φ x).1 0 = 0 := fun x hx => by
    obtain ⟨χ, hχ⟩ := hS ⟨x, hx⟩
    have : Nonempty (↥S × ℝ) := ⟨(⟨x, hx⟩, 0)⟩
    have hinv : (hc.toOpenPartialHomeomorph c).symm (x : M) = (⟨x, hx⟩, 0) := by
      conv_lhs => rw [show (x : M) = c (⟨x, hx⟩, 0) from (hc0 ⟨x, hx⟩).symm]
      exact hc.toOpenPartialHomeomorph_left_inv c
    have hfs : TopManifold.IsFlatSideAt 2 C (x : M) := by
      refine ⟨(hc.toOpenPartialHomeomorph c).symm.trans
        (χ.prod (OpenPartialHomeomorph.refl ℝ)), ?_, ?_, fun z hz => ?_⟩
      · refine ⟨⟨(⟨x, hx⟩, 0), mem_univ _, hc0 _⟩, ?_⟩
        show (hc.toOpenPartialHomeomorph c).symm (x : M) ∈ χ.source ×ˢ univ
        rw [hinv]
        exact ⟨hχ, mem_univ _⟩
      · show ((hc.toOpenPartialHomeomorph c).symm (x : M)).2 = 0
        rw [hinv]
      · obtain ⟨⟨p, -, rfl⟩, -⟩ := hz
        show 0 ≤ ((hc.toOpenPartialHomeomorph c).symm (c p)).2 ↔ c p ∈ C
        rw [hc.toOpenPartialHomeomorph_left_inv c, hcC]
    exact hfs.exists_halfSpace_chart x.2
  have hi₁ : IsOpenEmbedding (Subtype.val : ↥(C \ S) → M) := hopen.isOpenEmbedding_subtypeVal
  have hi₂ : IsOpenEmbedding (inclusion (sdiff_subset : C \ S ⊆ C)) :=
    ⟨IsEmbedding.inclusion _, by
      rw [range_inclusion]
      exact hopen.preimage continuous_subtype_val⟩
  have hoff : ∀ x : C, (x : M) ∉ S →
      (x ∈ TopManifold.boundary 3 C ↔ (x : M) ∈ TopManifold.boundary 3 M) := fun x hx => by
    have h₁ := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hi₁ ⟨x, x.2, hx⟩
    have h₂ := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hi₂ ⟨x, x.2, hx⟩
    exact h₂.trans h₁.symm
  refine ⟨TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_, ?_⟩
  · by_cases hx : (x : M) ∈ S
    · obtain ⟨Φ, hΦ, -⟩ := hflat x hx
      exact ⟨Φ, hΦ⟩
    · obtain ⟨Φ, hΦ⟩ := TopManifold.IsTopologicalManifold.exists_halfSpace_chart hM (x : M)
      have : Nonempty ↥(C \ S) := ⟨⟨x, x.2, hx⟩⟩
      exact ⟨((hi₁.toOpenPartialHomeomorph _).trans Φ).lift_openEmbedding hi₂, ⟨x, x.2, hx⟩,
        ⟨mem_univ _, hΦ⟩, rfl⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxS : (x : M) ∈ S
      · exact .inl hxS
      · exact .inr ⟨(hoff x hxS).1 hx, x.2⟩
    · intro hy
      by_cases hyS : y ∈ S
      · exact ⟨⟨y, hsub hyS⟩, hflat ⟨y, hsub hyS⟩ hyS, rfl⟩
      · obtain ⟨hyb, hyC⟩ := hy.resolve_left hyS
        exact ⟨⟨y, hyC⟩, (hoff ⟨y, hyC⟩ hyS).2 hyb, rfl⟩

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {g : ℕ}
  {C U : Set M} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- **The collar.** -/
theorem exists_ballCut (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (hd : IsBorderedDiagramOf ((𝓡∂ 3).boundary M) φ g C U a b l) :
    ∃ (C' U' : Set M) (h : ↥(C ∩ U) ≃ₜ ↥(C' ∩ U')) (a' : Fin g → Circle → M)
      (b' : Fin (g + 1) → Circle → M) (l' : Fin 2 → Circle → M) (B : Set M)
      (K : C(↥(C' ∩ U') × Icc (0 : ℝ) 1, M)) (D : Fin g → C(closedBall (0 : ℂ) 1, M))
      (G : Fin 2 → C(Circle × Icc (0 : ℝ) 1, M)),
      C' ∪ U' = univ ∧ IsClosed C' ∧ IsClosed U' ∧ Disjoint U' ((𝓡∂ 3).boundary M) ∧
      (∃ c : ↥(C' ∩ U') × ℝ → M, IsOpenEmbedding c ∧ Disjoint (range c) ((𝓡∂ 3).boundary M) ∧
        (∀ x, c (x, 0) = x) ∧ (∀ p, c p ∈ U' ↔ p.2 ≤ 0) ∧ ∀ p, c p ∈ C' ↔ 0 ≤ p.2) ∧
      (∃ e : U' ≃ₜ Manifold3.handlebody (g + 1),
        ∀ x : U', (x : M) ∈ C' ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (g + 1))) ∧
      (∀ j, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ U' ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ C' ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = b' j u) ∧
      IsCarried h a a' ∧ IsCarried h b b' ∧ IsCarried h l l' ∧
      IsBallCut ((𝓡∂ 3).boundary M) φ C' (C' ∩ U') B a' l' K D G ∧
      TopManifold.IsTopologicalManifold 3 C' ∧
      Subtype.val '' TopManifold.boundary 3 C' = C' ∩ U' ∪ (𝓡∂ 3).boundary M := by
  obtain ⟨e, he⟩ := hd.exists_homeomorph
  obtain ⟨U', f, k, c, hU'c, hU'U, hU'C, hk, hkU, hk0, hkC, hkU', hsdiff, hfC, hfS, hc, hcU, hc0,
    hcU', hcC⟩ := exists_pushedSurface hd.isClosed hd.union_eq_univ e he
  obtain ⟨D, G, hD, hDD, hDG, hG, hGG, hball⟩ := hd.exists_cut
  set bd : Set M := (𝓡∂ 3).boundary M
  have := hφ.compactSpace
  have : CompactSpace (Manifold3.handlebody (g + 1)) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody (g + 1))
  have : CompactSpace U := e.symm.compactSpace
  have : CompactSpace ↥(C ∩ U) := isCompact_iff_compactSpace.1
    ((isCompact_iff_compactSpace.2 ‹CompactSpace U›).inter_left hd.isClosed)
  have hbdc : IsClosed bd := by
    rw [← hφ.boundary_eq]
    exact TopManifold.isClosed_boundary_of_forall_exists_chart fun x =>
      hφ.isTopologicalManifold.exists_halfSpace_chart x
  have hbdU : ∀ x ∈ bd, x ∉ U := fun x hx hxU => disjoint_left.1 hd.disjoint_boundary hxU hx
  have hbdC : bd ⊆ C := fun x hx =>
    (hd.union_eq_univ.symm ▸ mem_univ x : x ∈ C ∪ U).resolve_right (hbdU x hx)
  let C' : Set M := C ∪ range k
  have hS' : C' ∩ U' = range fun x => k (x, 1) := by
    ext y
    constructor
    · rintro ⟨hy | ⟨⟨x, r⟩, rfl⟩, hy'⟩
      · exact absurd hy (disjoint_left.1 hU'C hy')
      · exact ⟨x, by rw [show r = 1 from (hkU' (x, r)).1 hy']⟩
    · rintro ⟨x, rfl⟩
      exact ⟨.inr (mem_range_self _), (hkU' (x, 1)).2 rfl⟩
  let h₀ : ↥(C ∩ U) → ↥(C' ∩ U') := fun x => ⟨k (x, 1), hS'.symm ▸ mem_range_self x⟩
  have h₀inj : Function.Injective h₀ := fun x y hxy =>
    (Prod.ext_iff.1 (hk.injective (congrArg Subtype.val hxy))).1
  have h₀surj : Function.Surjective h₀ := fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := hS'.subset hy
    exact ⟨x, rfl⟩
  let h : ↥(C ∩ U) ≃ₜ ↥(C' ∩ U') :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h₀ ⟨h₀inj, h₀surj⟩)
      (show Continuous h₀ by fun_prop)
  have hh : ∀ x, (h x : M) = k (x, 1) := fun x => rfl
  let aC : ∀ i u, ↥(C ∩ U) := fun i u => ⟨a i u, (hd.lower_isEmbedding.1 i).2 (mem_range_self u)⟩
  let bC : ∀ j u, ↥(C ∩ U) := fun j u => ⟨b j u, (hd.upper_isEmbedding j).2 (mem_range_self u)⟩
  let lC : ∀ s u, ↥(C ∩ U) := fun s u => ⟨l s u, (hd.lower_isEmbedding.2 s).2 (mem_range_self u)⟩
  have hsymm : ∀ (x : ↥(C' ∩ U')) (y : ↥(C ∩ U)), (x : M) = (h y : M) → h.symm x = y :=
    fun x y hxy => h.symm_apply_eq.2 (Subtype.ext hxy)
  let D' : Fin g → C(closedBall (0 : ℂ) 1, M) := fun i => ⟨D i, (hD i).1.continuous⟩
  let G' : Fin 2 → C(Circle × Icc (0 : ℝ) 1, M) := fun s => ⟨G s, (hG s).1.continuous⟩
  let K : C(↥(C' ∩ U') × Icc (0 : ℝ) 1, M) := k.comp ⟨fun p => (h.symm p.1, p.2), by fun_prop⟩
  have hK : range K = range k := by
    ext y
    exact ⟨fun ⟨p, hp⟩ => ⟨(h.symm p.1, p.2), hp⟩,
      fun ⟨p, hp⟩ => ⟨(h p.1, p.2), by
        show k (h.symm (h p.1), p.2) = y
        rw [h.symm_apply_apply]; exact hp⟩⟩
  let B : Set M := C \ (U ∪ bd ∪ (⋃ i, range (D i)) ∪ ⋃ s, range (G s))
  let c' : ↥(C' ∩ U') × ℝ → M := fun p => c (h.symm p.1, p.2)
  have hc' : IsOpenEmbedding c' :=
    hc.comp (h.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  have hc'0 : ∀ x, c' (x, 0) = x := fun x => by
    show c (h.symm x, 0) = x
    rw [hc0, ← hh, h.apply_symm_apply]
  have hc'C : ∀ p, c' p ∈ C' ↔ 0 ≤ p.2 := fun p => by
    show c _ ∈ C ∪ range k ↔ _
    rw [union_comm]
    exact hcC _
  have hC'c : IsClosed C' := hd.isClosed.union hk.isClosed_range
  have hcov : C' ∪ U' = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ C
    · exact .inl (.inl hy)
    by_cases hy' : y ∈ range k
    · exact .inl (.inr hy')
    exact .inr (hsdiff ⟨(hd.union_eq_univ.symm ▸ mem_univ y : y ∈ C ∪ U).resolve_left hy, hy'⟩)
  have hrim : ∀ (i : Fin g) z (u : Circle), ((z : closedBall (0 : ℂ) 1) : ℂ) = u →
      ∀ x : ↥(C' ∩ U'), (x : M) = h (aC i u) → D i z = K (x, 0) := fun i z u hzu x hx => by
    show D i z = k (h.symm x, 0)
    rw [hsymm x _ hx, hk0]
    exact (hD i).2.2.2.2 z u hzu
  refine ⟨C', U', h, fun i u => h (aC i u), fun j u => h (bC j u), fun s u => h (lC s u), B, K,
    D', G', hcov, hC'c, hU'c, hd.disjoint_boundary.mono_left hU'U,
    ⟨c', hc', ?_, hc'0, fun p => hcU' _, hc'C⟩, ⟨f.symm.trans e, fun x => ?_⟩, fun j => ?_,
    fun i u => ⟨aC i u, rfl, rfl⟩, fun j u => ⟨bC j u, rfl, rfl⟩, fun s u => ⟨lC s u, rfl, rfl⟩,
    ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ hp
    exact hbdU _ hp (hcU (mem_range_self _)).1
  · show (x : M) ∈ C ∪ range k ↔ _
    rw [mem_union, or_iff_right (disjoint_left.1 hU'C x.2), Homeomorph.trans_apply, ← he, ← hfC,
      f.apply_symm_apply]
  · obtain ⟨F, hF, hFU, hFC, hFb⟩ := hd.upper_bounds j
    refine ⟨fun z => f ⟨F z, hFU (mem_range_self z)⟩,
      IsEmbedding.subtypeVal.comp (f.isEmbedding.comp (hF.codRestrict U fun z => hFU ⟨z, rfl⟩)),
      by rintro _ ⟨z, rfl⟩; exact (f _).2, fun z => ?_, fun z u hzu => ?_⟩
    · show (f ⟨F z, _⟩ : M) ∈ C ∪ range k ↔ _
      rw [mem_union, or_iff_right (disjoint_left.1 hU'C (f _).2), hfC]
      exact hFC z
    · show (f ⟨F z, _⟩ : M) = h (bC j u)
      rw [hh, ← hfS]
      exact congrArg (fun x => (f x : M)) (Subtype.ext (hFb z u hzu))
  · exact
    { isCompact := hC'c.isCompact
      ball_subset := fun y hy => .inl hy.1
      isOpen_ball := by
        have hcl : IsClosed (range K ∪ bd ∪ (⋃ i, range (D' i)) ∪ ⋃ s, range (G' s)) :=
          (((hK ▸ hk.isClosed_range).union hbdc).union (isClosed_iUnion_of_finite fun i =>
            (isCompact_range (D' i).continuous).isClosed)).union (isClosed_iUnion_of_finite fun s =>
              (isCompact_range (G' s).continuous).isClosed)
        convert hcl.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ C'))) using 1
        ext ⟨y, hy⟩
        simp only [mem_preimage, mem_compl_iff, hK]
        constructor
        · rintro ⟨hyC, hny⟩ (((⟨p, rfl⟩ | hyb) | hyD) | hyG)
          · exact hny (.inl (.inl (.inl (hkU (mem_range_self p)))))
          · exact hny (.inl (.inl (.inr hyb)))
          · exact hny (.inl (.inr hyD))
          · exact hny (.inr hyG)
        · intro hny
          have hyC : y ∈ C := hy.resolve_right fun h' => hny (.inl (.inl (.inl h')))
          refine ⟨hyC, ?_⟩
          rintro (((hyU | hyb) | hyD) | hyG)
          · exact hny (.inl (.inl (.inl ⟨(⟨y, hyC, hyU⟩, 0), hk0 _⟩)))
          · exact hny (.inl (.inl (.inr hyb)))
          · exact hny (.inl (.inr hyD))
          · exact hny (.inr hyG)
      nonempty_homeomorph := hball
      sdiff_eq := by
        rw [hK]
        ext y
        constructor
        · rintro ⟨hy, hny⟩
          by_contra hno
          refine hny ⟨hy.resolve_right fun h' => hno (.inl (.inl (.inl h'))), ?_⟩
          rintro (((hyU | hyb) | hyD) | hyG)
          · exact hno (.inl (.inl (.inl ⟨(⟨y, hy.resolve_right fun h' =>
              hno (.inl (.inl (.inl h'))), hyU⟩, 0), hk0 _⟩)))
          · exact hno (.inl (.inl (.inr hyb)))
          · exact hno (.inl (.inr hyD))
          · exact hno (.inr hyG)
        · rintro (((hyk | hyb) | hyD) | hyG)
          · exact ⟨.inr hyk, fun hy => hy.2 (.inl (.inl (.inl (hkU hyk))))⟩
          · exact ⟨.inl (hbdC hyb), fun hy => hy.2 (.inl (.inl (.inr hyb)))⟩
          · obtain ⟨i, hi⟩ := mem_iUnion.1 hyD
            exact ⟨.inl ((hD i).2.1 hi), fun hy => hy.2 (.inl (.inr hyD))⟩
          · obtain ⟨s, hs⟩ := mem_iUnion.1 hyG
            exact ⟨.inl ((hG s).2.1 hs), fun hy => hy.2 (.inr hyG)⟩
      collar_isEmbedding :=
        hk.isEmbedding.comp (h.symm.prodCongr (Homeomorph.refl _)).isEmbedding
      collar_one := fun x => by
        show k (h.symm x, 1) = x
        rw [← hh, h.apply_symm_apply]
      collar_boundary := hK ▸ hd.disjoint_boundary.mono_left hkU
      disc_isEmbedding := fun i => ⟨(hD i).1, (hD i).2.2.1⟩
      disc_boundary := hrim
      disc_mem_iff := fun i z => by
        rw [hK]
        refine ⟨fun hz => ((hD i).2.2.2.1 z).1 (hkU hz), fun hz => ⟨(aC i ⟨z, ?_⟩, 0), ?_⟩⟩
        · exact mem_sphere_zero_iff_norm.2 hz
        · rw [hk0]
          exact ((hD i).2.2.2.2 z _ rfl).symm
      disc_disjoint := ⟨hDD, hDG⟩
      annulus_isEmbedding := fun s => (hG s).1
      annulus_zero := fun s u x hx => by
        show G s (u, _) = k (h.symm x, 0)
        rw [hsymm x (lC s u) hx, hk0]
        exact (hG s).2.2.2.2.1 u
      annulus_mem_iff := fun s u r => by
        rw [hK]
        refine ⟨fun hz => congrArg Subtype.val (((hG s).2.2.1 u r).1 (hkU hz)), fun hr => ?_⟩
        obtain rfl : r = 0 := Subtype.ext hr
        exact ⟨(lC s u, 0), (hk0 _).trans ((hG s).2.2.2.2.1 u).symm⟩
      annulus_boundary_iff := fun s u r =>
        ((hG s).2.2.2.1 u r).trans ⟨congrArg Subtype.val, fun hr => Subtype.ext hr⟩
      annulus_one := fun s t => (hG s).2.2.2.2.2 t
      annulus_meet := hGG }
  · let ζ : ↥(C' ∩ U') ≃ₜ TopManifold.boundary 3 U :=
      h.symm.trans
        { toFun := fun x => ⟨⟨x, x.2.2⟩,
            (Manifold3.mem_boundary_iff_of_homeomorph_handlebody e _).2 ((he _).1 x.2.1)⟩
          invFun := fun y => ⟨y.1.1,
            (he _).2 ((Manifold3.mem_boundary_iff_of_homeomorph_handlebody e _).1 y.2), y.1.2⟩
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
    have hdiff : C' \ (C' ∩ U') = U'ᶜ := by
      ext y
      exact ⟨fun hy hy' => hy.2 ⟨hy.1, hy'⟩, fun hy =>
        ⟨(hcov.symm ▸ mem_univ y : y ∈ C' ∪ U').resolve_right hy, fun hy' => hy hy'.2⟩⟩
    obtain ⟨h1, h2⟩ := isTopologicalManifold_and_boundary_of_collar hφ.isTopologicalManifold hc'
      hc'0 hc'C inter_subset_left (hdiff ▸ hU'c.isOpen_compl) fun x => by
        obtain ⟨Ψ, hΨ⟩ := TopManifold.exists_chart_boundary (n := 2) (ζ x)
        exact ⟨ζ.transOpenPartialHomeomorph Ψ, hΨ⟩
    refine ⟨h1, h2.trans ?_⟩
    rw [hφ.boundary_eq, inter_eq_left.2 (hbdC.trans subset_union_left)]

end FloerTheory.BorderedUniqueness

end
