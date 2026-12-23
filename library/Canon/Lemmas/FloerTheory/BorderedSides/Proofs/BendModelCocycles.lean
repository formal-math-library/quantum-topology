/-
Local cocycles of the level of the bend model, extended over the body above it.
-/
import Canon.Lemmas.FloerAnalysis.MOV.StarPotential
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendModelBody
import Canon.Lemmas.Sutured.Slides.PotentialExtension

/-!
# Cocycles of the model of a bend

Cocycles on two closed pieces which are trivial near their common part glue.  A cocycle of the
level of the bend model with a potential on the negative oval is, up to a potential, the restriction
of one of the body above the level, by the retraction onto the level and the plane.  Along the
half shell of the coordinates of the flat level every cocycle has a potential, as the half shell is
star shaped in polar coordinates.

## Main definitions

* `FloerTheory.BorderedSides.modelLevel`, `FloerTheory.BorderedSides.halfShell`: the two sets.

## Main results

* `FloerTheory.BorderedSides.exists_gluedCocycle`: gluing.
* `FloerTheory.BorderedSides.exists_bodyExtension`: the extension over the body.
* `FloerTheory.BorderedSides.exists_follows_halfShell`: potentials along the half shell.
-/

open scoped Topology
open Set Filter Metric Canon Canon.BirthModel FloerAnalysis IsLocalCocycle

noncomputable section

namespace FloerTheory.BorderedSides

section Glue

variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- A change by a potential keeps the cocycle. -/
theorem isLocalCocycle_gauge {φ : X → X → G} (hφ : IsLocalCocycle φ) (u : X → G) :
    IsLocalCocycle fun x y => (u x)⁻¹ * φ x y * u y :=
  ⟨fun x => by simp [hφ.self],
    fun x => (hφ.trans x).mono fun y hy => hy.mono fun z hz => by simp [hz, mul_assoc]⟩

/-- **Gluing.**  Two cocycles on closed pieces which cover the space, each trivial near the common
part, are the restrictions of one. -/
theorem exists_gluedCocycle {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) {α β : X → X → G} (hαs : ∀ x ∈ A, α x x = 1) (hβs : ∀ x ∈ B, β x x = 1)
    (hα : ∀ x ∈ A, ∀ᶠ y in 𝓝[A] x, ∀ᶠ z in 𝓝[A] y, α x z = α x y * α y z)
    (hβ : ∀ x ∈ B, ∀ᶠ y in 𝓝[B] x, ∀ᶠ z in 𝓝[B] y, β x z = β x y * β y z)
    (hαt : ∀ x ∈ A ∩ B, ∀ᶠ y in 𝓝 x, y ∈ A → ∀ᶠ z in 𝓝[A] y, α y z = 1)
    (hβt : ∀ x ∈ A ∩ B, ∀ᶠ y in 𝓝 x, y ∈ B → ∀ᶠ z in 𝓝[B] y, β y z = 1) :
    ∃ γ : X → X → G, IsLocalCocycle γ ∧ (∀ x ∈ A, ∀ y ∈ A, γ x y = α x y) ∧
      ∀ x ∈ B, ∀ᶠ y in 𝓝[B] x, γ x y = β x y := by
  classical
  let γ : X → X → G := fun x y =>
    if x ∈ A ∧ y ∈ A then α x y else if x ∈ B ∧ y ∈ B then β x y else 1
  have hγA : ∀ x ∈ A, ∀ y ∈ A, γ x y = α x y := fun x hx y hy => if_pos ⟨hx, hy⟩
  have hγB : ∀ x y, x ∉ A ∨ y ∉ A → x ∈ B → y ∈ B → γ x y = β x y := fun x y h hx hy => by
    rw [show γ x y = _ from if_neg fun h' => h.elim (· h'.1) (· h'.2), if_pos ⟨hx, hy⟩]
  have hnA : ∀ x, x ∉ B → ∀ᶠ y in 𝓝 x, y ∈ A ∧ y ∉ B := fun x hx => by
    filter_upwards [hB.isOpen_compl.mem_nhds hx] with y hy
    exact ⟨(hAB.symm.subset (mem_univ y)).resolve_right hy, hy⟩
  have hnB : ∀ x, x ∉ A → ∀ᶠ y in 𝓝 x, y ∈ B ∧ y ∉ A := fun x hx => by
    filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy
    exact ⟨(hAB.symm.subset (mem_univ y)).resolve_left hy, hy⟩
  -- near the common part everything is trivial
  have htriv : ∀ x ∈ A ∩ B, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, γ y z = 1 := fun x hx => by
    filter_upwards [hαt x hx, hβt x hx] with y h1 h2
    have h1' : y ∈ A → ∀ᶠ z in 𝓝 y, z ∈ A → α y z = 1 := fun h =>
      eventually_nhdsWithin_iff.1 (h1 h)
    have h2' : y ∈ B → ∀ᶠ z in 𝓝 y, z ∈ B → β y z = 1 := fun h =>
      eventually_nhdsWithin_iff.1 (h2 h)
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B
    · filter_upwards [h1' hyA, h2' hyB] with z h3 h4
      by_cases hzA : z ∈ A
      · rw [hγA y hyA z hzA, h3 hzA]
      · have hzB := (hAB.symm.subset (mem_univ z)).resolve_left hzA
        rw [hγB y z (.inr hzA) hyB hzB, h4 hzB]
    · filter_upwards [h1' hyA, hnA y hyB] with z h3 hz
      rw [hγA y hyA z hz.1, h3 hz.1]
    · filter_upwards [h2' hyB, hnB y hyA] with z h4 hz
      rw [hγB y z (.inl hyA) hyB hz.1, h4 hz.1]
    · exact absurd (hAB.symm.subset (mem_univ y)) fun h => h.elim hyA hyB
  have hself : ∀ x, γ x x = 1 := fun x => by
    rcases em (x ∈ A) with h | h
    · rw [hγA x h x h, hαs x h]
    · have hxB := (hAB.symm.subset (mem_univ x)).resolve_left h
      rw [hγB x x (.inl h) hxB hxB, hβs x hxB]
  refine ⟨γ, ⟨hself, fun x => ?_⟩, hγA, fun x hx => ?_⟩
  · by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · have h := htriv x ⟨hxA, hxB⟩
      filter_upwards [h, h.self_of_nhds.eventually_nhds] with y hy hy'
      filter_upwards [hy, hy'] with z hz hz'
      rw [hy'.self_of_nhds, hz, hz', one_mul]
    · filter_upwards [hnA x hxB, eventually_nhdsWithin_iff.1 (hα x hxA),
        (hnA x hxB).eventually_nhds] with y hy htr hy'
      filter_upwards [eventually_nhdsWithin_iff.1 (htr hy.1), hy'] with z hz hz'
      rw [hγA x hxA z hz'.1, hγA x hxA y hy.1, hγA y hy.1 z hz'.1, hz hz'.1]
    · filter_upwards [hnB x hxA, eventually_nhdsWithin_iff.1 (hβ x hxB),
        (hnB x hxA).eventually_nhds] with y hy htr hy'
      filter_upwards [eventually_nhdsWithin_iff.1 (htr hy.1), hy'] with z hz hz'
      rw [hγB x z (.inl hxA) hxB hz'.1, hγB x y (.inl hxA) hxB hy.1,
        hγB y z (.inl hy.2) hy.1 hz'.1, hz hz'.1]
    · exact absurd (hAB.symm.subset (mem_univ x)) fun h => h.elim hxA hxB
  · by_cases hxA : x ∈ A
    · have h := (hβt x ⟨hxA, hx⟩).self_of_nhds hx
      filter_upwards [h, nhdsWithin_le_nhds (htriv x ⟨hxA, hx⟩).self_of_nhds] with y hy hy'
      rw [hy', hy]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hγB x y (.inl hxA) hx hy

end Glue

/-- The level of the model in the ball of radius `128`. -/
def modelLevel : Set Space := {p | ‖p‖ ≤ 128 ∧ height 1 (-1) 0 p = 0}

/-- The half shell of the coordinates of the flat level. -/
def halfShell : Set Space := {p | 0 ≤ levelCoords p 0 ∧ ‖levelCoords p‖ ∈ Ioo (82 : ℝ) 90}

/-- **The half shell lies in the body**, off the core, where the two levels agree. -/
theorem halfShell_spec {p : Space} (hp : p ∈ halfShell) : p ∈ upperBody ∧ 46 ≤ ‖p‖ ∧
    (levelCoords p 0 = 0 ↔ height 1 (-1) 0 p = 0) := by
  obtain ⟨hn, hc, -⟩ := norm_of_levelCoords p
  have h46 := hc hp.2.1.le
  have hh : height 1 (-1) 0 p = flat 1 (-1) p := height_zero_eq_flat 1 (-1) (by nlinarith)
  refine ⟨⟨hn hp.2.2.le, ?_⟩, h46, by rw [hh, flat_eq_zero_iff_levelCoords]⟩
  rw [hh, flat_nonneg_iff_levelCoords]
  exact hp.1

variable {G : Type*} [Group G]

/-- **The extension over the body.** -/
theorem exists_bodyExtension {φ : modelLevel → modelLevel → G} (hφ : IsLocalCocycle φ)
    (hb : Killed φ (Subtype.val ⁻¹' range (BendLevel.ovalLoop (-1) 2))) :
    ∃ (ψ : upperBody → upperBody → G) (u : modelLevel → G), IsLocalCocycle ψ ∧
      ∀ (p : modelLevel) (hp : (p : Space) ∈ upperBody), ∀ᶠ q : modelLevel in 𝓝 p,
        ∀ hq : (q : Space) ∈ upperBody,
        ψ ⟨p, hp⟩ ⟨q, hq⟩ = (u p)⁻¹ * φ p q * u q := by
  classical
  obtain ⟨γ, hγe, hγ, hplane⟩ := exists_planeArc
  obtain ⟨r, hrc, hr⟩ := exists_bodyRetraction
  -- the part of the level in the plane is killed
  set K : Set modelLevel := {p | ‖(p : Space)‖ ≤ 120 ∧ (p : Space) 1 = 0} with hKdef
  have hKc : IsCompact K := by
    have : CompactSpace modelLevel := isCompact_iff_compactSpace.1
      ((isCompact_closedBall (0 : Space) 128).of_isClosed_subset
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_eq (contDiff_height 1 (-1) 0).continuous continuous_const))
        fun p hp => mem_closedBall_zero_iff.2 hp.1)
    exact ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).inter
      (isClosed_eq (by fun_prop : Continuous fun p : modelLevel => (p : Space) 1)
        continuous_const)).isCompact
  let γ' : Icc (-122 : ℝ) 122 → modelLevel := fun t => ⟨γ t, (hγ t).1, (hγ t).2.1⟩
  have hγ' : Topology.IsEmbedding γ' := hγe.codRestrict modelLevel fun t => ⟨(hγ t).1, (hγ t).2.1⟩
  obtain ⟨ν, hν⟩ := exists_follows_starConvex hφ ((convex_Icc (-122 : ℝ) 122).starConvex
    (by norm_num : (0 : ℝ) ∈ Icc (-122 : ℝ) 122)) hγ'.continuous
  obtain ⟨v, hv⟩ := killed_range hγ' hν
  obtain ⟨w, hw⟩ := hb
  have hKilled : Killed φ (Subtype.val ⁻¹' range (BendLevel.ovalLoop (-1) 2) ∪ range γ') := by
    refine Killed.union (u := w) (v := v) ?_ (isCompact_range hγ'.continuous).isClosed hw hv ?_
    · exact (isCompact_range (BendLevel.contMDiff_ovalLoop (-1) 2).continuous).isClosed.preimage
        continuous_subtype_val
    · rintro _ ⟨⟨u, hu⟩, t, rfl⟩
      have h1 := (BendLevel.ovalLoop_spec (σ := -1) (i := 2) (.inr ⟨rfl, rfl⟩) u).2.1.1
      have h2 := (hγ t).2.2.2
      rw [show (γ' t : Space) = γ t from rfl] at hu
      rw [hu] at h1
      linarith
  obtain ⟨N, hN, hKN, k, hk⟩ := (hKilled.mono (T := K) fun p hp => by
    rcases hplane p hp.1 p.2.2 hp.2 with h | ⟨t, ht⟩
    exacts [Or.inl h, Or.inr ⟨t, Subtype.ext ht⟩]).exists_isOpen hφ hKc
  set φ' : modelLevel → modelLevel → G := fun p q => (k p)⁻¹ * φ p q * k q with hφ'def
  have hφ' : IsLocalCocycle φ' := isLocalCocycle_gauge hφ k
  have hN1 : ∀ p ∈ N, ∀ᶠ q in 𝓝 p, φ' p q = 1 := fun p hp =>
    (hk p hp).mono fun q hq => by simp [hφ'def, mul_assoc, ← hq]
  -- the retraction into the level and the plane
  let R : upperBody → Space := fun p => r p
  have hR : Continuous R := hrc.comp_continuous continuous_subtype_val fun p => p.2
  set A : Set upperBody := {p | height 1 (-1) 0 (R p) = 0}
  set B : Set upperBody := {p | R p 1 = 0}
  have hAc : IsClosed A :=
    isClosed_eq ((contDiff_height 1 (-1) 0).continuous.comp hR) continuous_const
  let ρ : upperBody → modelLevel := fun p =>
    if h : p ∈ A then ⟨R p, by linarith [(hr p p.2).1.1], h⟩ else γ' ⟨0, by norm_num⟩
  have hρ : ∀ p ∈ A, (ρ p : Space) = R p := fun p hp => by simp only [ρ, dif_pos hp]
  have hρc : ContinuousOn ρ A :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hR.continuousOn.congr hρ)
  have hpull : ∀ x ∈ A, ∀ {P : modelLevel → Prop}, (∀ᶠ b in 𝓝 (ρ x), P b) →
      ∀ᶠ y in 𝓝[A] x, P (ρ y) := fun x hx P h => (hρc x hx).eventually h
  obtain ⟨ψ, hψ, hψA, -⟩ := exists_gluedCocycle (α := fun p q => φ' (ρ p) (ρ q))
    (β := fun _ _ => (1 : G)) hAc
    (isClosed_eq ((by fun_prop : Continuous fun x : Space => x 1).comp hR) continuous_const)
    (eq_univ_of_forall fun p : upperBody => (hr p p.2).2.2)
    (fun p _ => hφ'.self _) (fun _ _ => rfl)
    (fun x hx => by
      filter_upwards [hpull x hx (hφ'.trans (ρ x)), self_mem_nhdsWithin] with y hy hyA
      exact hpull y hyA hy)
    (fun x _ => Eventually.of_forall fun y => Eventually.of_forall fun z => (one_mul 1).symm)
    (fun x hx => by
      have hxN : ρ x ∈ N := hKN ⟨by rw [hρ x hx.1]; exact (hr x x.2).1.1,
        by rw [hρ x hx.1]; exact hx.2⟩
      filter_upwards [eventually_nhdsWithin_iff.1 (hpull x hx.1 (hN.mem_nhds hxN))] with y hy hyA
      exact hpull y hyA (hN1 _ (hy hyA)))
    fun x _ => Eventually.of_forall fun y _ => Eventually.of_forall fun z => rfl
  refine ⟨ψ, k, hψ, fun p hp => Eventually.of_forall fun q hq => ?_⟩
  have hfix : ∀ (p : modelLevel) (hp : (p : Space) ∈ upperBody),
      (⟨p, hp⟩ : upperBody) ∈ A ∧ ρ ⟨p, hp⟩ = p := fun p hp => by
    have he : R ⟨p, hp⟩ = p := (hr p hp).2.1 p.2.2
    have hA : (⟨p, hp⟩ : upperBody) ∈ A := (congrArg (height 1 (-1) 0) he).trans p.2.2
    exact ⟨hA, Subtype.ext ((hρ _ hA).trans he)⟩
  rw [hψA _ (hfix p hp).1 _ (hfix q hq).1, (hfix p hp).2, (hfix q hq).2]

/-- The parameters of the half shell: a radius and a point of the disc. -/
def shellParams : Set (ℝ × ℂ) := Ioo (82 : ℝ) 90 ×ˢ closedBall 0 1

/-- **Along the half shell every cocycle has a potential.** -/
theorem exists_follows_halfShell {X : Type*} [TopologicalSpace X] {φ : X → X → G}
    (hφ : IsLocalCocycle φ) {c : halfShell → X} (hc : Continuous c) :
    ∃ k : halfShell → G, Follows φ c k := by
  let pt : ℝ × ℂ → Space := fun v =>
    levelCoords.symm (v.1 • !₂[√(1 - ‖v.2‖ ^ 2), v.2.re, v.2.im])
  have hpt : Continuous pt := levelCoords.symm.continuous.comp (by fun_prop)
  have hnorm : ∀ v ∈ shellParams,
      ‖(!₂[√(1 - ‖v.2‖ ^ 2), v.2.re, v.2.im] : Space)‖ = 1 := fun v hv => by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    have h1 : ‖v.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hv.2)
    rw [BendLevel.norm_sq_eq]
    simp [BendLevel.planeSq, Real.sq_sqrt (sub_nonneg.2 h1)]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hmem : ∀ v ∈ shellParams, pt v ∈ halfShell := fun v hv => by
    have hpos : (0 : ℝ) < v.1 := lt_trans (by norm_num) hv.1.1
    refine ⟨?_, ?_⟩ <;> simp only [pt, levelCoords.apply_symm_apply]
    · simpa using mul_nonneg hpos.le (Real.sqrt_nonneg _)
    · rw [norm_smul, hnorm v hv, mul_one, Real.norm_of_nonneg hpos.le]
      exact hv.1
  let inv : halfShell → shellParams := fun p =>
    ⟨(‖levelCoords p‖, ⟨levelCoords p 1 / ‖levelCoords p‖, levelCoords p 2 / ‖levelCoords p‖⟩), by
      have hpos : 0 < ‖levelCoords p‖ := lt_trans (by norm_num) p.2.2.1
      refine ⟨p.2.2, mem_closedBall_zero_iff.2 ?_⟩
      refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      have := BendLevel.norm_sq_eq (levelCoords p)
      rw [BendLevel.planeSq] at this
      field_simp
      nlinarith [sq_nonneg (levelCoords p 0)]⟩
  have hinv : Continuous inv := by
    have hne : ∀ p : halfShell, ‖levelCoords p‖ ≠ 0 := fun p => (lt_trans (by norm_num) p.2.2.1).ne'
    have hw : Continuous fun p : halfShell => levelCoords p :=
      levelCoords.continuous.comp continuous_subtype_val
    have hi : ∀ i, Continuous fun p : halfShell => levelCoords p i / ‖levelCoords p‖ := fun i =>
      ((by fun_prop : Continuous fun x : Space => x i).comp hw).div hw.norm hne
    refine (hw.norm.prodMk ?_).subtype_mk _
    exact Complex.equivRealProdCLM.symm.continuous.comp ((hi 1).prodMk (hi 2))
  have hleft : ∀ p, pt (inv p) = p := fun p => by
    have hpos : 0 < ‖levelCoords p‖ := lt_trans (by norm_num) p.2.2.1
    apply levelCoords.injective
    simp only [pt, inv, levelCoords.apply_symm_apply]
    have hn := BendLevel.norm_sq_eq (levelCoords p)
    rw [BendLevel.planeSq] at hn
    have hs : √(1 - ‖(⟨levelCoords p 1 / ‖levelCoords p‖,
        levelCoords p 2 / ‖levelCoords p‖⟩ : ℂ)‖ ^ 2) = levelCoords p 0 / ‖levelCoords p‖ := by
      rw [Real.sqrt_eq_iff_eq_sq ?_ (div_nonneg p.2.1 hpos.le)] <;>
        rw [Complex.sq_norm, Complex.normSq_apply]
      · field_simp
        linarith
      · field_simp
        nlinarith [sq_nonneg (levelCoords p 0)]
    ext i
    fin_cases i <;> simp [hs] <;> field_simp
  obtain ⟨ν, hν⟩ := exists_follows_starConvex hφ
    (((convex_Ioo (82 : ℝ) 90).prod (convex_closedBall (0 : ℂ) 1)).starConvex
      (show ((86 : ℝ), (0 : ℂ)) ∈ shellParams from ⟨by norm_num, by simp⟩))
    (f := fun v : shellParams => c ⟨pt v, hmem v v.2⟩)
    (hc.comp ((hpt.comp continuous_subtype_val).subtype_mk _))
  refine ⟨ν ∘ inv, ?_⟩
  have hc' : (fun v : shellParams => c ⟨pt v, hmem v v.2⟩) ∘ inv = c :=
    funext fun p => congrArg c (Subtype.ext (hleft p))
  exact hc' ▸ hν.comp hinv

/-- The ring where the half shell meets the level is connected. -/
theorem isPreconnected_ring :
    IsPreconnected {p : halfShell | levelCoords (p : Space) 0 = 0} := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  let pt : ℝ × ℂ → Space := fun v => levelCoords.symm !₂[0, v.1 * v.2.re, v.1 * v.2.im]
  have himg : Subtype.val '' {p : halfShell | levelCoords (p : Space) 0 = 0} =
      pt '' (Ioo (82 : ℝ) 90 ×ˢ sphere (0 : ℂ) 1) := by
    ext p
    constructor
    · rintro ⟨p, hp, rfl⟩
      set n := ‖levelCoords (p : Space)‖
      have hpos : 0 < n := lt_trans (by norm_num) p.2.2.1
      have hn := BendLevel.norm_sq_eq (levelCoords (p : Space))
      rw [BendLevel.planeSq, show levelCoords (p : Space) 0 = 0 from hp] at hn
      refine ⟨(n, ⟨levelCoords (p : Space) 1 / n, levelCoords (p : Space) 2 / n⟩),
        ⟨p.2.2, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm]
        refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        field_simp
        linarith
      · apply levelCoords.injective
        simp only [pt, levelCoords.apply_symm_apply]
        ext i
        fin_cases i <;> simp [show levelCoords (p : Space) 0 = 0 from hp] <;> field_simp
    · rintro ⟨v, hv, rfl⟩
      have h1 : ‖(!₂[0, v.1 * v.2.re, v.1 * v.2.im] : Space)‖ = v.1 := by
        have hpos : (0 : ℝ) ≤ v.1 := le_trans (by norm_num) hv.1.1.le
        refine (pow_left_inj₀ (norm_nonneg _) hpos two_ne_zero).1 ?_
        rw [BendLevel.norm_sq_eq]
        have h2 : ‖v.2‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 hv.2, one_pow]
        rw [Complex.sq_norm, Complex.normSq_apply] at h2
        simp [BendLevel.planeSq]
        linear_combination v.1 ^ 2 * h2
      refine ⟨⟨pt v, ?_, ?_⟩, ?_, rfl⟩ <;>
        simp only [pt, levelCoords.apply_symm_apply, h1, mem_ofPred_eq]
      exacts [by simp, hv.1, by simp]
  rw [himg]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1)
    ).image _ (levelCoords.symm.continuous.comp (by fun_prop)).continuousOn

end FloerTheory.BorderedSides

end
