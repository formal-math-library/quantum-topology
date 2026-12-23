import Canon.Lemmas.Jordan.Subdivision
import Mathlib.Topology.Homotopy.Contractible

/-!
# Simple closed curves on the torus

## Essential curves disjoint from a meridian

The torus `Circle × Circle` minus the meridian `{x | x.2 = b₀}` is an open annulus, and
`Jordan.torusChart b₀` identifies the punctured plane with it: circles about the origin go to
the meridians `{x | x.2 = b}`, `b ≠ b₀`.  A simple closed curve on the torus that misses the
meridian `b₀` is read in this chart as a Jordan curve in the punctured plane.  If the curve is
not null-homotopic, the origin lies inside that Jordan curve, so the curve is ambient isotopic
to a round circle by an isotopy supported in a compact annulus; transported back to the torus and
followed by a rotation, this isotopy carries the curve onto the meridian `b₀`.

### Main definitions and statements

* `FurtherProofs.DInvariant.Jordan.conjugate`,
  `FurtherProofs.DInvariant.Jordan.exists_isotopy_conjugate`: transport of a compactly supported
  isotopy of the plane through a chart.

## Essential simple closed curves on the torus are standard circles

The torus is `Circle × Circle`. The main result of this part is
`FurtherProofs.DInvariant.Jordan.exists_homeomorph_torus_meridian`: for every injective continuous
map `γ : Circle → Circle × Circle` that is not null-homotopic there is a homeomorphism `h` of the
torus with `h (ζ, 1) = γ ζ` for all `ζ`. In words: every essential simple closed curve on the torus
is the image of the circle `Circle × {1}` under a homeomorphism of the torus.

### Steps of the proof

* `Circle.exists_homeomorph_torus_snd_eq_exp` gives an automorphism of the torus after which the
  second coordinate of the curve lifts to the real line, so that the curve lifts to a Jordan curve
  `c` in the punctured plane along the covering `FurtherProofs.DInvariant.Jordan.torusCover`,
  whose deck transformations are the dilations `Jordan.dilate n` of ratio `e ^ (2 π n)`.
* As the curve is essential, the origin lies inside `c`
  (`FurtherProofs.DInvariant.Jordan.nullhomotopic_of_zero_mem_outside`), and `c` is disjoint from
  its first dilate, so that the two curves are nested
  (`FurtherProofs.DInvariant.Jordan.subset_inside_dilation`).
* The closed region between `c` and its first dilate is a fundamental domain
  (`FurtherProofs.DInvariant.Jordan.exists_dilate_mem_annulus`,
  `FurtherProofs.DInvariant.Jordan.eq_one_of_dilate_mem_annulus`), and it is a closed annulus with
  prescribed parametrisation of the inner curve
  (`FurtherProofs.DInvariant.Jordan.exists_annulus_map_nested`, which rests on the Schoenflies
  theorem).
* The two boundary parametrisations differ by a homeomorphism of the circle of degree `1`, which
  `Circle.exists_untwist` removes; the resulting map of the fundamental annulus onto `Circle × [0,
  1]` descends to the homeomorphism of the torus
  (`FurtherProofs.DInvariant.Jordan.exists_homeomorph_of_fibers`). -/

open Set Metric

namespace FurtherProofs.DInvariant.Jordan

open _root_.Jordan

section Conjugate

variable {M : Type*}

open Classical in
/-- The self-map of `M` that is `K` read through the chart `k` with inverse `j` on the set `U`,
and the identity outside `U`. -/
noncomputable def conjugate (j : ℂ → M) (k : M → ℂ) (U : Set M) (K : ℂ → ℂ) (x : M) : M :=
  if x ∈ U then j (K (k x)) else x

variable {j : ℂ → M} {k : M → ℂ} {U : Set M} {E : Set ℂ}

/-- On the set `U` the conjugate of `K` is `K` read through the chart. -/
theorem conjugate_of_mem {K : ℂ → ℂ} {x : M} (hx : x ∈ U) :
    conjugate j k U K x = j (K (k x)) := if_pos hx

/-- Outside the set `U` the conjugate of `K` is the identity. -/
theorem conjugate_of_notMem {K : ℂ → ℂ} {x : M} (hx : x ∉ U) : conjugate j k U K x = x :=
  if_neg hx

/-- Conjugating two mutually inverse maps that preserve the domain of the chart gives mutually
inverse maps. -/
theorem conjugate_conjugate (hjE : MapsTo j E U) (hkU : MapsTo k U E)
    (hkj : ∀ z ∈ E, k (j z) = z) (hjk : ∀ x ∈ U, j (k x) = x) {K K' : ℂ → ℂ}
    (hKE : MapsTo K E E) (hK : ∀ z, K' (K z) = z) (x : M) :
    conjugate j k U K' (conjugate j k U K x) = x := by
  by_cases hx : x ∈ U
  · have h1 : K (k x) ∈ E := hKE (hkU hx)
    rw [conjugate_of_mem hx, conjugate_of_mem (hjE h1), hkj _ h1, hK, hjk x hx]
  · rw [conjugate_of_notMem hx, conjugate_of_notMem hx]

variable [TopologicalSpace M]

/-- A continuous family of self-maps of the plane that fix every point outside a compact subset
of the domain `E` of a chart is continuous when read through the chart and extended by the
identity. -/
theorem continuous_conjugate [T2Space M] {P : Type*} [TopologicalSpace P] {K : P → ℂ → ℂ}
    (hK : Continuous fun q : P × ℂ => K q.1 q.2) (hU : IsOpen U) (hj : ContinuousOn j E)
    (hk : ContinuousOn k U) (hjE : MapsTo j E U) (hkU : MapsTo k U E)
    (hjk : ∀ x ∈ U, j (k x) = x) {A : Set ℂ} (hA : IsCompact A) (hAE : A ⊆ E)
    (hKE : ∀ p, MapsTo (K p) E E) (hsupp : ∀ p z, z ∉ A → K p z = z) :
    Continuous fun q : P × M => conjugate j k U (K q.1) q.2 := by
  have hjA : IsClosed (j '' A) := (hA.image_of_continuousOn (hj.mono hAE)).isClosed
  rw [continuous_iff_continuousAt]
  rintro ⟨p, x⟩
  by_cases hx : x ∈ U
  · -- near a point of the chart domain
    have hopen : IsOpen ((univ : Set P) ×ˢ U) := isOpen_univ.prod hU
    have hon : ContinuousOn (fun q : P × M => conjugate j k U (K q.1) q.2) (univ ×ˢ U) := by
      have h1 : ContinuousOn (fun q : P × M => K q.1 (k q.2)) (univ ×ˢ U) :=
        hK.comp_continuousOn (continuous_fst.continuousOn.prodMk
          (hk.comp continuous_snd.continuousOn fun q hq => hq.2))
      exact (hj.comp h1 fun q hq => hKE q.1 (hkU hq.2)).congr fun q hq => conjugate_of_mem hq.2
    exact hon.continuousAt (hopen.mem_nhds ⟨mem_univ _, hx⟩)
  · -- near a point outside the chart domain the maps are the identity
    have hopen : IsOpen ((univ : Set P) ×ˢ (j '' A)ᶜ) := isOpen_univ.prod hjA.isOpen_compl
    have hxA : x ∉ j '' A := fun ⟨z, hz, hzx⟩ => hx (hzx ▸ hjE (hAE hz))
    have hon : ContinuousOn (fun q : P × M => conjugate j k U (K q.1) q.2)
        (univ ×ˢ (j '' A)ᶜ) := by
      refine continuous_snd.continuousOn.congr fun q hq => ?_
      by_cases hq2 : q.2 ∈ U
      · have hkA : k q.2 ∉ A := fun h => hq.2 ⟨k q.2, h, hjk _ hq2⟩
        show conjugate j k U (K q.1) q.2 = q.2
        rw [conjugate_of_mem hq2, hsupp _ _ hkA, hjk _ hq2]
      · exact conjugate_of_notMem hq2
    exact hon.continuousAt (hopen.mem_nhds ⟨mem_univ _, hxA⟩)

/-- **Transport of an isotopy through a chart.** Let `j` and `k` be mutually inverse
homeomorphisms between a subset `E` of the plane and an open subset `U` of a Hausdorff space
`M`.  An isotopy of the plane that fixes every point outside a compact subset of `E` gives an
isotopy of `M`: its maps read through the chart on `U`, and the identity outside `U`. -/
theorem exists_isotopy_conjugate [T2Space M] (hU : IsOpen U) (hj : ContinuousOn j E)
    (hk : ContinuousOn k U) (hjE : MapsTo j E U) (hkU : MapsTo k U E)
    (hkj : ∀ z ∈ E, k (j z) = z) (hjk : ∀ x ∈ U, j (k x) = x) {K : unitInterval → ℂ ≃ₜ ℂ}
    (hK : Continuous fun p : unitInterval × ℂ => K p.1 p.2) (h0 : K 0 = Homeomorph.refl ℂ)
    {A : Set ℂ} (hA : IsCompact A) (hAE : A ⊆ E) (hsupp : ∀ t z, z ∉ A → K t z = z) :
    ∃ h : unitInterval → M ≃ₜ M, Continuous (fun p : unitInterval × M => h p.1 p.2) ∧
      h 0 = Homeomorph.refl M ∧ ∀ t, ∀ S ⊆ E, h t '' (j '' S) = j '' (K t '' S) := by
  -- the maps of the isotopy and their inverses preserve `E`
  have hsupp' : ∀ t z, z ∉ A → (K t).symm z = z := fun t z hz => by
    rw [Homeomorph.symm_apply_eq, hsupp t z hz]
  have hKA : ∀ t z, z ∈ A → K t z ∈ A := by
    intro t z hz
    by_contra hcon
    have h1 : K t (K t z) = K t z := hsupp t _ hcon
    have e : K t z = z := (K t).injective h1
    rw [e] at hcon
    exact hcon hz
  have hKA' : ∀ t z, z ∈ A → (K t).symm z ∈ A := by
    intro t z hz
    by_contra hcon
    have h1 : K t ((K t).symm z) = (K t).symm z := hsupp t _ hcon
    rw [Homeomorph.apply_symm_apply] at h1
    exact hcon (h1 ▸ hz)
  have hKE : ∀ t, MapsTo (K t) E E := fun t z hz => by
    by_cases hzA : z ∈ A
    · exact hAE (hKA t z hzA)
    · rwa [hsupp t z hzA]
  have hKE' : ∀ t, MapsTo (K t).symm E E := fun t z hz => by
    by_cases hzA : z ∈ A
    · exact hAE (hKA' t z hzA)
    · rwa [hsupp' t z hzA]
  have hcont : Continuous fun q : unitInterval × M => conjugate j k U (K q.1) q.2 :=
    continuous_conjugate hK hU hj hk hjE hkU hjk hA hAE hKE hsupp
  have hcont' : ∀ t : unitInterval, Continuous (conjugate j k U (K t).symm) := fun t =>
    (continuous_conjugate (P := Unit) (K := fun _ => (K t).symm)
      ((K t).symm.continuous.comp continuous_snd) hU hj hk hjE hkU hjk hA hAE
      (fun _ => hKE' t) fun _ => hsupp' t).comp (Continuous.prodMk_right ())
  refine ⟨fun t =>
    { toFun := conjugate j k U (K t)
      invFun := conjugate j k U (K t).symm
      left_inv := conjugate_conjugate hjE hkU hkj hjk (hKE t) (K t).symm_apply_apply
      right_inv := conjugate_conjugate hjE hkU hkj hjk (hKE' t) (K t).apply_symm_apply
      continuous_toFun := hcont.comp (Continuous.prodMk_right t)
      continuous_invFun := hcont' t }, hcont, ?_, ?_⟩
  · ext x
    show conjugate j k U (K 0) x = x
    by_cases hx : x ∈ U
    · rw [conjugate_of_mem hx, h0]
      exact hjk x hx
    · exact conjugate_of_notMem hx
  · intro t S hS
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨K t z, mem_image_of_mem _ hz, ?_⟩
      show j (K t z) = conjugate j k U (K t) (j z)
      rw [conjugate_of_mem (hjE (hS hz)), hkj z (hS hz)]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨j z, mem_image_of_mem _ hz, ?_⟩
      show conjugate j k U (K t) (j z) = j (K t z)
      rw [conjugate_of_mem (hjE (hS hz)), hkj z (hS hz)]

end Conjugate

/-! ### Null-homotopic curves bound discs -/

/-- A connected set that does not meet a compact set lies inside it or outside it. -/
theorem subset_inside_or_subset_outside {K S : Set ℂ} (hS : IsPreconnected S)
    (hSK : Disjoint S K) : S ⊆ inside K ∨ S ⊆ outside K := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact Or.inl (empty_subset _)
  · rcases mem_inside_or_mem_outside (fun h => hSK.le_bot ⟨ha, h⟩ : a ∉ K) with h | h
    · exact Or.inl (subset_inside_of_isPreconnected hS hSK ha h)
    · exact Or.inr (subset_outside_of_isPreconnected hS hSK ha h)

/-- A Jordan curve lying inside another Jordan curve bounds a cell contained in the cell of the
other. -/
theorem IsJordanCurve.cell_subset_of_subset_inside {J K : Set ℂ} (hJ : IsJordanCurve J)
    (hK : IsJordanCurve K) (h : K ⊆ inside J) : cell K ⊆ cell J := by
  obtain ⟨R, hR⟩ := (hJ.isCompact.union hK.isCompact).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨a, ha⟩ := nonempty_compl_closedBall (0 : ℂ) R
  have haJ : a ∈ outside J := compl_closedBall_subset_outside (subset_union_left.trans hR) ha
  have haK : a ∈ outside K := compl_closedBall_subset_outside (subset_union_right.trans hR) ha
  have hdisj : Disjoint (outside J) K :=
    (disjoint_inside_outside J).symm.mono_right h
  have hout : outside J ⊆ outside K :=
    subset_outside_of_isPreconnected (isPreconnected_outside hJ.isCompact) hdisj haJ haK
  have hJK : J ⊆ outside K := by
    intro x hx
    have hx1 : x ∈ closure (outside J) := by
      rw [hJ.closure_outside]; exact Or.inr hx
    have hx2 : x ∈ closure (outside K) := closure_mono hout hx1
    rw [hK.closure_outside] at hx2
    exact hx2.resolve_right fun hxK => (disjoint_inside J).le_bot ⟨h hxK, hx⟩
  rintro x (hx | hx)
  · have hxJ : x ∉ J := fun hxJ => (disjoint_inside_outside K).le_bot ⟨hx, hJK hxJ⟩
    rcases mem_inside_or_mem_outside hxJ with h' | h'
    · exact Or.inl h'
    · exact absurd (hout h') fun h'' => (disjoint_inside_outside K).le_bot ⟨hx, h''⟩
  · exact Or.inl (h hx)

end FurtherProofs.DInvariant.Jordan
