/-
A drawing is determined by its slices.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Pieces

/-!
# A drawing is determined by its slices

Two drawings of the same slices with the same ends are carried onto each other by a diffeomorphism
of the plane.

## Main definitions

* `FurtherNotions.PlanarIsotopy.IsScan`: the list of the events of a set.

## Main results

* `FurtherNotions.PlanarIsotopy.IsDrawing.exists_heights`: the change of the height.
* `FurtherNotions.PlanarIsotopy.IsDrawing.isCarried_of_map_im_eq`: the slide.
* `FurtherNotions.PlanarIsotopy.IsDrawing.isCarried`: **a drawing is determined by its slices**, up to
  diffeomorphisms of the plane.
-/

open Set Filter Topology ShadedPlanar
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Drawings with the same slices at the same heights

Two drawings of the same slices whose events have the same heights are carried onto each other by a
slide of the plane: at every height the points with equally many points on their left correspond. -/

section SameHeights

variable {ι : Type} {X : ι → Colour} {v v' : ι → ℂ} {S S' : Set ℂ} {w : List (Slice ι)}
  {e e' : List ℂ} {z z' : ℂ}

/-- The points `e`, listed by height, are the events of the set `S` with vertices `v`, and they
read the slices `w`. -/
structure IsScan (X : ι → Colour) (v : ι → ℂ) (S : Set ℂ) (w : List (Slice ι)) (e : List ℂ) :
    Prop where
  pairwise : e.Pairwise fun a b => a.im < b.im
  isEvent : List.Forall₂ (IsEvent X v S) w e
  regular : ∀ z ∈ S, z ∈ e ∨ IsRegularAt S z

/-- A slice with a disc of name `i`. -/
theorem exists_eq_disc {g : Slice ι} {i : ι} (h : g.name? = some i) : ∃ p, g = Slice.disc p i := by
  cases g with
  | min p => cases h
  | max p => cases h
  | disc p j => exact ⟨p, by cases h; rfl⟩

/-- If no translation is asked for, the points only have to look alike. -/
theorem IsLike.of_not {P : Prop} (h : IsLike False S S' z z') (hP : ¬P) : IsLike P S S' z z' := by
  obtain ⟨μ, h1, h2, h3, -, h4⟩ := h
  exact ⟨μ, h1, h2, h3, fun h => absurd h hP, h4⟩

namespace IsScan

/-- There are as many events as slices. -/
theorem length_eq (h : IsScan X v S w e) : w.length = e.length :=
  (List.forall₂_iff_get.1 h.isEvent).1

/-- The event number `k` reads the slice number `k`. -/
theorem getElem (h : IsScan X v S w e) {k : ℕ} (hk : k < w.length) (hk' : k < e.length) :
    IsEvent X v S w[k] e[k] :=
  (List.forall₂_iff_get.1 h.isEvent).2 k hk hk'

/-- The vertex of a disc is the event of its slice. -/
theorem exists_getElem_eq_disc (h : IsScan X v S w e) {i : ι} (hi : i ∈ discs w) :
    ∃ (k : ℕ) (hk : k < w.length) (hk' : k < e.length) (p : ℕ),
      w[k] = Slice.disc p i ∧ v i = e[k] := by
  obtain ⟨g, hg, hgi⟩ := List.mem_filterMap.1 hi
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  have hk' : k < e.length := h.length_eq ▸ hk
  obtain ⟨p, hp⟩ := exists_eq_disc hgi
  have h1 := h.getElem hk hk'
  rw [hp] at h1
  exact ⟨k, hk, hk', p, hp, h1.2.2.1⟩

/-- Two events of the same height are equal. -/
theorem getElem_inj (h : IsScan X v S w e) {k l : ℕ} (hk : k < e.length) (hl : l < e.length)
    (hkl : e[k].im = e[l].im) : k = l := by
  rcases lt_trichotomy k l with h1 | h1 | h1
  · exact absurd hkl (List.pairwise_iff_getElem.1 h.pairwise k l hk hl h1).ne
  · exact h1
  · exact absurd hkl (List.pairwise_iff_getElem.1 h.pairwise l k hl hk h1).ne'

/-- Events of the same slice at the same height look alike. -/
theorem isLike (h : IsScan X v S w e) (h' : IsScan X v' S' w e') {k : ℕ} (hk : k < e.length)
    (hk' : k < e'.length) (him : e[k].im = e'[k].im) :
    IsLike (∃ i ∈ discs w, v i = e[k]) S S' e[k] e'[k] := by
  have hkw : k < w.length := h.length_eq ▸ hk
  have hE := h.getElem hkw hk
  have hE' := h'.getElem hkw hk'
  have hdisc : (∃ i ∈ discs w, v i = e[k]) → ∃ p i, w[k] = Slice.disc p i := by
    rintro ⟨i, hi, hik⟩
    obtain ⟨l, hl, hl', p, hlp, hil⟩ := h.exists_getElem_eq_disc hi
    obtain rfl := h.getElem_inj hl' hk (by rw [← hil, hik])
    exact ⟨p, i, hlp⟩
  revert hdisc hE hE'
  generalize w[k] = g
  intro hE hE' hdisc
  cases g with
  | min p =>
    refine (isLike_of_isMinAt hE.2.2 hE'.2.2 hE.1 hE'.1 him).of_not fun hi => ?_
    obtain ⟨q, i, h⟩ := hdisc hi
    exact Slice.min_ne_disc h
  | max p =>
    refine (isLike_of_isMaxAt hE.2.2 hE'.2.2 hE.1 hE'.1 him).of_not fun hi => ?_
    obtain ⟨q, i, h⟩ := hdisc hi
    exact Slice.max_ne_disc h
  | disc p i => exact isLike_of_isVertexAt hE.2.2.2 hE'.2.2.2 him

/-- The partner of an event at the same height is the event of the same slice. -/
theorem exists_getElem_eq (h : IsScan X v S w e) (h' : IsScan X v' S' w e')
    (him : e.map Complex.im = e'.map Complex.im) {y : ℝ}
    (hfin' : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S'}.Finite) {a : ℝ} (ha : (⟨a, y⟩ : ℂ) ∈ e) :
    ∃ (k : ℕ) (hk : k < e.length) (hk' : k < e'.length), e[k] = ⟨a, y⟩ ∧
      e'[k] = ⟨e'[k].re, y⟩ ∧ e'[k] ∈ S' ∧ leftCount S ⟨a, y⟩ = leftCount S' e'[k] ∧
      ∀ a', (⟨a', y⟩ : ℂ) ∈ S' → leftCount S ⟨a, y⟩ = leftCount S' ⟨a', y⟩ → e'[k] = ⟨a', y⟩ := by
  obtain ⟨k, hk, hke⟩ := List.getElem_of_mem ha
  have hk' : k < e'.length := h'.length_eq ▸ h.length_eq ▸ hk
  have hkw : k < w.length := h.length_eq ▸ hk
  have hE := h.getElem hkw hk
  have hE' := h'.getElem hkw hk'
  have hy : e'[k].im = y := by
    have h1 := List.getElem_of_eq him (i := k) (by simpa using hk)
    rw [List.getElem_map, List.getElem_map] at h1
    rw [← h1, hke]
  have hcount : leftCount S ⟨a, y⟩ = leftCount S' e'[k] := by rw [hE'.2.1, ← hE.2.1, hke]
  refine ⟨k, hk, hk', hke, Complex.ext rfl hy, hE'.1, hcount, fun a' ha' hcount' => ?_⟩
  exact eq_of_leftCount_eq (S := S') (by rwa [hy]) hE'.1 ha' hy (hcount.symm.trans hcount')

/-- **At equal heights, the points of two drawings of the same slices look alike.** -/
theorem sameRow (h : IsScan X v S w e) (h' : IsScan X v' S' w e')
    (him : e.map Complex.im = e'.map Complex.im) {y : ℝ} (hfin : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite)
    (hfin' : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S'}.Finite) :
    SameRow {z | ∃ i ∈ discs w, v i = z} S S' y := by
  refine ⟨fun a a' ha ha' hcount => ?_, fun a ha hreg => ?_, fun a' ha' hreg => ?_⟩
  · by_cases hz : (⟨a, y⟩ : ℂ) ∈ e
    · obtain ⟨k, hk, hk', hke, -, -, -, hke'⟩ := h.exists_getElem_eq h' him hfin' hz
      have h1 := h.isLike h' hk hk' (by rw [hke, hke' a' ha' hcount])
      rwa [hke' a' ha' hcount, hke] at h1
    · have hz' : (⟨a', y⟩ : ℂ) ∉ e' := by
        intro hz'
        obtain ⟨k, hk', hk, -, -, -, -, hke⟩ := h'.exists_getElem_eq h him.symm hfin hz'
        exact hz (hke a ha hcount.symm ▸ List.getElem_mem hk)
      refine (isLike_of_isRegularAt ((h.regular _ ha).resolve_left hz)
        ((h'.regular _ ha').resolve_left hz') ha ha' rfl).of_not ?_
      rintro ⟨i, hi, hia⟩
      obtain ⟨k, -, hk, -, -, hik⟩ := h.exists_getElem_eq_disc hi
      exact hz (hia ▸ hik ▸ List.getElem_mem hk)
  · obtain ⟨k, hk, hk', -, hy, hkS, hcount, -⟩ :=
      h.exists_getElem_eq h' him hfin' ((h.regular _ ha).resolve_right hreg)
    rw [hy] at hkS hcount
    exact ⟨_, hkS, hcount⟩
  · obtain ⟨k, hk, hk', -, hy, hkS, hcount, -⟩ :=
      h'.exists_getElem_eq h him.symm hfin ((h'.regular _ ha').resolve_right hreg)
    rw [hy] at hkS hcount
    exact ⟨_, hkS, hcount.symm⟩

end IsScan

/-- Two drawings with equally many ends at the bottom whose points look alike at every height have
equally many points there. -/
theorem IsDrawing.ncard_eq {V : Set ℂ} {s t r : ℝ} {A B A' B' : Set ℝ} {w' : List (Slice ι)}
    (hr : 0 < r) (h : IsDrawing X v s t r A w B S) (h' : IsDrawing X v' s t r A' w' B' S')
    (hA : A.ncard = A'.ncard) (hrow : ∀ y, SameRow V S S' y) (y : ℝ) :
    {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.ncard = {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S'}.ncard := by
  have hloc : IsLocallyConstant fun y : ℝ => ({x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.ncard : ℤ) -
      {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S'}.ncard := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [(hrow y).eventually_ncard hr h.isClosed h'.isClosed h.abs_re_lt h'.abs_re_lt
      h.finite_level h'.finite_level] with u hu
    omega
  have h1 := hloc.apply_eq_of_preconnectedSpace y s
  have h2 : {x : ℝ | (⟨x, s⟩ : ℂ) ∈ S} = A := Set.ext fun x => h.below ⟨x, s⟩ le_rfl
  have h3 : {x : ℝ | (⟨x, s⟩ : ℂ) ∈ S'} = A' := Set.ext fun x => h'.below ⟨x, s⟩ le_rfl
  simp only [h2, h3] at h1
  omega

/-- **Two drawings of the same slices at the same heights are carried onto each other.** -/
theorem IsDrawing.isCarried_of_map_im_eq {s t r s' t' : ℝ} {A B : Set ℝ}
    (h : IsDrawing X v s t r A w B S) (h' : IsDrawing X v' s t r A w B S') (he : IsScan X v S w e)
    (he' : IsScan X v' S' w e') (him : e.map Complex.im = e'.map Complex.im) (hs : s' < s)
    (ht : t < t') : IsCarried s' t' r {i | i ∈ discs w} v S v' S' := by
  rcases le_or_gt r 0 with hr | hr
  · have h0 : ∀ {S : Set ℂ}, (∀ z ∈ S, |z.re| < r) → S = ∅ := fun h => eq_empty_of_forall_notMem
      fun z hz => absurd ((h z hz).trans_le hr) (not_lt.2 (abs_nonneg _))
    refine ⟨Homeomorph.refl ℂ, ⟨contDiff_id, contDiff_id, fun z => ?_⟩, fun z hz => absurd rfl hz,
      ?_, fun i hi => ?_⟩
    · simp
    · rw [h0 h.abs_re_lt, h0 h'.abs_re_lt, image_empty]
    · obtain ⟨k, hk, hk', -⟩ := he.exists_getElem_eq_disc hi
      have := (he.getElem hk hk').1
      rw [h0 h.abs_re_lt] at this
      exact this.elim
  have hrow := fun y => he.sameRow he' him (h.finite_level y) (h'.finite_level y)
  have hL := fun y => exists_isSlide_of_isLike hr h.isClosed h'.isClosed h.abs_re_lt h'.abs_re_lt
    (h.finite_level y) (h'.finite_level y) (h.ncard_eq hr h' rfl hrow y) (hrow y).like
  choose L hL hLm hLV using hL
  obtain ⟨F, hF, hFm, hFs, hFt, hFH⟩ := exists_isSlide_matches hs ht h.finite_level
    (fun y hy x => (h.below ⟨x, y⟩ hy).trans (h'.below ⟨x, y⟩ hy).symm)
    (fun y hy x => (h.above ⟨x, y⟩ hy).trans (h'.above ⟨x, y⟩ hy).symm) L hL hLm
    (e.map Complex.im).toFinset fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      have hE := he.getElem (he.length_eq ▸ hk) hk
      exact ⟨(hE.lt_im h.below).le, hE.im_lt h.above⟩
  obtain ⟨φ, hφ, hφF⟩ := hF.exists_isOrientedDiffeo
  have hmem : ∀ z, z ∈ S ↔ φ z ∈ S' := fun z => by
    rw [hφF]
    exact hFm z.im z.re
  refine ⟨φ, hφ, fun z hz => ?_, ?_, fun i hi => ?_⟩
  · have h1 : F z ≠ z.re := fun h1 => hz (by rw [hφF, h1])
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hcon
    · exact h1 (hF.eq_re z (not_lt.1 hcon))
    · exact h1 (hFs z (not_lt.1 hcon))
    · exact h1 (hFt z (not_lt.1 hcon))
  · ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem z).1 hz
    · intro hz
      exact ⟨φ.symm z, (hmem _).2 (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply z⟩
  · obtain ⟨k, hk, hke, p, hkp, hik⟩ := he.exists_getElem_eq_disc hi
    have hkV : v i ∈ e := hik ▸ List.getElem_mem hke
    obtain ⟨l, hl, hl', hle, -, -, -, hpart⟩ :=
      he.exists_getElem_eq he' him (h'.finite_level _) (a := (v i).re) (y := (v i).im) hkV
    obtain rfl := he.getElem_inj hke hl (by rw [hle, ← hik])
    have hE' := he'.getElem hk hl'
    rw [hkp] at hE'
    obtain ⟨a', ha', hcount, hev⟩ := hLV (v i).im (v i).re (hik ▸ (he.getElem hk hke).1)
      ⟨i, hi, rfl⟩
    have hvi : v' i = ⟨a', (v i).im⟩ := hE'.2.2.1.trans (hpart a' ha' hcount)
    have hnear := hFH (v i).im (List.mem_toFinset.2 (List.mem_map_of_mem hkV))
    filter_upwards [hev, (Complex.continuous_im.tendsto (v i)).eventually hnear] with z hz hz'
    rw [hφF, hvi]
    apply Complex.ext
    · rw [show F z = _ from hz' z.re]
      simpa using hz
    · simp

end SameHeights

/-! ### Changing the heights of the events

An increasing change of the height which is a translation near the heights of the events turns a
drawing into a drawing of the same slices, and a diffeomorphism of the plane carries the one onto
the other. So any two drawings of the same slices with the same ends are carried onto each other. -/

section Heights

variable {ι : Type} {X : ι → Colour} {v v' : ι → ℂ} {S S' : Set ℂ} {w : List (Slice ι)}
  {e e' : List ℂ} {z z' : ℂ} {H K : ℝ → ℝ}

/-- Regular points after a change of the height. -/
theorem IsRegularAt.comap_im (hH : ContDiff ℝ ∞ H) (h : IsRegularAt S ⟨z.re, H z.im⟩) :
    IsRegularAt {z | (⟨z.re, H z.im⟩ : ℂ) ∈ S} z := by
  obtain ⟨g, hg, h⟩ := h
  have hc : Continuous fun z : ℂ => (⟨z.re, H z.im⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (hH.continuous.comp Complex.continuous_im))
  exact ⟨g ∘ H, hg.comp hH, (hc.tendsto z).eventually h⟩

/-- Events after a change of the height which is a translation near them. -/
theorem IsEvent.comap_im {g : Slice ι} (hH : ContDiff ℝ ∞ H) (h : IsEvent X v S g ⟨z.re, H z.im⟩)
    (hz : ∀ᶠ y in 𝓝 z.im, H y = y + (H z.im - z.im)) (hv : ∀ i ∈ g.name?, v' i = z) :
    IsEvent X v' {z | (⟨z.re, H z.im⟩ : ℂ) ∈ S} g z := by
  have hc : Continuous fun z : ℂ => (⟨z.re, H z.im⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (hH.continuous.comp Complex.continuous_im))
  have hz' := (Complex.continuous_im.tendsto z).eventually hz
  obtain ⟨hzS, hcount, h⟩ := h
  have hgraph : ∀ {f : ℝ → ℝ}, (∀ᶠ w in 𝓝 (⟨z.re, H z.im⟩ : ℂ), w ∈ S ↔ w.im = f w.re) →
      ∀ᶠ w in 𝓝 z, w ∈ {z | (⟨z.re, H z.im⟩ : ℂ) ∈ S} ↔ w.im = f w.re - (H z.im - z.im) := by
    intro f h
    filter_upwards [(hc.tendsto z).eventually h, hz'] with w h1 h2
    rw [h1, h2]
    constructor <;> intro h3 <;> linarith
  have hd : ∀ f : ℝ → ℝ, deriv (fun x => f x - (H z.im - z.im)) = deriv f := fun f =>
    funext fun x => deriv_sub_const _
  refine ⟨hzS, ?_, ?_⟩
  · rw [← hcount]
    exact (leftCount_mk _ z.re z.im).trans (leftCount_mk S z.re (H z.im)).symm
  · cases g with
    | min p =>
      obtain ⟨f, hf, h1, h2, h⟩ := h
      exact ⟨fun x => f x - (H z.im - z.im), hf.sub contDiff_const, by rw [hd]; exact h1,
        by rw [hd]; exact h2, hgraph h⟩
    | max p =>
      obtain ⟨f, hf, h1, h2, h⟩ := h
      exact ⟨fun x => f x - (H z.im - z.im), hf.sub contDiff_const, by rw [hd]; exact h1,
        by rw [hd]; exact h2, hgraph h⟩
    | disc p i =>
      refine ⟨hv i rfl, ?_⟩
      filter_upwards [(hc.tendsto z).eventually h.2, hz'] with w h1 h2
      rw [h1, show (⟨w.re, H w.im⟩ : ℂ) - ⟨z.re, H z.im⟩ = w - z from
        Complex.ext rfl (by rw [Complex.sub_im, Complex.sub_im, h2]; ring)]

/-- The events of a set after a change of the height, when they get the heights of the events of
another set. -/
theorem IsScan.comap_im (he : IsScan X v S w e) (he' : IsScan X v' S' w e') (hH : ContDiff ℝ ∞ H)
    (hinj : Function.Injective H)
    (hHe : ∀ k (hk : k < e.length) (hk' : k < e'.length), H e[k].im = e'[k].im ∧
      ∀ᶠ y in 𝓝 e[k].im, H y = y + (H e[k].im - e[k].im)) :
    IsScan X (fun i => ⟨(v' i).re, (v i).im⟩) {z | (⟨z.re, H z.im⟩ : ℂ) ∈ S'} w
      (List.zipWith (fun z z' => ⟨z'.re, z.im⟩) e e') := by
  have hlen : e'.length = e.length := he'.length_eq.symm.trans he.length_eq
  have hlen' : (List.zipWith (fun z z' : ℂ => (⟨z'.re, z.im⟩ : ℂ)) e e').length = e.length := by
    rw [List.length_zipWith, hlen, min_self]
  refine ⟨List.pairwise_iff_getElem.2 fun k l hk hl hkl => ?_,
    List.forall₂_iff_get.2 ⟨he.length_eq.trans hlen'.symm, fun k hk hk' => ?_⟩, fun z hz => ?_⟩
  · simp only [List.getElem_zipWith]
    exact List.pairwise_iff_getElem.1 he.pairwise k l _ _ hkl
  · have hke : k < e.length := hlen' ▸ hk'
    have hke' : k < e'.length := hlen ▸ hke
    simp only [List.get_eq_getElem, List.getElem_zipWith]
    have h1 := he.getElem hk hke
    have h2 := he'.getElem hk hke'
    obtain ⟨h3, h4⟩ := hHe k hke hke'
    have h5 : e'[k] = ⟨e'[k].re, H e[k].im⟩ := Complex.ext rfl h3.symm
    rw [h5] at h2
    refine IsEvent.comap_im hH h2 h4 fun i hi => ?_
    obtain ⟨p, hp⟩ := exists_eq_disc hi
    rw [hp] at h1 h2
    rw [h1.2.2.1, h2.2.2.1]
  · rcases he'.regular _ hz with h | h
    · obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem h
      have hke : k < e.length := hlen ▸ hk
      refine Or.inl (List.mem_iff_getElem.2 ⟨k, hlen' ▸ hke, ?_⟩)
      rw [List.getElem_zipWith, hkz]
      refine Complex.ext rfl (hinj ?_)
      rw [(hHe k hke hk).1, hkz]
    · exact Or.inr (h.comap_im hH)

namespace IsDrawing

variable {s t r : ℝ} {A B : Set ℝ}

/-- The points of a drawing stay away from the sides of the strip. -/
theorem exists_abs_re_le (h : IsDrawing X v s t r A w B S) : ∃ r₁ < r, ∀ z ∈ S, |z.re| ≤ r₁ := by
  have hK : IsCompact (S ∩ Icc (-r) r ×ℂ Icc (min s t) (max s t)) :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_left h.isClosed
  have hmem : ∀ z ∈ S, ∃ y, (⟨z.re, y⟩ : ℂ) ∈ S ∩ Icc (-r) r ×ℂ Icc (min s t) (max s t) := by
    intro z hz
    have hr := abs_le.1 (h.abs_re_lt z hz).le
    rcases le_or_gt z.im s with h1 | h1
    · exact ⟨s, (h.below _ le_rfl).2 ((h.below z h1).1 hz), hr, min_le_left _ _, le_max_left _ _⟩
    rcases le_or_gt t z.im with h2 | h2
    · exact ⟨t, (h.above _ le_rfl).2 ((h.above z h2).1 hz), hr, min_le_right _ _, le_max_right _ _⟩
    · exact ⟨z.im, hz, hr, (min_le_left _ _).trans h1.le, h2.le.trans (le_max_right _ _)⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨r - 1, by linarith, fun z hz => hz.elim⟩
  obtain ⟨y, hy⟩ := hmem z hz
  obtain ⟨a, ha, hmax⟩ := hK.exists_isMaxOn ⟨_, hy⟩
    (f := fun z : ℂ => |z.re|) (Complex.continuous_re.abs.continuousOn)
  refine ⟨|a.re|, h.abs_re_lt a ha.1, fun z hz => ?_⟩
  obtain ⟨y, hy⟩ := hmem z hz
  exact isMaxOn_iff.1 hmax ⟨z.re, y⟩ hy

end IsDrawing

/-! #### Diffeomorphisms along the vertical lines -/

/-- Increasing diffeomorphisms of the line may be mixed with the identity. -/
theorem isIncrDiffeo_mix_id (hH : TangleB.IsIncrDiffeo H) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    TangleB.IsIncrDiffeo fun y => (1 - c) * y + c * H y := by
  have hd : ∀ y, HasDerivAt (fun y => (1 - c) * y + c * H y) ((1 - c) * 1 + c * deriv H y) y :=
    fun y => ((hasDerivAt_id y).const_mul _).add ((hH.hasDerivAt y).const_mul _)
  have hs : ContDiff ℝ ∞ fun y => (1 - c) * y + c * H y :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hH.contDiff)
  refine ⟨hs, fun y => ?_, hs.continuous.surjective ?_ ?_⟩
  · rw [(hd y).deriv]
    rcases hc.eq_or_lt with rfl | h
    · simp
    · nlinarith [mul_pos h (hH.deriv_pos y)]
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b, (hH.strictMono.monotone.tendsto_atTop_atTop fun b => by
      obtain ⟨a, rfl⟩ := hH.surjective b
      exact ⟨a, le_rfl⟩).eventually_ge_atTop b] with y h1 h2
    nlinarith
  · refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_le_atBot b, (hH.strictMono.monotone.tendsto_atBot_atBot fun b => by
      obtain ⟨a, rfl⟩ := hH.surjective b
      exact ⟨a, le_rfl⟩).eventually_le_atBot b] with y h1 h2
    nlinarith

/-- A change of the height, faded out with the real part, is a diffeomorphism. -/
theorem exists_isOrientedDiffeo_im {χ : ℝ → ℝ} (hH : TangleB.IsIncrDiffeo H)
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) :
    ∃ φ : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo φ ∧
      ∀ z, φ z = ⟨z.re, (1 - χ z.re) * z.im + χ z.re * H z.im⟩ := by
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℝ, G = fun z => (1 - χ z.re) * z.im + χ z.re * H z.im := ⟨_, rfl⟩
  have hGs : ContDiff ℝ ∞ G := by
    rw [hG]
    exact ((contDiff_const.sub (hχ.comp hre)).mul him).add
      ((hχ.comp hre).mul (hH.contDiff.comp him))
  have hi := fun x => isIncrDiffeo_mix_id hH (hχ0 x) (hχ1 x)
  have hs : ContDiff ℝ ∞ fun z : ℂ => (⟨z.re, G z⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk hGs)
  suffices h : ∃ φ : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo φ ∧ ∀ z, φ z = ⟨z.re, G z⟩ by
    rwa [hG] at h
  refine exists_isOrientedDiffeo_of_bijective hs ⟨fun z w h => ?_, fun w => ?_⟩ fun z => ?_
  · obtain ⟨h1, h2⟩ := Complex.mk.inj h
    refine Complex.ext h1 ((hi z.re).strictMono.injective ?_)
    simp only [hG] at h2
    rw [h2, h1]
  · obtain ⟨y, hy⟩ := (hi w.re).surjective w.im
    exact ⟨⟨w.re, y⟩, Complex.ext rfl (by rw [hG]; exact hy)⟩
  · have h1 : HasFDerivAt (fun z : ℂ => (⟨z.re, G z⟩ : ℂ))
        ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (Complex.reCLM.prod (fderiv ℝ G z)))
        z :=
      (Complex.equivRealProdCLM.symm.hasFDerivAt).comp z (Complex.reCLM.hasFDerivAt.prodMk
        ((hGs.differentiable (by simp)) z).hasFDerivAt)
    have h2 : HasDerivAt (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) Complex.I z.im := by
      have h3 :=
        ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I).const_add (z.re : ℂ)
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by simp)
      apply Complex.ext <;> simp
    have h3 : HasDerivAt (fun y : ℝ => G ⟨z.re, y⟩) (fderiv ℝ G z Complex.I) z.im :=
      ((hGs.differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt z.im h2
    rw [h1.fderiv, det_complex]
    have h4 := (hi z.re).deriv_pos z.im
    rw [hG] at h3
    rw [h3.deriv] at h4
    simpa [hG] using h4

/-! #### Drawings of the same slices -/

/-- An increasing smooth function which moves no point outside an interval is a diffeomorphism. -/
theorem isIncrDiffeo_of_eq {s t : ℝ} (hH : ContDiff ℝ ∞ H) (hH' : ∀ x, 0 < deriv H x)
    (hs : ∀ y, y ≤ s → H y = y) (ht : ∀ y, t ≤ y → H y = y) : TangleB.IsIncrDiffeo H := by
  refine ⟨hH, hH', hH.continuous.surjective ?_ ?_⟩
  · exact tendsto_id.congr' ((eventually_ge_atTop t).mono fun y hy => (ht y hy).symm)
  · exact tendsto_id.congr' ((eventually_le_atBot s).mono fun y hy => (hs y hy).symm)

namespace IsDrawing

variable {s t r : ℝ} {A B A' B' : Set ℝ}

/-- The events of a drawing lie between its two heights. -/
theorem im_mem (h : IsDrawing X v s t r A w B S) (he : IsScan X v S w e) :
    ∀ z ∈ e, s < z.im ∧ z.im < t := fun z hz => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  have hE := he.getElem (he.length_eq ▸ hk) hk
  exact ⟨hE.lt_im h.below, hE.im_lt h.above⟩

/-- A change of the height that carries the heights of the events of a drawing to those of another
drawing of the same slices. -/
theorem exists_heights (hst : s < t) (h : IsDrawing X v s t r A w B S)
    (h' : IsDrawing X v' s t r A' w B' S') (he : IsScan X v S w e) (he' : IsScan X v' S' w e') :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ y, 0 < deriv H y) ∧ (∀ y, y ≤ s → H y = y) ∧
      (∀ y, t ≤ y → H y = y) ∧ ∀ k (hk : k < e.length) (hk' : k < e'.length), H e[k].im = e'[k].im ∧
        ∀ᶠ y in 𝓝 e[k].im, H y = y + (H e[k].im - e[k].im) := by
  have hlen : e'.length = e.length := he'.length_eq.symm.trans he.length_eq
  have hc : ∀ a, ∃ c, ∀ k (hk : k < e.length) (hk' : k < e'.length), e[k].im = a →
      e'[k].im = c := by
    intro a
    by_cases ha : ∃ k, ∃ hk : k < e.length, e[k].im = a
    · obtain ⟨k, hk, rfl⟩ := ha
      refine ⟨(e'[k]'(hlen ▸ hk)).im, fun l hl hl' hlk => ?_⟩
      obtain rfl := he.getElem_inj hl hk hlk
      rfl
    · exact ⟨0, fun k hk _ hka => absurd ⟨k, hk, hka⟩ ha⟩
  choose c hc using hc
  have hA : ∀ a ∈ (e.map Complex.im).toFinset, ∃ k, ∃ (hk : k < e.length) (hk' : k < e'.length),
      e[k].im = a ∧ e'[k].im = c a := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    exact ⟨k, hk, hlen ▸ hk, rfl, hc _ k hk _ rfl⟩
  obtain ⟨H, hH, hH', hHs, hHt, hHA⟩ := exists_increasing_germs hst (e.map Complex.im).toFinset
    (fun a x => x + (c a - a)) (fun a ha => by
      obtain ⟨k, hk, -, rfl, -⟩ := hA a ha
      exact h.im_mem he _ (List.getElem_mem hk)) (fun a _ => contDiff_id.add contDiff_const)
    (fun a _ x => by simp) (fun a ha => by
      obtain ⟨k, -, hk, -, hka⟩ := hA a ha
      rw [add_sub_cancel, ← hka]
      exact h'.im_mem he' _ (List.getElem_mem hk)) fun a ha b hb hab => by
      obtain ⟨k, hk, hk', rfl, hka⟩ := hA a ha
      obtain ⟨l, hl, hl', rfl, hlb⟩ := hA b hb
      simp only [add_sub_cancel, ← hka, ← hlb]
      refine List.pairwise_iff_getElem.1 he'.pairwise k l hk' hl' ?_
      by_contra hkl
      rcases (not_lt.1 hkl).eq_or_lt with rfl | hlt
      · exact lt_irrefl _ hab
      · exact lt_asymm hab (List.pairwise_iff_getElem.1 he.pairwise l k hl hk hlt)
  refine ⟨H, hH, hH', hHs, hHt, fun k hk hk' => ?_⟩
  have h1 := hHA e[k].im (List.mem_toFinset.2 (List.mem_map_of_mem (List.getElem_mem hk)))
  have h2 : H e[k].im = c e[k].im := by rw [h1.self_of_nhds, add_sub_cancel]
  exact ⟨h2.trans (hc _ k hk hk' rfl).symm, by rwa [h2]⟩

/-- A drawing after a change of the height that gives its events the heights of those of another
drawing. -/
theorem comap_im (h' : IsDrawing X v' s t r A' w B' S') (he : IsScan X v S w e)
    (he' : IsScan X v' S' w e') (hH : ContDiff ℝ ∞ H) (hinj : Function.Injective H)
    (hHs : ∀ y, y ≤ s → H y = y) (hHt : ∀ y, t ≤ y → H y = y)
    (hHe : ∀ k (hk : k < e.length) (hk' : k < e'.length), H e[k].im = e'[k].im ∧
      ∀ᶠ y in 𝓝 e[k].im, H y = y + (H e[k].im - e[k].im)) :
    IsDrawing X (fun i => ⟨(v' i).re, (v i).im⟩) s t r A' w B' {z | (⟨z.re, H z.im⟩ : ℂ) ∈ S'} := by
  have heT := he.comap_im he' hH hinj hHe
  have hcont : Continuous fun z : ℂ => (⟨z.re, H z.im⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (hH.continuous.comp Complex.continuous_im))
  exact ⟨h'.isClosed.preimage hcont, fun z hz => h'.abs_re_lt ⟨z.re, H z.im⟩ hz,
    fun z hz => h'.below ⟨z.re, H z.im⟩ ((hHs _ hz).trans_le hz),
    fun z hz => h'.above ⟨z.re, H z.im⟩ (hz.trans_eq (hHt _ hz).symm),
    _, heT.pairwise, heT.isEvent, heT.regular⟩

end IsDrawing

/-- **A drawing is determined by its slices and its ends**, up to diffeomorphisms of the plane. -/
theorem IsDrawing.isCarried {s t r s' t' : ℝ} {A B : Set ℝ} (h : IsDrawing X v s t r A w B S)
    (h' : IsDrawing X v' s t r A w B S') (hs : s' < s) (ht : t < t') :
    IsCarried s' t' r {i | i ∈ discs w} v S v' S' := by
  obtain ⟨e, he⟩ : ∃ e, IsScan X v S w e := h.events.imp fun e he => ⟨he.1, he.2.1, he.2.2⟩
  obtain ⟨e', he'⟩ : ∃ e, IsScan X v' S' w e := h'.events.imp fun e he => ⟨he.1, he.2.1, he.2.2⟩
  have hlen : e'.length = e.length := he'.length_eq.symm.trans he.length_eq
  by_cases hnil : e = []
  · subst hnil
    obtain rfl : e' = [] := List.eq_nil_of_length_eq_zero hlen
    exact h.isCarried_of_map_im_eq h' he he' rfl hs ht
  obtain ⟨z₀, hz₀⟩ := List.exists_mem_of_ne_nil e hnil
  have hst : s < t := (h.im_mem he z₀ hz₀).1.trans (h.im_mem he z₀ hz₀).2
  obtain ⟨H, hH, hH', hHs, hHt, hHe⟩ := h.exists_heights hst h' he he'
  have hHi := isIncrDiffeo_of_eq hH hH' hHs hHt
  have heT := he.comap_im he' hH hHi.strictMono.injective hHe
  have hT := h'.comap_im he he' hH hHi.strictMono.injective hHs hHt hHe
  refine (h.isCarried_of_map_im_eq hT he heT ?_ hs ht).trans (IsCarried.mono ?_ hs.le ht.le le_rfl
    subset_rfl)
  · refine List.ext_getElem (by simp [hlen]) fun k hk hk' => ?_
    simp
  -- the diffeomorphism along the vertical lines
  obtain ⟨r₁, hr₁, hS'⟩ := h'.exists_abs_re_le
  have hr₁0 : 0 ≤ r₁ := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz₀
    exact (abs_nonneg _).trans (hS' _ (he'.getElem (he.length_eq ▸ hk) (hlen ▸ hk)).1)
  let b : ContDiffBump (0 : ℝ) := ⟨(r₁ + r) / 2, r, by linarith, by linarith⟩
  have hb1 : ∀ x, |x| ≤ (r₁ + r) / 2 → b x = 1 := fun x hx =>
    b.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs])
  obtain ⟨φ, hφ, hφH⟩ := exists_isOrientedDiffeo_im hHi b.contDiff (fun _ => b.nonneg)
    fun _ => b.le_one
  have hφ1 : ∀ z : ℂ, |z.re| ≤ (r₁ + r) / 2 → φ z = ⟨z.re, H z.im⟩ := fun z hz => by
    rw [hφH, hb1 _ hz]
    simp
  have hφid : ∀ z : ℂ, H z.im = z.im → φ z = z := fun z hz => by
    rw [hφH, hz]
    exact Complex.ext rfl (by ring)
  have hmem : ∀ z : ℂ, (⟨z.re, H z.im⟩ : ℂ) ∈ S' ↔ φ z ∈ S' := by
    intro z
    by_cases hz : |z.re| ≤ (r₁ + r) / 2
    · rw [hφ1 z hz]
    · have h1 : r₁ < |z.re| := by linarith
      refine iff_of_false (fun h => absurd (hS' _ h) (not_le.2 h1)) fun h => ?_
      have h2 := hS' _ h
      rw [hφH] at h2
      exact absurd h2 (not_le.2 h1)
  refine ⟨φ, hφ, fun z hz => ⟨?_, ?_, ?_⟩, ?_, fun i hi => ?_⟩
  · by_contra hcon
    refine hz ?_
    rw [hφH, b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact not_lt.1 hcon)]
    exact Complex.ext rfl (by ring)
  · by_contra hcon
    exact hz (hφid z (hHs _ (not_lt.1 hcon)))
  · by_contra hcon
    exact hz (hφid z (hHt _ (not_lt.1 hcon)))
  · ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem z).1 hz
    · intro hz
      exact ⟨φ.symm z, (hmem _).2 (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply z⟩
  · obtain ⟨k, hk, hke, p, hkp, hik⟩ := he.exists_getElem_eq_disc hi
    have hke' : k < e'.length := hlen ▸ hke
    have hE' := he'.getElem hk hke'
    rw [hkp] at hE'
    have hvi : v' i = e'[k] := hE'.2.2.1
    have h1 : |(v' i).re| < (r₁ + r) / 2 := by
      rw [hvi]
      linarith [hS' _ hE'.1]
    obtain ⟨h2, h3⟩ := hHe k hke hke'
    rw [← hik] at h2 h3
    filter_upwards [(Complex.continuous_re.abs.tendsto (⟨(v' i).re, (v i).im⟩ : ℂ)).eventually
      (eventually_lt_nhds h1),
      (Complex.continuous_im.tendsto (⟨(v' i).re, (v i).im⟩ : ℂ)).eventually h3] with z hz hz'
    rw [hφ1 z hz.le, hz', h2, ← hvi]
    apply Complex.ext <;> simp

end Heights

end FurtherNotions.PlanarIsotopy
