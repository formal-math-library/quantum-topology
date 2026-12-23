/-
Core crossings and links which miss a torus about the core.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Classes
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Legs
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands
import Canon.Lemmas.Skein.CoreTwist

/-!
# Core crossings come from links which miss a torus

Let `U` be the complement of the core of a tube of a three-manifold, and `Y` the set of the points
of `U` which the shear of the tube carries to points of `U`: the complement of two parallel circles.
The two sides of a core crossing are the images of one framed link `K` of `Y`, under the inclusion
of `Y` in `U` and under the shear.  In the skein module of `Y` the class of `K` is a combination of
classes of framed links which miss a torus about the two circles.  So the difference of the two
sides is a combination of differences of framed links which agree outside this torus and are
isotopic inside.

## Main results

* `FurtherProofs.SkeinFloer.coreCrossingSpan_le`: a submodule which contains the latter
  differences contains the differences of the core crossings.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
  {o : Manifold.Orientation I M} {U V : Opens M} {R : Type*} [CommRing R] {A : Rˣ}

/-- A smooth injective orientation-preserving map of `M` which carries the open set `V` into the
open set `U` carries framed links of `V` to framed links of `U`. -/
theorem exists_map_mk {τ : M → M} (hτ : ContMDiff I I ∞ τ) (hi : Injective τ)
    (ho : o.Preserves o τ) (hVU : ∀ x ∈ V, τ x ∈ U) (L : FramedLink I V) :
    ∃ L' : FramedLink I U, Subtype.val '' (L' : Set U) = τ '' (Subtype.val '' (L : Set V)) ∧
      SkeinModule.map (o.restrictOpens V) (o.restrictOpens U) R A
        (fun x : V => (⟨τ x, hVU x x.2⟩ : U)) (SkeinModule.mk (o.restrictOpens V) R A L) =
        SkeinModule.mk (o.restrictOpens U) R A L' := by
  have hs : ContMDiff I I ∞ (fun x : V => (⟨τ x, hVU x x.2⟩ : U)) :=
    Manifold.contMDiff_opens_iff.2 (hτ.comp contMDiff_subtype_val)
  have hinj : Injective (fun x : V => (⟨τ x, hVU x x.2⟩ : U)) := fun x y hxy =>
    Subtype.ext (hi (congrArg Subtype.val hxy))
  have hor : (o.restrictOpens V).Preserves (o.restrictOpens U)
      (fun x : V => (⟨τ x, hVU x x.2⟩ : U)) :=
    Manifold.Orientation.preserves_restrictOpens_of_eq (hτ.of_le (by simp)) (fun x => ho x)
      fun _ => rfl
  refine ⟨L.map fun x : V => (⟨τ x, hVU x x.2⟩ : U), ?_, SkeinModule.map_mk hs hinj hor L⟩
  rw [FramedLink.coe_map hs hinj hor, image_image, image_image]

/-- Every point at the distance `r z` from the axis is a point of the shell at the height `z`. -/
theorem exists_shellMap_eq {t₀ : ℝ} {r : ℝ → ℝ} {z : ℝ} (hr : 0 < r z)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 1 ^ 2 + p 2 ^ 2 = r z ^ 2) :
    ∃ q : EuclideanSpace ℝ (Fin 3), q 2 = z ∧ shellMap t₀ r q = p := by
  have h1 : ‖(⟨-(p 2), p 1⟩ : ℂ)‖ = r z := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, neg_sq, add_comm, hp, Real.sqrt_sq hr.le]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Complex.arg ⟨-(p 2), p 1⟩ / (2 * Real.pi) := ⟨_, rfl⟩
  have h2 : 2 * Real.pi * θ = Complex.arg ⟨-(p 2), p 1⟩ := by
    rw [hθ]
    field_simp
  have h3 := Complex.norm_mul_cos_arg (⟨-(p 2), p 1⟩ : ℂ)
  have h4 := Complex.norm_mul_sin_arg (⟨-(p 2), p 1⟩ : ℂ)
  rw [h1, ← h2] at h3 h4
  refine ⟨!₂[p 0 - t₀ + θ, θ, z], by simp, ?_⟩
  ext j
  fin_cases j
  · simp only [shellMap]
    simp
    ring
  · simpa [shellMap] using h4
  · simp only [shellMap]
    simp
    linarith

/-- **Core crossings.**  Let `U` be the complement of the core of a tube.  A submodule of the skein
module of `U` contains the differences of the core crossings if it contains the differences of the
framed links which miss a round torus about the core and are carried to each other by a diffeotopy
supported inside this torus. -/
theorem coreCrossingSpan_le (hE : Module.finrank ℝ E = 3) (hπ : IsLatticeCover I π tubeLattice)
    (hU : (U : Set M) = (tubeCircle π 0)ᶜ) {F : Type*} [Field F] {A : Fˣ}
    (hA : ∀ n > 0, A ^ n ≠ 1) {W : Submodule F (SkeinModule (o.restrictOpens U) F A)}
    (hW : ∀ (ρ : ℝ) (Φ : ℝ → M → M) (K₁ K₂ : FramedLink I U), 0 < ρ → IsInteriorDiffeotopy I Φ →
      (∀ u, ∀ x ∉ π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 ^ 2 + p 2 ^ 2 < ρ ^ 2}, Φ u x = x) →
      (∀ p : EuclideanSpace ℝ (Fin 3), p 1 ^ 2 + p 2 ^ 2 = ρ ^ 2 →
        π p ∉ Subtype.val '' (K₁ : Set U)) →
      Subtype.val '' (K₂ : Set U) = Φ 1 '' (Subtype.val '' (K₁ : Set U)) →
      SkeinModule.mk (o.restrictOpens U) F A K₁ - SkeinModule.mk (o.restrictOpens U) F A K₂ ∈ W) :
    coreCrossingSpan o U F A π ≤ W := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨K₁, K₂, ⟨t, w, e, he, he8, hw, hwe, hout, h₁, h₂, hrun⟩, rfl⟩
  obtain ⟨n, b, i, τ, κ, hb, hbS, hκ, hwin⟩ := hrun.exists_affine he
  obtain ⟨Φ, hΦ, hΦid, hΦs, hΦo⟩ := exists_shear hE hπ (a := e / 16) (e := e) (by linarith)
    (by linarith)
  have hΦK : Φ 1 '' (Subtype.val '' (K₁ : Set U)) = Subtype.val '' (K₂ : Set U) :=
    image_shear he (by linarith) (hΦid 1) hΦs hout h₁ h₂
  -- the complement of the two circles
  let Y : Opens M := ⟨(U : Set M) ∩ Φ 1 ⁻¹' U,
    U.isOpen.inter (U.isOpen.preimage (hΦ.contMDiff_apply 1).continuous)⟩
  have hKY : bandSet b ⊆ Y := by
    rw [hbS]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    have h3 : Φ 1 x ∈ Subtype.val '' (K₂ : Set U) := hΦK ▸ ⟨x, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, -, hy⟩ := h3
    show Φ 1 x ∈ (U : Set M)
    rw [← hy]
    exact y.2
  -- the shell of the tube
  obtain ⟨r, α, β, hβ, hr, hra, hπ', ho'⟩ := exists_shellMap hE o hπ t (ρ₁ := 3 / 2 * e)
    (ρ₂ := 3 * e) (by linarith) (by linarith)
  have hdist : ∀ p q : EuclideanSpace ℝ (Fin 3), π p = π (shellMap t r q) →
      p 1 ^ 2 + p 2 ^ 2 = r (q 2) ^ 2 := fun p q hpq => by
    obtain ⟨-, -, h3, h4⟩ := KCF.mem_axisLattice_iff.1 ((hπ.2.2.2 _ _).1 hpq)
    rw [PiLp.sub_apply, sub_eq_zero] at h3 h4
    rw [h3, h4]
    simp only [shellMap]
    simp
    linear_combination r (q 2) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * q 1)
  have hr0 : ∀ z, 0 < r z := fun z => by linarith [(hr z).1]
  have hsmall : ∀ z, ∀ p : EuclideanSpace ℝ (Fin 3), |p 1| < e ∧ |p 2| < e →
      p 1 ^ 2 + p 2 ^ 2 < r z ^ 2 := fun z p hp => by
    have h3 : p 1 ^ 2 < e ^ 2 := sq_lt_sq.2 (by rw [abs_of_pos he]; exact hp.1)
    have h4 : p 2 ^ 2 < e ^ 2 := sq_lt_sq.2 (by rw [abs_of_pos he]; exact hp.2)
    have h5 : (3 / 2 * e) ^ 2 < r z ^ 2 := pow_lt_pow_left₀ (hr z).1 (by positivity) two_ne_zero
    nlinarith
  have hrY : ∀ p, (π ∘ shellMap t r) p ∈ Y := fun p => by
    have h3 : π (shellMap t r p) ∈ (U : Set M) := by
      rw [hU]
      rintro ⟨q, ⟨h3, h4⟩, hq⟩
      have h5 := hdist q p hq
      rw [h3, h4] at h5
      nlinarith [pow_pos (hr0 (p 2)) 2]
    refine ⟨h3, ?_⟩
    show Φ 1 (π (shellMap t r p)) ∈ (U : Set M)
    rw [hΦid 1]
    · exact h3
    · rintro ⟨q, hq, hqp⟩
      exact (hsmall (p 2) q hq).ne (hdist q p hqp)
  obtain ⟨b', hb', hbb'⟩ := hb.exists_opens (U := Y) fun i s t ht => hKY ⟨i, s, t, ht, rfl⟩
  -- the class of the link in `Y` is a combination of classes of links which miss a torus
  have hsplit := mk_mem_splitSpan hE (o.restrictOpens Y) hA
    (CoreTube.isLatticeCover_codRestrict hπ' Y hrY) (CoreTube.preserves_codRestrict hπ'.1 ho' Y hrY)
    hb' (L := ⟨bandSet b', n, b', hb', rfl⟩) rfl
    (isStrandPair_legs hπ.2.2.2 he (by rw [abs_of_pos (by linarith)]; linarith) hw hβ hr hra hrY hb
      hκ hwin (by rw [hbS]; exact h₁) hb' fun j s => hbb' j s 0 (by simp))
  have hU₀ : ∀ x ∈ Y, id x ∈ U := fun x hx => hx.1
  have hU₁ : ∀ x ∈ Y, Φ 1 x ∈ U := fun x hx => hx.2
  have hs := hΦ.contMDiff_apply 1
  have hi := hΦ.injective 1 h11
  have ho := hΦo o 1 h11
  set G := SkeinModule.map (o.restrictOpens Y) (o.restrictOpens U) F A
      (fun x : Y => (⟨id x, hU₀ x x.2⟩ : U)) -
    SkeinModule.map (o.restrictOpens Y) (o.restrictOpens U) F A
      (fun x : Y => (⟨Φ 1 x, hU₁ x x.2⟩ : U)) with hG
  have hle : splitSpan (o.restrictOpens Y) F A
      (fun p => (⟨(π ∘ shellMap t r) p, hrY p⟩ : Y)) ≤ W.comap G := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨L, z, hL, rfl⟩
    obtain ⟨L₀, hL₀, hm₀⟩ := exists_map_mk (R := F) (A := A) contMDiff_id injective_id
      (fun x => o.preservesAt_id x) hU₀ L
    obtain ⟨L₁, hL₁, hm₁⟩ := exists_map_mk (R := F) (A := A) hs hi ho hU₁ L
    rw [image_id] at hL₀
    show G _ ∈ W
    rw [hG, LinearMap.sub_apply, hm₀, hm₁]
    refine hW (r z) Φ L₀ L₁ (hr0 z) hΦ (fun u x hx => hΦid u x fun h => hx ?_) (fun p hp => ?_)
      (by rw [hL₁, hL₀])
    · exact image_mono (fun p hp => hsmall z p hp) h
    · obtain ⟨q, hqz, hq⟩ := exists_shellMap_eq (t₀ := t) (hr0 z) hp
      rw [hL₀]
      rintro ⟨x, hx, hxp⟩
      have h3 : x = (⟨(π ∘ shellMap t r) q, hrY q⟩ : Y) :=
        Subtype.ext (hxp.trans (congrArg π hq).symm)
      rw [h3] at hx
      exact hL q hqz hx
  have hmem := hle hsplit
  obtain ⟨L₀, hL₀, hm₀⟩ := exists_map_mk (R := F) (A := A) contMDiff_id injective_id
    (fun x => o.preservesAt_id x) hU₀ ⟨bandSet b', n, b', hb', rfl⟩
  obtain ⟨L₁, hL₁, hm₁⟩ := exists_map_mk (R := F) (A := A) hs hi ho hU₁
    ⟨bandSet b', n, b', hb', rfl⟩
  have hKb : Subtype.val '' bandSet b' = Subtype.val '' (K₁ : Set U) :=
    (image_val_bandSet hbb').trans hbS
  have h3 : SkeinModule.mk (o.restrictOpens U) F A L₀ = SkeinModule.mk (o.restrictOpens U) F A K₁ :=
    (setClass_eq_mk rfl).symm.trans (setClass_eq_mk (by rw [hL₀, image_id]; exact hKb.symm))
  have h4 : SkeinModule.mk (o.restrictOpens U) F A L₁ = SkeinModule.mk (o.restrictOpens U) F A K₂ :=
    (setClass_eq_mk rfl).symm.trans (setClass_eq_mk (by
      rw [hL₁, ← hΦK]
      exact congrArg (Φ 1 '' ·) hKb.symm))
  rw [← h3, ← h4, ← hm₀, ← hm₁]
  exact hmem

end FurtherProofs.SkeinFloer
