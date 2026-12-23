import Canon.Lemmas.Skein.IsotopyExtension.Local
import Canon.Published2.AmbientIsotopy.Supported
import Canon.Published2.MapIsotopy

/-!
# Ambient isotopies relative to a fixed set

The isotopy extension theorems for tangles carry one map to another one by a diffeotopy with compact
support which fixes a given set `Z`: this is `Skein.IsotopyCarriesFixing`.  In the official terms the
diffeotopy is a `Published2.AmbientIsotopy` with compact support.

The official relation between maps, `Published2.MapIsotopy.AmbientlyIsotopicRel`, is weaker.  It asks
for a family of homeomorphisms, which need not be smooth and may move points outside every compact
set.  The two relations differ in these two points only, and both matter.

## Main results

* `Published2.Links.AmbientIsotopy.isotopyCarriesFixing_iff`: the relation of the proofs, in terms of
  the official ambient isotopies.
* `Published2.Links.AmbientIsotopy.ambientlyIsotopicRel`: it implies the official relation of maps.
* `Published2.Links.AmbientIsotopy.exists_not_compact`, `exists_not_smooth`: the converse fails for
  maps that are carried to each other only by isotopies without compact support, and for maps that
  are carried to each other only by isotopies that are not smooth.
-/

open scoped Manifold
open Set

namespace Published2.Links.AmbientIsotopy

open Published2.MapIsotopy (AmbientlyIsotopicRel)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {α : Type*}
  {Z : Set M} {A : Set α} {f g : α → M}

/-- An isotopy which fixes the set `Z` carries the map `f` to the map `g` on the set `A` exactly when
an official ambient isotopy with compact support fixes `Z` at all times and its end sends `f a` to
`g a` for every `a` in `A`. -/
theorem isotopyCarriesFixing_iff :
    Skein.IsotopyCarriesFixing I Z A f g ↔
      ∃ F : Published2.AmbientIsotopy I M, F.IsCompactlySupportedIn univ ∧
        (∀ t, ∀ z ∈ Z, F.stage t z = z) ∧ EqOn (F.stage 1 ∘ f) g A := by
  constructor
  · rintro ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, hZ, hA⟩
    exact ⟨⟨Φ, h1, h0⟩, ⟨K, subset_univ K, hK, fun t x hx => congrArg Prod.snd (hKΦ t x hx)⟩,
      fun t z hz => congrArg Prod.snd (hZ t z hz), fun a ha => congrArg Prod.snd (hA a ha)⟩
  · rintro ⟨F, ⟨K, -, hK, hKF⟩, hZ, hA⟩
    exact ⟨F.track, F.fst_track, F.track_zero,
      ⟨K, hK, fun t x hx => by rw [F.track_apply, hKF t x hx]⟩,
      fun t z hz => by rw [F.track_apply, hZ t z hz], fun a ha => by
        rw [F.track_apply]
        exact congrArg _ (hA ha)⟩

/-- If an isotopy which fixes the set `Z` carries `f` to `g` on `A`, then the restrictions of `f` and
`g` to `A`, each continued by the inclusion of `Z`, are ambiently isotopic relative to `Z`. -/
theorem ambientlyIsotopicRel (h : Skein.IsotopyCarriesFixing I Z A f g) :
    AmbientlyIsotopicRel (range Sum.inr) (Sum.elim (A.domRestrict f) ((↑) : Z → M))
      (Sum.elim (A.domRestrict g) (↑)) := by
  obtain ⟨F, -, hZ, hA⟩ := isotopyCarriesFixing_iff.1 h
  refine ⟨fun t => (F.stage t).toHomeomorph, ?_, ?_, ?_, ?_⟩
  · exact continuous_snd.comp (F.track.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  · ext y
    exact congrArg Prod.snd (F.track_zero y)
  · rintro t _ ⟨z, rfl⟩
    exact hZ t z z.2
  · funext x
    obtain a | z := x
    · exact hA a.2
    · exact hZ 1 z z.2

/-- The translation of the line by `1` is carried to the identity by an isotopy of the line, but not
by one with compact support. -/
theorem exists_not_compact :
    AmbientlyIsotopicRel ∅ (fun x : ℝ => x) (fun x => x + 1) ∧
      ¬ Skein.IsotopyCarriesFixing 𝓘(ℝ, ℝ) ∅ univ (fun x : ℝ => x) fun x => x + 1 := by
  refine ⟨⟨fun t => Homeomorph.addRight (t : ℝ), ?_, ?_, fun _ z hz => hz.elim, ?_⟩, fun h => ?_⟩
  · show Continuous fun p : unitInterval × ℝ => p.2 + (p.1 : ℝ)
    fun_prop
  · ext y
    simp
  · funext x
    simp
  · obtain ⟨F, ⟨K, -, hK, hF⟩, -, h⟩ := isotopyCarriesFixing_iff.1 h
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem K).1 fun h' => noncompact_univ ℝ (h' ▸ hK)
    have h1 : F.stage 1 x = x + 1 := h (mem_univ x)
    linarith [hF 1 x hx]

/-- For `0 ≤ c ≤ 1 / 2` the map `x ↦ x + c |x|` is a homeomorphism of the line. -/
noncomputable def bend (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1 / 2) : ℝ ≃ₜ ℝ where
  toFun x := x + c * |x|
  invFun x := (x - c * |x|) / (1 - c ^ 2)
  left_inv x := by
    have hc : 1 - c ^ 2 ≠ 0 := by nlinarith
    have hx : |(x + c * |x|)| = |x| + c * x := by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact abs_of_nonneg (by nlinarith)
      · rw [abs_of_neg (by nlinarith)]
        ring
    dsimp only
    rw [hx]
    field_simp
    ring
  right_inv x := by
    have hc : 0 < 1 - c ^ 2 := by nlinarith
    have hx : |(x - c * |x|) / (1 - c ^ 2)| = (|x| - c * x) / (1 - c ^ 2) := by
      rw [abs_div, abs_of_pos hc]
      congr 1
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact abs_of_nonneg (by nlinarith)
      · rw [abs_of_neg (by nlinarith)]
        ring
    dsimp only
    rw [hx]
    field_simp
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The map `x ↦ x + |x| / 2` of the line is carried to the identity on the interval from `-1` to `1`
by an isotopy of the line, but not by a smooth one, as it has no derivative at `0`. -/
theorem exists_not_smooth :
    AmbientlyIsotopicRel ∅ (fun x : Icc (-1 : ℝ) 1 => (x : ℝ)) (fun x => x + 1 / 2 * |(x : ℝ)|) ∧
      ¬ Skein.IsotopyCarriesFixing 𝓘(ℝ, ℝ) ∅ (Icc (-1) 1) (fun x : ℝ => x)
        fun x => x + 1 / 2 * |x| := by
  refine ⟨⟨fun t => bend (t / 2) (by linarith [t.2.1]) (by linarith [t.2.2]), ?_, ?_,
    fun _ z hz => hz.elim, ?_⟩, fun h => ?_⟩
  · show Continuous fun p : unitInterval × ℝ => p.2 + (p.1 : ℝ) / 2 * |p.2|
    fun_prop
  · ext y
    simp [bend]
  · funext x
    simp [bend]
  · obtain ⟨F, -, -, h⟩ := isotopyCarriesFixing_iff.1 h
    have hd : DifferentiableAt ℝ (F.stage 1) 0 :=
      ((F.stage 1).contMDiff.contDiff.differentiable (by simp)) 0
    have he : (fun x : ℝ => 2 * (F.stage 1 x - x)) =ᶠ[nhds 0] abs := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with x hx
      have h1 : F.stage 1 x = x + 1 / 2 * |x| := h hx
      rw [h1]
      ring
    exact not_differentiableAt_abs_zero
      (((hd.sub differentiableAt_id).const_mul 2).congr_of_eventuallyEq he.symm)

end Published2.Links.AmbientIsotopy
