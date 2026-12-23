/-
The two notions of a point-pushing diffeomorphism agree.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.SharedLemmasB.PointPushes
import Canon.Lemmas.Surface.PointPush.Hom
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Other.Proofs.Manifold.Surface.PointPush
import Canon.Surface.PointPush.Map
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Point pushes: the relation on diffeomorphisms and the relations on mapping classes

`Canon.IsPointPush x₀ γ φ` says of a diffeomorphism `φ` of a smooth manifold that it pushes the
point `x₀` along the loop class `γ`; no orientation enters.  The official relations
`Surface.Mod.IsPointPush` and `Surface.HomeoMod.IsPush` say the same of a mapping class of an
oriented manifold with the marked point `x₀`, by diffeomorphisms and by homeomorphisms.

## Main results

* `Published2.Links.Surface.isPointPush_iff_isPushAlong`: the relation agrees with
  `Surface.IsPushAlong`.
* `Published2.Links.Surface.isPointPush_iff`: a diffeomorphism is a point push exactly when it
  fixes `x₀` and the boundary, preserves orientation, and its mapping class is a point push in the
  sense of `Surface.Mod.IsPointPush`.
* `Published2.Links.Surface.homeoMod_isPush_iff`: a mapping class of homeomorphisms is a push in
  the sense of `Surface.HomeoMod.IsPush` exactly when some point-pushing diffeomorphism represents
  it.
-/

open scoped Manifold ContDiff

namespace Manifold

open private of_family_aux from Canon.Lemmas.Virtual.ThickenedBoundary

/-- A jointly `C¹` family of maps with bijective derivatives at `x₀` preserves orientation at `x₀`
for every value of the parameter as soon as it does so for one value. -/
private theorem Orientation.PreservesAt.of_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {o : Orientation I M} {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o (f t₀) x₀) (t : ℝ) : o.PreservesAt o (f t) x₀ :=
  of_family_aux hf hbij h₀ t

end Manifold

namespace Published2.Links.Surface

open _root_.Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {x₀ : S} {γ : FundamentalGroup S x₀}

/-- Every stage of a smooth family of diffeomorphisms that starts at the identity and fixes the
boundary lies in the group of orientation-preserving diffeomorphisms fixing the boundary. -/
theorem toHomeomorph_mem_diffeoGroup {Φ : ℝ → S ≃ₘ⟮I, I⟯ S}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × S => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hb : ∀ t, ∀ x ∈ I.boundary S, Φ t x = x) (t : ℝ) :
    (Φ t).toHomeomorph ∈ diffeoGroup o ∅ :=
  ⟨⟨⟨(Φ t).contMDiff, (Φ t).symm.contMDiff,
    o.preserves_of_diffeomorph_family Φ hΦ (Diffeomorph.ext h0) t⟩, hb t⟩, Set.image_empty _⟩

/-- **Point-pushing diffeomorphisms agree**: `Canon.IsPointPush x₀ γ φ` holds exactly when `φ`
preserves orientation, fixes `x₀` and the boundary, and pushes `x₀` along `γ` in the sense of
`Surface.IsPushAlong`.  This holds for every orientation of the manifold and every `γ` and `φ`. -/
theorem isPointPush_iff_isPushAlong {φ : S ≃ₘ⟮I, I⟯ S} :
    Canon.IsPointPush x₀ γ φ ↔
      ∃ h : φ.toHomeomorph ∈ diffeoGroup o {x₀}, IsPushAlong o x₀ γ ⟨φ.toHomeomorph, h⟩ := by
  constructor
  · rintro ⟨Φ, hΦ, h0, h1, hb, p, hp, hγ⟩
    have hmem := toHomeomorph_mem_diffeoGroup o hΦ h0 hb
    have e : (Φ 1).toHomeomorph = φ.toHomeomorph := Homeomorph.ext h1
    refine ⟨mem_diffeoGroup_singleton_iff.2 ⟨e ▸ hmem 1, ?_⟩, fun t => (Φ t).toHomeomorph, hmem,
      hΦ, Homeomorph.ext h0, e, p, hp, hγ⟩
    have h := hp 1
    rw [p.target] at h
    exact (h.trans (h1 x₀)).symm
  · rintro ⟨_, F, hF, hFs, hF0, hF1, p, hp, hγ⟩
    exact ⟨fun t => ⟨(F t).toEquiv, contMDiff_of_mem_diffeoGroup (hF t),
      contMDiff_symm_of_mem_diffeoGroup (hF t)⟩, hFs, fun x => DFunLike.congr_fun hF0 x,
      fun x => DFunLike.congr_fun hF1 x, fun t x hx => (hF t).1.2 x hx, p, hp, hγ⟩

omit [FiniteDimensional ℝ E] in
/-- A diffeomorphism pushes the marked point along `γ` as soon as its mapping class is a point
push along `γ`: the isotopy to the pushing representative keeps the marked point fixed. -/
theorem isPushAlong_of_isPointPush {f : diffeoGroup o {x₀}}
    (h : Mod.IsPointPush o x₀ γ (QuotientGroup.mk f)) : IsPushAlong o x₀ γ f := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, hf, rfl⟩ := h
  obtain ⟨L, hL, hLs, hL0, hL1⟩ := Mod.mk_eq_mk_iff.1 hf
  have hL' : ∀ t, L t * (F 1)⁻¹ ∈ diffeoGroup o {x₀} := fun t => mul_mem (hL t) (inv_mem h1)
  obtain ⟨K, r, hK, hKs, hK0, hK1, hr, hrh⟩ := exists_isotopy_trans o hF hFs hF0
    (fun t => mem_diffeoGroup_empty_of_mem_singleton (hL' t))
    (hLs.comp (contMDiff_fst.prodMk
      ((contMDiff_symm_of_mem_diffeoGroup h1).comp contMDiff_snd)))
    (show L 0 * (F 1)⁻¹ = 1 by rw [hL0, mul_inv_cancel]) hq
    (q := Path.refl x₀) fun t => (apply_eq_of_mem_diffeoGroup_singleton (hL' t)).symm
  refine ⟨K, hK, hKs, hK0, ?_, r, hr, ?_⟩
  · rw [hK1, inv_mul_cancel_right, hL1]
  · exact FundamentalGroup.fromPath_mk_eq_iff.2
      (hrh.trans ⟨Path.Homotopy.transRefl q⟩)

/-- **Point pushes agree**: `Canon.IsPointPush x₀ γ φ` holds exactly when the diffeomorphism `φ`
preserves orientation, fixes `x₀` and the boundary, and its mapping class is a point push along
`γ` in the sense of the official relation `Surface.Mod.IsPointPush`. -/
theorem isPointPush_iff {φ : S ≃ₘ⟮I, I⟯ S} :
    Canon.IsPointPush x₀ γ φ ↔ ∃ h : φ.toHomeomorph ∈ diffeoGroup o {x₀},
      Mod.IsPointPush o x₀ γ (QuotientGroup.mk ⟨φ.toHomeomorph, h⟩) :=
  (isPointPush_iff_isPushAlong o).trans
    (exists_congr fun _ => ⟨IsPushAlong.isPointPush, isPushAlong_of_isPointPush o⟩)

/-- **Point pushes by diffeomorphisms and by homeomorphisms agree**: a mapping class of
homeomorphisms is a push along `γ` in the sense of the official relation
`Surface.HomeoMod.IsPush` exactly when it is the class of a diffeomorphism `φ` with
`Canon.IsPointPush x₀ γ φ`. -/
theorem homeoMod_isPush_iff [T2Space S] {c : HomeoMod o {x₀}} :
    HomeoMod.IsPush o x₀ γ c ↔ ∃ (φ : S ≃ₘ⟮I, I⟯ S) (h : φ.toHomeomorph ∈ homeoGroup o {x₀}),
      Canon.IsPointPush x₀ γ φ ∧ QuotientGroup.mk ⟨φ.toHomeomorph, h⟩ = c := by
  constructor
  · intro h
    by_cases hx : I.IsInteriorPoint x₀
    · obtain ⟨f, hf⟩ := exists_isPushAlong o hx γ
      let φ : S ≃ₘ⟮I, I⟯ S := ⟨(f : S ≃ₜ S).toEquiv, contMDiff_of_mem_diffeoGroup f.2,
        contMDiff_symm_of_mem_diffeoGroup f.2⟩
      refine ⟨φ, diffeoGroup_le_homeoGroup _ f.2, (isPointPush_iff_isPushAlong o).2 ⟨f.2, hf⟩, ?_⟩
      rw [← (SharedLemmasB.PointPushes.isPush_iff o hx).1 h, ← hf.mk_eq_pointPush hx]
      rfl
    · obtain ⟨F, hF, hFb, hF0, h1, q, hq, rfl, rfl⟩ := h
      have hb : x₀ ∈ I.boundary S := (I.isBoundaryPoint_iff_not_isInteriorPoint x₀).2 hx
      refine ⟨Diffeomorph.refl I S ∞, one_mem (homeoGroup o {x₀}),
        ⟨fun _ => Diffeomorph.refl I S ∞, contMDiff_snd, fun _ => rfl, fun _ => rfl,
          fun _ _ _ => rfl, q, fun t => (hq t).trans (hFb t x₀ hb), rfl⟩, ?_⟩
      refine HomeoMod.mk_eq_mk_iff.2 ?_
      have hmem : ∀ t, F t ∈ homeoGroup o {x₀} := fun t => by
        rw [← homeoGroup_inf_fixing x₀]
        exact ⟨mem_homeoGroup_of_isotopy hF hF0 hFb t, fun y hy => by
          obtain rfl : y = x₀ := hy
          exact hFb t y hb⟩
      have h2 := Homeomorph.isotopicThrough_of_family hF hmem
      rwa [hF0] at h2
  · rintro ⟨φ, h, hφ, rfl⟩
    obtain ⟨Φ, hΦ, h0, h1, hb, p, hp, hγ⟩ := hφ
    have e : (Φ 1).toHomeomorph = φ.toHomeomorph := Homeomorph.ext h1
    have h' : (Φ 1).toHomeomorph ∈ homeoGroup o {x₀} := e ▸ h
    exact ⟨fun t => (Φ t).toHomeomorph, hΦ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), fun t => hb t,
      Homeomorph.ext h0, h', p, hp, congrArg QuotientGroup.mk (Subtype.ext e), hγ⟩

end Published2.Links.Surface
