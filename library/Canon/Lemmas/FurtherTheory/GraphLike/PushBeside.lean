/-
Pushing relative framed links beside fixed closed bands.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Classes
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.Relative.TransverseMap
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Box

/-!
# Pushing relative framed links beside fixed closed bands

Let `f` be a smooth orientation-preserving map of a manifold without boundary which carries the
interior of a region `N` into that of a region `N'` and the framed points `ξ` to the framed points
`ξ'` on the boundary of `N'`, let a smooth left inverse of `f` carry this boundary near the framed
points into that of `N`, and let `c` be closed bands in the interior of `N'` which miss `f '' N`.
Then `L ↦ f '' L ∪ bandSet c` respects isotopies and the two skein relations, so it gives a linear
map of relative skein modules.  For a thickened surface, `f` a squeeze of the heights and `c` a band
above the squeezed region, this is the action of a framed knot of the surface stacked on the top.

## Main results

* `FurtherTheory.exists_linearMap_pushBeside`.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace FurtherTheory

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] [BoundarylessManifold I W]
  {N N' : Set W} {k : ℕ} {ξ ξ' : Fin k → ℝ → W} {f g : W → W} {n' : ℕ} {c : Fin n' → ℝ × ℝ → W}

omit [T2Space W] [IsManifold I ∞ W] in
/-- In a manifold without boundary the points of a region off its boundary are its interior. -/
theorem mem_diff_regionBoundary_of_boundaryless {x : W} :
    x ∈ N \ regionBoundary I N ↔ x ∈ interior N :=
  mem_diff_regionBoundary_iff.trans (and_iff_left BoundarylessManifold.isInteriorPoint)

/-- The image of a parametrised link, put beside fixed bands, parametrises a link. -/
theorem isRelLinkParam_pushBeside (hf : ContMDiff I I ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv I I f x)) (hint : ∀ x ∈ interior N, f x ∈ interior N')
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, f (ξ i t) = ξ' i t ∧ ξ' i t ∈ N' ∩ regionBoundary I N')
    (hc : IsBandFamily I c) (hcN : bandSet c ⊆ interior N')
    (hdisj : Disjoint (f '' N) (bandSet c))
    {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) :
    IsRelLinkParam I N' ξ' (Fin.append c fun i p => f (b i p)) (fun j p => f (a j p)) ∧
      bandSet (Fin.append c fun i p => f (b i p)) ∪ arcSet (fun j p => f (a j p)) =
        f '' (bandSet b ∪ arcSet a) ∪ bandSet c := by
  have hp : IsRelLinkParam I N' ξ' (fun i p => f (b i p)) (fun j p => f (a j p)) := by
    refine h.comp_left hf hinj.injOn (fun x _ => hd x) (fun x hx hx' => ?_) (fun x hx hx' => ?_)
      fun i t ht _ _ => (hξ i t ht).1
    · exact mem_diff_regionBoundary_of_boundaryless.2
        (hint x (mem_diff_regionBoundary_of_boundaryless.1 ⟨h.subset hx, hx'⟩))
    · obtain ⟨i, t, ht, rfl⟩ : ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ξ i t = x := by
        rcases hx with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
        · exact absurd hx'
            (mem_diff_regionBoundary_of_boundaryless.2 (h.2.1 i s t ht)).2
        · obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
          have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
          rcases (h.2.2.2.2.2.2.1 j (s, t) ⟨⟨hs0, hs1⟩, ht'⟩).2.1 hx' with rfl | rfl
          · exact ⟨i, -t, ⟨neg_le_neg ht'.2, neg_le.1 ht'.1⟩, ((hi t ht').1).symm⟩
          · exact ⟨i', t, ht', ((hi t ht').2).symm⟩
      rw [(hξ i t ht).1]
      exact (hξ i t ht).2
  have himg : bandSet (fun i p => f (b i p)) ∪ arcSet (fun j p => f (a j p)) =
      f '' (bandSet b ∪ arcSet a) := by
    rw [image_union, bandSet_comp, arcSet_map]
  refine ⟨hp.append_bands hc (fun i s t ht => hcN ⟨i, s, t, ht, rfl⟩) ?_, ?_⟩
  · rw [himg]
    exact (hdisj.mono_left (image_mono h.subset)).symm
  · rw [bandSet_append, union_assoc, himg, union_comm]

section
variable (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g) (hgf : LeftInverse g f)
  (hint : ∀ x ∈ interior N, f x ∈ interior N')
  (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, f (ξ i t) = ξ' i t ∧ ξ' i t ∈ N' ∩ regionBoundary I N' ∧
    ∀ᶠ y in 𝓝 (ξ' i t), y ∈ regionBoundary I N' → g y ∈ regionBoundary I N)
  (hc : IsBandFamily I c) (hcN : bandSet c ⊆ interior N') (hdisj : Disjoint (f '' N) (bandSet c))
include hf hg hgf hint hξ hc hcN hdisj

/-- The images of the bands of a link, put beside fixed bands, are the bands of a link. -/
theorem isRelBandSystem_pushBeside {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelBandSystem I N ξ b a) :
    IsRelBandSystem I N' ξ' (Fin.append c fun i p => f (b i p)) (fun j p => f (a j p)) ∧
      bandSet (Fin.append c fun i p => f (b i p)) ∪ arcSet (fun j p => f (a j p)) =
        f '' (bandSet b ∪ arcSet a) ∪ bandSet c := by
  obtain ⟨⟨δ, hδ, hp⟩, ht⟩ := h
  have hmem : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, δ i * t ∈ Icc (-1 : ℝ) 1 := fun i t ht =>
    abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht)
  obtain ⟨h1, h2⟩ := isRelLinkParam_pushBeside (ξ' := fun i t => ξ' i (δ i * t)) hf hgf.injective
    (fun x => injective_mfderiv_of_leftInverse (hf.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) hgf) hint
    (fun i t ht => ⟨(hξ i _ (hmem i t ht)).1, (hξ i _ (hmem i t ht)).2.1⟩) hc hcN hdisj hp
  refine ⟨⟨⟨δ, hδ, h1⟩, ht.comp_left hp.2.2.1 hf hg hgf fun j q hq hq1 => ?_⟩, h2⟩
  obtain ⟨i, i', hi⟩ := hp.2.2.2.2.2.2.2.1 j
  obtain ⟨s, t⟩ := q
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hq.2.2, neg_le.1 hq.2.1⟩
  rcases hq1 with h3 | h3 <;> simp only at h3 <;> subst h3
  · rw [(hi t hq.2).1, (hξ i _ (hmem i _ ht')).1]
    exact (hξ i _ (hmem i _ ht')).2.2
  · rw [(hi t hq.2).2, (hξ i' _ (hmem i' _ hq.2)).1]
    exact (hξ i' _ (hmem i' _ hq.2)).2.2

/-- The image of a link beside fixed bands is a link. -/
theorem isRelLink_pushBeside {L : Set W} (hL : IsRelLink I N ξ L) :
    IsRelLink I N' ξ' (f '' L ∪ bandSet c) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  obtain ⟨h, e⟩ := isRelBandSystem_pushBeside hf hg hgf hint hξ hc hcN hdisj hp
  exact ⟨_, _, _, _, h, e.symm⟩

/-- Isotopic links have isotopic images beside fixed bands. -/
theorem relBandIsotopic_pushBeside {L L' : Set W} (h : RelBandIsotopic I N ξ L L') :
    RelBandIsotopic I N' ξ' (f '' L ∪ bandSet c) (f '' L' ∪ bandSet c) := by
  obtain ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩ := h
  have hstep := fun u hu => isRelBandSystem_pushBeside hf hg hgf hint hξ hc hcN hdisj (hp u hu)
  refine ⟨n' + n, m, fun u => Fin.append c fun i p => f (b u i p), fun u j p => f (a u j p),
    fun i => ?_, fun j => hf.comp_contMDiffOn (ha j), fun u hu => (hstep u hu).1,
    (hstep 0 (left_mem_Icc.2 zero_le_one)).2.symm, (hstep 1 (right_mem_Icc.2 zero_le_one)).2.symm⟩
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (hc.1 i).comp contDiff_snd.contMDiff
  | right i =>
    simp only [Fin.append_right]
    exact hf.comp (hb i)

variable {o : Manifold.Orientation I W} (ho : o.Preserves o f)
include ho

/-- A skein triple has as its image beside fixed bands a skein triple. -/
theorem isRelSkeinTriple_pushBeside {Lp L0 Li : Set W} (h : IsRelSkeinTriple o N ξ Lp L0 Li) :
    IsRelSkeinTriple o N' ξ' (f '' Lp ∪ bandSet c) (f '' L0 ∪ bandSet c)
      (f '' Li ∪ bandSet c) := by
  obtain ⟨h0, hi, φ, hφ, hball, ⟨n, m, b, a, hp, hLp, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
  obtain ⟨hpar, hset⟩ := isRelBandSystem_pushBeside hf hg hgf hint hξ hc hcN hdisj hp
  have hU : Disjoint (f '' (φ '' standardBall)) (bandSet c) :=
    hdisj.mono_left (image_mono (hball.trans interior_subset))
  have hinter : ∀ S, (f '' S ∪ bandSet c) ∩ f '' (φ '' standardBall) =
      f '' (S ∩ φ '' standardBall) := fun S => by
    rw [union_inter_distrib_right, ← image_inter hgf.injective, hU.symm.inter_eq, union_empty]
  have hdiff : ∀ S, (f '' S ∪ bandSet c) \ f '' (φ '' standardBall) =
      f '' (S \ φ '' standardBall) ∪ bandSet c := fun S => by
    rw [union_sdiff_distrib, ← image_sdiff hgf.injective, hU.symm.sdiff_eq_left]
  have hstrip : ∀ σ, IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ →
      IsCrossStrip (Fin.append c fun i p => f (b i p)) (f ∘ φ) σ ∨
        IsArcCrossStrip (fun j p => f (a j p)) (f ∘ φ) σ := by
    rintro σ (⟨i, t₀, v, e, hv, he, hst⟩ | hσ)
    · refine Or.inl ⟨Fin.natAdd n' i, t₀, v, e, hv, he, fun t ht s hs => ?_⟩
      rw [Fin.append_right]
      exact congrArg f (hst t ht s hs)
    · exact Or.inr (hσ.map f)
  refine ⟨isRelLink_pushBeside hf hg hgf hint hξ hc hcN hdisj h0,
    isRelLink_pushBeside hf hg hgf hint hξ hc hcN hdisj hi, f ∘ φ, hφ.comp hf hgf.injective ho, ?_,
    ⟨_, _, _, _, hpar, ?_, hstrip _ hover, hstrip _ hunder⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp', rfl⟩
    exact hint _ (hball ⟨p, hp', rfl⟩)
  · rw [hset, hLp]
  · rw [image_comp, image_comp, hinter, e1]
  · rw [image_comp, image_comp, hinter, e2]
  · rw [image_comp, image_comp, hinter, e3]
  · rw [image_comp, hdiff, hdiff, e4]
  · rw [image_comp, hdiff, hdiff, e5]

/-- The union with a trivial knot has as its image beside fixed bands such a union. -/
theorem isRelTrivialUnion_pushBeside {L L' : Set W} (h : IsRelTrivialUnion o N ξ L L') :
    IsRelTrivialUnion o N' ξ' (f '' L ∪ bandSet c) (f '' L' ∪ bandSet c) := by
  obtain ⟨hL, hL', φ, hφ, hball, hdis, rfl⟩ := h
  refine ⟨isRelLink_pushBeside hf hg hgf hint hξ hc hcN hdisj hL,
    isRelLink_pushBeside hf hg hgf hint hξ hc hcN hdisj hL', f ∘ φ,
    hφ.comp hf hgf.injective ho, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp', rfl⟩
    exact hint _ (hball ⟨p, hp', rfl⟩)
  · rw [image_comp, disjoint_union_right]
    exact ⟨(disjoint_image_iff hgf.injective).2 hdis,
      hdisj.mono_left (image_mono (hball.trans interior_subset))⟩
  · rw [image_comp, image_union, union_right_comm]

/-- **The linear map of pushing beside fixed bands.** -/
theorem exists_linearMap_pushBeside (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ T : RelSkeinModule o N ξ R A →ₗ[R] RelSkeinModule o N' ξ' R A, ∀ L, IsRelLink I N ξ L →
      T (RelSkeinModule.mk o N ξ R A L) =
        RelSkeinModule.mk o N' ξ' R A (f '' L ∪ bandSet c) :=
  ⟨RelSkeinModule.lift (fun L => RelSkeinModule.mk o N' ξ' R A (f '' L ∪ bandSet c))
      (fun _ _ h => RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N' ξ' R A
        (relBandIsotopic_pushBeside hf hg hgf hint hξ hc hcN hdisj h))
      (fun _ _ _ h => RelSkeinModule.mk_eq_of_isRelSkeinTriple o N' ξ' R A
        (isRelSkeinTriple_pushBeside hf hg hgf hint hξ hc hcN hdisj ho h))
      (fun _ _ h => RelSkeinModule.mk_eq_of_isRelTrivialUnion o N' ξ' R A
        (isRelTrivialUnion_pushBeside hf hg hgf hint hξ hc hcN hdisj ho h)),
    fun _ hL => RelSkeinModule.lift_mk _ _ _ _ hL⟩

end

end FurtherTheory

end
