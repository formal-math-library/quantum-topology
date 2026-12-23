/-
The result of surgery on a framed link in the 3-sphere does not depend on the tube.
-/
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.DehnSurgery.ConjugateCorePair
import Canon.Lemmas.DehnSurgery.ConjugateTube
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Manifold3.DehnSurgeryUnique

/-!
# Uniqueness of the result of surgery

The relation `Kirby.IsSurgery L M o` asks for some tube of the link whose parallels have the
framings as their linking numbers with the components.  Two such tubes, made
orientation-preserving by a reflection of the discs, correspond on their solid tori under an
orientation-preserving diffeomorphism `Ξ` of the sphere
(`Knot.Tube.exists_diffeomorph_of_sphereLinkingNumber_eq`), along which gluing maps of
the Dehn surgery along the parallels of one tube are carried back to gluing maps of that of the
other (`Manifold3.IsDehnSurgeryVia.comp_ambient_homeomorph`).  By the uniqueness of Dehn fillings,
`Ξ` extends over the new solid tori: two results `(M, o)` and `(M', o')` of surgery on a framed
link are related by a homeomorphism `e` with `e ∘ g = g' ∘ Ξ` on the exterior of the link, where
`g` and `g'` are the orientation-preserving maps of the exterior into `M` and `M'` of the
definition (`Kirby.IsSurgery.exists_homeomorph_comp_eq`).  In particular any two results of
surgery on a framed link are homeomorphic (`Kirby.IsSurgery.nonempty_homeomorph`).
-/

open scoped Manifold ContDiff
open Set Metric

namespace Manifold3

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M' n}

/-- Gluing maps of a Dehn surgery are carried back along a homeomorphism of the ambient
manifolds: let `h` be a homeomorphism from `M` onto `M'` which carries the open tube and the
boundary tori of a tube `T` in `M` onto those of a tube `T'` in `M'`, and the surgery curves of
`T` for the coefficients `p i / q i` to those of `T'` for the coefficients `p' i / q' i`.  If `j'`
and `g'` are gluing maps of the surgery along `T'`, then `j' ∘ h` and `g'` are gluing maps of the
surgery along `T`. -/
theorem IsDehnSurgeryVia.comp_ambient_homeomorph {T : Knot.Tube L} {T' : Knot.Tube L'}
    {p q p' q' : Fin n → ℤ} {W : Type*} [TopologicalSpace W] {j' : T'.exterior → W}
    {g' : Fin n → closedBall (0 : ℂ) 1 × Circle → W} (hs : IsDehnSurgeryVia T' p' q' j' g')
    (h : M ≃ₜ M') (hopen : ∀ x, h x ∈ T'.openTube ↔ x ∈ T.openTube)
    (htorus : ∀ i x, h x ∈ T'.boundaryTorus i ↔ x ∈ T.boundaryTorus i)
    (hcurve : ∀ i u, tubeCurve T' i (p' i) (q' i) u = h (tubeCurve T i (p i) (q i) u)) :
    IsDehnSurgeryVia T p q
      (fun x : T.exterior => j' ⟨h x, fun hx => x.2 ((hopen x).1 hx)⟩) g' := by
  obtain ⟨c', hc', hG'⟩ := hs
  let e : T.exterior ≃ₜ T'.exterior := h.subtype fun x => not_congr (hopen x).symm
  have he : ∀ x, ((e x : T'.exterior) : M') = h x := fun _ => rfl
  have h1 := hG'.of_homeomorph e.symm
  refine ⟨fun i u => e.symm (c' i u), fun i u => h.injective ?_, ?_⟩
  · rw [← he, e.apply_symm_apply, hc', hcurve]
  · have hT : (fun i => e.symm '' (Subtype.val ⁻¹' T'.boundaryTorus i)) =
        fun i => (Subtype.val ⁻¹' T.boundaryTorus i : Set ↥T.exterior) := by
      funext i
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_preimage, ← htorus, ← he, e.apply_symm_apply]
        exact hx
      · intro hy
        exact ⟨e y, (htorus i y).2 hy, e.symm_apply_apply y⟩
    rw [hT] at h1
    exact h1

end Manifold3

namespace Kirby

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}

/-- **Uniqueness of the result of surgery, with the exterior.**  Let `(M, o)` and `(M', o')` be
results of surgery on the same framed link in the 3-sphere.  There are tubes `A` and `B` of the
link that preserve orientation, an orientation-preserving diffeomorphism `Ξ` of the sphere
carrying the solid tori of `A` onto those of `B`, as parametrized, maps `g` and `g'` of the sphere
into `M` and `M'` that are smooth and preserve orientation off the closed solid tori, and a
homeomorphism `e` of `M` onto `M'` with `e ∘ g = g' ∘ Ξ` off the open solid tori; the image under
`g` of the complement of the closed solid tori is open in `M`. -/
theorem IsSurgery.exists_homeomorph_comp_eq
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {o' : Manifold.Orientation I' M'} (h : IsSurgery L M o) (h' : IsSurgery L M' o') :
    ∃ (A B : Knot.Tube L.toLink)
      (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M') (e : M ≃ₜ M'),
      A.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      B.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
      (∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A i (t, w)) = B i (t, w)) ∧
      ContMDiffOn (𝓡 3) I ∞ g A.closedTubeᶜ ∧
      (∀ x, x ∉ A.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x) ∧
      ContMDiffOn (𝓡 3) I' ∞ g' B.closedTubeᶜ ∧
      (∀ x, x ∉ B.closedTube → (Manifold.sphereOrientation 3).PreservesAt o' g' x) ∧
      IsOpen (g '' A.closedTubeᶜ) ∧ ∀ x, x ∉ A.openTube → e (g x) = g' (Ξ x) := by
  obtain ⟨T, g, gs, hfr, hsm, hpr, hvia⟩ := h.exists_isDehnSurgeryVia
  obtain ⟨T', g', gs', hfr', hsm', hpr', hvia'⟩ := h'.exists_isDehnSurgeryVia
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨c', hc'⟩ := T'.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨Ξ, hΞo, hΞ⟩ := (T.conjOn c).exists_diffeomorph_of_sphereLinkingNumber_eq (T'.conjOn c')
    hc hc' fun i => by rw [Knot.Tube.corePair_conjOn, Knot.Tube.corePair_conjOn, hfr, hfr']
  have himage : ∀ (i : Fin n) (S : Set ℂ), S ⊆ closedBall 0 1 →
      (∀ w w' : ℂ, ‖w‖ = ‖w'‖ → w ∈ S → w' ∈ S) →
      ∀ x, Ξ x ∈ T' i '' (univ ×ˢ S) ↔ x ∈ T i '' (univ ×ˢ S) := by
    intro i S hS hS' x
    rw [← T.conjOn_image c i hS', ← T'.conjOn_image c' i hS']
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
      have hΞx : Ξ (T.conjOn c i (t, w)) = Ξ x := by
        rw [hΞ i t w (mem_closedBall_zero_iff.1 (hS hw)), hx]
      exact ⟨(t, w), ⟨mem_univ _, hw⟩, Ξ.injective hΞx⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(t, w), ⟨mem_univ _, hw⟩, (hΞ i t w (mem_closedBall_zero_iff.1 (hS hw))).symm⟩
  have hopen : ∀ x, Ξ x ∈ T'.openTube ↔ x ∈ T.openTube := fun x => by
    simp only [Knot.Tube.openTube, mem_iUnion]
    refine exists_congr fun i => himage i _ ball_subset_closedBall (fun w w' hw hw1 => ?_) x
    rw [mem_ball_zero_iff] at hw1 ⊢
    rwa [← hw]
  have htorus : ∀ i x, Ξ x ∈ T'.boundaryTorus i ↔ x ∈ T.boundaryTorus i := fun i x =>
    himage i _ sphere_subset_closedBall (fun w w' hw hw1 => by
        rw [mem_sphere_zero_iff_norm] at hw1 ⊢
        rwa [← hw]) x
  have hcurve : ∀ i u, Manifold3.tubeCurve T' i ((fun _ => 0 : Fin n → ℤ) i)
      ((fun _ => 1 : Fin n → ℤ) i) u =
      Ξ (Manifold3.tubeCurve T i ((fun _ => 0 : Fin n → ℤ) i) ((fun _ => 1 : Fin n → ℤ) i) u) := by
    intro i u
    simp only [Manifold3.tubeCurve, zpow_zero, Circle.coe_one]
    rw [← T.conjOn_apply_one c, ← T'.conjOn_apply_one c', hΞ _ _ _ (by simp)]
  obtain ⟨e, he, -⟩ := hvia.exists_homeomorph_image_union
    (hvia'.comp_ambient_homeomorph Ξ.toHomeomorph hopen htorus hcurve) ∅
  -- the image of the complement of the closed solid tori is the complement of the new ones
  have hU : IsOpen (g '' T.closedTubeᶜ) := by
    obtain ⟨-, -, hj, hγ, -, hcov, hint, -, -⟩ := hvia
    have himg : g '' T.closedTubeᶜ = (⋃ i, range (gs i))ᶜ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩ hy
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        have hxe : x ∈ T.exterior := fun hxo => hx (by
          rw [T.closedTube_eq]
          exact Or.inl hxo)
        have h1 : g x ∈ (fun z : T.exterior => g z) '' (Subtype.val ⁻¹' T.boundaryTorus i) := by
          rw [← hint i]
          exact ⟨⟨⟨x, hxe⟩, rfl⟩, hi⟩
        obtain ⟨z, hz, hzx⟩ := h1
        have hzx' : z = ⟨x, hxe⟩ := hj.injective hzx
        refine hx ?_
        rw [T.closedTube_eq]
        refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
        have hz' : (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus i := hz
        rwa [hzx'] at hz'
      · intro hy
        have hy0 : y ∈ range (fun z : T.exterior => g z) ∪ ⋃ i, range (gs i) :=
          hcov ▸ mem_univ y
        rcases hy0 with ⟨z, rfl⟩ | hy0
        · refine ⟨z, fun hz => ?_, rfl⟩
          rw [T.closedTube_eq] at hz
          rcases hz with hz | hz
          · exact z.2 hz
          · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
            refine hy (mem_iUnion.2 ⟨i, ?_⟩)
            have h1 : g z ∈ (fun z : T.exterior => g z) ''
                (Subtype.val ⁻¹' T.boundaryTorus i) := ⟨z, hi, rfl⟩
            rw [← hint i] at h1
            exact h1.2
        · exact absurd hy0 hy
    rw [himg]
    exact (isClosed_iUnion_of_finite fun i => (hγ i).isClosed_range).isOpen_compl
  refine ⟨T.conjOn c, T'.conjOn c', Ξ, g, g', e, hc, hc', hΞo, hΞ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [Knot.Tube.closedTube_conjOn]
  · rwa [Knot.Tube.closedTube_conjOn]
  · rwa [Knot.Tube.closedTube_conjOn]
  · rwa [Knot.Tube.closedTube_conjOn]
  · rwa [Knot.Tube.closedTube_conjOn]
  · intro x hx
    rw [Knot.Tube.openTube_conjOn] at hx
    exact he ⟨x, hx⟩

/-- **The result of surgery is unique up to homeomorphism.**  Two manifolds obtained by surgery
on the same framed link in the 3-sphere are homeomorphic, whatever the tubes, the attaching maps
and the identifications with the boundary of the trace. -/
theorem IsSurgery.nonempty_homeomorph
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {o' : Manifold.Orientation I' M'} (h : IsSurgery L M o) (h' : IsSurgery L M' o') :
    Nonempty (M ≃ₜ M') := by
  obtain ⟨-, -, -, -, -, e, -⟩ := h.exists_homeomorph_comp_eq h'
  exact ⟨e⟩

end Kirby
