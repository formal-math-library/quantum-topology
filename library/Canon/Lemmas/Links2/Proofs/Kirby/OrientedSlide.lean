/-
Handle slides of oriented framed links.
-/
import Canon.Bridge.Proofs.Kirby.HandleSlideOriented
import Canon.Bridge.Proofs.Kirby.OrientedSlideConverse
import Canon.Bridge.Proofs.Kirby.SphereDiffeo
import Canon.Bridge.Proofs.QuantumLie.IsotopicVia
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingSite
import Canon.Published2.KirbyMoves.OrientedHandleSlide
import Canon.WRT.LinkTrace

/-!
# Three notions of a handle slide of oriented framed links

Officially, `Published2.KirbyMoves.IsOrientedHandleSlide` is a relation of framed links of the
3-sphere whose framings are integers, up to isotopy.  The proofs have two such relations for framed
links of `ℝ³` whose framings are vector fields: `Canon.SpatialFramedLink.IsOrientedBandSlide`, where
the band is flat in a chart, and `Canon.SpatialFramedLink.IsOrientedSlideAt`, where it stands
vertically at a crossing.  Up to isotopy all three are the same, except that a slide at a crossing
always adds the two components with their directions, so that the other component may have to be
reversed before and after the slide.

## Main results

* `Published2.Links.KirbyMoves.isOrientedHandleSlide_iff`: slides along a band.
* `Published2.Links.KirbyMoves.isOrientedHandleSlide_of_isOrientedSlideAt`,
  `Published2.Links.KirbyMoves.isOrientedHandleSlide_iff_exists_isOrientedSlideAt`: slides at a
  crossing.
-/

open scoped Manifold ContDiff
open Canon Function Metric
open Published2.Links.SpatialFramedLink (sphereLink)

noncomputable section

namespace Published2.Links.KirbyMoves

open Published2.KirbyMoves

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-! ### Moving and renumbering the links of a slide -/

section Transport

variable {k l m n : ℕ} {e : Fin m ≃ Fin n} {i j : Fin m} {L : Knot.IntFramedLink (𝓡 3) S3 m}
  {L' : Knot.IntFramedLink (𝓡 3) S3 n}

private theorem isBandSum_mapDiffeo {b : ℝ × ℝ → S3} {K₁ K₂ K : Knot.Link (𝓡 3) S3 1}
    (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (h : Kirby.IsBandSum b K₁ K₂ K) :
    Kirby.IsBandSum (Φ ∘ b) (K₁.mapDiffeo Φ) (K₂.mapDiffeo Φ) (K.mapDiffeo Φ) := by
  have hi : Injective Φ := Φ.injective
  obtain ⟨⟨hb, hinj, hd, hb₁, hb₂⟩, hdis, hsub, h₁, h₂, hav⟩ := h
  refine ⟨⟨Φ.contMDiff.comp hb, hi.comp_injOn hinj, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [mfderiv_comp p (Φ.mdifferentiable (by simp) _) (hb.mdifferentiable (by simp) p)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) (b p)).injective.comp (hd p hp)
  · rw [Knot.Link.carrier_mapDiffeo, ← hb₁ p hp]
    exact hi.mem_set_image
  · rw [Knot.Link.carrier_mapDiffeo, ← hb₂ p hp]
    exact hi.mem_set_image
  all_goals
    simp only [Knot.Link.carrier_mapDiffeo, Set.image_comp, ← Set.image_union,
      ← Set.image_sdiff hi, Set.image_subset_image_iff hi, Set.disjoint_image_iff hi]
    assumption

private theorem codirected_mapDiffeo {K K₁ : Knot.Link (𝓡 3) S3 1} (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (h : Kirby.Codirected K K₁) : Kirby.Codirected (K.mapDiffeo Φ) (K₁.mapDiffeo Φ) := by
  intro s t hst
  obtain ⟨c, hc, he⟩ := h s t (Φ.injective hst)
  have key (J : Knot.Link (𝓡 3) S3 1) (u : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (J.mapDiffeo Φ 0) u (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) Φ (J 0 u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (J 0) u (1 : ℝ)) :=
    DFunLike.congr_fun (mfderiv_comp u (Φ.mdifferentiable (by simp) _)
      ((J.contMDiff 0).mdifferentiable (by simp) u)) (1 : ℝ)
  have hlin (x y : S3) (hxy : x = y) (v : EuclideanSpace ℝ (Fin 3)) :
      (mfderiv (𝓡 3) (𝓡 3) Φ x (c • v) : EuclideanSpace ℝ (Fin 3)) =
        c • (mfderiv (𝓡 3) (𝓡 3) Φ y v : EuclideanSpace ℝ (Fin 3)) := by
    subst hxy
    exact map_smul _ c v
  refine ⟨c, hc, ?_⟩
  rw [key, key, he]
  exact hlin _ _ (Φ.injective hst) _

/-- The link on which an oriented handle slide is performed may be moved by an isotopy. -/
theorem isOrientedHandleSlide_of_isotopicB_left {L₁ : Knot.IntFramedLink (𝓡 3) S3 m}
    (h' : L₁.toLink.IsotopicB L.toLink) (hf : L₁.framing = L.framing)
    (h : IsOrientedHandleSlide e i j L L') : IsOrientedHandleSlide e i j L₁ L' := by
  obtain ⟨N, ⟨hij, hkeep, ε, T, b, hT, hmiss, htube, hsum, hc₁, hc₂, hfr⟩, hdir, hiso, hN⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h'.symm.exists_diffeomorph_family_sphere
  obtain ⟨K₁, f₁⟩ := L₁
  obtain rfl : f₁ = L.framing := hf
  obtain rfl : L.toLink.mapDiffeo (ψ 1) = K₁ := Knot.Link.ext hψ1
  have hmap {l : ℕ} (J : Knot.Link (𝓡 3) S3 l) : (J.mapDiffeo (ψ 1)).IsotopicB J :=
    J.isotopicB_mapDiffeo_sphere (ψ 1)
      (Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1)
  refine ⟨⟨N.toLink.mapDiffeo (ψ 1), N.framing⟩, ⟨hij, fun k hk => ⟨?_, (hkeep k hk).2⟩, ε,
    T.mapDiffeo (ψ 1), ψ 1 ∘ b, ?_, ?_, ?_, isBandSum_mapDiffeo (ψ 1) hsum,
    codirected_mapDiffeo (ψ 1) hc₁, codirected_mapDiffeo (ψ 1) hc₂, ?_⟩,
    codirected_mapDiffeo (ψ 1) hdir, (hmap N.toLink).trans hiso, hN⟩
  · funext t
    exact congrArg (ψ 1) (congrFun (hkeep k hk).1 t)
  · exact ((hmap (T.corePair j)).sphereLinkingNumber_eq 0 1).trans hT
  · rintro p hp k hk ⟨t, ht⟩
    exact hmiss p hp k hk ⟨t, (ψ 1).injective ht⟩
  · rintro p hp ⟨q, hq, hqp⟩
    exact htube p hp ⟨q, hq, (ψ 1).injective hqp⟩
  · exact hfr.trans (by rw [← (hmap (L.toLink.reorient ε)).sphereLinkingNumber_eq]; rfl)

/-- The result of an oriented handle slide may be moved by an isotopy. -/
theorem isOrientedHandleSlide_of_isotopicB_right {L₁ : Knot.IntFramedLink (𝓡 3) S3 n}
    (h : IsOrientedHandleSlide e i j L L') (h' : L'.toLink.IsotopicB L₁.toLink)
    (hf : L'.framing = L₁.framing) : IsOrientedHandleSlide e i j L L₁ := by
  obtain ⟨N, hN, hdir, hiso, hfr⟩ := h
  exact ⟨N, hN, hdir, hiso.trans h', hfr.trans hf⟩

/-- The components of the two links of an oriented handle slide may be renumbered. -/
theorem isOrientedHandleSlide_sublink (h : IsOrientedHandleSlide e i j L L') (c : Fin k ≃ Fin m)
    (d : Fin l ≃ Fin n) : IsOrientedHandleSlide (c.trans (e.trans d.symm)) (c.symm i) (c.symm j)
      ⟨L.toLink.sublink c.toEmbedding, L.framing ∘ c⟩
      ⟨L'.toLink.sublink d.toEmbedding, L'.framing ∘ d⟩ := by
  obtain ⟨N, ⟨hij, hkeep, ε, T, b, hT, hmiss, htube, hsum, hc₁, hc₂, hfr⟩, hdir, hiso, hN⟩ := h
  have hi := c.apply_symm_apply i
  have hj := c.apply_symm_apply j
  have hd (x : Fin k) : d ((c.trans (e.trans d.symm)) x) = e (c x) := d.apply_symm_apply _
  let T' : Knot.Tube ((L.toLink.sublink c.toEmbedding).reorient (ε ∘ c)) := T.sublink c.toEmbedding
  have h₁ : ((L.toLink.sublink c.toEmbedding).reorient (ε ∘ c)).component (c.symm i) =
      (L.toLink.reorient ε).component i :=
    Knot.Link.ext fun _ t => congrArg (fun i => (L.toLink.reorient ε) i t) hi
  have h₂ : T'.parallel (c.symm j) = T.parallel j :=
    Knot.Link.ext fun _ t => congrArg (fun j => T j (t, 1)) hj
  have h₃ : (N.toLink.sublink d.toEmbedding).component ((c.trans (e.trans d.symm)) (c.symm i)) =
      N.toLink.component (e i) :=
    Knot.Link.ext fun _ t => congrArg (fun i => N.toLink i t) ((hd _).trans (congrArg e hi))
  have h₄ : (L.toLink.sublink c.toEmbedding).component (c.symm i) = L.toLink.component i :=
    Knot.Link.ext fun _ t => congrArg (fun i => L.toLink i t) hi
  have h₅ : T'.corePair (c.symm j) = T.corePair j :=
    Knot.Link.ext fun a t => congrArg (fun j => T j (t, ((a : ℕ) : ℂ))) hj
  refine ⟨⟨N.toLink.sublink d.toEmbedding, N.framing ∘ d⟩, ⟨c.symm.injective.ne hij,
    fun x hx => ?_, ε ∘ c, T', b, ?_, fun p hp x hx => hmiss p hp (c x) ?_, fun p hp => ?_, ?_, ?_,
    ?_, ?_⟩, ?_, hiso.sublink _, congrArg (· ∘ d) hN⟩
  · obtain ⟨h, hf⟩ := hkeep (c x) fun h => hx (c.eq_symm_apply.2 h)
    exact ⟨(congrArg N.toLink.toFun (hd x)).trans h, (congrArg N.framing (hd x)).trans hf⟩
  · rw [h₅]
    exact hT.trans (congrArg L.framing hj.symm)
  · exact fun h => hx (c.eq_symm_apply.2 h)
  · have := htube p hp
    rw [← hj] at this
    exact this
  · rw [h₁, h₂, h₃]
    exact hsum
  · rw [h₁, h₃]
    exact hc₁
  · rw [h₂, h₃]
    exact hc₂
  · have h := (L.toLink.reorient ε).sphereLinkingNumber_sublink c.toEmbedding (c.symm i) (c.symm j)
    refine (congrArg N.framing ((hd _).trans (congrArg e hi))).trans (hfr.trans ?_)
    rw [show c.toEmbedding (c.symm i) = i from hi, show c.toEmbedding (c.symm j) = j from hj] at h
    rw [← h]
    exact congrArg₂ (fun i j => L.framing i + L.framing j + 2 * _) hi.symm hj.symm
  · rw [h₃, h₄]
    exact hdir

/-- An oriented handle slide stays one when components are reversed before and after it. -/
theorem isOrientedHandleSlide_reorient (h : IsOrientedHandleSlide e i j L L') (r : Fin m → Bool) :
    IsOrientedHandleSlide e i j ⟨L.toLink.reorient r, L.framing⟩
      ⟨L'.toLink.reorient (r ∘ e.symm), L'.framing⟩ := by
  obtain ⟨N, hN, hdir, hiso, hf⟩ := h
  exact ⟨_, hN.reorient r, hdir.component_reorient (congrArg r (e.symm_apply_apply i)),
    hiso.reorient _, hf⟩

end Transport

/-! ### Slides along a band -/

variable {A B : SpatialFramedLink} {e : Fin A.numComponents ≃ Fin B.numComponents}
  {i j : Fin A.numComponents}

/-- Framed links of the proofs are isotopic with their numbers and directions exactly when the
official framed links of the 3-sphere are. -/
theorem isIsotopicVia_iff {c : Fin A.numComponents ≃ Fin B.numComponents} :
    A.IsIsotopicVia B c ↔
      (sphereLink A).toLink.IsotopicB ((sphereLink B).toLink.sublink c.toEmbedding) ∧
        ∀ k, A.framingNumber k = B.framingNumber (c k) := by
  constructor
  · intro h
    exact ⟨Kirby.isotopicB_toSphere_of_isIsotopicVia
      (K := Knot.Link.ofPeriodOne A.toLink (Equiv.refl _)) (a := Equiv.refl _) (fun l t =>
        congrArg (A.curve l) (inv_mul_cancel_left₀ Real.two_pi_pos.ne' t).symm) h,
      fun k => (h.framingNumber_eq k).symm⟩
  · rintro ⟨h, hf⟩
    exact Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink (a := Equiv.refl _) (b := c) h hf

/-- Oriented handle slides of isotopic framed links. -/
private theorem isOrientedHandleSlide_of_isIsotopicVia {A' B' : SpatialFramedLink}
    {a : Fin A.numComponents ≃ Fin A'.numComponents}
    {b : Fin B.numComponents ≃ Fin B'.numComponents}
    (hA : A.IsIsotopicVia A' a) (hB : B.IsIsotopicVia B' b)
    (h : IsOrientedHandleSlide ((a.symm.trans e).trans b) (a i) (a j) (sphereLink A')
      (sphereLink B')) : IsOrientedHandleSlide e i j (sphereLink A) (sphereLink B) := by
  have h' := isOrientedHandleSlide_sublink h a b
  rw [a.symm_apply_apply, a.symm_apply_apply,
    show a.trans (((a.symm.trans e).trans b).trans b.symm) = e from
      Equiv.ext fun k => by simp] at h'
  obtain ⟨hA, hfA⟩ := isIsotopicVia_iff.1 hA
  obtain ⟨hB, hfB⟩ := isIsotopicVia_iff.1 hB
  exact isOrientedHandleSlide_of_isotopicB_right
    (isOrientedHandleSlide_of_isotopicB_left hA (funext hfA :
      (sphereLink A).framing = (sphereLink A').framing ∘ a) h') hB.symm
    (funext fun k => (hfB k).symm)

/-- **A slide along a band is an oriented handle slide** of the framed links of the 3-sphere. -/
theorem isOrientedHandleSlide_of_isOrientedBandSlide (h : A.IsOrientedBandSlide B e i j) :
    IsOrientedHandleSlide e i j (sphereLink A) (sphereLink B) := by
  obtain ⟨m, a, L, L', hs, hc, hA, hfA, hB, hfB⟩ := h.exists_isHandleSlideAt
  have h' := isOrientedHandleSlide_sublink (L' := L')
    ⟨L', hs, hc, Knot.Link.IsotopicB.refl _, rfl⟩ a.symm (e.symm.trans a.symm)
  rw [a.symm.symm_apply_apply, a.symm.symm_apply_apply,
    show a.symm.trans ((Equiv.refl (Fin m)).trans (e.symm.trans a.symm).symm) = e from
      Equiv.ext fun k => by simp] at h'
  refine isOrientedHandleSlide_of_isotopicB_right (isOrientedHandleSlide_of_isotopicB_left ?_ ?_ h')
    ?_ ?_
  · refine .trans (.of_eq (Knot.Link.ext fun k t => ?_)) (hA.sublink a.symm.toEmbedding)
    exact congrArg (fun k => (sphereLink A).toLink k t) (a.apply_symm_apply k).symm
  · exact funext fun k => (congrArg A.framingNumber (a.apply_symm_apply k).symm).trans (hfA _)
  · refine (hB.sublink (e.symm.trans a.symm).toEmbedding).symm.trans
      (.of_eq (Knot.Link.ext fun k t => ?_))
    refine congrArg (fun k => (sphereLink B).toLink k t) ?_
    simp
  · refine funext fun k => (hfB _).symm.trans (congrArg B.framingNumber ?_)
    simp

/-- **The oriented handle slides are the slides along a band**, up to isotopy: the official
`Published2.KirbyMoves.IsOrientedHandleSlide` holds for two framed links of the proofs exactly when
they are isotopic, with the numbers and the directions of their components, to framed links one of
which arises from the other by a slide along a band. -/
theorem isOrientedHandleSlide_iff :
    IsOrientedHandleSlide e i j (sphereLink A) (sphereLink B) ↔
      ∃ (A' B' : SpatialFramedLink) (a : Fin A.numComponents ≃ Fin A'.numComponents)
        (b : Fin B.numComponents ≃ Fin B'.numComponents), A.IsIsotopicVia A' a ∧
        A'.IsOrientedBandSlide B' ((a.symm.trans e).trans b) (a i) (a j) ∧
        B.IsIsotopicVia B' b := by
  constructor
  · rintro ⟨N, hs, hc, hN, hf⟩
    obtain ⟨δ, A', B', a, b, hδ, hA, hfA, hB, hfB, h⟩ := hs.exists_isOrientedBandSlide
    obtain rfl := hδ hc
    refine ⟨A', B', a, b, isIsotopicVia_iff.2 ⟨?_, hfA⟩, h,
      isIsotopicVia_iff.2 ⟨hN.symm.trans hB, fun k => (congrFun hf k).symm.trans (hfB k)⟩⟩
    rw [update_eq_self] at hA
    exact hA
  · rintro ⟨A', B', a, b, hA, h, hB⟩
    exact isOrientedHandleSlide_of_isIsotopicVia hA hB
      (isOrientedHandleSlide_of_isOrientedBandSlide h)

/-! ### Slides at a crossing -/

/-- **A slide at a crossing is an oriented handle slide** of the framed links of the 3-sphere. -/
theorem isOrientedHandleSlide_of_isOrientedSlideAt {p : ℝ × ℝ} (h : A.IsOrientedSlideAt i j p B e) :
    IsOrientedHandleSlide e i j (sphereLink A) (sphereLink B) := by
  obtain ⟨ε, hε⟩ := h.exists
  obtain ⟨κ, B', e', hb, hk, hB⟩ := hε.exists
  refine isOrientedHandleSlide_iff.2 ⟨A, B', Equiv.refl _, _,
    SpatialFramedLink.isIsotopicVia_refl A, ⟨ε, BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ, ?_⟩, hB⟩
  have he : ((Equiv.refl _).symm.trans e).trans (e.symm.trans e') = e' := Equiv.ext fun k => by simp
  rw [he]
  exact ⟨hb, hk⟩

/-- **The oriented handle slides are the slides at a crossing**, up to isotopy and the directions of
the components: the official `Published2.KirbyMoves.IsOrientedHandleSlide` holds for two framed
links of the proofs exactly when, after some components are reversed in both of them, the second
arises by a slide at a crossing of a link isotopic to the first. -/
theorem isOrientedHandleSlide_iff_exists_isOrientedSlideAt :
    IsOrientedHandleSlide e i j (sphereLink A) (sphereLink B) ↔
      ∃ (r : Fin A.numComponents → Bool) (A' : SpatialFramedLink)
        (a : Fin A.numComponents ≃ Fin A'.numComponents) (ρ : ℝ),
        (A.reverseComponents r).IsIsotopicVia A' a ∧
        Nonempty (A'.CrossingSite (a i) (a j) 0 ρ) ∧
        A'.IsOrientedSlideAt (a i) (a j) 0 (B.reverseComponents (r ∘ e.symm)) (a.symm.trans e) := by
  constructor
  · intro h
    obtain ⟨A₁, B₁, a₁, b₁, hA, ⟨ε, φ, hb, hk⟩, hB⟩ := isOrientedHandleSlide_iff.1 h
    obtain ⟨r, r', A₂, a₂, ρ, hA₂, hs, h', hr, hr'⟩ := hb.exists_isOrientedSlideAt
    have hrr : (r ∘ a₁) ∘ e.symm = r' ∘ b₁ := funext fun k => by
      have : ∀ k, r' (((a₁.symm.trans e).trans b₁) k) = r k := fun k => by
        by_cases hki : k = a₁ i
        · exact hki ▸ hr' hk
        · exact hr k hki
      simpa using (this (a₁ (e.symm k))).symm
    refine ⟨r ∘ a₁, A₂, a₁.trans a₂, ρ, (hA.reverseComponents r).trans hA₂, hs, ?_⟩
    rw [hrr]
    filter_upwards [h'] with ε h'
    filter_upwards [h'] with κ h'
    obtain ⟨B', e', hb', hk', hB'⟩ := h'
    refine ⟨B', e', hb', hk', ?_⟩
    convert! (hB.reverseComponents r').trans hB' using 1
    exact Equiv.ext fun k =>
      congrArg (fun k => e' (a₂ (a₁ (e.symm k)))) (b₁.symm_apply_apply k).symm
  · rintro ⟨r, A', a, ρ, hA, -, h⟩
    have hrev (F : SpatialFramedLink) (r : Fin F.numComponents → Bool) :
        (⟨(sphereLink (F.reverseComponents r)).toLink.reorient r,
          (sphereLink (F.reverseComponents r)).framing⟩ : Knot.IntFramedLink _ _ _) =
          sphereLink F := by
      refine congrArg₂ Knot.IntFramedLink.mk (Knot.Link.ext fun k t => congrArg Knot.stereoInv ?_)
        (funext (F.framingNumber_reverseComponents r))
      refine (congrFun (F.reverseComponents_eq_comp r k).1 _).trans (congrArg (F.curve k) ?_)
      cases r k <;> simp [Knot.Link.flip]
    have h' := isOrientedHandleSlide_reorient (m := A.numComponents) (n := B.numComponents)
      (isOrientedHandleSlide_of_isIsotopicVia (A := A.reverseComponents r)
        (B := B.reverseComponents (r ∘ e.symm)) (e := e) hA (SpatialFramedLink.isIsotopicVia_refl _)
        (isOrientedHandleSlide_of_isOrientedSlideAt h)) r
    exact hrev A r ▸ hrev B (r ∘ e.symm) ▸ h'

end Published2.Links.KirbyMoves
