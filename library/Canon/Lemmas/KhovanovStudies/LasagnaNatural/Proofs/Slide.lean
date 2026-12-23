/-
Cobordisms act on the right factor beside every still link left of a plane.
-/
import Canon.Lemmas.FloerLinks.Ball.TrackInverse
import Canon.Lemmas.FloerLinks.MorseFlat.PlacedDrawing
import Canon.Lemmas.Lasagna.GlTwo.Split.Union
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.Product.Pictures
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Proofs.SplitTraced
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.Commutes

/-!
# Still links slid away

A still link left of a plane is slid far to the left along the axis.  The slide is traced by links
of regular projection that miss the shadow of whatever lies right of the plane, and it passes
cobordisms there up to isotopy.

* `KhovanovStudies.LasagnaNatural.movieMap_splitMul_still`: **beside every still link left of a
  plane.**
-/

open Set GlFoam FoamCat Knot FloerLinks Lasagna.GlTwo
open FurtherProofs.LasagnaAlgebra (shiftPlane shiftPlane_apply)
open FurtherProofs.SplitProduct (IsBeside IsStillUnion Commutes linkOf splitMul exists_isBeside
  movieMap_splitMul_traced)
open scoped Manifold ContDiff

noncomputable section

namespace KhovanovStudies.LasagnaNatural

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

/-- Movie maps of two stacks isotopic to one cobordism are equal. -/
theorem comp_eq_comp (hone : Ball.HasOneMovieMap N k) {A B B' D : DrawnLink}
    {C : LinkCobordism A.link B.link} {T : LinkCobordism B.link D.link}
    {C₁ : LinkCobordism A.link B'.link} {T₁ : LinkCobordism B'.link D.link}
    {T₀ : LinkCobordism A.link D.link} {q : KhR N k A.diagram →ₗ[k] KhR N k B.diagram}
    {g : KhR N k B.diagram →ₗ[k] KhR N k D.diagram}
    {t : KhR N k A.diagram →ₗ[k] KhR N k B'.diagram}
    {q' : KhR N k B'.diagram →ₗ[k] KhR N k D.diagram} (hq : IsMovieMap N k A B C q)
    (hg : IsMovieMap N k B D T g) (ht : IsMovieMap N k A B' C₁ t)
    (hq' : IsMovieMap N k B' D T₁ q') (i : T₀.IsotopicB (C.stack T))
    (i' : T₀.IsotopicB (C₁.stack T₁)) : g.comp q = q'.comp t :=
  (hone A D T₀).unique (.comp hq hg i) (.comp ht hq' i')

/-- A link left of a plane is slid left of another one, and the slide back keeps left of the plane
and is traced by links of regular projection. -/
theorem exists_slide (hone : Ball.HasOneMovieMap N k) (X : DrawnLink) {c : ℝ}
    (hX : ∀ x ∈ X.link.carrier, x 0 < c) (htX : ∀ u, (X.diagram.tail u).1 < 0) (b : ℝ) :
    ∃ (X₁ : DrawnLink) (J : LinkCobordism X₁.link X.link)
      (Ψ : ℝ → Link 𝓘(ℝ, R3) R3 X₁.numComponents)
      (j' : KhR N k X₁.diagram →ₗ[k] KhR N k X.diagram),
      (∀ z ∈ X₁.link.carrier, z 0 < b ∧ z 0 < c) ∧ (∀ u, (X₁.diagram.tail u).1 < 0) ∧
      (∀ p ∈ J.carrier, p.1 0 < c) ∧ IsTracedBy X₁ X J Ψ ∧
      Draws X₁.diagram (Ψ 0) X₁.chart ∧ (∀ t, ∀ z ∈ (Ψ t).carrier, z 0 < c) ∧
      (∀ t, ∃ P : Diagram.PlaneDiagram X₁.numComponents, P.IsProjectionOf (Ψ t)) ∧
      IsMovieMap N k X₁ X J j' ∧ Function.Surjective j' := by
  obtain ⟨r, hr⟩ := (X.link.isCompact_carrier.image (f := fun z : R3 => z 0) (by fun_prop)).bddAbove
  set e : R3 := EuclideanSpace.single 0 (-max 0 (r - b + 1))
  set Φ : ℝ → Link 𝓘(ℝ, R3) R3 X.numComponents := fun t => X.link.translate (ramp t • e)
  have hmem : ∀ {t : ℝ} {z : R3}, z ∈ (Φ t).carrier → ∃ w ∈ X.link.carrier,
      z 0 = w 0 - ramp t * max 0 (r - b + 1) := fun {t z} hz => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    exact ⟨_, mem_iUnion.2 ⟨i, s, rfl⟩, by simp [Φ, e, sub_eq_add_neg]⟩
  have hΦc : ∀ (t : ℝ), ∀ z ∈ (Φ t).carrier, z 0 < c := fun t z hz => by
    obtain ⟨w, hw, hzw⟩ := hmem hz
    have h₀ : 0 ≤ ramp t * max 0 (r - b + 1) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (le_max_left _ _)
    linarith [hX w hw]
  have hΦ1 : Φ 1 = X.link.translate e := by simp [Φ, ramp_one]
  have hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2 := fun i => by
    simp only [Φ, Link.translate_apply]
    exact ((X.link.contDiff i).comp contDiff_snd).add
      ((contDiff_ramp.comp contDiff_fst).smul contDiff_const)
  let J₀ : X.link.Isotopy (X.link.translate e) :=
    { toFun := Φ
      contMDiff' := fun i => Link.contMDiff_prod_iff_contDiff.2 (hΦ i)
      start' := ⟨1 / 3, by norm_num, fun t ht => Link.ext fun i s => by
        simp [Φ, ramp_of_le (show t ≤ 1 / 3 by linarith)]⟩
      finish' := ⟨1 / 3, by norm_num, fun t ht => by
        simp only [Φ, ramp_of_ge (show (2 : ℝ) / 3 ≤ t by linarith), ramp_one]⟩
      isReparametrization' := by rw [hΦ1]; exact Link.IsReparametrization.refl _ }
  let X₁ : DrawnLink :=
    ⟨(shiftPlane 0).diagram X.diagram, X.uncoloured,
      fun u u' hu => X.apart u u' ((shiftPlane 0).map.injective hu), X.numComponents,
      X.link.translate e, X.chart.trans (Homeomorph.addRight (planeProj e)),
      MorseFlat.draws_moved X.draws (shiftPlane 0) e
        ⟨PlaneIsotopy.refl, fun p => ((shiftPlane 0).map.eq_symm_apply).2 (by
          rw [shiftPlane_apply, zero_add]; rfl)⟩
        fun p => by rw [shiftPlane_apply, zero_add]; rfl⟩
  set J : LinkCobordism X.link X₁.link := J₀.track (K' := X₁.link) (Equiv.refl _) fun _ _ => rfl
  have hJ : J.IsTrackOf J₀ := ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩
  have hJc : ∀ p ∈ J.reverse.carrier, p.1 0 < c := fun p hp => hΦc (1 - p.2) p.1 hp
  have hX₁ : ∀ z ∈ X₁.link.carrier, z 0 < b ∧ z 0 < c := fun z hz => by
    rw [show X₁.link = Φ 1 from hΦ1.symm] at hz
    refine ⟨?_, hΦc 1 z hz⟩
    obtain ⟨w, hw, hzw⟩ := hmem hz
    rw [ramp_one, one_mul] at hzw
    linarith [hr (mem_image_of_mem (fun z : R3 => z 0) hw), le_max_right 0 (r - b + 1)]
  obtain ⟨j, hj⟩ := (hone X X₁ J).exists
  obtain ⟨j', hj'⟩ := (hone X₁ X J.reverse).exists
  have ej : j'.comp j = LinearMap.id := (hone X X _).unique
    (.comp hj hj' (Ball.isotopicB_stack_reverse hJ)) (isMovieMap_cylinder k X)
  refine ⟨X₁, J.reverse, fun t => Φ (1 - t), j', hX₁, fun u => ?_, hJc,
    ⟨fun i => ?_, fun _ _ _ => Iff.rfl⟩, ?_, fun t => hΦc (1 - t),
    fun t => Diagram.exists_isProjectionOf_translate X.draws.2.1 _, hj',
    fun x => ⟨j x, DFunLike.congr_fun ej x⟩⟩
  · show ((shiftPlane 0).map (X.diagram.tail u)).1 < 0
    rw [shiftPlane_apply, zero_add]
    exact htX u
  · exact (hΦ i).comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2))
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  · show Draws X₁.diagram (Φ (1 - 0)) X₁.chart
    rw [sub_zero, hΦ1]
    exact X₁.draws

/-- Sliding back beside a link right of the plane slides the left factor back. -/
theorem movieMap_splitMul_back (hone : Ball.HasOneMovieMap N k) {X X₁ B : DrawnLink} {c : ℝ}
    (hB : ∀ z ∈ B.link.carrier, c < z 0) {J : LinkCobordism X₁.link X.link}
    {Ψ : ℝ → Link 𝓘(ℝ, R3) R3 X₁.numComponents} (htr : IsTracedBy X₁ X J Ψ)
    (hΨ₀ : Draws X₁.diagram (Ψ 0) X₁.chart) (hΨc : ∀ t, ∀ z ∈ (Ψ t).carrier, z 0 < c)
    (hΨ : ∀ t, ∃ P : Diagram.PlaneDiagram X₁.numComponents, P.IsProjectionOf (Ψ t))
    {Z Z' : DrawnLink} (hZ : IsBeside X₁ B Z) (hZ' : IsBeside X B Z')
    {C : LinkCobordism Z.link Z'.link}
    (hC : IsUnionOf (L := linkOf X₁) (L' := linkOf X) (K := linkOf B) (K' := linkOf B)
      (U := linkOf Z) (U' := linkOf Z') C J (LinkCobordism.cylinder B.link))
    {j : KhR N k X₁.diagram →ₗ[k] KhR N k X.diagram}
    {q : KhR N k Z.diagram →ₗ[k] KhR N k Z'.diagram} (hj : IsMovieMap N k X₁ X J j)
    (hq : IsMovieMap N k Z Z' C q) (u : KhR N k X₁.diagram) (v : KhR N k B.diagram) :
    q (splitMul N k hZ.sideBySide u v) = splitMul N k hZ'.sideBySide (j u) v := by
  refine movieMap_splitMul_traced hone hZ hZ' (Φ := Ψ) (Ψ := fun _ => B.link) htr
    ⟨fun i => (B.link.contDiff i).comp contDiff_snd, fun _ _ _ => Iff.rfl⟩ hΨ₀ B.draws
    (fun t _ => hΨ t) (fun _ _ => B.draws.2.1) (fun t _ => disjoint_left.2 ?_) hC.1 hj
    (isMovieMap_cylinder k B) hq u v
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
  exact absurd (congrArg Prod.fst hzw) (ne_of_gt ((hΨc _ z hz).trans (hB w hw)))

set_option maxHeartbeats 800000 in
/-- **Beside every still link left of a plane** a cobordism acts on the right factor, if it does
beside far ones. -/
theorem movieMap_splitMul_still (hone : Ball.HasOneMovieMap N k) {X A A' : DrawnLink} {c : ℝ}
    (hX : ∀ x ∈ X.link.carrier, x 0 < c) {R : LinkCobordism A.link A'.link}
    (hR : ∀ p ∈ R.carrier, c < p.1 0) (hcomm : Commutes N k A A' R)
    {hd : ∀ i j s t, X.link i s ≠ A.link j t} {hd' : ∀ i j s t, X.link i s ≠ A'.link j t}
    {a : SameLink.Drawing (X.link.append A.link hd)}
    {a' : SameLink.Drawing (X.link.append A'.link hd')} (ha : IsBeside X A a.toDrawnLink)
    (ha' : IsBeside X A' a'.toDrawnLink) {T : LinkCobordism a.toDrawnLink.link a'.toDrawnLink.link}
    (hT : IsStillUnion X T R) {f : KhR N k A.diagram →ₗ[k] KhR N k A'.diagram}
    {g : KhR N k a.toDrawnLink.diagram →ₗ[k] KhR N k a'.toDrawnLink.diagram} (hf : IsMovieMap N k A A' R f)
    (hg : IsMovieMap N k a.toDrawnLink a'.toDrawnLink T g) (x : KhR N k X.diagram)
    (y : KhR N k A.diagram) :
    g (splitMul N k ha.sideBySide x y) = splitMul N k ha'.sideBySide x (f y) := by
  obtain ⟨hA, hA'⟩ := ends_subset (L := linkOf A) (L' := linkOf A') (P := fun z => c < z 0) hR
  obtain ⟨b, -, h⟩ := hcomm
  obtain ⟨X₁, J, Ψ, j', hX₁, htail, hJc, htr, hΨ₀, hΨc, hΨ, hj', hsurj⟩ :=
    exists_slide hone X hX ha.sideBySide.1 b
  have hs : IsSeparated (linkOf X₁) (linkOf A) := ⟨c, fun z hz => (hX₁ z hz).2, hA⟩
  have hs' : IsSeparated (linkOf X₁) (linkOf A') := ⟨c, fun z hz => (hX₁ z hz).2, hA'⟩
  obtain ⟨m, hm⟩ := exists_isBeside (X := X₁) (Y := A)
    ⟨c, .inl ⟨fun z hz => (hX₁ z hz).2, hA⟩⟩ hs.disjoint htail ha.sideBySide.2.1
  obtain ⟨m', hm'⟩ := exists_isBeside (X := X₁) (Y := A')
    ⟨c, .inl ⟨fun z hz => (hX₁ z hz).2, hA'⟩⟩ hs'.disjoint htail ha'.sideBySide.2.1
  obtain ⟨Tm, hTm⟩ : ∃ Tm : LinkCobordism m.toDrawnLink.link m'.toDrawnLink.link,
      IsUnionOf (L := linkOf X₁) (L' := linkOf X₁) (K := linkOf A) (K' := linkOf A')
        (U := linkOf m.toDrawnLink) (U' := linkOf m'.toDrawnLink) Tm
        (LinkCobordism.cylinder X₁.link) R :=
    exists_isUnionOf (L := linkOf X₁) (L' := linkOf X₁) (K := linkOf A) (K' := linkOf A')
      (LinkCobordism.cylinder X₁.link) R (fun p hp => (hX₁ _ hp).2) hR hs hs'
  obtain ⟨C, hC⟩ : ∃ C : LinkCobordism m.toDrawnLink.link a.toDrawnLink.link,
      IsUnionOf (L := linkOf X₁) (L' := linkOf X) (K := linkOf A) (K' := linkOf A)
        (U := linkOf m.toDrawnLink) (U' := linkOf a.toDrawnLink) C J
        (LinkCobordism.cylinder A.link) :=
    exists_isUnionOf (L := linkOf X₁) (L' := linkOf X) (K := linkOf A) (K' := linkOf A) J
      (LinkCobordism.cylinder A.link) hJc (fun p hp => hA _ hp) hs ⟨c, hX, hA⟩
  obtain ⟨C', hC'⟩ : ∃ C' : LinkCobordism m'.toDrawnLink.link a'.toDrawnLink.link,
      IsUnionOf (L := linkOf X₁) (L' := linkOf X) (K := linkOf A') (K' := linkOf A')
        (U := linkOf m'.toDrawnLink) (U' := linkOf a'.toDrawnLink) C' J
        (LinkCobordism.cylinder A'.link) :=
    exists_isUnionOf (L := linkOf X₁) (L' := linkOf X) (K := linkOf A') (K' := linkOf A') J
      (LinkCobordism.cylinder A'.link) hJc (fun p hp => hA' _ hp) hs' ⟨c, hX, hA'⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : LinkCobordism m.toDrawnLink.link a'.toDrawnLink.link,
      IsUnionOf (L := linkOf X₁) (L' := linkOf X) (K := linkOf A) (K' := linkOf A')
        (U := linkOf m.toDrawnLink) (U' := linkOf a'.toDrawnLink) T₀ J R :=
    exists_isUnionOf (L := linkOf X₁) (L' := linkOf X) (K := linkOf A) (K' := linkOf A') J R hJc hR hs ⟨c, hX, hA'⟩
  obtain ⟨q, hq⟩ := (hone m.toDrawnLink a.toDrawnLink C).exists
  obtain ⟨q', hq'⟩ := (hone m'.toDrawnLink a'.toDrawnLink C').exists
  obtain ⟨t, ht⟩ := (hone m.toDrawnLink m'.toDrawnLink Tm).exists
  have i₁ : T₀.IsotopicB (C.stack T) :=
    (isotopicB_union_interchange hJc hR hT₀).1 (h := ⟨c, hX, hA⟩) hC hT
  have i₂ : T₀.IsotopicB (Tm.stack C') :=
    (isotopicB_union_interchange hJc hR hT₀).2 (h := hs') hTm hC'
  have eq : g.comp q = q'.comp t := comp_eq_comp hone hq hg ht hq' i₁ i₂
  obtain ⟨x, rfl⟩ := hsurj x
  calc g (splitMul N k ha.sideBySide (j' x) y)
      = g (q (splitMul N k hm.sideBySide x y)) := by
        rw [movieMap_splitMul_back hone hA htr hΨ₀ hΨc hΨ hm ha hC hj' hq]
    _ = q' (t (splitMul N k hm.sideBySide x y)) := DFunLike.congr_fun eq _
    _ = q' (splitMul N k hm'.sideBySide x (f y)) := by
        rw [h X₁ m.toDrawnLink m'.toDrawnLink (fun z hz => (hX₁ z hz).1) hm hm' Tm hTm f t hf ht]
    _ = splitMul N k ha'.sideBySide (j' x) (f y) := by
        rw [movieMap_splitMul_back hone hA' htr hΨ₀ hΨc hΨ hm' ha' hC' hj' hq']

end KhovanovStudies.LasagnaNatural

end
