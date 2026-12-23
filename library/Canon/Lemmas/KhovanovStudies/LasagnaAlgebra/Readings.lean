/-
Classes at drawn links read in any homology of the sphere over the mirrored theory.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.Lasagna.GlTwo.Ball.Straighten
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.DrawnClasses

/-!
# Readings at drawn links

A class on a vertically framed drawn link in a homology of the sphere over the mirrored theory is
read in the homology of the diagram.  The readings turn transports of isotopies and values of
shells into the maps of movies.  This is shown for an arbitrary homology of the sphere and only
applied to the one of chosen views, whose charts are long to unfold.

## Main definitions and results

* `KhovanovStudies.LasagnaAlgebra.readAt`: the reading.
* `KhovanovStudies.LasagnaAlgebra.isFoamKhRAlgebra_of_readAt`: the foam algebra, up to its two
  clauses on split diagrams.
-/

open FoamCat Knot Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball
open FurtherProofs.LasagnaAlgebra
open scoped Manifold ContDiff
open Metric

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [Field k]
  (hM : Ball.HasLinkMaps N k) (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))
  (hO : Ball.HasOneMovieMap N k) (hD : Ball.HasMovieDegree N k)

/-- The class of a vertically framed drawn link in a homology of the sphere over the mirrored
theory, read in the homology of the diagram. -/
def readAt (B : SphereTheory (mirrorTheory hM hN hblind hturn)) (X : DrawnLink) {K : SphereLink}
    (hK : IsVerticalLink K X.link) (h : ℤ) : B.space (mirrorRound K) h →ₗ[k] KhR N k X.diagram :=
  (LinkKhR.eval (drawnPicture X)).comp ((classMap hM hN hblind hturn
    ⟨X.numComponents, X.link.mirror⟩ h).comp
      ((B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ (isImage_drawn hK)
        h).trans (B.chart ⟨X.numComponents, X.link.mirror⟩ h)).toLinearMap)

/-- The reading, pointwise. -/
theorem readAt_apply (B : SphereTheory (mirrorTheory hM hN hblind hturn)) (X : DrawnLink)
    {K : SphereLink} (hK : IsVerticalLink K X.link) (h : ℤ) (z : B.space (mirrorRound K) h) :
    readAt hM hN hblind hturn B X hK h z =
      LinkKhR.eval (drawnPicture X) (classMap hM hN hblind hturn
        ⟨X.numComponents, X.link.mirror⟩ h (B.chart
          ⟨X.numComponents, X.link.mirror⟩ h (B.transport _
            (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ (isImage_drawn hK) h z))) :=
  rfl

/-- In chosen views the reading is `drawnRead`. -/
theorem drawnRead_eq_readAt (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link)
    (h : ℤ) : drawnRead hM hN hblind hturn X hK h =
      readAt hM hN hblind hturn (Grading.sphereTheory _) X hK h := by
  unfold drawnRead
  generalize Grading.sphereTheory (mirrorTheory hM hN hblind hturn) = B
  as_aux_lemma => exact rfl

/-- The identification in a bidegree is given by the reading. -/
theorem coe_drawnEquiv_readAt (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link)
    (p : ℤ × ℤ) (x : (mirrorGrading hM hN hblind hturn).bidegreePart K p)
    (z : (Grading.sphereTheory (mirrorTheory hM hN hblind hturn)).space (mirrorRound K) p.1)
    (hz : HEq x.1 z) :
    (drawnEquiv hM hN hblind hturn hO hD X hK p x : KhR N k X.diagram) =
      readAt hM hN hblind hturn (Grading.sphereTheory _) X hK p.1 z := by
  rw [coe_drawnEquiv, drawnRead_eq_readAt]
  exact congrArg _ (eq_of_heq hz)

/-- Transports of isotopies are read as the maps of movies of their tracks. -/
theorem readAt_transport (B : SphereTheory (mirrorTheory hM hN hblind hturn)) {X Y : DrawnLink}
    {K K' : SphereLink} (hK : IsVerticalLink K X.link)
    (hK' : IsVerticalLink K' Y.link) (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hgK : K.IsMappedTo g K') (G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ x, G 0 x = x) (h1 : ∀ x, G 1 x = g x) (S : LinkCobordism X.link Y.link)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ stereoInv x ∈ G t '' K.carrier)
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (hf : IsMovieMap N k X Y S f) (h : ℤ)
    (z : B.space (mirrorRound K) h) :
    readAt hM hN hblind hturn B Y hK' h (B.transport (mirrorConj g) (preserves_mirrorConj hg) _ _
        (isImage_mirrorRound hgK) h z) = f (readAt hM hN hblind hturn B X hK h z) := by
  rw [readAt_apply, readAt_apply]
  obtain rfl : g = G 1 := Diffeomorph.ext fun x => (h1 x).symm
  have hr : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) S3 ∞) := Manifold.Orientation.preserves_diffeomorph_refl _
  have ha := isImage_drawn hK
  have hb := isImage_drawn hK'
  have hcm : RoundLink.IsImage (mirrorConj (G 1))
      (SpaceLink.inSphere ⟨X.numComponents, X.link.mirror⟩)
      (SpaceLink.inSphere ⟨Y.numComponents, Y.link.mirror⟩) :=
    (ha.symm.comp (isImage_mirrorRound hgK)).comp hb
  have hmir : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × S3 => mirrorConj (G q.1) q.2) :=
    mirrorSphere.contMDiff.comp
      (hG.comp (contMDiff_fst.prodMk (mirrorSphere.contMDiff.comp contMDiff_snd)))
  have hlev : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ (mirrorCobordism S).carrier ↔
      stereoInv x ∈ mirrorConj (G t) '' (stereoInv '' X.link.mirror.carrier) := by
    intro t ht x
    rw [mem_mirrorCobordism, hS t ht, carrier_of_isVerticalLink hK, carrier_mirror]
    simp only [Set.image_image, Set.mem_image, mirrorConj_apply]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [mirrorSphere_stereoInv, mirrorMap_mirrorMap, ← mirrorSphere_stereoInv]
    constructor
    · intro e
      rw [e, mirrorSphere_mirrorSphere]
    · intro e
      rw [← e, mirrorSphere_mirrorSphere]
  have key := B.transport_track' (fun t => mirrorConj (G t)) hmir
    (fun x => by rw [mirrorConj_apply, h0, mirrorSphere_mirrorSphere]) (preserves_mirrorConj hg)
    ⟨X.numComponents, X.link.mirror⟩ ⟨Y.numComponents, Y.link.mirror⟩ hcm (mirrorCobordism S)
    hlev h (B.transport _ hr _ _ ha h z)
  have hdm : ∀ u : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, MDifferentiable (𝓡 3) (𝓡 3) u := fun u =>
    u.contMDiff.mdifferentiable (by simp)
  have hd : B.transport _ hr _ _ hb h
      (B.transport (mirrorConj (G 1)) (preserves_mirrorConj hg) _ _ (isImage_mirrorRound hgK) h z) =
      B.transport (mirrorConj (G 1)) (preserves_mirrorConj hg) _ _ hcm h
        (B.transport _ hr _ _ ha h z) := by
    have hp : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
        ((mirrorConj (G 1)).trans (Diffeomorph.refl (𝓡 3) S3 ∞)) :=
      hr.comp (preserves_mirrorConj hg) (hdm (Diffeomorph.refl (𝓡 3) S3 ∞))
        (hdm (mirrorConj (G 1)))
    rw [← B.transport_trans' _ _ _ _ hp _ _ _ _ _ ((isImage_mirrorRound hgK).comp hb),
      ← B.transport_trans' _ _ _ _ (show (Manifold.sphereOrientation 3).Preserves
        (Manifold.sphereOrientation 3) ((Diffeomorph.refl (𝓡 3) S3 ∞).trans (mirrorConj (G 1)))
          from
          (preserves_mirrorConj hg).comp hr (hdm (mirrorConj (G 1)))
            (hdm (Diffeomorph.refl (𝓡 3) S3 ∞))) _ _ _ _ _ (ha.comp hcm)]
    exact B.transport_congr (fun _ => rfl) h z
  rw [hd, key]
  exact drawnRead_map hM hN hblind hturn S hf h _

/-- Shells are read as the maps of movies of their cobordisms. -/
theorem readAt_shell (B : SphereTheory (mirrorTheory hM hN hblind hturn))
    (Bp : LasagnaMachine.BallProduct (mirrorTheory hM hN hblind hturn)) {X Y : DrawnLink}
    {K K' : SphereLink} (hK : IsVerticalLink K X.link) (hK' : IsVerticalLink K' Y.link)
    (S : LinkCobordism X.link Y.link) {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    (E : Lasagna.Diagram (fun _ : Unit => K) K') (hE : IsOrientedShellOver E S)
    (hf : IsMovieMap N k X Y S f) {a m : ℤ} (e : ∑ _u : Unit, a = m)
    (x : B.space (mirrorRound K) a) :
    readAt hM hN hblind hturn B Y hK' m (LasagnaMachine.standardValue E B Bp e fun _ => x) =
      f (readAt hM hN hblind hturn B X hK a x) := by
  rw [readAt_apply, readAt_apply]
  obtain rfl : a = m := (Fintype.sum_unique fun _ : Unit => a).symm.trans e
  rw [standardValue_orientedShell B Bp hK hK' hE (isImage_drawn hK) (isImage_drawn hK')]
  exact drawnRead_map hM hN hblind hturn S hf _ _

variable {Bp : LasagnaMachine.BallProduct (mirrorTheory hM hN hblind hturn)}
  (hBp : (mirrorGrading hM hN hblind hturn).AddsDegrees Bp)

section Assembly

variable {T : SpaceTheory k} (Γ : Grading T ((N : ℤ) - 1)) {B₀ : LasagnaMachine.BallProduct T}
  (hB₀ : Γ.AddsDegrees B₀)
  (hrad : ∀ {K : SphereLink} (D : Lasagna.Diagram (fun _ : Unit => K) K), D.IsRadial →
    ∀ (h : ℤ) (x : (Grading.sphereTheory T).space (mirrorRound K) h),
      LasagnaMachine.standardValue D (Grading.sphereTheory T) B₀
        (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) = x)

/-- An algebra whose identifications are given by readings of classes is the foam algebra, once
the readings turn transports and shells into maps of movies. -/
theorem isFoamKhRAlgebra_of_reading
    (S₀ : SphereTheory T) (hS₀ : S₀ = Grading.sphereTheory T)
    (r : ∀ (S : SphereTheory T) (X : DrawnLink) {K : SphereLink}, IsVerticalLink K X.link →
      ∀ h : ℤ, S.space (mirrorRound K) h →ₗ[k] KhR N k X.diagram)
    (d : ∀ (X : DrawnLink) {K : SphereLink}, IsVerticalLink K X.link → ∀ p : ℤ × ℤ,
      Γ.bidegreePart K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p))
    (hd : ∀ (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link) (p : ℤ × ℤ)
      (x : Γ.bidegreePart K p) (z : S₀.space (mirrorRound K) p.1), HEq x.1 z →
      (d X hK p x : KhR N k X.diagram) = r S₀ X hK p.1 z)
    (hnat : ∀ {X Y : DrawnLink} {K K' : SphereLink} (hK : IsVerticalLink K X.link)
      (hK' : IsVerticalLink K' Y.link) (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
      (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
      (hgK : K.IsMappedTo g K') (G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × S3 => G q.1 q.2) →
      (∀ x, G 0 x = x) → (∀ x, G 1 x = g x) → ∀ (S : LinkCobordism X.link Y.link),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ stereoInv x ∈ G t '' K.carrier) →
      ∀ {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}, IsMovieMap N k X Y S f →
      ∀ (h : ℤ) (z : S₀.space (mirrorRound K) h),
        r S₀ Y hK' h (S₀.transport (mirrorConj g) (preserves_mirrorConj hg)
          _ _ (isImage_mirrorRound hgK) h z) = f (r S₀ X hK h z))
    (hshell : ∀ {X Y : DrawnLink} {K K' : SphereLink} (hK : IsVerticalLink K X.link)
      (hK' : IsVerticalLink K' Y.link) (S : LinkCobordism X.link Y.link)
      {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
      (E : Lasagna.Diagram (fun _ : Unit => K) K'), IsOrientedShellOver E S →
      IsMovieMap N k X Y S f → ∀ {a m : ℤ} (e : ∑ _u : Unit, a = m)
        (x : S₀.space (mirrorRound K) a),
        r S₀ Y hK' m (LasagnaMachine.standardValue E S₀ B₀ e fun _ => x) = f (r S₀ X hK a x))
    (hside : ∀ (X Y Z : DrawnLink) (L : Bool → SphereLink) (U : SphereLink)
      (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
      (hZ : IsVerticalLink U Z.link) (E : Lasagna.Diagram L U),
      IsSplitUnion X Y Z → IsStraightSplit E →
      ∀ {a : Bool → ℤ} {m : ℤ} (e : ∑ b, a b = m) (v : ∀ b, S₀.space (mirrorRound (L b)) (a b))
        (z : KhR N k Z.diagram),
        IsSplitProduct N k (r S₀ X hX _ (v false)) (r S₀ Y hY _ (v true)) z →
          r S₀ Z hZ m (LasagnaMachine.standardValue E S₀ B₀ e v) = z) :
    IsFoamKhRAlgebra (Γ.toTheory hB₀ hrad) := by
  subst hS₀
  refine ⟨fun X K hK p => d X hK p, ?_, ?_, ?_⟩
  · intro X Y K K' hK hK' g hg hgK G hG h0 h1 S f hS hf p x
    exact (hd Y hK' p _ _ HEq.rfl).trans ((hnat hK hK' g hg hgK G hG h0 h1 S hS hf p.1 _).trans
      (congrArg f (hd X hK p x _ HEq.rfl)).symm)
  · intro X Y Z L U hX hY hZ E hu hE p v z hz
    have hX' := hd X hX (p false) (v false) _ HEq.rfl
    have hY' := hd Y hY (p true) (v true) _ HEq.rfl
    exact (hd Z hZ _ _ _ HEq.rfl).trans (hside X Y Z L U hX hY hZ E hu hE
      (Grading.sum_fst E p) (fun b => (v b).1) z (hX' ▸ hY' ▸ hz))
  · intro X Y K K' hK hK' S f E hE hf p x
    exact (hd Y hK' _ _ _ HEq.rfl).trans ((hshell hK hK' S E hE hf
      (Grading.sum_fst E fun _ => p) _).trans (congrArg f (hd X hK p x _ HEq.rfl)).symm)

end Assembly

include hO hD in
/-- **The foam algebra, up to its clause on split diagrams.** -/
theorem isFoamKhRAlgebra_of_readAt
    (hside : ∀ (X Y Z : DrawnLink) (L : Bool → SphereLink) (T : SphereLink)
      (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
      (hZ : IsVerticalLink T Z.link) (E : Lasagna.Diagram L T),
      IsSplitUnion X Y Z → IsStraightSplit E →
      ∀ {a : Bool → ℤ} {m : ℤ} (e : ∑ b, a b = m)
        (v : ∀ b, (Grading.sphereTheory (mirrorTheory hM hN hblind hturn)).space
          (mirrorRound (L b)) (a b))
        (z : KhR N k Z.diagram),
        IsSplitProduct N k
          (readAt hM hN hblind hturn (Grading.sphereTheory _) X hX _ (v false))
          (readAt hM hN hblind hturn (Grading.sphereTheory _) Y hY _ (v true)) z →
          readAt hM hN hblind hturn (Grading.sphereTheory _) Z hZ m
            (LasagnaMachine.standardValue E (Grading.sphereTheory _) Bp e v) = z) :
    IsFoamKhRAlgebra ((mirrorGrading hM hN hblind hturn).toTheory hBp
      (standardValue_radial (Grading.sphereTheory (mirrorTheory hM hN hblind hturn)) Bp)) :=
  isFoamKhRAlgebra_of_reading (mirrorGrading hM hN hblind hturn) hBp
    (standardValue_radial (Grading.sphereTheory (mirrorTheory hM hN hblind hturn)) Bp)
    (Grading.sphereTheory (mirrorTheory hM hN hblind hturn)) rfl (@readAt N k _ hM hN hblind hturn)
    (@drawnEquiv N k _ hM hN hblind hturn hO hD)
    (@coe_drawnEquiv_readAt N k _ hM hN hblind hturn hO hD)
    (readAt_transport hM hN hblind hturn _) (readAt_shell hM hN hblind hturn _ Bp) hside

end KhovanovStudies.LasagnaAlgebra

end
