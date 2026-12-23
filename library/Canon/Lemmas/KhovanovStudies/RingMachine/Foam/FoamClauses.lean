/-
The lasagna machine over a commutative ring: foam clauses (foam homology).
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.Lasagna.GlTwo.Ball.Straighten
import Canon.Lemmas.KhovanovStudies.RingMachine.Foam.DrawnClasses

/-!
# Over a commutative ring: foam clauses

The statements of `Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Readings` for theories with coefficients
in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow`.  The definitions of
the machine are unfolded in lemmas over variable maps, so that they check quickly.

## Main definitions and results

* `foamAlgebra`: **The algebra of foam homology** over a product.
* `foamEquiv`: the identifications on vertically framed drawn links.
* `drawnEquiv_val`, `drawnRead_apply`: the identifications and the reading, on classes.
* `drawnRead_transport`: the reading turns the transport of an isotopy into the map of every movie
  of its track.
* `isTransportNatural_drawnEquiv`: **Transports are natural.**
-/

open FoamCat Knot Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball
open scoped Manifold ContDiff
open Metric

noncomputable section

open FurtherProofs.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]
  (hM : Ball.HasLinkMaps N k) (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))
  (hO : Ball.HasOneMovieMap N k) (hD : Ball.HasMovieDegree N k)
  {Bp : BallProduct (mirrorTheory hM hN hblind hturn)}
  (hBp : (mirrorGrading hM hN hblind hturn).AddsDegrees Bp)

/-- **The algebra of foam homology** over a product. -/
def foamAlgebra : Lasagna.Theory.{0} k N :=
  (mirrorGrading hM hN hblind hturn).toTheory hBp
    (standardValue_radial (mirrorSphereTheory hM hN hblind hturn) Bp)

/-- The identifications on vertically framed drawn links. -/
def foamEquiv (X : DrawnLink) (K : SphereLink) (hK : IsVerticalLink K X.link) (p : ℤ × ℤ) :
    (foamAlgebra hM hN hblind hturn hBp).space K p ≃ₗ[k]
      KhR.part N k X.diagram (framedDegree N X p) :=
  drawnEquiv hM hN hblind hturn hO hD X hK p

/-- The equivalence of a submodule with its image under an injective map acts as the map. -/
theorem equivOfImage_val (X : DrawnLink) {K : SphereLink} (p : ℤ × ℤ)
    (F : (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) p.1 →ₗ[k] KhR N k X.diagram)
    (hF : Function.Injective F)
    (e : ((mirrorGrading hM hN hblind hturn).bidegreePart K p).map F =
      KhR.part N k X.diagram (framedDegree N X p))
    (x : (mirrorGrading hM hN hblind hturn).bidegreePart K p) :
    ((Submodule.equivMapOfInjective F hF _).trans (LinearEquiv.ofEq _ _ e) x).1 = F x.1 :=
  rfl

include hO hD in
/-- The identification of a bidegree is the reading on its classes. -/
theorem drawnEquiv_val (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link) (p : ℤ × ℤ)
    (x : (mirrorGrading hM hN hblind hturn).bidegreePart K p) :
    (drawnEquiv hM hN hblind hturn hO hD X hK p x).1 =
      drawnRead hM hN hblind hturn X hK p.1 x.1 :=
  equivOfImage_val hM hN hblind hturn X p (drawnRead hM hN hblind hturn X hK p.1)
    (drawnRead_injective hM hN hblind hturn hO X hK p.1)
    (map_drawnRead hM hN hblind hturn hO hD X hK p) x

/-- A composite of a transport, a chart, a class map and an evaluation acts one after another.
The types of the maps are spelled as in `drawnRead`. -/
theorem readOfComposite (X : DrawnLink) {K : SphereLink} (h : ℤ)
    (R : (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) h ≃ₗ[k]
      (mirrorSphereTheory hM hN hblind hturn).space
        (SpaceLink.inSphere ⟨X.numComponents, X.link.mirror⟩) h)
    (C : @LinearEquiv k k _ _ (RingHom.id k) (RingHom.id k) _ _
      ((mirrorSphereTheory hM hN hblind hturn).space
        ⟨(⟨X.numComponents, X.link.mirror⟩ : SpaceLink).1,
          (⟨X.numComponents, X.link.mirror⟩ : SpaceLink).2.associatedSphereLink⟩ h)
      ((mirrorTheory hM hN hblind hturn).space ⟨X.numComponents, X.link.mirror⟩ h) _
      (ModuleCat.isAddCommGroup
        ((mirrorTheory hM hN hblind hturn).space
          ⟨X.numComponents, X.link.mirror⟩ h)).toAddCommMonoid _
      (ModuleCat.isModule
        ((mirrorTheory hM hN hblind hturn).space ⟨X.numComponents, X.link.mirror⟩ h)))
    (M : (mirrorTheory hM hN hblind hturn).space ⟨X.numComponents, X.link.mirror⟩ h →ₗ[k]
      LinkKhR N k (⟨X.numComponents, X.link.mirror⟩ : SpaceLink).2.mirror)
    (V : LinkKhR N k X.link.mirror.mirror →ₗ[k] KhR N k (drawnPicture X).target.diagram)
    {F : (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) h →ₗ[k] KhR N k X.diagram}
    (hF : F = V.comp (M.comp (R.trans C).toLinearMap))
    (z : (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) h) :
    F z = V (M (C (R z))) := by
  subst hF
  rfl

/-- The reading of a class is the evaluation of its chart. -/
theorem drawnRead_apply (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link) (h : ℤ)
    (z : (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) h) :
    drawnRead hM hN hblind hturn X hK h z =
      LinkKhR.eval (drawnPicture X) (classMap hM hN hblind hturn
        ⟨X.numComponents, X.link.mirror⟩ h
        ((mirrorSphereTheory hM hN hblind hturn).chart ⟨X.numComponents, X.link.mirror⟩ h
          ((mirrorSphereTheory hM hN hblind hturn).transport _
            (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ (isImage_drawn hK) h z))) :=
  readOfComposite hM hN hblind hturn X h
    ((mirrorSphereTheory hM hN hblind hturn).transport _
      (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ (isImage_drawn hK) h)
    ((mirrorSphereTheory hM hN hblind hturn).chart ⟨X.numComponents, X.link.mirror⟩ h)
    (classMap hM hN hblind hturn ⟨X.numComponents, X.link.mirror⟩ h)
    (LinkKhR.eval (drawnPicture X)) (F := drawnRead hM hN hblind hturn X hK h) rfl z

omit hBp in
/-- In any homology of the sphere, a transport by the end of a smooth family, read in the charts,
is the map of the track. -/
theorem chart_transport_track {A : SpaceTheory k} (B : SphereTheory A) {K K' : RoundLink}
    (L M : SpaceLink) (G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ x, G 0 x = x)
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hGg : G 1 = g)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {r : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hrid : ∀ x, r x = x)
    (hr : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) r)
    (ha : RoundLink.IsImage r K (SpaceLink.inSphere L))
    (hb : RoundLink.IsImage r K' (SpaceLink.inSphere M))
    (hK : RoundLink.IsImage g K K')
    (hLM : RoundLink.IsImage g (SpaceLink.inSphere L) (SpaceLink.inSphere M))
    (S : LinkCobordism L.2 M.2)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔
      stereoInv x ∈ G t '' (stereoInv '' L.2.carrier))
    (h : ℤ) (z : B.space K h) :
    B.chart M h (B.transport r hr K' (SpaceLink.inSphere M) hb h
        (B.transport g hg K K' hK h z)) =
      A.map S h (B.chart L h (B.transport r hr K (SpaceLink.inSphere L) ha h z)) := by
  subst hGg
  have hdm : ∀ u : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, MDifferentiable (𝓡 3) (𝓡 3) u := fun u =>
    u.contMDiff.mdifferentiable (by simp)
  have hp : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      ((G 1).trans r) :=
    hr.comp hg (hdm r) (hdm (G 1))
  have hd : B.transport _ hr _ _ hb h (B.transport (G 1) hg _ _ hK h z) =
      B.transport (G 1) hg _ _ hLM h (B.transport _ hr _ _ ha h z) := by
    rw [← B.transport_trans' _ _ _ _ hp _ _ _ _ _ (hK.comp hb),
      ← B.transport_trans' _ _ _ _ (show (Manifold.sphereOrientation 3).Preserves
        (Manifold.sphereOrientation 3) (r.trans (G 1))
          from hg.comp hr (hdm (G 1)) (hdm r)) _ _ _ _ _
          (ha.comp hLM)]
    exact B.transport_congr (fun x => by simp [hrid]) h z
  exact (congrArg (B.chart M h) hd).trans (B.transport_track' G hG h0 hg L M hLM S hS h _)

omit hBp in
/-- The reading turns the transport of an isotopy into the map of every movie of its track. -/
theorem drawnRead_transport {X Y : DrawnLink} {K K' : SphereLink} (hK : IsVerticalLink K X.link)
    (hK' : IsVerticalLink K' Y.link) (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hgK : K.IsMappedTo g K') (G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ x, G 0 x = x) (h1 : ∀ x, G 1 x = g x) (S : LinkCobordism X.link Y.link)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ stereoInv x ∈ G t '' K.carrier)
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (hf : IsMovieMap N k X Y S f) (h : ℤ)
    (z : (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) h) :
    drawnRead hM hN hblind hturn Y hK' h
        ((mirrorSphereTheory hM hN hblind hturn).transport (mirrorConj g) (preserves_mirrorConj hg)
          _ _ (isImage_mirrorRound hgK) h z) =
      f (drawnRead hM hN hblind hturn X hK h z) := by
  obtain rfl : g = G 1 := Diffeomorph.ext fun x => (h1 x).symm
  have hcm : RoundLink.IsImage (mirrorConj (G 1))
      (SpaceLink.inSphere ⟨X.numComponents, X.link.mirror⟩)
      (SpaceLink.inSphere ⟨Y.numComponents, Y.link.mirror⟩) :=
    ((isImage_drawn hK).symm.comp (isImage_mirrorRound hgK)).comp (isImage_drawn hK')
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
  exact (drawnRead_apply hM hN hblind hturn Y hK' h _).trans
    ((congrArg (LinkKhR.eval (N := N) (k := k) (drawnPicture Y))
      (congrArg (classMap hM hN hblind hturn ⟨Y.numComponents, Y.link.mirror⟩ h)
      (chart_transport_track (mirrorSphereTheory hM hN hblind hturn)
        ⟨X.numComponents, X.link.mirror⟩ ⟨Y.numComponents, Y.link.mirror⟩
        (fun t => mirrorConj (G t)) hmir
        (fun x => by rw [mirrorConj_apply, h0, mirrorSphere_mirrorSphere]) (g := mirrorConj (G 1))
        rfl (preserves_mirrorConj hg) (fun _ => rfl)
        (Manifold.Orientation.preserves_diffeomorph_refl _) (isImage_drawn hK)
        (isImage_drawn hK') (isImage_mirrorRound hgK) hcm (mirrorCobordism S) hlev h z))).trans
      ((drawnRead_map hM hN hblind hturn S hf h _).trans
        (congrArg f (drawnRead_apply hM hN hblind hturn X hK h z).symm)))

omit hBp in
/-- Identifications that are readings of classes are natural in transports when the readings
are. -/
theorem isTransportNatural_of_read
    (G : Grading (mirrorTheory hM hN hblind hturn) ((N : ℤ) - 1))
    {Bq : BallProduct (mirrorTheory hM hN hblind hturn)} (hBq : G.AddsDegrees Bq) (hrad)
    (e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link → ∀ p : ℤ × ℤ,
      (G.toTheory hBq hrad).space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p))
    (D : ∀ (X : DrawnLink) {K : SphereLink}, IsVerticalLink K X.link → ∀ h : ℤ,
      (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) h →ₗ[k] KhR N k X.diagram)
    (he : ∀ (X : DrawnLink) (K : SphereLink) (hK : IsVerticalLink K X.link) (p : ℤ × ℤ)
      (x : G.bidegreePart K p), (e X K hK p x).1 = D X hK p.1 x.1)
    (hD : ∀ {X Y : DrawnLink} {K K' : SphereLink} (hK : IsVerticalLink K X.link)
      (hK' : IsVerticalLink K' Y.link) (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
      (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
      (hgK : K.IsMappedTo g K') (F : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × S3 => F q.1 q.2) →
      (∀ x, F 0 x = x) → (∀ x, F 1 x = g x) → ∀ (S : LinkCobordism X.link Y.link),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ stereoInv x ∈ F t '' K.carrier) →
      ∀ {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}, IsMovieMap N k X Y S f →
      ∀ (h : ℤ) (z : (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) h),
        D Y hK' h ((mirrorSphereTheory hM hN hblind hturn).transport (mirrorConj g)
          (preserves_mirrorConj hg)
          _ _ (isImage_mirrorRound hgK) h z) = f (D X hK h z)) :
    IsTransportNatural (G.toTheory hBq hrad) e :=
  fun X Y K K' hK hK' g hg hgK F hF h0 h1 S f hS hf p x =>
    (he Y K' hK' p _).trans
      ((hD hK hK' g hg hgK F hF h0 h1 S hS hf p.1 _).trans (congrArg f (he X K hK p x).symm))

/-- **Transports are natural.** -/
theorem isTransportNatural_drawnEquiv :
    IsTransportNatural (foamAlgebra hM hN hblind hturn hBp)
      (foamEquiv hM hN hblind hturn hO hD hBp) :=
  isTransportNatural_of_read hM hN hblind hturn (mirrorGrading hM hN hblind hturn) hBp _
    (foamEquiv hM hN hblind hturn hO hD hBp) (drawnRead hM hN hblind hturn)
    (fun X _ hK p x => drawnEquiv_val hM hN hblind hturn hO hD X hK p x)
    (drawnRead_transport hM hN hblind hturn)

omit hBp in
/-- The value of a shell in the charts of drawn ends is the map of its cobordism, for every
witness of the degree. -/
theorem chart_standardValue_shell {A : SpaceTheory k} (B : SphereTheory A) (Bq : BallProduct A)
    {X Y : DrawnLink} {K K' : SphereLink} (hK : IsVerticalLink K X.link)
    (hK' : IsVerticalLink K' Y.link) {S : LinkCobordism X.link Y.link}
    {E : Lasagna.Diagram (fun _ : Unit => K) K'} (hE : IsOrientedShellOver E S)
    {r : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hrid : ∀ x, r x = x)
    (hr : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) r)
    (ha : RoundLink.IsImage r (mirrorRound K)
      (SpaceLink.inSphere ⟨X.numComponents, X.link.mirror⟩))
    (hb : RoundLink.IsImage r (mirrorRound K')
      (SpaceLink.inSphere ⟨Y.numComponents, Y.link.mirror⟩))
    (h : ℤ) (e : ∑ _u : Unit, h = h) (z : B.space (mirrorRound K) h) :
    B.chart ⟨Y.numComponents, Y.link.mirror⟩ h
        (B.transport r hr _ _ hb h (standardValue E B Bq e fun _ => z)) =
      A.map (L := ⟨X.numComponents, X.link.mirror⟩) (M := ⟨Y.numComponents, Y.link.mirror⟩)
        (mirrorCobordism S) h
        (B.chart ⟨X.numComponents, X.link.mirror⟩ h (B.transport r hr _ _ ha h z)) := by
  obtain rfl : r = Diffeomorph.refl (𝓡 3) S3 ∞ := Diffeomorph.ext hrid
  exact standardValue_orientedShell B Bq hK hK' hE ha hb h z

/-- Identifications that are readings of classes send shells to maps when the readings do. -/
theorem evaluate_shell_of_read 
    {X Y : DrawnLink} {K K' : SphereLink}
    (eX : ∀ p : ℤ × ℤ,
      (foamAlgebra hM hN hblind hturn hBp).space K p ≃ₗ[k]
        KhR.part N k X.diagram (framedDegree N X p))
    (eY : ∀ p : ℤ × ℤ,
      (foamAlgebra hM hN hblind hturn hBp).space K' p ≃ₗ[k]
        KhR.part N k Y.diagram (framedDegree N Y p))
    (DX : ∀ h : ℤ, (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) h →ₗ[k]
      KhR N k X.diagram)
    (DY : ∀ h : ℤ, (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K') h →ₗ[k]
      KhR N k Y.diagram)
    (heX : ∀ (p : ℤ × ℤ) (x : (mirrorGrading hM hN hblind hturn).bidegreePart K p),
      (eX p x).1 = DX p.1 x.1)
    (heY : ∀ (p : ℤ × ℤ) (x : (mirrorGrading hM hN hblind hturn).bidegreePart K' p),
      (eY p x).1 = DY p.1 x.1)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram)
    (E : Lasagna.Diagram (fun _ : Unit => K) K')
    (hD : ∀ (h m : ℤ) (e : ∑ _u : Unit, h = m)
      (z : (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) h),
      DY m (standardValue E (mirrorSphereTheory hM hN hblind hturn) Bp e fun _ => z) = f (DX h z))
    (p : ℤ × ℤ) (x : (foamAlgebra hM hN hblind hturn hBp).space K p) :
    (eY _ ((foamAlgebra hM hN hblind hturn hBp).evaluate E (fun _ => p) fun _ => x)).1 =
      f (eX p x).1 :=
  (heY _ _).trans
    ((hD p.1 _ (Grading.sum_fst E fun _ => p) _).trans (congrArg f (heX p x).symm))

omit hBp in
/-- The readings send the value of a shell to the map of its cobordism. -/
theorem drawnRead_standardValue_shell {X Y : DrawnLink} {K K' : SphereLink}
    (hK : IsVerticalLink K X.link) (hK' : IsVerticalLink K' Y.link)
    (S : LinkCobordism X.link Y.link) {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    (E : Lasagna.Diagram (fun _ : Unit => K) K') (hE : IsOrientedShellOver E S)
    (hf : IsMovieMap N k X Y S f) (h m : ℤ) (e : ∑ _u : Unit, h = m)
    (z : (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) h) :
    drawnRead hM hN hblind hturn Y hK' m
        (standardValue E (mirrorSphereTheory hM hN hblind hturn) Bp e fun _ => z) =
      f (drawnRead hM hN hblind hturn X hK h z) := by
  obtain rfl : h = m := (Fintype.sum_unique fun _ : Unit => h).symm.trans e
  exact (drawnRead_apply hM hN hblind hturn Y hK' h _).trans
    ((congrArg (LinkKhR.eval (N := N) (k := k) (drawnPicture Y))
      (congrArg (classMap hM hN hblind hturn ⟨Y.numComponents, Y.link.mirror⟩ h)
        (chart_standardValue_shell (mirrorSphereTheory hM hN hblind hturn) Bp hK hK' hE
          (fun _ => rfl)
          (Manifold.Orientation.preserves_diffeomorph_refl _) (isImage_drawn hK)
          (isImage_drawn hK') h e z))).trans
      ((drawnRead_map hM hN hblind hturn S hf h _).trans
        (congrArg f (drawnRead_apply hM hN hblind hturn X hK h z).symm)))

/-- **Shells act by the maps of movies.** -/
theorem drawnEquiv_evaluate_shell {X Y : DrawnLink} {K K' : SphereLink}
    (hK : IsVerticalLink K X.link) (hK' : IsVerticalLink K' Y.link)
    (S : LinkCobordism X.link Y.link) {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    (E : Lasagna.Diagram (fun _ : Unit => K) K') (hE : IsOrientedShellOver E S)
    (hf : IsMovieMap N k X Y S f) (p : ℤ × ℤ) (x : (foamAlgebra hM hN hblind hturn hBp).space K p) :
    (foamEquiv hM hN hblind hturn hO hD hBp Y K' hK' _
        ((foamAlgebra hM hN hblind hturn hBp).evaluate E (fun _ => p) fun _ => x)).1 =
      f (foamEquiv hM hN hblind hturn hO hD hBp X K hK p x).1 := by
  exact evaluate_shell_of_read hM hN hblind hturn hBp
    (foamEquiv hM hN hblind hturn hO hD hBp X K hK)
    (foamEquiv hM hN hblind hturn hO hD hBp Y K' hK')
    (drawnRead hM hN hblind hturn X hK) (drawnRead hM hN hblind hturn Y hK')
    (fun q y => drawnEquiv_val hM hN hblind hturn hO hD X hK q y)
    (fun q y => drawnEquiv_val hM hN hblind hturn hO hD Y hK' q y) f E
    (drawnRead_standardValue_shell hM hN hblind hturn hK hK' S E hE hf) p x

omit hBp in
/-- The clauses of foam homology, assembled. -/
theorem isFoamKhRAlgebra_of_clauses {A : Lasagna.Theory.{0} k N}
    {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
      ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}
    (hnat : IsTransportNatural A e)
    (hside : ∀ (X Y Z : DrawnLink) (L : Bool → SphereLink) (T : SphereLink)
      (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
      (hZ : IsVerticalLink T Z.link) (E : Lasagna.Diagram L T),
      IsSplitUnion X Y Z → IsStraightSplit E →
      ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)) (z : KhR N k Z.diagram),
        IsSplitProduct N k (e X _ hX _ (v false)).1 (e Y _ hY _ (v true)).1 z →
          (e Z T hZ _ (A.evaluate E d v)).1 = z)
    (hshell : ∀ {X Y : DrawnLink} {K K' : SphereLink} (hK : IsVerticalLink K X.link)
      (hK' : IsVerticalLink K' Y.link) (S : LinkCobordism X.link Y.link)
      {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (E : Lasagna.Diagram (fun _ : Unit => K) K'),
      IsOrientedShellOver E S → IsMovieMap N k X Y S f → ∀ (p : ℤ × ℤ) (x : A.space K p),
        (e Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).1 = f (e X K hK p x).1) :
    IsFoamKhRAlgebra A :=
  ⟨e, hnat, hside, fun _ _ _ _ hK hK' S _ E hE hf p x => hshell hK hK' S E hE hf p x⟩

include hO hD in
/-- **The foam algebra, up to its clause on split diagrams.** -/
theorem isFoamKhRAlgebra_of_split
    (hside : ∀ (X Y Z : DrawnLink) (L : Bool → SphereLink) (T : SphereLink)
      (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
      (hZ : IsVerticalLink T Z.link) (E : Lasagna.Diagram L T),
      IsSplitUnion X Y Z → IsStraightSplit E →
      ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, (foamAlgebra hM hN hblind hturn hBp).space (L b) (d b))
        (z : KhR N k Z.diagram),
        IsSplitProduct N k (foamEquiv hM hN hblind hturn hO hD hBp X _ hX _ (v false)).1
          (foamEquiv hM hN hblind hturn hO hD hBp Y _ hY _ (v true)).1 z →
          (foamEquiv hM hN hblind hturn hO hD hBp Z T hZ _
            ((foamAlgebra hM hN hblind hturn hBp).evaluate E d v)).1 = z) :
    IsFoamKhRAlgebra (foamAlgebra hM hN hblind hturn hBp) :=
  isFoamKhRAlgebra_of_clauses (isTransportNatural_drawnEquiv hM hN hblind hturn hO hD hBp) hside
    (drawnEquiv_evaluate_shell hM hN hblind hturn hO hD hBp)

end KhovanovStudies.RingMachine

end
