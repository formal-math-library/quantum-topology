/-
Dots on drawn links as dots on labelled states.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.Ignores
import Canon.Bridge.Proofs.LevineZemke.SplitValue
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.SplitComponents
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.SplitDot
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CircleMaps
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ShellClasses
import Canon.Lemmas.Lasagna.FoamReading
import Canon.Lemmas.FurtherNotions.Models.Discs.DottedCylinders

/-!
# Dots on drawn links

A dot on the cylinder over a component of a link acts on the classes of labelled states as a
multiple of the dot at any point of the component in the diagram, and the multiple is not zero.

## Main results

* `KhRTwo.exists_linkClass_dotMap`: if the component has a horizontal stretch.
-/

noncomputable section

open Set Metric CategoryTheory FoamCat
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology
open FoamCat.KirbyColour (IsShellImage)
open scoped DirectSum Manifold
open Lasagna (IsVerticalLink IsVerticalMirror SphereLink DrawnRecord roundUnknot)
open FurtherProofs.LasagnaAlgebra (heightMirror heightMirror_heightMirror mirrorCobordism)

namespace KhRTwo

attribute [local instance] Lasagna.optionOrder

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link → ∀ p,
    A.space K p ≃ₗ[k] KhR.part 2 k X.diagram (framedDegree 2 X p)}

/-- The dot at a point of a drawn code on classes of labelled states. -/
abbrev pointClassMap (k : Type) [Field k] (Z : Canon.DrawnDiagram)
    (q : MarkedPoint Z.diagram.toUnorientedDiagram) :
    StateClasses k Z.diagram →ₗ[k] StateClasses k Z.diagram :=
  stateClassMap (pointDot k Z.diagram q)
    (khovanovDifferential_comp_pointDot k Z.diagram (isPlanar_diagram Z) q)

/-- A shell of a cobordism is a shell over its mirror image. -/
theorem _root_.Lasagna.Diagram.IsShellOf.isShellOver {K K' : SphereLink}
    {E : Lasagna.Diagram (fun _ : Unit => K) K'} {n m n' m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}
    {M' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism L M}
    (h : E.IsShellOf S) {S' : Knot.LinkCobordism L' M'}
    (hS : S'.carrier = heightMirror ⁻¹' S.carrier) : E.IsShellOver S' := by
  refine ⟨h.1, h.2.trans (Set.ext fun y => ⟨?_, ?_⟩)⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨heightMirror q, ⟨?_, hq.2⟩, rfl⟩
    rw [hS, mem_preimage, heightMirror_heightMirror]
    exact hq.1
  · rintro ⟨q, hq, rfl⟩
    refine ⟨heightMirror q, ⟨hS.subset hq.1, hq.2⟩, ?_⟩
    show Lasagna.radialPoint (heightMirror (heightMirror q)) = _
    rw [heightMirror_heightMirror]

/-- Formal maps that compose on homology to a multiple of a dot do so on classes. -/
private theorem exists_sign_formalClassMap {Z W : Canon.DrawnDiagram}
    {φ : drawnBracket Z ⟶ drawnBracket W} {φ' : drawnBracket W ⟶ drawnBracket Z} {n : ℤ}
    {p q : MarkedPoint Z.diagram.toUnorientedDiagram}
    (h : EqOnHomology ℤ (formalChains ℤ φ' ∘ₗ formalChains ℤ φ) (n • signedDot ℤ Z p))
    (hq : pointComponent Z p = pointComponent Z q) :
    ∃ σ : ℤˣ, ∀ i j, ∀ u ∈ cycleClasses k Z.diagram i j,
      formalClassMap k φ' (formalClassMap k φ u) = (n * σ) • pointClassMap k Z q u := by
  have h₁ : extendStates k (formalChains ℤ φ' ∘ₗ formalChains ℤ φ) =
      formalChains k φ' ∘ₗ formalChains k φ := hom_ext_castStates fun v => by
    simp only [extendStates_castStates, LinearMap.comp_apply, formalChains_castStates]
  have h₂ : extendStates k (n • signedDot ℤ Z p) = n • signedDot k Z p :=
    hom_ext_castStates fun v => by
      simp only [extendStates_castStates, LinearMap.smul_apply, signedDot_castStates, map_zsmul]
  have h' := h.extendStates (R := k)
  rw [h₁, h₂] at h'
  have hs : signedDot k Z q =
      ((if windingColour Z q then -1 else 1 : ℤˣ) : ℤ) • pointDot k Z.diagram q := by
    rw [signedDot]
    split_ifs <;> rfl
  have h'' := h'.trans ((eqOnHomology_signedDot k Z hq).zsmul n)
  rw [hs, smul_smul] at h''
  refine ⟨if windingColour Z q then -1 else 1, ?_⟩
  rintro i j _ ⟨z, hz, rfl⟩
  exact (Submodule.Quotient.eq _).2 (h'' z hz.2)

/-- The mirror image of the reverse is the reverse of the mirror image. -/
private theorem mirrorCobordism_reverse {n m : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (S : Knot.LinkCobordism L M) :
    mirrorCobordism S.reverse = (mirrorCobordism S).reverse :=
  Knot.LinkCobordism.ext_carrier_coframe rfl (funext fun _ =>
    FurtherProofs.LasagnaAlgebra.mirrorForms_rescaleCoframe (-1) _)

/-- A cobordism between links as one between the same links. -/
private theorem exists_cobordism_of_eq {n m : ℕ}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {M M' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L = L') (hM : M = M')
    (S : Knot.LinkCobordism L M) : ∃ S' : Knot.LinkCobordism L' M', S'.carrier = S.carrier := by
  subst hL hM
  exact ⟨S, rfl⟩

/-- **A dot on the cylinder over a component** acts on classes as a multiple of the dot at any point
of the component, and the multiple is not zero.  The component has a horizontal stretch. -/
theorem exists_linkClass_dotMap (hA : A.IsKhRTwo)
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) (he : ActsByMovies e)
    {X : DrawnLink} {K : SphereLink} (hK : IsVerticalLink K X.link)
    {D : Diagram.PlaneDiagram X.numComponents} (hD : D.IsProjectionOf X.link)
    {i : Fin X.numComponents} {s r : ℝ} (hr : 0 < r)
    (hs : ∀ t, |t - s| < r → X.link i t 2 = X.link i s 2)
    {q : MarkedPoint (mirrorDrawn X).diagram.toUnorientedDiagram}
    (hq : pointComponent (mirrorDrawn X) q = i)
    {C : Lasagna.Diagram (fun _ : Unit => K) K} {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = ρ • p)
    (hc : C.surface.carrier = K.cone ρ)
    {F : Lasagna.Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K}
    (hF : C.IsDottedOn F)
    (h0 : ∃ t : ℝ, 0 < t ∧ ∃ s, (F.ball none).toFun 0 = t • (X.link.toSphere i s : E4)) :
    ∃ c : kˣ, ∀ p p' (v : A.space K p) (w : A.space K p'),
      A.dotMap F x (DirectSum.of (fun d => A.space K d) p v) =
        DirectSum.of (fun d => A.space K d) p' w →
      linkClass e X hK p' w =
        (c : k) • pointClassMap k (mirrorDrawn X) q (linkClass e X hK p v) := by
  have hmir : IsVerticalMirror K (mirrorRecord X).link :=
    Lasagna.isVerticalMirror_mirror_iff.2 hK
  -- a split at the stretch
  obtain ⟨U, P, h, hU, hsq, hP, hinj, hd, hax, hlev, t₀, ht₀⟩ :=
    Lasagna.Saddle.exists_flat_stretch hD.mirror hmir hr fun t ht => congrArg (-·) (hs t ht)
  obtain ⟨Y, M, L, S, E, D₁, D₂, C', F', c, hL, ht, hMt, hmove, hEc, hc₁, -, -, -, hS₁, hS₂, hCb,
    hCc, -, hF', ⟨t, ht0, hcentre⟩, hc0, hcomp⟩ :=
    hA.exists_dotMap_eq_smul_comp (X := mirrorRecord X) hx hmir hU hsq hP hinj hd hax hlev
  -- the link after it as a drawn link
  obtain ⟨D', h', h₁, h₂, h₃⟩ :=
    FloerLinks.Picture.exists_drawnLink_of_isProjectionOf Y.frame.isProjectionOf.mirror
  let Y₀ : DrawnLink := ⟨D', h₁, h₂, Y.frame.n, Y.link.mirror, h', h₃⟩
  have hL₀ : IsVerticalLink L Y₀.link := hL
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Knot.LinkCobordism X.link Y₀.link,
      S₀.carrier = heightMirror ⁻¹' S.carrier :=
    exists_cobordism_of_eq (Knot.Link.mirror_mirror X.link) rfl (mirrorCobordism S)
  have hD₁ : D₁.IsShellOver S₀ := hS₁.isShellOver hS₀
  have hD₂ : D₂.IsShellOver S₀.reverse := hS₂.isShellOver (by
    ext ⟨y, t⟩
    show (y, 1 - t) ∈ S₀.carrier ↔ _
    rw [hS₀]
    rfl)
  have hD₀ : D₁.IsShellOf (mirrorCobordism S₀) := by
    refine ⟨hS₁.1, hS₁.2.trans (congrArg (Lasagna.shellPoint '' ·) ?_)⟩
    show S.carrier ∩ _ = heightMirror ⁻¹' S₀.carrier ∩ _
    rw [hS₀]
    congr 1
    ext y
    rw [mem_preimage, mem_preimage, heightMirror_heightMirror]
  -- the formal values of the split and of its reverse
  obtain ⟨D₃, y₀, hD₃, hy₀⟩ := Lasagna.Saddle.exists_split_radiusSaddle hmove
    (fun w h1 h2 => hsq ⟨abs_le.1 (h1.trans one_le_two), abs_le.1 (h2.trans (by norm_num))⟩)
    hEc hc₁ hD₀
  obtain ⟨m, l, hm, hml, hfree, hcon, hconl⟩ := Lasagna.Saddle.exists_split_components
    (Y := mirrorRecord Y₀) hmir (Lasagna.isVerticalMirror_mirror_iff.2 hL₀) ht hsq
    hP hinj hax hlev hMt hEc hc₁ hD₀ ⟨t₀, ht₀⟩
  obtain ⟨φ, φ', n, hn, hφ, hφ', hdot⟩ :=
    TopologicalFour.BallSurfaces.exists_eqOnHomology_signedDot_of_split
      (F := (mirrorRecord X).frame) (G := (mirrorRecord Y₀).frame) (S := mirrorCobordism S₀)
      (Lasagna.Diagram.IsShellOf.hasRibbonHeight hD₃ hy₀)
      (Lasagna.Diagram.IsShellOf.meetsBottom hD₃ hy₀)
      (Lasagna.Diagram.IsShellOf.hasRibbonHeight_reverse hD₃ hy₀)
      (Lasagna.Diagram.IsShellOf.meetsBottom_reverse hD₃ hy₀)
      (Lasagna.Diagram.IsShellOf.eulerCharacteristic_eq_neg_one hD₃ hy₀) hm hml
      ((mirrorRecord Y₀).frame.strand_ne_of_forall_sameParam hfree) hcon hconl
  have hφ'' : (mirrorCobordism S₀.reverse).toSlab.IsFormalValue (mirrorRecord Y₀).frame.toDrawing
      (mirrorRecord X).frame.toDrawing ((toKobUpToSign ℤ).map φ') := by
    rw [mirrorCobordism_reverse]
    exact hφ'
  obtain ⟨ε, hε⟩ := exists_sign_linkClass (e := e) hK hL₀ he hD₁ hφ
  obtain ⟨ε', hε'⟩ := exists_sign_linkClass (e := e) hL₀ hK he hD₂ hφ''
  -- the two dotted cylinders have one map
  have hFF : A.dotMap F x = A.dotMap F' x := by
    refine StatementNotions.dotMap_eq_of_cylinders A (hA.ignoresFraming K) hρ
      (r' := 1 / 4) (by constructor <;> norm_num) hb hCb hc hCc hF hF'
      (W := range (X.link.toSphere i))
      (isPreconnected_range (X.link.toSphere.contMDiff i).continuous) ?_ ?_ ?_ x
    · rintro _ ⟨s, rfl⟩
      exact ⟨_, hK.1.ge ⟨i, s, 1, one_pos, rfl⟩, rfl⟩
    · obtain ⟨t, ht, s, hs⟩ := h0
      exact ⟨t, ht, _, ⟨s, rfl⟩, hs⟩
    · refine ⟨t, ht0, _, ⟨t₀, rfl⟩, hcentre.trans ?_⟩
      rw [ht₀]
      show _ • (X.link.mirror.mirror.toSphere i t₀ : E4) = _
      rw [Knot.Link.mirror_mirror]
  -- the scalar
  obtain ⟨σ, hσ⟩ := exists_sign_formalClassMap (k := k) hdot
    ((pointComponent_componentPoint (mirrorDrawn X) i).trans hq.symm)
  refine ⟨Units.mk0 (c * (ε' * ε * n * σ : ℤ))
    (mul_ne_zero hc0 (Int.cast_ne_zero.2 (by simp [hn]))), fun p p' v w hvw => ?_⟩
  let G : (⨁ r, A.space K r) →ₗ[k] StateClasses k (mirrorDrawn X).diagram :=
    DirectSum.toModule k _ _ fun r => linkClass e X hK r
  have hG : ∀ r z, G (DirectSum.of (fun r => A.space K r) r z) = linkClass e X hK r z :=
    fun r z => DirectSum.toModule_lof k (M := fun r => A.space K r) r z
  rw [hFF, hcomp, LinearMap.smul_apply, LinearMap.comp_apply, Lasagna.Theory.totalMap_of,
    Lasagna.Theory.totalMap_of] at hvw
  have h₁ := congrArg G hvw
  rw [map_smul, hG, hG, hε' _ _ _ _ rfl, hε _ _ _ _ rfl, map_zsmul,
    hσ _ _ _ ((range_linkClass (e := e) hK p).le ⟨v, rfl⟩)] at h₁
  rw [← h₁]
  simp only [Units.val_mk0, ← Int.cast_smul_eq_zsmul k, smul_smul]
  congr 1
  push_cast
  ring

end KhRTwo

end
