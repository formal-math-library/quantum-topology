import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Lemmas.Links3.Proofs.Braid.BraidStrands
import Canon.Lemmas.Links3.Proofs.Braid.NecklaceBraid
import Canon.Lemmas.Links3.Proofs.Knot.FramingNumber
import Canon.Published3.Knot.NecklaceDiagram

/-!
# Necklaces of framed rings in period one

The proofs on torus bundles call a framed link of period one a necklace when it is a labelled
closure of the necklace braid and has given framing numbers. The official notion is about framed
links of period `2π` and labelled closures of words. The two agree.

## Main results

* `Published3.Links.NecklaceDiagram.isLabelledClosure_iff`: labelled closures.
* `Published3.Links.NecklaceDiagram.isNecklaceModel_iff`: necklaces.
-/

open Real Function Knot
open scoped ContDiff Manifold

namespace Published3.Links.NecklaceDiagram

variable {m n : ℕ}

/-- An isotopy of links gives an ambient isotopy of their forms of period one. -/
theorem exists_ambientIsotopy {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : ∃ ψ : Canon.AmbientIsotopy, ∀ (i : Fin n) (t : ℝ),
      ψ.toFun 1 (L.toPeriodOne.curve i t) = L'.toPeriodOne.curve i t := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  refine Canon.Link.exists_ambientIsotopy_of_family (H := fun i u t => F u i (2 * π * t))
    (fun i => ?_) (a := 0) (b := 1) fun u _ => ⟨(F u).toPeriodOne, Equiv.refl _, fun i => rfl⟩
  have h := hF i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))

/-- **Labelled closures.** A link of period one, with its components numbered by `e`, is officially
a closure of the word `w` whose component `c` goes through the position `f c` if and only if, with
some framing, it is a labelled closure of the braid of `w` with this labelling. -/
theorem isLabelledClosure_iff {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n} (L : Canon.Link)
    (e : Fin m ≃ Fin L.numComponents) :
    Braid.IsLabelledClosure w f (Link.ofPeriodOne L e) ↔
      ∃ (v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
        (hv : ∀ c, Canon.IsFraming (L.curve c) (v c)) (g : Fin n → Fin L.numComponents),
        (∀ c, g (f c) = e c) ∧
          Canon.BraidGroup.IsLabelledClosure (Canon.BraidGroup.ofWord w) ⟨L, v, hv⟩ g := by
  constructor
  · rintro ⟨L₀, h₀, hiso⟩
    obtain ⟨v₀, hv₀, g₀, hg₀, hF₀, -⟩ := h₀.exists_isLabelledClosure
    obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy hiso
    obtain ⟨v, hv, hnum⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply L
      fun c => (⟨L₀.toPeriodOne, v₀, hv₀⟩ : Canon.SpatialFramedLink).framingNumber (e.symm c)
    have hvia := Canon.SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
      (F := ⟨L₀.toPeriodOne, v₀, hv₀⟩) (G := ⟨L, v, hv⟩) e ψ (fun _ => .id)
      (fun i t => (hψ i t).trans (congrArg (L.curve (e i))
        (inv_mul_cancel_left₀ (by positivity) t)))
      fun c => (hnum (e c)).trans (congrArg _ (e.symm_apply_apply c))
    obtain ⟨w', hw', L', hg', strand', e', hs', hl', he'⟩ := hF₀
    refine ⟨v, hv, e ∘ g₀, fun c => congrArg e ((h₀.1 (f c)).unique (hg₀ (f c))
      (Equiv.Perm.SameCycle.refl _ _)), w', hw', L', hg', strand', e'.trans e, hs', ?_,
      he'.trans hvia⟩
    convert hl' using 1
    funext p
    exact congrArg e'.symm (e.symm_apply_apply _)
  · rintro ⟨v, hv, g, hgf, h⟩
    have hsame : ∀ p q, g p = g q ↔ (Braid.strandPerm w).SameCycle p q := fun p q => by
      rw [h.apply_eq_iff, ← Braid.track_perm_eq_strandPerm, Canon.BraidWord.track,
        Equiv.Perm.sameCycle_inv]
    have hf : ∀ k, ∃! c, (Braid.strandPerm w).SameCycle (f c) k := fun k =>
      ⟨e.symm (g k), (hsame _ _).1 ((hgf _).trans (e.apply_symm_apply _)),
        fun c hc => by rw [← (hsame _ _).2 hc, hgf, Equiv.symm_apply_apply]⟩
    have h₀ := Braid.ClosedBraid.isClosedBraidFrom_closedBraid w f hf
    obtain ⟨v₀, hv₀, g₀, hg₀, hF₀, -⟩ := h₀.exists_isLabelledClosure
    have hg₀f : ∀ c, g₀ (f c) = c := fun c =>
      (h₀.1 (f c)).unique (hg₀ (f c)) (Equiv.Perm.SameCycle.refl _ _)
    obtain ⟨e₁, ψ, r, H, he⟩ := (h.isIsotopicMatching hF₀).symm
    have he₁ : ∀ c, e₁ c = e c := fun c =>
      (congrArg e₁ (hg₀f c)).symm.trans ((he (f c)).trans (hgf c))
    exact ⟨_, h₀, Link.isotopicB_ofPeriodOne e ψ r fun c t =>
      (H c t).trans (congrArg (fun i => L.curve i _) (he₁ c))⟩

/-- **Necklaces.** A framed link of period one, with its components numbered by `e`, is a necklace
in the sense of the proofs if and only if it is one officially, with framing `0` on the axis. -/
theorem isNecklaceModel_iff {L : Canon.SpatialFramedLink} {a : Fin (2 * m) → ℤ} {ε δ : ℤ}
    {e : Fin (2 * m + 1) ≃ Fin L.numComponents} :
    L.IsNecklaceModel a ε δ e ↔ FramedLink.IsNecklaceDiagram m ε δ (Fin.cons 0 a)
      (Knot.FramedLink.ofPeriodOneFramed L e) := by
  refine and_congr ?_ (forall_congr' fun p => framingNumber_eq_iff_isSelfLinkingNumber)
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨w, hw⟩ : ∃ w, Canon.BraidGroup.ofWord w = Canon.BraidGroup.necklaceBraid m ε δ :=
      h.imp fun w h => h.1
    refine ⟨w, (Bridge.Braid.groupEquiv _).injective ?_,
      (isLabelledClosure_iff L.toLink e).2 ⟨v, hv, e, fun _ => rfl, hw ▸ h⟩⟩
    rw [NecklaceBraid.groupEquiv_necklaceBraid, ← hw]
    exact (BraidStrands.ofWord_eq w).symm
  · rintro ⟨w, hw, h⟩
    obtain ⟨v, hv, g, hg, h⟩ := (isLabelledClosure_iff L.toLink e).1 h
    obtain rfl : g = e := funext hg
    refine ⟨v, hv, ?_⟩
    rw [← NecklaceBraid.groupEquiv_necklaceBraid, ← hw]
    exact BraidStrands.ofWord_eq w ▸ h

end Published3.Links.NecklaceDiagram
