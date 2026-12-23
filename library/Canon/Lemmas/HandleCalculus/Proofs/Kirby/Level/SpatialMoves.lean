/-
Moves of Kirby diagrams drawn by framed links in space.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Bridge.Proofs.Kirby.OrientedSlideConverse
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.SpatialDiagram

/-!
# Moves of diagrams drawn in space

A framed link in space with a set of components that bound disjoint discs in the sphere and have
framing zero draws a Kirby diagram.  Isotopies of framed links and band slides of a component
without a dot give diagrams related by moves.

## Main definitions

* `HandleCalculus.IsDottable`: the components may carry dots.
* `HandleCalculus.spatialDiagram`: the diagram.
* `HandleCalculus.AreMoveRelated`: two links with dots draw diagrams related by moves.

## Main results

* `HandleCalculus.areMoveRelated_of_isIsotopicVia`
* `HandleCalculus.areMoveRelated_of_isBandedAlong`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink)

namespace HandleCalculus

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The framed link `U` of space in the sphere, with its framing numbers. -/
def spatialLink (U : SpatialFramedLink) : Knot.IntFramedLink (𝓡 3) S3 U.numComponents :=
  (Knot.IntFramedLink.ofPeriodOne U (Equiv.refl _)).toSphere

/-- The components `s` of `U` have framing zero and bound disjoint discs in the sphere. -/
def IsDottable (U : SpatialFramedLink) (s : Set (Fin U.numComponents)) : Prop :=
  (∀ i ∈ s, U.framingNumber i = 0) ∧ ∃ Δ, IsSpanningDiscFamily (spatialLink U).toLink s Δ

/-- The diagram drawn by `U` with the dots `s`. -/
def spatialDiagram (U : SpatialFramedLink) (s : Set (Fin U.numComponents)) (h : IsDottable U s) :
    KirbyDiagram where
  numComponents := U.numComponents
  link := spatialLink U
  dotted := s
  framing_dotted := h.1
  exists_discs := h.2

/-- The links with dots draw diagrams together, and these are related by moves. -/
def AreMoveRelated (U : SpatialFramedLink) (s : Set (Fin U.numComponents)) (U' : SpatialFramedLink)
    (s' : Set (Fin U'.numComponents)) : Prop :=
  (IsDottable U s ↔ IsDottable U' s') ∧ ∀ h h',
    KirbyDiagram.MoveEquivalent (spatialDiagram U s h) (spatialDiagram U' s' h')

variable {U U' U'' : SpatialFramedLink} {s : Set (Fin U.numComponents)}
  {s' : Set (Fin U'.numComponents)} {s'' : Set (Fin U''.numComponents)}

/-- Links with dots are related to themselves. -/
theorem AreMoveRelated.refl (U : SpatialFramedLink) (s : Set (Fin U.numComponents)) :
    AreMoveRelated U s U s :=
  ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩

/-- The relation is symmetric. -/
theorem AreMoveRelated.symm (h : AreMoveRelated U s U' s') : AreMoveRelated U' s' U s :=
  ⟨h.1.symm, fun a b => (h.2 b a).symm _ _⟩

/-- The relation is transitive. -/
theorem AreMoveRelated.trans (h : AreMoveRelated U s U' s') (h' : AreMoveRelated U' s' U'' s'') :
    AreMoveRelated U s U'' s'' :=
  ⟨h.1.trans h'.1, fun a b => (h.2 a (h.1.1 a)).trans _ _ _ (h'.2 _ b)⟩

/-- Links which are isotopic in the sphere up to numbering and directions, with equal framing
numbers and matching dots, draw isotopic diagrams. -/
theorem areMoveRelated_of_isotopicB (e : Fin U'.numComponents ≃ Fin U.numComponents)
    (ε : Fin U'.numComponents → Bool)
    (h : (((spatialLink U).toLink.sublink e.toEmbedding).reorient ε).IsotopicB
      (spatialLink U').toLink)
    (hf : ∀ k, U'.framingNumber k = U.framingNumber (e k)) (hs : ∀ k, k ∈ s' ↔ e k ∈ s) :
    AreMoveRelated U s U' s' := by
  have h' : (((spatialLink U').toLink.sublink e.symm.toEmbedding).reorient
      fun k => ε (e.symm k)).IsotopicB (spatialLink U).toLink := by
    refine (((h.symm.sublink e.symm.toEmbedding).reorient fun k => ε (e.symm k))).trans
      (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun k t => ?_))
    simp only [Knot.Link.reorient_apply, Knot.Link.sublink_apply, Equiv.coe_toEmbedding,
      Knot.Link.flip_flip, Equiv.apply_symm_apply]
  have hs₁ : e ⁻¹' s = s' := by
    ext k
    exact (hs k).symm
  have hs₂ : e.symm ⁻¹' s' = s := by
    ext k
    rw [mem_preimage, hs, e.apply_symm_apply]
  refine ⟨⟨fun ⟨h0, hd⟩ => ⟨fun k hk => (hf k).trans (h0 _ ((hs k).1 hk)),
      hs₁ ▸ exists_discs_of_isotopicB hd e ε h⟩,
    fun ⟨h0, hd⟩ => ⟨fun k hk => ?_, hs₂ ▸ exists_discs_of_isotopicB hd e.symm _ h'⟩⟩,
    fun a b => Relation.EqvGen.rel _ _ (Or.inl ⟨e, ε, h, hf, hs⟩)⟩
  have := hf (e.symm k)
  rw [e.apply_symm_apply] at this
  exact this.symm.trans (h0 _ (hs₂.symm ▸ hk :))

/-- Framed links isotopic along a bijection of their components draw isotopic diagrams. -/
theorem areMoveRelated_of_isIsotopicVia {e : Fin U.numComponents ≃ Fin U'.numComponents}
    (h : U.IsIsotopicVia U' e) (hs : ∀ k, k ∈ s' ↔ e.symm k ∈ s) :
    AreMoveRelated U s U' s' := by
  refine areMoveRelated_of_isotopicB e.symm (fun _ => false) ?_ (fun k => ?_) hs
  · have h2 := Kirby.isotopicB_toSphere_of_isIsotopicVia (F := U)
      (K := Knot.Link.ofPeriodOne U.toLink e.symm) (a := e.symm) (fun l t => by
        show U.curve (e.symm l) t = U.curve (e.symm l) ((2 * Real.pi)⁻¹ * (2 * Real.pi * t))
        rw [inv_mul_cancel_left₀ Real.two_pi_pos.ne']) h
    rw [e.symm_trans_self] at h2
    exact (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl)).trans h2
  · have := h.framingNumber_eq (e.symm k)
    rwa [e.apply_symm_apply] at this

/-- Reversing components keeps the diagram up to isotopy. -/
theorem areMoveRelated_reverseComponents (U : SpatialFramedLink) (r : Fin U.numComponents → Bool)
    (s : Set (Fin U.numComponents)) : AreMoveRelated U s (U.reverseComponents r) s := by
  refine areMoveRelated_of_isotopicB (U' := U.reverseComponents r) (Equiv.refl _) r ?_
    (fun k => U.framingNumber_reverseComponents r k) fun _ => Iff.rfl
  refine Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun k t => ?_)
  show Knot.stereoInv (U.curve k ((2 * Real.pi)⁻¹ * Knot.Link.flip (r k) t)) =
    Knot.stereoInv (if r k then U.curve k (-((2 * Real.pi)⁻¹ * t))
      else U.curve k ((2 * Real.pi)⁻¹ * t))
  cases r k <;> simp [Knot.Link.flip]

/-- A slide in the sphere of a component without a dot relates the links that it joins up to
isotopy. -/
theorem areMoveRelated_of_isHandleSlideAt {m : ℕ} {L L' : Knot.IntFramedLink (𝓡 3) S3 m}
    {i j : Fin m} (hL : Kirby.IsHandleSlideAt (Equiv.refl _) i j L L')
    (a : Fin m ≃ Fin U.numComponents) (a' : Fin m ≃ Fin U'.numComponents) (r r' : Fin m → Bool)
    (h : (((spatialLink U).toLink.sublink a.toEmbedding).reorient r).IsotopicB L.toLink)
    (hf : ∀ k, L.framing k = U.framingNumber (a k))
    (h' : (((spatialLink U').toLink.sublink a'.toEmbedding).reorient r').IsotopicB L'.toLink)
    (hf' : ∀ k, L'.framing k = U'.framingNumber (a' k)) (hi : a i ∉ s)
    (hs : ∀ k, a' k ∈ s' ↔ a k ∈ s) : AreMoveRelated U s U' s' := by
  set t : Set (Fin m) := a ⁻¹' s
  have ht : ∀ k ∈ t, k ≠ i := fun k hk e => hi (e ▸ hk :)
  have hback : ∀ (V : SpatialFramedLink) (L : Knot.IntFramedLink (𝓡 3) S3 m)
      (a : Fin m ≃ Fin V.numComponents) (r : Fin m → Bool) (s : Set (Fin V.numComponents)),
      ((((spatialLink V).toLink.sublink a.toEmbedding).reorient r).IsotopicB L.toLink) →
        (∃ Δ, IsSpanningDiscFamily L.toLink (a ⁻¹' s) Δ) →
        ∃ Δ, IsSpanningDiscFamily (spatialLink V).toLink s Δ := by
    intro V L a r s h hd
    have h' : ((L.toLink.sublink a.symm.toEmbedding).reorient
        fun k => r (a.symm k)).IsotopicB (spatialLink V).toLink := by
      refine (((h.symm.sublink a.symm.toEmbedding).reorient fun k => r (a.symm k))).trans
        (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun k t => ?_))
      simp only [Knot.Link.reorient_apply, Knot.Link.sublink_apply, Equiv.coe_toEmbedding,
        Knot.Link.flip_flip, Equiv.apply_symm_apply]
    have e : a.symm ⁻¹' (a ⁻¹' s) = s := by
      ext k
      rw [mem_preimage, mem_preimage, a.apply_symm_apply]
    exact e ▸ exists_discs_of_isotopicB hd a.symm _ h'
  have hkeep : ∀ k ∈ t, L'.toLink k = L.toLink k ∧ L'.framing k = L.framing k := fun k hk =>
    hL.2.1 k (ht k hk)
  have hdisc : (∃ Δ, IsSpanningDiscFamily L.toLink t Δ) ↔
      ∃ Δ, IsSpanningDiscFamily L'.toLink t Δ := by
    constructor <;> rintro ⟨Δ, hΔ, hdis⟩
    · refine ⟨Δ, fun k hk => ⟨(hΔ k hk).1, (hΔ k hk).2.1, (hΔ k hk).2.2.1, fun u => ?_⟩, hdis⟩
      rw [(hkeep k hk).1]
      exact (hΔ k hk).2.2.2 u
    · refine ⟨Δ, fun k hk => ⟨(hΔ k hk).1, (hΔ k hk).2.1, (hΔ k hk).2.2.1, fun u => ?_⟩, hdis⟩
      rw [← (hkeep k hk).1]
      exact (hΔ k hk).2.2.2 u
  have ht' : a' ⁻¹' s' = t := by
    ext k
    exact hs k
  have hdot : IsDottable U s ↔
      (∀ k ∈ t, L.framing k = 0) ∧ ∃ Δ, IsSpanningDiscFamily L.toLink t Δ :=
    ⟨fun ⟨h0, hd⟩ => ⟨fun k hk => (hf k).trans (h0 _ hk), exists_discs_of_isotopicB hd a r h⟩,
      fun ⟨h0, hd⟩ => ⟨fun k hk => by
        have := h0 (a.symm k) (show a (a.symm k) ∈ s by rwa [a.apply_symm_apply])
        rwa [hf, a.apply_symm_apply] at this, hback U L a r s h hd⟩⟩
  have hdot' : IsDottable U' s' ↔
      (∀ k ∈ t, L'.framing k = 0) ∧ ∃ Δ, IsSpanningDiscFamily L'.toLink t Δ :=
    ⟨fun ⟨h0, hd⟩ => ⟨fun k hk => (hf' k).trans (h0 _ ((hs k).2 hk)),
      ht' ▸ exists_discs_of_isotopicB hd a' r' h'⟩,
      fun ⟨h0, hd⟩ => ⟨fun k hk => by
        have hk' : a'.symm k ∈ t := ht' ▸ (show a' (a'.symm k) ∈ s' by rwa [a'.apply_symm_apply])
        have := h0 _ hk'
        rwa [hf', a'.apply_symm_apply] at this, hback U' L' a' r' s' h' (ht'.symm ▸ hd)⟩⟩
  refine ⟨?_, fun hU hU' => ?_⟩
  · rw [hdot, hdot', hdisc]
    exact and_congr_left' (forall₂_congr fun k hk => by rw [(hkeep k hk).2])
  let K : KirbyDiagram := ⟨m, L, t, (hdot.1 hU).1, (hdot.1 hU).2⟩
  let K' : KirbyDiagram := ⟨m, L', t, (hdot'.1 hU').1, (hdot'.1 hU').2⟩
  have h1 : (spatialDiagram U s hU).IsIsotopic K := ⟨a, r, h, hf, fun _ => Iff.rfl⟩
  have h2 : K.IsSlide K' :=
    ⟨Equiv.refl _, i, j, (image_id t).symm, Or.inl ⟨fun hm => ht i hm rfl, hL⟩⟩
  have h3 : (spatialDiagram U' s' hU').IsIsotopic K' := ⟨a', r', h', hf', fun k => (hs k).symm⟩
  exact Relation.EqvGen.trans _ K _ (.rel _ _ (Or.inl h1))
    (Relation.EqvGen.trans _ K' _ (.rel _ _ (Or.inr (Or.inl h2)))
      (Relation.EqvGen.symm _ _ (.rel _ _ (Or.inl h3))))

/-- **A band slide of a component without a dot** relates the links. -/
theorem areMoveRelated_of_isBandedAlong {e : Fin U.numComponents ≃ Fin U'.numComponents}
    {i j : Fin U.numComponents} {w : ℝ} {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : U.IsBandedAlong U' e i j w φ) (hi : i ∉ s) (hs : ∀ k, e k ∈ s' ↔ k ∈ s) :
    AreMoveRelated U s U' s' := by
  obtain ⟨L₀, eA, D, c, d, M, f, r, r', hc, hd, ha, hva, hb, hvb, hM, hAL, hBM, -, -⟩ :=
    h.exists_sumLink_via
  obtain ⟨N, M', g, f', hLN, hMM', hslide, -⟩ :=
    SpatialFramedLink.exists_isHandleSlideAt_of_isSumLink hM hc hd ha hva hb hvb
  obtain ⟨hA₁, hA₂⟩ := SpatialFramedLink.isotopicB_reorient_of_isIsotopicVia (hAL.trans hLN)
    eA.symm g (Equiv.ext fun k => congrArg g (eA.apply_symm_apply k))
  obtain ⟨hB₁, hB₂⟩ := SpatialFramedLink.isotopicB_reorient_of_isIsotopicVia (hBM.trans hMM')
    (eA.symm.trans e) f' (Equiv.ext fun k => congrArg f' ((f.symm_apply_apply _).trans
      ((congrArg eA (e.symm_apply_apply _)).trans (eA.apply_symm_apply k))))
  refine areMoveRelated_of_isHandleSlideAt (s' := s') hslide eA.symm (eA.symm.trans e) (r ∘ eA.symm)
    (r' ∘ eA.symm.trans e) ?_ (fun k => (hA₂ k).symm) ?_ (fun k => (hB₂ k).symm) ?_
    fun k => hs _
  · refine ((Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl)).trans
      (hA₁.reorient (r ∘ eA.symm))).trans (Knot.Link.IsotopicB.of_eq ?_)
    exact Knot.Link.reorient_reorient_self _ _
  · refine ((Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl)).trans
      (hB₁.reorient (r' ∘ eA.symm.trans e))).trans (Knot.Link.IsotopicB.of_eq ?_)
    exact Knot.Link.reorient_reorient_self _ _
  · simpa using hi

end HandleCalculus

end
