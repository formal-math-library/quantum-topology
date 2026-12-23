/-
Stacks of framed links in the two thickenings of a surface.
-/
import Canon.Bridge.Proofs.Skein.ThickeningStack
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Skein.RogerYang

/-!
# Two notions of the stack of framed links

`Canon.FramedLink.stack` puts a framed link of `F × (0, 1)`, given by closed curves with a vector
field, above a second one.  `Skein.RogerYang.Link.stack` puts a link of `F × ℝ`, swept out by bands,
above a second one.  On a surface without punctures the latter links have no arcs and are the
framed links of `F × ℝ`.  The change of height `s ↦ log (s / (1 - s))` carries `F × (0, 1)` to
`F × ℝ`.  Under it, thickenings of two links have a stack that is isotopic to the thickening of the
stack.

## Main definitions and results

* `Published2.Links.FramedLink.linkEquiv`: links of a surface without punctures are framed links.
* `Published2.Links.FramedLink.isotopicB_linkEquiv_iff`: their isotopies are isotopies of bands.
* `Published2.Links.FramedLink.isotopicB_stack`: the stacks agree up to isotopy.
* `Published2.Links.FramedLink.linkClass_stack`: the same for links of a surface without punctures.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLink

open _root_.Skein _root_.Skein.OtherBridge

section Thickening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The framed link `K` of `F × ℝ` **thickens over the line** the framed link `L` of `F × (0, 1)`:
the annuli of `K` thicken the curves of `L`, carried from `F × (0, 1)` to `F × ℝ` by the change of
height `s ↦ log (s / (1 - s))`. -/
def ThickensOverLine (K : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ))
    (L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) : Prop :=
  Thickens K (L.map contMDiff_fromThickening fromThickening_injective
    injective_mfderiv_fromThickening)

variable [FiniteDimensional ℝ E] [T2Space F] [BoundarylessManifold I F]

/-- Every framed link of `F × (0, 1)` is thickened over the line. -/
theorem exists_thickensOverLine
    (L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) :
    ∃ K : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ), ThickensOverLine K L :=
  exists_thickens _

/-- **The two stacks agree.**  If `K₁` and `K₂` thicken `L₁` and `L₂` over the line, and `K`
thickens the stack of `L₁` above `L₂`, then `K` is isotopic to the stack of `K₁` above `K₂`. -/
theorem isotopicB_stack {L₁ L₂ : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    {K₁ K₂ K : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)} (h₁ : ThickensOverLine K₁ L₁)
    (h₂ : ThickensOverLine K₂ L₂) (h : ThickensOverLine K (L₁.stack L₂)) :
    K.IsotopicB (K₁.stack K₂) := by
  refine Quotient.exact (s := FramedLink.isotopySetoid (I.prod 𝓘(ℝ)) (F × ℝ)) ?_
  rw [← h.linkClass_eq, ← LinkClass.mk_mul_mk, ← h₁.linkClass_eq, ← h₂.linkClass_eq]
  exact thickeningClass_stack L₁ L₂

end Thickening

section Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Without punctures there are no arcs. -/
private theorem isEmpty_arcs {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : RogerYang.IsLinkParam ∅ c a) : IsEmpty (Fin m) :=
  ⟨fun j => ((h.2.2.2.2.2.1 j (0, 0) (by simp [bandRect])).2 (.inl rfl) : _ ∈ (∅ : Set F))⟩

/-- Bands alone parametrise a link of a surface without punctures. -/
private theorem isLinkParam_of_isBandFamily {n m : ℕ} [IsEmpty (Fin m)]
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c) : RogerYang.IsLinkParam ∅ c a :=
  ⟨h, fun _ _ => id, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    by simp [arcBandSet]⟩

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- Without arcs the points of a system of bands are those of the closed bands. -/
private theorem bandSystemSet_eq {n m : ℕ} [IsEmpty (Fin m)] (c : Fin n → ℝ × ℝ → F × ℝ)
    (a : Fin m → ℝ × ℝ → F × ℝ) : bandSystemSet c a = bandSet c := by
  simp [bandSystemSet, arcBandSet]

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- A link of a surface without punctures, in the sense of Roger and Yang, is the same as a framed
link of the thickened surface. -/
def linkEquiv : RogerYang.Link (∅ : Set F) ≃
    _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) where
  toFun L := ⟨L.1, by
    obtain ⟨n, m, c, a, h, hL⟩ := L.2
    have := isEmpty_arcs h
    exact ⟨n, c, h.1, hL.trans (bandSystemSet_eq c a)⟩⟩
  invFun K := ⟨K, by
    obtain ⟨n, b, hb, hK⟩ := K.exists_bands
    exact ⟨n, 0, b, fun j => j.elim0, isLinkParam_of_isBandFamily hb,
      hK.trans (bandSystemSet_eq b _).symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence keeps the set of points. -/
@[simp]
theorem coe_linkEquiv (L : RogerYang.Link (∅ : Set F)) : (linkEquiv L : Set (F × ℝ)) = L.1 :=
  rfl

/-- The equivalence takes stacks to stacks. -/
theorem linkEquiv_stack (L₁ L₂ : RogerYang.Link (∅ : Set F)) :
    linkEquiv (L₁.stack L₂) = (linkEquiv L₁).stack (linkEquiv L₂) :=
  rfl

/-- Isotopies of links of a surface without punctures are isotopies of bands. -/
theorem isotopicB_linkEquiv_iff (L L' : RogerYang.Link (∅ : Set F)) :
    L.IsotopicB L' ↔ (linkEquiv L).BandIsotopic (linkEquiv L') := by
  constructor
  · rintro ⟨n, m, c, a, ⟨hc, -⟩, hP, h0, h1⟩
    have := isEmpty_arcs (hP 0 ⟨le_rfl, zero_le_one⟩)
    exact ⟨n, c, hc, fun u hu => (hP u hu).1, h0.trans (bandSystemSet_eq _ _),
      h1.trans (bandSystemSet_eq _ _)⟩
  · rintro ⟨n, c, hc, hb, h0, h1⟩
    exact ⟨n, 0, c, fun _ j => j.elim0, ⟨hc, fun j => j.elim0⟩,
      fun u hu => isLinkParam_of_isBandFamily (hb u hu), h0.trans (bandSystemSet_eq _ _).symm,
      h1.trans (bandSystemSet_eq _ _).symm⟩

/-- Links of a surface without punctures have one class exactly when they are isotopic as framed
links of the thickened surface. -/
theorem linkClass_mk_eq_iff (L L' : RogerYang.Link (∅ : Set F)) :
    RogerYang.LinkClass.mk L = RogerYang.LinkClass.mk L' ↔
      (linkEquiv L).IsotopicB (linkEquiv L') := by
  refine (Quot.eq (r := RogerYang.Link.IsotopicB (V := (∅ : Set F)))).trans ?_
  constructor
  · intro h
    induction h with
    | rel x y h => exact .rel _ _ ((isotopicB_linkEquiv_iff x y).1 h)
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro h
    obtain ⟨K, hK⟩ : ∃ K, K = linkEquiv L := ⟨_, rfl⟩
    obtain ⟨K', hK'⟩ : ∃ K', K' = linkEquiv L' := ⟨_, rfl⟩
    rw [← hK, ← hK'] at h
    rw [← linkEquiv.symm_apply_apply L, ← linkEquiv.symm_apply_apply L', ← hK, ← hK']
    clear hK hK'
    induction h with
    | rel x y h => exact .rel _ _ ((isotopicB_linkEquiv_iff _ _).2 h)
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **The two stacks agree.**  Let `K₁` and `K₂` be links of a surface without punctures and without
boundary, in the sense of Roger and Yang, that thicken the framed links `L₁` and `L₂` of
`F × (0, 1)`.  Then a link that thickens the stack of `L₁` above `L₂` has the isotopy class of the
stack of `K₁` above `K₂`. -/
theorem linkClass_stack {L₁ L₂ : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    {K₁ K₂ K : RogerYang.Link (∅ : Set F)} (h₁ : ThickensOverLine (linkEquiv K₁) L₁)
    (h₂ : ThickensOverLine (linkEquiv K₂) L₂)
    (h : ThickensOverLine (linkEquiv K) (L₁.stack L₂)) :
    RogerYang.LinkClass.mk K = RogerYang.LinkClass.mk (K₁.stack K₂) :=
  (linkClass_mk_eq_iff _ _).2 (isotopicB_stack h₁ h₂ h)

end Surface

end Published2.Links.FramedLink
