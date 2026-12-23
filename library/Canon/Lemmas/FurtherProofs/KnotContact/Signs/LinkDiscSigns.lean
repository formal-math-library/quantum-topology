/-
The discs of links and of cobordisms with given ends have signs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismGluing
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.LinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearDiscSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TameTargets

/-!
# Signs of the discs of links and of cobordisms

The regular discs of a link, and those of a cobordism, with given ends have signs when they are
oriented by solutions of their linearised equations.  The signs are constant when the discs
converge.

## Main results

* `KnotContact.HasMorseLinkChords.hasRegularDiscs`,
  `KnotContact.Cobordism.hasRegularDiscs`: the discs with given ends in a setting of gluing.
* `KnotContact.HasMorseLinkChords.hasDiscSigns`, `KnotContact.Cobordism.hasDiscSigns`

Role: lemma.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {k n : ℕ} {top : EndOperator} {E : Fin k → EndOperator} {R δ : ℝ} {P : Phase → Phase}

section Link

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {a : LinkChord K p}
  {b : Fin k → LinkChord K p} {s : Fin k → Bool} (h : HasMorseLinkChords K p)
  (hJ : IsAdmissible J)
  (hreg : ∀ {x u}, IsDisc (conormalCone K ∪ fibreCone p) J x u (a.cylinder false)
    (fun i => (b i).cylinder (s i)) → ((linkTarget K p J).problem x u (a.radial J)).IsRegular)
  (hn : (n : ℤ) = a.degree + 2 + ∑ i, if s i then ((b i).degree : ℤ) else -(b i).degree)
  (htop : IsCapping J a top)
  (hE : ∀ i, bif s i then IsCocapping J (b i) (E i) else IsCapping J (b i) (E i))

include h hJ hreg hn htop hE

/-- The regular discs of a link with given ends in a setting of gluing. -/
theorem HasMorseLinkChords.hasRegularDiscs
    (hG : IsGluingSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
      (chordCylinders (conormalCone K ∪ fibreCone p)) P δ)
    (hdisc : ∀ x u, StrictMono x → (IsDisc (conormalCone K ∪ fibreCone p) J x u (a.cylinder false)
        (fun i => (b i).cylinder (s i)) ↔
      IsEndDisc ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R (chordCylinders _) x
        (.ofLinkChord a, false) (fun i => (.ofLinkChord (b i), s i)) u)) :
    (linkTarget K p J).HasRegularDiscs (cylindricalTargets J) ⟨J, fun x => ‖x.2‖⁻¹⟩
      (conormalCone K ∪ fibreCone p) R (chordCylinders _) P δ (.ofLinkChord a, false)
      (fun i => (.ofLinkChord (b i), s i)) (a.cylinder false) (fun i => (b i).cylinder (s i))
      (a.radial J) top E (fun e => e.elim (a.growth false) fun i => (b i).growth (s i)) n := {
  hG with
  mem := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  isTame := isTame_linkTarget hJ.1 h.notMem
  acs_eq := rfl
  ker_eq := fun _ hy => hG.isRetraction.ker_fderiv_eq h.notMem hy
  isCap_top := htop.isCap h
  isCap := fun i => ⟨_, (h.isCap (hE i)).1⟩
  index_eq := h.index_eq hn htop hE
  isDisc_iff := fun hx => hdisc _ _ hx
  hasInvariantEnds := fun hu => IsDisc.hasInvariantEnds (T := linkTarget K p J) hu rfl hJ.1
    subset_rfl (fun _ _ => rfl) h.notMem
  hasIndex := fun hu => hn ▸ IsDisc.hasIndex (T := linkTarget K p J) rfl hJ.1 subset_rfl
    (fun _ _ => rfl) h hu
  isRegular := hreg
  hasEnds := fun hu => IsDisc.hasEnds (T := linkTarget K p J) rfl subset_rfl (fun _ _ => rfl) h
    hu htop hE }

/-- **The discs of a link with given ends have signs**, if they are regular. -/
theorem HasMorseLinkChords.hasDiscSigns :
    (linkTarget K p J).HasDiscSigns (conormalCone K ∪ fibreCone p) (a.cylinder false)
      (fun i => (b i).cylinder (s i)) (a.radial J) top E n := by
  obtain ⟨R₀, hR₀⟩ := h.exists_isDisc_iff hJ
  obtain ⟨P, R₁, hR₁⟩ := hJ.exists_isGluingSetting h
  obtain ⟨δ, hG⟩ := hR₁ (max R₀ R₁) (le_max_right _ _)
  exact (h.hasRegularDiscs hJ hreg hn htop hE hG
    fun x u => (hR₀ (max R₀ R₁) (le_max_left _ _)).2 x u a b s).hasDiscSigns

end Link

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hC : C.IsShort) (hJ₀ : IsAdmissible J₀) (hJ₁ : IsAdmissible J₁)
  (h₀ : HasMorseLinkChords K₀ p₀) (h₁ : HasMorseLinkChords K₁ p₁)
  {a : LinkChord K₁ p₁} {b : Fin k → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁}
  (hreg : ∀ {x u}, IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
    (fun i => C.endCylinder (b i)) → (C.target.problem x u (a.radial J₁)).IsRegular)
  (hn : (n : ℤ) = a.degree + 2 +
    ∑ i, (b i).elim (fun c => -(c.degree : ℤ)) fun c => (c.degree : ℤ))
  (htop : IsCapping J₁ a top)
  (hE : ∀ i, (b i).elim (fun c => IsCapping J₀ c (E i)) fun c => IsCocapping J₁ c (E i))

include hC hJ₀ hJ₁ h₀ h₁ hreg hn htop hE

/-- The regular discs of a cobordism with given ends in a setting of gluing. -/
theorem hasRegularDiscs {f : Phase → ℝ} {κ : ℝ}
    (hG : IsGluingSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) P δ)
    (hdisc : ∀ x u, StrictMono x → (IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u
        (C.upperCylinder a false) (fun i => C.endCylinder (b i)) ↔
      IsEndDisc ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) x
        (.inr (.ofLinkChord a, false)) (fun i => (b i).elim (fun b => .inl (.ofLinkChord b, false))
          fun a => .inr (.ofLinkChord a, true)) u)) :
    C.target.HasRegularDiscs (cobordismTargets C f κ) ⟨C.acs, f⟩
      (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) P δ
      (.inr (.ofLinkChord a, false)) (fun i => (b i).elim (fun b => .inl (.ofLinkChord b, false))
        fun a => .inr (.ofLinkChord a, true))
      (C.upperCylinder a false) (fun i => C.endCylinder (b i)) (a.radial J₁) top E
      (fun e => e.elim (a.growth false) fun i =>
        (b i).elim (LinkChord.growth · false) (LinkChord.growth · true)) n := by
  obtain ⟨V₀⟩ := nonempty_linkField h₀.notMem
  exact {
    hG with
    mem := .inr (.inr ⟨1, one_pos, Target.scale_one _ ▸ .refl _⟩)
    isTame := C.isTame_target hC hJ₀.1 hJ₁.1 h₀.notMem
    acs_eq := rfl
    ker_eq := fun _ hy => (hG.isRetraction.ker_fderiv_eq h₀.notMem hy).trans
      (SetLike.coe_injective ((V₀.range_linkFrame hy).trans (C.range_boundary V₀ hC hy).symm))
    isCap_top := htop.isCap h₁
    isCap := fun i => ⟨_, (isCap_elim h₀ h₁ (hE i)).1⟩
    index_eq := index_eq h₀ h₁ hn htop hE
    isDisc_iff := fun hx => hdisc _ _ hx
    hasInvariantEnds := fun {x u} hu =>
      Disc.hasInvariantEnds ⟨k, x, u, a, b, hu⟩ hC hJ₀.1 hJ₁.1 h₀.notMem
    hasIndex := fun {x u} hu => hn ▸ Disc.hasIndex ⟨k, x, u, a, b, hu⟩ hC hJ₀.1 hJ₁.1 h₀ h₁
    isRegular := hreg
    hasEnds := fun hu => C.hasEnds hC h₀ h₁ hu htop hE }

/-- **The discs of a cobordism with given ends have signs**, if they are regular. -/
theorem hasDiscSigns : C.target.HasDiscSigns (conormalCone K₀ ∪ fibreCone p₀)
    (C.upperCylinder a false) (fun i => C.endCylinder (b i)) (a.radial J₁) top E n := by
  obtain ⟨κ, hκ⟩ := exists_gt C.ratio
  obtain ⟨f, A₀, A₁, hf⟩ := exists_isTwoEnded C hJ₀.1 hJ₁.1 hκ
  obtain ⟨R₀, hR₀⟩ := exists_isSetting_cobordismTargets C hJ₀.1 hJ₁.1 h₀ h₁ hκ hf
  obtain ⟨R₁, hR₁⟩ := exists_isDisc_iff_isEndDisc C hJ₀.1 hJ₁.1 h₀ h₁ hf
  obtain ⟨R₂, hR₂⟩ := C.exists_isConfined hJ₀ hJ₁
  obtain ⟨R, hR⟩ : ∃ R, R₀ ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R :=
    ⟨max R₀ (max R₁ R₂), by simp⟩
  have hS := hR₀ R hR.1
  obtain ⟨P, δ, hG⟩ := C.exists_isGluingSetting hJ₀.1 hJ₁.1 h₀ h₁ hS (hR₂ R hR.2.2 f κ hS)
  exact (C.hasRegularDiscs hC hJ₀ hJ₁ h₀ h₁ hreg hn htop hE hG
    fun x u => hR₁ R hR.2.1 x u a b).hasDiscSigns

end Cobordism

end KnotContact

end
