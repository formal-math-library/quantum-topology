import Canon.FurtherTheory.StolzTeichner.Bordism

/-!
# Pullbacks of functions along germs

## Main definitions

* `FurtherTheory.CSManifold.Germ.IsPullback φ b a`: near the subset the function `a` is the pullback
  of `b` along the germ `φ`.
* `FurtherTheory.Collar.inclGerm`: the inclusion of the core of a collar.

## Main results

* `FurtherTheory.CSManifold.Germ.isPullback_mk`: the pullback along the germ of a morphism.
* `FurtherTheory.CSManifold.Germ.IsPullback.exists_restrict_eq`: near the subset the pullback is
  unique.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

namespace CSManifold

variable {M N : CSManifold.{u}} {A : Set M.space} {B : Set N.space} {U : Opens N.space}
  {b : N.functions U} {V V' : Opens M.space}

/-- Near `A` the function `a` is the pullback of the function `b` along a germ. -/
def Germ.IsPullback (φ : Germ A B) (b : N.functions U) (a : M.functions V) : Prop :=
  ∃ κ, φ = Quot.mk _ κ ∧ ∃ (W : Opens M.space) (h : W ≤ κ.1.domain) (hV : W ≤ V)
    (hU : ∀ x, κ.1.map.comp (M.inclusion h) x ∈ U), A ⊆ W ∧
      (κ.1.map.comp (M.inclusion h)).onOpen U hU b = (M.incl W).onOpen V (fun x => hV x.2) a

/-- The pullback along the inclusion of an open subset is the restriction. -/
theorem onOpen_incl_eq_iff {W : Opens M.space} (hV : W ≤ V) (hV' : W ≤ V') {a : M.functions V}
    {a' : M.functions V'} : (M.incl W).onOpen V (fun x => hV x.2) a =
      (M.incl W).onOpen V' (fun x => hV' x.2) a' ↔ M.restrict hV a = M.restrict hV' a' := by
  have h₁ : subImage (⊤ : Opens W) ≤ W := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have h₂ : W ≤ subImage (⊤ : Opens W) := fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩
  have e₁ : ∀ {V : Opens M.space} (hV : W ≤ V) (a : M.functions V),
      (M.incl W).onOpen V (fun x => hV x.2) a = M.restrict h₁ (M.restrict hV a) := fun hV a =>
    (M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _).symm
  have e₂ : ∀ {V : Opens M.space} (hV : W ≤ V) (a : M.functions V),
      M.restrict h₂ ((M.incl W).onOpen V (fun x => hV x.2) a) = M.restrict hV a := fun hV a =>
    (M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _)
  exact ⟨fun h => (e₂ hV a).symm.trans ((congrArg _ h).trans (e₂ hV' a')),
    fun h => (e₁ hV a).trans ((congrArg _ h).trans (e₁ hV' a').symm)⟩

theorem map_comp_inclusion (κ : LocalHom M N) {W W' : Opens M.space} (hW : W' ≤ W)
    (h : W ≤ κ.domain) : (κ.map.comp (M.inclusion h)).comp (M.inclusion hW) =
      κ.map.comp (M.inclusion (hW.trans h)) :=
  (Hom.comp_assoc _ _ _).trans (congrArg κ.map.comp (inclusion_comp_inclusion hW h))

/-- If a local morphism pulls a function back to another one on an open set, then it does so on
smaller ones. -/
theorem onOpen_inclusion_eq (κ : LocalHom M N) {W W' : Opens M.space} (hW : W' ≤ W)
    (h : W ≤ κ.domain) (hV : W ≤ V) (hU : ∀ x, κ.map.comp (M.inclusion h) x ∈ U)
    {a : M.functions V} (e : (κ.map.comp (M.inclusion h)).onOpen U hU b =
      (M.incl W).onOpen V (fun x => hV x.2) a) :
    (κ.map.comp (M.inclusion (hW.trans h))).onOpen U (fun x => hU ⟨x.1, hW x.2⟩) b =
      (M.incl W').onOpen V (fun x => hV (hW x.2)) a := by
  have key : ∀ (P : CSManifold.{u}) (O : Opens P.space) (c : P.functions O) (g : Hom (M.sub W) P)
      (g' : Hom (M.sub W') P) (hg : ∀ x, g x ∈ O) (hg' : ∀ x, g' x ∈ O),
      g.comp (M.inclusion hW) = g' →
        g'.onOpen O hg' c = (M.inclusion hW).onGlobal (g.onOpen O hg c) := by
    rintro P O c g _ hg hg' rfl
    exact g.onOpen_comp O hg _ c
  exact (key N U b _ _ hU _ (map_comp_inclusion κ hW h)).trans ((congrArg _ e).trans
    (key M V a (M.incl W) _ (fun x => hV x.2) _ (incl_comp_inclusion hW)).symm)

namespace Germ

theorem isPullback_mk {κ : {φ : LocalHom M N // A ⊆ φ.domain ∧ φ.image A ⊆ B}}
    {a : M.functions V} : IsPullback (Quot.mk _ κ : Germ A B) b a ↔
      ∃ (W : Opens M.space) (h : W ≤ κ.1.domain) (hV : W ≤ V)
        (hU : ∀ x, κ.1.map.comp (M.inclusion h) x ∈ U), A ⊆ W ∧
          (κ.1.map.comp (M.inclusion h)).onOpen U hU b =
            (M.incl W).onOpen V (fun x => hV x.2) a := by
  refine ⟨?_, fun h => ⟨κ, rfl, h⟩⟩
  rintro ⟨κ', e, W, h, hV, hU, hA, hab⟩
  obtain ⟨W', h₁, h₂, hA', e⟩ := mk_eq_mk_iff.1 e
  have hW : W ⊓ W' ≤ W := inf_le_left
  have hW' : W ⊓ W' ≤ W' := inf_le_right
  have e' : κ'.1.map.comp (M.inclusion (hW.trans h)) = κ.1.map.comp (M.inclusion (hW'.trans h₁)) :=
    (map_comp_inclusion κ'.1 hW' h₂).symm.trans
      ((congrArg (Hom.comp · (M.inclusion hW')) e.symm).trans (map_comp_inclusion κ.1 hW' h₁))
  have key : ∀ (g g' : Hom (M.sub (W ⊓ W')) N) (hg : ∀ x, g x ∈ U), g = g' →
      ∃ hg' : ∀ x, g' x ∈ U, g'.onOpen U hg' b = g.onOpen U hg b := by
    rintro g _ hg rfl
    exact ⟨hg, rfl⟩
  obtain ⟨hU', e'⟩ := key _ _ (fun x => hU ⟨x.1, hW x.2⟩) e'
  exact ⟨W ⊓ W', hW'.trans h₁, hW.trans hV, hU', subset_inter hA hA',
    e'.trans (onOpen_inclusion_eq κ'.1 hW h hV hU hab)⟩

theorem onOpen_comp_inclusion_eq_iff {g : Hom M N} (hU : ∀ x, g x ∈ U)
    (hU' : ∀ x, (LocalHom.ofHom g).map.comp (M.inclusion le_rfl) x ∈ U) {a : M.functions ⊤} :
    ((LocalHom.ofHom g).map.comp (M.inclusion le_rfl)).onOpen U hU' b =
      (M.incl ⊤).onOpen ⊤ (fun _ => trivial) a ↔ g.onOpen U hU b = a := by
  have key : ∀ (k : Hom (M.sub ⊤) N) (hk : ∀ x, k x ∈ U), g.comp (M.incl ⊤) = k →
      (k.onOpen U hk b = (M.incl ⊤).onOpen ⊤ (fun _ => trivial) a ↔ g.onOpen U hU b = a) := by
    rintro _ hk rfl
    rw [g.onOpen_comp U hU]
    refine (onOpen_incl_eq_iff le_rfl le_rfl).trans ?_
    rw [M.restrict_refl, M.restrict_refl]
  exact key _ _ (congrArg g.comp (incl_comp_inclusion le_rfl)).symm

/-- The pullback of a function along the germ of a morphism that is defined everywhere. -/
theorem isPullback_onOpen {g : Hom M N}
    {h : A ⊆ ((LocalHom.ofHom g).domain : Set M.space) ∧ (LocalHom.ofHom g).image A ⊆ B}
    (hU : ∀ x, g x ∈ U) : IsPullback (Quot.mk _ ⟨.ofHom g, h⟩ : Germ A B) b (g.onOpen U hU b) :=
  ⟨_, rfl, ⊤, le_rfl, le_rfl, fun x => hU x.1, fun _ _ => trivial,
    (onOpen_comp_inclusion_eq_iff hU _).2 rfl⟩

theorem isPullback_ofHom {g : Hom M N}
    {h : univ ⊆ ((LocalHom.ofHom g).domain : Set M.space) ∧ (LocalHom.ofHom g).image univ ⊆ B}
    {a : M.functions ⊤} : IsPullback (Quot.mk _ ⟨.ofHom g, h⟩ : Germ univ B) b a ↔
      ∃ hU : ∀ x, g x ∈ U, g.onOpen U hU b = a := by
  refine isPullback_mk.trans ⟨?_, ?_⟩
  · rintro ⟨W, hW, hV, hU, hA, h⟩
    obtain rfl : W = ⊤ := top_le_iff.1 fun x _ => hA trivial
    exact ⟨fun x => hU ⟨x, trivial⟩, (onOpen_comp_inclusion_eq_iff _ hU).1 h⟩
  · rintro ⟨hU, rfl⟩
    exact isPullback_mk.1 (isPullback_onOpen hU)

/-- Two pullbacks of a function along a germ agree near the subset. -/
theorem IsPullback.exists_restrict_eq {φ : Germ A B} {a : M.functions V} {a' : M.functions V'}
    (h : φ.IsPullback b a) (h' : φ.IsPullback b a') :
    ∃ (W : Opens M.space) (hV : W ≤ V) (hV' : W ≤ V'), A ⊆ W ∧
      M.restrict hV a = M.restrict hV' a' := by
  obtain ⟨κ, rfl, W, hκ, hV, hU, hA, e⟩ := h
  obtain ⟨W', hκ', hV', hU', hA', e'⟩ := isPullback_mk.1 h'
  have hW : W ⊓ W' ≤ W := inf_le_left
  have hW' : W ⊓ W' ≤ W' := inf_le_right
  exact ⟨W ⊓ W', hW.trans hV, hW'.trans hV', subset_inter hA hA', (onOpen_incl_eq_iff _ _).1
    ((onOpen_inclusion_eq κ.1 hW hκ hV hU e).symm.trans
      (onOpen_inclusion_eq κ.1 hW' hκ' hV' hU' e'))⟩

/-- Pullbacks along germs that are defined everywhere are unique. -/
theorem IsPullback.unique {φ : Germ (univ : Set M.space) B} {a a' : M.functions ⊤}
    (h : φ.IsPullback b a) (h' : φ.IsPullback b a') : a = a' := by
  obtain ⟨W, hV, hV', hA, e⟩ := h.exists_restrict_eq h'
  obtain rfl : W = ⊤ := top_le_iff.1 fun x _ => hA trivial
  rwa [M.restrict_refl, M.restrict_refl] at e

end Germ

end CSManifold

/-- The inclusion of the core of a collar, as a germ. -/
def Collar.inclGerm {S : CSManifold.{u}} (Y : Collar S) :
    Germ (univ : Set Y.core.space) (range Y.incl) :=
  Quot.mk _ ⟨.ofHom Y.incl, fun _ _ => trivial, by rintro _ ⟨x, -, rfl⟩; exact ⟨x.1, rfl⟩⟩

end FurtherTheory

end
