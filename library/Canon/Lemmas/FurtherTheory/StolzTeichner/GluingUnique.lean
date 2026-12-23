import Canon.Lemmas.FurtherTheory.StolzTeichner.Cancel
import Canon.Lemmas.FurtherTheory.StolzTeichner.InverseGerm

/-!
# Glued bordisms are unique

## Main results

* `FurtherTheory.Bordism.IsGluing.existsUnique`: a glued bordism is a pushout.
* `FurtherTheory.Bordism.IsGluing.existsUnique_map`: two bordisms that are glued from the same
  bordisms are isomorphic by exactly one compatible map.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace FurtherTheory

open CSManifold

namespace CSManifold.LocalHom

variable {L M P : CSManifold.{0}}

/-- A morphism after one that is defined on an open subset. -/
theorem agreeNear_ofHom {s : Hom M P} {φ : LocalHom L M} {f : Hom L P}
    (e : s.comp φ.map = f.comp (L.incl φ.domain)) {A : Set L.space} (hA : A ⊆ φ.domain) :
    ((ofHom s).comp φ).AgreeNear A (ofHom f) := by
  refine ⟨φ.domain, fun x hx => mem_domain_comp.2 ⟨hx, trivial⟩, le_top, hA, ?_⟩
  refine (comp_map_comp_inclusion (ofHom s) φ _ le_rfl fun _ => trivial).trans ?_
  refine (congrArg s.comp (incl_comp_lift (φ.map.comp (L.inclusion le_rfl)) (U := ⊤)
    fun _ => trivial)).trans ((congrArg (Hom.comp · (L.inclusion le_rfl)) e).trans ?_)
  exact congrArg f.comp ((incl_comp_inclusion le_rfl).trans (incl_comp_inclusion le_top).symm)

/-- The restriction of a morphism to a smaller open subset, on this subset. -/
theorem agreeNear_restrict (κ : LocalHom L P) {X : Opens L.space} (hX : X ≤ κ.domain)
    {A : Set L.space} (hA : A ⊆ X) :
    ((ofHom (κ.map.comp (L.inclusion hX))).comp (toSub X)).AgreeNear A κ := by
  refine ⟨X, fun x hx => mem_domain_comp.2 ⟨hx, trivial⟩, hX, hA, ?_⟩
  refine (comp_map_comp_inclusion (ofHom _) (toSub X) _ le_rfl fun _ => trivial).trans ?_
  refine (congrArg (κ.map.comp (L.inclusion hX)).comp (incl_comp_lift (L.inclusion le_rfl) (U := ⊤)
    fun _ => trivial)).trans ?_
  exact congrArg κ.map.comp (inclusion_comp_inclusion le_rfl hX)

theorem restrict_comp_toSub (κ : LocalHom M P) {X : Opens M.space} (hX : X ≤ κ.domain)
    (φ : LocalHom L M) {N : Opens L.space} (h : N ≤ ((toSub X).comp φ).domain)
    (h' : N ≤ (κ.comp φ).domain) :
    (κ.map.comp (M.inclusion hX)).comp (((toSub X).comp φ).map.comp (L.inclusion h)) =
      (κ.comp φ).map.comp (L.inclusion h') := by
  have hφ : N ≤ φ.domain := fun x hx => (mem_domain_comp.1 (h hx)).1
  have hN : ∀ x, φ.map.comp (L.inclusion hφ) x ∈ X := fun x => (mem_domain_comp.1 (h x.2)).2
  refine (congrArg (κ.map.comp (M.inclusion hX)).comp
    (comp_map_comp_inclusion (toSub X) φ h hφ hN)).trans ?_
  exact (congrArg κ.map.comp (inclusion_comp_lift _ hX hN)).trans
    (comp_map_comp_inclusion κ φ h' hφ fun x => hX (hN x)).symm

end CSManifold.LocalHom

variable {S : CSManifold.{0}}

/-- An isometry that is defined on an open subset has a section near each point of its image. -/
theorem EuclideanFamily.IsIsometry.exists_section {Y' Y : EuclideanFamily S}
    {κ : LocalHom Y'.total Y.total} (h : IsIsometry (.id S) Y' Y κ) {W : Opens Y'.total.space}
    (hW : W ≤ κ.domain) {a : Y'.total.space} (ha : a ∈ W) :
    ∃ (O : Opens Y.total.space) (σ : Hom (Y.total.sub O) (Y'.total.sub W)),
      κ.map ⟨a, hW ha⟩ ∈ O ∧ (κ.map.comp (Y'.total.inclusion hW)).comp σ = Y.total.incl O := by
  obtain ⟨V, haV, O, hO⟩ := (h.restrict hW).exists_isIsoOnto ⟨a, ha⟩
  obtain ⟨σ, hσ, -⟩ := hO.2 _ (Y.total.incl O) fun z => z.2
  exact ⟨O, ((Y'.total.sub W).incl V).comp σ, hO.1 ⟨_, haV⟩, hσ⟩

/-- A morphism is its composite with another one after a section of this. -/
theorem LocalHom.exists_eq_comp_section {L M P : CSManifold.{0}} {χ : LocalHom M P}
    {κ : LocalHom L M} {W : Opens L.space} {hW : W ≤ κ.domain} {O : Opens M.space}
    {σ : Hom (M.sub O) (L.sub W)} (hσ : (κ.map.comp (L.inclusion hW)).comp σ = M.incl O)
    (h : W ≤ (χ.comp κ).domain) : ∃ hO : O ≤ χ.domain,
      χ.map.comp (M.inclusion hO) = ((χ.comp κ).map.comp (L.inclusion h)).comp σ := by
  have hκ : ∀ y, κ.map.comp (L.inclusion hW) y ∈ χ.domain := fun y =>
    (LocalHom.mem_domain_comp.1 (h y.2)).2
  have hO : O ≤ χ.domain := fun x hx =>
    (congrArg (fun k : Hom (M.sub O) M => k ⟨x, hx⟩ ∈ χ.domain) hσ).mp (hκ _)
  have e : M.inclusion hO = ((κ.map.comp (L.inclusion hW)).lift hκ).comp σ := incl_comp_injective
    ((incl_comp_inclusion hO).trans (hσ.symm.trans (congrArg (Hom.comp · σ)
      (incl_comp_lift _ hκ)).symm))
  exact ⟨hO, (congrArg χ.map.comp e).trans (congrArg (Hom.comp · σ)
    (LocalHom.comp_map_comp_inclusion χ κ h hW hκ)).symm⟩

/-- Two isometric germs whose images cover a set are jointly epimorphic. -/
theorem Germ.ext_of_cover {Y₁ Y₂ Y : EuclideanFamily S} {P : CSManifold.{0}}
    {A₁ : Set Y₁.total.space} {A₂ : Set Y₂.total.space} {B : Set Y.total.space} {C : Set P.space}
    {g₁ : Germ A₁ B} {g₂ : Germ A₂ B} (h₁ : EuclideanFamily.IsIsometricGerm (.id S) Y₁ Y g₁)
    (h₂ : EuclideanFamily.IsIsometricGerm (.id S) Y₂ Y g₂)
    (h : ∀ b, b ∈ range g₁.toFun ∨ b ∈ range g₂.toFun) {φ φ' : Germ B C}
    (e₁ : φ.comp g₁ = φ'.comp g₁) (e₂ : φ.comp g₂ = φ'.comp g₂) : φ = φ' := by
  obtain ⟨χ, rfl⟩ := Quot.exists_rep φ
  obtain ⟨χ', rfl⟩ := Quot.exists_rep φ'
  have key {Y' : EuclideanFamily S} {A : Set Y'.total.space} {g : Germ A B}
      (hg : EuclideanFamily.IsIsometricGerm (.id S) Y' Y g)
      (e : Germ.comp (Quot.mk _ χ : Germ B C) g = Germ.comp (Quot.mk _ χ') g) {x : B}
      (hx : x ∈ range g.toFun) : χ.1.AgreeNear {x.1} χ'.1 := by
    obtain ⟨κ, rfl, hκ⟩ := hg
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨W, hW, hW', hAW, e⟩ := Germ.mk_eq_mk_iff.1 e
    obtain ⟨O, σ, hO, hσ⟩ := hκ.exists_section (fun y hy => (LocalHom.mem_domain_comp.1 (hW hy)).1)
      (hAW a.2)
    obtain ⟨h, eh⟩ := LocalHom.exists_eq_comp_section hσ hW
    obtain ⟨h', eh'⟩ := LocalHom.exists_eq_comp_section hσ hW'
    exact ⟨O, h, h', singleton_subset_iff.2 hO, eh.trans
      ((congrArg (Hom.comp · σ) e).trans eh'.symm)⟩
  exact Quot.sound (LocalHom.agreeNear_of_forall fun x hx =>
    (h ⟨x, hx⟩).elim (key h₁ e₁) (key h₂ e₂))

namespace Bordism

variable {Y₀ Y₁ Y₂ : Collar S} {B₁ : Bordism Y₀ Y₁} {B₂ : Bordism Y₁ Y₂}

/-- Isometries of the two families that agree on the collar in the middle are glued. -/
theorem IsPasted.exists_isometry {M : EuclideanFamily S} {φ : LocalHom B₁.surface.total M.total}
    {ψ : LocalHom B₂.surface.total M.total} {N : Opens Y₁.total.space} (h : IsPasted B₁ B₂ φ ψ N)
    {Z : EuclideanFamily S} (f : EuclideanFamily.Isometry (.id S) B₁.surface Z)
    (g : EuclideanFamily.Isometry (.id S) B₂.surface Z) (h₁ : N ≤ B₁.target.domain)
    (h₂ : N ≤ B₂.source.domain)
    (e : f.map.comp (B₁.target.map.comp (Y₁.total.inclusion h₁)) =
      g.map.comp (B₂.source.map.comp (Y₁.total.inclusion h₂))) :
    ∃ s : EuclideanFamily.Isometry (.id S) M Z,
      s.map.comp φ.map = f.map.comp (B₁.surface.total.incl φ.domain) ∧
        s.map.comp ψ.map = g.map.comp (B₂.surface.total.incl ψ.domain) := by
  obtain ⟨s, ⟨hsa, hsb⟩, -⟩ := h.existsUnique_hom f.map g.map h₁ h₂ e
  have hp : Z.proj.comp s = M.proj := by
    refine (h.existsUnique_hom B₁.surface.proj B₂.surface.proj h₁ h₂ ?_).unique ⟨?_, ?_⟩
      ⟨h.isIsometry_left.toIsometry.proj_comp, h.isIsometry_right.toIsometry.proj_comp⟩
    · exact (B₁.isIsometry_target.restrict h₁).proj_comp.trans
        (B₂.isIsometry_source.restrict h₂).proj_comp.symm
    · exact (congrArg Z.proj.comp hsa).trans
        (congrArg (Hom.comp · (B₁.surface.total.incl φ.domain)) f.proj_comp)
    · exact (congrArg Z.proj.comp hsb).trans
        (congrArg (Hom.comp · (B₂.surface.total.incl ψ.domain)) g.proj_comp)
  refine ⟨⟨s, hp, fun c hc d hd m hm hm' => ?_⟩, hsa, hsb⟩
  rcases h.cover m with ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
  · let p := h.isIsometry_left.restrict h.inner_le
    have hpi : Function.Injective p.map := fun x x' e => Subtype.ext
      (congrArg (fun x : φ.domain => x.1) (h.injOn (x₁ := ⟨x.1, h.inner_le x.2⟩) x.2
        (x₂ := ⟨x'.1, h.inner_le x'.2⟩) x'.2 e))
    refine p.isometricAt_of_comp (f.comp (B₁.surface.subIncl B₁.inner)) hpi ?_
      hc hd (x := ⟨x.1, hx⟩) hm hm'
    exact (congrArg (Hom.comp · (B₁.surface.total.inclusion h.inner_le)) hsa).trans
      (congrArg f.map.comp (incl_comp_inclusion h.inner_le))
  · let p := h.isIsometry_right.restrict (le_refl ψ.domain)
    have hpi : Function.Injective p.map := h.injective
    refine p.isometricAt_of_comp (g.comp (B₂.surface.subIncl ψ.domain)) hpi ?_
      hc hd (x := y) hm hm'
    exact (congrArg (Hom.comp · (B₂.surface.total.inclusion le_rfl)) hsb).trans
      (congrArg g.map.comp (incl_comp_inclusion le_rfl))

/-- Isometries that are defined near the cores of two bordisms and agree on the collar in the middle
factor over every bordism that is pasted from small neighbourhoods of the cores. -/
theorem exists_factor {Z : EuclideanFamily S} {C : Set Z.total.space} {h₁ : Germ B₁.core C}
    {h₂ : Germ B₂.core C} (i₁ : EuclideanFamily.IsIsometricGerm (.id S) B₁.surface Z h₁)
    (i₂ : EuclideanFamily.IsIsometricGerm (.id S) B₂.surface Z h₂)
    (e : h₁.comp B₁.outgoing = h₂.comp B₂.incoming) :
    ∃ (X₁ : Opens B₁.surface.total.space) (X₂ : Opens B₂.surface.total.space)
      (U : Opens Y₁.total.space), B₁.core ⊆ X₁ ∧ B₂.core ⊆ X₂ ∧ range Y₁.incl ⊆ U ∧
      ∀ {X₁' : Opens B₁.surface.total.space} {X₂' : Opens B₂.surface.total.space}
        (hX₁ : B₁.core ⊆ X₁') (hX₂ : B₂.core ⊆ X₂') {M : EuclideanFamily S}
        {φ : LocalHom (B₁.sub hX₁).surface.total M.total}
        {ψ : LocalHom (B₂.sub hX₂).surface.total M.total} {N : Opens Y₁.total.space}
        (h : IsPasted (B₁.sub hX₁) (B₂.sub hX₂) φ ψ N), X₁' ≤ X₁ → X₂' ≤ X₂ → N ≤ U →
        ∃ s : Germ h.bordism.core C, EuclideanFamily.IsIsometricGerm (.id S) M Z s ∧
          s.comp (h.inl.comp (B₁.toSub hX₁).onSurface) = h₁ ∧
            s.comp (h.inr.comp (B₂.toSub hX₂).onSurface) = h₂ := by
  obtain ⟨κ₁, rfl, hκ₁⟩ := i₁
  obtain ⟨κ₂, rfl, hκ₂⟩ := i₂
  obtain ⟨U, hU₁, hU₂, hU, e⟩ := Germ.mk_eq_mk_iff.1 e
  refine ⟨κ₁.1.domain, κ₂.1.domain, U, κ₁.2.1, κ₂.2.1, hU,
    fun {X₁ X₂} hX₁ hX₂ {M φ ψ N} h hX₁' hX₂' hN => ?_⟩
  have hN₁ : N ≤ (B₁.sub hX₁).target.domain := fun y hy =>
    (LocalHom.mem_domain_comp.1 (h.agree.choose hy)).1
  have hN₂ : N ≤ (B₂.sub hX₂).source.domain := fun y hy =>
    (LocalHom.mem_domain_comp.1 (h.agree.choose_spec.choose hy)).1
  let f : EuclideanFamily.Isometry (.id S) (B₁.sub hX₁).surface Z := hκ₁.restrict hX₁'
  let g : EuclideanFamily.Isometry (.id S) (B₂.sub hX₂).surface Z := hκ₂.restrict hX₂'
  obtain ⟨s, hs₁, hs₂⟩ := h.exists_isometry f g hN₁ hN₂ (by
    refine (κ₁.1.restrict_comp_toSub hX₁' B₁.target hN₁ (hN.trans hU₁)).trans (Eq.trans ?_
      (κ₂.1.restrict_comp_toSub hX₂' B₂.source hN₂ (hN.trans hU₂)).symm)
    have := congrArg (Hom.comp · (Y₁.total.inclusion hN)) e
    exact (congrArg (κ₁.1.comp B₁.target).map.comp (inclusion_comp_inclusion hN hU₁)).symm.trans
      (this.trans (congrArg (κ₂.1.comp B₂.source).map.comp (inclusion_comp_inclusion hN hU₂))))
  have hs : (LocalHom.ofHom s.map).image h.bordism.core ⊆ C := by
    rintro _ ⟨m, hm, rfl⟩
    rcases h.exists_of_mem_remainder hm with ⟨x, ⟨hx, -⟩, e⟩ | ⟨y, hy, e⟩
    · refine κ₁.2.2 ⟨⟨x.1.1, hX₁' x.1.2⟩, (B₁.core_sub hX₁).subset hx, ?_⟩
      exact (congrArg (fun k : Hom _ Z.total => k x) hs₁).symm.trans (congrArg s.map e)
    · refine κ₂.2.2 ⟨⟨y.1.1, hX₂' y.1.2⟩, (B₂.core_sub hX₂).subset hy, ?_⟩
      exact (congrArg (fun k : Hom _ Z.total => k y) hs₂).symm.trans (congrArg s.map e)
  refine ⟨Quot.mk _ ⟨.ofHom s.map, fun _ _ => trivial, hs⟩, ⟨_, rfl, s.isIsometry⟩, ?_, ?_⟩
  · refine (Germ.comp_assoc _ _ _).symm.trans (Quot.sound ?_)
    exact ((LocalHom.agreeNear_ofHom hs₁ h.core_subset_left).comp (.refl _ hX₁)
      (B₁.image_toSub_core hX₁)).trans (κ₁.1.agreeNear_restrict hX₁' hX₁)
  · refine (Germ.comp_assoc _ _ _).symm.trans (Quot.sound ?_)
    exact ((LocalHom.agreeNear_ofHom hs₂ h.core_subset).comp (.refl _ hX₂)
      (B₂.image_toSub_core hX₂)).trans (κ₂.1.agreeNear_restrict hX₂' hX₂)

/-- The map to a neighbourhood of the core is bijective on the core. -/
theorem bijective_toSub (B : Bordism Y₀ Y₁) {X : Opens B.surface.total.space}
    (hX : B.core ⊆ X) : Function.Bijective (B.toSub hX).onSurface.toFun :=
  ⟨fun _ _ e => Subtype.ext (congrArg (fun x : (B.sub hX).core => x.1.1) e),
    fun x => ⟨⟨x.1.1, (B.core_sub hX).subset x.2⟩, rfl⟩⟩

variable {B : Bordism Y₀ Y₂} {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}

/-- A bordism that is glued from neighbourhoods of the cores of two bordisms is glued from these. -/
theorem IsGluing.of_sub {X₁ : Opens B₁.surface.total.space} {X₂ : Opens B₂.surface.total.space}
    {hX₁ : B₁.core ⊆ X₁} {hX₂ : B₂.core ⊆ X₂} {g₁ : Germ (B₁.sub hX₁).core B.core}
    {g₂ : Germ (B₂.sub hX₂).core B.core} (h : IsGluing g₁ g₂) :
    IsGluing (g₁.comp (B₁.toSub hX₁).onSurface) (g₂.comp (B₂.toSub hX₂).onSurface) := by
  refine ⟨⟨h.1.1.comp (B₁.toSub hX₁).isIsometric, h.1.2.comp (B₂.toSub hX₂).isIsometric⟩,
    ⟨(Germ.comp_assoc _ _ _).trans h.2.1.1, (Germ.comp_assoc _ _ _).trans h.2.1.2.1,
      (Germ.comp_assoc _ _ _).trans (h.2.1.2.2.trans
        (Germ.comp_assoc g₂ (B₂.toSub hX₂).onSurface B₂.incoming).symm)⟩, ?_⟩
  have e : (B₁.sub hX₁).outgoing.toFun = (B₁.toSub hX₁).onSurface.toFun ∘ B₁.outgoing.toFun := rfl
  have hb := B₁.bijective_toSub hX₁
  have hu {x : B₁.core} : (B₁.toSub hX₁).onSurface.toFun x ∈ range (B₁.sub hX₁).outgoing.toFun ↔
      x ∈ range B₁.outgoing.toFun := by
    rw [e, range_comp, hb.1.mem_set_image]
  let u (x : ((range B₁.outgoing.toFun)ᶜ : Set B₁.core)) :
      ((range (B₁.sub hX₁).outgoing.toFun)ᶜ : Set (B₁.sub hX₁).core) :=
    ⟨(B₁.toSub hX₁).onSurface.toFun x.1, fun h => x.2 (hu.1 h)⟩
  have hu' : Function.Bijective u := by
    refine ⟨fun x y e => Subtype.ext (hb.1 (congrArg Subtype.val e)), fun x => ?_⟩
    obtain ⟨y, hy⟩ := hb.2 x.1
    exact ⟨⟨y, fun h => x.2 (hy ▸ hu.2 h)⟩, Subtype.ext hy⟩
  refine (congrArg Function.Bijective (funext ?_)).mp
    (h.2.2.comp (Sum.map_bijective.2 ⟨hu', B₂.bijective_toSub hX₂⟩))
  rintro (x | y)
  exacts [(Germ.toFun_comp g₁ (B₁.toSub hX₁).onSurface x.1).symm,
    (Germ.toFun_comp g₂ (B₂.toSub hX₂).onSurface y).symm]

/-- A glued bordism is covered by the two others. -/
theorem IsGluing.cover (h : IsGluing g₁ g₂) (b : B.core) :
    b ∈ range g₁.toFun ∨ b ∈ range g₂.toFun := by
  obtain ⟨x | y, hb⟩ := h.2.2.2 b
  exacts [.inl ⟨x.1, hb⟩, .inr ⟨y, hb⟩]

/-- A germ between two bordisms that are glued from the same bordisms is bijective on the cores if
it is compatible with the maps of these. -/
theorem IsGluing.bijective {B' : Bordism Y₀ Y₂} {g₁' : Germ B₁.core B'.core}
    {g₂' : Germ B₂.core B'.core} (h : IsGluing g₁ g₂) (h' : IsGluing g₁' g₂')
    {φ : Germ B.core B'.core} (e₁ : φ.comp g₁ = g₁') (e₂ : φ.comp g₂ = g₂') :
    Function.Bijective φ.toFun := by
  subst e₁ e₂
  refine (Function.Bijective.of_comp_iff _ h.2.2).1
    ((congrArg Function.Bijective (funext ?_)).mp h'.2.2)
  rintro (x | y)
  exacts [Germ.toFun_comp _ _ _, Germ.toFun_comp _ _ _]

/-- **A glued bordism is a pushout** for the germs of isometries. -/
theorem IsGluing.existsUnique (h : IsGluing g₁ g₂) {Z : EuclideanFamily S} {C : Set Z.total.space}
    {h₁ : Germ B₁.core C} {h₂ : Germ B₂.core C}
    (i₁ : EuclideanFamily.IsIsometricGerm (.id S) B₁.surface Z h₁)
    (i₂ : EuclideanFamily.IsIsometricGerm (.id S) B₂.surface Z h₂)
    (e : h₁.comp B₁.outgoing = h₂.comp B₂.incoming) :
    ∃! φ : Germ B.core C,
      EuclideanFamily.IsIsometricGerm (.id S) B.surface Z φ ∧ φ.comp g₁ = h₁ ∧ φ.comp g₂ = h₂ := by
  obtain ⟨X₁, X₂, U, hX₁, hX₂, hU, H⟩ := exists_factor h.1.1 h.1.2 h.2.1.2.2
  obtain ⟨X₁', X₂', U', hX₁', hX₂', hU', H'⟩ := exists_factor i₁ i₂ e
  obtain ⟨M, φ, ψ, N, hN, hP⟩ := exists_isPasted (B₁.sub (X := X₁ ⊓ X₁') (subset_inter hX₁ hX₁'))
    (B₂.sub (X := X₂ ⊓ X₂') (subset_inter hX₂ hX₂')) (V := U ⊓ U') (subset_inter hU hU')
  obtain ⟨s, hs, e₁, e₂⟩ := H _ _ hP inf_le_left inf_le_left (hN.trans inf_le_left)
  obtain ⟨s', hs', e₁', e₂'⟩ := H' _ _ hP inf_le_right inf_le_right (hN.trans inf_le_right)
  obtain ⟨t, ht, -, hts⟩ := hs.exists_inverse hP.bordism.isProperMap_core
    (hP.isGluing.of_sub.bijective h e₁ e₂)
  have key {Y₀ Y₁ : Collar S} {D : Bordism Y₀ Y₁} {g : Germ D.core B.core}
      {l : Germ D.core C} {p : Germ D.core hP.bordism.core} (e : s.comp p = g)
      (e' : s'.comp p = l) : (s'.comp t).comp g = l := by
    subst e
    exact (Germ.comp_assoc s' t _).trans ((congrArg s'.comp ((Germ.comp_assoc t s p).symm.trans
      ((congrArg (Germ.comp · p) hts).trans (Germ.id_comp p)))).trans e')
  refine ⟨s'.comp t, ⟨hs'.comp ht, key e₁ e₁', key e₂ e₂'⟩, fun χ hχ => ?_⟩
  exact Germ.ext_of_cover h.1.1 h.1.2 h.cover (hχ.2.1.trans (key e₁ e₁').symm)
    (hχ.2.2.trans (key e₂ e₂').symm)

variable {B' : Bordism Y₀ Y₂} {g₁' : Germ B₁.core B'.core} {g₂' : Germ B₂.core B'.core}

theorem IsGluing.exists_map (h : IsGluing g₁ g₂) (h' : IsGluing g₁' g₂') :
    ∃ φ : Map (.id S) B B', (φ.onSource = .id Y₀ ∧ φ.onTarget = .id Y₂) ∧
      φ.onSurface.comp g₁ = g₁' ∧ φ.onSurface.comp g₂ = g₂' := by
  obtain ⟨φ, ⟨hφ, e₁, e₂⟩, -⟩ := h.existsUnique h'.1.1 h'.1.2 h'.2.1.2.2
  refine ⟨⟨φ, hφ, .id Y₀, .id Y₂, ?_, ?_⟩, ⟨rfl, rfl⟩, e₁, e₂⟩
  · exact (Germ.comp_id _).trans (h'.2.1.1.symm.trans ((congrArg (Germ.comp · _) e₁).symm.trans
      ((Germ.comp_assoc _ _ _).trans (congrArg φ.comp h.2.1.1))))
  · exact (Germ.comp_id _).trans (h'.2.1.2.1.symm.trans ((congrArg (Germ.comp · _) e₂).symm.trans
      ((Germ.comp_assoc _ _ _).trans (congrArg φ.comp h.2.1.2.1))))

/-- **Glued bordisms are unique**: between two bordisms that are glued from the same bordisms there
is exactly one map that is compatible with the maps of these. -/
theorem IsGluing.existsUnique_map (h : IsGluing g₁ g₂) (h' : IsGluing g₁' g₂') :
    ∃! φ : Map (.id S) B B', φ.onSurface.comp g₁ = g₁' ∧ φ.onSurface.comp g₂ = g₂' := by
  obtain ⟨φ, -, hφ⟩ := h.exists_map h'
  exact ⟨φ, hφ, fun ψ hψ => Map.ext_onSurface (Germ.ext_of_cover h.1.1 h.1.2 h.cover
    (hψ.1.trans hφ.1.symm) (hψ.2.trans hφ.2.symm))⟩

end Bordism

end FurtherTheory

end
