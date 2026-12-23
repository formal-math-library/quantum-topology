import Canon.Lemmas.LanglandsTheory.RunMul.CompositeStages
import Canon.Lemmas.LanglandsTheory.RunMul.ExtensionStages

/-!
# Laws of extending and composing relative determinants

Composing relative determinants of lattices is associative, extending by the identity to a larger
disc is transitive, and it carries composites to composites.  All three are checked at one system
of stages with the same sublattices, as an element is its value at one stage.

## Main results

* `LanglandsTheory.RunMul.isExtensionOf_composite`
* `LanglandsTheory.RunMul.isExtensionOf_trans`
* `LanglandsTheory.RunMul.composite_assoc`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace LanglandsTheory.RunMul

section Composite

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N₀ N₁ N₂ P₀ P₁ P₂ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]
  [AddCommGroup N₂] [Module A N₂] [Module R N₂] [IsScalarTower R A N₂]
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁]
  [AddCommGroup P₂] [Module B P₂] [Module R P₂] [IsScalarTower R B P₂]
  {J : Ideal A} {Γ₀₁ : Submodule A (N₀ × N₁)} {Γ₁₂ : Submodule A (N₁ × N₂)}
  {Γ₀₂ : Submodule A (N₀ × N₂)} {JB : Ideal B} {Δ₀₁ : Submodule B (P₀ × P₁)}
  {Δ₁₂ : Submodule B (P₁ × P₂)} {Δ₀₂ : Submodule B (P₀ × P₂)}
  {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁} {π₂ : P₂ →ₗ[R] N₂}

set_option maxHeartbeats 1600000 in -- dependent quotient types of six lattices
/-- **A composite of extensions extends the composite.** -/
theorem isExtensionOf_composite (H' : IsComposable R J Γ₀₁ Γ₁₂ Γ₀₂)
    (H : IsComposable R JB Δ₀₁ Δ₁₂ Δ₀₂) (R₀₁ : IsStageRestriction π₀ π₁ J Γ₀₁ JB Δ₀₁)
    (R₁₂ : IsStageRestriction π₁ π₂ J Γ₁₂ JB Δ₁₂) (R₀₂ : IsStageRestriction π₀ π₂ J Γ₀₂ JB Δ₀₂)
    {ω₀₁ : rankedDetLine R J Γ₀₁} {ω₁₂ : rankedDetLine R J Γ₁₂}
    {ω₀₂ : rankedDetLine R J Γ₀₂} {η₀₁ : rankedDetLine R JB Δ₀₁}
    {η₁₂ : rankedDetLine R JB Δ₁₂} {η₀₂ : rankedDetLine R JB Δ₀₂}
    (h₀₁ : IsExtensionOf π₀ π₁ η₀₁.1 ω₀₁.1) (h₁₂ : IsExtensionOf π₁ π₂ η₁₂.1 ω₁₂.1)
    (hω : IsComposite ω₀₁.1 ω₁₂.1 ω₀₂.1) (hη : IsComposite η₀₁.1 η₁₂.1 η₀₂.1) :
    IsExtensionOf π₀ π₂ η₀₂.1 ω₀₂.1 := by
  obtain ⟨η', hη', -⟩ := R₀₂.existsUnique_isExtensionOf ω₀₂
  obtain ⟨n, S₀₁, S₁₂, S₀₂, ⟨hS₀₁, hS₁₂, hS₀₂⟩, -, ea, eb, ec⟩ :=
    H'.exists_matched_stages R₀₁.nonempty.some R₁₂.nonempty.some R₀₂.nonempty.some
  obtain ⟨u₀₁, -, hu₀₁⟩ := R₀₁.exists_restrict ⟨(S₀₁, n), hS₀₁⟩ R₀₁.nonempty'.some
  obtain ⟨u₁₂, -, hu₁₂⟩ := R₁₂.exists_restrict ⟨(S₁₂, n), hS₁₂⟩ R₁₂.nonempty'.some
  obtain ⟨u₀₂, -, hu₀₂⟩ := R₀₂.exists_restrict ⟨(S₀₂, n), hS₀₂⟩ R₀₂.nonempty'.some
  obtain ⟨k, T₀₁, T₁₂, T₀₂, ⟨hT₀₁, hT₁₂, hT₀₂⟩, ⟨l₀₁, l₁₂, l₀₂⟩, fa, fb, fc⟩ :=
    H.exists_matched_stages u₀₁ u₁₂ u₀₂
  suffices key : ExtendsAt π₀ π₂ η₀₂.1 ω₀₂.1 ⟨(S₀₂, n), hS₀₂⟩ ⟨(T₀₂, k), hT₀₂⟩ by
    obtain rfl : η₀₂ = η' :=
      (R₀₂.existsUnique_extendsAt ω₀₂.1 (s := ⟨(S₀₂, n), hS₀₂⟩) (t := ⟨(T₀₂, k), hT₀₂⟩)
        fun p hp => hu₀₂ p (l₀₂ hp)).unique key
        (IsStageRestriction.extendsAt_of_isExtensionOf hη' fun p hp => hu₀₂ p (l₀₂ hp))
    exact hη'
  intro m hm w hw x z X Z hX hZ hxz
  obtain rfl : n + m = k := hm
  obtain rfl := Subtype.ext hX
  obtain rfl := Subtype.ext hZ
  have hlift : ∀ i, ∃ p, (p ∈ Δ₀₁ ∧ (π₀ p.1, π₁ p.2) ∈ S₀₁) ∧ p.1 = (w i).1 ∧
      ((p.2, (w i).2) ∈ Δ₁₂ ∧ (π₁ p.2, π₂ (w i).2) ∈ S₁₂) := fun i => by
    obtain ⟨r, hr, hrw⟩ := ea.ge
      (⟨_, (hw i).2, rfl⟩ : π₀ (w i).1 ∈ S₀₂.map (LinearMap.fst A N₀ N₂))
    obtain ⟨p, hp, hpw⟩ := R₀₁.exists_fst _ ⟨r, hS₀₁.1 hr, hrw⟩
    have hpr : (π₀ p.1, π₁ p.2) = r := sub_eq_zero.1 (R₀₁.eq_zero_fst _
      (sub_mem (R₀₁.restrict_mem p hp) (hS₀₁.1 hr))
      (sub_eq_zero.2 ((congrArg π₀ hpw).trans hrw.symm)))
    have hq : (p.2, (w i).2) ∈ Δ₁₂ := H.cancel p hp _ (hw i).1 hpw
    obtain ⟨r', hr', hrr⟩ := eb.le (⟨r, hr, rfl⟩ : r.2 ∈ S₀₁.map (LinearMap.snd A N₀ N₁))
    have hqr : (π₁ p.2, π₂ (w i).2) = r' := sub_eq_zero.1 (R₁₂.eq_zero_fst _
      (sub_mem (R₁₂.restrict_mem _ hq) (hS₁₂.1 hr'))
      (sub_eq_zero.2 ((congrArg Prod.snd hpr).trans hrr.symm)))
    exact ⟨p, ⟨hp, hpr ▸ hr⟩, hpw, hq, hqr ▸ hr'⟩
  choose p hp hpw hq using hlift
  obtain ⟨y, hy⟩ := exteriorPower.map_surjective (R₀₁.surjective_snd ⟨(S₀₁, n), hS₀₁⟩)
    (ω₀₁.1 ⟨(S₀₁, n), hS₀₁⟩ (exteriorPower.map n
      ((S₀₁.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) (exteriorPower.map n π₀ x)))
  have hxy : Relates ω₀₁.1 ⟨(S₀₁, n), hS₀₁⟩ (exteriorPower.map n π₀ x) (exteriorPower.map n π₁ y) :=
    hy.symm.trans (map_map_apply _ _ _).symm
  obtain ⟨z', hz'⟩ := exteriorPower.map_surjective (R₁₂.surjective_snd ⟨(S₁₂, n), hS₁₂⟩)
    (ω₁₂.1 ⟨(S₁₂, n), hS₁₂⟩ (exteriorPower.map n
      ((S₁₂.map (LinearMap.fst A N₁ N₂)).mkQ.restrictScalars R) (exteriorPower.map n π₁ y)))
  have hyz : Relates ω₁₂.1 ⟨(S₁₂, n), hS₁₂⟩ (exteriorPower.map n π₁ y) (exteriorPower.map n π₂ z') :=
    hz'.symm.trans (map_map_apply _ _ _).symm
  have hd : exteriorPower.map n ((S₀₂.map (LinearMap.snd A N₀ N₂)).mkQ.restrictScalars R)
      (exteriorPower.map n π₂ z') = exteriorPower.map n
      ((S₀₂.map (LinearMap.snd A N₀ N₂)).mkQ.restrictScalars R) (exteriorPower.map n π₂ z) :=
    (hω n S₀₁ S₁₂ S₀₂ hS₀₁ hS₁₂ hS₀₂ ea eb ec _ _ _ hxy hyz).symm.trans hxz
  have e₁ := h₀₁ ⟨(S₀₁, n), hS₀₁⟩ m T₀₁ hT₀₁ (fun q hq' => hu₀₁ q (l₀₁ hq')) p hp x y hxy
  have e₂ := h₁₂ ⟨(S₁₂, n), hS₁₂⟩ m T₁₂ hT₁₂ (fun q hq' => hu₁₂ q (l₁₂ hq'))
    (fun i => ((p i).2, (w i).2)) hq y z' hyz
  rw [show (fun i => (p i).1) = fun i => (w i).1 from funext hpw] at e₁
  refine (hη _ T₀₁ T₁₂ T₀₂ hT₀₁ hT₁₂ hT₀₂ fa fb fc _ _ _ e₁ e₂).trans ?_
  obtain ⟨q₂, hq₂s, hq₂⟩ := exists_quotientMap_of_surjective_comp (π := π₂)
    (T₀₂.map (LinearMap.snd B P₀ P₂)) (S₀₂.map (LinearMap.snd A N₀ N₂))
    (R₀₂.surjective_snd ⟨(S₀₂, n), hS₀₂⟩)
    fun _ ⟨v, hv, e⟩ => ⟨_, hu₀₂ v (l₀₂ hv), congrArg π₂ e⟩
  obtain ⟨-, -, ⟨_, _, t₂⟩, -⟩ := id hT₀₂
  obtain ⟨-, -, ⟨_, _, r₂⟩, -⟩ := id hS₀₂
  rw [map_wedgeRight, map_wedgeRight]
  refine wedgeRight_eq_of_map_eq hq₂s t₂ r₂ ?_ fun i =>
    (hq₂ _).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, (hw i).2, rfl⟩)
  rw [map_map_apply, map_map_apply,
    show q₂ ∘ₗ (T₀₂.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R =
      (S₀₂.map (LinearMap.snd A N₀ N₂)).mkQ.restrictScalars R ∘ₗ π₂ from LinearMap.ext hq₂,
    ← map_map_apply, ← map_map_apply]
  exact hd

end Composite

section Transitive

variable {R A B C : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [CommRing C] [Algebra R C] {N₀ N₁ P₀ P₁ Q₀ Q₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁]
  [AddCommGroup Q₀] [Module C Q₀] [Module R Q₀] [IsScalarTower R C Q₀]
  [AddCommGroup Q₁] [Module C Q₁] [Module R Q₁] [IsScalarTower R C Q₁]
  {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB : Ideal B} {Δ : Submodule B (P₀ × P₁)}
  {JC : Ideal C} {Θ : Submodule C (Q₀ × Q₁)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}
  {τ₀ : Q₀ →ₗ[R] P₀} {τ₁ : Q₁ →ₗ[R] P₁} {φ₀ : Q₀ →ₗ[R] N₀} {φ₁ : Q₁ →ₗ[R] N₁}

set_option maxHeartbeats 1600000 in -- dependent quotient types of three discs
/-- **An extension of an extension is an extension.** -/
theorem isExtensionOf_trans (Rπ : IsStageRestriction π₀ π₁ J Γ JB Δ)
    (Rτ : IsStageRestriction τ₀ τ₁ JB Δ JC Θ) (Rφ : IsStageRestriction φ₀ φ₁ J Γ JC Θ)
    (h₀ : ∀ v, φ₀ v = π₀ (τ₀ v)) (h₁ : ∀ v, φ₁ v = π₁ (τ₁ v))
    {ω : rankedDetLine R J Γ} {ζ : rankedDetLine R JB Δ} {η : rankedDetLine R JC Θ}
    (hζ : IsExtensionOf π₀ π₁ ζ.1 ω.1) (hη : IsExtensionOf τ₀ τ₁ η.1 ζ.1) :
    IsExtensionOf φ₀ φ₁ η.1 ω.1 := by
  obtain ⟨η', hη', -⟩ := Rφ.existsUnique_isExtensionOf ω
  suffices e : η = η' from e ▸ hη'
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (rankedDetLine R JC Θ)
    exact Subsingleton.elim _ _
  let s := Rπ.nonempty.some
  obtain ⟨b, -, hb⟩ := Rπ.exists_restrict s Rπ.nonempty'.some
  obtain ⟨c, -, hc⟩ := Rτ.exists_restrict b Rτ.nonempty'.some
  obtain ⟨l, hl⟩ := Rπ.exists_rank_add_restrict hb
  obtain ⟨e, he⟩ := Rτ.exists_rank_add_restrict hc
  obtain ⟨⟨U, kU⟩, hU⟩ := b
  obtain rfl : s.1.2 + l = kU := hl
  obtain ⟨⟨T, kT⟩, hT⟩ := c
  obtain rfl : s.1.2 + l + e = kT := he
  have hTs : ∀ v ∈ T, (φ₀ v.1, φ₁ v.2) ∈ s.1.1 := fun v hv => by
    rw [h₀, h₁]
    exact hb _ (hc v hv)
  obtain ⟨-, ⟨_, _, r₀⟩, -, -⟩ := s.2
  obtain ⟨-, ⟨_, _, u₀⟩, -, -⟩ := id hU
  obtain ⟨-, ⟨_, _, t₀⟩, -, -⟩ := id hT
  obtain ⟨q, hqs, hq⟩ := exists_quotientMap_of_surjective_comp (π := τ₀)
    (T.map (LinearMap.fst C Q₀ Q₁)) (U.map (LinearMap.fst B P₀ P₁))
    (Rτ.surjective_fst ⟨(U, s.1.2 + l), hU⟩) fun _ ⟨v, hv, e⟩ => ⟨_, hc v hv, congrArg τ₀ e⟩
  obtain ⟨r, hrs, hr⟩ := exists_quotientMap_of_surjective_comp (π := π₀)
    (U.map (LinearMap.fst B P₀ P₁)) (s.1.1.map (LinearMap.fst A N₀ N₁))
    (Rπ.surjective_fst s) fun _ ⟨v, hv, e⟩ => ⟨_, hb v hv, congrArg π₀ e⟩
  refine (bijective_atStage Rφ.eq_zero_fst' Rφ.eq_zero_snd' Rφ.directed'
    ⟨(T, s.1.2 + l + e), hT⟩).1 (LinearMap.ext_on (span_wedgeRight hqs t₀ u₀) ?_)
  rintro _ ⟨⟨Z, a⟩, rfl⟩
  have hlift : ∀ i, ∃ v, (v ∈ Θ ∧ (τ₀ v.1, τ₁ v.2) ∈ U) ∧
      (a i : Q₀ ⧸ T.map (LinearMap.fst C Q₀ Q₁)) = Submodule.Quotient.mk v.1 := fun i => by
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (a i).1
    obtain ⟨z, hz, hzu⟩ := (Submodule.Quotient.mk_eq_zero _).1
      ((hq u).symm.trans ((congrArg q hu).trans (a i).2))
    obtain ⟨v, hv, rfl⟩ := Rτ.exists_fst u ⟨z, hU.1 hz, hzu⟩
    have : z = (τ₀ v.1, τ₁ v.2) := sub_eq_zero.1
      (Rτ.eq_zero_fst _ (sub_mem (hU.1 hz) (Rτ.restrict_mem v hv)) (sub_eq_zero.2 hzu))
    exact ⟨v, ⟨hv, this ▸ hz⟩, hu.symm⟩
  choose p' hp' hpa using hlift
  let W := wedgeRight (R := R) (s.1.2 + l) fun i => (a i : Q₀ ⧸ T.map (LinearMap.fst C Q₀ Q₁))
  let K : Submodule R (⋀[R]^(s.1.2 + l) (Q₀ ⧸ T.map (LinearMap.fst C Q₀ Q₁))) :=
    LinearMap.eqLocus (LinearMap.comp (η.1 ⟨(T, s.1.2 + l + e), hT⟩) W)
      (LinearMap.comp (η'.1 ⟨(T, s.1.2 + l + e), hT⟩) W)
  have hK : K.map (exteriorPower.map _ q) = ⊤ := by
    refine top_unique ((span_wedgeRight hrs u₀ r₀).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨⟨xq, d⟩, rfl⟩
    have hd : ∀ i, ∃ v, (v ∈ Θ ∧ (φ₀ v.1, φ₁ v.2) ∈ s.1.1) ∧
        (d i : P₀ ⧸ U.map (LinearMap.fst B P₀ P₁)) = Submodule.Quotient.mk (τ₀ v.1) := fun i => by
      obtain ⟨u, hu⟩ := Rτ.surjective_fst ⟨(U, s.1.2 + l), hU⟩ (d i).1
      obtain ⟨z, hz, hzu⟩ := (Submodule.Quotient.mk_eq_zero _).1
        ((hr (τ₀ u)).symm.trans ((congrArg r hu).trans (d i).2))
      obtain ⟨v, hv, rfl⟩ := Rφ.exists_fst u ⟨z, s.2.1 hz, hzu.trans (h₀ u).symm⟩
      have : z = (φ₀ v.1, φ₁ v.2) := sub_eq_zero.1 (Rφ.eq_zero_fst _
        (sub_mem (s.2.1 hz) (Rφ.restrict_mem v hv)) (sub_eq_zero.2 (hzu.trans (h₀ _).symm)))
      exact ⟨v, ⟨hv, this ▸ hz⟩, hu.symm⟩
    choose p hp hpd using hd
    obtain ⟨x, rfl⟩ := exteriorPower.map_surjective
      (Rτ.surjective_fst ⟨(U, s.1.2 + l), hU⟩) xq
    obtain ⟨y, hy⟩ := exteriorPower.map_surjective (Rφ.surjective_snd s)
      (ω.1 s (exteriorPower.map _ ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
        (exteriorPower.map _ φ₀ x)))
    have hxy : Relates ω.1 s (exteriorPower.map _ φ₀ x) (exteriorPower.map _ φ₁ y) :=
      hy.symm.trans (map_map_apply _ _ _).symm
    refine ⟨exteriorPower.map _ ((T.map (LinearMap.fst C Q₀ Q₁)).mkQ.restrictScalars R)
      (wedgeRight _ (fun i => (p i).1) x), ?_, ?_⟩
    · have hxy' := hxy
      rw [show φ₀ = π₀ ∘ₗ τ₀ from LinearMap.ext h₀, show φ₁ = π₁ ∘ₗ τ₁ from LinearMap.ext h₁,
        ← map_map_apply, ← map_map_apply] at hxy'
      have e₁ := hζ s l U hU hb (fun i => (τ₀ (p i).1, τ₁ (p i).2))
        (fun i => ⟨Rτ.restrict_mem _ (hp i).1, by
          have := (hp i).2
          rwa [h₀, h₁] at this⟩) _ _ hxy'
      have e₂ := hη ⟨(U, s.1.2 + l), hU⟩ e T hT hc p' hp'
        (wedgeRight _ (fun i => (p i).1) x) (wedgeRight _ (fun i => (p i).2) y)
        (by rw [map_wedgeRight, map_wedgeRight]; exact e₁)
      have hpp : ∀ i, Fin.append p p' i ∈ Θ ∧
          (φ₀ (Fin.append p p' i).1, φ₁ (Fin.append p p' i).2) ∈ s.1.1 :=
        Fin.addCases (fun i => by simpa using hp i) fun i => by
          simpa [h₀, h₁] using And.intro (hp' i).1 (hb _ (hp' i).2)
      have e₃ := IsStageRestriction.extendsAt_of_isExtensionOf hη' (s := s)
        (t := ⟨(T, s.1.2 + l + e), hT⟩) hTs (l + e)
        (add_assoc _ _ _).symm (Fin.append p p') hpp x y
        (wedgeRight _ (fun i => (p' i).1) (wedgeRight _ (fun i => (p i).1) x))
        (wedgeRight _ (fun i => (p' i).2) (wedgeRight _ (fun i => (p i).2) y))
        (coe_wedgeRight_wedgeRight (fun i => (p i).1) (fun i => (p' i).1)
          (fun i => (Fin.append p p' i).1) (funext fun i => Fin.addCases (by simp) (by simp) i) x)
        (coe_wedgeRight_wedgeRight (fun i => (p i).2) (fun i => (p' i).2)
          (fun i => (Fin.append p p' i).2) (funext fun i => Fin.addCases (by simp) (by simp) i) y) hxy
      show η.1 _ (W _) = η'.1 _ (W _)
      have hW : W (exteriorPower.map _ ((T.map (LinearMap.fst C Q₀ Q₁)).mkQ.restrictScalars R)
          (wedgeRight _ (fun i => (p i).1) x)) = exteriorPower.map _
          ((T.map (LinearMap.fst C Q₀ Q₁)).mkQ.restrictScalars R)
          (wedgeRight _ (fun i => (p' i).1) (wedgeRight _ (fun i => (p i).1) x)) := by
        refine Eq.trans ?_ (map_wedgeRight _ _ _).symm
        exact congrArg (fun f => wedgeRight (R := R) _ f _) (funext hpa)
      rw [hW]
      exact e₂.trans e₃.symm
    · rw [map_map_apply,
        show q ∘ₗ (T.map (LinearMap.fst C Q₀ Q₁)).mkQ.restrictScalars R =
          (U.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R ∘ₗ τ₀ from LinearMap.ext hq,
        map_wedgeRight]
      exact congrArg (fun f => wedgeRight (R := R) _ f _) (funext fun i => (hpd i).symm)
  obtain ⟨Z', hZ', hZZ⟩ := hK.ge (Submodule.mem_top (x := exteriorPower.map _ q Z))
  have hW : W Z' = W Z := wedgeRight_eq_of_map_eq hqs t₀ u₀ hZZ fun i => (a i).2
  show η.1 _ (W Z) = η'.1 _ (W Z)
  rw [← hW]
  exact hZ'

end Transitive

section Associative

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {P₀ P₁ P₂ P₃ : Type u}
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁]
  [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂]
  [IsScalarTower R B P₂] [AddCommGroup P₃] [Module B P₃] [Module R P₃] [IsScalarTower R B P₃]
  {J : Ideal B} {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)}
  {Γ₂₃ : Submodule B (P₂ × P₃)} {Γ₀₂ : Submodule B (P₀ × P₂)} {Γ₁₃ : Submodule B (P₁ × P₃)}
  {Γ₀₃ : Submodule B (P₀ × P₃)}

/-- The rank of a stage is determined by its sublattices. -/
theorem isStage_rank_eq [Nontrivial R] {Γ Γ' : Submodule B (P₀ × P₁)}
    {T : Submodule B (P₀ × P₁)} {n n' : ℕ} (h : IsStage R J Γ T n) (h' : IsStage R J Γ' T n') :
    n = n' := by
  obtain ⟨P⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  exact (h.2.1.2.2 P).symm.trans (h'.2.1.2.2 P)

set_option maxHeartbeats 1600000 in -- dependent quotient types of four lattices
/-- **Composites are associative.** -/
theorem composite_assoc (H₀₁₂ : IsComposable R J Γ₀₁ Γ₁₂ Γ₀₂)
    (H₀₁₃ : IsComposable R J Γ₀₁ Γ₁₃ Γ₀₃) (H₀₂₃ : IsComposable R J Γ₀₂ Γ₂₃ Γ₀₃)
    {ω₀₁ : rankedDetLine R J Γ₀₁} {ω₁₂ : rankedDetLine R J Γ₁₂}
    {ω₂₃ : rankedDetLine R J Γ₂₃} {ω₀₂ : rankedDetLine R J Γ₀₂}
    {ω₁₃ : rankedDetLine R J Γ₁₃} {ω₀₃ ω₀₃' : rankedDetLine R J Γ₀₃}
    (h₀₁₂ : IsComposite ω₀₁.1 ω₁₂.1 ω₀₂.1) (h₀₂₃ : IsComposite ω₀₂.1 ω₂₃.1 ω₀₃.1)
    (h₁₂₃ : IsComposite ω₁₂.1 ω₂₃.1 ω₁₃.1) (h₀₁₃ : IsComposite ω₀₁.1 ω₁₃.1 ω₀₃'.1) :
    ω₀₃ = ω₀₃' := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (rankedDetLine R J Γ₀₃)
    exact Subsingleton.elim _ _
  obtain ⟨e₀, r, hr⟩ := H₀₁₂.exists_powerStage
  obtain ⟨e₁, r', hr'⟩ := H₀₁₃.exists_powerStage
  obtain ⟨⟨hA, fA⟩, hB, fB⟩ := hr (max e₀ e₁) (le_max_left _ _)
  obtain ⟨⟨hA', -⟩, hC, fC⟩ := hr' (max e₀ e₁) (le_max_right _ _)
  have e : r' (max e₀ e₁) = r (max e₀ e₁) := isStage_rank_eq hA' hA
  rw [e] at hC
  obtain ⟨T₁₂, hT₁₂, a₁, a₂⟩ := H₀₁₂.exists_between hA hB (fA.trans fB.symm)
  obtain ⟨T₁₃, hT₁₃, b₁, b₃⟩ := H₀₁₃.exists_between hA hC (fA.trans fC.symm)
  obtain ⟨T₂₃, hT₂₃, c₂, c₃⟩ := H₀₂₃.exists_between hB hC (fB.trans fC.symm)
  refine (bijective_atStage H₀₁₃.eq_zero₀₂ H₀₁₃.eq_zero₀₂' H₀₁₃.directed₀₂ ⟨(_, _), hC⟩).1
    (LinearMap.ext fun X => ?_)
  obtain ⟨x, rfl⟩ := exteriorPower.map_surjective
    (f := ((powerStage J Γ₀₃ (max e₀ e₁)).map (LinearMap.fst B P₀ P₃)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) X
  obtain ⟨y, hy⟩ := exteriorPower.map_surjective
    (f := ((powerStage J Γ₀₁ (max e₀ e₁)).map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ω₀₁.1 ⟨(_, _), hA⟩ (exteriorPower.map _
      (((powerStage J Γ₀₁ (max e₀ e₁)).map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R) x))
  obtain ⟨z, hz⟩ := exteriorPower.map_surjective
    (f := (T₁₂.map (LinearMap.snd B P₁ P₂)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ω₁₂.1 ⟨(_, _), hT₁₂⟩ (exteriorPower.map _
      ((T₁₂.map (LinearMap.fst B P₁ P₂)).mkQ.restrictScalars R) y))
  obtain ⟨v, hv⟩ := exteriorPower.map_surjective
    (f := (T₂₃.map (LinearMap.snd B P₂ P₃)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ω₂₃.1 ⟨(_, _), hT₂₃⟩ (exteriorPower.map _
      ((T₂₃.map (LinearMap.fst B P₂ P₃)).mkQ.restrictScalars R) z))
  have hxz := h₀₁₂ _ _ _ _ hA hT₁₂ hB (fA.trans fB.symm) a₁ a₂ x y z hy.symm hz.symm
  have hxv := h₀₂₃ _ _ _ _ hB hT₂₃ hC (fB.trans fC.symm) c₂ c₃ x z v hxz hv.symm
  have hyv := h₁₂₃ _ _ _ _ hT₁₂ hT₂₃ hT₁₃ (a₁.symm.trans b₁) (a₂.trans c₂) (c₃.trans b₃.symm)
    y z v hz.symm hv.symm
  exact hxv.trans (h₀₁₃ _ _ _ _ hA hT₁₃ hC (fA.trans fC.symm) b₁ b₃ x y v hy.symm hyv).symm

end Associative

end LanglandsTheory.RunMul

end
