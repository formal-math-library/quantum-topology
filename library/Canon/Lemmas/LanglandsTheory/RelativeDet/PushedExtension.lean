import Canon.Lemmas.LanglandsTheory.RelativeDet.CarriesWedgeBaseChange
import Canon.Lemmas.LanglandsTheory.RunMul.ExtensionStages

/-!
# Pullbacks of extensions of relative determinants

Let two pairs of lattices on a smaller and on a larger disc change their parameters, the
restrictions commuting with the changes.  Then the pullback of an extension extends the pullback.

## Main results

* `LanglandsTheory.extendsAt_imageStage`
* `LanglandsTheory.isExtensionOf_of_isPushedBy`
* `LanglandsTheory.exists_pushed_extension`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra TensorProduct
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open LanglandsTheory.RunMul

namespace LanglandsTheory

variable {R R' A A' B B' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [CommRing A]
  [Algebra R A] [CommRing A'] [Algebra R' A'] [CommRing B] [Algebra R B] [CommRing B']
  [Algebra R' B'] {N₀ N₁ N₀' N₁' P₀ P₁ P₀' P₁' : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]
  [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀'] [IsScalarTower R' A' N₀']
  [AddCommGroup N₁'] [Module A' N₁'] [Module R' N₁'] [IsScalarTower R' A' N₁']
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁]
  [AddCommGroup P₀'] [Module B' P₀'] [Module R' P₀'] [IsScalarTower R' B' P₀']
  [AddCommGroup P₁'] [Module B' P₁'] [Module R' P₁'] [IsScalarTower R' B' P₁']
  {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {J' : Ideal A'} {Γ' : Submodule A' (N₀' × N₁')}
  {JB : Ideal B} {ΓB : Submodule B (P₀ × P₁)} {JB' : Ideal B'} {ΓB' : Submodule B' (P₀' × P₁')}
  {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁} {π₀' : P₀' →ₗ[R'] N₀'} {π₁' : P₁' →ₗ[R'] N₁'}
  {φA : A →+* A'} {φB : B →+* B'}
  {f₀ : N₀ →ₛₗ[algebraMap R R'] N₀'} {f₁ : N₁ →ₛₗ[algebraMap R R'] N₁'}
  {g₀ : P₀ →ₛₗ[algebraMap R R'] P₀'} {g₁ : P₁ →ₛₗ[algebraMap R R'] P₁'}

variable (hN : IsParamChange φA f₀ f₁ J J' Γ Γ') (hP : IsParamChange φB g₀ g₁ JB JB' ΓB ΓB')
  (H : IsStageRestriction π₀ π₁ J Γ JB ΓB) (H' : IsStageRestriction π₀' π₁' J' Γ' JB' ΓB')
  (hπ₀ : ∀ u, π₀' (g₀ u) = f₀ (π₀ u)) (hπ₁ : ∀ u, π₁' (g₁ u) = f₁ (π₁ u))

omit [IsScalarTower R A N₀] [IsScalarTower R A N₁] [IsScalarTower R B P₀] [IsScalarTower R B P₁]
  [IsScalarTower R' A' N₀'] [IsScalarTower R' A' N₁'] [IsScalarTower R' B' P₀']
  [IsScalarTower R' B' P₁'] [Algebra R A] [Algebra R' A'] [Algebra R B] [Algebra R' B'] in
include hπ₀ hπ₁ in
/-- The image of a stage that restricts into another restricts into the image of that one. -/
theorem restrict_mem_imageStage {ρ : B' →+* A'} (hρ₀ : ∀ b u, π₀' (b • u) = ρ b • π₀' u)
    (hρ₁ : ∀ b u, π₁' (b • u) = ρ b • π₁' u) {S : Submodule A (N₀ × N₁)}
    {T : Submodule B (P₀ × P₁)} (ht : ∀ p ∈ T, (π₀ p.1, π₁ p.2) ∈ S) {p : P₀' × P₁'}
    (hp : p ∈ imageStage (A' := B') g₀ g₁ T) :
    (π₀' p.1, π₁' p.2) ∈ imageStage (A' := A') f₀ f₁ S := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨q, hq, rfl⟩ := hp
    rw [hπ₀, hπ₁]
    exact Submodule.subset_span ⟨_, ht q hq, rfl⟩
  | zero =>
    rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
    exact zero_mem _
  | add p q _ _ hp hq =>
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
    exact add_mem hp hq
  | smul b p _ hp =>
    rw [Prod.smul_fst, Prod.smul_snd, hρ₀, hρ₁]
    exact Submodule.smul_mem _ (ρ b) hp

include hN hP H H' hπ₀ hπ₁ in
/-- **The pullback of what extends at a pair of stages extends the pullback at their images.** -/
theorem extendsAt_imageStage [Nontrivial R] [Nontrivial R'] {η : Family R JB ΓB}
    {ω : Family R J Γ} {η' : Family R' JB' ΓB'} {ω' : Family R' J' Γ'} {s : Stage R J Γ}
    {t : Stage R JB ΓB} (ht : ∀ p ∈ t.1.1, (π₀ p.1, π₁ p.2) ∈ s.1.1)
    (ht' : ∀ p ∈ imageStage (A' := B') g₀ g₁ t.1.1,
      (π₀' p.1, π₁' p.2) ∈ imageStage (A' := A') f₀ f₁ s.1.1)
    (hω : hN.PushedAt ω ω' s) (hη : hP.PushedAt η η' t) (hext : ExtendsAt π₀ π₁ η ω s t) :
    ExtendsAt π₀' π₁' η' ω' ⟨(imageStage f₀ f₁ s.1.1, s.1.2), hN.isStage_imageStage s⟩
      ⟨(imageStage g₀ g₁ t.1.1, t.1.2), hP.isStage_imageStage t⟩ := by
  obtain ⟨⟨T, k⟩, hT⟩ := t
  have hs' := hN.isStage_imageStage s
  have hT' := hP.isStage_imageStage ⟨(T, k), hT⟩
  -- the ranks
  have hsr := s.2
  obtain ⟨-, ⟨_, _, r₀⟩, ⟨_, _, r₁⟩, e, he₀, he₁⟩ := hsr
  have hTr := hT
  obtain ⟨-, ⟨_, _, t₀⟩, ⟨_, _, t₁⟩, e', he₀', he₁'⟩ := hTr
  have hsr' := hs'
  obtain ⟨-, ⟨_, _, r₀'⟩, ⟨_, _, r₁'⟩, -⟩ := hsr'
  have hTr' := hT'
  obtain ⟨-, ⟨_, _, t₀'⟩, ⟨_, _, t₁'⟩, -⟩ := hTr'
  have hθ' := hN.exists_quotient_change e
  obtain ⟨θ, hθ, hθe⟩ := hθ'
  have hθB' := hP.exists_quotient_change e'
  obtain ⟨θB, hθB, hθBe⟩ := hθB'
  -- the quotients and their maps
  have hq₀ := exists_quotientMap_of_surjective_comp (π := π₀)
    (T.map (LinearMap.fst B P₀ P₁)) (s.1.1.map (LinearMap.fst A N₀ N₁)) (H.surjective_fst s)
    fun u ⟨p, hp, e⟩ => ⟨_, ht p hp, congrArg π₀ e⟩
  obtain ⟨q₀, hq₀s, hq₀⟩ := hq₀
  have hq₁ := exists_quotientMap_of_surjective_comp (π := π₁)
    (T.map (LinearMap.snd B P₀ P₁)) (s.1.1.map (LinearMap.snd A N₀ N₁)) (H.surjective_snd s)
    fun u ⟨p, hp, e⟩ => ⟨_, ht p hp, congrArg π₁ e⟩
  obtain ⟨q₁, hq₁s, hq₁⟩ := hq₁
  have hm := exists_rank_add_of_surjective hq₀s t₀ r₀
  obtain ⟨m, rfl⟩ := hm
  have hq₀' := exists_quotientMap_of_surjective_comp (π := π₀')
    ((imageStage (A' := B') g₀ g₁ T).map (LinearMap.fst B' P₀' P₁'))
    ((imageStage (A' := A') f₀ f₁ s.1.1).map (LinearMap.fst A' N₀' N₁'))
    (H'.surjective_fst ⟨(_, _), hs'⟩) fun u ⟨p, hp, e⟩ => ⟨_, ht' p hp, congrArg π₀' e⟩
  obtain ⟨q₀', hq₀s', hq₀'⟩ := hq₀'
  have hq₁' := exists_quotientMap_of_surjective_comp (π := π₁')
    ((imageStage (A' := B') g₀ g₁ T).map (LinearMap.snd B' P₀' P₁'))
    ((imageStage (A' := A') f₀ f₁ s.1.1).map (LinearMap.snd A' N₀' N₁'))
    (H'.surjective_snd ⟨(_, _), hs'⟩) fun u ⟨p, hp, e⟩ => ⟨_, ht' p hp, congrArg π₁' e⟩
  obtain ⟨q₁', hq₁s', hq₁'⟩ := hq₁'
  have hF₀ := exists_quotientMap hN.map_algebraMap θ hθ hθe f₀ hN.isBaseChangeMap₀ he₀
    (map_fst_imageStage (A' := A') (f₁ := f₁) s.1.1)
  obtain ⟨F₀, -, hF₀, -⟩ := hF₀
  have hF₁ := exists_quotientMap hN.map_algebraMap θ hθ hθe f₁ hN.isBaseChangeMap₁ he₁
    (map_snd_imageStage (A' := A') (f₀ := f₀) s.1.1)
  obtain ⟨F₁, -, hF₁, -⟩ := hF₁
  have hG₀ := exists_quotientMap hP.map_algebraMap θB hθB hθBe g₀ hP.isBaseChangeMap₀ he₀'
    (map_fst_imageStage (A' := B') (f₁ := g₁) T)
  obtain ⟨G₀, Λ, hG₀, hΛ, hΛG⟩ := hG₀
  have hG₁ := exists_quotientMap hP.map_algebraMap θB hθB hθBe g₁ hP.isBaseChangeMap₁ he₁'
    (map_snd_imageStage (A' := B') (f₀ := g₀) T)
  obtain ⟨G₁, -, hG₁, -⟩ := hG₁
  -- carrying by wedges on both sides
  have hc := H.extendsAt_iff_carriesWedge (s := s) hT hq₀ hq₁
  obtain ⟨ε, hlift, hε, hiff⟩ := hc
  have hc' := H'.extendsAt_iff_carriesWedge
    (s := ⟨(imageStage f₀ f₁ s.1.1, s.1.2), hs'⟩) hT' hq₀' hq₁'
  obtain ⟨ε', -, hε', hiff'⟩ := hc'
  refine (hiff' η' ω').2 (carriesWedge_of_semilinearMap hq₀s hq₁s t₀ r₀ hq₀s' hq₁s' t₀' t₁' r₀' r₁'
    (g₀ := G₀) (g₁ := G₁) (f₀ := F₀) (f₁ := F₁) ?_ ?_ Λ hΛ hΛG ?_ ?_ ?_ ((hiff η ω).1 hext))
  · intro v
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [hq₀]
    refine (hF₀ (π₀ u)).trans (Eq.trans ?_ (congrArg q₀' (hG₀ u)).symm)
    exact (congrArg Submodule.Quotient.mk (hπ₀ u).symm).trans (hq₀' (g₀ u)).symm
  · intro v
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [hq₁]
    refine (hF₁ (π₁ u)).trans (Eq.trans ?_ (congrArg q₁' (hG₁ u)).symm)
    exact (congrArg Submodule.Quotient.mk (hπ₁ u).symm).trans (hq₁' (g₁ u)).symm
  · intro w w' hw
    obtain ⟨p, hp, hwp⟩ := hlift w
    obtain ⟨a, ha, hεa⟩ := hε p hp
    obtain rfl : a = w := Subtype.ext (ha.trans hwp.symm)
    obtain ⟨a', ha', hεa'⟩ := hε' (g₀ p.1, g₁ p.2) ⟨hP.mem p hp.1, by
      rw [hπ₀, hπ₁]
      exact Submodule.subset_span ⟨_, hp.2, rfl⟩⟩
    obtain rfl : a' = w' := Subtype.ext
      (ha'.trans (((hw.trans (congrArg G₀ hwp)).trans (hG₀ p.1)).symm))
    exact hεa'.trans ((congrArg G₁ hεa).trans (hG₁ p.2)).symm
  · exact (forall_map_semilinearMap_iff
      (π := (s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
      (π₁ := (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
      (Submodule.Quotient.mk_surjective _) (Submodule.Quotient.mk_surjective _) hF₀ hF₁ (ω s)
      (ω' ⟨(imageStage f₀ f₁ s.1.1, s.1.2), hs'⟩)).1 hω
  · exact (forall_map_semilinearMap_iff
      (π := (T.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R)
      (π₁ := (T.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R)
      (Submodule.Quotient.mk_surjective _) (Submodule.Quotient.mk_surjective _) hG₀ hG₁
      (η ⟨(T, s.1.2 + m), hT⟩) (η' ⟨(imageStage g₀ g₁ T, s.1.2 + m), hT'⟩)).1 hη

/-- **The pullback of an extension extends the pullback.** -/
theorem isExtensionOf_of_isPushedBy
    (hN : IsParamChange φA f₀ f₁ J J' Γ Γ') (hP : IsParamChange φB g₀ g₁ JB JB' ΓB ΓB')
    (H : IsStageRestriction π₀ π₁ J Γ JB ΓB) (H' : IsStageRestriction π₀' π₁' J' Γ' JB' ΓB')
    (hπ₀ : ∀ u, π₀' (g₀ u) = f₀ (π₀ u)) (hπ₁ : ∀ u, π₁' (g₁ u) = f₁ (π₁ u))
    {ρ : B' →+* A'} (hρ₀ : ∀ b u, π₀' (b • u) = ρ b • π₀' u)
    (hρ₁ : ∀ b u, π₁' (b • u) = ρ b • π₁' u) {η : rankedDetLine R JB ΓB}
    {ω : rankedDetLine R J Γ} {η' : rankedDetLine R' JB' ΓB'}
    {ω' : rankedDetLine R' J' Γ'} (hη : IsPushedBy g₀ g₁ η.1 η'.1)
    (hω : IsPushedBy f₀ f₁ ω.1 ω'.1) (hext : IsExtensionOf π₀ π₁ η.1 ω.1) :
    IsExtensionOf π₀' π₁' η'.1 ω'.1 := by
  cases subsingleton_or_nontrivial R'
  · exact fun s m K _ _ w _ x y _ => (Module.subsingleton R' _).elim _ _
  have : Nontrivial R := (algebraMap R R').domain_nontrivial
  obtain ⟨s⟩ := H.nonempty
  obtain ⟨t₁⟩ := H.nonempty'
  have ht' := H.exists_restrict s t₁
  obtain ⟨t, -, ht⟩ := ht'
  have himg : ∀ p ∈ imageStage (A' := B') g₀ g₁ t.1.1,
      (π₀' p.1, π₁' p.2) ∈ imageStage (A' := A') f₀ f₁ s.1.1 :=
    fun p hp => restrict_mem_imageStage hπ₀ hπ₁ hρ₀ hρ₁ ht hp
  have hex := H'.existsUnique_isExtensionOf ω'
  obtain ⟨ζ, hζ, -⟩ := hex
  have huniq := H'.existsUnique_extendsAt ω'.1
    (s := ⟨(imageStage f₀ f₁ s.1.1, s.1.2), hN.isStage_imageStage s⟩)
    (t := ⟨(imageStage g₀ g₁ t.1.1, t.1.2), hP.isStage_imageStage t⟩) himg
  have e : η' = ζ := huniq.unique
    (extendsAt_imageStage hN hP H H' hπ₀ hπ₁ ht himg ((hN.isPushedBy_iff_pushedAt s).1 hω)
      ((hP.isPushedBy_iff_pushedAt t).1 hη) (IsStageRestriction.extendsAt_of_isExtensionOf hext ht))
    (IsStageRestriction.extendsAt_of_isExtensionOf hζ himg)
  exact e ▸ hζ

/-- An extension has a pullback, and it extends the pullback. -/
theorem exists_pushed_extension
    (hN : IsParamChange φA f₀ f₁ J J' Γ Γ') (hP : IsParamChange φB g₀ g₁ JB JB' ΓB ΓB')
    (H : IsStageRestriction π₀ π₁ J Γ JB ΓB) (H' : IsStageRestriction π₀' π₁' J' Γ' JB' ΓB')
    (hπ₀ : ∀ u, π₀' (g₀ u) = f₀ (π₀ u)) (hπ₁ : ∀ u, π₁' (g₁ u) = f₁ (π₁ u))
    {ρ : B' →+* A'} (hρ₀ : ∀ b u, π₀' (b • u) = ρ b • π₀' u)
    (hρ₁ : ∀ b u, π₁' (b • u) = ρ b • π₁' u) {η : rankedDetLine R JB ΓB}
    {ω : rankedDetLine R J Γ} {ω' : rankedDetLine R' J' Γ'}
    (hω : IsPushedBy f₀ f₁ ω.1 ω'.1) (hext : IsExtensionOf π₀ π₁ η.1 ω.1) :
    ∃ η' : rankedDetLine R' JB' ΓB',
      IsPushedBy g₀ g₁ η.1 η'.1 ∧ IsExtensionOf π₀' π₁' η'.1 ω'.1 := by
  obtain ⟨t⟩ := H.nonempty'
  have hp' := hP.exists_pushMap t
  obtain ⟨p, -, hp⟩ := hp'
  exact ⟨p η, (hp η _).2 rfl,
    isExtensionOf_of_isPushedBy hN hP H H' hπ₀ hπ₁ hρ₀ hρ₁ ((hp η _).2 rfl) hω hext⟩

end LanglandsTheory
