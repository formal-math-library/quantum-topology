import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Extension

/-!
# Extending relative determinants to lattices on a larger disc

Let two pairs of lattices be related by restriction maps that are surjective modulo every stage
of the smaller pair, such that agreeing pairs restrict to agreeing pairs and every member of an
agreeing pair downstairs lifts to a member of one upstairs.  Then every element of the relative
determinant downstairs extends by the identity to exactly one upstairs, linearly in the element.
The surjectivity is only modulo stages, as restriction from the completion along several points to
the completion along some of them is not surjective when the points collide.

## Main definitions

* `LanglandsTheory.RunMul.IsStageRestriction`: the hypotheses on the restriction maps.
* `LanglandsTheory.RunMul.wedgeLeft`: wedging with a given element on the left.

## Main results

* `LanglandsTheory.RunMul.extendsAt_of_stage_le`, `LanglandsTheory.RunMul.extendsAt_of_le_stage`
* `LanglandsTheory.RunMul.IsStageRestriction.existsUnique_isExtensionOf`
* `LanglandsTheory.RunMul.IsStageRestriction.exists_extensionMap`
* `LanglandsTheory.RunMul.IsStageRestriction.surjective_extensionMap`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace LanglandsTheory.RunMul

section WedgeLeft

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- Wedging with a given element on the left. -/
def wedgeLeft (x : ⋀[R]^n M) (m : ℕ) : ⋀[R]^m M →ₗ[R] ⋀[R]^(n + m) M where
  toFun z := ⟨(x : ExteriorAlgebra R M) * z, by
    rw [show ⋀[R]^(n + m) M = ⋀[R]^n M * ⋀[R]^m M from pow_add _ n m]
    exact Submodule.mul_mem_mul x.2 z.2⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' c _ := Subtype.ext (mul_smul_comm c _ _)

/-- Wedging on the left with a product of vectors is wedging with these vectors. -/
theorem wedgeLeft_ιMulti (x : ⋀[R]^n M) {m : ℕ} (w : Fin m → M) :
    wedgeLeft x m (ιMulti R m w) = wedgeRight n w x :=
  rfl

variable {M' : Type u} [AddCommGroup M'] [Module R M'] {q : M →ₗ[R] M'}
  [Module.Finite R M] [Module.Projective R M] [Module.Finite R M'] [Module.Projective R M']

/-- The top exterior power is spanned by products whose last factors lie in the kernel of a
surjection. -/
theorem span_ιMulti_append_ker {m : ℕ} (hq : Function.Surjective q)
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = n + m)
    (hM' : ∀ p, Module.rankAtStalk (R := R) M' p = n) :
    Submodule.span R (Set.range fun p : (Fin n → M) × (Fin m → LinearMap.ker q) =>
      ιMulti R (n + m) (Fin.append p.1 fun i => (p.2 i : M))) = ⊤ := by
  refine top_unique ((span_wedgeRight hq hM hM').ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨⟨z, b⟩, rfl⟩
  have h : Submodule.span R (Set.range (ιMulti R n)) ≤
      (Submodule.span R (Set.range fun p : (Fin n → M) × (Fin m → LinearMap.ker q) =>
        ιMulti R (n + m) (Fin.append p.1 fun i => (p.2 i : M)))).comap
        (wedgeRight n fun i => (b i : M)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, wedgeRight_ιMulti]
    exact Submodule.subset_span ⟨(a, b), rfl⟩
  exact h ((ιMulti_span R n M).ge Submodule.mem_top)

end WedgeLeft

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N₀ N₁ P₀ P₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB : Ideal B}
  {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}

/-- A map that is surjective modulo a submodule descends to a surjection of the quotient by a
submodule that it takes into that one. -/
theorem exists_quotientMap_of_surjective_comp {M N : Type u} [AddCommGroup M] [Module B M]
    [Module R M] [IsScalarTower R B M] [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {π : M →ₗ[R] N} (T : Submodule B M) (S : Submodule A N)
    (hπ : Function.Surjective (S.mkQ.restrictScalars R ∘ₗ π)) (h : ∀ u ∈ T, π u ∈ S) :
    ∃ q : (M ⧸ T) →ₗ[R] N ⧸ S, Function.Surjective q ∧
      ∀ u, q (Submodule.Quotient.mk u) = Submodule.Quotient.mk (π u) := by
  let q : (M ⧸ T) →ₗ[R] N ⧸ S :=
    (T.restrictScalars R).liftQ (S.mkQ.restrictScalars R ∘ₗ π)
      (fun u hu => LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 (h u hu))) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R T).symm.toLinearMap
  have hq : ∀ u, q (Submodule.Quotient.mk u) = Submodule.Quotient.mk (π u) := fun u => rfl
  exact ⟨q, fun v => let ⟨u, hu⟩ := hπ v; ⟨Submodule.Quotient.mk u, (hq u).trans hu⟩, hq⟩

variable (π₀ π₁) in
/-- The hypotheses on restriction maps of two pairs of lattices under which elements of the
relative determinant extend: agreeing pairs restrict to agreeing pairs and are determined by
either member, members lift, restriction is surjective modulo stages, stages are directed, and
below every stage upstairs lies one that restricts into a given stage downstairs. -/
structure IsStageRestriction (J : Ideal A) (Γ : Submodule A (N₀ × N₁)) (JB : Ideal B)
    (ΓB : Submodule B (P₀ × P₁)) : Prop where
  restrict_mem : ∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ Γ
  exists_fst : ∀ u, (∃ q ∈ Γ, q.1 = π₀ u) → ∃ p ∈ ΓB, p.1 = u
  exists_snd : ∀ u, (∃ q ∈ Γ, q.2 = π₁ u) → ∃ p ∈ ΓB, p.2 = u
  eq_zero_fst : ∀ p ∈ Γ, p.1 = 0 → p = 0
  eq_zero_snd : ∀ p ∈ Γ, p.2 = 0 → p = 0
  eq_zero_fst' : ∀ p ∈ ΓB, p.1 = 0 → p = 0
  eq_zero_snd' : ∀ p ∈ ΓB, p.2 = 0 → p = 0
  surjective_fst : ∀ s : Stage R J Γ,
    Function.Surjective ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₀)
  surjective_snd : ∀ s : Stage R J Γ,
    Function.Surjective ((s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₁)
  directed : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1
  directed' : ∀ s t : Stage R JB ΓB, ∃ u : Stage R JB ΓB, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1
  nonempty : Nonempty (Stage R J Γ)
  nonempty' : Nonempty (Stage R JB ΓB)
  exists_restrict : ∀ (s : Stage R J Γ) (t : Stage R JB ΓB),
    ∃ t' : Stage R JB ΓB, t'.1.1 ≤ t.1.1 ∧ ∀ p ∈ t'.1.1, (π₀ p.1, π₁ p.2) ∈ s.1.1

namespace IsStageRestriction

set_option maxHeartbeats 1000000 -- dependent quotient types of two discs

/-- A function that respects combinations is a linear map. -/
theorem exists_linearMap_of_combination {M N : Type u} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (e : M → N)
    (h : ∀ (c : R) x y, e (c • x + y) = c • e x + e y) : ∃ f : M →ₗ[R] N, ∀ x, f x = e x := by
  have hcancel : (-1 : R) • e 0 + e 0 = 0 := by
    nth_rw 2 [← one_smul R (e 0)]
    rw [← add_smul, neg_add_cancel, zero_smul]
  have h₀ : e 0 = e 0 + e 0 := by simpa using h 1 0 0
  have hzero : e 0 = 0 :=
    calc e 0 = (-1 : R) • e 0 + e 0 + e 0 := by rw [hcancel, zero_add]
      _ = 0 := by rw [add_assoc, ← h₀, hcancel]
  exact ⟨{ toFun := e
           map_add' := fun x y => by simpa using h 1 x y
           map_smul' := fun c x => by simpa [hzero] using h c x 0 }, fun _ => rfl⟩

variable (H : IsStageRestriction π₀ π₁ J Γ JB ΓB)
include H

/-- A stage upstairs that restricts into one downstairs has larger rank. -/
theorem exists_rank_add_restrict [Nontrivial R] {s : Stage R J Γ} {t : Stage R JB ΓB}
    (ht : ∀ p ∈ t.1.1, (π₀ p.1, π₁ p.2) ∈ s.1.1) : ∃ m, s.1.2 + m = t.1.2 := by
  obtain ⟨-, ⟨_, _, r₀⟩, -, -⟩ := s.2
  obtain ⟨-, ⟨_, _, t₀⟩, -, -⟩ := t.2
  obtain ⟨q₀, hq₀s, -⟩ := exists_quotientMap_of_surjective_comp (π := π₀)
    (t.1.1.map (LinearMap.fst B P₀ P₁))
    (s.1.1.map (LinearMap.fst A N₀ N₁)) (H.surjective_fst s)
    fun u ⟨p, hp, e⟩ => ⟨_, ht p hp, congrArg π₀ e⟩
  exact exists_rank_add_of_surjective hq₀s t₀ r₀

/-- At a stage of the smaller disc and one that restricts into it, extending is carrying by wedges
along the maps of the quotients. -/
theorem extendsAt_iff_carriesWedge {s : Stage R J Γ}
    {T : Submodule B (P₀ × P₁)} {m : ℕ} (hT : IsStage R JB ΓB T (s.1.2 + m))
    {q₀ : (P₀ ⧸ T.map (LinearMap.fst B P₀ P₁)) →ₗ[R] N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)}
    {q₁ : (P₁ ⧸ T.map (LinearMap.snd B P₀ P₁)) →ₗ[R] N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁)}
    (hq₀ : ∀ u, q₀ (Submodule.Quotient.mk u) = Submodule.Quotient.mk (π₀ u))
    (hq₁ : ∀ u, q₁ (Submodule.Quotient.mk u) = Submodule.Quotient.mk (π₁ u)) :
    ∃ ε : LinearMap.ker q₀ ≃ₗ[R] LinearMap.ker q₁,
      (∀ a : LinearMap.ker q₀, ∃ p, (p ∈ ΓB ∧ (π₀ p.1, π₁ p.2) ∈ s.1.1) ∧
        (a : P₀ ⧸ T.map (LinearMap.fst B P₀ P₁)) = Submodule.Quotient.mk p.1) ∧
      (∀ p, p ∈ ΓB ∧ (π₀ p.1, π₁ p.2) ∈ s.1.1 → ∃ a : LinearMap.ker q₀,
        (a : P₀ ⧸ T.map (LinearMap.fst B P₀ P₁)) = Submodule.Quotient.mk p.1 ∧
          (ε a : P₁ ⧸ T.map (LinearMap.snd B P₀ P₁)) = Submodule.Quotient.mk p.2) ∧
      ∀ (η : Family R JB ΓB) (ω : Family R J Γ),
        ExtendsAt π₀ π₁ η ω s ⟨(T, s.1.2 + m), hT⟩ ↔
          CarriesWedge q₀ q₁ ε (ω s) (η ⟨(T, s.1.2 + m), hT⟩) := by
  have hker := exists_extensionKerEquiv H.restrict_mem H.exists_fst H.exists_snd
    H.eq_zero_fst H.eq_zero_snd H.eq_zero_fst' H.eq_zero_snd'
    (t := ⟨(T, s.1.2 + m), hT⟩) hq₀ hq₁
  obtain ⟨hlift₀, -, ε, hε⟩ := hker
  refine ⟨ε, hlift₀, hε, fun η ω => ?_⟩
  refine Iff.trans ?_ (carriesWedge_iff_lift (Submodule.Quotient.mk_surjective _)
    (Submodule.Quotient.mk_surjective _)
    (π₀ := (T.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R)
    (π₁ := (T.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R)
    (p₀ := (s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₀)
    (p₁ := (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₁)
    (LinearMap.ext fun u => (hq₀ u).symm) (LinearMap.ext fun u => (hq₁ u).symm) hε hlift₀ _ _)
  refine ⟨fun h w hw x y hxy => h m rfl w hw x y _ _ rfl rfl ?_,
    fun h l hl w hw x y Z W hZ hW hxy => ?_⟩
  · exact (congrArg (ω s) (map_map_apply _ _ _)).trans (hxy.trans (map_map_apply _ _ _).symm)
  · obtain rfl : l = m := Nat.add_left_cancel hl
    obtain rfl := Subtype.ext hZ
    obtain rfl := Subtype.ext hW
    exact h w hw x y ((congrArg (ω s) (map_map_apply _ _ _)).symm.trans
      (hxy.trans (map_map_apply _ _ _)))

/-- Extending at a pair of stages is carrying along two surjections with identified kernels. -/
theorem exists_carriesWedge_iff {s : Stage R J Γ} {T : Submodule B (P₀ × P₁)} {m : ℕ}
    (hT : IsStage R JB ΓB T (s.1.2 + m)) (ht : ∀ p ∈ T, (π₀ p.1, π₁ p.2) ∈ s.1.1) :
    ∃ (q₀ : (P₀ ⧸ T.map (LinearMap.fst B P₀ P₁)) →ₗ[R] N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁))
      (q₁ : (P₁ ⧸ T.map (LinearMap.snd B P₀ P₁)) →ₗ[R] N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁))
      (ε : LinearMap.ker q₀ ≃ₗ[R] LinearMap.ker q₁), Function.Surjective q₀ ∧
      Function.Surjective q₁ ∧ ∀ (η : Family R JB ΓB) (ω' : Family R J Γ),
        ExtendsAt π₀ π₁ η ω' s ⟨(T, s.1.2 + m), hT⟩ ↔
          CarriesWedge q₀ q₁ ε (ω' s) (η ⟨(T, s.1.2 + m), hT⟩) := by
  obtain ⟨q₀, hq₀s, hq₀⟩ := exists_quotientMap_of_surjective_comp (π := π₀)
    (T.map (LinearMap.fst B P₀ P₁))
    (s.1.1.map (LinearMap.fst A N₀ N₁)) (H.surjective_fst s)
    fun u ⟨p, hp, e⟩ => ⟨_, ht p hp, congrArg π₀ e⟩
  obtain ⟨q₁, hq₁s, hq₁⟩ := exists_quotientMap_of_surjective_comp (π := π₁)
    (T.map (LinearMap.snd B P₀ P₁))
    (s.1.1.map (LinearMap.snd A N₀ N₁)) (H.surjective_snd s)
    fun u ⟨p, hp, e⟩ => ⟨_, ht p hp, congrArg π₁ e⟩
  obtain ⟨ε, -, -, hiff⟩ := H.extendsAt_iff_carriesWedge hT hq₀ hq₁
  exact ⟨q₀, q₁, ε, hq₀s, hq₁s, hiff⟩

/-- At a pair of stages one element upstairs extends a given family downstairs. -/
theorem existsUnique_extendsAt (ω' : Family R J Γ) {s : Stage R J Γ} {t : Stage R JB ΓB}
    (ht : ∀ p ∈ t.1.1, (π₀ p.1, π₁ p.2) ∈ s.1.1) :
    ∃! η : rankedDetLine R JB ΓB, ExtendsAt π₀ π₁ η.1 ω' s t := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (rankedDetLine R JB ΓB)
    exact ⟨0, fun m _ w _ x y X Y _ _ _ => (Module.subsingleton R _).elim _ _,
      fun η _ => Subsingleton.elim _ _⟩
  obtain ⟨m, hm⟩ := H.exists_rank_add_restrict ht
  obtain ⟨⟨T, k⟩, hT⟩ := t
  obtain rfl : s.1.2 + m = k := hm
  obtain ⟨-, ⟨_, _, r₀⟩, ⟨_, _, r₁⟩, -⟩ := s.2
  obtain ⟨-, ⟨_, _, t₀⟩, ⟨_, _, t₁⟩, -⟩ := id hT
  obtain ⟨q₀, q₁, ε, hq₀s, hq₁s, hiff⟩ := H.exists_carriesWedge_iff hT ht
  obtain ⟨ψ, hψ, huniq⟩ := existsUnique_carriesWedge_down hq₀s hq₁s ε t₀ t₁ r₀ r₁ (ω' s)
  have hbij := bijective_atStage H.eq_zero_fst' H.eq_zero_snd' H.directed'
    (⟨(T, s.1.2 + m), hT⟩ : Stage R JB ΓB)
  obtain ⟨η, hη⟩ := hbij.2 ψ
  have hη' : η.1 ⟨(T, s.1.2 + m), hT⟩ = ψ := hη
  refine ⟨η, (hiff η.1 ω').2 ?_, fun η' h' => hbij.1 (Eq.trans ?_ hη.symm)⟩
  · rw [hη']
    exact hψ
  · exact huniq (η'.1 ⟨(T, s.1.2 + m), hT⟩) ((hiff η'.1 ω').1 h')

/-- At a pair of stages every element upstairs extends one downstairs. -/
theorem exists_extendsAt (η : rankedDetLine R JB ΓB) {s : Stage R J Γ} {t : Stage R JB ΓB}
    (ht : ∀ p ∈ t.1.1, (π₀ p.1, π₁ p.2) ∈ s.1.1) :
    ∃ ω' : rankedDetLine R J Γ, ExtendsAt π₀ π₁ η.1 ω'.1 s t := by
  cases subsingleton_or_nontrivial R
  · exact ⟨0, fun m _ w _ x y X Y _ _ _ => (Module.subsingleton R _).elim _ _⟩
  obtain ⟨m, hm⟩ := H.exists_rank_add_restrict ht
  obtain ⟨⟨T, k⟩, hT⟩ := t
  obtain rfl : s.1.2 + m = k := hm
  obtain ⟨-, ⟨_, _, r₀⟩, ⟨_, _, r₁⟩, -⟩ := s.2
  obtain ⟨-, ⟨_, _, t₀⟩, ⟨_, _, t₁⟩, -⟩ := id hT
  obtain ⟨q₀, q₁, ε, hq₀s, hq₁s, hiff⟩ := H.exists_carriesWedge_iff hT ht
  obtain ⟨φ, hφ, -⟩ := existsUnique_carriesWedge_up hq₀s hq₁s ε t₀ t₁ r₀ r₁
    (η.1 ⟨(T, s.1.2 + m), hT⟩)
  obtain ⟨ω', hω'⟩ := (bijective_atStage H.eq_zero_fst H.eq_zero_snd H.directed s).2 φ
  exact ⟨ω', (hiff η.1 ω'.1).2 ((show ω'.1 s = φ from hω') ▸ hφ)⟩

/-- Extending at a stage of the smaller disc gives extending at each larger one. -/
theorem extendsAt_of_stage_le {ω : Family R JB ΓB} {ω' : Family R J Γ} (hω' : IsCompatible ω')
    {s s' : Stage R J Γ} {t : Stage R JB ΓB} (hle : s'.1.1 ≤ s.1.1)
    (ht : ∀ p ∈ t.1.1, (π₀ p.1, π₁ p.2) ∈ s'.1.1) (h : ExtendsAt π₀ π₁ ω ω' s' t) :
    ExtendsAt π₀ π₁ ω ω' s t := by
  intro m hm w hw x y X Y hX hY hxy
  cases subsingleton_or_nontrivial R
  · exact (Module.subsingleton R _).elim _ _
  obtain ⟨⟨T, k⟩, hT⟩ := t
  obtain rfl : s.1.2 + m = k := hm
  obtain rfl := Subtype.ext hX
  obtain rfl := Subtype.ext hY
  obtain ⟨l, hl⟩ := exists_rank_add hle
  obtain ⟨⟨K', k'⟩, hK'⟩ := s'
  obtain rfl : s.1.2 + l = k' := hl
  obtain ⟨-, ⟨_, _, r₀⟩, -, -⟩ := s.2
  obtain ⟨-, ⟨_, _, a₀⟩, -, -⟩ := id hK'
  obtain ⟨-, ⟨_, _, t₀⟩, -, -⟩ := id hT
  obtain ⟨q₀, hq₀s, hq₀⟩ := exists_quotientMap_of_surjective_comp (π := π₀)
    (T.map (LinearMap.fst B P₀ P₁))
    (s.1.1.map (LinearMap.fst A N₀ N₁)) (H.surjective_fst s)
    fun u ⟨p, hp, e⟩ => ⟨_, hle (ht p hp), congrArg π₀ e⟩
  obtain ⟨q₁, -, hq₁⟩ := exists_quotientMap_of_surjective_comp (π := π₁)
    (T.map (LinearMap.snd B P₀ P₁))
    (s.1.1.map (LinearMap.snd A N₀ N₁)) (H.surjective_snd s)
    fun u ⟨p, hp, e⟩ => ⟨_, hle (ht p hp), congrArg π₁ e⟩
  obtain ⟨Q₀, hQ₀s, hQ₀⟩ := exists_quotientMap_of_surjective_comp (π := π₀)
    (T.map (LinearMap.fst B P₀ P₁))
    (K'.map (LinearMap.fst A N₀ N₁)) (H.surjective_fst ⟨(K', s.1.2 + l), hK'⟩)
    fun u ⟨p, hp, e⟩ => ⟨_, ht p hp, congrArg π₀ e⟩
  obtain ⟨Q₁, -, hQ₁⟩ := exists_quotientMap_of_surjective_comp (π := π₁)
    (T.map (LinearMap.snd B P₀ P₁))
    (K'.map (LinearMap.snd A N₀ N₁)) (H.surjective_snd ⟨(K', s.1.2 + l), hK'⟩)
    fun u ⟨p, hp, e⟩ => ⟨_, ht p hp, congrArg π₁ e⟩
  obtain ⟨e, he⟩ := exists_rank_add_of_surjective hQ₀s t₀ a₀
  obtain rfl : m = l + e := Nat.add_left_cancel (he.symm.trans (add_assoc _ _ _))
  obtain ⟨hlift₀, -, ε, hε⟩ := exists_extensionKerEquiv H.restrict_mem H.exists_fst H.exists_snd
    H.eq_zero_fst H.eq_zero_snd H.eq_zero_fst' H.eq_zero_snd'
    (t := ⟨(T, s.1.2 + (l + e)), hT⟩) hq₀ hq₁
  obtain ⟨hlift', -, -⟩ := exists_extensionKerEquiv H.restrict_mem H.exists_fst H.exists_snd
    H.eq_zero_fst H.eq_zero_snd H.eq_zero_fst' H.eq_zero_snd'
    (s := ⟨(K', s.1.2 + l), hK'⟩) (t := ⟨(T, s.1.2 + (l + e)), hT⟩) hQ₀ hQ₁
  -- the kernel upstairs maps onto the kernel between the two stages downstairs
  let r := (Submodule.factor (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hle)).restrictScalars R
  have hr : Function.Surjective r := factor_restrictScalars_surjective _
  have hrQ : ∀ a, r (Q₀ a) = q₀ a := fun a => by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [hQ₀, hq₀]
    rfl
  let ρ : LinearMap.ker q₀ →ₗ[R] LinearMap.ker r :=
    (Q₀ ∘ₗ (LinearMap.ker q₀).subtype).codRestrict _ fun a =>
      LinearMap.mem_ker.2 ((hrQ _).trans a.2)
  have hρ : Function.Surjective ρ := fun z => by
    obtain ⟨a, ha⟩ := hQ₀s z.1
    exact ⟨⟨a, LinearMap.mem_ker.2 ((hrQ a).symm.trans ((congrArg r ha).trans z.2))⟩,
      Subtype.ext ha⟩
  obtain ⟨⟨_, _⟩, hk₀⟩ := kerRank hq₀s t₀ r₀
  obtain ⟨⟨_, _⟩, hkr⟩ := kerRank hr a₀ r₀
  let π₀' := (T.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R
  let π₁' := (T.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R
  let t' : Stage R JB ΓB := ⟨(T, s.1.2 + (l + e)), hT⟩
  -- both sides are linear in the product of the kernel vectors
  let F : ⋀[R]^(l + e) (LinearMap.ker q₀) →ₗ[R] _ := ω t' ∘ₗ
    wedgeLeft (exteriorPower.map _ π₀' x) _ ∘ₗ exteriorPower.map _ (LinearMap.ker q₀).subtype
  let G : ⋀[R]^(l + e) (LinearMap.ker q₀) →ₗ[R] _ :=
    wedgeLeft (exteriorPower.map _ π₁' y) _ ∘ₗ
      exteriorPower.map _ ((LinearMap.ker q₁).subtype ∘ₗ ε.toLinearMap)
  have hFG : ∀ (v : Fin (l + e) → P₀ × P₁) (a : Fin (l + e) → LinearMap.ker q₀),
      (∀ i, (a i : _) = π₀' (v i).1 ∧ (ε (a i) : _) = π₁' (v i).2) →
        (F (ιMulti R _ a) = G (ιMulti R _ a) ↔
          Relates ω t' (wedgeRight s.1.2 (fun i => (v i).1) x)
            (wedgeRight s.1.2 (fun i => (v i).2) y)) := fun v a hva => by
    unfold Relates
    rw [map_wedgeRight, map_wedgeRight]
    simp only [F, G, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, wedgeLeft_ιMulti]
    refine Iff.of_eq (congrArg₂ (fun f g => ω t' (wedgeRight s.1.2 f _) = wedgeRight s.1.2 g _)
      (funext fun i => (hva i).1) (funext fun i => (hva i).2))
  suffices hFG' : F = G by
    choose a ha hεa using fun i => hε (w i) (hw i)
    exact (hFG w a fun i => ⟨ha i, hεa i⟩).1 (by rw [hFG'])
  refine LinearMap.ext_on (span_ιMulti_append_ker hρ hk₀ hkr) ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have hb : ∀ i, Q₀ ((b i : LinearMap.ker q₀) : P₀ ⧸ T.map (LinearMap.fst B P₀ P₁)) = 0 :=
    fun i => congrArg Subtype.val (b i).2
  choose p hp hpa using fun i => hlift₀ (a i)
  choose p' hp' hpb using fun i => hlift' ⟨_, LinearMap.mem_ker.2 (hb i)⟩
  have hv : ∀ i, Fin.append p p' i ∈ ΓB ∧
      (π₀ (Fin.append p p' i).1, π₁ (Fin.append p p' i).2) ∈ s.1.1 :=
    Fin.addCases (fun i => by simpa using hp i)
      fun i => by simpa using And.intro (hp' i).1 (hle (hp' i).2)
  refine (hFG (Fin.append p p') _ fun i => ?_).2 ?_
  · obtain ⟨a', ha', hεa'⟩ := hε _ (hv i)
    suffices Fin.append a (fun i => (b i : LinearMap.ker q₀)) i = a' from this ▸ ⟨ha', hεa'⟩
    refine Subtype.ext (Eq.trans ?_ ha'.symm)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact hpa i
    · simp only [Fin.append_right]
      exact hpb i
  · have hxy' : Relates ω' ⟨(K', s.1.2 + l), hK'⟩
        (exteriorPower.map _ π₀ (wedgeRight s.1.2 (fun i => (p i).1) x))
        (exteriorPower.map _ π₁ (wedgeRight s.1.2 (fun i => (p i).2) y)) :=
      isCompatible_iff.1 hω' s ⟨(K', s.1.2 + l), hK'⟩ hle l rfl
        (fun i => (π₀ (p i).1, π₁ (p i).2)) (fun i => (hp i).2) _ _ _ _
        (congrArg Subtype.val (map_wedgeRight π₀ (fun i => (p i).1) x))
        (congrArg Subtype.val (map_wedgeRight π₁ (fun i => (p i).2) y)) hxy
    exact h e (add_assoc _ _ _) p' hp' _ _ _ _
      (coe_wedgeRight_wedgeRight _ _ _ (funext fun i => Fin.addCases (by simp) (by simp) i) x).symm
      (coe_wedgeRight_wedgeRight _ _ _ (funext fun i => Fin.addCases (by simp) (by simp) i) y).symm
      hxy'

omit H in
/-- Extending at a stage upstairs gives extending at each larger one. -/
theorem extendsAt_of_le_stage {ω : Family R JB ΓB} {ω' : Family R J Γ} (hω : IsCompatible ω)
    {s : Stage R J Γ} {K t : Stage R JB ΓB} (htK : t.1.1 ≤ K.1.1)
    (hKs : ∀ p ∈ K.1.1, (π₀ p.1, π₁ p.2) ∈ s.1.1) (h : ExtendsAt π₀ π₁ ω ω' s t) :
    ExtendsAt π₀ π₁ ω ω' s K := by
  intro m hm w hw x y X Y hX hY hxy
  cases subsingleton_or_nontrivial R
  · exact (Module.subsingleton R _).elim _ _
  obtain ⟨l, hl⟩ := exists_rank_add htK
  obtain ⟨⟨K, k⟩, hK⟩ := K
  obtain rfl : s.1.2 + m = k := hm
  obtain rfl := Subtype.ext hX
  obtain rfl := Subtype.ext hY
  obtain ⟨⟨T, k'⟩, hT⟩ := t
  obtain rfl : s.1.2 + m + l = k' := hl
  obtain ⟨-, -, ⟨_, _, r₁⟩, -⟩ := id hK
  obtain ⟨-, -, ⟨_, _, t₁⟩, -⟩ := id hT
  let q := (Submodule.factor
    (Submodule.map_mono (f := LinearMap.snd B P₀ P₁) htK)).restrictScalars R
  let ρ := (T.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R
  obtain ⟨Z, hZ⟩ := exteriorPower.map_surjective
    (f := (K.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ω ⟨(K, s.1.2 + m), hK⟩ (exteriorPower.map (s.1.2 + m)
      ((K.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R)
      (wedgeRight _ (fun i => (w i).1) x)))
  refine hZ.symm.trans (sub_eq_zero.1 ?_)
  rw [show (K.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R = q ∘ₗ ρ from
      LinearMap.ext fun _ => rfl, ← map_map_apply, ← map_map_apply, ← map_sub]
  refine map_eq_zero_of_wedgeRight_eq_zero (factor_restrictScalars_surjective _) t₁ r₁
    (Submodule.span_univ (R := R)) fun a _ => ?_
  have hlift : ∀ i, ∃ v ∈ K, ρ v.2 = (a i : P₁ ⧸ T.map (LinearMap.snd B P₀ P₁)) := fun i => by
    obtain ⟨b, hb⟩ := a i
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨v, hv, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hb
    exact ⟨v, hv, rfl⟩
  choose v hv hva using hlift
  have down := isCompatible_iff.1 hω ⟨(K, s.1.2 + m), hK⟩ ⟨(T, s.1.2 + m + l), hT⟩ htK l rfl v hv
    (wedgeRight _ (fun i => (w i).1) x) Z _ _ rfl rfl hZ.symm
  have ext := h (m + l) (add_assoc _ _ _).symm (Fin.append w v)
    (Fin.addCases (fun i => by simpa using hw i)
      fun i => by simpa using And.intro (hK.1 (hv i)) (hKs _ (hv i)))
    x y (wedgeRight _ (fun i => (v i).1) (wedgeRight _ (fun i => (w i).1) x))
    (wedgeRight _ (fun i => (v i).2) (wedgeRight _ (fun i => (w i).2) y))
    (coe_wedgeRight_wedgeRight _ _ _ (funext fun i => Fin.addCases (by simp) (by simp) i) x)
    (coe_wedgeRight_wedgeRight _ _ _ (funext fun i => Fin.addCases (by simp) (by simp) i) y) hxy
  have hd := down.symm.trans ext
  rw [map_wedgeRight, map_wedgeRight] at hd
  rw [map_sub, sub_eq_zero, ← funext hva]
  exact hd

/-- **Every element of the relative determinant extends uniquely.** -/
theorem existsUnique_isExtensionOf (ω' : rankedDetLine R J Γ) :
    ∃! η : rankedDetLine R JB ΓB, IsExtensionOf π₀ π₁ η.1 ω'.1 := by
  obtain ⟨s₀⟩ := H.nonempty
  obtain ⟨t₁⟩ := H.nonempty'
  obtain ⟨t₀, -, ht₀⟩ := H.exists_restrict s₀ t₁
  obtain ⟨η, hη, huniq⟩ := H.existsUnique_extendsAt ω'.1 ht₀
  refine ⟨η, fun s m K hK hKs w hw x y hxy => ?_, fun η' hη' => huniq _ ?_⟩
  · obtain ⟨s', hs', hs₀⟩ := H.directed s s₀
    obtain ⟨t, htK, ht₀'⟩ := H.directed' ⟨(K, s.1.2 + m), hK⟩ t₀
    obtain ⟨t', htt, ht'⟩ := H.exists_restrict s' t
    obtain ⟨η', hη', -⟩ := H.existsUnique_extendsAt ω'.1 ht'
    obtain rfl : η' = η := huniq _ (extendsAt_of_le_stage η'.2 (htt.trans ht₀') ht₀
      (H.extendsAt_of_stage_le ω'.2 hs₀ ht' hη'))
    exact extendsAt_of_le_stage η'.2 (K := ⟨(K, s.1.2 + m), hK⟩) (htt.trans htK) hKs
      (H.extendsAt_of_stage_le ω'.2 hs' ht' hη') m rfl w hw x y _ _ rfl rfl hxy
  · intro m hm w hw x y X Y hX hY hxy
    obtain ⟨⟨K, k⟩, hK⟩ := t₀
    obtain rfl : s₀.1.2 + m = k := hm
    obtain rfl := Subtype.ext hX
    obtain rfl := Subtype.ext hY
    exact hη' s₀ m K hK ht₀ w hw x y hxy

omit H in
/-- An equality of combinations downstairs gives one of the products with vectors of the kernel. -/
theorem map_wedgeRight_combination {L M M'' : Type u} [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M''] [Module.Finite R M]
    [Module.Projective R M] [Module.Finite R M''] [Module.Projective R M''] {q : M →ₗ[R] M''}
    (hq : Function.Surjective q) {n m : ℕ}
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = n + m)
    (hM'' : ∀ p, Module.rankAtStalk (R := R) M'' p = n) {ρ : L →ₗ[R] M} {p : L →ₗ[R] M''}
    (hp : ∀ u, q (ρ u) = p u) {w : Fin m → L} (hw : ∀ i, p (w i) = 0) {c : R} {z z' y : ⋀[R]^n L}
    (h : c • exteriorPower.map n p z + exteriorPower.map n p z' = exteriorPower.map n p y) :
    c • exteriorPower.map (n + m) ρ (wedgeRight n w z) +
        exteriorPower.map (n + m) ρ (wedgeRight n w z') =
      exteriorPower.map (n + m) ρ (wedgeRight n w y) := by
  rw [← map_smul, ← map_add, ← map_smul, ← map_add, map_wedgeRight, map_wedgeRight]
  refine wedgeRight_eq_of_map_eq hq hM hM'' ?_ fun i => (hp (w i)).trans (hw i)
  rw [map_map_apply, map_map_apply, show q ∘ₗ ρ = p from LinearMap.ext hp, map_add, map_smul]
  exact h

/-- A combination of extensions extends the combination. -/
theorem isExtensionOf_combination {η η' : Family R JB ΓB} {ω ω' : Family R J Γ}
    (h : IsExtensionOf π₀ π₁ η ω) (h' : IsExtensionOf π₀ π₁ η' ω') (c : R) :
    IsExtensionOf π₀ π₁ (c • η + η') (c • ω + ω') := fun s m K hK hKs w hw x _ hxy =>
  have hs := H.surjective_snd s
  (exteriorPower.map_surjective hs (ω s _)).elim fun z hz =>
  (exteriorPower.map_surjective hs (ω' s _)).elim fun z' hz' =>
  (exists_quotientMap_of_surjective_comp (π := π₁) (K.map (LinearMap.snd B P₀ P₁))
    (s.1.1.map (LinearMap.snd A N₀ N₁)) hs
    fun _ ⟨p, hp, e⟩ => ⟨_, hKs p hp, congrArg π₁ e⟩).elim fun _ hq =>
  have := s.2.2.2.1.1
  have := s.2.2.2.1.2.1
  have := hK.2.2.1.1
  have := hK.2.2.1.2.1
  ((congrArg₂ (c • · + ·)
      (h s m K hK hKs w hw x z (hz.symm.trans (map_map_apply _ _ _).symm))
      (h' s m K hK hKs w hw x z' (hz'.symm.trans (map_map_apply _ _ _).symm))).trans
    (map_wedgeRight_combination (ρ := (K.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R)
      (p := (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₁)
      hq.1 hK.2.2.1.2.2 s.2.2.2.1.2.2 hq.2
      (fun i => (Submodule.Quotient.mk_eq_zero _).2 ⟨_, (hw i).2, rfl⟩)
      ((congrArg₂ (c • · + ·) hz hz').trans (hxy.trans (map_map_apply _ _ _)))))

/-- **Extension is linear.** -/
theorem exists_extensionMap :
    ∃ e : rankedDetLine R J Γ →ₗ[R] rankedDetLine R JB ΓB,
      ∀ ω' η, IsExtensionOf π₀ π₁ η.1 ω'.1 ↔ η = e ω' := by
  choose e he huniq using fun ω' => H.existsUnique_isExtensionOf ω'
  have hlin : ∀ (c : R) (ω ω' : rankedDetLine R J Γ), e (c • ω + ω') = c • e ω + e ω' :=
    fun c ω ω' => by
      refine (huniq (c • ω + ω') (c • e ω + e ω') ?_).symm
      simp only [Submodule.coe_add, Submodule.coe_smul]
      exact H.isExtensionOf_combination (he ω) (he ω') c
  obtain ⟨f, hf⟩ := exists_linearMap_of_combination e hlin
  refine ⟨f, fun ω' η => ⟨fun h => (huniq ω' η h).trans (hf ω').symm, fun h => ?_⟩⟩
  rw [h, hf]
  exact he ω'

omit H in
/-- An extension extends at every pair of stages. -/
theorem extendsAt_of_isExtensionOf {η : Family R JB ΓB} {ω' : Family R J Γ}
    (h : IsExtensionOf π₀ π₁ η ω') {s : Stage R J Γ} {t : Stage R JB ΓB}
    (ht : ∀ p ∈ t.1.1, (π₀ p.1, π₁ p.2) ∈ s.1.1) : ExtendsAt π₀ π₁ η ω' s t := by
  intro m hm w hw x y X Y hX hY hxy
  obtain ⟨⟨K, k⟩, hK⟩ := t
  obtain rfl : s.1.2 + m = k := hm
  obtain rfl := Subtype.ext hX
  obtain rfl := Subtype.ext hY
  exact h s m K hK ht w hw x y hxy

/-- **Extension is surjective.** -/
theorem surjective_extensionMap {e : rankedDetLine R J Γ →ₗ[R] rankedDetLine R JB ΓB}
    (he : ∀ ω' η, IsExtensionOf π₀ π₁ η.1 ω'.1 ↔ η = e ω') : Function.Surjective e :=
  H.nonempty.elim fun s₀ => H.nonempty'.elim fun t₁ =>
    (H.exists_restrict s₀ t₁).elim fun _ ht η => (H.exists_extendsAt η ht.2).elim fun ω' hω' =>
      ⟨ω', (H.existsUnique_extendsAt ω'.1 ht.2).unique
        (extendsAt_of_isExtensionOf ((he ω' _).2 rfl) ht.2) hω'⟩

end IsStageRestriction

end LanglandsTheory.RunMul

end
