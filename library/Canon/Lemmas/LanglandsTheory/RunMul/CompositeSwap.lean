import Canon.Lemmas.LanglandsTheory.RunMul.CompositeStages
import Canon.Lemmas.LanglandsTheory.RunMul.ExtensionStages

/-!
# Composites of extensions from two separate discs do not depend on the order

Let elements of two relative determinants on two small discs be extended to a large disc on which
the first changes a lattice only near the first disc and the second only near the second.  On
stages of rank the sum of the two ranks, where lifts with prescribed images on both small discs
exist, composing the first with the second carries a product of vectors to the product of what
the two carry, in either order, and the two reorderings have the same sign as the source and the
target have the same rank.

## Main results

* `LanglandsTheory.RunMul.relates_composite_append`: a composite of extensions at a product.
* `LanglandsTheory.RunMul.isComposite_swap`: the composites in the two orders agree.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace LanglandsTheory.RunMul

section Relates

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {P₀ P₁ : Type u} [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {J : Ideal B} {Γ : Submodule B (P₀ × P₁)} {ω : Family R J Γ}

/-- What a family relates is closed under combinations. -/
theorem relates_sum_smul {ι : Type*} [Fintype ι] {s : Stage R J Γ} (f : ι → R)
    {x : ι → ⋀[R]^s.1.2 P₀} {y : ι → ⋀[R]^s.1.2 P₁} (h : ∀ i, Relates ω s (x i) (y i)) :
    Relates ω s (∑ i, f i • x i) (∑ i, f i • y i) := by
  simp only [Relates, map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (f i • ·) (h i)

/-- Products of vectors reordered in the same way are related when they are. -/
theorem relates_ιMulti_comp {n n' : ℕ} {K : Submodule B (P₀ × P₁)} {h : IsStage R J Γ K n}
    {h' : IsStage R J Γ K n'} (hn : n = n') (e : Fin n' ≃ Fin n) {v : Fin n → P₀} {ι : Type*}
    [Fintype ι] {f : ι → R} {w : ι → Fin n → P₁}
    (hr : Relates ω ⟨(K, n), h⟩ (ιMulti R n v) (∑ i, f i • ιMulti R n (w i))) :
    Relates ω ⟨(K, n'), h'⟩ (ιMulti R n' (v ∘ e)) (∑ i, f i • ιMulti R n' (w i ∘ e)) := by
  subst hn
  simp only [AlternatingMap.map_perm, smul_comm (f _), ← Finset.smul_sum]
  simp only [Relates, Units.smul_def, map_zsmul] at hr ⊢
  rw [hr]

/-- The two orders of two groups of vectors differ by a permutation of the places. -/
theorem append_comp_finAddFlip {P : Type*} {a b : ℕ} (u : Fin a → P) (c : Fin b → P) :
    Fin.append u c ∘ (finAddFlip : Fin (b + a) ≃ Fin (a + b)) = Fin.append c u :=
  funext fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [finAddFlip_apply_castAdd]
    · simp [finAddFlip_apply_natAdd]

/-- Related products of two groups of vectors are related with the groups exchanged. -/
theorem relates_append_comm {a b : ℕ} {K : Submodule B (P₀ × P₁)}
    {h : IsStage R J Γ K (a + b)} {h' : IsStage R J Γ K (b + a)} {u : Fin a → P₀}
    {c : Fin b → P₀} {ι : Type*} [Fintype ι] {f : ι → R} {z : ι → Fin a → P₁}
    {q : ι → Fin b → P₁}
    (hr : Relates ω ⟨(K, a + b), h⟩ (ιMulti R (a + b) (Fin.append u c))
      (∑ i, f i • ιMulti R (a + b) (Fin.append (z i) (q i)))) :
    Relates ω ⟨(K, b + a), h'⟩ (ιMulti R (b + a) (Fin.append c u))
      (∑ i, f i • ιMulti R (b + a) (Fin.append (q i) (z i))) := by
  have := relates_ιMulti_comp (h' := h') (add_comm a b) finAddFlip hr
  simpa only [append_comp_finAddFlip] using this

/-- Elements of a relative determinant with one value at a stage are equal. -/
theorem eq_of_value_eq (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)
    (s : Stage R J Γ) {η η' : rankedDetLine R J Γ} (h : η.1 s = η'.1 s) : η = η' :=
  (bijective_atStage hΓ₀ hΓ₁ hdir s).1 h

end Relates

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {J : Ideal B}
  {A A' : Type u} [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A'] {I : Ideal A}
  {I' : Ideal A'} {N₀ N₁ M₀ M₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀]
  [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]
  [AddCommGroup M₀] [Module A' M₀] [Module R M₀] [IsScalarTower R A' M₀] [AddCommGroup M₁]
  [Module A' M₁] [Module R M₁] [IsScalarTower R A' M₁] {Δ : Submodule A (N₀ × N₁)}
  {Δ' : Submodule A' (M₀ × M₁)}

section Append

variable {P₀ P₁ P₂ : Type u} [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] [AddCommGroup P₂]
  [Module B P₂] [Module R P₂] [IsScalarTower R B P₂] {Γ₀₁ : Submodule B (P₀ × P₁)}
  {Γ₁₂ : Submodule B (P₁ × P₂)} {Γ₀₂ : Submodule B (P₀ × P₂)} {π₀ : P₀ →ₗ[R] N₀}
  {π₁ : P₁ →ₗ[R] N₁} {ρ₁ : P₁ →ₗ[R] M₀} {ρ₂ : P₂ →ₗ[R] M₁}

/-- **A composite of extensions from two discs at a product of vectors**: it carries vectors
wedged with vectors common near the first disc to what the two elements carry, wedged. -/
theorem relates_composite_append {η₁ : Family R J Γ₀₁} {η₂ : Family R J Γ₁₂}
    {ω : Family R J Γ₀₂} {ω₁ : Family R I Δ} {ω₂ : Family R I' Δ'}
    (h₁ : IsExtensionOf π₀ π₁ η₁ ω₁) (h₂ : IsExtensionOf ρ₁ ρ₂ η₂ ω₂)
    (hω : IsComposite η₁ η₂ ω) {a b : ℕ} {S : Submodule A (N₀ × N₁)} {hS : IsStage R I Δ S a}
    {S' : Submodule A' (M₀ × M₁)} {hS' : IsStage R I' Δ' S' b} {T₀₁ : Submodule B (P₀ × P₁)}
    {T₁₂ : Submodule B (P₁ × P₂)} {T₀₂ : Submodule B (P₀ × P₂)}
    (hT₀₁ : IsStage R J Γ₀₁ T₀₁ (a + b)) (hT₁₂ : IsStage R J Γ₁₂ T₁₂ (a + b))
    {hT₀₂ : IsStage R J Γ₀₂ T₀₂ (a + b)}
    (ea : T₀₁.map (LinearMap.fst B P₀ P₁) = T₀₂.map (LinearMap.fst B P₀ P₂))
    (eb : T₀₁.map (LinearMap.snd B P₀ P₁) = T₁₂.map (LinearMap.fst B P₁ P₂))
    (ec : T₁₂.map (LinearMap.snd B P₁ P₂) = T₀₂.map (LinearMap.snd B P₀ P₂))
    (hr₁ : ∀ p ∈ T₀₁, (π₀ p.1, π₁ p.2) ∈ S) (hr₂ : ∀ p ∈ T₁₂, (ρ₁ p.1, ρ₂ p.2) ∈ S')
    {u : Fin a → P₀} {c : Fin b → P₀ × P₁} (hc : ∀ i, c i ∈ Γ₀₁ ∧ (π₀ (c i).1, π₁ (c i).2) ∈ S)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ι → R} {z : ι → Fin a → P₁ × P₂}
    (hz : ∀ i l, z i l ∈ Γ₁₂ ∧ (ρ₁ (z i l).1, ρ₂ (z i l).2) ∈ S') {e : κ → R}
    {q : κ → Fin b → P₂}
    (hd : Relates ω₁ ⟨(S, a), hS⟩ (exteriorPower.map a π₀ (ιMulti R a u))
      (exteriorPower.map a π₁ (∑ i, d i • ιMulti R a fun l => (z i l).1)))
    (he : Relates ω₂ ⟨(S', b), hS'⟩ (exteriorPower.map b ρ₁ (ιMulti R b fun l => (c l).2))
      (exteriorPower.map b ρ₂ (∑ j, e j • ιMulti R b (q j)))) :
    Relates ω ⟨(T₀₂, a + b), hT₀₂⟩ (ιMulti R (a + b) (Fin.append u fun l => (c l).1))
      (∑ p : ι × κ, (d p.1 * e p.2) •
        ιMulti R (a + b) (Fin.append (fun l => (z p.1 l).2) (q p.2))) := by
  have step₁ := h₁ ⟨(S, a), hS⟩ b T₀₁ hT₀₁ hr₁ c hc _ _ hd
  simp only [map_sum, map_smul, LanglandsSpectral.wedgeRight_ιMulti] at step₁
  have step₂ : ∀ i, Relates η₂ ⟨(T₁₂, a + b), hT₁₂⟩
      (ιMulti R (a + b) (Fin.append (fun l => (z i l).1) fun l => (c l).2))
      (∑ j, e j • ιMulti R (a + b) (Fin.append (fun l => (z i l).2) (q j))) := fun i => by
    have h := h₂ ⟨(S', b), hS'⟩ a T₁₂ (add_comm a b ▸ hT₁₂) hr₂ (z i) (hz i) _ _ he
    simp only [map_sum, map_smul, LanglandsSpectral.wedgeRight_ιMulti] at h
    exact relates_append_comm h
  refine hω (a + b) T₀₁ T₁₂ T₀₂ hT₀₁ hT₁₂ hT₀₂ ea eb ec _ _ _ step₁ ?_
  simp only [Fintype.sum_prod_type, mul_smul, ← Finset.smul_sum]
  exact relates_sum_smul (s := ⟨(T₁₂, a + b), hT₁₂⟩) d step₂

end Append

/-- Elements of the exterior power of a quotient are combinations of products of lifts of a given
kind, when each vector has such a lift. -/
theorem exists_sum_lift {P N : Type u} [AddCommGroup P] [Module R P] [AddCommGroup N] [Module A N]
    [Module R N] [IsScalarTower R A N] (g : P →ₗ[R] N) (S : Submodule A N) (C : P → Prop)
    (h : ∀ x, ∃ v, C v ∧ g v - x ∈ S) {n : ℕ} (X : ⋀[R]^n (N ⧸ S)) :
    ∃ (ι : Type u) (_ : Fintype ι) (d : ι → R) (z : ι → Fin n → P), (∀ i l, C (z i l)) ∧
      exteriorPower.map n (S.mkQ.restrictScalars R)
        (exteriorPower.map n g (∑ i, d i • ιMulti R n (z i))) = X := by
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1
    ((ιMulti_span R n (N ⧸ S)).ge (Submodule.mem_top (x := X)))
  have hlift : ∀ y : N ⧸ S, ∃ v, C v ∧ (S.mkQ.restrictScalars R) (g v) = y := fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (h x).imp fun v hv => ⟨hv.1, (Submodule.Quotient.eq S).2 hv.2⟩
  choose σ hσC hσ using hlift
  refine ⟨c.support, inferInstance, fun i => c i.1, fun i l => σ (i.1 l), fun i l => hσC _, ?_⟩
  simp only [map_sum, map_smul, map_apply_ιMulti, Function.comp_def, hσ]
  rw [Finset.sum_coe_sort c.support fun i => c i • ιMulti R n i, ← hc]
  rfl

/-- A family carries the image of an element to a combination of images of products of lifts. -/
theorem exists_relates_lift {P P' : Type u} [AddCommGroup P] [Module R P] [AddCommGroup P']
    [Module R P'] (ω : Family R I Δ) (s : Stage R I Δ) (g₀ : P →ₗ[R] N₀) (g₁ : P' →ₗ[R] N₁)
    (C : P' → Prop)
    (h : ∀ x, ∃ v, C v ∧ g₁ v - x ∈ s.1.1.map (LinearMap.snd A N₀ N₁)) (x : ⋀[R]^s.1.2 P) :
    ∃ (ι : Type u) (_ : Fintype ι) (d : ι → R) (z : ι → Fin s.1.2 → P'), (∀ i l, C (z i l)) ∧
      Relates ω s (exteriorPower.map s.1.2 g₀ x)
        (exteriorPower.map s.1.2 g₁ (∑ i, d i • ιMulti R s.1.2 (z i))) := by
  obtain ⟨ι, hι, d, z, hz, e⟩ := exists_sum_lift g₁ (s.1.1.map (LinearMap.snd A N₀ N₁)) C h
    (ω s (exteriorPower.map s.1.2 ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
      (exteriorPower.map s.1.2 g₀ x)))
  exact ⟨ι, hι, d, z, hz, e.symm⟩

omit [Algebra R A'] [IsScalarTower R A' M₀] in
/-- When lifts with prescribed restrictions exist, the top exterior power of the quotient of a
stage of rank `a + b` is spanned by products of `a` vectors common near the second disc and `b`
common near the first. -/
theorem span_append_lifts {P : Type u} [AddCommGroup P] [Module B P] [Module R P]
    [IsScalarTower R B P] {π : P →ₗ[R] N₀} {ρ : P →ₗ[R] M₀} {T : Submodule B P}
    {S : Submodule A N₀} {S' : Submodule A' M₀} {a b : ℕ} [Module.Finite R (P ⧸ T)]
    [Module.Projective R (P ⧸ T)] [Module.Finite R (N₀ ⧸ S)] [Module.Projective R (N₀ ⧸ S)]
    (hT : ∀ p, Module.rankAtStalk (R := R) (P ⧸ T) p = a + b)
    (hS : ∀ p, Module.rankAtStalk (R := R) (N₀ ⧸ S) p = a) (hle : ∀ v ∈ T, π v ∈ S)
    (j : ∀ x y, ∃ v, π v - x ∈ S ∧ ρ v - y ∈ S') :
    Submodule.span R (Set.range fun p : (Fin a → {v // ρ v ∈ S'}) × (Fin b → {v // π v ∈ S}) =>
      exteriorPower.map (a + b) (T.mkQ.restrictScalars R)
        (ιMulti R (a + b) (Fin.append (fun l => (p.1 l).1) fun l => (p.2 l).1))) = ⊤ := by
  obtain ⟨q, hqs, hq⟩ := exists_quotientMap_of_surjective_comp (π := π) T S
    (fun y => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨v, hv, -⟩ := j x 0
      exact ⟨v, (Submodule.Quotient.eq _).2 hv⟩) hle
  refine top_unique ((span_ιMulti_append_ker hqs hT hS).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨⟨v, w⟩, rfl⟩
  choose v' hv' using fun l => Submodule.Quotient.mk_surjective _ (v l)
  choose x hx₁ hx₂ using fun l => j (π (v' l)) 0
  choose y hy using fun l => Submodule.Quotient.mk_surjective _ (w l).1
  have hy₁ : ∀ l, π (y l) ∈ S := fun l => (Submodule.Quotient.mk_eq_zero _).1
    ((hq (y l)).symm.trans ((congrArg q (hy l)).trans (LinearMap.mem_ker.1 (w l).2)))
  refine ⟨(fun l => ⟨x l, by simpa using hx₂ l⟩, fun l => ⟨y l, hy₁ l⟩), ?_⟩
  dsimp only
  rw [← LanglandsSpectral.wedgeRight_ιMulti, map_wedgeRight, map_apply_ιMulti,
    ← LanglandsSpectral.wedgeRight_ιMulti (a := v),
    show (T.mkQ.restrictScalars R) ∘ y = fun l => ((w l).1) from funext hy]
  refine wedgeRight_eq_of_map_eq hqs hT hS ?_ fun l => LinearMap.mem_ker.1 (w l).2
  rw [map_apply_ιMulti, map_apply_ιMulti]
  refine congrArg (ιMulti R a) (funext fun l => ?_)
  exact ((hq (x l)).trans ((Submodule.Quotient.eq _).2 (hx₁ l))).trans
    ((hq _).symm.trans (congrArg q (hv' l)))

namespace IsStageRestriction

variable {P₀ P₁ : Type u} [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁]
  {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}

/-- An element whose restriction is a first member of a stage is the first member of a pair
restricting into it. -/
theorem exists_pair (H : IsStageRestriction π₀ π₁ I Δ J ΓB) {S : Submodule A (N₀ × N₁)}
    (hS : S ≤ Δ) {u : P₀} (hu : π₀ u ∈ S.map (LinearMap.fst A N₀ N₁)) :
    ∃ v, (u, v) ∈ ΓB ∧ (π₀ u, π₁ v) ∈ S := by
  obtain ⟨z, hz, hzu⟩ := hu
  obtain ⟨p, hp, rfl⟩ := H.exists_fst u ⟨z, hS hz, hzu⟩
  refine ⟨p.2, hp, ?_⟩
  have e : z = (π₀ p.1, π₁ p.2) := sub_eq_zero.1
    (H.eq_zero_fst _ (sub_mem (hS hz) (H.restrict_mem p hp)) (sub_eq_zero.2 hzu))
  exact (show (π₀ p.1, π₁ p.2) ∈ S from e ▸ hz)

end IsStageRestriction

variable {P₀ Pa Pb P₃ : Type u} [AddCommGroup P₀] [Module B P₀] [Module R P₀]
  [IsScalarTower R B P₀] [AddCommGroup Pa] [Module B Pa] [Module R Pa] [IsScalarTower R B Pa]
  [AddCommGroup Pb] [Module B Pb] [Module R Pb] [IsScalarTower R B Pb] [AddCommGroup P₃]
  [Module B P₃] [Module R P₃] [IsScalarTower R B P₃] {Γ₀a : Submodule B (P₀ × Pa)}
  {Γa₃ : Submodule B (Pa × P₃)} {Γ₀b : Submodule B (P₀ × Pb)} {Γb₃ : Submodule B (Pb × P₃)}
  {Γ₀₃ : Submodule B (P₀ × P₃)} {π₀ : P₀ →ₗ[R] N₀} {πa : Pa →ₗ[R] N₁} {πb : Pb →ₗ[R] N₀}
  {π₃ : P₃ →ₗ[R] N₁} {ρ₀ : P₀ →ₗ[R] M₀} {ρa : Pa →ₗ[R] M₀} {ρb : Pb →ₗ[R] M₁}
  {ρ₃ : P₃ →ₗ[R] M₁}

set_option maxHeartbeats 1600000 in -- dependent quotient types of four lattices
/-- **Composites of extensions from two separate discs agree in the two orders.** -/
theorem isComposite_swap (H' : IsComposable R J Γ₀b Γb₃ Γ₀₃)
    (H₁ : IsStageRestriction π₀ πa I Δ J Γ₀a) (H₂ : IsStageRestriction ρa ρ₃ I' Δ' J Γa₃)
    (H₁' : IsStageRestriction πb π₃ I Δ J Γb₃) (H₂' : IsStageRestriction ρ₀ ρb I' Δ' J Γ₀b)
    (c₀a : ∀ p ∈ Γ₀a, ρ₀ p.1 = ρa p.2) (ca₃ : ∀ p ∈ Γa₃, πa p.1 = π₃ p.2)
    (c₀b : ∀ p ∈ Γ₀b, π₀ p.1 = πb p.2) (cb₃ : ∀ p ∈ Γb₃, ρb p.1 = ρ₃ p.2)
    {a b : ℕ} {S : Submodule A (N₀ × N₁)} (hS : IsStage R I Δ S a)
    {S' : Submodule A' (M₀ × M₁)} (hS' : IsStage R I' Δ' S' b)
    {T₀a : Submodule B (P₀ × Pa)} {Ta₃ : Submodule B (Pa × P₃)} {T₀b : Submodule B (P₀ × Pb)}
    {Tb₃ : Submodule B (Pb × P₃)} {T₀₃ : Submodule B (P₀ × P₃)}
    (hT₀a : IsStage R J Γ₀a T₀a (a + b)) (hTa₃ : IsStage R J Γa₃ Ta₃ (a + b))
    (hT₀b : IsStage R J Γ₀b T₀b (a + b)) (hTb₃ : IsStage R J Γb₃ Tb₃ (a + b))
    (hT₀₃ : IsStage R J Γ₀₃ T₀₃ (a + b))
    (ea : T₀a.map (LinearMap.fst B P₀ Pa) = T₀₃.map (LinearMap.fst B P₀ P₃))
    (eb : T₀a.map (LinearMap.snd B P₀ Pa) = Ta₃.map (LinearMap.fst B Pa P₃))
    (ec : Ta₃.map (LinearMap.snd B Pa P₃) = T₀₃.map (LinearMap.snd B P₀ P₃))
    (ea' : T₀b.map (LinearMap.fst B P₀ Pb) = T₀₃.map (LinearMap.fst B P₀ P₃))
    (eb' : T₀b.map (LinearMap.snd B P₀ Pb) = Tb₃.map (LinearMap.fst B Pb P₃))
    (ec' : Tb₃.map (LinearMap.snd B Pb P₃) = T₀₃.map (LinearMap.snd B P₀ P₃))
    (r₀a : ∀ p ∈ T₀a, (π₀ p.1, πa p.2) ∈ S) (ra₃ : ∀ p ∈ Ta₃, (ρa p.1, ρ₃ p.2) ∈ S')
    (r₀b : ∀ p ∈ T₀b, (ρ₀ p.1, ρb p.2) ∈ S') (rb₃ : ∀ p ∈ Tb₃, (πb p.1, π₃ p.2) ∈ S)
    (j₀ : ∀ x y, ∃ v, π₀ v - x ∈ S.map (LinearMap.fst A N₀ N₁) ∧
      ρ₀ v - y ∈ S'.map (LinearMap.fst A' M₀ M₁))
    (ja : ∀ x y, ∃ v, πa v - x ∈ S.map (LinearMap.snd A N₀ N₁) ∧
      ρa v - y ∈ S'.map (LinearMap.fst A' M₀ M₁))
    (jb : ∀ x y, ∃ v, πb v - x ∈ S.map (LinearMap.fst A N₀ N₁) ∧
      ρb v - y ∈ S'.map (LinearMap.snd A' M₀ M₁))
    {ω₁ : Family R I Δ} {ω₂ : Family R I' Δ'} {η₁ : Family R J Γ₀a} {η₂ : Family R J Γa₃}
    {η₁' : rankedDetLine R J Γb₃} {η₂' : rankedDetLine R J Γ₀b}
    (ω : rankedDetLine R J Γ₀₃) (h₁ : IsExtensionOf π₀ πa η₁ ω₁)
    (h₂ : IsExtensionOf ρa ρ₃ η₂ ω₂) (h₁' : IsExtensionOf πb π₃ η₁'.1 ω₁)
    (h₂' : IsExtensionOf ρ₀ ρb η₂'.1 ω₂) (hω : IsComposite η₁ η₂ ω.1) :
    IsComposite η₂'.1 η₁'.1 ω.1 := by
  obtain ⟨c, hc⟩ := H'.exists_compositeMap
  refine (hc η₂' η₁' ω).2 ?_
  have hω' : IsComposite η₂'.1 η₁'.1 (c η₂' η₁').1 := (hc η₂' η₁' _).2 rfl
  refine eq_of_value_eq H'.eq_zero₀₂ H'.eq_zero₀₂' H'.directed₀₂ ⟨(T₀₃, a + b), hT₀₃⟩ ?_
  have := hT₀₃.2.1.1
  have := hT₀₃.2.1.2.1
  have := hS.2.1.1
  have := hS.2.1.2.1
  have r₀ := hT₀₃.2.1.2.2
  have s₀ := hS.2.1.2.2
  refine LinearMap.ext_on (span_append_lifts (π := π₀) (ρ := ρ₀)
    (S := S.map (LinearMap.fst A N₀ N₁)) (S' := S'.map (LinearMap.fst A' M₀ M₁)) r₀ s₀
    (fun v hv => by
      obtain ⟨p, hp, rfl⟩ := ea.ge hv
      exact ⟨_, r₀a p hp, rfl⟩) j₀) ?_
  rintro _ ⟨⟨xs, ys⟩, rfl⟩
  let x := fun l => (xs l).1
  let y := fun l => (ys l).1
  have hx₂ : ∀ l, ρ₀ (x l) ∈ S'.map (LinearMap.fst A' M₀ M₁) := fun l => (xs l).2
  have hy₁ : ∀ l, π₀ (y l) ∈ S.map (LinearMap.fst A N₀ N₁) := fun l => (ys l).2
  -- their partners
  choose xb hxb hxb' using fun l => H₂'.exists_pair hS'.1 (hx₂ l)
  choose ya hya hya' using fun l => H₁.exists_pair hS.1 (hy₁ l)
  have la : ∀ v, ∃ w, ρa w ∈ S'.map (LinearMap.fst A' M₀ M₁) ∧
      πa w - v ∈ S.map (LinearMap.snd A N₀ N₁) := fun v =>
    (ja v 0).elim fun w h => ⟨w, by simpa using h.2, h.1⟩
  have lb : ∀ v, ∃ w, πb w ∈ S.map (LinearMap.fst A N₀ N₁) ∧
      ρb w - v ∈ S'.map (LinearMap.snd A' M₀ M₁) := fun v =>
    (jb 0 v).elim fun w h => ⟨w, by simpa using h.1, h.2⟩
  have Ea := exists_relates_lift ω₁ ⟨(S, a), hS⟩ π₀ πa _ la (ιMulti R a x)
  obtain ⟨ι, _, d, z, hzC, hd⟩ := Ea
  have Eb := exists_relates_lift ω₂ ⟨(S', b), hS'⟩ ρ₀ ρb _ lb (ιMulti R b y)
  obtain ⟨κ, _, e, q, hqC, he⟩ := Eb
  choose z₃ hz₃ hz₃' using fun i l => H₂.exists_pair hS'.1 (hzC i l)
  choose q₃ hq₃ hq₃' using fun j l => H₁'.exists_pair hS.1 (hqC j l)
  have one := relates_composite_append (hS := hS) (hS' := hS') (hT₀₂ := hT₀₃) h₁ h₂ hω hT₀a hTa₃
    ea eb ec r₀a ra₃ (u := x) (c := fun l => (y l, ya l)) (fun l => ⟨hya l, hya' l⟩)
    (d := d) (z := fun i l => (z i l, z₃ i l)) (fun i l => ⟨hz₃ i l, hz₃' i l⟩) (e := e)
    (q := fun j l => q₃ j l) hd (by
      simp only [Relates, map_sum, map_smul, map_apply_ιMulti, Function.comp_def] at he ⊢
      simp only [← fun l => c₀a _ (hya l), ← fun j l => cb₃ _ (hq₃ j l)]
      exact he)
  have two := relates_composite_append (hS := hS') (hS' := hS)
    (hT₀₂ := (add_comm a b ▸ hT₀₃ : IsStage R J Γ₀₃ T₀₃ (b + a))) h₂' h₁' hω'
    (add_comm a b ▸ hT₀b) (add_comm a b ▸ hTb₃) ea' eb' ec' r₀b rb₃ (u := y)
    (c := fun l => (x l, xb l)) (fun l => ⟨hxb l, hxb' l⟩) (d := e)
    (z := fun j l => (q j l, q₃ j l)) (fun j l => ⟨hq₃ j l, hq₃' j l⟩) (e := d)
    (q := fun i l => z₃ i l) he (by
      simp only [Relates, map_sum, map_smul, map_apply_ιMulti, Function.comp_def] at hd ⊢
      simp only [← fun l => c₀b _ (hxb l), ← fun i l => ca₃ _ (hz₃ i l)]
      exact hd)
  have two' := relates_append_comm (h' := hT₀₃) two
  refine one.trans (two'.trans ?_).symm
  refine congrArg _ (Fintype.sum_equiv (Equiv.prodComm κ ι) _ _ fun p => ?_)
  rw [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]

end LanglandsTheory.RunMul

end
