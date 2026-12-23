/-
Two coprime invariants from the derivatives of the invariants of a reflection group.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.Reflections
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Two coprime invariants

Let a reflection group act on a polynomial algebra and let a finite set of linear forms be stable
under the stabiliser of one member.  The product of the derivatives of an invariant along the
differences with that member is divisible by the vectors that belong to the reflections among the
differences.  For two suitable invariants the quotients have multiples that are invariant and
coprime.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.wallFactor`: the vector that the reflection along a linear form
  reverses.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_coprime_invariants`: the two coprime invariants.
-/

noncomputable section

namespace FurtherTheory.GinzburgKazhdan

variable {K Q H W ι : Type*} [Field K] [AddCommGroup Q] [Module K Q] [CommRing H]
  [Algebra K H] [Group W] [MulSemiringAction W H] {ρ : Representation K W Q}
  {j : Q →ₗ[K] H} {D : Module.Dual K Q →ₗ[K] Derivation K H H}

open scoped Classical in
/-- The vector that the reflection along a linear form reverses, and one if there is no such
reflection. -/
def wallFactor (root : ι → Module.Dual K Q) (c : ι → Q) (j : Q →ₗ[K] H) (δ : Module.Dual K Q) : H :=
  if h : ∃ i, δ ∈ K ∙ root i then j (c h.choose) else 1

variable [CharZero K] [SMulCommClass W K H] {s : ι → W} {root : ι → Module.Dual K Q} {c : ι → Q}

/-- The derivative of an invariant is divisible by the factor of the wall. -/
theorem wallFactor_dvd (h : IsPolynomialModel ρ j D) (hs : IsReflectionFamily ρ s root c)
    (δ : Module.Dual K Q) {f : H} (hf : ∀ w : W, w • f = f) : wallFactor root c j δ ∣ D δ f := by
  unfold wallFactor
  split
  next hδ =>
    exact hs.dvd_derivation h hδ.choose_spec hf
  next => exact one_dvd _

variable [Fintype W] [IsDomain H]

omit [SMulCommClass W K H] in
/-- The derivative of some invariant along a vector is not divisible by the product of a given prime
and the factor of the wall. -/
theorem exists_not_mul_wallFactor_dvd (h : IsPolynomialModel ρ j D)
    (hs : IsReflectionFamily ρ s root c) {p : H} (hp : Prime p) {δ : Module.Dual K Q} (hδ : δ ≠ 0) :
    ∃ f : H, (∀ w : W, w • f = f) ∧ ¬p * wallFactor root c j δ ∣ D δ f := by
  unfold wallFactor
  split
  next hi =>
    exact hs.exists_not_mul_dvd h hp hδ hi.choose_spec
  next hi =>
    rw [mul_one]
    exact hs.exists_not_dvd h hp hδ fun i hi' ↦ hi ⟨i, hi'⟩

/-- One invariant whose derivatives along finitely many vectors do not vanish and are not divisible
by the products of finitely many given primes and the factors of the walls. -/
theorem exists_forall_not_mul_wallFactor_dvd (h : IsPolynomialModel ρ j D)
    (hs : IsReflectionFamily ρ s root c) {S : Finset H} (hS : ∀ p ∈ S, Prime p)
    {V : Finset (Module.Dual K Q)} (hV : 0 ∉ V) :
    ∃ f : H, (∀ w : W, w • f = f) ∧ ∀ δ ∈ V, D δ f ≠ 0 ∧
      ∀ p ∈ S, ¬p * wallFactor root c j δ ∣ D δ f := by
  classical
  obtain rfl | ⟨δ₀, hδ₀⟩ := V.eq_empty_or_nonempty
  · exact ⟨0, fun w ↦ smul_zero w, by simp⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q, δ₀ q ≠ 0 := by
    by_contra! h0
    exact hV ((LinearMap.ext h0 : δ₀ = 0) ▸ hδ₀)
  have hp₀ : Prime (j q₀) := h.prime fun h0 ↦ hq₀ (by rw [h0, map_zero])
  let I : Submodule K H :=
    { carrier := {f | ∀ w : W, w • f = f}
      zero_mem' := fun w ↦ smul_zero w
      add_mem' := fun ha hb w ↦ by rw [smul_add, ha, hb]
      smul_mem' := fun t f hf w ↦ by rw [smul_comm, hf] }
  let N : V × (insert (j q₀) S : Finset H) → Submodule K I := fun x ↦
    ((Ideal.span {x.2.1 * wallFactor root c j x.1.1}).restrictScalars K).comap
      ((D x.1.1).toLinearMap ∘ₗ I.subtype)
  have hN (x) (f : I) : f ∈ N x ↔ x.2.1 * wallFactor root c j x.1.1 ∣ D x.1.1 f := by
    simp [N, Ideal.mem_span_singleton]
  have hprime (x : V × (insert (j q₀) S : Finset H)) : Prime x.2.1 := by
    obtain hx | hx := Finset.mem_insert.1 x.2.2
    · rwa [hx]
    · exact hS _ hx
  by_contra! hcon
  obtain ⟨x, hx⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := N) <|
    Set.eq_univ_of_forall fun f ↦ by
      by_contra hf
      obtain ⟨δ, hδ, h2⟩ := hcon f.1 f.2
      have hnot (p) (hp : p ∈ insert (j q₀) S) : ¬p * wallFactor root c j δ ∣ D δ f :=
        fun hd ↦ hf (Set.mem_iUnion.2 ⟨(⟨δ, hδ⟩, ⟨p, hp⟩), (hN _ _).2 hd⟩)
      have h0 : D δ f.1 ≠ 0 := fun h0 ↦ hnot _ (Finset.mem_insert_self _ _) (h0 ▸ dvd_zero _)
      obtain ⟨p, hp, hd⟩ := h2 h0
      exact hnot p (Finset.mem_insert_of_mem hp) hd
  obtain ⟨f, hf, hnot⟩ := exists_not_mul_wallFactor_dvd h hs (hprime x)
    (δ := x.1.1) fun h0 ↦ hV (h0 ▸ x.1.2)
  exact hnot ((hN x ⟨f, hf⟩).1 (hx ▸ Submodule.mem_top))

variable [DecidableEq (Module.Dual K Q)]

/-- One invariant that separates finitely many vectors by its derivatives, such that the product of
its derivatives along the differences with one of them is the product of the factors of the walls
and an element outside finitely many given primes. -/
theorem exists_invariant_prod_eq_mul (h : IsPolynomialModel ρ j D)
    (hs : IsReflectionFamily ρ s root c) {F : Finset (Module.Dual K Q)} {μ₀ : Module.Dual K Q}
    (hμ₀ : μ₀ ∈ F) {e : H}
    (he : Associated e (∏ μ ∈ F.erase μ₀, wallFactor root c j (μ₀ - μ))) {S : Finset H}
    (hS : ∀ p ∈ S, Prime p) :
    ∃ f u : H, (∀ w : W, w • f = f) ∧ Set.InjOn (fun μ ↦ D μ f) F ∧
      ∏ μ ∈ F.erase μ₀, D (μ₀ - μ) f = e * u ∧ u ≠ 0 ∧ ∀ p ∈ S, ¬p ∣ u := by
  obtain ⟨f, hf, hV⟩ := exists_forall_not_mul_wallFactor_dvd h hs hS
    (V := ((F ×ˢ F).image fun x ↦ x.1 - x.2).erase 0) (Finset.notMem_erase _ _)
  have hmem {μ μ'} (hμ : μ ∈ F) (hμ' : μ' ∈ F) (hne : μ ≠ μ') :
      μ - μ' ∈ ((F ×ˢ F).image fun x ↦ x.1 - x.2).erase 0 :=
    Finset.mem_erase.2 ⟨sub_ne_zero.2 hne,
      Finset.mem_image.2 ⟨(μ, μ'), Finset.mem_product.2 ⟨hμ, hμ'⟩, rfl⟩⟩
  have hmem₀ {μ} (hμ : μ ∈ F.erase μ₀) := hmem hμ₀ (Finset.mem_of_mem_erase hμ)
    (Finset.ne_of_mem_erase hμ).symm
  choose v hv using fun μ ↦ wallFactor_dvd h hs (μ₀ - μ) hf
  have hprod : ∏ μ ∈ F.erase μ₀, D (μ₀ - μ) f =
      (∏ μ ∈ F.erase μ₀, wallFactor root c j (μ₀ - μ)) * ∏ μ ∈ F.erase μ₀, v μ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun μ _ ↦ hv μ
  have hne : ∏ μ ∈ F.erase μ₀, D (μ₀ - μ) f ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun μ hμ ↦ (hV _ (hmem₀ hμ)).1
  obtain ⟨t, ht⟩ := he
  refine ⟨f, t * ∏ μ ∈ F.erase μ₀, v μ, hf, fun μ hμ μ' hμ' heq ↦ ?_, ?_, ?_, fun p hp hd ↦ ?_⟩
  · by_contra hμμ'
    refine (hV _ (hmem hμ hμ' hμμ')).1 ?_
    rw [map_sub, Derivation.sub_apply]
    exact sub_eq_zero.2 heq
  · rw [hprod, ← ht, mul_assoc]
  · rw [hprod] at hne
    exact mul_ne_zero t.ne_zero (right_ne_zero_of_mul hne)
  · obtain ⟨μ, hμ, hdμ⟩ := (hS p hp).exists_mem_finset_dvd ((t.isUnit.dvd_mul_left).1 hd)
    refine (hV _ (hmem₀ hμ)).2 p hp ?_
    rw [hv μ, mul_comm]
    exact mul_dvd_mul_left _ hdμ

omit [CharZero K] [Fintype W] in
/-- The quotient by the factors of the walls is fixed by the stabiliser of the member. -/
theorem smul_eq_of_prod_eq_mul (h : IsPolynomialModel ρ j D) {F : Finset (Module.Dual K Q)}
    {μ₀ : Module.Dual K Q} (hμ₀ : μ₀ ∈ F) (hF : ∀ w, μ₀ ∘ₗ ρ w = μ₀ → ∀ μ ∈ F, μ ∘ₗ ρ w ∈ F)
    {e f u : H} (hew : ∀ w, μ₀ ∘ₗ ρ w = μ₀ → w • e = e) (hf : ∀ w : W, w • f = f)
    (hinj : Set.InjOn (fun μ ↦ D μ f) F) (hu : ∏ μ ∈ F.erase μ₀, D (μ₀ - μ) f = e * u) {w : W}
    (hw : μ₀ ∘ₗ ρ w = μ₀) : w • u = u := by
  have hcomp (v : W) (μ : Module.Dual K Q) : (μ ∘ₗ ρ v) ∘ₗ ρ v⁻¹ = μ :=
    LinearMap.ext fun q ↦ by simp
  have hstab {v : W} (hv : μ₀ ∘ₗ ρ v = μ₀) : μ₀ ∘ₗ ρ v⁻¹ = μ₀ := by
    conv_lhs => rw [← hv, hcomp]
  have hmem {v : W} (hv : μ₀ ∘ₗ ρ v = μ₀) {μ} (hμ : μ ∈ F.erase μ₀) : μ ∘ₗ ρ v ∈ F.erase μ₀ :=
    Finset.mem_erase.2 ⟨fun h0 ↦ Finset.ne_of_mem_erase hμ <| by
      rw [← hcomp v μ, h0, hstab hv], hF v hv μ (Finset.mem_of_mem_erase hμ)⟩
  have he : e ≠ 0 := left_ne_zero_of_mul (b := u) <| hu ▸ Finset.prod_ne_zero_iff.2 fun μ hμ ↦ by
    rw [map_sub, Derivation.sub_apply, sub_ne_zero]
    exact fun h0 ↦ Finset.ne_of_mem_erase hμ (hinj hμ₀ (Finset.mem_of_mem_erase hμ) h0).symm
  refine mul_left_cancel₀ he ?_
  rw [← hu]
  conv_lhs => rw [← hew w hw, ← smul_mul', ← hu, Finset.smul_prod']
  refine Finset.prod_bij' (fun μ _ ↦ μ ∘ₗ ρ w⁻¹) (fun μ _ ↦ μ ∘ₗ ρ w)
    (fun μ hμ ↦ hmem (hstab hw) hμ) (fun μ hμ ↦ hmem hw hμ) (fun μ _ ↦ ?_) (fun μ _ ↦ hcomp w μ)
    fun μ _ ↦ ?_
  · simpa using hcomp w⁻¹ μ
  · rw [h.smul_derivation, hf, LinearMap.sub_comp, hstab hw]

variable [UniqueFactorizationMonoid H]

/-- **Two coprime invariants.**  Let a finite set of linear forms be stable under the stabiliser of
a member.  For two suitable invariants, with different derivatives along the members, the products
of the derivatives along the differences with that member, divided by the factors of the walls, have
multiples that are invariant and coprime. -/
theorem exists_coprime_invariants (h : IsPolynomialModel ρ j D)
    (hs : IsReflectionFamily ρ s root c) {F : Finset (Module.Dual K Q)} {μ₀ : Module.Dual K Q}
    (hμ₀ : μ₀ ∈ F) (hF : ∀ w, μ₀ ∘ₗ ρ w = μ₀ → ∀ μ ∈ F, μ ∘ₗ ρ w ∈ F) {e : H}
    (he : Associated e (∏ μ ∈ F.erase μ₀, wallFactor root c j (μ₀ - μ)))
    (hew : ∀ w, μ₀ ∘ₗ ρ w = μ₀ → w • e = e) :
    ∃ f g a : Fin 2 → H, (∀ k (w : W), w • f k = f k) ∧
      (∀ k, Set.InjOn (fun μ ↦ D μ (f k)) F) ∧
      (∀ k w, μ₀ ∘ₗ ρ w = μ₀ → w • g k = g k) ∧ (∀ k (w : W), w • a k = a k) ∧
      (∀ k, a k * e = g k * ∏ μ ∈ F.erase μ₀, D (μ₀ - μ) (f k)) ∧
      a 0 ≠ 0 ∧ ∀ b, a 0 ∣ a 1 * b → a 0 ∣ b := by
  classical
  have hprime (w : W) {p : H} (hp : Prime p) : Prime (w • p) :=
    (MulEquiv.prime_iff (MulSemiringAction.toRingEquiv W H w)).2 hp
  have hdvd (w : W) {a b : H} (hab : a ∣ b) : w • a ∣ w • b :=
    map_dvd (MulSemiringAction.toRingEquiv W H w) hab
  have hinv (u : H) (v : W) : v • ∏ w : W, w • u = ∏ w : W, w • u := by
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft v) _ _ fun w ↦ (mul_smul v w u).symm
  have hmul (u : H) : u * ∏ w ∈ Finset.univ.erase (1 : W), w • u = ∏ w : W, w • u := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : W)), one_smul]
  have hne {u : H} (hu : u ≠ 0) : ∏ w : W, w • u ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ ↦ (smul_ne_zero_iff_ne w).2 hu
  obtain ⟨f₀, u₀, hf₀, hinj₀, hfu₀, hu₀, -⟩ :=
    exists_invariant_prod_eq_mul h hs hμ₀ he (S := ∅) (by simp)
  obtain ⟨f₁, u₁, hf₁, hinj₁, hfu₁, hu₁, hS⟩ := exists_invariant_prod_eq_mul h hs hμ₀ he
    (S := (UniqueFactorizationMonoid.factors (∏ w : W, w • u₀)).toFinset)
    fun p hp ↦ UniqueFactorizationMonoid.prime_of_factor p (Multiset.mem_toFinset.1 hp)
  have hg {f u : H} (hf : ∀ w : W, w • f = f) (hinj : Set.InjOn (fun μ ↦ D μ f) F)
      (hfu : ∏ μ ∈ F.erase μ₀, D (μ₀ - μ) f = e * u) (hu : u ≠ 0) (w : W) (hw : μ₀ ∘ₗ ρ w = μ₀) :
      w • ∏ v ∈ Finset.univ.erase (1 : W), v • u = ∏ v ∈ Finset.univ.erase (1 : W), v • u := by
    refine mul_left_cancel₀ hu ?_
    rw [hmul u, ← hinv u w, ← hmul u, smul_mul',
      smul_eq_of_prod_eq_mul h hμ₀ hF hew hf hinj hfu hw]
  have heq {f u : H} (hfu : ∏ μ ∈ F.erase μ₀, D (μ₀ - μ) f = e * u) : (∏ w : W, w • u) * e =
      (∏ v ∈ Finset.univ.erase (1 : W), v • u) * ∏ μ ∈ F.erase μ₀, D (μ₀ - μ) f := by
    rw [hfu, ← hmul u]
    ring
  refine ⟨![f₀, f₁], ![∏ v ∈ Finset.univ.erase (1 : W), v • u₀,
    ∏ v ∈ Finset.univ.erase (1 : W), v • u₁], ![∏ w : W, w • u₀, ∏ w : W, w • u₁],
    Fin.forall_fin_two.2 ⟨hf₀, hf₁⟩, Fin.forall_fin_two.2 ⟨hinj₀, hinj₁⟩,
    Fin.forall_fin_two.2 ⟨hg hf₀ hinj₀ hfu₀ hu₀, hg hf₁ hinj₁ hfu₁ hu₁⟩,
    Fin.forall_fin_two.2 ⟨hinv u₀, hinv u₁⟩, Fin.forall_fin_two.2 ⟨heq hfu₀, heq hfu₁⟩, hne hu₀,
    fun b ↦ ?_⟩
  · refine UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors (hne hu₀) ?_
    intro p hp₀ hp₁ hp
    obtain ⟨w, -, hw⟩ := hp.exists_mem_finset_dvd hp₁
    have hwp := hdvd w⁻¹ hw
    rw [inv_smul_smul] at hwp
    have hwp₀ := hdvd w⁻¹ hp₀
    simp only [Matrix.cons_val_zero, hinv] at hwp₀
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd (hne hu₀)
      (hprime w⁻¹ hp).irreducible hwp₀
    exact hS q (Multiset.mem_toFinset.2 hq) (hpq.symm.dvd.trans hwp)

end FurtherTheory.GinzburgKazhdan
