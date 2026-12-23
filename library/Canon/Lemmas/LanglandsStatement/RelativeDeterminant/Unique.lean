import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Composite

/-!
# The canonical maps of relative determinants are unique

## Main results

* `LanglandsStatement.RelativeDet.exists_isPushedBy`, `existsUnique_isPushedBy_equiv`
* `LanglandsStatement.RelativeDet.existsUnique_isExtensionOf`
* `LanglandsStatement.RelativeDet.existsUnique_isComposite`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

theorem injective_of_span {R X Y : Type u} [CommRing R] [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y] [Module R Y] [Module.Invertible R X] [Module.Invertible R Y] {p : Y →ₗ[R] X}
    (hp : Submodule.span R (Set.range p) = ⊤) : Function.Injective p := by
  refine (Module.Invertible.bijective_of_surjective (f := p) ?_).1
  rw [← LinearMap.range_eq_top, ← hp, ← LinearMap.coe_range, Submodule.span_eq]

section Extension

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}
  {B : Type u} [CommRing B] [Algebra R B] {P₀ P₁ : Type u} [AddCommGroup P₀] [Module B P₀]
  [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {JB : Ideal B} {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀}
  {π₁ : P₁ →ₗ[R] N₁}

theorem IsExtendedQuotient.mem_iff {K : Submodule B P₀} {L : Submodule A N₀}
    (h : IsExtendedQuotient π₀ K L) (v : P₀) : v ∈ K ↔ π₀ v ∈ L := by
  obtain ⟨g, hg⟩ := bijective_of_isExtendedQuotient h
  rw [← Submodule.Quotient.mk_eq_zero K, ← Submodule.Quotient.mk_eq_zero L, ← Submodule.mkQ_apply,
    ← Submodule.mkQ_apply, ← hg, map_eq_zero_iff g g.injective]

/-- Common lattices on the larger disc are compared by their images. -/
theorem CommonLattice.IsImage.le_of_linear (h₀' : ∀ p ∈ ΓB, p.1 = 0 → p = 0)
    {K K' : CommonLattice R JB ΓB} {L L' : CommonLattice R J Γ} (h : K.IsImage π₀ π₁ L)
    (h' : K'.IsImage π₀ π₁ L') (hL : L'.pairs ≤ L.pairs) : K'.pairs ≤ K.pairs := fun p hp => by
  obtain ⟨q, hq, hqp⟩ : p.1 ∈ K.left := (h.2.1.mem_iff p.1).2
    (Submodule.map_mono hL ((h'.2.1.mem_iff p.1).1 ⟨p, hp, rfl⟩))
  exact sub_eq_zero.1 (h₀' _ (sub_mem (K.2.1 hq) (K'.2.1 hp)) (sub_eq_zero.2 hqp)) ▸ hq

/-- **Relative determinants on a larger disc.** If every common lattice is the image of one on the
larger disc, there is exactly one canonical isomorphism. -/
theorem existsUnique_isExtensionOf (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ L M : CommonLattice R J Γ, ∃ K : CommonLattice R J Γ,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs) (h₀' : ∀ p ∈ ΓB, p.1 = 0 → p = 0)
    (h₁' : ∀ p ∈ ΓB, p.2 = 0 → p = 0)
    (hdir' : ∀ L M : CommonLattice R JB ΓB, ∃ K : CommonLattice R JB ΓB,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hπ : ∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ Γ)
    (hpre : ∀ L : CommonLattice R J Γ, ∃ K : CommonLattice R JB ΓB, K.IsImage π₀ π₁ L ∧
      ∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ L.pairs → p ∈ K.pairs) (L : CommonLattice R J Γ) :
    ∃! e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R JB ΓB, IsExtensionOf π₀ π₁ e := by
  refine (exists_isExtensionOf h₀ h₁ hdir h₀' h₁' hdir' hπ hpre L).imp fun e he =>
    ⟨he, fun e' he' => LinearEquiv.ext fun ω => ?_⟩
  refine (he.exists_isImage L).elim fun K hK => (he'.exists_isImage L).elim fun K' hK' => ?_
  obtain rfl : K' = K := Subtype.ext (le_antisymm (hK.1.le_of_linear h₀' hK'.1 le_rfl)
    (hK'.1.le_of_linear h₀' hK.1 le_rfl))
  have _ := invertible_relativeDetLine h₀ h₁ hdir L
  have _ := invertible_relativeDetLine h₀' h₁' hdir' K'
  refine (exists_lineMap h₀' h₁' h₀ h₁ hdir' hdir hK.1).elim fun p hp => ?_
  exact injective_of_span hp.1 (((hp.2 _ _).1 (hK'.2 ω)).symm.trans ((hp.2 _ _).1 (hK.2 ω)))

end Extension

section Images

variable {R R' : Type u} [CommRing R] [CommRing R'] {σ : R →+* R'} {A A' : Type u} [CommRing A]
  [Algebra R A] [CommRing A'] [Algebra R' A'] {N₀ N₁ N₀' N₁' : Type u} [AddCommGroup N₀]
  [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀']
  [IsScalarTower R' A' N₀'] [AddCommGroup N₁'] [Module A' N₁'] [Module R' N₁']
  [IsScalarTower R' A' N₁'] {J : Ideal A} {J' : Ideal A'} {Γ : Submodule A (N₀ × N₁)}
  {Γ' : Submodule A' (N₀' × N₁')} {f₀ : N₀ →ₛₗ[σ] N₀'} {f₁ : N₁ →ₛₗ[σ] N₁'}
  {L M : CommonLattice R J Γ} {L' M' : CommonLattice R' J' Γ'}

/-- Images of smaller common lattices are smaller if the first map has a dense image. -/
theorem CommonLattice.IsImage.le (h₀' : ∀ p ∈ Γ', p.1 = 0 → p = 0)
    (hd : ∀ n : ℕ, Submodule.span R' (Set.range f₀) ⊔
      (J' ^ n • ⊤ : Submodule A' N₀').restrictScalars R' = ⊤) (hL : L.IsImage f₀ f₁ L')
    (hM : M.IsImage f₀ f₁ M') (h : M.pairs ≤ L.pairs) : M'.pairs ≤ L'.pairs := by
  let _ := σ.toAlgebra
  obtain ⟨g, -, hg, -, -⟩ := hL.2.1.exists_map
  obtain ⟨b, Λ, hb, hΛ, hΛb⟩ := hM.2.1.exists_map
  let _ : Module R (N₀' ⧸ L'.left) := Module.compHom _ σ
  have _ : IsScalarTower R R' (N₀' ⧸ L'.left) := ⟨fun r s v => mul_smul (σ r) s v⟩
  let q : (N₀ ⧸ M.left) →ₗ[R] N₀' ⧸ L'.left :=
    { toFun := fun v => g (quotientFactor R (Submodule.map_mono h) v)
      map_add' := fun v w => by rw [map_add, map_add]
      map_smul' := fun r v => by rw [map_smul, map_smulₛₗ]; rfl }
  let S := q.liftBaseChange R' ∘ₗ (LinearEquiv.ofBijective Λ hΛ).symm.toLinearMap
  have key (d : N₀') (hd : d ∈ Submodule.span R' (Set.range f₀)) :
      S (M'.left.mkQ d) = L'.left.mkQ d := by
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨v, rfl⟩ := hd
      have e : (LinearEquiv.ofBijective Λ hΛ).symm (M'.left.mkQ (f₀ v)) = 1 ⊗ₜ M.left.mkQ v :=
        (LinearEquiv.ofBijective Λ hΛ).symm_apply_eq.2 ((hb v).symm.trans (hΛb _).symm)
      exact (congrArg (q.liftBaseChange R') e).trans ((LinearMap.liftBaseChange_tmul _ _ _ _).trans
        ((one_smul _ _).trans (hg v)))
    | zero => simp only [map_zero]
    | add d e _ _ hd he => simp only [map_add, hd, he]
    | smul r d _ hd =>
      have e (T : Submodule A' N₀') : T.mkQ (r • d) = r • T.mkQ d := rfl
      rw [e, e, map_smul, hd]
  intro p hp
  obtain ⟨-, -, m, hm⟩ := M'.2.2.1
  obtain ⟨-, -, n, hn⟩ := L'.2.2.1
  obtain ⟨d, hd, j, hj, e⟩ := Submodule.mem_sup.1 ((hd (max m n)).ge (Submodule.mem_top (x := p.1)))
  have hjm : j ∈ M'.left :=
    hm (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left m n)) hj)
  have hjn : j ∈ L'.left :=
    hn (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right m n)) hj)
  have hdm : M'.left.mkQ d = 0 := (Submodule.Quotient.mk_eq_zero _).2 (by
    rw [eq_sub_of_add_eq e]
    exact sub_mem ⟨p, hp, rfl⟩ hjm)
  have hdn := key d hd
  rw [hdm, map_zero] at hdn
  obtain ⟨q, hq, hqp⟩ : p.1 ∈ L'.left :=
    e ▸ add_mem ((Submodule.Quotient.mk_eq_zero _).1 hdn.symm) hjn
  exact sub_eq_zero.1 (h₀' _ (sub_mem (L'.2.1 hq) (M'.2.1 hp)) (sub_eq_zero.2 hqp)) ▸ hq

/-- **Push-forward of elements of the relative determinant.** If every common lattice has an image
and the first map has a dense image, it is a semilinear map of the lines whose values span. -/
theorem exists_isPushedBy (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ L M : CommonLattice R J Γ, ∃ K : CommonLattice R J Γ,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs) (h₀' : ∀ p ∈ Γ', p.1 = 0 → p = 0)
    (h₁' : ∀ p ∈ Γ', p.2 = 0 → p = 0)
    (hdir' : ∀ L M : CommonLattice R' J' Γ', ∃ K : CommonLattice R' J' Γ',
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hd : ∀ n : ℕ, Submodule.span R' (Set.range f₀) ⊔
      (J' ^ n • ⊤ : Submodule A' N₀').restrictScalars R' = ⊤)
    (him : ∀ L : CommonLattice R J Γ, ∃ L' : CommonLattice R' J' Γ', L.IsImage f₀ f₁ L')
    (L : CommonLattice R J Γ) :
    ∃ p : relativeDetLine R J Γ →ₛₗ[σ] relativeDetLine R' J' Γ',
      Submodule.span R' (Set.range p) = ⊤ ∧ ∀ ω ω', IsPushedBy f₀ f₁ ω.1 ω'.1 ↔ ω' = p ω := by
  obtain ⟨L', hL⟩ := him L
  refine (exists_lineMap h₀ h₁ h₀' h₁' hdir hdir' hL).imp fun p hp =>
    ⟨hp.1, fun ω ω' => .trans ⟨fun h => ?_, fun h M => ?_⟩ (hp.2 ω ω')⟩
  · obtain ⟨L'', hL'', H⟩ := h L
    obtain rfl : L'' = L' := Subtype.ext (le_antisymm (hL.le h₀' hd hL'' le_rfl)
      (hL''.le h₀' hd hL le_rfl))
    exact H
  · obtain ⟨M', hM⟩ := him M
    obtain ⟨K, hKL, hKM⟩ := hdir L M
    obtain ⟨K', hK⟩ := him K
    exact ⟨M', hM, (carriesImages_iff_of_le h₀ h₁ h₀' h₁' ω.2 ω'.2 hM hK hKM
      (hM.le h₀' hd hK hKM)).2 ((carriesImages_iff_of_le h₀ h₁ h₀' h₁' ω.2 ω'.2 hL hK hKL
      (hL.le h₀' hd hK hKL)).1 h)⟩

end Images

section Isomorphisms

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}
  {N₀' N₁' : Type u} [AddCommGroup N₀'] [Module A N₀'] [Module R N₀'] [IsScalarTower R A N₀']
  [AddCommGroup N₁'] [Module A N₁'] [Module R N₁'] [IsScalarTower R A N₁']
  {Γ' : Submodule A (N₀' × N₁')}

theorem isExtendedQuotient_map (e : N₀ ≃ₗ[A] N₀') (S : Submodule A N₀) :
    IsExtendedQuotient (e.toLinearMap.restrictScalars R) S (S.map e.toLinearMap) :=
  ⟨((Submodule.Quotient.equiv S _ e rfl).restrictScalars R).toLinearMap, fun _ => rfl,
    IsBaseChange.ofEquiv _⟩

theorem isLattice_map {S : Submodule A N₀} (h : IsLattice R J S) (e : N₀ ≃ₗ[A] N₀') :
    IsLattice R J (S.map e.toLinearMap) := by
  obtain ⟨_, _, n, hn⟩ := h
  let q : (N₀ ⧸ S) ≃ₗ[R] N₀' ⧸ S.map e.toLinearMap :=
    (Submodule.Quotient.equiv S _ e rfl).restrictScalars R
  refine ⟨.equiv q, .of_equiv q, n, ?_⟩
  have := Submodule.map_mono (f := e.toLinearMap) hn
  rwa [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] at this

/-- The image of a common lattice under isomorphisms. -/
theorem exists_isImage_of_equiv (e₀ : N₀ ≃ₗ[A] N₀') (e₁ : N₁ ≃ₗ[A] N₁')
    (h : ∀ p ∈ Γ, (e₀ p.1, e₁ p.2) ∈ Γ') (L : CommonLattice R J Γ) :
    ∃ L' : CommonLattice R J Γ', L.IsImage (e₀.toLinearMap.restrictScalars R)
      (e₁.toLinearMap.restrictScalars R) L' := by
  let g : N₀ × N₁ →ₗ[A] N₀' × N₁' := e₀.toLinearMap.prodMap e₁.toLinearMap
  have hl : (L.pairs.map g).map (.fst A N₀' N₁') = L.left.map e₀.toLinearMap := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  have hr : (L.pairs.map g).map (.snd A N₀' N₁') = L.right.map e₁.toLinearMap := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  refine ⟨⟨L.pairs.map g, ?_, hl ▸ isLattice_map L.2.2.1 e₀,
    hr ▸ isLattice_map L.2.2.2 e₁⟩, fun p hp => ⟨p, hp, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h p (L.2.1 hp)
  · have := isExtendedQuotient_map (R := R) e₀ L.left
    rwa [← hl] at this
  · have := isExtendedQuotient_map (R := R) e₁ L.right
    rwa [← hr] at this

/-- Isomorphisms of lattices give exactly one isomorphism of relative determinants. -/
theorem existsUnique_isPushedBy_equiv (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ L M : CommonLattice R J Γ, ∃ K : CommonLattice R J Γ,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs) (h₀' : ∀ p ∈ Γ', p.1 = 0 → p = 0)
    (h₁' : ∀ p ∈ Γ', p.2 = 0 → p = 0)
    (hdir' : ∀ L M : CommonLattice R J Γ', ∃ K : CommonLattice R J Γ',
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs) (e₀ : N₀ ≃ₗ[A] N₀') (e₁ : N₁ ≃ₗ[A] N₁')
    (h : ∀ p ∈ Γ, (e₀ p.1, e₁ p.2) ∈ Γ') (L : CommonLattice R J Γ) :
    ∃! e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R J Γ', ∀ ω, IsPushedBy
      (e₀.toLinearMap.restrictScalars R) (e₁.toLinearMap.restrictScalars R) ω.1 (e ω).1 := by
  have him := exists_isImage_of_equiv (R := R) (J := J) e₀ e₁ h
  have _ := invertible_relativeDetLine h₀ h₁ hdir L
  have _ := (him L).elim fun L' _ => invertible_relativeDetLine h₀' h₁' hdir' L'
  refine (exists_isPushedBy h₀ h₁ hdir h₀' h₁' hdir' (fun n => eq_top_iff.2 fun v _ =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨e₀.symm v, e₀.apply_symm_apply v⟩)) him L).elim
    fun p hp => ?_
  have hs : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, ← hp.1, ← LinearMap.coe_range, Submodule.span_eq]
  exact ⟨LinearEquiv.ofBijective p ⟨injective_of_span hp.1, hs⟩, fun ω => (hp.2 _ _).2 rfl,
    fun e he => LinearEquiv.ext fun ω => (hp.2 _ _).1 (he ω)⟩

end Isomorphisms

section Composites

variable {R : Type u} [CommRing R] {B : Type u} [CommRing B] [Algebra R B]
  {P₀ P₁ P₂ : Type u} [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] [AddCommGroup P₂]
  [Module B P₂] [Module R P₂] [IsScalarTower R B P₂] {J : Ideal B}
  {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)} {Γ₀₂ : Submodule B (P₀ × P₂)}

/-- **Composition of relative determinants.** There is exactly one canonical isomorphism when any
two lattices contained in all three modules contain a third. -/
theorem existsUnique_isComposite (h₀₁ : ∀ p ∈ Γ₀₁, p.1 = 0 → p = 0)
    (h₀₁' : ∀ p ∈ Γ₀₁, p.2 = 0 → p = 0) (h₁₂ : ∀ p ∈ Γ₁₂, p.1 = 0 → p = 0)
    (h₁₂' : ∀ p ∈ Γ₁₂, p.2 = 0 → p = 0) (h₀₂ : ∀ p ∈ Γ₀₂, p.1 = 0 → p = 0)
    (h₀₂' : ∀ p ∈ Γ₀₂, p.2 = 0 → p = 0)
    (hdir₀₁ : ∀ L M : CommonLattice R J Γ₀₁, ∃ K : CommonLattice R J Γ₀₁,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hdir₁₂ : ∀ L M : CommonLattice R J Γ₁₂, ∃ K : CommonLattice R J Γ₁₂,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hdir₀₂ : ∀ L M : CommonLattice R J Γ₀₂, ∃ K : CommonLattice R J Γ₀₂,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hdir : ∀ (T T' : Submodule B (P₀ × P₁ × P₂)) (L₀₁ L₀₁' : CommonLattice R J Γ₀₁)
      (L₁₂ L₁₂' : CommonLattice R J Γ₁₂) (L₀₂ L₀₂' : CommonLattice R J Γ₀₂),
      IsTriple T L₀₁ L₁₂ L₀₂ → IsTriple T' L₀₁' L₁₂' L₀₂' →
      ∃ (K : Submodule B (P₀ × P₁ × P₂)) (M₀₁ : CommonLattice R J Γ₀₁) (M₁₂ : CommonLattice R J Γ₁₂)
        (M₀₂ : CommonLattice R J Γ₀₂), K ≤ T ∧ K ≤ T' ∧ IsTriple K M₀₁ M₁₂ M₀₂)
    {T : Submodule B (P₀ × P₁ × P₂)} {L₀₁ : CommonLattice R J Γ₀₁} {L₁₂ : CommonLattice R J Γ₁₂}
    {L₀₂ : CommonLattice R J Γ₀₂} (hT : IsTriple T L₀₁ L₁₂ L₀₂) :
    ∃! γ : relativeDetLine R J Γ₀₁ ⊗[R] relativeDetLine R J Γ₁₂ ≃ₗ[R] relativeDetLine R J Γ₀₂,
      IsComposite γ := by
  refine (exists_composesAt h₀₁ h₀₁' h₁₂ h₁₂' h₀₂ h₀₂' hdir₀₁ hdir₁₂ hdir₀₂ hT).imp fun γ hγ =>
    ⟨⟨T, L₀₁, L₁₂, L₀₂, hT.left, hT.right, hT.outer, hγ⟩, fun γ' h => ?_⟩
  obtain ⟨T', L₀₁', L₁₂', L₀₂', e₀₁, e₁₂, e₀₂, hγ'⟩ := h
  have hT' : IsTriple T' L₀₁' L₁₂' L₀₂' := ⟨e₀₁, e₁₂, e₀₂⟩
  obtain ⟨K, M₀₁, M₁₂, M₀₂, hK, hK', hM⟩ := hdir T T' L₀₁ L₀₁' L₁₂ L₁₂' L₀₂ L₀₂' hT hT'
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun ω ω' =>
    (bijective_valueAt h₀₂ h₀₂' hdir₀₂ M₀₂).1 ?_)
  exact ((ComposesAt.of_le h₀₁ h₀₁' h₁₂ h₁₂' h₀₂' ω.2 ω'.2 (γ' _).2 hT' hM hK' (hγ' ω ω')).unique hM
    (ComposesAt.of_le h₀₁ h₀₁' h₁₂ h₁₂' h₀₂' ω.2 ω'.2 (γ _).2 hT hM hK (hγ ω ω')))

end Composites

end LanglandsStatement.RelativeDet
