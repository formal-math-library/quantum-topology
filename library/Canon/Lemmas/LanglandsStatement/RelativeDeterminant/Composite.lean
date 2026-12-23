import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Line

/-!
# Composing relative determinants

## Main results

* `LanglandsStatement.RelativeDet.invertible_hom`: the linear maps between invertible modules form
  an invertible module.
* `LanglandsStatement.RelativeDet.exists_compEquiv`: Composition of maps of determinants is an
  isomorphism of lines.
* `LanglandsStatement.RelativeDet.det_induction`: Classes in the determinant for a smaller lattice
  are sums of products.
* `LanglandsStatement.RelativeDet.classOf_equiv_mem`: an isomorphism of modules identifies the
  determinants of quotients.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

/-- The linear maps between invertible modules form an invertible module. -/
theorem invertible_hom (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Invertible R M] [Module.Invertible R N] : Module.Invertible R (M →ₗ[R] N) :=
  Module.Invertible.congr (dualTensorHomEquiv R M N)

/-- Composition of maps of determinants is an isomorphism of lines. -/
theorem exists_compEquiv (M N P : Type u) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [Module.Finite R M] [Module.Projective R M] [Module.Finite R N]
    [Module.Projective R N] [Module.Finite R P] [Module.Projective R P] :
    ∃ C : (determinant R M →ₗ[R] determinant R N) ⊗[R] (determinant R N →ₗ[R] determinant R P) ≃ₗ[R]
        (determinant R M →ₗ[R] determinant R P), ∀ φ ψ, C (φ ⊗ₜ ψ) = ψ ∘ₗ φ := by
  let c : (determinant R M →ₗ[R] determinant R N) ⊗[R] (determinant R N →ₗ[R] determinant R P) →ₗ[R]
      (determinant R M →ₗ[R] determinant R P) :=
    TensorProduct.lift (LinearMap.llcomp R _ _ _).flip
  have := invertible_hom (R := R) (determinant R M) (determinant R N)
  have := invertible_hom (R := R) (determinant R N) (determinant R P)
  have := invertible_hom (R := R) (determinant R M) (determinant R P)
  have hc : Function.Surjective c := fun χ => by
    obtain ⟨m, a, h, hah⟩ := exists_frame R M
    obtain ⟨n, b, k, hbk⟩ := exists_frame R N
    refine ⟨∑ s, ∑ t, ((h s).comp (Submodule.subtype _)).smulRight (b t) ⊗ₜ
      ((k t).comp (Submodule.subtype _)).smulRight (χ (a s)), LinearMap.ext fun x => ?_⟩
    have e s : ∑ t, k t (h s x • (b t).1) • χ (a s) = h s x • χ (a s) := by
      simp only [map_smul, smul_eq_mul, mul_smul]
      rw [← Finset.smul_sum, ← Finset.sum_smul, hbk, one_smul]
    rw [map_sum]
    simp only [map_sum, LinearMap.sum_apply]
    refine (Finset.sum_congr rfl fun s _ => e s).trans ?_
    simp only [← map_smul]
    rw [← map_sum, sum_apply_smul hah]
  exact ⟨LinearEquiv.ofBijective c (Module.Invertible.bijective_of_surjective hc), fun _ _ => rfl⟩

section Pair

variable {P₀ P₁ : Type u} [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] {J : Ideal B}
  {Γ : Submodule B (P₀ × P₁)}

theorem Carries.add {ω : Family R J Γ} {L : CommonLattice R J Γ} {x x' : ExteriorAlgebra R P₀}
    {y y' : ExteriorAlgebra R P₁} (h : Carries ω L x y) (h' : Carries ω L x' y') :
    Carries ω L (x + x') (y + y') := by
  have := SendsTo.add (φ := ω L) h h'
  rw [← map_add, ← map_add] at this
  exact this

theorem Carries.zero (ω : Family R J Γ) (L : CommonLattice R J Γ) : Carries ω L 0 0 := by
  have := SendsTo.zero (ω L)
  rw [← map_zero (classOf (R := R) L.left), ← map_zero (classOf (R := R) L.right)] at this
  exact this

theorem Carries.congr_left {ω : Family R J Γ} {L : CommonLattice R J Γ}
    {x x' : ExteriorAlgebra R P₀}
    {y : ExteriorAlgebra R P₁} (h : Carries ω L x y) (e : classOf L.left x = classOf L.left x') :
    Carries ω L x' y := by
  obtain ⟨hx, h⟩ := h
  exact ⟨e ▸ hx, h ▸ congrArg (fun z => (ω L z).1) (Subtype.ext e.symm)⟩

theorem Carries.congr_right {ω : Family R J Γ} {L : CommonLattice R J Γ} {x : ExteriorAlgebra R P₀}
    {y y' : ExteriorAlgebra R P₁} (h : Carries ω L x y) (e : classOf L.right y =
      classOf L.right y') :
    Carries ω L x y' :=
  ⟨h.1, h.2.trans e⟩

theorem Carries.unique {ω : Family R J Γ} {L : CommonLattice R J Γ} {x : ExteriorAlgebra R P₀}
    {y y' : ExteriorAlgebra R P₁} (h : Carries ω L x y) (h' : Carries ω L x y') :
    classOf L.right y = classOf L.right y' :=
  h.2.symm.trans h'.2

theorem Carries.exists_right (ω : Family R J Γ) {L : CommonLattice R J Γ} {x : ExteriorAlgebra R P₀}
    (hx : classOf L.left x ∈ determinant R (P₀ ⧸ L.left)) : ∃ y, Carries ω L x y := by
  obtain ⟨y, hy⟩ := surjective_classOf L.right (ω L ⟨_, hx⟩).1
  exact ⟨y, hx, hy.symm⟩

theorem Carries.right_mem {ω : Family R J Γ} {L : CommonLattice R J Γ} {x : ExteriorAlgebra R P₀}
    {y : ExteriorAlgebra R P₁} (h : Carries ω L x y) :
    classOf L.right y ∈ determinant R (P₁ ⧸ L.right) :=
  h.2 ▸ (ω L _).2

variable (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)

include h₀ in
/-- Classes in the determinant for a smaller lattice are sums of products. -/
theorem det_induction {L L' : CommonLattice R J Γ} (h : L'.pairs ≤ L.pairs)
    {motive : ExteriorAlgebra R P₀ → Prop}
    (congr : ∀ x x', classOf L'.left x = classOf L'.left x' → motive x → motive x')
      (zero : motive 0)
    (add : ∀ x x', motive x → motive x' → motive (x + x'))
    (mul : ∀ x u, classOf L.left x ∈ determinant R (P₀ ⧸ L.left) →
      classOf (L'.pairs.submoduleOf L.pairs) u ∈ determinant R (L.pairs ⧸ _) →
        motive (x * map (.fst R P₀ P₁ ∘ₗ L.pairs.subtype.restrictScalars R) u))
    {x : ExteriorAlgebra R P₀}
      (hx : classOf L'.left x ∈ determinant R (P₀ ⧸ L'.left)) : motive x := by
  have := L.2.2.1.1
  have := L.2.2.1.2.1
  have := L'.2.2.1.1
  have := L'.2.2.1.2.1
  have hi := injective_subquotientMap (R := R) (f := LinearMap.fst B P₀ P₁) h₀ L.2.1 h
  obtain ⟨_, _⟩ := finite_projective_of_exact hi (exact_subquotientMap h)
    (surjective_quotientFactor _)
  suffices ∀ x', classOf L'.left x' = classOf L'.left x → motive x' from this x rfl
  refine determinant_induction
    (motive := fun z => ∀ x', classOf L'.left x' = z → motive x') hi (exact_subquotientMap h)
    (surjective_quotientFactor (Submodule.map_mono h)) ?_ ?_ ?_ hx
  · exact fun x' hx' => congr 0 x' ((map_zero _).trans hx'.symm) zero
  · intro a b ha hb x' hx'
    obtain ⟨y, hy⟩ := surjective_classOf L'.left a
    obtain ⟨z, hz⟩ := surjective_classOf L'.left b
    exact congr (y + z) x' (by rw [map_add, hy, hz, hx']) (add y z (ha y hy) (hb z hz))
  · intro a v ha hv x' hx'
    obtain ⟨a, rfl⟩ := surjective_classOf L'.left a
    obtain ⟨v, rfl⟩ := surjective_classOf _ v
    rw [classOf_factor] at ha
    exact congr _ x' (by rw [hx', map_mul, classOf_fst]) (mul a v ha hv)

end Pair

variable {P₀ P₁ P₂ : Type u} [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] [AddCommGroup P₂]
  [Module B P₂] [Module R P₂] [IsScalarTower R B P₂] {J : Ideal B} {Γ₀₁ : Submodule B (P₀ × P₁)}
  {Γ₁₂ : Submodule B (P₁ × P₂)} {Γ₀₂ : Submodule B (P₀ × P₂)}

/-- Lattices contained in two of three modules with one lattice contained in all three. -/
structure IsTriple (T : Submodule B (P₀ × P₁ × P₂)) (L₀₁ : CommonLattice R J Γ₀₁)
    (L₁₂ : CommonLattice R J Γ₁₂) (L₀₂ : CommonLattice R J Γ₀₂) : Prop where
  left : L₀₁.pairs = T.map (LinearMap.id.prodMap (.fst B P₁ P₂))
  right : L₁₂.pairs = T.map (.snd B P₀ (P₁ × P₂))
  outer : L₀₂.pairs = T.map (LinearMap.id.prodMap (.snd B P₁ P₂))

/-- An isomorphism of modules identifies the determinants of quotients. -/
theorem classOf_equiv_mem {K M : Type u} [AddCommGroup K] [Module B K] [Module R K]
    [IsScalarTower R B K] [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
    (s : K ≃ₗ[B] M) {K' : Submodule B K} {M' : Submodule B M} (h : K'.map s.toLinearMap = M')
    {u : ExteriorAlgebra R K} (hu : classOf K' u ∈ determinant R (K ⧸ K')) :
    classOf M' (map (s.toLinearMap.restrictScalars R) u) ∈ determinant R (M ⧸ M') := by
  have := map_mem ((Submodule.Quotient.equiv K' M' s h).restrictScalars R) hu
  rw [classOf, map_map] at this
  rw [classOf, map_map]
  exact this

/-- The linear maps of a submodule that are injective on it have isomorphic images. -/
theorem exists_mapEquiv {E F : Type u} [AddCommGroup E] [Module B E] [AddCommGroup F] [Module B F]
    {T : Submodule B E} {f : E →ₗ[B] F} (hf : ∀ t ∈ T, f t = 0 → t = 0) {S : Submodule B F}
    (hS : S = T.map f) : ∃ e : T ≃ₗ[B] S, ∀ t, (e t).1 = f t := by
  subst hS
  have h : Function.Injective (f.domRestrict T) := (injective_iff_map_eq_zero _).2 fun t ht =>
    Subtype.ext (hf t t.2 ht)
  exact ⟨LinearEquiv.ofInjective _ h ≪≫ₗ LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _),
    fun _ => rfl⟩

theorem map_submoduleOf {E F : Type u} [AddCommGroup E] [Module B E] [AddCommGroup F] [Module B F]
    {T T' : Submodule B E} (hT : T' ≤ T) {f : E →ₗ[B] F} {S S' : Submodule B F}
      (hS' : S' = T'.map f)
    {e : T ≃ₗ[B] S} (he : ∀ t, (e t).1 = f t) :
    (T'.submoduleOf T).map e.toLinearMap = S'.submoduleOf S := by
  subst hS'
  refine le_antisymm ?_ fun s ⟨t, ht, hts⟩ => ⟨⟨t, hT ht⟩, ht, Subtype.ext ((he _).trans hts)⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, ht, (he t).symm⟩

variable (h₀₁ : ∀ p ∈ Γ₀₁, p.1 = 0 → p = 0) (h₀₁' : ∀ p ∈ Γ₀₁, p.2 = 0 → p = 0)
  (h₁₂ : ∀ p ∈ Γ₁₂, p.1 = 0 → p = 0)

include h₀₁ h₀₁' h₁₂ in
/-- The lattices of a triple are isomorphic. -/
theorem IsTriple.exists_equiv {T : Submodule B (P₀ × P₁ × P₂)} {L₀₁ : CommonLattice R J Γ₀₁}
    {L₁₂ : CommonLattice R J Γ₁₂} {L₀₂ : CommonLattice R J Γ₀₂} (h : IsTriple T L₀₁ L₁₂ L₀₂) :
    ∃ (e₀₁ : T ≃ₗ[B] L₀₁.pairs) (e₁₂ : T ≃ₗ[B] L₁₂.pairs) (e₀₂ : T ≃ₗ[B] L₀₂.pairs),
      ∀ t, (e₀₁ t).1 = (t.1.1, t.1.2.1) ∧ (e₁₂ t).1 = t.1.2 ∧ (e₀₂ t).1 = (t.1.1, t.1.2.2) := by
  have m₀₁ {t} (ht : t ∈ T) : (t.1, t.2.1) ∈ Γ₀₁ := L₀₁.2.1 (h.left.ge ⟨t, ht, rfl⟩)
  have m₁₂ {t} (ht : t ∈ T) : t.2 ∈ Γ₁₂ := L₁₂.2.1 (h.right.ge ⟨t, ht, rfl⟩)
  have z {t} (ht : t ∈ T) (e : t.1 = 0) : t = 0 := by
    have e' : t.2.1 = 0 := congrArg Prod.snd (h₀₁ _ (m₀₁ ht) e)
    exact Prod.ext e (h₁₂ _ (m₁₂ ht) e')
  obtain ⟨e₀₁, he₀₁⟩ := exists_mapEquiv (fun t ht e => z ht (congrArg Prod.fst e)) h.left
  obtain ⟨e₁₂, he₁₂⟩ := exists_mapEquiv (fun t ht e => z ht
    (congrArg Prod.fst (h₀₁' _ (m₀₁ ht) (congrArg Prod.fst e)))) h.right
  obtain ⟨e₀₂, he₀₂⟩ := exists_mapEquiv (fun t ht e => z ht (congrArg Prod.fst e)) h.outer
  exact ⟨e₀₁, e₁₂, e₀₂, fun t => ⟨he₀₁ t, he₁₂ t, he₀₂ t⟩⟩

section Triple

variable {T T' : Submodule B (P₀ × P₁ × P₂)} {L₀₁ L₀₁' : CommonLattice R J Γ₀₁}
  {L₁₂ L₁₂' : CommonLattice R J Γ₁₂} {L₀₂ L₀₂' : CommonLattice R J Γ₀₂}

theorem IsTriple.middle_eq (h : IsTriple T L₀₁ L₁₂ L₀₂) : L₀₁.right = L₁₂.left := by
  rw [CommonLattice.right, CommonLattice.left, h.left, h.right, ← Submodule.map_comp,
    ← Submodule.map_comp]
  rfl

theorem IsTriple.left_eq (h : IsTriple T L₀₁ L₁₂ L₀₂) : L₀₂.left = L₀₁.left := by
  rw [CommonLattice.left, CommonLattice.left, h.left, h.outer, ← Submodule.map_comp,
    ← Submodule.map_comp]
  rfl

theorem IsTriple.right_eq (h : IsTriple T L₀₁ L₁₂ L₀₂) : L₀₂.right = L₁₂.right := by
  rw [CommonLattice.right, CommonLattice.right, h.right, h.outer, ← Submodule.map_comp,
    ← Submodule.map_comp]
  rfl

omit [Module R P₁] [IsScalarTower R B P₁] [Module R P₂] [IsScalarTower R B P₂] in
theorem classOf_congr {S S' : Submodule B P₀} (e : S = S') {x y : ExteriorAlgebra R P₀} :
    classOf S x = classOf S y ↔ classOf S' x = classOf S' y := by
  rw [e]

omit [Module R P₁] [IsScalarTower R B P₁] [Module R P₂] [IsScalarTower R B P₂] in
theorem classOf_mem_congr {S S' : Submodule B P₀} (e : S = S') {x : ExteriorAlgebra R P₀} :
    classOf S x ∈ determinant R (P₀ ⧸ S) ↔ classOf S' x ∈ determinant R (P₀ ⧸ S') := by
  rw [e]

/-- For a triple the map of the outer lattices is the composite. -/
def ComposesAt (ω : Family R J Γ₀₁) (ω' : Family R J Γ₁₂) (ω'' : Family R J Γ₀₂)
    (L₀₁ : CommonLattice R J Γ₀₁) (L₁₂ : CommonLattice R J Γ₁₂)
      (L₀₂ : CommonLattice R J Γ₀₂) : Prop :=
  ∀ x y z, Carries ω L₀₁ x y → Carries ω' L₁₂ y z → Carries ω'' L₀₂ x z

include h₀₁ h₀₁' h₁₂ in
/-- **What is composed for a triple is composed for a smaller one.** -/
theorem ComposesAt.of_le (h₁₂' : ∀ p ∈ Γ₁₂, p.2 = 0 → p = 0) (h₀₂' : ∀ p ∈ Γ₀₂, p.2 = 0 → p = 0)
    {ω : Family R J Γ₀₁} (hω : IsCompatible ω) {ω' : Family R J Γ₁₂} (hω' : IsCompatible ω')
    {ω'' : Family R J Γ₀₂} (hω'' : IsCompatible ω'') (h : IsTriple T L₀₁ L₁₂ L₀₂)
    (h' : IsTriple T' L₀₁' L₁₂' L₀₂') (hT : T' ≤ T) (H : ComposesAt ω ω' ω'' L₀₁ L₁₂ L₀₂) :
    ComposesAt ω ω' ω'' L₀₁' L₁₂' L₀₂' := by
  have l₀₁ : L₀₁'.pairs ≤ L₀₁.pairs := h.left ▸ h'.left ▸ Submodule.map_mono hT
  have l₁₂ : L₁₂'.pairs ≤ L₁₂.pairs := h.right ▸ h'.right ▸ Submodule.map_mono hT
  have l₀₂ : L₀₂'.pairs ≤ L₀₂.pairs := h.outer ▸ h'.outer ▸ Submodule.map_mono hT
  obtain ⟨e₀₁, e₁₂, e₀₂, he⟩ := h.exists_equiv h₀₁ h₀₁' h₁₂
  suffices key : ∀ x, classOf L₀₁'.left x ∈ determinant R (P₀ ⧸ L₀₁'.left) → ∃ y z,
      Carries ω L₀₁' x y ∧ Carries ω' L₁₂' y z ∧ Carries ω'' L₀₂' x z by
    intro x y z hxy hyz
    obtain ⟨y', z', hxy', hyz', hxz'⟩ := key x hxy.1
    exact hxz'.congr_right ((classOf_congr h'.right_eq).2 (hyz'.unique
      (hyz.congr_left ((classOf_congr h'.middle_eq).1 (hxy.unique hxy')))))
  intro x hx
  refine det_induction h₀₁ l₀₁ (motive := fun x => ∃ y z, Carries ω L₀₁' x y ∧
    Carries ω' L₁₂' y z ∧ Carries ω'' L₀₂' x z) ?_ ?_ ?_ ?_ hx
  · rintro x x' e ⟨y, z, hxy, hyz, hxz⟩
    exact ⟨y, z, hxy.congr_left e, hyz, hxz.congr_left ((classOf_congr h'.left_eq).2 e)⟩
  · exact ⟨0, 0, .zero _ _, .zero _ _, .zero _ _⟩
  · rintro x x' ⟨y, z, hxy, hyz, hxz⟩ ⟨y', z', hxy', hyz', hxz'⟩
    exact ⟨y + y', z + z', hxy.add hxy', hyz.add hyz', hxz.add hxz'⟩
  · intro x u hx hu
    obtain ⟨y, hxy⟩ := Carries.exists_right ω hx
    obtain ⟨z, hyz⟩ := Carries.exists_right ω' ((classOf_mem_congr h.middle_eq).1 hxy.right_mem)
    have hu' := classOf_equiv_mem e₀₁.symm
      ((Submodule.map_symm_eq_iff e₀₁).2 (map_submoduleOf hT h'.left fun t => (he t).1)) hu
    have hu₁₂ := classOf_equiv_mem e₁₂ (map_submoduleOf hT h'.right fun t => (he t).2.1) hu'
    have hu₀₂ := classOf_equiv_mem e₀₂ (map_submoduleOf hT h'.outer fun t => (he t).2.2) hu'
    have h1 := hxy.mul h₀₁' hω l₀₁ hu
    have h2 := hyz.mul h₁₂' hω' l₁₂ hu₁₂
    have h3 := (H x y z hxy hyz).mul h₀₂' hω'' l₀₂ hu₀₂
    have hp p : (e₁₂ (e₀₁.symm p)).1.1 = p.1.2 ∧ (e₀₂ (e₀₁.symm p)).1.1 = p.1.1 ∧
        (e₀₂ (e₀₁.symm p)).1.2 = (e₁₂ (e₀₁.symm p)).1.2 := by
      obtain ⟨t, rfl⟩ := e₀₁.surjective p
      rw [e₀₁.symm_apply_apply, (he t).1, (he t).2.1, (he t).2.2]
      exact ⟨rfl, rfl, rfl⟩
    have ext {N : Type u} [AddCommGroup N] [Module R N] {f g : L₀₁.pairs →ₗ[R] N}
        (e : ∀ p, f p = g p) : map f u = map g u := by rw [LinearMap.ext e]
    rw [map_map, map_map, map_map, map_map] at h2 h3
    exact ⟨_, _, h1,
      Eq.mp (congrArg (fun a => Carries ω' L₁₂' (y * a) _) (ext fun p => (hp p).1)) h2,
      Eq.mp (congrArg₂ (fun a b => Carries ω'' L₀₂' (x * a) (z * b)) (ext fun p => (hp p).2.1)
        (ext fun p => (hp p).2.2)) h3⟩

/-- An isomorphism of tensor products of modules identified with others. -/
theorem exists_tensorEquiv {X Y Z X' Y' Z' : Type u} [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y]
    [Module R Y] [AddCommMonoid Z] [Module R Z] [AddCommMonoid X'] [Module R X'] [AddCommMonoid Y']
    [Module R Y'] [AddCommMonoid Z'] [Module R Z'] {E : X →ₗ[R] X'} (hE : Function.Bijective E)
    {F : Y →ₗ[R] Y'} (hF : Function.Bijective F) {G : Z →ₗ[R] Z'} (hG : Function.Bijective G)
    (C : X' ⊗[R] Y' ≃ₗ[R] Z') : ∃ γ : X ⊗[R] Y ≃ₗ[R] Z, ∀ x y, G (γ (x ⊗ₜ y)) = C (E x ⊗ₜ F y) := by
  let G' := LinearEquiv.ofBijective G hG
  exact ⟨TensorProduct.congr (.ofBijective E hE) (.ofBijective F hF) ≪≫ₗ C ≪≫ₗ G'.symm,
    fun x y => G'.apply_symm_apply _⟩

/-- Composition of maps of determinants of quotients by equal submodules. -/
theorem exists_compEquivAt {S₀ S₀' : Submodule B P₀} {S₁ S₁' : Submodule B P₁}
    {S₂ S₂' : Submodule B P₂} (e₀ : S₀' = S₀) (e₁ : S₁ = S₁') (e₂ : S₂' = S₂)
    [Module.Finite R (P₀ ⧸ S₀)] [Module.Projective R (P₀ ⧸ S₀)] [Module.Finite R (P₁ ⧸ S₁)]
    [Module.Projective R (P₁ ⧸ S₁)] [Module.Finite R (P₂ ⧸ S₂)] [Module.Projective R (P₂ ⧸ S₂)] :
    ∃ C : (determinant R (P₀ ⧸ S₀) →ₗ[R] determinant R (P₁ ⧸ S₁)) ⊗[R]
        (determinant R (P₁ ⧸ S₁') →ₗ[R] determinant R (P₂ ⧸ S₂)) ≃ₗ[R]
        (determinant R (P₀ ⧸ S₀') →ₗ[R] determinant R (P₂ ⧸ S₂')),
      ∀ φ ψ x y z, SendsTo φ (classOf S₀ x) (classOf S₁ y) →
        SendsTo ψ (classOf S₁' y) (classOf S₂ z) →
          SendsTo (C (φ ⊗ₜ ψ)) (classOf S₀' x) (classOf S₂' z) := by
  subst e₀ e₁ e₂
  obtain ⟨C, hC⟩ := exists_compEquiv (R := R) (P₀ ⧸ S₀') (P₁ ⧸ S₁) (P₂ ⧸ S₂')
  refine ⟨C, fun φ ψ x y z ⟨hx, hxy⟩ ⟨hy, hyz⟩ => ⟨hx, ?_⟩⟩
  rw [hC, ← hyz]
  exact congrArg (fun w => (ψ w).1) (Subtype.ext hxy)

include h₀₁ h₀₁' h₁₂ in
/-- **Three lattices with a common sublattice have composites of relative determinants.** -/
theorem exists_composesAt (h₁₂' : ∀ p ∈ Γ₁₂, p.2 = 0 → p = 0) (h₀₂ : ∀ p ∈ Γ₀₂, p.1 = 0 → p = 0)
    (h₀₂' : ∀ p ∈ Γ₀₂, p.2 = 0 → p = 0)
    (hdir₀₁ : ∀ L M : CommonLattice R J Γ₀₁, ∃ K : CommonLattice R J Γ₀₁,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hdir₁₂ : ∀ L M : CommonLattice R J Γ₁₂, ∃ K : CommonLattice R J Γ₁₂,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hdir₀₂ : ∀ L M : CommonLattice R J Γ₀₂, ∃ K : CommonLattice R J Γ₀₂,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs) (h : IsTriple T L₀₁ L₁₂ L₀₂) :
    ∃ γ : relativeDetLine R J Γ₀₁ ⊗[R] relativeDetLine R J Γ₁₂ ≃ₗ[R] relativeDetLine R J Γ₀₂,
      ∀ ω ω', ComposesAt ω.1 ω'.1 (γ (ω ⊗ₜ ω')).1 L₀₁ L₁₂ L₀₂ :=
  have := L₀₁.2.2.1.1
  have := L₀₁.2.2.1.2.1
  have := L₀₁.2.2.2.1
  have := L₀₁.2.2.2.2.1
  have := L₁₂.2.2.2.1
  have := L₁₂.2.2.2.2.1
  (exists_compEquivAt (R := R) h.left_eq h.middle_eq h.right_eq).elim fun C hC =>
  (exists_tensorEquiv (bijective_valueAt h₀₁ h₀₁' hdir₀₁ L₀₁)
    (bijective_valueAt h₁₂ h₁₂' hdir₁₂ L₁₂)
    (bijective_valueAt h₀₂ h₀₂' hdir₀₂ L₀₂) C).elim fun γ hγ =>
  ⟨γ, fun ω ω' x y z hxy hyz => by
    have := hC (valueAt L₀₁ ω) (valueAt L₁₂ ω') x y z hxy hyz
    rw [← hγ ω ω'] at this
    exact this⟩

theorem mem_pairs_of_triple (h : IsTriple T L₀₁ L₁₂ L₀₂) {t : P₀ × P₁ × P₂} (ht : t ∈ T) :
    (t.1, t.2.1) ∈ L₀₁.pairs ∧ t.2 ∈ L₁₂.pairs ∧ (t.1, t.2.2) ∈ L₀₂.pairs :=
  ⟨h.left.ge ⟨t, ht, rfl⟩, h.right.ge ⟨t, ht, rfl⟩, h.outer.ge ⟨t, ht, rfl⟩⟩

/-- A triple with smaller lattices is smaller. -/
theorem IsTriple.le (h₀₂ : ∀ p ∈ Γ₀₂, p.1 = 0 → p = 0) (h : IsTriple T L₀₁ L₁₂ L₀₂)
    (h' : IsTriple T' L₀₁' L₁₂' L₀₂') (l₀₁ : L₀₁'.pairs ≤ L₀₁.pairs) : T' ≤ T := fun t ht => by
  obtain ⟨t', ht', e⟩ := h.left.le (l₀₁ (mem_pairs_of_triple h' ht).1)
  obtain ⟨e₁, e₂⟩ : t'.1 = t.1 ∧ t'.2.1 = t.2.1 := Prod.ext_iff.1 e
  have e₃ := h₀₂ _ (sub_mem (L₀₂.2.1 (mem_pairs_of_triple h ht').2.2)
    (L₀₂'.2.1 (mem_pairs_of_triple h' ht).2.2)) (sub_eq_zero.2 e₁)
  have e₃' : t'.2.2 = t.2.2 := sub_eq_zero.1 (congrArg Prod.snd e₃)
  exact (Prod.ext e₁ (Prod.ext e₂ e₃') : t' = t) ▸ ht'

/-- Common lattices with the same sublattices come from a triple. -/
theorem exists_isTriple (h₀₂ : ∀ p ∈ Γ₀₂, p.1 = 0 → p = 0)
    (comp : ∀ p ∈ Γ₀₁, ∀ q ∈ Γ₁₂, p.2 = q.1 → (p.1, q.2) ∈ Γ₀₂) (e₀ : L₀₁.left = L₀₂.left)
    (e₁ : L₀₁.right = L₁₂.left) : ∃ T, IsTriple T L₀₁ L₁₂ L₀₂ := by
  have key {p w} (hp : p ∈ L₀₁.pairs) (hw : w ∈ L₀₂.pairs) (e : p.1 = w.1) {q} (hq : q ∈ L₁₂.pairs)
      (e' : p.2 = q.1) : q.2 = w.2 :=
    sub_eq_zero.1 (congrArg Prod.snd (h₀₂ _ (sub_mem (comp p (L₀₁.2.1 hp) q (L₁₂.2.1 hq) e')
      (L₀₂.2.1 hw)) (sub_eq_zero.2 e)))
  refine ⟨L₀₁.pairs.comap (LinearMap.id.prodMap (.fst B P₁ P₂)) ⊓
    L₁₂.pairs.comap (.snd B P₀ (P₁ × P₂)), le_antisymm (fun p hp => ?_) ?_,
    le_antisymm (fun q hq => ?_) ?_, le_antisymm (fun w hw => ?_) ?_⟩
  · obtain ⟨q, hq, e⟩ := e₁.le ⟨p, hp, rfl⟩
    exact ⟨(p.1, q), ⟨(Prod.ext rfl e : (p.1, q.1) = p) ▸ hp, hq⟩, Prod.ext rfl e⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ht.1
  · obtain ⟨p, hp, e⟩ := e₁.ge ⟨q, hq, rfl⟩
    exact ⟨(p.1, q), ⟨(Prod.ext rfl e.symm : (p.1, q.1) = p) ▸ hp, hq⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ht.2
  · obtain ⟨p, hp, e⟩ := e₀.ge ⟨w, hw, rfl⟩
    obtain ⟨q, hq, e'⟩ := e₁.le ⟨p, hp, rfl⟩
    exact ⟨(p.1, q), ⟨(Prod.ext rfl e' : (p.1, q.1) = p) ▸ hp, hq⟩,
      Prod.ext e (key hp hw e hq e'.symm)⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨w, hw, e⟩ := e₀.le ⟨_, ht.1, rfl⟩
    have e' : (t.1, t.2.2) = w := Prod.ext e.symm (key ht.1 hw e.symm ht.2 rfl)
    exact (e' ▸ hw : (t.1, t.2.2) ∈ L₀₂.pairs)

theorem ComposesAt.unique (h : IsTriple T L₀₁ L₁₂ L₀₂) {ω : Family R J Γ₀₁} {ω' : Family R J Γ₁₂}
    {η η' : Family R J Γ₀₂} (H : ComposesAt ω ω' η L₀₁ L₁₂ L₀₂)
    (H' : ComposesAt ω ω' η' L₀₁ L₁₂ L₀₂) : η L₀₂ = η' L₀₂ := by
  refine LinearMap.ext fun ⟨x, hx⟩ => ?_
  obtain ⟨x, rfl⟩ := surjective_classOf L₀₂.left x
  obtain ⟨y, hxy⟩ := Carries.exists_right ω ((classOf_mem_congr h.left_eq).1 hx)
  obtain ⟨z, hyz⟩ := Carries.exists_right ω' ((classOf_mem_congr h.middle_eq).1 hxy.right_mem)
  exact Subtype.ext ((H x y z hxy hyz).2.trans (H' x y z hxy hyz).2.symm)

include h₀₁ h₀₁' h₁₂ in
/-- Families that compose for two triples are the same. -/
theorem ComposesAt.congr (h₁₂' : ∀ p ∈ Γ₁₂, p.2 = 0 → p = 0) (h₀₂ : ∀ p ∈ Γ₀₂, p.1 = 0 → p = 0)
    (h₀₂' : ∀ p ∈ Γ₀₂, p.2 = 0 → p = 0)
    (hdir₀₂ : ∀ L M : CommonLattice R J Γ₀₂, ∃ K : CommonLattice R J Γ₀₂,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs) {ω : Family R J Γ₀₁} (hω : IsCompatible ω)
    {ω' : Family R J Γ₁₂} (hω' : IsCompatible ω') {η η' : Family R J Γ₀₂} (hη : IsCompatible η)
    (hη' : IsCompatible η') {S : Submodule B (P₀ × P₁ × P₂)} {M₀₁ : CommonLattice R J Γ₀₁}
    {M₁₂ : CommonLattice R J Γ₁₂} {M₀₂ : CommonLattice R J Γ₀₂} (hS : IsTriple S M₀₁ M₁₂ M₀₂)
    (hT : IsTriple T L₀₁ L₁₂ L₀₂) (hT' : IsTriple T' L₀₁' L₁₂' L₀₂') (hM : L₀₁'.pairs ≤ M₀₁.pairs)
    (hL : L₀₁'.pairs ≤ L₀₁.pairs) (H : ComposesAt ω ω' η M₀₁ M₁₂ M₀₂)
    (H' : ComposesAt ω ω' η' L₀₁ L₁₂ L₀₂) : ComposesAt ω ω' η L₀₁ L₁₂ L₀₂ := by
  have e := ((H.of_le h₀₁ h₀₁' h₁₂ h₁₂' h₀₂' hω hω' hη hS hT' (hS.le h₀₂ hT' hM)).unique hT'
    (H'.of_le h₀₁ h₀₁' h₁₂ h₁₂' h₀₂' hω hω' hη' hT hT' (hT.le h₀₂ hT' hL)))
  exact (existsUnique_isCompatible h₀₂ h₀₂' hdir₀₂ L₀₂' (η' L₀₂')).unique ⟨hη, e⟩ ⟨hη', rfl⟩ ▸ H'

include h₀₁ h₀₁' h₁₂ in
/-- **The composite of relative determinants composes for every triple.** -/
theorem IsComposite.composesAt (h₁₂' : ∀ p ∈ Γ₁₂, p.2 = 0 → p = 0)
    (h₀₂ : ∀ p ∈ Γ₀₂, p.1 = 0 → p = 0) (h₀₂' : ∀ p ∈ Γ₀₂, p.2 = 0 → p = 0)
    (hdir₀₁ : ∀ L M : CommonLattice R J Γ₀₁, ∃ K : CommonLattice R J Γ₀₁,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hdir₁₂ : ∀ L M : CommonLattice R J Γ₁₂, ∃ K : CommonLattice R J Γ₁₂,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hdir₀₂ : ∀ L M : CommonLattice R J Γ₀₂, ∃ K : CommonLattice R J Γ₀₂,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (htriple : ∀ L M : CommonLattice R J Γ₀₁, ∃ (T : Submodule B (P₀ × P₁ × P₂))
      (K₀₁ : CommonLattice R J Γ₀₁) (K₁₂ : CommonLattice R J Γ₁₂) (K₀₂ : CommonLattice R J Γ₀₂),
      IsTriple T K₀₁ K₁₂ K₀₂ ∧ K₀₁.pairs ≤ L.pairs ∧ K₀₁.pairs ≤ M.pairs)
    {γ : relativeDetLine R J Γ₀₁ ⊗[R] relativeDetLine R J Γ₁₂ ≃ₗ[R] relativeDetLine R J Γ₀₂}
    (hγ : IsComposite γ) (h : IsTriple T L₀₁ L₁₂ L₀₂) (ω : relativeDetLine R J Γ₀₁)
    (ω' : relativeDetLine R J Γ₁₂) : ComposesAt ω.1 ω'.1 (γ (ω ⊗ₜ ω')).1 L₀₁ L₁₂ L₀₂ :=
  hγ.elim fun _ hγ => hγ.elim fun M₀₁ hγ => hγ.elim fun _ hγ => hγ.elim fun _ hγ =>
  (exists_composesAt h₀₁ h₀₁' h₁₂ h₁₂' h₀₂ h₀₂' hdir₀₁ hdir₁₂ hdir₀₂ h).elim fun γ' hγ' =>
  (htriple L₀₁ M₀₁).elim fun _ hT => hT.elim fun _ hT => hT.elim fun _ hT => hT.elim fun _ hT =>
    ComposesAt.congr h₀₁ h₀₁' h₁₂ h₁₂' h₀₂ h₀₂' hdir₀₂ ω.2 ω'.2 (γ (ω ⊗ₜ ω')).2 (γ' (ω ⊗ₜ ω')).2
      ⟨hγ.1, hγ.2.1, hγ.2.2.1⟩ h hT.1 hT.2.2 hT.2.1 (hγ.2.2.2 ω ω') (hγ' ω ω')

end Triple

end LanglandsStatement.RelativeDet
