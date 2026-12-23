/-
The value of a decorated disjoint union of surfaces in a gluing family.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.BracketGenerators
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Family
import Mathlib.Data.Fintype.Option
import Mathlib.RingTheory.FiniteStability

/-!
# Values of decorated finite sets of components

For a gluing family `F`, a map `v : α → V` of legs to components and a genus `g c` for every
component, a surface value is a product over the components `c` of the members of `F` for the legs
in `c` and the genus `g c`.  The product is taken as a coproduct of algebras, so that values are
unique and can be grouped at will.

## Main definitions

* `GarsideBaxter.MooreTachikawa.GluingFamily.IsSurfaceValue F v g T`: `T` is the product.

## Main results

* `GarsideBaxter.MooreTachikawa.GluingFamily.IsSurfaceValue.isomorphic`: values are unique.
* `GarsideBaxter.MooreTachikawa.GluingFamily.exists_isSurfaceValue`: values exist.
* `GarsideBaxter.MooreTachikawa.GluingFamily.IsSurfaceValue.prod`: products of values.
-/

noncomputable section

open TensorProduct
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

/-- The point is tame. -/
theorem isTame_point {G : ComplexAlgebraicGroup} {α : Type} [IsEmpty α] :
    IsTame (point G α) := by
  intro χ v hv _ f _
  let c : ℂ := f
  have h1 : v 1 = 0 := hv.map_one_eq_zero
  have hf : f = c • (1 : (point G α).carrier) := (mul_one c).symm
  rw [hf, map_smul, h1, smul_zero]

/-- The point is holonomic. -/
theorem isHolonomic_point {G : ComplexAlgebraicGroup} {α : Type} [IsEmpty α] :
    IsHolonomic (point G α).poisson := by
  intro K _ _ _ φ δ hδ _
  have h1 : δ 1 = 0 := hδ.map_one_eq_zero
  rw [show δ = 0 from LinearMap.ext fun (c : ℂ) ↦ by
    rw [show (c : (point G α).carrier) = c • (1 : (point G α).carrier) from (mul_one c).symm,
      map_smul, h1, smul_zero, LinearMap.zero_apply]]
  exact zero_mem _

namespace GluingFamily

variable {G : ComplexAlgebraicGroup} (F : GluingFamily G) {α α' V V' : Type} [Finite α]
  [Finite α']

/-- The maps `j` present `T` as the product over the components `c` of the members of `F` for the
legs `a` with `v a = c` and the genus `g c`. -/
structure IsSurfaceMap (v : α → V) (g : V → ℕ) (T : HamiltonianAlgebra fun _ : α ↦ G)
    (j : ∀ c, (F.value {a // v a = c} (g c)).carrier →ₐ[ℂ] T.carrier) : Prop where
  /-- The algebra is the coproduct. -/
  existsUnique_lift : ∀ (R : Type) [CommRing R] [Algebra ℂ R]
    (f : ∀ c, (F.value {a // v a = c} (g c)).carrier →ₐ[ℂ] R),
    ∃! φ : T.carrier →ₐ[ℂ] R, ∀ c, φ.comp (j c) = f c
  /-- The maps respect the brackets. -/
  bracket_apply : ∀ c x y, j c ((F.value {a // v a = c} (g c)).poisson.bracket x y) =
    T.poisson.bracket (j c x) (j c y)
  /-- Different components Poisson commute. -/
  bracket_ne : ∀ c d, c ≠ d → ∀ x y, T.poisson.bracket (j c x) (j d y) = 0
  /-- A leg acts on its own component. -/
  act_apply : ∀ c (a : {a // v a = c}) h x, (T.action a.1).act h (j c x) =
    j c (((F.value {a // v a = c} (g c)).action a).act h x)
  /-- A leg fixes the other components. -/
  act_ne : ∀ a c, v a ≠ c → ∀ h x, (T.action a).act h (j c x) = j c x
  /-- The comoment map of a leg is that of its component. -/
  comoment : ∀ c (a : {a // v a = c}) ξ,
    (T.action a.1).comoment ξ = j c (((F.value {a // v a = c} (g c)).action a).comoment ξ)

/-- The Hamiltonian algebra `T` is the product over the components `c` of the members of `F` for
the legs in `c` and the genus `g c`. -/
def IsSurfaceValue (v : α → V) (g : V → ℕ) (T : HamiltonianAlgebra fun _ : α ↦ G) : Prop :=
  ∃ j : ∀ c, (F.value {a // v a = c} (g c)).carrier →ₐ[ℂ] T.carrier, F.IsSurfaceMap v g T j

variable {F} {v : α → V} {g : V → ℕ} {T : HamiltonianAlgebra fun _ : α ↦ G}
  {j : ∀ c, (F.value {a // v a = c} (g c)).carrier →ₐ[ℂ] T.carrier}

/-- Maps out of a product agree when they agree on the components. -/
theorem IsSurfaceMap.algHom_ext (h : F.IsSurfaceMap v g T j) {R : Type} [CommRing R]
    [Algebra ℂ R] {φ ψ : T.carrier →ₐ[ℂ] R} (hφ : ∀ c, φ.comp (j c) = ψ.comp (j c)) : φ = ψ :=
  (h.existsUnique_lift R fun c ↦ ψ.comp (j c)).unique hφ fun _ ↦ rfl

/-- The components generate the product. -/
theorem IsSurfaceMap.adjoin_eq_top (h : F.IsSurfaceMap v g T j) :
    Algebra.adjoin ℂ (⋃ c, Set.range (j c)) = ⊤ := by
  set S := Algebra.adjoin ℂ (⋃ c, Set.range (j c))
  have hS : ∀ c x, j c x ∈ S := fun c x ↦
    Algebra.subset_adjoin (Set.mem_iUnion_of_mem c (Set.mem_range_self x))
  obtain ⟨φ, hφ, -⟩ := h.existsUnique_lift S fun c ↦ (j c).codRestrict S (hS c)
  have hid : S.val.comp φ = AlgHom.id ℂ T.carrier :=
    h.algHom_ext fun c ↦ AlgHom.ext fun x ↦ congrArg Subtype.val (DFunLike.congr_fun (hφ c) x)
  refine eq_top_iff.2 fun x _ ↦ ?_
  rw [show x = (φ x : T.carrier) from (DFunLike.congr_fun hid x).symm]
  exact (φ x).2

/-- Values are unique up to isomorphism. -/
theorem IsSurfaceValue.isomorphic (hT : F.IsSurfaceValue v g T)
    {T' : HamiltonianAlgebra fun _ : α ↦ G} (hT' : F.IsSurfaceValue v g T') :
    T.Isomorphic T' := by
  obtain ⟨j, h⟩ := hT
  obtain ⟨j', h'⟩ := hT'
  obtain ⟨φ, hφ, -⟩ := h.existsUnique_lift _ j'
  obtain ⟨ψ, hψ, -⟩ := h'.existsUnique_lift _ j
  have e₁ : ψ.comp φ = AlgHom.id ℂ _ :=
    h.algHom_ext fun c ↦ by rw [AlgHom.comp_assoc, hφ, hψ, AlgHom.id_comp]
  have e₂ : φ.comp ψ = AlgHom.id ℂ _ :=
    h'.algHom_ext fun c ↦ by rw [AlgHom.comp_assoc, hψ, hφ, AlgHom.id_comp]
  have hj : ∀ c x, φ (j c x) = j' c x := fun c x ↦ DFunLike.congr_fun (hφ c) x
  refine isomorphic_iff.2 ⟨AlgEquiv.ofAlgHom φ ψ e₂ e₁, fun x y ↦ ?_, fun a s x ↦ ?_, fun a ξ ↦ ?_⟩
  · refine map_bracket_of_adjoin_eq_top _ _ φ h.adjoin_eq_top ?_ x y
    simp only [Set.mem_iUnion, Set.mem_range]
    rintro _ ⟨c, x, rfl⟩ _ ⟨d, y, rfl⟩
    rcases eq_or_ne c d with rfl | hcd
    · rw [← h.bracket_apply, hj, hj, hj, h'.bracket_apply]
    · rw [h.bracket_ne c d hcd, map_zero, hj, hj, h'.bracket_ne c d hcd]
  · refine DFunLike.congr_fun (h.algHom_ext (φ := φ.comp ((T.action a).act s))
      (ψ := ((T'.action a).act s).comp φ) fun c ↦ AlgHom.ext fun y ↦ ?_) x
    simp only [AlgHom.comp_apply, hj]
    rcases eq_or_ne (v a) c with hc | hc
    · rw [h.act_apply c ⟨a, hc⟩, hj, h'.act_apply c ⟨a, hc⟩]
    · rw [h.act_ne a c hc, hj, h'.act_ne a c hc]
  · show φ _ = _
    rw [h.comoment (v a) ⟨a, rfl⟩, hj, h'.comoment (v a) ⟨a, rfl⟩]

/-- An algebra isomorphic to a value is one. -/
theorem IsSurfaceValue.of_isomorphic (hT : F.IsSurfaceValue v g T)
    {T' : HamiltonianAlgebra fun _ : α ↦ G} (h : T.Isomorphic T') : F.IsSurfaceValue v g T' := by
  obtain ⟨j, hj⟩ := hT
  obtain ⟨f, hf, hact, hmom⟩ := isomorphic_iff.1 h
  refine ⟨fun c ↦ f.toAlgHom.comp (j c), fun R _ _ k ↦ ?_, fun c x y ↦ ?_, fun c d hcd x y ↦ ?_,
    fun c a s x ↦ ?_, fun a c hac s x ↦ ?_, fun c a ξ ↦ ?_⟩
  · obtain ⟨φ, hφ, hu⟩ := hj.existsUnique_lift R k
    refine ⟨φ.comp f.symm.toAlgHom, fun c ↦ AlgHom.ext fun x ↦ ?_, fun ψ hψ ↦ ?_⟩
    · exact (congrArg φ (f.symm_apply_apply _)).trans (DFunLike.congr_fun (hφ c) x)
    · rw [← hu (ψ.comp f.toAlgHom) hψ]
      exact AlgHom.ext fun x ↦ congrArg ψ (f.apply_symm_apply x).symm
  · exact (congrArg f (hj.bracket_apply c x y)).trans (hf _ _)
  · exact (hf _ _).symm.trans ((congrArg f (hj.bracket_ne c d hcd x y)).trans (map_zero f))
  · exact (hact _ s _).symm.trans (congrArg f (hj.act_apply c a s x))
  · exact (hact _ s _).symm.trans (congrArg f (hj.act_ne a c hac s x))
  · exact (hmom _ ξ).symm.trans (congrArg f (hj.comoment c a ξ))

/-- Values along bijections of the legs and of the components. -/
theorem IsSurfaceValue.reindex (hT : F.IsSurfaceValue v g T) (σ : α' ≃ α) (τ : V' ≃ V)
    {v' : α' → V'} {g' : V' → ℕ} (hv : ∀ a, v (σ a) = τ (v' a)) (hg : ∀ c, g' c = g (τ c)) :
    F.IsSurfaceValue v' g' (T.reindex σ) := by
  obtain ⟨j, h⟩ := hT
  let ε : ∀ c', {a // v' a = c'} ≃ {a // v a = τ c'} := fun c' ↦
    σ.subtypeEquiv fun a ↦ by rw [hv, τ.injective.eq_iff]
  have hiso : ∀ c', (F.value {a // v' a = c'} (g' c')).Isomorphic
      ((F.value {a // v a = τ c'} (g (τ c'))).reindex (ε c')) := fun c' ↦ by
    rw [hg c']
    exact F.relabel _ _
  choose e he hact hmom using fun c ↦ isomorphic_iff.1 (hiso c)
  refine ⟨fun c' ↦ (j (τ c')).comp (e c').toAlgHom, fun R _ _ f ↦ ?_, fun c x y ↦ ?_,
    fun c d hcd x y ↦ ?_, fun c a s x ↦ ?_, fun a c hac s x ↦ ?_, fun c a ξ ↦ ?_⟩
  · let f' : ∀ c, (F.value {a // v a = c} (g c)).carrier →ₐ[ℂ] R :=
      Equiv.piCongrLeft (fun c ↦ (F.value {a // v a = c} (g c)).carrier →ₐ[ℂ] R) τ
        fun c' ↦ (f c').comp (e c').symm.toAlgHom
    have hf' : ∀ c' x, f' (τ c') (e c' x) = f c' x := fun c' x ↦
      (DFunLike.congr_fun (Equiv.piCongrLeft_apply_apply
        (fun c ↦ (F.value {a // v a = c} (g c)).carrier →ₐ[ℂ] R) τ _ c') (e c' x)).trans
        (congrArg (f c') ((e c').symm_apply_apply x))
    obtain ⟨φ, hφ, huniq⟩ := h.existsUnique_lift R f'
    refine ⟨φ, fun c' ↦ AlgHom.ext fun x ↦ ?_, fun ψ hψ ↦ huniq ψ fun c ↦ ?_⟩
    · exact (DFunLike.congr_fun (hφ (τ c')) (e c' x)).trans (hf' c' x)
    · obtain ⟨c', rfl⟩ := τ.surjective c
      refine AlgHom.ext fun y ↦ ?_
      obtain ⟨x, rfl⟩ := (e c').surjective y
      exact (DFunLike.congr_fun (hψ c') x).trans (hf' c' x).symm
  · exact (congrArg (j _) (he c x y)).trans (h.bracket_apply _ _ _)
  · exact h.bracket_ne _ _ (τ.injective.ne hcd) _ _
  · exact (h.act_apply _ (ε c a) s _).trans (congrArg (j _) (hact c a s x).symm)
  · exact h.act_ne _ _ (by rw [hv]; exact τ.injective.ne hac) s _
  · exact (h.comoment _ (ε c a) ξ).trans (congrArg (j _) (hmom c a ξ).symm)

/-- The member of a gluing family is the value of one component. -/
theorem isSurfaceValue_value [Unique V] (v : α → V) (g : V → ℕ) :
    F.IsSurfaceValue v g (F.value α (g default)) := by
  let ε : ∀ c, {a // v a = c} ≃ α := fun c ↦
    Equiv.subtypeUnivEquiv fun a ↦ Subsingleton.elim _ _
  have hiso : ∀ c, (F.value {a // v a = c} (g c)).Isomorphic
      ((F.value α (g default)).reindex (ε c)) := fun c ↦ by
    rw [← Subsingleton.elim default c]
    exact F.relabel _ _
  choose e he hact hmom using fun c ↦ isomorphic_iff.1 (hiso c)
  refine ⟨fun c ↦ (e c).toAlgHom, fun R _ _ f ↦ ?_, he, fun c d hcd ↦ ?_,
    fun c a s x ↦ (hact c a s x).symm, fun a c hac ↦ ?_, fun c a ξ ↦ (hmom c a ξ).symm⟩
  · refine ⟨(f default).comp (e default).symm.toAlgHom, fun c ↦ AlgHom.ext fun x ↦ ?_,
      fun ψ hψ ↦ AlgHom.ext fun x ↦ ?_⟩
    · obtain rfl := Subsingleton.elim default c
      exact congrArg (f default) ((e default).symm_apply_apply x)
    · obtain ⟨x, rfl⟩ := (e default).surjective x
      exact (DFunLike.congr_fun (hψ default) x).trans
        (congrArg (f default) ((e default).symm_apply_apply x)).symm
  · exact absurd (Subsingleton.elim c d) hcd
  · exact absurd (Subsingleton.elim _ c) hac

/-- The point is the value of no components. -/
theorem isSurfaceValue_point [IsEmpty V] [IsEmpty α] (v : α → V) (g : V → ℕ) :
    F.IsSurfaceValue v g (point G α) :=
  ⟨fun c ↦ isEmptyElim c,
    fun R _ _ _ ↦ ⟨Algebra.ofId ℂ R, fun c ↦ isEmptyElim c, fun φ _ ↦
      Subsingleton.elim (α := ℂ →ₐ[ℂ] R) φ _⟩,
    fun c ↦ isEmptyElim c, fun c ↦ isEmptyElim c, fun c ↦ isEmptyElim c, fun a ↦ isEmptyElim a,
    fun c ↦ isEmptyElim c⟩

/-- The product of two values is a value. -/
theorem IsSurfaceValue.prod (hT : F.IsSurfaceValue v g T) {v' : α' → V'} {g' : V' → ℕ}
    {T' : HamiltonianAlgebra fun _ : α' ↦ G} (hT' : F.IsSurfaceValue v' g' T') :
    F.IsSurfaceValue (Sum.map v v') (Sum.elim g g') (MooreTachikawa.prod T T') := by
  obtain ⟨j, h⟩ := hT
  obtain ⟨j', h'⟩ := hT'
  let εl : ∀ c, {a // v a = c} ≃ {x : α ⊕ α' // Sum.map v v' x = Sum.inl c} := fun c ↦
    Equiv.ofBijective (fun a ↦ ⟨Sum.inl a.1, congrArg Sum.inl a.2⟩)
      ⟨fun a b hab ↦ Subtype.ext (Sum.inl_injective (congrArg Subtype.val hab)), by
        rintro ⟨a | a, ha⟩
        · exact ⟨⟨a, Sum.inl_injective ha⟩, rfl⟩
        · simp at ha⟩
  let εr : ∀ c, {a // v' a = c} ≃ {x : α ⊕ α' // Sum.map v v' x = Sum.inr c} := fun c ↦
    Equiv.ofBijective (fun a ↦ ⟨Sum.inr a.1, congrArg Sum.inr a.2⟩)
      ⟨fun a b hab ↦ Subtype.ext (Sum.inr_injective (congrArg Subtype.val hab)), by
        rintro ⟨a | a, ha⟩
        · simp at ha
        · exact ⟨⟨a, Sum.inr_injective ha⟩, rfl⟩⟩
  choose el hel hactl hmoml using fun c ↦ isomorphic_iff.1 (F.relabel (εl c) (g c))
  choose er her hactr hmomr using fun c ↦ isomorphic_iff.1 (F.relabel (εr c) (g' c))
  have b₁ : ∀ x, T.poisson.bracket 1 x = 0 ∧ T.poisson.bracket x 1 = 0 := fun x ↦ by
    have h1 : T.poisson.bracket x 1 = 0 := by simpa using T.poisson.leibniz x 1 1
    exact ⟨by rw [T.poisson.bracket_swap, h1, neg_zero], h1⟩
  have b₂ : ∀ x, T'.poisson.bracket 1 x = 0 ∧ T'.poisson.bracket x 1 = 0 := fun x ↦ by
    have h1 : T'.poisson.bracket x 1 = 0 := by simpa using T'.poisson.leibniz x 1 1
    exact ⟨by rw [T'.poisson.bracket_swap, h1, neg_zero], h1⟩
  let J : ∀ c : V ⊕ V', (F.value {x // Sum.map v v' x = c} (Sum.elim g g' c)).carrier →ₐ[ℂ]
      T.carrier ⊗[ℂ] T'.carrier := fun
    | .inl c => Algebra.TensorProduct.includeLeft.comp ((j c).comp (el c).symm.toAlgHom)
    | .inr c => Algebra.TensorProduct.includeRight.comp ((j' c).comp (er c).symm.toAlgHom)
  have hJl : ∀ c x, J (.inl c) (el c x) = j c x ⊗ₜ 1 := fun c x ↦
    congrArg (fun y ↦ j c y ⊗ₜ[ℂ] (1 : T'.carrier)) ((el c).symm_apply_apply x)
  have hJr : ∀ c x, J (.inr c) (er c x) = 1 ⊗ₜ j' c x := fun c x ↦
    congrArg (fun y ↦ (1 : T.carrier) ⊗ₜ[ℂ] j' c y) ((er c).symm_apply_apply x)
  refine ⟨J, fun R _ _ f ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨φ, hφ, hu⟩ := h.existsUnique_lift R fun c ↦ (f (.inl c)).comp (el c).toAlgHom
    obtain ⟨φ', hφ', hu'⟩ := h'.existsUnique_lift R fun c ↦ (f (.inr c)).comp (er c).toAlgHom
    refine ⟨Algebra.TensorProduct.productMap φ φ', ?_, fun ψ hψ ↦ ?_⟩
    · rintro (c | c) <;> refine AlgHom.ext fun y ↦ ?_
      · obtain ⟨x, rfl⟩ := (el c).surjective y
        exact ((congrArg _ (hJl c x)).trans
          (Algebra.TensorProduct.productMap_left_apply φ φ' _)).trans (DFunLike.congr_fun (hφ c) x)
      · obtain ⟨x, rfl⟩ := (er c).surjective y
        exact ((congrArg _ (hJr c x)).trans
          (Algebra.TensorProduct.productMap_right_apply φ φ' _)).trans
            (DFunLike.congr_fun (hφ' c) x)
    · have e₁ : ψ.comp Algebra.TensorProduct.includeLeft = φ := hu _ fun c ↦ AlgHom.ext fun x ↦
        (congrArg ψ (hJl c x)).symm.trans (DFunLike.congr_fun (hψ (.inl c)) (el c x))
      have e₂ : ψ.comp Algebra.TensorProduct.includeRight = φ' := hu' _ fun c ↦ AlgHom.ext fun x ↦
        (congrArg ψ (hJr c x)).symm.trans (DFunLike.congr_fun (hψ (.inr c)) (er c x))
      refine Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ ?_) (AlgHom.ext fun b ↦ ?_)
      · exact (DFunLike.congr_fun e₁ a).trans
          (Algebra.TensorProduct.productMap_left_apply φ φ' a).symm
      · exact (DFunLike.congr_fun e₂ b).trans
          (Algebra.TensorProduct.productMap_right_apply φ φ' b).symm
  · rintro (c | c) x y
    · obtain ⟨x, rfl⟩ := (el c).surjective x
      obtain ⟨y, rfl⟩ := (el c).surjective y
      refine (congrArg (J _) (hel c x y).symm).trans ((hJl c _).trans (Eq.trans ?_
        (congrArg₂ (fun u w ↦ (T.poisson.tensorProduct T'.poisson).bracket u w)
          (hJl c x) (hJl c y)).symm))
      simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, h.bracket_apply,
        b₂]
    · obtain ⟨x, rfl⟩ := (er c).surjective x
      obtain ⟨y, rfl⟩ := (er c).surjective y
      refine (congrArg (J _) (her c x y).symm).trans ((hJr c _).trans (Eq.trans ?_
        (congrArg₂ (fun u w ↦ (T.poisson.tensorProduct T'.poisson).bracket u w)
          (hJr c x) (hJr c y)).symm))
      simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
        h'.bracket_apply, b₁]
  · rintro (c | c) (d | d) hcd x y
    · obtain ⟨x, rfl⟩ := (el c).surjective x
      obtain ⟨y, rfl⟩ := (el d).surjective y
      refine (congrArg₂ (fun u w ↦ (T.poisson.tensorProduct T'.poisson).bracket u w)
        (hJl c x) (hJl d y)).trans ?_
      simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, b₂,
        h.bracket_ne c d fun e ↦ hcd (congrArg Sum.inl e)]
      rfl
    · obtain ⟨x, rfl⟩ := (el c).surjective x
      obtain ⟨y, rfl⟩ := (er d).surjective y
      refine (congrArg₂ (fun u w ↦ (T.poisson.tensorProduct T'.poisson).bracket u w)
        (hJl c x) (hJr d y)).trans ?_
      simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, b₁, b₂]
      rfl
    · obtain ⟨x, rfl⟩ := (er c).surjective x
      obtain ⟨y, rfl⟩ := (el d).surjective y
      refine (congrArg₂ (fun u w ↦ (T.poisson.tensorProduct T'.poisson).bracket u w)
        (hJr c x) (hJl d y)).trans ?_
      simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, b₁, b₂]
      rfl
    · obtain ⟨x, rfl⟩ := (er c).surjective x
      obtain ⟨y, rfl⟩ := (er d).surjective y
      refine (congrArg₂ (fun u w ↦ (T.poisson.tensorProduct T'.poisson).bracket u w)
        (hJr c x) (hJr d y)).trans ?_
      simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, b₁,
        h'.bracket_ne c d fun e ↦ hcd (congrArg Sum.inr e)]
      rfl
  · rintro (c | c) a s x
    · obtain ⟨a, rfl⟩ := (εl c).surjective a
      obtain ⟨x, rfl⟩ := (el c).surjective x
      exact ((congrArg _ (hJl c x)).trans ((DFunLike.congr_fun (prod_act_inl a.1 s) _).trans
        (((Algebra.TensorProduct.map_tmul _ _ _ _).trans
          (congrArg (· ⊗ₜ[ℂ] (1 : T'.carrier)) (h.act_apply c a s x))).trans
            (hJl c _).symm))).trans (congrArg (J _) (hactl c a s x))
    · obtain ⟨a, rfl⟩ := (εr c).surjective a
      obtain ⟨x, rfl⟩ := (er c).surjective x
      exact ((congrArg _ (hJr c x)).trans ((DFunLike.congr_fun (prod_act_inr a.1 s) _).trans
        (((Algebra.TensorProduct.map_tmul _ _ _ _).trans
          (congrArg ((1 : T.carrier) ⊗ₜ[ℂ] ·) (h'.act_apply c a s x))).trans
            (hJr c _).symm))).trans (congrArg (J _) (hactr c a s x))
  · rintro (a | a) (c | c) hac s x
    · obtain ⟨x, rfl⟩ := (el c).surjective x
      exact (congrArg _ (hJl c x)).trans ((DFunLike.congr_fun (prod_act_inl a s) _).trans
        ((congrArg (· ⊗ₜ[ℂ] (1 : T'.carrier))
          (h.act_ne a c (fun e ↦ hac (congrArg Sum.inl e)) s _)).trans (hJl c x).symm))
    · obtain ⟨x, rfl⟩ := (er c).surjective x
      exact (congrArg _ (hJr c x)).trans ((DFunLike.congr_fun (prod_act_inl a s) _).trans
        ((congrArg (· ⊗ₜ[ℂ] j' c x) (map_one ((T.action a).act s))).trans (hJr c x).symm))
    · obtain ⟨x, rfl⟩ := (el c).surjective x
      exact (congrArg _ (hJl c x)).trans ((DFunLike.congr_fun (prod_act_inr a s) _).trans
        ((congrArg (j c x ⊗ₜ[ℂ] ·) (map_one ((T'.action a).act s))).trans (hJl c x).symm))
    · obtain ⟨x, rfl⟩ := (er c).surjective x
      exact (congrArg _ (hJr c x)).trans ((DFunLike.congr_fun (prod_act_inr a s) _).trans
        ((congrArg ((1 : T.carrier) ⊗ₜ[ℂ] ·)
          (h'.act_ne a c (fun e ↦ hac (congrArg Sum.inr e)) s _)).trans (hJr c x).symm))
  · rintro (c | c) a ξ
    · obtain ⟨a, rfl⟩ := (εl c).surjective a
      exact (((prod_comoment_inl a.1 ξ).trans
        (congrArg (· ⊗ₜ[ℂ] (1 : T'.carrier)) (h.comoment c a ξ))).trans (hJl c _).symm).trans
          (congrArg (J _) (hmoml c a ξ))
    · obtain ⟨a, rfl⟩ := (εr c).surjective a
      exact (((prod_comoment_inr a.1 ξ).trans
        (congrArg ((1 : T.carrier) ⊗ₜ[ℂ] ·) (h'.comoment c a ξ))).trans (hJr c _).symm).trans
          (congrArg (J _) (hmomr c a ξ))

variable (F) in
/-- Values exist, of finite type and reduced. -/
theorem exists_isSurfaceValue [Finite V] (v : α → V) (g : V → ℕ) :
    ∃ T, F.IsSurfaceValue v g T ∧ Algebra.FiniteType ℂ T.carrier ∧ IsReduced T.carrier ∧
      ∀ [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ},
        RightComodule.IsNormalizedIntegral μ → HasTameCover T := by
  classical
  revert α
  induction V using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro α _ v
    obtain ⟨T, hT, hft, hred, hcov⟩ := ih (g ∘ e) (e.symm ∘ v)
    exact ⟨T.reindex (Equiv.refl α), hT.reindex (Equiv.refl α) e.symm (fun _ ↦ rfl)
      (fun c ↦ congrArg g (e.apply_symm_apply c).symm), hft, hred,
      fun hμ ↦ (hcov hμ).reindex (Equiv.refl α)⟩
  | h_empty =>
    intro α _ v
    have := Function.isEmpty v
    have : Algebra.FiniteType ℂ (point G α).carrier := inferInstanceAs (Algebra.FiniteType ℂ ℂ)
    have : IsReduced (point G α).carrier := inferInstanceAs (IsReduced ℂ)
    exact ⟨point G α, isSurfaceValue_point v g, ‹_›, ‹_›,
      fun _ ↦ isTame_point.hasTameCover isHolonomic_point⟩
  | @h_option W _ ih =>
    intro α _ v
    let v₀ : {a // ¬v a = none} → W := fun a ↦ (v a.1).get (Option.isSome_iff_ne_none.2 a.2)
    obtain ⟨T, hT, hft, hred, hcov⟩ := ih (g ∘ some) v₀
    let X := F.value {a // v a = none} (g none)
    have hX : F.IsSurfaceValue (fun _ ↦ ()) (fun _ : Unit ↦ g none) X :=
      isSurfaceValue_value (fun _ ↦ ()) fun _ ↦ g none
    let τ : Option W ≃ Unit ⊕ W :=
      { toFun := fun o ↦ o.elim (Sum.inl ()) Sum.inr
        invFun := Sum.elim (fun _ ↦ none) some
        left_inv := by rintro (_ | c) <;> rfl
        right_inv := by rintro (⟨⟩ | c) <;> rfl }
    have := F.finiteType {a // v a = none} (g none)
    have := F.isReduced {a // v a = none} (g none)
    refine ⟨(MooreTachikawa.prod X T).reindex (Equiv.sumCompl fun a ↦ v a = none).symm,
      (hX.prod hT).reindex _ τ (fun a ↦ ?_) (fun c ↦ by cases c <;> rfl),
      finiteType_prod, isReduced_tensorProduct (A := X.carrier) (B := T.carrier),
      fun hμ ↦ ((F.tameCover _ _).prod hμ (hcov hμ)).reindex _⟩
    by_cases h : v a = none
    · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun a ↦ v a = none) h]
      simp [τ, h]
    · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun a ↦ v a = none) h]
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h
      simp [τ, v₀, hc]

/-- Values are of finite type. -/
theorem IsSurfaceValue.finiteType [Finite V] (hT : F.IsSurfaceValue v g T) :
    Algebra.FiniteType ℂ T.carrier := by
  obtain ⟨T', hT', hft, -, -⟩ := F.exists_isSurfaceValue v g
  obtain ⟨e, -⟩ := isomorphic_iff.1 (hT'.isomorphic hT)
  exact Algebra.FiniteType.equiv hft e

/-- Values are reduced. -/
theorem IsSurfaceValue.isReduced [Finite V] (hT : F.IsSurfaceValue v g T) :
    IsReduced T.carrier := by
  obtain ⟨T', hT', -, hred, -⟩ := F.exists_isSurfaceValue v g
  obtain ⟨e, -⟩ := isomorphic_iff.1 (hT'.isomorphic hT)
  exact isReduced_of_injective e.symm.toAlgHom e.symm.injective

/-- Values have tame covers. -/
theorem IsSurfaceValue.hasTameCover [Finite V] [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hT : F.IsSurfaceValue v g T) : HasTameCover T := by
  obtain ⟨T', hT', -, -, hcov⟩ := F.exists_isSurfaceValue v g
  exact (hcov hμ).of_isomorphic (hT'.isomorphic hT)

end GluingFamily

end GarsideBaxter.MooreTachikawa
