import Canon.Lemmas.FurtherTheory.TuraevViro.TriangleBases

/-!
# The state sums of twisted graded vector spaces

For the vector spaces graded by a finite group, with the associator twisted by a 3-cocycle, a
triangle has one state if the degrees of its edges multiply, and no state otherwise.  In the bases
of these states the weight of a tetrahedron is the value of the cocycle or its inverse.

## Main definitions

* `FurtherTheory.GradedLines.family`: the line of each degree.

## Main statements

* `FurtherTheory.GradedLines.exists_isStandard`: there are bases by the standard morphisms.
* `FurtherTheory.GradedLines.tetrahedronWeight_eq`: the weights of the tetrahedra in these bases.
-/

open CategoryTheory MonoidalCategory DefectTQFT PreAbstractSimplicialComplex TensorCat TensorNetwork
open FurtherTheory.StateSumBases

universe w v

noncomputable section

namespace FurtherTheory

namespace GradedLines

variable {k : Type w} [Field k] {G : Type v} [Group G] (κ : groupCohomology.mulCocycles₃ G kˣ)
  {n : ℕ} (f : Fin n ≃ G)

/-- The line of each degree. -/
abbrev family : Fin n → {Y : VecG k κ // IsSimpleObject k Y} :=
  fun i => ⟨VecG.single k κ (f i), VecG.isSimpleObject_single (f i)⟩

/-- Every simple object is isomorphic to one of the lines. -/
theorem existsUnique_iso_family (Y : VecG k κ) (hY : IsSimpleObject k Y) :
    ∃! i, Nonempty (Y ≅ (family κ f i : VecG k κ)) := by
  obtain ⟨g, hg, hu⟩ := VecG.existsUnique_iso_single hY
  exact ⟨f.symm g, by simpa using hg, fun i hi => f.eq_symm_apply.2 (hu _ hi)⟩

variable [Finite G]

/-- The dimension of the category, the order of the group, is not zero. -/
theorem categoryDim_ne_zero [CharZero k] : IsAdditiveSpherical.categoryDim k (VecG k κ) ≠ 0 := by
  rw [VecG.additiveCategoryDim_eq_card]
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- The state space of a triangle of lines. -/
abbrev State (x y z : Fin n) : Type w :=
  (StateSum.categoryModel k (VecG k κ)).H (family κ f x) (family κ f y) (family κ f z)

variable {κ f} in
/-- The states of a triangle of lines are the multiples of the standard morphism. -/
theorem exists_smul_eq {x y z : Fin n} (v : State κ f x y z) :
    ∃ r : k, r • (VecG.splitHom (f x) (f y) (f z) : State κ f x y z) = v :=
  ⟨_, (Fintype.sum_unique _).symm.trans
    ((VecG.isDualPair_splitHom_fuseHom (k := k) (ω := κ) (f x) (f y) (f z)).1 v)⟩

/-- The standard morphism is zero unless the degrees multiply. -/
theorem splitHom_eq_zero_iff (x y z : Fin n) :
    (VecG.splitHom (f x) (f y) (f z) : State κ f x y z) = 0 ↔ f y ≠ f x * f z := by
  classical
  refine ⟨fun h0 h => ?_, fun h => VecG.hom_ext (X := VecG.single k κ (f y))
    (Y := VecG.single k κ (f x) ⊗ VecG.single k κ (f z)) fun _ _ => VecG.mat_eq_zero _ h⟩
  have h1 : (if f y = f x * f z then 1 else 0 : k) = 0 :=
    (VecG.mat_splitHom (k := k) (ω := κ) (f x) (f y) (f z) PUnit.unit
      (PUnit.unit, PUnit.unit)).symm.trans
      (congrArg (fun v : State κ f x y z => VecG.mat v PUnit.unit (PUnit.unit, PUnit.unit)) h0)
  exact one_ne_zero ((if_pos h).symm.trans h1)

/-- A triangle of lines has one state if the degrees multiply, and none otherwise. -/
theorem finrank_state (x y z : Fin n) [Decidable (f y = f x * f z)] :
    Module.finrank k (State κ f x y z) = if f y = f x * f z then 1 else 0 := by
  split_ifs with h
  · exact finrank_eq_one_iff'.2
      ⟨_, fun h0 => (splitHom_eq_zero_iff κ f x y z).1 h0 h, exists_smul_eq⟩
  · have : Subsingleton (State κ f x y z) := ⟨fun v w => by
      obtain ⟨r, rfl⟩ := exists_smul_eq v
      obtain ⟨r', rfl⟩ := exists_smul_eq w
      rw [(splitHom_eq_zero_iff κ f x y z).2 h, smul_zero, smul_zero]⟩
    exact Module.finrank_zero_of_subsingleton

/-- A triangle of lines has a basis of states of the standard morphism, or the empty one. -/
theorem exists_basis (x y z : Fin n) :
    ∃ β : Module.Basis (Fin (Module.finrank k (State κ f x y z))) k (State κ f x y z),
      ∀ i, f y = f x * f z ∧ β i = VecG.splitHom (f x) (f y) (f z) := by
  classical
  have hr := finrank_state κ f x y z
  by_cases h : f y = f x * f z
  · rw [if_pos h] at hr
    let _ : Unique (Fin (Module.finrank k (State κ f x y z))) := hr ▸ inferInstance
    exact ⟨FiniteDimensional.basisSingleton _ hr _
        fun h0 => (splitHom_eq_zero_iff κ f x y z).1 h0 h,
      fun i => ⟨h, FiniteDimensional.basisSingleton_apply ..⟩⟩
  · rw [if_neg h] at hr
    exact ⟨Module.finBasis k _, fun i => (hr ▸ i).elim0⟩

/-- The states of the triangles of lines are written in the standard morphisms. -/
def IsStandard (b : TriangleBases k (VecG k κ)) : Prop :=
  ∀ (x y z : Fin n) (i : Fin (Module.finrank k (State κ f x y z))), f y = f x * f z ∧
    b (family κ f x) (family κ f y) (family κ f z) i = VecG.splitHom (f x) (f y) (f z)

/-- There are bases by the standard morphisms. -/
theorem exists_isStandard : ∃ b : TriangleBases k (VecG k κ), IsStandard κ f b := by
  choose β hβ using exists_basis κ f
  obtain ⟨b, hb⟩ := exists_triangleBases (S := family κ f) (fun x y h => f.injective
    (VecG.single_iso_iff.1 ⟨eqToIso (congrArg Subtype.val h)⟩)) β
  exact ⟨b, fun x y z i => ⟨(hβ x y z i).1, (congrArg (· i) (hb x y z)).trans (hβ x y z i).2⟩⟩

variable {κ f} {b : TriangleBases k (VecG k κ)}

/-- The covectors dual to a standard basis are the standard morphisms in the other direction. -/
theorem IsStandard.exists_dual (hb : IsStandard κ f b) (x y z : Fin n) :
    ∃ D : Fin (Module.finrank k (State κ f x y z)) →
        (VecG.single k κ (f x) ⊗ VecG.single k κ (f z) ⟶ VecG.single k κ (f y)),
      IsDualPair (StateSum.tracePairing (StateSum.sphericalTrace k) _ _)
        (b (family κ f x) (family κ f y) (family κ f z)) D ∧
      (∀ v j, StateSum.tracePairing (StateSum.sphericalTrace k) _ _ v (D j) =
        (b (family κ f x) (family κ f y) (family κ f z)).repr v j) ∧
      ∀ i, D i = VecG.fuseHom (f x) (f y) (f z) := by
  classical
  have hdual := (StateSum.sphericalTrace_eq_scalarTraceForm (k := k) (C := VecG k κ)).symm ▸
    VecG.isDualPair_splitHom_fuseHom (k := k) (ω := κ) (f x) (f y) (f z)
  obtain ⟨D, hD, hr⟩ := hdual.exists_dual_of_basis (b (family κ f x) (family κ f y) (family κ f z))
  refine ⟨D, hD, hr, fun i => ?_⟩
  have h1 : StateSum.tracePairing (StateSum.sphericalTrace k) _ _
      (VecG.splitHom (f x) (f y) (f z)) (D i) = 1 := by
    have h : (b (family κ f x) (family κ f y) (family κ f z)).repr
        (b (family κ f x) (family κ f y) (family κ f z) i) i = 1 := by
      rw [Module.Basis.repr_self, Finsupp.single_eq_same]
    exact (congrArg (fun v => StateSum.tracePairing (StateSum.sphericalTrace k) _ _ v (D i))
      (hb x y z i).2).symm.trans ((hr _ i).trans h)
  refine (((Fintype.sum_unique _).symm.trans (hdual.2 (D i))).symm.trans ?_)
  exact (congrArg (· • (VecG.fuseHom (f x) (f y) (f z) :
    VecG.single k κ (f x) ⊗ VecG.single k κ (f z) ⟶ VecG.single k κ (f y))) h1).trans (one_smul _ _)

/-- The matrix coefficients of the two tetrahedra of lines. -/
theorem IsStandard.coefficient_eq (hb : IsStandard κ f b) {x₀₁ x₀₂ x₁₂ x₂₃ x₁₃ x₀₃ : Fin n}
    (i₀ : Fin (Module.finrank k (State κ f x₂₃ x₁₃ x₁₂)))
    (i₁ : Fin (Module.finrank k (State κ f x₂₃ x₀₃ x₀₂)))
    (i₂ : Fin (Module.finrank k (State κ f x₁₃ x₀₃ x₀₁)))
    (i₃ : Fin (Module.finrank k (State κ f x₁₂ x₀₂ x₀₁))) :
    ((b (family κ f x₂₃) (family κ f x₁₃) (family κ f x₁₂)).tensorProduct
        (b (family κ f x₁₃) (family κ f x₀₃) (family κ f x₀₁))).repr
      ((StateSum.categoryModel k (VecG k κ)).pos (family κ f x₀₁) (family κ f x₀₂) (family κ f x₁₂)
        (family κ f x₂₃) (family κ f x₁₃) (family κ f x₀₃)
        (b (family κ f x₂₃) (family κ f x₀₃) (family κ f x₀₂) i₁ ⊗ₜ[k]
          b (family κ f x₁₂) (family κ f x₀₂) (family κ f x₀₁) i₃)) (i₀, i₂) =
      (((κ.1 (f x₂₃) (f x₁₂) (f x₀₁))⁻¹ : kˣ) : k) ∧
    ((b (family κ f x₂₃) (family κ f x₀₃) (family κ f x₀₂)).tensorProduct
        (b (family κ f x₁₂) (family κ f x₀₂) (family κ f x₀₁))).repr
      ((StateSum.categoryModel k (VecG k κ)).neg (family κ f x₀₁) (family κ f x₀₂) (family κ f x₁₂)
        (family κ f x₂₃) (family κ f x₁₃) (family κ f x₀₃)
        (b (family κ f x₂₃) (family κ f x₁₃) (family κ f x₁₂) i₀ ⊗ₜ[k]
          b (family κ f x₁₃) (family κ f x₀₃) (family κ f x₀₁) i₂)) (i₁, i₃) =
      ((κ.1 (f x₂₃) (f x₁₂) (f x₀₁) : kˣ) : k) := by
  classical
  choose D hD hr hDi using hb.exists_dual
  obtain ⟨f0, e0⟩ := hb _ _ _ i₀
  obtain ⟨f1, e1⟩ := hb _ _ _ i₁
  obtain ⟨f2, e2⟩ := hb _ _ _ i₂
  obtain ⟨f3, e3⟩ := hb _ _ _ i₃
  have htr := StateSum.sphericalTrace_eq_scalarTraceForm (k := k) (C := VecG k κ)
  constructor
  · refine ((StateSum.repr_inverseOrZero_tracePairing₂ (StateSum.sphericalTrace k) _ _ _ _
      (hD x₂₃ x₁₃ x₁₂) (hD x₁₃ x₀₃ x₀₁) (hr x₂₃ x₁₃ x₁₂) (hr x₁₃ x₀₃ x₀₁) _ _ _).trans
      (StateSum.posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    rw [e1, e3, hDi, hDi, htr]
    exact (VecG.labelModel_gp (k := k) (ω := κ) _ _ _ _ _ _ () () () ()).trans
      (if_pos ⟨f1, f3, f0.symm, f2.symm⟩)
  · refine ((StateSum.repr_inverseOrZero_tracePairing₂ (StateSum.sphericalTrace k) _ _ _ _
      (hD x₂₃ x₀₃ x₀₂) (hD x₁₂ x₀₂ x₀₁) (hr x₂₃ x₀₃ x₀₂) (hr x₁₂ x₀₂ x₀₁) _ _ _).trans
      (StateSum.negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    rw [e0, e2, hDi, hDi, htr]
    exact (VecG.labelModel_gn (k := k) (ω := κ) _ _ _ _ _ _ () () () ()).trans
      (if_pos ⟨f0, f2, f1.symm, f3.symm⟩)

variable {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
  {A : K.OrdEdge → Finset (Fin n)}

/-- The degree of an edge in a colouring by lines. -/
abbrev degree (c : Colouring k (family κ f) K A) (e : K.OrdEdge) : G :=
  f (c.1 e).1

/-- The degrees of the edges of a triangle multiply. -/
theorem degree_mul (c : Colouring k (family κ f) K A) (t : K.OrdTriangle) :
    degree c t.edge0 * degree c t.edge2 = degree c t.edge1 := by
  classical
  by_contra h
  have hr := finrank_state κ f (c.1 t.edge0).1 (c.1 t.edge1).1 (c.1 t.edge2).1
  rw [if_neg (Ne.symm h)] at hr
  exact (hr ▸ c.2 t).elim0

/-- A colouring by lines is determined by the degrees. -/
theorem colouring_ext {c c' : Colouring k (family κ f) K A} (h : ∀ e, degree c e = degree c' e) :
    c = c' := by
  classical
  obtain ⟨ℓ, s⟩ := c
  obtain ⟨ℓ', s'⟩ := c'
  obtain rfl : ℓ = ℓ' := funext fun e => Subtype.ext (f.injective (h e))
  refine congrArg _ (funext fun t => Fin.ext ?_)
  have hr := finrank_state κ f (ℓ t.edge0).1 (ℓ t.edge1).1 (ℓ t.edge2).1
  have h1 := (s t).2
  have h2 := (s' t).2
  have h3 : Module.finrank k (State κ f (ℓ t.edge0).1 (ℓ t.edge1).1 (ℓ t.edge2).1) ≤ 1 := by
    rw [hr]
    split_ifs <;> simp
  exact (Nat.lt_one_iff.1 (h1.trans_le h3)).trans (Nat.lt_one_iff.1 (h2.trans_le h3)).symm

/-- **The weight of a tetrahedron** in the standard bases. -/
theorem IsStandard.tetrahedronWeight_eq (hb : IsStandard κ f b) (P : Set (Fin 4 → V))
    (c : Colouring k (family κ f) K A) (σ : K.OrdTetrahedron) [Decidable (σ.toFun ∈ P)] :
    (StateSum.categoryModel k (VecG k κ)).tetrahedronWeight b P (fun e => family κ f (c.1 e).1)
        c.2 σ =
      ((κ.1 (degree c σ.face0.edge0) (degree c σ.face3.edge0) (degree c σ.face3.edge2) ^
        (if σ.toFun ∈ P then -1 else 1 : ℤ) : kˣ) : k) := by
  have h := hb.coefficient_eq (x₀₁ := (c.1 σ.face3.edge2).1) (x₀₂ := (c.1 σ.face3.edge1).1)
    (x₁₂ := (c.1 σ.face3.edge0).1) (x₂₃ := (c.1 σ.face0.edge0).1) (x₁₃ := (c.1 σ.face0.edge1).1)
    (x₀₃ := (c.1 σ.face1.edge1).1) (c.2 σ.face0) (c.2 σ.face1) (c.2 σ.face2) (c.2 σ.face3)
  unfold StateSum.Model.tetrahedronWeight
  by_cases hp : σ.toFun ∈ P
  · exact (if_pos hp).trans (h.1.trans (by rw [if_pos hp, zpow_neg_one]))
  · exact (if_neg hp).trans (h.2.trans (by rw [if_neg hp, zpow_one]))

/-- The dimension of a line is `1`. -/
theorem sphericalTrace_single (g : G) :
    StateSum.sphericalTrace k (VecG.single k κ g) (𝟙 _) = 1 := by
  refine (StateSum.sphericalTrace_id k _).trans ?_
  rw [VecG.scalarDim_eq]
  exact Nat.cast_one

/-- The sum of the squared dimensions of the lines is the order of the group. -/
theorem colourDim_family : colourDim k (family κ f) Finset.univ = Nat.card G := by
  have := Fintype.ofFinite G
  unfold colourDim PivotalCategoryB.categoryDim
  rw [finsum_eq_sum_of_fintype]
  simp only [VecG.scalarDim_eq, Fintype.card_unique, Nat.cast_one, one_pow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_congr f.symm]
  simp

end GradedLines

end FurtherTheory

end
