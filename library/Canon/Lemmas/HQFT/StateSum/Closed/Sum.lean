/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.SimplicialComplex.OrderedFace
import Canon.Lemmas.StateSum.Graded.Labels
import Canon.Lemmas.StateSum.InvariantBridge
import Canon.Lemmas.StateSum.IsoEquivalence
import Canon.Lemmas.Triangulation.PositiveOrderings

/-!
# The state sum with holonomies as a positional sum

The state sum `HQFT.gradedStateSum` of a triangulation with holonomies, for any representatives
of the simple objects, is the positional sum of the weights of fixed representatives with the
labels of every edge confined to its degree (`HQFT.StateSum.gradedStateSum_eq_positionalSum`); in
particular it does not depend on the representatives.  The value of a filling of a cobordism
with empty bases is such a positional sum
(`HQFT.StateSum.Filling.value_eq_of_isEmpty`).
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- Vectors and covectors beyond the rank being zero, the families restricted to any bound on
the rank form a dual pair. -/
theorem Reps.isDualPair_fin (a b c : R.Label) {N : ℕ} (h : R.rank a b c ≤ N) :
    IsDualPair (_root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) (R.obj b)
      (R.obj a ⊗ R.obj c)) (fun i : Fin N => R.B a b c i) (fun i => R.B' a b c i) := by
  have key : ∀ {A : Type v₁} [AddCommMonoid A] (f : ℕ → A),
      (∀ i, R.rank a b c ≤ i → f i = 0) →
      ∑ i : Fin N, f i = ∑ i : Fin (R.rank a b c), f i := by
    intro A _ f hf
    rw [Fin.sum_univ_eq_sum_range f N, Fin.sum_univ_eq_sum_range f]
    exact (Finset.sum_subset (Finset.range_mono h) fun i _ hi =>
      hf i (not_lt.1 fun hlt => hi (Finset.mem_range.2 hlt))).symm
  refine ⟨fun z => Eq.trans ?_ ((R.isDualPair a b c).1 z),
    fun y => Eq.trans ?_ ((R.isDualPair a b c).2 y)⟩
  · exact key (fun i => _root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) (R.obj b)
      (R.obj a ⊗ R.obj c) z (R.B' a b c i) • R.B a b c i) fun i hi => by
        simp [R.B_eq_zero a b c i hi]
  · exact key (fun i => _root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) (R.obj b)
      (R.obj a ⊗ R.obj c) (R.B a b c i) y • R.B' a b c i) fun i hi => by
        simp [R.B'_eq_zero a b c i hi]

/-- Representatives of one degree correspond to the fixed ones, up to isomorphism. -/
theorem Reps.exists_equiv (a : G) {n : ℕ} {S : Fin n → C}
    (hS : γ.IsRepresentativeSimples k a S) :
    ∃ e : Fin n ≃ Fin (R.n a), ∀ i, Nonempty (S i ≅ R.S a (e i)) := by
  have hF : ∀ {n : ℕ} {S : Fin n → C}, γ.IsRepresentativeSimples k a S →
      _root_.StateSum.Graded.IsLabelFamily k γ (fun _ => a) S ∧
        _root_.StateSum.Graded.Covers γ (fun _ => a) S a := fun {n S} hS => by
    refine ⟨⟨hS.mem, hS.end_scalar, hS.eq_zero⟩, fun Y hY => ?_⟩
    obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := hS.exists_decomposition Y hY
    refine ⟨m, fun l => ⟨⟨s l, rfl⟩, e.hom ≫ b.π l, b.ι l ≫ e.inv⟩, ?_⟩
    calc ∑ l, (e.hom ≫ b.π l) ≫ b.ι l ≫ e.inv = e.hom ≫ (∑ l, b.π l ≫ b.ι l) ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 Y := by rw [Limits.IsBilimit.total hb]; simp
  obtain ⟨e, he⟩ := (hF hS).1.exists_equiv (hF (R.isRepresentative a)).1
    (fun _ => (hF (R.isRepresentative a)).2) fun _ => (hF hS).2
  exact ⟨e, fun i => (he i).2⟩

/-- A sum over a type is the sum along an injection that meets every non-zero term. -/
theorem finsum_eq_finsum_of_injective {α β A : Type*} [AddCommMonoid A] (f : β → A) {i : α → β}
    (hi : Function.Injective i) (h : ∀ b, f b ≠ 0 → ∃ a, i a = b) :
    ∑ᶠ b, f b = ∑ᶠ a, f (i a) := by
  rw [← finsum_mem_range hi, ← finsum_mem_univ f]
  exact finsum_mem_inter_support_eq' f _ _ fun b hb => iff_of_true trivial (h b hb)

section Complex

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}

/-- On an oriented singular manifold the simplicial invariant of the category at simple objects
isomorphic to fixed representatives is the sum over the states of the products of the weights of
the representatives. -/
theorem simplicialInvariant_categoryModel_eq (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (ℓ : K.OrdEdge → R.Label)
    (Z : K.OrdEdge → {Y : C // IsSimpleObject k Y})
    (hZ : ∀ e, Nonempty ((Z e : C) ≅ R.obj (ℓ e))) :
    _root_.StateSum.simplicialInvariant (_root_.StateSum.categoryModel k C) K P Z =
      ∑ᶠ s : K.OrdTriangle → ℕ, ∏ᶠ σ : K.OrdTetrahedron,
        _root_.StateSum.tetScalar R.gp R.gn P ℓ s σ := by
  classical
  have := fun Y Y' : C => IsAdditiveSpherical.finite_hom (k := k) Y Y'
  have := finite_ordEdge hK.1
  have := finite_ordTetrahedron hK.1
  let := Fintype.ofFinite K.OrdEdge
  let := Fintype.ofFinite K.OrdTetrahedron
  have hcyc : ∀ (Y Y' : C) (f : Y ⟶ Y') (g : Y' ⟶ Y),
      _root_.StateSum.sphericalTrace k Y (f ≫ g) =
        _root_.StateSum.sphericalTrace k Y' (g ≫ f) := fun Y Y' f g => by
    rw [_root_.StateSum.sphericalTrace_eq_scalarTraceForm]
    exact _root_.StateSum.scalarTraceForm_comp_comm k f g
  obtain ⟨N, hN⟩ : ∃ N, ∀ a b c, R.rank (ℓ a) (ℓ b) (ℓ c) ≤ N :=
    ⟨Finset.univ.sup fun p : K.OrdEdge × K.OrdEdge × K.OrdEdge =>
      R.rank (ℓ p.1) (ℓ p.2.1) (ℓ p.2.2), fun a b c =>
      Finset.le_sup (f := fun p : K.OrdEdge × K.OrdEdge × K.OrdEdge =>
        R.rank (ℓ p.1) (ℓ p.2.1) (ℓ p.2.2)) (Finset.mem_univ (a, b, c))⟩
  have ψ : ∀ e, (Z e : C) ≅ R.obj (ℓ e) := fun e => (hZ e).some
  have hB := fun a b c => _root_.StateSum.isDualPair_isoVec_isoCovec hcyc (ψ a) (ψ b) (ψ c) _ _
    (R.isDualPair_fin (ℓ a) (ℓ b) (ℓ c) (hN a b c))
  have h := _root_.StateSum.simplicialInvariant_familyModel (_root_.StateSum.sphericalTrace k)
    (fun e => (Z e : C)) _ _ hB hK hP id
  have hc : _root_.StateSum.simplicialInvariant (_root_.StateSum.categoryModel k C) K P Z =
      _root_.StateSum.simplicialInvariant (_root_.StateSum.familyModel
        (_root_.StateSum.sphericalTrace k) fun e => (Z e : C)) K P id := by
    rw [_root_.StateSum.simplicialInvariant_eq_ite, _root_.StateSum.simplicialInvariant_eq_ite]
    rfl
  rw [hc, h]
  have hv : ∀ s : K.OrdTriangle → ℕ,
      ∏ᶠ σ : K.OrdTetrahedron, _root_.StateSum.tetScalar R.gp R.gn P ℓ s σ ≠ 0 →
        ∀ t, s t < N := fun s hs t => by
    by_contra hlt
    rw [not_lt] at hlt
    obtain ⟨σ, hσ, -⟩ := existsUnique_vectorSlot hK hP t
    refine hs ?_
    rw [finprod_eq_prod_of_fintype]
    refine Finset.prod_eq_zero (Finset.mem_univ σ) ?_
    have hz := R.B_eq_zero (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) (s t) ((hN _ _ _).trans hlt)
    unfold TensorNetwork.IsVectorSlot at hσ
    by_cases hp : σ.toFun ∈ P
    · rw [if_pos hp] at hσ
      rw [_root_.StateSum.tetScalar, if_pos hp]
      rcases hσ with rfl | rfl
      · exact LinearMap.congr_fun (LinearMap.congr_fun₂ ((congrArg _ hz).trans
          (map_zero (_root_.StateSum.posWeightₗ _ _ _ _ _ _ _))) _ _) _
      · exact LinearMap.congr_fun₂ ((congrArg _ hz).trans (map_zero _)) _ _
    · rw [if_neg hp] at hσ
      rw [_root_.StateSum.tetScalar, if_neg hp]
      rcases hσ with rfl | rfl
      · exact LinearMap.congr_fun (LinearMap.congr_fun₂ ((congrArg _ hz).trans
          (map_zero (_root_.StateSum.negWeightₗ _ _ _ _ _ _ _))) _ _) _
      · exact LinearMap.congr_fun₂ ((congrArg _ hz).trans (map_zero _)) _ _
  rw [finsum_eq_finsum_of_injective (i := fun (s : K.OrdTriangle → Fin N) t => (s t : ℕ)) _
    (fun s s' h => funext fun t => Fin.ext (congrFun h t))
    fun s hs => ⟨fun t => ⟨s t, hv s hs t⟩, rfl⟩]
  refine finsum_congr fun s => finprod_congr fun σ => ?_
  unfold _root_.StateSum.tetScalar
  split_ifs
  · exact _root_.StateSum.posWeight_isoVec_isoCovec hcyc _ _ _ _ _ _ _ _ _ _
  · exact _root_.StateSum.negWeight_isoVec_isoCovec hcyc _ _ _ _ _ _ _ _ _ _

end Complex

open Classical in
/-- **The state sum with holonomies is a positional sum.**  For any representatives, the state
sum of an oriented triangulation with holonomies `α` is the positional sum of the weights of
the representatives `R` for the opposite signs, the labels of an edge being confined to the
degree `deg`, the inverse of its holonomy. -/
theorem gradedStateSum_eq_positionalSum {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) {M : Type u} [TopologicalSpace M]
    (T : TriangulationB M) (oT : T.Orientation 3)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (deg : Fin T.numVertices → Fin T.numVertices → G)
    (hdeg : ∀ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
      deg e.1.1 e.1.2 = (α e)⁻¹) :
    gradedStateSum k n S (fun a i => (hS a).end_scalar i) T oT α =
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ T.numVertices *
        _root_.StateSum.positionalSum R.gp R.gn ∅
          (fun u v j => if j.1 = deg u v then R.weight j else 0) (fun _ _ _ _ => 1)
          T.complex.toPreAbstractSimplicialComplex (T.signedOrderings fun s => -oT.sign s) := by
  have hP := oT.negSigns.isOrientation_positiveOrderings hK
  have := finite_ordEdge hK.1
  let := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdEdge
  choose e he using fun a => R.exists_equiv a (hS a)
  unfold gradedStateSum
  rw [_root_.StateSum.categoryDim_eq_of_equiv k (e 1) (he 1)]
  refine congrArg _ ?_
  simp only [_root_.StateSum.positionalSum, Set.mem_empty_iff_false, exists_false, if_false,
    finprod_one, mul_one]
  let i : (∀ d, Fin (n (α d)⁻¹)) → T.complex.toPreAbstractSimplicialComplex.OrdEdge → R.Label :=
    fun ℓ d => ⟨(α d)⁻¹, e _ (ℓ d)⟩
  refine Eq.trans (finsum_congr fun ℓ => ?_)
    (finsum_eq_finsum_of_injective (i := i) _ (fun ℓ ℓ' h => funext fun d =>
      (e _).injective (eq_of_heq (Sigma.mk.inj_iff.1 (congrFun h d)).2)) fun ℓ hℓ => ?_).symm
  · refine congrArg₂ (· * ·)
      (simplicialInvariant_categoryModel_eq R hK hP (i ℓ) _ fun d => he _ (ℓ d))
      (finprod_congr fun d => ?_)
    rw [if_pos (hdeg d).symm, Reps.weight, Reps.obj, _root_.StateSum.sphericalTrace_id,
      _root_.StateSum.sphericalTrace_id]
    exact PivotalCategoryB.scalarDim_eq_of_iso k (he _ (ℓ d)).some
  · have h : ∀ d, (ℓ d).1 = (α d)⁻¹ := fun d => by
      by_contra hd
      exact right_ne_zero_of_mul hℓ ((finprod_eq_prod_of_fintype _).trans
        (Finset.prod_eq_zero (Finset.mem_univ d) (if_neg fun h' => hd (h'.trans (hdeg d)))))
    refine ⟨fun d => (e _).symm (Fin.cast (congrArg R.n (h d)) (ℓ d).2), funext fun d => ?_⟩
    refine Sigma.ext (h d).symm ((Fin.heq_ext_iff (congrArg R.n (h d).symm)).2 ?_)
    simp [i]

section Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}

open Classical in
/-- Over empty bases the value of a filling is the positional sum of its degrees. -/
theorem Filling.value_eq_of_isEmpty [IsEmpty W.xBase₀.M] [IsEmpty W.xBase₁.M]
    (F : Filling W m₀ m₁) (c₁ : m₁.Col φ R) (c₀ : m₀.Col φ R) :
    F.value φ R c₁ c₀ = (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ F.T.numVertices *
      _root_.StateSum.positionalSum R.gp R.gn ∅
        (fun u v j => if j.1 = F.deg φ u v then R.weight j else 0) (fun _ _ _ _ => 1)
        F.T.complex.toPreAbstractSimplicialComplex
        (F.T.signedOrderings fun s => -F.sign s) := by
  have := Function.isEmpty m₀.T.vertex
  have := Function.isEmpty m₁.T.vertex
  have h0 : m₀.T.numVertices = 0 := Nat.eq_zero_of_not_pos fun h => isEmptyElim (⟨0, h⟩ : Fin _)
  have hde : F.edgeWeight φ R c₀ c₁ =
      fun u v j => if j.1 = F.deg φ u v then R.weight j else 0 := by
    funext u v
    rw [Filling.edgeWeight, Function.extend_apply' _ _ _ fun ⟨e, _⟩ => isEmptyElim e.1.1,
      Function.extend_apply' _ _ _ fun ⟨e, _⟩ => isEmptyElim e.1.1]
  have hwt : F.triangleWeight φ R c₀ c₁ = fun _ _ _ _ => 1 := by
    funext a b c
    rw [Filling.triangleWeight, Function.extend_apply' _ _ _ fun ⟨t, _⟩ => isEmptyElim t.1.1,
      Function.extend_apply' _ _ _ fun ⟨t, _⟩ => isEmptyElim t.1.1]
  rw [Filling.value, h0, Nat.sub_zero, hde, hwt]

end Filling

end HQFT.StateSum

end
