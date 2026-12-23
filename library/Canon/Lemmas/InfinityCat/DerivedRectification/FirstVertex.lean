import Canon.Lemmas.InfinityCat.DerivedRectification.Maps
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# The totalisation is equivalent to the first vertex

The projection of the totalisation of a simplex to its first vertex is a homotopy equivalence,
with inverse the mixed cochain of that vertex.  So the totalisation of a simplex of K-injective
complexes of injective objects is one too, and a restriction that keeps the first vertex gives a
homotopy equivalence of totalisations.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

namespace InfinityCat.DerivedRectification

open DGNerve

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {A : Type u} [Category.{v} A] [Abelian A] {n l : ℕ}
  (σ : Simplex ℤ (ChainComplex A ℤ) n)

/-- Restricting a mixed cochain gives the mixed cochain of the composite restriction. -/
theorem mixed_v_restrictX (θ : Fin (l + 1) →o Fin (n + 1)) {l' : ℕ}
    (θ' : Fin (l' + 1) →o Fin (l + 1)) (r : ℕ) (v : ℕ → Fin (n + 1)) (p q : ℤ)
    (h : p + -(r : ℤ) = q) :
    (mixed σ θ r v).v p q h ≫ restrictX (σ.map θ) θ' q = (mixed σ (θ.comp θ') r v).v p q h :=
  totalX_ext _ fun k c hc s _ => by
    change _ = (mixed σ (θ.comp θ') r v).v p q h ≫ component (σ.map (θ.comp θ')) k c (c k) q s
    rw [mixed_v_component σ (θ.comp θ') p q h hc.isMonotoneUpTo rfl, Category.assoc,
      restrictX_component (σ.map θ) θ' hc.isMonotoneUpTo rfl]
    exact mixed_v_component σ θ p q h (hc.isMonotoneUpTo.map θ') rfl s

/-- The projection of the totalisation to a vertex. -/
noncomputable def vertexProjection (a : Fin (n + 1)) :
    totalComplex σ ⟶ vertexComplex σ a where
  f p := component σ 0 (fun _ => a) a p p
  comm' p p' hp := by
    obtain rfl : p + 1 = p' := hp
    rw [totalComplex_d, totalD_component σ (fun _ _ _ _ => le_rfl) rfl (by simp),
      differentialComponent]
    simp only [Finset.range_zero, Finset.sum_empty, zero_sub, Finset.sum_range_succ, zero_add,
      Nat.sub_self, sign_zero, one_smul, sign_succ, neg_smul, neg_neg]
    rw [entry_zero σ (shiftBy (fun _ => a) 0) a rfl, Nat.cast_zero, sub_zero]

/-- The map from the first vertex to the totalisation. -/
noncomputable def firstVertexSection : vertexComplex σ 0 ⟶ totalComplex σ where
  f p := (mixed σ OrderHom.id 0 fun _ => 0).v p p (by simp)
  comm' p p' hp := by
    obtain rfl : p + 1 = p' := hp
    refine totalX_ext (σ.map OrderHom.id) fun k c hc s hs => ?_
    have h0 := δ_mixed σ OrderHom.id (r := 0) (v := fun _ => 0) (fun _ _ _ _ => le_rfl) le_rfl 1
      p (p + 1) (by simp) rfl hc.isMonotoneUpTo s hs
    rw [Finset.range_zero, Finset.sum_empty, δ_v (-((0 : ℕ) : ℤ)) 1 (by simp) _ p (p + 1) rfl p
      (p + 1) (by omega) rfl, Int.negOnePow_one, Units.neg_smul, one_smul,
      Preadditive.add_comp, Preadditive.neg_comp] at h0
    exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h0)

/-- The cochain of degree `-1` from the totalisation to itself that prepends the first vertex. -/
noncomputable def prependX (p q : ℤ) : totalX σ p ⟶ totalX σ q :=
  if p = q + 1 then
    liftTotal σ q fun k c b s => component σ (k + 1) (append 0 (fun _ => 0) c) b p s
  else 0

/-- The components of prepending the first vertex. -/
theorem prependX_component {k : ℕ} {c : ℕ → Fin (n + 1)} (hc : IsMonotoneUpTo c k)
    {b : Fin (n + 1)} (hb : b = c k) (p q s : ℤ) (hs : s + k = q) :
    prependX σ p q ≫ component σ k c b q s =
      component σ (k + 1) (append 0 (fun _ => 0) c) b p s := by
  rw [prependX]
  split_ifs with h
  · by_cases hstrict : IsStrictUpTo c k
    · refine liftTotal_component σ _ hstrict hb hs fun c' hc' =>
        component_congr σ (fun i hi => ?_) b p s
      unfold append
      split_ifs
      · rfl
      · exact hc' _ (by omega)
    · obtain ⟨i, hi, heq⟩ := hc.exists_eq_succ hstrict
      rw [component_eq_zero_of_eq σ hi heq, comp_zero,
        component_eq_zero_of_eq σ (i := i + 1) (by omega)]
      simp only [append]
      rw [if_neg (by omega), if_neg (by omega)]
      exact heq
  · rw [zero_comp, component_eq_zero_of_degree σ (by omega)]

/-- The component of the section at a sequence. -/
theorem firstVertexSection_component {k : ℕ} {c : ℕ → Fin (n + 1)} (hc : IsMonotoneUpTo c k)
    {b : Fin (n + 1)} (hb : b = c k) (p s : ℤ) :
    (firstVertexSection σ).f p ≫ component σ k c b p s =
      entry σ (k + 1) (append 0 (fun _ => 0) c) 0 b p s :=
  (mixed_v_component σ OrderHom.id (r := 0) (v := fun _ => 0) p p (by simp) hc hb s).trans (by
    rw [Nat.zero_add]
    rfl)

/-- The section followed by the projection is the identity. -/
theorem firstVertexSection_projection :
    firstVertexSection σ ≫ vertexProjection σ 0 = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun p => by
    refine (firstVertexSection_component σ (fun _ _ _ _ => le_rfl) rfl p p).trans ?_
    exact entry_one_self σ 0 rfl rfl p

/-- The projection followed by the section is homotopic to the identity. -/
noncomputable def projectionSectionHomotopy :
    Homotopy (vertexProjection σ 0 ≫ firstVertexSection σ) (𝟙 (totalComplex σ)) where
  hom := prependX σ
  zero p q h := if_neg (by simp only [ComplexShape.up_Rel] at h; omega)
  comm p := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1)]
    refine totalX_ext σ fun k c hc s hs => ?_
    have hm := hc.isMonotoneUpTo
    have hc' : IsMonotoneUpTo (append 0 (fun _ => 0) c) (k + 1) := by
      have := isMonotoneUpTo_append (r := 0) (v := fun _ => (0 : Fin (n + 1)))
        (fun _ _ _ _ => le_rfl) hm (Fin.zero_le _)
      rwa [Nat.zero_add] at this
    have hk : c k = append 0 (fun _ => 0) c (k + 1) := by simp [append]
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Preadditive.add_comp,
      Category.assoc, Category.id_comp]
    rw [firstVertexSection_component σ hm rfl, prependX_component σ hm rfl (p + 1) p s (by omega),
      totalD_component σ hc' hk (by omega), totalD_component σ hm rfl (by omega)]
    have hdel : ∀ t ∈ Finset.range k, sign (k - t) •
        (prependX σ p (p - 1) ≫ component σ (k - 1) (c ∘ skip t) (c k) (p - 1) s) =
        sign (k + 1 - (t + 1)) •
          component σ (k + 1 - 1) (append 0 (fun _ => 0) c ∘ skip (t + 1)) (c k) p s := by
      intro t ht
      have htk := Finset.mem_range.1 ht
      rw [prependX_component σ ((show IsMonotoneUpTo c (k - 1 + 1) by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact hm).comp_skip t)
        (by simp [skip, show ¬ k - 1 < t by omega, show k - 1 + 1 = k by omega]) p (p - 1) s
        (by omega), show k + 1 - (t + 1) = k - t by omega, show k - 1 + 1 = k + 1 - 1 by omega]
      congr 1
      refine component_congr σ (fun i hi => ?_) _ _ _
      simp only [append, Function.comp_apply, skip]
      split_ifs <;> first | omega | rfl | (congr 1; omega)
    have hcut : ∀ t ∈ Finset.range (k + 1), sign (k - t) •
        (prependX σ p (p - 1) ≫ component σ t c (c t) (p - 1) (p - 1 - (t : ℤ)) ≫
          entry σ (k - t) (shiftBy c t) (c t) (c k) (p - 1 - (t : ℤ)) s) =
        sign (k + 1 - (t + 1)) •
          (component σ (t + 1) (append 0 (fun _ => 0) c) (append 0 (fun _ => 0) c (t + 1)) p
              (p - ((t + 1 : ℕ) : ℤ)) ≫
            entry σ (k + 1 - (t + 1)) (shiftBy (append 0 (fun _ => 0) c) (t + 1))
              (append 0 (fun _ => 0) c (t + 1)) (c k) (p - ((t + 1 : ℕ) : ℤ)) s) := by
      intro t ht
      have htk := Finset.mem_range.1 ht
      rw [← Category.assoc, prependX_component σ (hm.mono (show t ≤ k by omega)) rfl p (p - 1)
        (p - 1 - (t : ℤ)) (by omega), show k + 1 - (t + 1) = k - t by omega,
        show append 0 (fun _ => (0 : Fin (n + 1))) c (t + 1) = c t by simp [append],
        show p - ((t + 1 : ℕ) : ℤ) = p - 1 - (t : ℤ) by omega]
      congr 2
      refine entry_congr σ (fun i hi => ?_) _ _ _ _
      simp only [shiftBy, append]
      rw [if_neg (by omega)]
      congr 1
      omega
    simp only [differentialComponent, Preadditive.comp_zsmul, Preadditive.comp_sub,
      Preadditive.comp_sum]
    rw [Finset.sum_congr rfl hdel, Finset.sum_congr rfl hcut]
    simp only [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ k, Nat.sub_zero]
    rw [show k + 1 - 1 = k from rfl,
      component_congr σ (c := append 0 (fun _ => 0) c ∘ skip 0) (c' := c)
        (fun i _ => by simp [skip, append]),
      show append 0 (fun _ => (0 : Fin (n + 1))) c 0 = 0 from rfl, Nat.cast_zero, sub_zero,
      component_congr σ (k := 0) (c := append 0 (fun _ => 0) c) (c' := fun _ => 0)
        (fun i hi => by obtain rfl := Nat.le_zero.1 hi; rfl),
      entry_congr σ (c := shiftBy (append 0 (fun _ => 0) c) 0) (c' := append 0 (fun _ => 0) c)
        (fun i _ => congrArg _ (Nat.zero_add i))]
    simp only [sign_succ, neg_smul, smul_neg, smul_sub, smul_add, smul_smul, neg_neg, neg_mul,
      sign_mul_self, one_smul]
    change component σ 0 (fun _ => 0) 0 p p ≫ _ = _
    abel

/-- The projection to the first vertex is a homotopy equivalence. -/
noncomputable def firstVertexEquiv :
    HomotopyEquiv (totalComplex σ) (vertexComplex σ 0) where
  hom := vertexProjection σ 0
  inv := firstVertexSection σ
  homotopyHomInvId := projectionSectionHomotopy σ
  homotopyInvHomId := Homotopy.ofEq (firstVertexSection_projection σ)

/-- The projection to the first vertex is a quasi-isomorphism. -/
theorem quasiIso_vertexProjection (a : Fin (n + 1)) (ha : a = 0) :
    QuasiIso (vertexProjection σ a) := by
  subst ha
  exact (firstVertexEquiv σ).quasiIso_hom

/-- The restriction followed by the projection to a vertex is the projection to its image. -/
theorem restrictTotal_projection (θ : Fin (l + 1) →o Fin (n + 1)) (a : Fin (l + 1)) :
    restrictTotal σ θ ≫ vertexProjection (σ.map θ) a = vertexProjection σ (θ a) :=
  HomologicalComplex.hom_ext _ _ fun p =>
    restrictX_component σ θ (fun _ _ _ _ => le_rfl) rfl p p

/-- A restriction that keeps the first vertex is a quasi-isomorphism. -/
theorem quasiIso_restrictTotal (θ : Fin (l + 1) →o Fin (n + 1)) (h : θ 0 = 0) :
    QuasiIso (restrictTotal σ θ) := by
  have := quasiIso_vertexProjection (σ.map θ) 0 rfl
  have : QuasiIso (restrictTotal σ θ ≫ vertexProjection (σ.map θ) 0) := by
    rw [restrictTotal_projection]
    exact quasiIso_vertexProjection σ (θ 0) h
  exact quasiIso_of_comp_right _ (vertexProjection (σ.map θ) 0)

/-- The totalisation of a simplex with K-injective first vertex is K-injective. -/
theorem isKInjective_totalComplex (h : (vertexComplex σ 0).IsKInjective) :
    (totalComplex σ).IsKInjective :=
  (firstVertexEquiv σ).symm.isKInjective

/-- The terms of the totalisation of a simplex of complexes of injective objects are
injective. -/
theorem injective_totalX (h : ∀ a p, Injective ((vertexComplex σ a).X p)) (p : ℤ) :
    Injective (totalX σ p) := by
  have : ∀ i : Strand n, Injective ((vertexComplex σ (i.seq i.1)).X (p - (i.1 : ℕ))) :=
    fun i => h _ _
  infer_instance

end InfinityCat.DerivedRectification
