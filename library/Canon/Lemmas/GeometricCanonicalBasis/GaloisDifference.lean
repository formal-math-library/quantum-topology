import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.KrullTopology

/-!
# The difference of two points of a normal field extension

Let `K` be a normal extension of a field `k`. Two morphisms from a scheme `T` to the spectrum of `K`
that agree over `k` differ at each point of `T` by an automorphism of `K` over `k`. These
automorphisms form a continuous map from `T` to the Galois group, which satisfies the cocycle
condition.
-/

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Two embeddings of a normal extension that agree on the base field differ by an automorphism. -/
theorem existsUnique_algEquiv {k K F : Type*} [Field k] [Field K] [Field F] [Algebra k K]
    [Normal k K] (α β : K →+* F)
    (h : α.comp (algebraMap k K) = β.comp (algebraMap k K)) :
    ∃! σ : Gal(K/k), ∀ x, β x = α (σ x) := by
  let := (α.comp (algebraMap k K)).toAlgebra
  let := α.toAlgebra
  have : IsScalarTower k K F := .of_algebraMap_eq fun _ ↦ rfl
  let φ : K →ₐ[k] F := ⟨β, fun x ↦ (RingHom.congr_fun h x).symm⟩
  refine ⟨Normal.algHomEquivAut k F K φ, fun x ↦ ?_, fun σ hσ ↦ ?_⟩
  · exact (DFunLike.congr_fun ((Normal.algHomEquivAut k F K).symm_apply_apply φ) x).symm
  · exact (Equiv.symm_apply_eq _).1 (AlgHom.ext fun x ↦ (hσ x).symm)

section

variable {K : Type u} [Field K] {T S : Scheme.{u}}

/-- The functions on a scheme over a field that come from the field. -/
noncomputable def fieldSections (a : T ⟶ Spec (.of K)) : K →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ a.appTop).hom

/-- The functions of a composition. -/
theorem fieldSections_comp (g : S ⟶ T) (a : T ⟶ Spec (.of K)) (x : K) :
    fieldSections (g ≫ a) x = g.appTop (fieldSections a x) :=
  congrArg (fun f ↦ f.hom ((Scheme.ΓSpecIso (.of K)).inv x)) (Scheme.Hom.comp_appTop g a)

/-- The functions that come from a subfield. -/
theorem fieldSections_comp_map {k : Type u} [Field k] (φ : k →+* K) (a : T ⟶ Spec (.of K)) (x : k) :
    fieldSections (a ≫ Spec.map (CommRingCat.ofHom φ)) x = fieldSections a (φ x) :=
  (fieldSections_comp _ _ _).trans (congrArg a.appTop (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) x)).symm

/-- The values at a point of the functions that come from the field. -/
noncomputable def fieldValue (a : T ⟶ Spec (.of K)) (t : T) : K →+* T.residueField t :=
  (T.Γevaluation t).hom.comp (fieldSections a)

/-- The values of the inverse image of a function. -/
theorem fieldValue_comp (g : S ⟶ T) (a : T ⟶ Spec (.of K)) (s : S) (x : K) :
    fieldValue (g ≫ a) s x = g.residueFieldMap s (fieldValue a (g s) x) :=
  (congrArg (S.Γevaluation s) (fieldSections_comp g a x)).trans
    (Scheme.Γevaluation_naturality_apply g s _).symm

/-- The points where two functions agree form a closed set. -/
theorem isClosed_fieldValue_eq (a b : T ⟶ Spec (.of K)) (x y : K) :
    IsClosed {t | fieldValue b t x = fieldValue a t y} := by
  convert (T.basicOpen (fieldSections b x - fieldSections a y)).isOpen.isClosed_compl using 1
  ext t
  refine Iff.trans ?_ (T.evaluation_eq_zero_iff_notMem_basicOpen (U := ⊤) t trivial _)
  rw [map_sub, sub_eq_zero]
  rfl

end

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {T S : Scheme.{u}}

/-- Morphisms that agree over a subfield give the same functions of that subfield. -/
theorem fieldValue_comp_algebraMap {a b : T ⟶ Spec (.of K)}
    (h : a ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) (t : T) :
    (fieldValue a t).comp (algebraMap k K) = (fieldValue b t).comp (algebraMap k K) := by
  ext x
  refine congrArg (T.Γevaluation t) ?_
  rw [← fieldSections_comp_map, ← fieldSections_comp_map, h]

section

variable [Normal k K] {a b c : T ⟶ Spec (.of K)}
    (h : a ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- Two morphisms to a normal extension of `k` that agree over `k` differ at every point by an
automorphism. -/
noncomputable def galoisDifference (t : T) : Gal(K/k) :=
  (existsUnique_algEquiv _ _ (fieldValue_comp_algebraMap h t)).choose

/-- The defining property of the difference. -/
theorem fieldValue_galoisDifference (t : T) (x : K) :
    fieldValue a t (galoisDifference h t x) = fieldValue b t x :=
  ((existsUnique_algEquiv _ _ (fieldValue_comp_algebraMap h t)).choose_spec.1 x).symm

/-- The difference is the only automorphism with its defining property. -/
theorem galoisDifference_eq {t : T} {σ : Gal(K/k)}
    (hσ : ∀ x, fieldValue b t x = fieldValue a t (σ x)) : galoisDifference h t = σ :=
  ((existsUnique_algEquiv _ _ (fieldValue_comp_algebraMap h t)).choose_spec.2 σ hσ).symm

/-- The difference depends on the two morphisms alone. -/
theorem galoisDifference_congr {a' b' : T ⟶ Spec (.of K)} (ha : a = a') (hb : b = b')
    (h' : a' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      b' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) (t : T) :
    galoisDifference h t = galoisDifference h' t := by
  subst ha hb
  rfl

/-- The difference of the inverse images of two morphisms. -/
theorem galoisDifference_comp (g : S ⟶ T)
    (h' : (g ≫ a) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      (g ≫ b) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) (s : S) :
    galoisDifference h' s = galoisDifference h (g s) :=
  galoisDifference_eq _ fun x ↦ by
    rw [fieldValue_comp, fieldValue_comp, fieldValue_galoisDifference]

/-- The differences of three morphisms. -/
theorem galoisDifference_mul
    (h' : b ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      c ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) (t : T) :
    galoisDifference (h.trans h') t = galoisDifference h t * galoisDifference h' t :=
  galoisDifference_eq _ fun x ↦ by
    rw [AlgEquiv.mul_apply, fieldValue_galoisDifference, fieldValue_galoisDifference]

/-- The difference of a morphism and its conjugate. -/
theorem galoisDifference_map {a : T ⟶ Spec (.of K)} (σ : Gal(K/k))
    (h : a ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      (a ≫ Spec.map (CommRingCat.ofHom (σ : K →+* K))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k K))) (t : T) : galoisDifference h t = σ :=
  galoisDifference_eq h fun x ↦ congrArg (T.Γevaluation t) (fieldSections_comp_map _ a x)

/-- A morphism whose compositions are conjugate goes to the points with the given difference. -/
theorem galoisDifference_apply_eq (s : S ⟶ T) {d : S ⟶ Spec (.of K)} (σ : Gal(K/k))
    (ha : s ≫ a = d) (hb : s ≫ b = d ≫ Spec.map (CommRingCat.ofHom (σ : K →+* K))) (x : S) :
    galoisDifference h (s x) = σ := by
  subst ha
  have h₁ := congrArg (s ≫ ·) h
  have h₂ := h₁.trans (congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) hb)
  exact (galoisDifference_comp h s h₁ x).symm.trans
    ((galoisDifference_congr h₁ rfl hb h₂ x).trans (galoisDifference_map σ h₂ x))

/-- The difference at two points with the same second coordinate. -/
theorem galoisDifference_apply_eq_mul {R : Scheme.{u}} (s s' : S ⟶ T) {r : S ⟶ R}
    {d d' : R ⟶ Spec (.of K)} (hd : d ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      d' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (ha : s ≫ a = r ≫ d) (ha' : s' ≫ a = r ≫ d') (hb : s ≫ b = s' ≫ b) (x : S) :
    galoisDifference h (s x) = galoisDifference hd (r x) * galoisDifference h (s' x) := by
  have h₁ := congrArg (s ≫ ·) h
  have h₂ := congrArg (s' ≫ ·) h
  have h₃ := congrArg (r ≫ ·) hd
  have h₄ := (congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) ha').symm.trans
    (h₂.trans (congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) hb.symm))
  rw [← galoisDifference_comp h s h₁, ← galoisDifference_comp h s' h₂,
    ← galoisDifference_comp hd r h₃, galoisDifference_congr h₁ ha rfl (h₃.trans h₄),
    galoisDifference_congr h₂ ha' hb.symm h₄, galoisDifference_mul h₃ h₄]

/-- The points where the difference takes a given element to a given element form an open set. -/
theorem isOpen_galoisDifference_eq (x y : K) : IsOpen {t | galoisDifference h t x = y} := by
  have hA (z : K) : IsClosed {t | galoisDifference h t x = z} := by
    convert isClosed_fieldValue_eq a b x z using 3
    rw [← fieldValue_galoisDifference h, (fieldValue a _).injective.eq_iff]
  have hx (t : T) : galoisDifference h t x ∈ (minpoly k x).rootSet K := by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero (Normal.isIntegral inferInstance x),
      by simp [Polynomial.aeval_algHom_apply]⟩
  have := ((minpoly k x).rootSet_finite K).sdiff (t := {y})
  rw [← isClosed_compl_iff]
  convert this.isClosed_biUnion fun z _ ↦ hA z using 1
  ext t
  simp [hx]

/-- The difference of two morphisms is a continuous function. -/
theorem continuous_galoisDifference : Continuous (galoisDifference h) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  let σ := galoisDifference h t
  have : Filter.Tendsto (fun s ↦ σ⁻¹ * galoisDifference h s) (𝓝 t) (𝓝 1) := by
    intro U hU
    obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff k K U).1 hU
    let b := Module.finBasis k E
    have : ∀ᶠ s in 𝓝 t, ∀ i, galoisDifference h s (b i) = σ (b i) :=
      Filter.eventually_all.2 fun i ↦ (isOpen_galoisDifference_eq h (b i) _).mem_nhds rfl
    refine Filter.mem_map.2 (this.mono fun s hs ↦ hE fun x ↦ ?_)
    have : (galoisDifference h s).toLinearMap.domRestrict E.toSubmodule =
      σ.toLinearMap.domRestrict E.toSubmodule := b.ext hs
    exact σ.symm_apply_eq.2 (LinearMap.congr_fun this x)
  exact (this.const_mul σ).congr fun s ↦ mul_inv_cancel_left _ _

end

end ComparisonTheorems.GeometricCanonicalBasis
