import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.ArrowSpheres
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Quasicategory
import Canon.Lemmas.InfinityCat.UnderVertex.CompactCriterion
import Canon.Lemmas.InfinityCat.UnderVertex.SphereCriterion

/-!
# Compact objects of a differential graded nerve, by homology

In a full simplicial subset of a differential graded nerve an object `a` is compact as soon as,
for every colimit cocone on a small filtered diagram, the homology of the complexes of morphisms
out of `a` to the values of the diagram maps onto that to the apex, and a class that vanishes at
the apex vanishes along an edge of the diagram.

## Main definitions and results

* `InfinityCat.DGNerve.Simplex.legValue`, `InfinityCat.DGNerve.Simplex.transitionValue`.
* `InfinityCat.DGNerve.Simplex.HomologyOntoApex`,
  `InfinityCat.DGNerve.Simplex.HomologyEventuallyInjective`.
* `InfinityCat.DGNerve.Simplex.isCardinalCompact_of_homology`: the criterion.
-/

universe w₀ w v u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat.DGNerve.Simplex

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
  {P : Set ((dgNerve k C) _⦋0⦌)}

/-- An edge starts at the vertex it starts at. -/
theorem obj_zero_of_δ {f : Δ[1] ⟶ (fullSubcomplex (dgNerve k C) P : SSet.{max u v})}
    {b : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌}
    (h : stdSimplex.δ 1 ≫ f = const b) : (under (SSet.yonedaEquiv f)).obj 0 = (under b).obj 0 := by
  have e := congrArg SSet.yonedaEquiv h
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at e
  rw [← e]
  rfl

/-- An edge ends at the vertex it ends at. -/
theorem obj_one_of_δ {f : Δ[1] ⟶ (fullSubcomplex (dgNerve k C) P : SSet.{max u v})}
    {b : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌}
    (h : stdSimplex.δ 0 ≫ f = const b) : (under (SSet.yonedaEquiv f)).obj 1 = (under b).obj 0 := by
  have e := congrArg SSet.yonedaEquiv h
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at e
  rw [← e]
  rfl

variable {K : SSet.{max u v}} (h : K ⊗ Δ[1] ⟶ (fullSubcomplex (dgNerve k C) P : SSet.{max u v}))
  {y : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌} (hy : ι₁ ≫ h = const y)

/-- A leg starts at the value of the diagram. -/
theorem δ_one_legEdge (i : K _⦋0⦌) : stdSimplex.δ 1 ≫ legEdge h i = const (legStart h i) := by
  have e : lift (const i) (const (stdSimplex.obj₀Equiv.symm 0)) =
      (const i : (Δ[0] : SSet.{max u v}) ⟶ K) ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, ι₀_fst, Category.comp_id]
    · rw [lift_snd, Category.assoc, ι₀_snd, comp_const]
  rw [stdSimplex.δ_one_eq_const, ← Category.assoc, comp_lift, comp_const, Category.comp_id, e,
    Category.assoc, const_comp]

include hy in
/-- A leg ends at the apex. -/
theorem δ_zero_legEdge (i : K _⦋0⦌) : stdSimplex.δ 0 ≫ legEdge h i = const y := by
  have e : lift (const i) (const (stdSimplex.obj₀Equiv.symm 1)) =
      (const i : (Δ[0] : SSet.{max u v}) ⟶ K) ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, ι₁_fst, Category.comp_id]
    · rw [lift_snd, Category.assoc, ι₁_snd, comp_const]
  rw [stdSimplex.δ_zero_eq_const, ← Category.assoc, comp_lift, comp_const, Category.comp_id, e,
    Category.assoc, hy, comp_const]

/-- An edge of the diagram starts at the value there. -/
theorem δ_one_transition {i j : K _⦋0⦌} (e : SSet.Edge i j) :
    stdSimplex.δ 1 ≫ e.toMap ≫ ι₀ ≫ h = const (legStart h i) := by
  have : stdSimplex.δ 1 ≫ e.toMap = const i := by
    refine SSet.yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, Edge.toMap, Equiv.apply_symm_apply, e.src_eq,
      SSet.yonedaEquiv_const]
  rw [reassoc_of% this, const_comp]

/-- An edge of the diagram ends at the value there. -/
theorem δ_zero_transition {i j : K _⦋0⦌} (e : SSet.Edge i j) :
    stdSimplex.δ 0 ≫ e.toMap ≫ ι₀ ≫ h = const (legStart h j) := by
  have : stdSimplex.δ 0 ≫ e.toMap = const j := by
    refine SSet.yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, Edge.toMap, Equiv.apply_symm_apply, e.tgt_eq,
      SSet.yonedaEquiv_const]
  rw [reassoc_of% this, const_comp]

/-- The morphism of degree `0` of a leg. -/
def legValue (i : K _⦋0⦌) :
    (hom (k := k) ((under (legStart h i)).obj 0) ((under y).obj 0)).X ((0 : ℕ) : ℤ) :=
  edgeValue (legEdge h i) (obj_zero_of_δ (δ_one_legEdge h i))
    (obj_one_of_δ (δ_zero_legEdge h hy i))

/-- The morphism of degree `0` of an edge of the diagram. -/
def transitionValue {i j : K _⦋0⦌} (e : SSet.Edge i j) :
    (hom (k := k) ((under (legStart h i)).obj 0) ((under (legStart h j)).obj 0)).X
      ((0 : ℕ) : ℤ) :=
  edgeValue (e.toMap ≫ ι₀ ≫ h) (obj_zero_of_δ (δ_one_transition h e))
    (obj_one_of_δ (δ_zero_transition h e))

/-- Every cycle out of `A` into the apex is homologous to a cycle into a value of the diagram
followed by the leg there. -/
def HomologyOntoApex (A : C) : Prop :=
  ∀ (d : ℕ) (t : (hom (k := k) A ((under y).obj 0)).X (d : ℤ)),
    (∀ p, ((hom (k := k) A ((under y).obj 0)).d (d : ℤ) p).hom t = 0) →
    ∃ (i : K _⦋0⦌) (z : (hom (k := k) A ((under (legStart h i)).obj 0)).X (d : ℤ)),
      (∀ p, ((hom (k := k) A ((under (legStart h i)).obj 0)).d (d : ℤ) p).hom z = 0) ∧
      ∃ w : (hom (k := k) A ((under y).obj 0)).X ((d + 1 : ℕ) : ℤ),
        ((hom (k := k) A ((under y).obj 0)).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom w =
          t - comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) (legValue h hy i) z

/-- A cycle out of `A` into a value of the diagram that bounds after the leg there bounds after
an edge of the diagram. -/
def HomologyEventuallyInjective (A : C) : Prop :=
  ∀ (d : ℕ) (i : K _⦋0⦌) (z : (hom (k := k) A ((under (legStart h i)).obj 0)).X (d : ℤ)),
    (∀ p, ((hom (k := k) A ((under (legStart h i)).obj 0)).d (d : ℤ) p).hom z = 0) →
    (∃ w : (hom (k := k) A ((under y).obj 0)).X ((d + 1 : ℕ) : ℤ),
      ((hom (k := k) A ((under y).obj 0)).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom w =
        comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) (legValue h hy i) z) →
    ∃ (j : K _⦋0⦌) (e : SSet.Edge i j)
      (w : (hom (k := k) A ((under (legStart h j)).obj 0)).X ((d + 1 : ℕ) : ℤ)),
      ((hom (k := k) A ((under (legStart h j)).obj 0)).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom w =
        comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) (transitionValue h e) z

variable {a : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌}

/-- The end of a prism over an edge. -/
theorem end_of_isPrism {d : ℕ} {f : Δ[1] ⟶ (fullSubcomplex (dgNerve k C) P : SSet.{max u v})}
    {b : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌}
    {Φ : Δ[d] ⊗ Δ[1] ⟶ underVertex a} (hΦ : IsPrism (underVertexSubtraction a) f Φ)
    (hb : stdSimplex.δ 0 ≫ f = const b) : IsSphere (underVertexSubtraction a) b (ι₁ ≫ Φ) := by
  have e : ∀ A : SSet.{max u v}, (ι₁ : A ⟶ A ⊗ Δ[1]) ≫ snd _ _ ≫ f = const b := fun A => by
    rw [ι₁_snd_assoc, ← comp_const (stdSimplex.isTerminalObj₀.from A) (stdSimplex.obj₀Equiv.symm 1),
      ← stdSimplex.δ_zero_eq_const, Category.assoc, hb, comp_const]
  refine ⟨by rw [Category.assoc, hΦ.1, e], ?_⟩
  rw [← ι₁_comp_assoc, hΦ.2, ← Category.assoc, e]

/-- Homology onto the apex and eventually injective gives the weak equivalence of the criterion of
compactness. -/
theorem isWeakEquivalence_start_of_homology
    [Quasicategory (fullSubcomplex (dgNerve k C) P : SSet.{max u v})]
    (hK : ∀ (A : SSet.{max u v}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hS : HomologyOntoApex h hy ((under a).obj 0))
    (hI : HomologyEventuallyInjective h hy ((under a).obj 0)) :
    HigherCat.IsWeakEquivalence (pullback.fst (legPullback (underVertex.forget a) h)
      (ι₀ : (Δ[0] : SSet.{max u v}) ⊗ K ⟶ _)) := by
  refine isWeakEquivalence_start_of_spheres (G := underVertexSubtraction a)
    (underVertex.leftFibrations_forget a) hy hK ?_ ?_
  · intro d t ht
    obtain ⟨i, z, hz, w, hw⟩ := hS d (sphereValue t ht.1) (d_sphereValue ht)
    obtain ⟨x, hx, rfl⟩ := exists_sphere z hz
    refine ⟨i, x, hx, fun Φ hΦ hΦ₀ e => ?_⟩
    subst hΦ₀
    have hend := end_of_isPrism hΦ (δ_zero_legEdge h hy i)
    obtain ⟨w', hw'⟩ := exists_d_eq_of_isPrism (obj_zero_of_δ (δ_one_legEdge h i))
      (obj_one_of_δ (δ_zero_legEdge h hy i)) hΦ
      hx.1 hend.1
    have hsub : IsSphere (underVertexSubtraction a) y
        ((underVertexSubtraction a).subHom t (ι₁ ≫ Φ) e) := by
      refine ⟨(SubtractionOver.subHom_comp _ _ _ e).trans ht.1, ?_⟩
      rw [SubtractionOver.comp_subHom, SubtractionOver.subHom_congr _ ht.2 hend.2]
      exact SubtractionOver.subHom_zero _ _ _
    refine (isNull_iff hsub).2 ⟨w - w', ?_⟩
    rw [map_sub, hw, hw', sphereValue_subHom ht.1 hend.1 e]
    exact sub_sub_sub_cancel_right _ _ _
  · intro d i x hx Φ hΦ hΦ₀ hΦ₁
    subst hΦ₀
    have hend : (ι₁ ≫ Φ) ≫ underVertex.forget a = const y := (end_of_isPrism hΦ (δ_zero_legEdge h hy i)).1
    obtain ⟨w', hw'⟩ := exists_d_eq_of_isPrism (obj_zero_of_δ (δ_one_legEdge h i))
      (obj_one_of_δ (δ_zero_legEdge h hy i)) hΦ
      hx.1 hend
    have h0 : sphereValue (ι₁ ≫ Φ) hend = 0 := by
      have : ∀ (x' : Δ[d] ⟶ underVertex a) (hx' : x' ≫ underVertex.forget a = const y),
          x' = zeroOn (underVertexSubtraction a) y → sphereValue x' hx' = 0 := by
        rintro x' hx' rfl; exact sphereValue_zeroOn
      exact this _ _ hΦ₁
    rw [h0, zero_sub] at hw'
    obtain ⟨j, e, w, hw⟩ := hI d i (sphereValue (ι₀ ≫ Φ) hx.1) (d_sphereValue hx)
      ⟨-w', by rw [map_neg, hw', neg_neg]; rfl⟩
    refine ⟨j, e, fun Ψ hΨ hΨ₀ => ?_⟩
    have hend' := end_of_isPrism hΨ (δ_zero_transition h e)
    obtain ⟨w'', hw''⟩ := exists_d_eq_of_isPrism (obj_zero_of_δ (δ_one_transition h e))
      (obj_one_of_δ (δ_zero_transition h e))
      hΨ ((congrArg (· ≫ underVertex.forget a) hΨ₀).trans hx.1) hend'.1
    refine (isNull_iff hend').2 ⟨w'' + w, ?_⟩
    rw [map_add, hw'', hw]
    have hv : sphereValue (ι₀ ≫ Ψ) ((congrArg (· ≫ underVertex.forget a) hΨ₀).trans hx.1) =
        sphereValue (ι₀ ≫ Φ) hx.1 := by
      have : ∀ (x' : Δ[d] ⟶ underVertex a) (hx' : x' ≫ underVertex.forget a = _),
          x' = ι₀ ≫ Φ → sphereValue x' hx' = sphereValue (ι₀ ≫ Φ) hx.1 := by
        rintro x' hx' rfl; rfl
      exact this _ _ hΨ₀
    rw [hv]
    exact sub_add_cancel _ _

/-- **Compactness by homology.**  An object is compact if, for every colimit cocone on a small
filtered diagram, homology out of it is onto at the apex and eventually injective. -/
theorem isCardinalCompact_of_homology
    [Quasicategory (fullSubcomplex (dgNerve k C) P : SSet.{max u v})] {κ : Cardinal.{w₀}}
    (hκ : Cardinal.aleph0 ≤ κ)
    (H : ∀ (K : SSet.{max u v}) (_ : ∀ n, Small.{w₀} (K.obj n)),
      SSet.IsCardinalFiltered.{w₀} κ K →
      ∀ (p : K ⟶ (fullSubcomplex (dgNerve k C) P : SSet.{max u v})) (c : (coconeSpace p) _⦋0⦌),
        SSet.IsColimitCocone c →
          HomologyOntoApex (coconeCylinder c) (ι₁_coconeCylinder c) ((under a).obj 0) ∧
            HomologyEventuallyInjective (coconeCylinder c) (ι₁_coconeCylinder c)
              ((under a).obj 0)) :
    SSet.IsCardinalCompact.{w₀} κ a :=
  isCardinalCompact_of_underVertex fun K hKs hK p c hc =>
    isWeakEquivalence_start_of_homology (coconeCylinder c) (ι₁_coconeCylinder c)
      (hK.exists_homotopy_const hκ) (H K hKs hK p c hc).1 (H K hKs hK p c hc).2

end InfinityCat.DGNerve.Simplex
