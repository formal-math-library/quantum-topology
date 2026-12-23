/-
The degree of a dotted surface.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Pictures
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SurfaceEuler
import Canon.Lemmas.SingularCohomology.CompactRetractFinite

/-!
# The degree of a dotted surface

The degree of a dotted surface is twice the number of its dots minus its Euler characteristic.  It
is additive for stacks, and all surfaces in one of the relations of Bar-Natan have the same degree.
So the morphisms of the Bar-Natan category are graded.

## Main definitions

* `FurtherNotions.AnnularCobordism.DottedSurface.degree`: the degree.
* `FurtherNotions.AnnularCobordism.degreePart`: the morphisms of a given degree.

## Main results

* `FurtherNotions.AnnularCobordism.DottedSurface.degree_stack`: the degree is additive.
* `FurtherNotions.AnnularCobordism.DottedSurface.degree_of_revolve`: surfaces of revolution.
* `FurtherNotions.AnnularCobordism.Relation.exists_degree_eq`: the relations are homogeneous.
* `FurtherNotions.AnnularCobordism.isInternal_degreePart`: the morphisms are the direct sum of their
  parts, and `FurtherNotions.AnnularCobordism.comp_mem_degreePart`: composition adds the degrees.
-/

open Set TopologicalSpace Function Topology AlgebraicTopology
open scoped ContDiff

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {M : Opens ℂ} {C D E : Curve M} {k : Type*} [CommRing k]

/-! ### The degree -/

namespace DottedSurface

/-- The degree of a dotted surface. -/
def degree (W : DottedSurface C D) : ℤ := 2 * W.dots.ncard - eulerCharacteristic W.carrier

/-- A cylinder has the degree `0`. -/
@[simp]
theorem degree_cylinder (C : Curve M) : (cylinder C).degree = 0 := by
  obtain ⟨N, hN, h0⟩ := C.exists_isHomologyFinite
  have e : (cylinder C).carrier ≃ₜ C.carrier × (univ : Set ℝ) := Homeomorph.Set.prod _ _
  have : ContractibleSpace (univ : Set ℝ) := convex_univ.contractibleSpace univ_nonempty
  rw [degree, eulerCharacteristic_eq_of_homeomorph e, (hN.prod_of_contractibleSpace).2, h0]
  simp [cylinder]

/-- **The degree is additive.** -/
theorem degree_stack (W : DottedSurface C D) (V : DottedSurface D E) :
    (W.stack V).degree = W.degree + V.degree := by
  have h : (W.stack V).dots.ncard = W.dots.ncard + V.dots.ncard := by
    have hd : Disjoint (squeeze (1 / 2) 0 '' W.dots) (squeeze (1 / 2) (1 / 2) '' V.dots) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have h1 : 1 / 2 * y.2 + 1 / 2 = 1 / 2 * x.2 + 0 := congrArg Prod.snd hxy
      linarith [(W.dots_subset hx).2.2.2, (V.dots_subset hy).2.2.1]
    rw [← ncard_image_of_injective W.dots (injective_squeeze one_half_pos.ne' 0),
      ← ncard_image_of_injective V.dots (injective_squeeze one_half_pos.ne' (1 / 2)),
      ← ncard_union_eq hd (W.finite_dots.image _) (V.finite_dots.image _)]
    rfl
  rw [degree, degree, degree, eulerCharacteristic_stack, h]
  push_cast
  ring

/-- The degree of a surface of revolution off the axis is twice the number of its dots. -/
theorem degree_of_revolve {C D : Curve annulus} {P : Set ℂ} (hP : ∀ p ∈ P, 0 < p.re)
    (W : DottedSurface C D) (h : W.carrier = revolve P) : W.degree = 2 * W.dots.ncard := by
  obtain ⟨N, hN⟩ := W.exists_isHomologyFinite
  rw [h] at hN
  have hA : IsHomologyFinite P N := (hN.of_homeomorph (revolveHomeomorph hP)).of_retract
    ⟨fun a => (1, a), by fun_prop⟩ ⟨Prod.snd, continuous_snd⟩ rfl
  rw [degree, h, eulerCharacteristic_eq_of_homeomorph (revolveHomeomorph hP),
    (Manifold.eulerCharacteristic_circle_prod_eq_zero hA).2, sub_zero]

/-- Cutting a neck and putting a dot on one of the caps keeps the degree. -/
theorem degree_eq_of_neck {W W' : DottedSurface C D} {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow (slab M) e) {p : ℂ × ℝ} (hW : W.LooksLike e neck ∅)
    (hW' : W'.LooksLike e caps {p}) (h : W.AgreeOff e W') : W'.degree = W.degree := by
  obtain ⟨N, hN⟩ := W.exists_isHomologyFinite
  obtain ⟨B, hBe, hB, hout, fA, fD, fI, hχ⟩ :=
    exists_isCompact_core he.isOpenEmbedding hW.1 hW'.1 h.1
  have h1 := eulerCharacteristic_eq_add_two he.isOpenEmbedding.isOpen_range hB.isClosed hBe hout hN
    fA fD fI hχ
  have h0 : e p ∉ W.dots := fun h => notMem_empty p (hW.2.subset h)
  have h2 : W'.dots.ncard = W.dots.ncard + 1 := by
    rw [eq_insert_of_preimage_eq he.injective hW.2 hW'.2 h.2,
      ncard_insert_of_notMem h0 W.finite_dots]
  rw [degree, degree, h1, h2]
  push_cast
  ring

/-- Leaving out a sphere with one dot keeps the degree. -/
theorem degree_eq_of_sphere {W W' : DottedSurface C D} {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow (slab M) e) {p : ℂ × ℝ} (hW : W.LooksLike e sphere {p})
    (hW' : W'.LooksLike e ∅ ∅) (h : W.AgreeOff e W') : W'.degree = W.degree := by
  obtain ⟨N, hN⟩ := W'.exists_isHomologyFinite
  have hK : IsCompact (e '' sphere) := isCompact_sphere.image he.isOpenEmbedding.continuous
  have i : W.carrier ∩ range e = e '' sphere := by rw [← hW.1, image_preimage_eq_inter_range]
  have hd : Disjoint W'.carrier (range e) := disjoint_left.2 (by
    rintro _ hx ⟨y, rfl⟩
    exact hW'.1.le hx)
  have hU : W.carrier = e '' sphere ∪ W'.carrier := by
    rw [← i, ← hd.sdiff_eq_left, ← h.1, inter_union_sdiff]
  have e' := he.isOpenEmbedding.isEmbedding.homeomorphImage sphere
  have h1 : W.dots = insert (e p) W'.dots :=
    eq_insert_of_preimage_eq he.injective hW'.2 hW.2 h.2.symm
  have h2 : e p ∉ W'.dots := fun h => notMem_empty p (hW'.2.subset h)
  have hS : IsHypersurface (e '' sphere ∪ W'.carrier) := hU ▸ W.isSurfaceAt
  have hd' := hd.symm.mono_left (image_subset_range e sphere)
  obtain ⟨N', hN'⟩ :=
    (hS.left_of_union W'.isClosed hd').exists_isHomologyFinite finrank_complex_prod_real hK
  rw [degree, degree, h1, ncard_insert_of_notMem h2 W'.finite_dots, hU,
    eulerCharacteristic_union_of_isClosed hK.isClosed W'.isClosed hd'
      (hN'.mono (le_max_left N' N)) (hN.mono (le_max_right N' N)),
    ← eulerCharacteristic_eq_of_homeomorph e', eulerCharacteristic_sphere]
  push_cast
  ring

end DottedSurface

/-- **The relations are homogeneous.** -/
theorem Relation.exists_degree_eq {x : DottedSurface C D →₀ k} (hx : Relation k x) :
    ∃ d : ℤ, ∀ W ∈ x.support, W.degree = d := by
  classical
  have h1 : ∀ {W V : DottedSurface C D}, V ∈ (Finsupp.single W (1 : k)).support → V = W :=
    fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h)
  have h2 : ∀ {W W' : DottedSurface C D}, W'.degree = W.degree →
      ∀ V ∈ (Finsupp.single W (1 : k) - Finsupp.single W' 1).support, V.degree = W.degree :=
    fun h V hV => (Finset.mem_union.1 (Finsupp.support_sub hV)).elim (fun h' => by rw [h1 h'])
      fun h' => by rw [h1 h', h]
  cases hx with
  | isotopy W W' Θ hΘ hW hP =>
    refine ⟨_, h2 ?_⟩
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    let h : ℂ × ℝ ≃ₜ ℂ × ℝ :=
      ⟨⟨Θ 1, Θ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩, (hΘ.contDiff 1).continuous,
        (hΘ'.contDiff 1).continuous⟩
    have h3 : eulerCharacteristic W.carrier = eulerCharacteristic ↥(Θ 1 '' W.carrier) :=
      eulerCharacteristic_eq_of_homeomorph (h.image _)
    rw [DottedSurface.degree, DottedSurface.degree, ← hW, ← hP,
      ncard_image_of_injective _ (hΘ.bijective 1).1, h3]
  | dot W W' P p q h hpq hp hq hW hW' =>
    refine ⟨_, h2 ?_⟩
    have hPf : P.Finite := W.finite_dots.subset (hW ▸ subset_insert p P)
    rw [DottedSurface.degree, DottedSurface.degree, h, hW, hW', ncard_insert_of_notMem hp hPf,
      ncard_insert_of_notMem hq hPf]
  | twoDots W p q hp hq hne hpq => exact ⟨W.degree, fun V hV => by rw [h1 hV]⟩
  | neck W W₁ W₂ e he p q hp hq hW hW₁ hW₂ h₁ h₂ =>
    exact ⟨_, fun V hV => (Finset.mem_union.1 (Finsupp.support_sub hV)).elim
      (h2 (DottedSurface.degree_eq_of_neck he hW hW₁ h₁) V)
      fun h' => by rw [h1 h', DottedSurface.degree_eq_of_neck he hW hW₂ h₂]⟩
  | sphere W e he hW => exact ⟨W.degree, fun V hV => by rw [h1 hV]⟩
  | dottedSphere W W' e he p hW hW' h =>
    exact ⟨_, h2 (DottedSurface.degree_eq_of_sphere he hW hW' h)⟩

/-- Surfaces that are equal by one relation have the same degree. -/
theorem degree_eq_of_relation [Nontrivial k] {W V : DottedSurface C D}
    (h : Relation k (.single W 1 - .single V 1)) : W.degree = V.degree := by
  classical
  by_cases hWV : W = V
  · rw [hWV]
  · obtain ⟨d, hd⟩ := h.exists_degree_eq
    rw [hd W (by simp [Ne.symm hWV]), hd V (by simp [hWV])]

/-! ### The grading -/

/-- The morphisms of degree `d`. -/
def degreePart (k : Type*) [CommRing k] (C D : Curve M) (d : ℤ) : Submodule k (Mor k C D) :=
  Submodule.span k {f | ∃ W : DottedSurface C D, W.degree = d ∧ cls k W = f}

/-- The class of a dotted surface lies in the part of its degree. -/
theorem cls_mem_degreePart (W : DottedSurface C D) : cls k W ∈ degreePart k C D W.degree :=
  Submodule.subset_span ⟨W, rfl, rfl⟩

/-- Composition adds the degrees. -/
theorem comp_mem_degreePart {a b : ℤ} {f : Mor k C D} {g : Mor k D E} (hf : f ∈ degreePart k C D a)
    (hg : g ∈ degreePart k D E b) : comp C D E f g ∈ degreePart k C E (a + b) := by
  have h : Submodule.map₂ (comp C D E) (degreePart k C D a) (degreePart k D E b) ≤
      degreePart k C E (a + b) := by
    rw [degreePart, degreePart, Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨W, rfl, rfl⟩, _, ⟨V, rfl, rfl⟩, rfl⟩
    show comp C D E (cls k W) (cls k V) ∈ degreePart k C E (W.degree + V.degree)
    rw [comp_cls, ← DottedSurface.degree_stack]
    exact cls_mem_degreePart _
  exact h (Submodule.apply_mem_map₂ _ hf hg)

/-- The part of degree `d` of a morphism. -/
def degreeComponent (k : Type*) [CommRing k] (C D : Curve M) (d : ℤ) : Mor k C D →ₗ[k] Mor k C D :=
  lift (fun W => if W.degree = d then cls k W else 0) fun x hx => by
    obtain ⟨e, he⟩ := hx.exists_degree_eq
    have h := linearCombination_cls_eq_zero hx
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h ⊢
    by_cases hed : e = d
    · rw [← h]
      exact Finset.sum_congr rfl fun W hW => by rw [if_pos ((he W hW).trans hed)]
    · exact Finset.sum_eq_zero fun W hW => by
        rw [if_neg fun h => hed ((he W hW).symm.trans h), smul_zero]

/-- The part of degree `d` of the class of a dotted surface is this class if the surface has the
degree `d`, and zero otherwise. -/
@[simp]
theorem degreeComponent_cls (d : ℤ) (W : DottedSurface C D) :
    degreeComponent k C D d (cls k W) = if W.degree = d then cls k W else 0 := lift_cls _ _ _

/-- A morphism of degree `d` is its own part of degree `d`. -/
theorem degreeComponent_eq_self {d : ℤ} {f : Mor k C D} (hf : f ∈ degreePart k C D d) :
    degreeComponent k C D d f = f := by
  have h : degreePart k C D d ≤ LinearMap.eqLocus (degreeComponent k C D d) .id :=
    Submodule.span_le.2 (by
      rintro _ ⟨W, rfl, rfl⟩
      exact (degreeComponent_cls _ _).trans (if_pos rfl))
  exact h hf

/-- The part of degree `d` of a morphism of another degree is zero. -/
theorem degreeComponent_eq_zero {d e : ℤ} (h : e ≠ d) :
    degreePart k C D e ≤ LinearMap.ker (degreeComponent k C D d) := Submodule.span_le.2 (by
  rintro _ ⟨W, rfl, rfl⟩
  exact (degreeComponent_cls _ _).trans (if_neg h))

/-- **The morphisms are graded by the degree.** -/
theorem isInternal_degreePart : DirectSum.IsInternal (degreePart k C D) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun d => ?_) ?_
  · refine Submodule.disjoint_def.2 fun f hf hf' => ?_
    have h : ⨆ (e) (_ : e ≠ d), degreePart k C D e ≤ LinearMap.ker (degreeComponent k C D d) :=
      iSup₂_le fun e he => degreeComponent_eq_zero he
    rw [← degreeComponent_eq_self hf]
    exact h hf'
  · refine eq_top_iff.2 fun f _ => ?_
    induction f using mor_induction with
    | zero => exact zero_mem _
    | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
    | smul a f hf => exact Submodule.smul_mem _ a (hf trivial)
    | cls W => exact Submodule.mem_iSup_of_mem W.degree (cls_mem_degreePart W)

end FurtherNotions.AnnularCobordism
