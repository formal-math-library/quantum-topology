import Canon.Lemmas.InfinityCat.CardinalFilteredCocone
import Canon.Lemmas.InfinityCat.CompactObjects.FiniteFactor
import Canon.Lemmas.InfinityCat.NerveLift
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.CommaNerveCat
import Canon.Lemmas.SSet.HomSpaceNerveWeak
import Canon.Lemmas.SSet.NerveSmall
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Presentability needs local smallness: vector spaces over a large field

Let `Scalars` be the field of rational functions over `ℚ` in one variable for each type of the
first universe: its elements do not form a small set.  The vector spaces over it that are spanned
by a small set are the objects of a category with all small colimits, in which the spaces
`Scalars ^ n` form a small set of `ℵ₀`-compact objects that generates under filtered colimits.
The endomorphisms of `Scalars` are as many as its elements, so the mapping spaces of the nerve
are not small.  So the clause of local smallness in presentability follows from no other.

The statements are about the clauses of presentability and not about the predicates built from
them, so they apply to every variant of those predicates.

## Main results

* `exists_isColimitCocone`: all small diagrams have colimits.
* `exists_generators`: a small set of `ℵ₀`-compact objects generates.
* `not_exists_small_isWeakEquivalence_homSpace`: the mapping spaces are not small.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite
open scoped Cardinal

noncomputable section

namespace FoundationalLemmas.TensorPresentable.LargeVect

/-- The field of rational functions with a variable for each type of the first universe. -/
abbrev Scalars : Type 1 :=
  FractionRing (MvPolynomial Type ℚ)

/-- The scalars do not form a small set: the variables are different scalars. -/
theorem not_small_scalars : ¬ Small.{0} Scalars := fun _ =>
  not_small_type.{0, 0} (small_of_injective (f := fun X : Type =>
    algebraMap (MvPolynomial Type ℚ) Scalars (MvPolynomial.X X))
      ((IsFractionRing.injective (MvPolynomial Type ℚ) Scalars).comp MvPolynomial.X_injective))

/-- The spaces that are spanned by a small set. -/
def smallSpan : ObjectProperty (ModuleCat.{1} Scalars) := fun M =>
  ∃ s : Set M, Small.{0} s ∧ Submodule.span Scalars s = ⊤

/-- The category of the vector spaces that are spanned by a small set. -/
abbrev Vect : Type 2 :=
  smallSpan.FullSubcategory

/-- The linear map of a morphism. -/
abbrev lin {A B : Vect} (f : A ⟶ B) : A.obj →ₗ[Scalars] B.obj :=
  f.hom.hom

/-- The morphism of a linear map. -/
abbrev ofLin {A B : Vect} (f : A.obj →ₗ[Scalars] B.obj) : A ⟶ B :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

/-- Morphisms with one linear map are equal. -/
theorem lin_ext {A B : Vect} {f g : A ⟶ B} (h : lin f = lin g) : f = g :=
  ObjectProperty.hom_ext _ (ModuleCat.hom_ext h)

/-- The space of `n`-tuples of scalars. -/
def free (n : ℕ) : Vect :=
  ⟨ModuleCat.of Scalars (Fin n → Scalars), Set.range (Pi.basisFun Scalars (Fin n)),
    small_range _, (Pi.basisFun Scalars (Fin n)).span_eq⟩

/-- The standard basis of the space of tuples. -/
def freeBasis (n : ℕ) : Module.Basis (Fin n) Scalars (free n).obj :=
  Pi.basisFun Scalars (Fin n)

/-! ### Small diagrams and their colimits -/

section Colimit

variable {K : SSet.{2}} (p : K ⟶ nerve Vect)

/-- The space at a vertex. -/
abbrev V (k : K _⦋0⦌) : Type 1 :=
  (nerveEquiv (p.app (op ⦋0⦌) k)).obj

/-- The linear map along an edge. -/
abbrev push {k l : K _⦋0⦌} (e : Edge k l) : V p k →ₗ[Scalars] V p l :=
  lin (nerve.homEquiv (e.map p))

variable [Small.{0} (K _⦋0⦌)]

/-- The summands of the sum of the values, indexed by a small type. -/
abbrev Summand (i : Shrink.{0} (K _⦋0⦌)) : Type 1 :=
  V p ((equivShrink (K _⦋0⦌)).symm i)

/-- The direct sum of the values. -/
abbrev Sum : Type 1 :=
  DirectSum (Shrink.{0} (K _⦋0⦌)) (Summand p)

open scoped Classical in
/-- The inclusion of the value at a vertex in the sum. -/
def incl (k : K _⦋0⦌) : V p k →ₗ[Scalars] Sum p :=
  (DirectSum.lof Scalars _ (Summand p) (equivShrink (K _⦋0⦌) k)).comp
    (LinearEquiv.cast (R := Scalars) (M := V p)
      ((equivShrink (K _⦋0⦌)).symm_apply_apply k).symm).toLinearMap

open scoped Classical in
/-- The inclusion of a summand is the inclusion of the value at its vertex. -/
theorem exists_incl_eq (i : Shrink.{0} (K _⦋0⦌)) (y : Summand p i) :
    ∃ k x, incl p k x = DirectSum.lof Scalars _ (Summand p) i y := by
  refine ⟨_, y, ?_⟩
  have h : ∀ (j : Shrink.{0} (K _⦋0⦌)) (_ : i = j)
      (hv : (equivShrink (K _⦋0⦌)).symm i = (equivShrink (K _⦋0⦌)).symm j),
      DirectSum.lof Scalars _ (Summand p) j (LinearEquiv.cast (R := Scalars) (M := V p) hv y) =
        DirectSum.lof Scalars _ (Summand p) i y := by
    rintro _ rfl _
    rfl
  exact h _ ((equivShrink (K _⦋0⦌)).apply_symm_apply i).symm _

/-- The inclusions span the sum. -/
theorem span_iUnion_range_incl :
    Submodule.span Scalars (⋃ k, Set.range (incl p k)) = ⊤ := by
  classical
  refine eq_top_iff.2 fun z _ => ?_
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of i y =>
    obtain ⟨k, x, hx⟩ := exists_incl_eq p i y
    exact Submodule.subset_span (Set.mem_iUnion.2 ⟨k, x, hx⟩)
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)

/-- A family of linear maps out of the values as a map out of the sum. -/
theorem exists_sumMap {N : Type 1} [AddCommGroup N] [Module Scalars N]
    (φ : ∀ k, V p k →ₗ[Scalars] N) :
    ∃ Φ : Sum p →ₗ[Scalars] N, ∀ k x, Φ (incl p k x) = φ k x := by
  classical
  refine ⟨DirectSum.toModule Scalars _ N fun i => φ ((equivShrink _).symm i), fun k x => ?_⟩
  have h : ∀ (l : K _⦋0⦌) (hl : k = l),
      φ l (LinearEquiv.cast (R := Scalars) (M := V p) hl x) = φ k x := by
    rintro _ rfl
    rfl
  exact (DirectSum.toModule_lof Scalars _ _).trans (h _ _)

/-- The relations that identify a vector with its images along the edges. -/
def relations : Submodule Scalars (Sum p) :=
  Submodule.span Scalars {z | ∃ (k l : K _⦋0⦌) (e : Edge k l) (x : V p k),
    z = incl p k x - incl p l (push p e x)}

/-- The vertices of the diagram span the quotient by the relations with small sets. -/
theorem smallSpan_quotient : smallSpan (ModuleCat.of Scalars (Sum p ⧸ relations p)) := by
  classical
  choose s hs hspan using fun i : Shrink.{0} (K _⦋0⦌) =>
    (nerveEquiv (p.app (op ⦋0⦌) ((equivShrink (K _⦋0⦌)).symm i))).property
  have := hs
  refine ⟨⋃ i, (fun y => (relations p).mkQ (DirectSum.lof Scalars _ (Summand p) i y)) '' s i,
    small_iUnion _, eq_top_iff.2 fun z _ => ?_⟩
  obtain ⟨z, rfl⟩ := (relations p).mkQ_surjective z
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of i y =>
    refine Submodule.span_mono (Set.subset_iUnion _ i) ?_
    exact Submodule.apply_mem_span_image_of_mem_span
      ((relations p).mkQ.comp (DirectSum.lof Scalars _ (Summand p) i)) ((hspan i).ge trivial)
  | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)

/-- The colimit of a small diagram. -/
def colim : Vect :=
  ⟨ModuleCat.of Scalars (Sum p ⧸ relations p), smallSpan_quotient p⟩

/-- The legs of the colimit. -/
def leg (k : K _⦋0⦌) : nerveEquiv (p.app (op ⦋0⦌) k) ⟶ colim p :=
  ofLin (B := colim p) ((relations p).mkQ.comp (incl p k))

/-- The legs are compatible with the edges. -/
theorem comp_leg {k l : K _⦋0⦌} (e : Edge k l) :
    nerve.homEquiv (e.map p) ≫ leg p l = leg p k :=
  lin_ext (LinearMap.ext fun x => ((Submodule.Quotient.eq _).2
    (show incl p k x - incl p l (push p e x) ∈ relations p from
      Submodule.subset_span ⟨k, l, e, x, rfl⟩)).symm)

/-- A compatible family factors uniquely through the legs. -/
theorem existsUnique_desc (b : Vect) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app (op ⦋0⦌) k) ⟶ b)
    (hβ : ∀ {k l : K _⦋0⦌} (e : Edge k l), nerve.homEquiv (e.map p) ≫ β l = β k) :
    ∃! f : colim p ⟶ b, ∀ k, leg p k ≫ f = β k := by
  obtain ⟨Φ, hΦ⟩ := exists_sumMap p fun k => lin (β k)
  have hker : relations p ≤ LinearMap.ker Φ := Submodule.span_le.2 fun z => by
    rintro ⟨k, l, e, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, hΦ, sub_eq_zero]
    exact (LinearMap.congr_fun (congrArg lin (hβ e)) x).symm
  refine ⟨ofLin (A := colim p) ((relations p).liftQ Φ hker),
    fun k => lin_ext (LinearMap.ext fun x => hΦ k x), fun g hg => ?_⟩
  refine lin_ext (Submodule.linearMap_qext _ (LinearMap.ext_on (span_iUnion_range_incl p) ?_))
  intro z hz
  obtain ⟨k, x, rfl⟩ := Set.mem_iUnion.1 hz
  exact (LinearMap.congr_fun (congrArg lin (hg k)) x).trans (hΦ k x).symm

/-- **Small diagrams have colimits.** -/
theorem exists_isColimitCocone_of_small :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := by
  obtain ⟨H, h₀, h₁, hl⟩ := InfinityCat.exists_cocone_of_legs.{1, 2} p (colim p) (leg p)
    (comp_leg p)
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq H (nerveEquiv.symm (colim p)) h₀ h₁
  refine ⟨c, ?_⟩
  rw [isColimitCocone_nerve_iff_infinityCat.{1, 2}, hc, hx,
    InfinityCat.isColimitCocone_nerve_iff_of_legs.{1, 2} H h₀ h₁ hl]
  exact existsUnique_desc p

end Colimit

/-- Every small diagram in the nerve of the category has a colimit. -/
theorem exists_isColimitCocone (K : SSet.{2}) (hK : ∀ n, Small.{0} (K.obj n))
    (p : K ⟶ nerve Vect) : ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c :=
  have : Small.{0} (K _⦋0⦌) := hK _
  exists_isColimitCocone_of_small p

/-! ### Compactness of the spaces of tuples -/

section Compact

variable {K : SSet.{2}} (p : K ⟶ nerve Vect)
  (hK : ∀ (S : SSet.{2}) [S.Finite] (s : S ⟶ K),
    ∃ (v : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)

include hK in
/-- Finitely many edges have maps to one vertex that commute with them. -/
theorem exists_targets (s : Finset (Σ (k : K _⦋0⦌) (l : K _⦋0⦌), Edge k l)) :
    ∃ (v : K _⦋0⦌) (φ : ∀ k, V p k →ₗ[Scalars] V p v),
      ∀ t ∈ s, (φ t.2.1).comp (push p t.2.2) = φ t.1 ∧ ∃ e : Edge t.1 v, φ t.1 = push p e := by
  classical
  let R : K.Subcomplex := ⨆ t : s, Subcomplex.range (yonedaEquiv.symm t.1.2.2.edge)
  have : SSet.Finite (R : SSet.{2}) := (finite_iSup_iff _).2 fun _ => inferInstance
  obtain ⟨v, H, h₀, h₁⟩ := hK R R.ι
  let φ (k : K _⦋0⦌) : V p k →ₗ[Scalars] V p v :=
    if h : k ∈ R.obj (op ⦋0⦌) then push p (CommaNerveCat.toVertex H h₀ h₁ ⟨k, h⟩) else 0
  refine ⟨v, φ, ?_⟩
  rintro ⟨k, l, e⟩ ht
  have he : e.edge ∈ R.obj (op ⦋1⦌) :=
    le_iSup (fun t : s => Subcomplex.range (yonedaEquiv.symm t.1.2.2.edge)) ⟨_, ht⟩ _
      ⟨stdSimplex.objEquiv.symm (𝟙 _), yonedaEquiv_symm_app_id _⟩
  have hl : l ∈ R.obj (op ⦋0⦌) := by
    have h : K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge ∈ R.obj (op ⦋0⦌) := R.map _ he
    rwa [show K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge = l from e.tgt_eq] at h
  have hk : k ∈ R.obj (op ⦋0⦌) := by
    have h : K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge ∈ R.obj (op ⦋0⦌) := R.map _ he
    rwa [show K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge = k from e.src_eq] at h
  refine ⟨?_, CommaNerveCat.toVertex H h₀ h₁ ⟨k, hk⟩, dif_pos hk⟩
  simp only [φ, dif_pos hk, dif_pos hl]
  exact congrArg lin (CommaNerveCat.comp_toVertex.{1, 2} p H h₀ h₁
    (r := ⟨k, hk⟩) (r' := ⟨l, hl⟩)
    (Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)))

variable {a : Vect} (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app (op ⦋0⦌) k) ⟶ a)
  (hα : ∀ {k l : K _⦋0⦌} (e : Edge k l), nerve.homEquiv (e.map p) ≫ α l = α k)
  (hu : ∀ (b : Vect) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app (op ⦋0⦌) k) ⟶ b),
    (∀ {k l : K _⦋0⦌} (e : Edge k l), nerve.homEquiv (e.map p) ≫ β l = β k) →
      ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k)
  [Small.{0} (K _⦋0⦌)]

include hα hu in
/-- The values span the colimit. -/
theorem mem_iSup_range (z : a.obj) : z ∈ ⨆ k, LinearMap.range (lin (α k)) := by
  obtain ⟨f, hf, -⟩ := hu (colim p) (leg p) (comp_leg p)
  obtain ⟨g, hg, -⟩ := existsUnique_desc p a α hα
  have hfg : f ≫ g = 𝟙 a := (hu a α hα).unique
    (fun k => by rw [reassoc_of% (hf k), hg k]) fun k => Category.comp_id _
  obtain ⟨w, hw⟩ := (relations p).mkQ_surjective (lin f z)
  have hz : lin g ((relations p).mkQ w) = z :=
    (congrArg (lin g) hw).trans (LinearMap.congr_fun (congrArg lin hfg) z)
  rw [← hz]
  let Γ : Sum p →ₗ[Scalars] a.obj := (lin g).comp (relations p).mkQ
  change Γ w ∈ _
  have hmap : Submodule.map Γ (Submodule.span Scalars (⋃ k, Set.range (incl p k))) ≤
      ⨆ k, LinearMap.range (lin (α k)) := by
    rw [Submodule.map_span_le]
    intro w hw
    obtain ⟨k, x, rfl⟩ := Set.mem_iUnion.1 hw
    exact Submodule.mem_iSup_of_mem k
      ⟨x, (LinearMap.congr_fun (congrArg lin (hg k)) x).symm⟩
  exact hmap (Submodule.mem_map_of_mem ((span_iUnion_range_incl p).ge trivial))

include hK hα hu in
/-- A morphism from a space of tuples to the colimit factors through a value. -/
theorem exists_factor {n : ℕ} (f : free n ⟶ a) :
    ∃ (k : K _⦋0⦌) (g : free n ⟶ nerveEquiv (p.app (op ⦋0⦌) k)), g ≫ α k = f := by
  classical
  choose c hc hsum using fun j : Fin n => (Submodule.mem_iSup_iff_exists_finsupp _ _).1
    (mem_iSup_range p α hα hu (lin f (freeBasis n j)))
  choose y hy using hc
  let s : Finset (Σ (k : K _⦋0⦌) (l : K _⦋0⦌), Edge k l) :=
    Finset.univ.biUnion fun j => (c j).support.image fun k => ⟨k, k, Edge.id k⟩
  obtain ⟨v, φ, hφ⟩ := exists_targets p hK s
  have hcomm : ∀ j, ∀ k ∈ (c j).support, ∀ x, lin (α v) (φ k x) = lin (α k) x := by
    intro j k hk x
    obtain ⟨-, e, he⟩ := hφ ⟨k, k, Edge.id k⟩
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨k, hk, rfl⟩⟩)
    exact (congrArg (fun ψ => lin (α v) (ψ x)) he).trans
      (LinearMap.congr_fun (congrArg lin (hα e)) x)
  refine ⟨v, ofLin ((freeBasis n).constr Scalars fun j => ∑ k ∈ (c j).support, φ k (y j k)),
    lin_ext ((freeBasis n).ext fun j => ?_)⟩
  change lin (α v) ((freeBasis n).constr Scalars _ (freeBasis n j)) = _
  rw [Module.Basis.constr_basis, map_sum, ← hsum j]
  exact Finset.sum_congr rfl fun k hk => (hcomm j k hk _).trans (hy j k)

include hK hu in
/-- Two morphisms from a space of tuples to a value with one composite to the colimit become
equal along an edge. -/
theorem exists_edge_eq {n : ℕ} (k : K _⦋0⦌) (g g' : free n ⟶ nerveEquiv (p.app (op ⦋0⦌) k))
    (h : g ≫ α k = g' ≫ α k) :
    ∃ (l : K _⦋0⦌) (e : Edge k l),
      g ≫ nerve.homEquiv (e.map p) = g' ≫ nerve.homEquiv (e.map p) := by
  classical
  let d (j : Fin n) : V p k := lin g (freeBasis n j) - lin g' (freeBasis n j)
  obtain ⟨f, hf, -⟩ := hu (colim p) (leg p) (comp_leg p)
  have hd : ∀ j, incl p k (d j) ∈ relations p := fun j => by
    refine (Submodule.Quotient.mk_eq_zero _).1 ?_
    have h' : lin (α k) (d j) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun (congrArg lin h) (freeBasis n j)
    exact (LinearMap.congr_fun (congrArg lin (hf k)) (d j)).symm.trans
      ((congrArg (lin f) h').trans (map_zero _))
  choose T hT hdT using fun j => Submodule.mem_span_finite_of_mem_span (hd j)
  choose src tgt edge x hx using fun j (z : {z // z ∈ T j}) => hT j z.2
  let s : Finset (Σ (k : K _⦋0⦌) (l : K _⦋0⦌), Edge k l) :=
    insert ⟨k, k, Edge.id k⟩
      (Finset.univ.biUnion fun j => (T j).attach.image fun z => ⟨src j z, tgt j z, edge j z⟩)
  obtain ⟨v, φ, hφ⟩ := exists_targets p hK s
  obtain ⟨Φ, hΦ⟩ := exists_sumMap p φ
  obtain ⟨-, e, he⟩ := hφ ⟨k, k, Edge.id k⟩ (Finset.mem_insert_self _ _)
  refine ⟨v, e, lin_ext ((freeBasis n).ext fun j => ?_)⟩
  have hTj : Submodule.span Scalars (T j : Set (Sum p)) ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨hcomp, -⟩ := hφ ⟨src j ⟨z, hz⟩, tgt j ⟨z, hz⟩, edge j ⟨z, hz⟩⟩
      (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩⟩))
    have hz' : z = _ := hx j ⟨z, hz⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hz', map_sub, hΦ, hΦ, sub_eq_zero]
    exact (LinearMap.congr_fun hcomp _).symm
  have h0 : push p e (d j) = 0 := by
    have := (hΦ k (d j)).symm.trans (LinearMap.mem_ker.1 (hTj (hdT j)))
    rwa [he] at this
  exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans h0)

end Compact

/-- The spaces of tuples are `ℵ₀`-compact. -/
theorem isCardinalCompact_free (n : ℕ) :
    SSet.IsCardinalCompact.{0} ℵ₀ (X := nerve Vect) (nerveEquiv.symm (free n)) := by
  intro K hsmall p c hK hc
  have : Small.{0} (K _⦋0⦌) := hsmall _
  obtain ⟨a, α, ha, hα, hcomp⟩ := InfinityCat.exists_legs_of_cocone.{1, 2} (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  have hnull : ∀ (S : SSet.{2}) [S.Finite] (s : S ⟶ K),
      ∃ (v : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const v :=
    fun S _ s => hK.exists_homotopy_const le_rfl S s
  have hc' := (isColimitCocone_nerve_iff_infinityCat.{1, 2} c).1 hc
  rw [ha] at hc'
  have hu := (InfinityCat.isColimitCocone_nerve_iff_of_legs.{1, 2} (coconeCylinder c)
    (ι₀_coconeCylinder c) ((ι₁_coconeCylinder c).trans (congrArg const ha)) hα).1 hc'
  refine CommaNerveCat.isWeakEquivalence_fst.{1, 2} (free n) (coconeHomotopy c) ?_ hnull p ?_ α
    (fun k => ?_) (exists_factor p hnull α hcomp hu) (exists_edge_eq p hnull α hu)
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans ((ι₁_coconeCylinder c).trans (congrArg const ha))
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans (ι₀_coconeCylinder c)
  · rw [coconeHomotopy_eq_braiding_coconeCylinder]
    exact hα k

/-! ### Generation -/

section Generators

variable {I : Type} (M : Vect) (B : Module.Basis I Scalars M.obj)

/-- The finite parts of the index type of a basis. -/
abbrev Part (I : Type) : Type 2 :=
  ULift.{2} (Finset I)

/-- An element of a part, as a coordinate. -/
def coord {F G : Part I} (h : F ≤ G) (j : Fin F.down.card) : Fin G.down.card :=
  G.down.equivFin ⟨(F.down.equivFin.symm j).1, h (F.down.equivFin.symm j).2⟩

/-- The coordinate stands for the element. -/
theorem equivFin_symm_coord {F G : Part I} (h : F ≤ G) (j : Fin F.down.card) :
    (G.down.equivFin.symm (coord h j)).1 = (F.down.equivFin.symm j).1 :=
  congrArg Subtype.val (G.down.equivFin.symm_apply_apply _)

/-- The inclusion of one part in another, on tuples. -/
def incLin {F G : Part I} (h : F ≤ G) :
    (free F.down.card).obj →ₗ[Scalars] (free G.down.card).obj :=
  (freeBasis _).constr Scalars fun j => freeBasis _ (coord h j)

/-- An edge between parts is an inclusion. -/
theorem le_of_edge {k l : (nerve (Part I)) _⦋0⦌} (e : Edge k l) : nerveEquiv k ≤ nerveEquiv l :=
  leOfHom (x := nerveEquiv k) (y := nerveEquiv l) (nerve.homEquiv e)

/-- The map on tuples of an inclusion of parts. -/
def incMap {F G : Part I} (h : F ≤ G) : free F.down.card ⟶ free G.down.card :=
  ofLin (incLin h)

/-- The maps on tuples compose. -/
theorem incMap_comp {F G H : Part I} (h : F ≤ G) (h' : G ≤ H) (h'' : F ≤ H) :
    incMap h ≫ incMap h' = incMap h'' := lin_ext ((freeBasis _).ext fun j => by
  change incLin h' (incLin h (freeBasis _ j)) = incLin h'' (freeBasis _ j)
  simp only [incLin, Module.Basis.constr_basis]
  exact congrArg _ (H.down.equivFin.symm.injective (Subtype.ext
    (((equivFin_symm_coord _ _).trans (equivFin_symm_coord _ j)).trans
      (equivFin_symm_coord _ j).symm))))

/-- The map on tuples of the inclusion of a part in itself is the identity. -/
theorem incMap_self {F : Part I} (h : F ≤ F) : incMap h = 𝟙 (free F.down.card) :=
  lin_ext ((freeBasis _).ext fun j => by
    change incLin h (freeBasis _ j) = freeBasis _ j
    rw [incLin, Module.Basis.constr_basis]
    exact congrArg _ (F.down.equivFin.symm.injective
      (Subtype.ext (equivFin_symm_coord _ j))))

/-- The diagram of the spaces of tuples on the finite parts. -/
def parts (I : Type) : nerve (Part I) ⟶ nerve Vect :=
  InfinityCat.nerveLift (A := nerve (Part I)) (E := Vect)
    (fun k => free (nerveEquiv k).down.card) (fun e => incMap (le_of_edge e))
    (fun _ => incMap_self _) (fun _ => incMap_comp _ _ _)

/-- The diagram sends an inclusion to the inclusion on tuples. -/
theorem homEquiv_map_parts {k l : (nerve (Part I)) _⦋0⦌} (e : Edge k l) :
    nerve.homEquiv (e.map (parts I)) = incMap (le_of_edge e) :=
  InfinityCat.mk₁_injective ((InfinityCat.mk₁_homEquiv_map _ e).trans
    (InfinityCat.nerveLift_app_edge (A := nerve (Part I)) (E := Vect)
      (fun k => free (nerveEquiv k).down.card) (fun e => incMap (le_of_edge e)) _
      (fun _ => incMap_comp _ _ _) e))

include B in
/-- A space with a small basis is the colimit of the spaces of tuples on the finite parts. -/
theorem exists_isColimitCocone_parts :
    ∃ c : (coconeSpace (parts I)) _⦋0⦌,
      SSet.IsColimitCocone c ∧ coconeApex c = nerveEquiv.symm M := by
  classical
  let p : nerve (Part I) ⟶ nerve Vect := parts I
  let α : ∀ k : (nerve (Part I)) _⦋0⦌, nerveEquiv (p.app (op ⦋0⦌) k) ⟶ M := fun k =>
    ofLin (A := free (nerveEquiv k).down.card) ((freeBasis _).constr Scalars fun j =>
      B ((nerveEquiv k).down.equivFin.symm j).1)
  have hedge : ∀ {k l : (nerve (Part I)) _⦋0⦌} (e : Edge k l),
      nerve.homEquiv (e.map p) = incMap (le_of_edge e) :=
    fun e => homEquiv_map_parts e
  have hα : ∀ {k l : (nerve (Part I)) _⦋0⦌} (e : Edge k l),
      nerve.homEquiv (e.map p) ≫ α l = α k := fun {k l} e => by
    rw [hedge e]
    refine lin_ext ((freeBasis (nerveEquiv k).down.card).ext fun j => ?_)
    change (freeBasis (nerveEquiv l).down.card).constr Scalars _
        (incLin (le_of_edge e) (freeBasis (nerveEquiv k).down.card j)) =
      (freeBasis (nerveEquiv k).down.card).constr Scalars _
        (freeBasis (nerveEquiv k).down.card j)
    simp only [incLin, Module.Basis.constr_basis]
    exact congrArg B (equivFin_symm_coord _ j)
  obtain ⟨H, h₀, h₁, hl⟩ := InfinityCat.exists_cocone_of_legs.{1, 2} p M α hα
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq H (nerveEquiv.symm M) h₀ h₁
  refine ⟨c, ?_, hx⟩
  rw [isColimitCocone_nerve_iff_infinityCat.{1, 2}, hc, hx,
    InfinityCat.isColimitCocone_nerve_iff_of_legs.{1, 2} H h₀ h₁ hl]
  intro b β hβ
  let single (i : I) : (nerve (Part I)) _⦋0⦌ := nerveEquiv.symm (ULift.up {i})
  have hsingle : ∀ i, i ∈ (nerveEquiv (single i)).down := fun i =>
    (Finset.ext_iff.1 (congrArg ULift.down
      (nerveEquiv.apply_symm_apply (ULift.up.{2} ({i} : Finset I)))) i).2
        (Finset.mem_singleton_self i)
  let el (i : I) : Fin (nerveEquiv (single i)).down.card :=
    (nerveEquiv (single i)).down.equivFin ⟨i, hsingle i⟩
  refine ⟨ofLin (B.constr Scalars fun i =>
      lin (β (single i)) (freeBasis (nerveEquiv (single i)).down.card (el i))),
    fun k => ?_, fun g hg => ?_⟩
  · refine lin_ext ((freeBasis (nerveEquiv k).down.card).ext fun j => ?_)
    refine (congrArg (B.constr Scalars _)
      ((freeBasis (nerveEquiv k).down.card).constr_basis Scalars _ j)).trans ?_
    refine (B.constr_basis Scalars _ _).trans ?_
    have hle : nerveEquiv (single ((nerveEquiv k).down.equivFin.symm j).1) ≤ nerveEquiv k := by
      intro i hi
      have hi' : i ∈ ({((nerveEquiv k).down.equivFin.symm j).1} : Finset I) :=
        (Finset.ext_iff.1 (congrArg ULift.down (nerveEquiv.apply_symm_apply (ULift.up.{2}
          ({((nerveEquiv k).down.equivFin.symm j).1} : Finset I)))) i).1 hi
      exact Finset.mem_singleton.1 hi' ▸ ((nerveEquiv k).down.equivFin.symm j).2
    let e : Edge (single ((nerveEquiv k).down.equivFin.symm j).1) k :=
      nerve.homEquiv.symm (homOfLE hle)
    have h := hβ e
    rw [hedge e] at h
    refine (LinearMap.congr_fun (congrArg lin h)
      (freeBasis (nerveEquiv (single _)).down.card (el _))).symm.trans ?_
    refine (congrArg (lin (β k))
      ((freeBasis (nerveEquiv (single _)).down.card).constr_basis Scalars _ (el _))).trans ?_
    refine congrArg (fun j' => lin (β k) (freeBasis (nerveEquiv k).down.card j'))
      ((nerveEquiv k).down.equivFin.symm.injective (Subtype.ext ?_))
    exact (equivFin_symm_coord _ _).trans
      (congrArg Subtype.val (Equiv.symm_apply_apply _ _))
  · refine lin_ext (B.ext fun i => ?_)
    refine Eq.trans ?_ (B.constr_basis Scalars _ i).symm
    refine Eq.trans ?_ (LinearMap.congr_fun (congrArg lin (hg (single i)))
      (freeBasis (nerveEquiv (single i)).down.card (el i)))
    refine congrArg (lin g) (Eq.trans ?_
      ((freeBasis (nerveEquiv (single i)).down.card).constr_basis Scalars _ (el i)).symm)
    exact congrArg B
      (congrArg Subtype.val (Equiv.symm_apply_apply _ (⟨i, hsingle i⟩ :
        {x // x ∈ (nerveEquiv (single i)).down}))).symm

end Generators

/-- A space that a small set spans has a basis indexed by a small type. -/
theorem exists_basis (M : Vect) :
    ∃ (I : Type), Nonempty (Module.Basis I Scalars M.obj) := by
  obtain ⟨s, hs, hspan⟩ := M.property
  obtain ⟨b, hbs, hb, hli⟩ := exists_linearIndependent Scalars s
  have : Small.{0} b := small_subset hbs
  exact ⟨Shrink.{0} b, ⟨((Module.Basis.mk hli (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb, hspan])).reindex (equivShrink b))⟩⟩

/-- The finite parts are filtered. -/
theorem isCardinalFiltered_part (I : Type) :
    SSet.IsCardinalFiltered.{0} ℵ₀ (nerve (Part I)) := by
  classical
  refine (isCardinalFiltered_nerve_iff_bddAbove _).2 fun S hS => ?_
  have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
  have := Fintype.ofFinite S
  exact ⟨ULift.up (Finset.univ.biUnion fun F : S => F.1.down),
    fun F hF i hi => Finset.mem_biUnion.2 ⟨⟨F, hF⟩, Finset.mem_univ _, hi⟩⟩

/-- **A small set of compact objects generates.** -/
theorem exists_generators :
    ∃ S : Set ((nerve Vect) _⦋0⦌), Small.{0} S ∧
      (∀ s ∈ S, SSet.IsCardinalCompact.{0} ℵ₀ s) ∧
      ∀ x : (nerve Vect) _⦋0⦌, ∃ (K : SSet.{2}) (_ : ∀ n, Small.{0} (K.obj n))
        (p : K ⟶ nerve Vect) (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{0} ℵ₀ K ∧
          (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧ SSet.IsColimitCocone c ∧ coconeApex c = x := by
  refine ⟨Set.range fun n => nerveEquiv.symm (free n), small_range _, ?_, fun x => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact isCardinalCompact_free n
  obtain ⟨M, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨I, ⟨B⟩⟩ := exists_basis M
  obtain ⟨c, hc, hx⟩ := exists_isColimitCocone_parts M B
  exact ⟨_, fun n => small_nerve_obj _ n, parts I, c, isCardinalFiltered_part I,
    fun k => ⟨(nerveEquiv k).down.card, nerveEquiv.injective
      ((Equiv.apply_symm_apply _ _).trans rfl)⟩, hc, hx⟩

/-! ### The mapping spaces are large -/

/-- **The mapping spaces are not small**: the endomorphisms of the line are the scalars. -/
theorem not_exists_small_isWeakEquivalence_homSpace :
    ¬ ∀ a b : (nerve Vect) _⦋0⦌, ∃ (Y : SSet.{2}) (_ : ∀ n, Small.{0} (Y.obj n))
      (f : Y ⟶ SSet.homSpace (nerve Vect) a b), SSet.IsWeakEquivalence f := fun h => by
  obtain ⟨Y, hY, f, hf⟩ := h (nerveEquiv.symm (free 1)) (nerveEquiv.symm (free 1))
  have hs := (HigherCat.IsWeakEquivalence.bijective_mapπ₀
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat f).1 hf)).2
  have : Small.{0} (Y _⦋0⦌) := hY _
  have : Small.{0} (free 1 ⟶ free 1) := small_of_surjective
    (f := fun a : Y _⦋0⦌ => nerve.homEquiv (homSpaceEdge (f.app _ a))) fun m => by
      obtain ⟨b, hb⟩ := exists_homSpaceEdge_eq_edgeMk m
      obtain ⟨c, hc⟩ := hs (π₀.mk b)
      obtain ⟨a, rfl⟩ := π₀.mk_surjective c
      refine ⟨a, ?_⟩
      have h' := nerve_homEquiv_homSpaceEdge_eq_of_π₀ hc
      rw [hb, nerve.homEquiv_edgeMk] at h'
      exact h'
  refine not_small_scalars (small_of_surjective
    (f := fun m : free 1 ⟶ free 1 => (lin m (freeBasis 1 0) : Fin 1 → Scalars) 0) fun z => ?_)
  refine ⟨ofLin (z • LinearMap.id), ?_⟩
  change (z • Pi.basisFun Scalars (Fin 1) 0 : Fin 1 → Scalars) 0 = z
  simp

end FoundationalLemmas.TensorPresentable.LargeVect
