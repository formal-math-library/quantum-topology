import Canon.DerivedGeometry.AffineOpenCover
import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.Representable
import Canon.Lemmas.FurtherTheory.QuasiSmooth.ChartGlue
import Canon.Lemmas.FurtherTheory.QuasiSmooth.DiscretePush
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The classical scheme is the classical truncation

The connected components of the spaces of points of a prestack over discrete algebras form a
presheaf: an element over `S` is a point over a discrete algebra with a map of its ring to `S`,
up to moving the point along edges.  When affine opens cover the prestack and dg algebras model
animated algebras, the classical scheme glued from the charts is the Zariski sheaf of this
presheaf, and distinct points of one chart give distinct points of it.

## Main results

* `FurtherTheory.QuasiSmooth.exists_common_point`: when two elements are equal.
* `FurtherTheory.QuasiSmooth.nonempty_classicalSchemePoints_iso_truncation`: the comparison.
* `FurtherTheory.QuasiSmooth.mono_classicalMap`: a chart is a monomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat InfinityCat

namespace FurtherTheory.QuasiSmooth

open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

variable {k : Type u} [CommRing k] {Z : Prestack k}

variable (Z) in
/-- The ring of a point over a discrete algebra. -/
abbrev vertexRing (v : (classicalPoints Z.obj).left _⦋0⦌) : CommAlgCat.{u} k :=
  pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v)

/-- An element of the components moves along an edge. -/
def ComponentStep ⦃v w : (classicalPoints Z.obj).left _⦋0⦌⦄ ⦃S : CommAlgCat.{u} k⦄
    (a : vertexRing Z v ⟶ S) (b : vertexRing Z w ⟶ S) : Prop :=
  ∃ c : SSet.Edge (Z.classicalPointVertex v) (Z.classicalPointVertex w),
    pointMap (animatedAlgebras.piZero k) Z.proj c ≫ b = a

/-- Moving along an edge is natural in the algebra. -/
theorem ComponentStep.comp ⦃v w : (classicalPoints Z.obj).left _⦋0⦌⦄ ⦃S S' : CommAlgCat.{u} k⦄
    (g : S ⟶ S') (a : vertexRing Z v ⟶ S) (b : vertexRing Z w ⟶ S) (h : ComponentStep a b) :
    ComponentStep (a ≫ g) (b ≫ g) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, (Category.assoc _ _ _).symm⟩

variable (Z) in
/-- The components of the points over discrete algebras. -/
def componentPoints : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  gluedPoints (fun v : (classicalPoints Z.obj).left _⦋0⦌ => vertexRing Z v) ComponentStep
    ComponentStep.comp

/-- **Elements are equal exactly through one point over the algebra.** -/
theorem exists_common_point {S : CommAlgCat.{u} k}
    {p q : Σ v : (classicalPoints Z.obj).left _⦋0⦌, (vertexRing Z v ⟶ S)}
    (h : (Quot.mk _ p : (componentPoints Z).obj S) = Quot.mk _ q) :
    ∃ (u : (classicalPoints Z.obj).left _⦋0⦌) (j : vertexRing Z u ≅ S)
      (c : SSet.Edge (Z.classicalPointVertex p.1) (Z.classicalPointVertex u))
      (c' : SSet.Edge (Z.classicalPointVertex q.1) (Z.classicalPointVertex u)),
      pointMap (animatedAlgebras.piZero k) Z.proj c ≫ j.hom = p.2 ∧
        pointMap (animatedAlgebras.piZero k) Z.proj c' ≫ j.hom = q.2 := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel p q h =>
    obtain ⟨c₀, hc₀⟩ := h
    obtain ⟨u, j, c, hc⟩ := exists_push q.1 q.2
    obtain ⟨d, hd⟩ := exists_edge_pointMap_eq_comp c₀ c
    exact ⟨u, j, d, c, by rw [hd, Category.assoc, hc, hc₀], hc⟩
  | refl p =>
    obtain ⟨u, j, c, hc⟩ := exists_push p.1 p.2
    exact ⟨u, j, c, c, hc, hc⟩
  | symm p q _ ih =>
    obtain ⟨u, j, c, c', hc, hc'⟩ := ih
    exact ⟨u, j, c', c, hc', hc⟩
  | trans p q r _ _ ih ih' =>
    obtain ⟨u, j, c₁, c₂, h₁, h₂⟩ := ih
    obtain ⟨u', j', c₂', c₃, h₂', h₃⟩ := ih'
    obtain ⟨d, hd⟩ := exists_push_comparison c₂ c₂' (j.hom ≫ j'.inv) (by
      rw [← Category.assoc, h₂, ← h₂', Category.assoc, Iso.hom_inv_id, Category.comp_id])
    obtain ⟨e, he⟩ := exists_edge_pointMap_eq_comp c₁ d
    refine ⟨u', j', e, c₃, ?_, h₃⟩
    rw [he, hd, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, h₁]

variable [Algebra ℚ k]

/-- A chosen point over a discrete algebra for every point, as in `exists_toClassicalPoint`. -/
def discretised (x : Z.points _⦋0⦌) : (classicalPoints Z.obj).left _⦋0⦌ :=
  (exists_toClassicalPoint Z).choose x

/-- The edge from a point to the chosen point over a discrete algebra. -/
def discretisedEdge (x : Z.points _⦋0⦌) :
    SSet.Edge x (Z.classicalPointVertex (discretised x)) :=
  (exists_toClassicalPoint Z).choose_spec.choose x

omit [Algebra ℚ k] in
instance isIso_discretisedEdge (x : Z.points _⦋0⦌) :
    IsIso (pointMap (animatedAlgebras.piZero k) Z.proj (discretisedEdge x)) :=
  (exists_toClassicalPoint Z).choose_spec.choose_spec.1 x

omit [Algebra ℚ k] in
/-- The chosen points over discrete algebras are natural in edges. -/
theorem discretisedEdge_natural {x x' : Z.points _⦋0⦌} (c : SSet.Edge x x') :
    ∃ c' : SSet.Edge (Z.classicalPointVertex (discretised x))
        (Z.classicalPointVertex (discretised x')),
      pointMap (animatedAlgebras.piZero k) Z.proj c ≫
          pointMap (animatedAlgebras.piZero k) Z.proj (discretisedEdge x') =
        pointMap (animatedAlgebras.piZero k) Z.proj (discretisedEdge x) ≫
          pointMap (animatedAlgebras.piZero k) Z.proj c' :=
  (exists_toClassicalPoint Z).choose_spec.choose_spec.2 c

/-- The element given by a point of a chart. -/
def chartElement {S : CommAlgCat.{u} k} (y : AffineChart Z) (a : y.classicalAlgebra ⟶ S) :
    vertexRing Z (discretised y.1.1.1) ⟶ S :=
  inv (pointMap (animatedAlgebras.piZero k) Z.proj (discretisedEdge y.1.1.1)) ≫
    (chartRingIso y).hom ≫ a

/-- Related points of charts give related elements. -/
theorem componentStep_chartElement {y y' : AffineChart Z} {S : CommAlgCat.{u} k}
    {a : y.classicalAlgebra ⟶ S} {b : y'.classicalAlgebra ⟶ S} (h : ChartStep a b) :
    ComponentStep (chartElement y a) (chartElement y' b) := by
  obtain ⟨f, ⟨E, hE⟩, hab⟩ := h
  let ε : SSet.Edge y.1.1.1 y'.1.1.1 := SSet.Edge.mk E.edge.1.1
    (congrArg (fun w : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌ => w.1.1) E.src_eq)
    (congrArg (fun w : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌ => w.1.1) E.tgt_eq)
  have hsq : pointMap (animatedAlgebras.piZero k) Z.proj ε ≫ (chartRingIso y').hom =
      (chartRingIso y).hom ≫ (CommAlgCat.ofHom (zeroHomologyMap f) :
        y.classicalAlgebra ⟶ y'.classicalAlgebra) := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨c, rfl⟩ := y.piZeroEquiv.surjective x
    change y'.piZeroEquiv.symm
        ((pointMap (animatedAlgebras.piZero k) Z.proj ε).hom (y.piZeroEquiv c)) =
      zeroHomologyMap f (y.piZeroEquiv.symm (y.piZeroEquiv c))
    rw [AffineChart.pointMap_piZeroEquiv E hE ε rfl c, AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply]
  obtain ⟨c', hc'⟩ := discretisedEdge_natural ε
  refine ⟨c', ?_⟩
  rw [chartElement, chartElement, IsIso.eq_inv_comp, ← Category.assoc]
  refine (congrArg (· ≫ _) hc'.symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc _ _)).trans ?_)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) hsq)).trans
    ((Category.assoc _ _ _).trans (congrArg ((chartRingIso y).hom ≫ ·) hab))

variable (Z) in
/-- The map from the points in the charts to the components. -/
def chartPointsToComponents : unopUnop _ ⋙ chartPoints Z ⟶ unopUnop _ ⋙ componentPoints Z where
  app T := ↾(Quot.map (fun p => ⟨discretised p.1.1.1.1, chartElement p.1 p.2⟩)
    fun _ _ h => componentStep_chartElement h)
  naturality T T' g := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with
    | mk p =>
      refine congrArg (fun m => (Quot.mk _ ⟨discretised p.1.1.1.1, m⟩ :
        (componentPoints Z).obj T'.unop.unop)) ?_
      simp only [chartElement, Category.assoc]

/-- Equal elements of charts have a common point over the algebra. -/
theorem exists_edges_of_chartElement_eq {S : CommAlgCat.{u} k}
    {p q : Σ y : AffineChart Z, (y.classicalAlgebra ⟶ S)}
    (h : (Quot.mk _ ⟨discretised p.1.1.1.1, chartElement p.1 p.2⟩ : (componentPoints Z).obj S) =
      Quot.mk _ ⟨discretised q.1.1.1.1, chartElement q.1 q.2⟩) :
    ∃ (u : (classicalPoints Z.obj).left _⦋0⦌) (j : vertexRing Z u ≅ S)
      (e : SSet.Edge p.1.1.1.1 (Z.classicalPointVertex u))
      (e' : SSet.Edge q.1.1.1.1 (Z.classicalPointVertex u)),
      pointMap (animatedAlgebras.piZero k) Z.proj e ≫ j.hom = (chartRingIso p.1).hom ≫ p.2 ∧
        pointMap (animatedAlgebras.piZero k) Z.proj e' ≫ j.hom = (chartRingIso q.1).hom ≫ q.2 := by
  obtain ⟨u, j, c, c', hc, hc'⟩ := exists_common_point h
  obtain ⟨e, he⟩ := exists_edge_pointMap_eq_comp (discretisedEdge p.1.1.1.1) c
  obtain ⟨e', he'⟩ := exists_edge_pointMap_eq_comp (discretisedEdge q.1.1.1.1) c'
  exact ⟨u, j, e, e', by rw [he, Category.assoc, hc, chartElement, IsIso.hom_inv_id_assoc],
    by rw [he', Category.assoc, hc', chartElement, IsIso.hom_inv_id_assoc]⟩

/-- Distinct points of one chart give distinct elements. -/
theorem chartElement_injective (y : AffineChart Z) {S : CommAlgCat.{u} k}
    {a a' : y.classicalAlgebra ⟶ S}
    (h : (Quot.mk _ ⟨discretised y.1.1.1, chartElement y a⟩ : (componentPoints Z).obj S) =
      Quot.mk _ ⟨discretised y.1.1.1, chartElement y a'⟩) : a = a' := by
  obtain ⟨u, j, e, e', he, he'⟩ := exists_edges_of_chartElement_eq (p := ⟨y, a⟩) (q := ⟨y, a'⟩) h
  obtain ⟨P, hP, hy, hinit⟩ := y.2
  have hyP := (vertex_mem_fullSubcomplex_iff _).1 hy
  have := pointMap_eq_of_isStronglyInitial hyP (hP.mem_of_edge e hyP) hinit e e'
  rw [this] at he
  exact (cancel_epi (chartRingIso y).hom).1 (he.symm.trans he')

omit [Algebra ℚ k] in
/-- A commuting square of algebras gives one of spectra. -/
theorem comap_eq_of_comp {A B C D : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ D}
    {g' : D ⟶ C} (h : f ≫ g = f' ≫ g') (q : PrimeSpectrum C) :
    PrimeSpectrum.comap f.hom.toRingHom (PrimeSpectrum.comap g.hom.toRingHom q) =
      PrimeSpectrum.comap f'.hom.toRingHom (PrimeSpectrum.comap g'.hom.toRingHom q) :=
  congrArg (fun m : A ⟶ C => PrimeSpectrum.comap m.hom.toRingHom q) h

omit [Algebra ℚ k] in
/-- Points inverting an element map into its basic open. -/
theorem comap_comp_mem_of_isUnit {A S T U : CommAlgCat.{u} k} (j : A ⟶ S) (g : S ⟶ T) (h : T ⟶ U)
    {r : S} (hr : IsUnit (g.hom r)) {W : Set (PrimeSpectrum A)}
    (hsub : (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum S)) ⊆
      PrimeSpectrum.comap j.hom.toRingHom ⁻¹' W)
    (R : PrimeSpectrum U) : PrimeSpectrum.comap (j ≫ g ≫ h).hom.toRingHom R ∈ W :=
  hsub (show PrimeSpectrum.comap (g ≫ h).hom.toRingHom R ∈
    (PrimeSpectrum.basicOpen r : Set _) from fun hR =>
      R.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hR (hr.map h.hom)))

variable (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT in
/-- Two points of charts with one element agree near each prime. -/
theorem exists_glue_element {S : CommAlgCat.{u} k}
    (p q : Σ y : AffineChart Z, (y.classicalAlgebra ⟶ S))
    (h : (Quot.mk _ ⟨discretised p.1.1.1.1, chartElement p.1 p.2⟩ : (componentPoints Z).obj S) =
      Quot.mk _ ⟨discretised q.1.1.1.1, chartElement q.1 q.2⟩) (Q : Ideal S) [Q.IsPrime] :
    ∃ r ∉ Q, ∀ (T : CommAlgCat.{u} k) (g : S ⟶ T), IsUnit (g.hom r) →
      (Quot.mk _ ⟨p.1, p.2 ≫ g⟩ : (chartPoints Z).obj T) = Quot.mk _ ⟨q.1, q.2 ≫ g⟩ := by
  obtain ⟨u, j, e, e', he, he'⟩ := exists_edges_of_chartElement_eq h
  let K : CommAlgCat.{u} k := CommAlgCat.of k Q.ResidueField
  let ρ : S ⟶ K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S Q.ResidueField)
  obtain ⟨x, i, c, hc⟩ := exists_push u (j.hom ≫ ρ)
  obtain ⟨d, hd⟩ := exists_edge_pointMap_eq_comp e c
  obtain ⟨d', hd'⟩ := exists_edge_pointMap_eq_comp e' c
  have key : pointMap (animatedAlgebras.piZero k) Z.proj c = j.hom ≫ ρ ≫ i.inv := by
    rw [← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [key, ← Category.assoc, he, Category.assoc] at hd
  rw [key, ← Category.assoc, he', Category.assoc] at hd'
  obtain ⟨r, hr, hmove⟩ := exists_common_chart_near hT p q
    (MulEquiv.isField (Field.toIsField Q.ResidueField)
      (CommAlgCat.algEquivOfIso i).toRingEquiv.toMulEquiv) (ρ ≫ i.inv) d d' hd hd' Q
    fun z hz hmem => by
      have h₁ := hz.map i.hom.hom
      have h₂ : i.hom.hom (i.inv.hom (ρ.hom z)) = ρ.hom z :=
        congrArg (fun m : K ⟶ K => m.hom (ρ.hom z)) i.inv_hom_id
      exact (h₂ ▸ h₁ : IsUnit (algebraMap S Q.ResidueField z)).ne_zero
        (Q.algebraMap_residueField_eq_zero.2 hmem)
  refine ⟨r, hr, fun T g hu => ?_⟩
  obtain ⟨w, a, b, ha, hb⟩ := hmove T g hu
  let ψ := (chartPointsToComponents Z).app (op (op T))
  have hg : ψ (Quot.mk _ ⟨p.1, p.2 ≫ g⟩) = ψ (Quot.mk _ ⟨q.1, q.2 ≫ g⟩) := by
    refine Eq.trans ?_ ((congrArg ((componentPoints Z).map g) h).trans ?_)
    · exact congrArg (fun m => (Quot.mk _ ⟨discretised p.1.1.1.1, m⟩ : (componentPoints Z).obj T))
        (by simp only [chartElement, Category.assoc])
    · exact congrArg (fun m => (Quot.mk _ ⟨discretised q.1.1.1.1, m⟩ : (componentPoints Z).obj T))
        (by simp only [chartElement, Category.assoc])
  have hab := ((congrArg ψ ha).symm.trans hg).trans (congrArg ψ hb)
  exact ha.trans ((congrArg (fun m => (Quot.mk _ ⟨w, m⟩ : (chartPoints Z).obj T))
    (chartElement_injective w hab)).trans hb.symm)

include hT in
/-- The comparison is locally injective. -/
theorem isLocallyInjective_chartPointsToComponents :
    Presheaf.IsLocallyInjective (zariskiTopology k) (chartPointsToComponents Z) where
  equalizerSieve_mem {T} x y h := by
    induction x using Quot.ind with
    | mk p => induction y using Quot.ind with
      | mk q =>
        refine not_not.1 fun hne => ?_
        obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
        have := hQ.isPrime
        obtain ⟨r, hr, hglue⟩ := exists_glue_element hT p q h Q
        exact hr (hle (Ideal.subset_span fun S g hg => hglue S g hg))

variable (hcover : HasAffineOpenCover Z)

/-- A point of a chart with an edge to a point over an algebra gives the element of that point. -/
theorem chartElement_eq_of_edge {T : CommAlgCat.{u} k} (y : AffineChart Z)
    (v u : (classicalPoints Z.obj).left _⦋0⦌) (jT : vertexRing Z u ≅ T)
    (b : vertexRing Z v ⟶ T) (d : SSet.Edge y.1.1.1 (Z.classicalPointVertex u))
    (c : SSet.Edge (Z.classicalPointVertex v) (Z.classicalPointVertex u))
    (hc : pointMap (animatedAlgebras.piZero k) Z.proj c ≫ jT.hom = b) :
    (Quot.mk _ ⟨discretised y.1.1.1, chartElement y ((chartRingIso y).inv ≫
      pointMap (animatedAlgebras.piZero k) Z.proj d ≫ jT.hom)⟩ : (componentPoints Z).obj T) =
      Quot.mk _ ⟨v, b⟩ := by
  obtain ⟨c', hc'⟩ := discretisedEdge_natural d
  obtain ⟨c₁, hc₁⟩ := exists_edge_pointMap_eq_comp c
    (discretisedEdge (Z.classicalPointVertex u))
  let m : vertexRing Z (discretised (Z.classicalPointVertex u)) ⟶ T :=
    inv (pointMap (animatedAlgebras.piZero k) Z.proj
      (discretisedEdge (Z.classicalPointVertex u))) ≫ jT.hom
  have h₁ : ComponentStep (chartElement y ((chartRingIso y).inv ≫
      pointMap (animatedAlgebras.piZero k) Z.proj d ≫ jT.hom)) m := by
    refine ⟨c', ?_⟩
    rw [chartElement, Iso.hom_inv_id_assoc, IsIso.eq_inv_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) hc'.symm).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc _ _))
  have h₂ : ComponentStep b m :=
    ⟨c₁, (congrArg (· ≫ m) hc₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc _ _)).trans hc))⟩
  exact (Quot.sound (r := fun p q : Σ v : (classicalPoints Z.obj).left _⦋0⦌,
      (vertexRing Z v ⟶ T) => ComponentStep p.2 q.2) (a := ⟨_, _⟩) (b := ⟨_, m⟩) h₁).trans
    (Quot.sound (r := fun p q : Σ v : (classicalPoints Z.obj).left _⦋0⦌,
      (vertexRing Z v ⟶ T) => ComponentStep p.2 q.2) (a := ⟨v, b⟩) (b := ⟨_, m⟩) h₂).symm

omit [Algebra ℚ k] in
include hT hcover in
/-- A point over an algebra lies in the open of a chart near each prime. -/
theorem exists_open_near {S : CommAlgCat.{u} k} (w : (classicalPoints Z.obj).left _⦋0⦌)
    (j : vertexRing Z w ≅ S) (Q : Ideal S) [Q.IsPrime] :
    ∃ (y : AffineChart Z) (r : S), r ∉ Q ∧ ∀ (T : CommAlgCat.{u} k) (g : S ⟶ T),
      IsUnit (g.hom r) → ∃ (u : (classicalPoints Z.obj).left _⦋0⦌) (jT : vertexRing Z u ≅ T)
        (cu : SSet.Edge (Z.classicalPointVertex w) (Z.classicalPointVertex u)),
        pointMap (animatedAlgebras.piZero k) Z.proj cu ≫ jT.hom = j.hom ≫ g ∧
          Nonempty (SSet.Edge y.1.1.1 (Z.classicalPointVertex u)) := by
  let K : CommAlgCat.{u} k := CommAlgCat.of k Q.ResidueField
  let ρ : S ⟶ K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S Q.ResidueField)
  obtain ⟨x, i, cx, hcx⟩ := exists_push w (j.hom ≫ ρ)
  obtain ⟨y₀, hy₀, ⟨e⟩⟩ := hcover (Z.classicalPointVertex x)
    (MulEquiv.isField (Field.toIsField Q.ResidueField)
      (CommAlgCat.algEquivOfIso i).toRingEquiv.toMulEquiv)
  obtain ⟨y, -, e₂, -⟩ := exists_chart_of_isAffineOpenPoint hT hy₀
  obtain ⟨e₃, -⟩ := exists_edge_pointMap_eq_comp e₂ e
  obtain ⟨P, hP, hy, hinit⟩ := y.2
  have hyP := (vertex_mem_fullSubcomplex_iff _).1 hy
  obtain ⟨W, hW⟩ := hP (Z.classicalPointVertex w)
  obtain ⟨Q₀⟩ : Nonempty (PrimeSpectrum K) := inferInstance
  have hQW : PrimeSpectrum.comap j.hom.hom.toRingHom ⟨Q, ‹_›⟩ ∈ W := by
    have hmem := (hW _ cx).1 (hP.mem_of_edge e₃ hyP)
      ⟨PrimeSpectrum.comap i.hom.hom.toRingHom Q₀, rfl⟩
    have h₀ : PrimeSpectrum.comap ρ.hom.toRingHom Q₀ = ⟨Q, ‹_›⟩ := by
      refine PrimeSpectrum.ext (Ideal.ext fun z => ?_)
      have : Q₀.asIdeal = ⊥ := (Ideal.eq_bot_or_top Q₀.asIdeal).resolve_right Q₀.isPrime.ne_top
      change algebraMap S Q.ResidueField z ∈ Q₀.asIdeal ↔ z ∈ Q
      rw [this]
      exact Q.algebraMap_residueField_eq_zero
    have hpt : PrimeSpectrum.comap j.hom.hom.toRingHom ⟨Q, ‹_›⟩ =
        PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) Z.proj cx).hom.toRingHom
          (PrimeSpectrum.comap i.hom.hom.toRingHom Q₀) :=
      (congrArg (PrimeSpectrum.comap j.hom.hom.toRingHom) h₀.symm).trans
        (comap_eq_of_comp hcx.symm Q₀)
    exact hpt ▸ hmem
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (u := PrimeSpectrum.comap j.hom.hom.toRingHom ⁻¹' (W : Set _)) hQW
      (W.2.preimage (by fun_prop))
  refine ⟨y, r, hr, fun T g hg => ?_⟩
  obtain ⟨u, jT, cu, hcu⟩ := exists_push w (j.hom ≫ g)
  have huP : Z.classicalPointVertex u ∈ P := (hW _ cu).2 <| by
    have hrange : pointMap (animatedAlgebras.piZero k) Z.proj cu = j.hom ≫ g ≫ jT.inv := by
      rw [← Category.assoc, ← hcu, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rintro _ ⟨R, rfl⟩
    rw [hrange]
    exact comap_comp_mem_of_isUnit j.hom g jT.inv hg hsub R
  exact ⟨u, jT, cu, hcu, (hinit.nonempty_edge
    ⟨Z.classicalPointVertex u, (vertex_mem_fullSubcomplex_iff _).2 huP⟩).map
      fun d => d.map (InfinityCat.fullSubcomplex Z.points P).ι⟩

include hT hcover in
/-- Near each prime every element comes from a chart. -/
theorem exists_chart_near {S : CommAlgCat.{u} k}
    (p : Σ v : (classicalPoints Z.obj).left _⦋0⦌, (vertexRing Z v ⟶ S)) (Q : Ideal S) [Q.IsPrime] :
    ∃ r ∉ Q, ∀ (T : CommAlgCat.{u} k) (g : S ⟶ T), IsUnit (g.hom r) →
      ∃ (y : AffineChart Z) (a : y.classicalAlgebra ⟶ T),
        (Quot.mk _ ⟨discretised y.1.1.1, chartElement y a⟩ : (componentPoints Z).obj T) =
          Quot.mk _ ⟨p.1, p.2 ≫ g⟩ := by
  obtain ⟨w, j, cw, hcw⟩ := exists_push p.1 p.2
  obtain ⟨y, r, hr, hnear⟩ := exists_open_near hT hcover w j Q
  refine ⟨r, hr, fun T g hg => ?_⟩
  obtain ⟨u, jT, cu, hcu, ⟨d⟩⟩ := hnear T g hg
  obtain ⟨cp, hcp⟩ := exists_edge_pointMap_eq_comp cw cu
  exact ⟨y, _, chartElement_eq_of_edge y p.1 u jT (p.2 ≫ g) d cp (by
    rw [hcp, Category.assoc, hcu, ← Category.assoc, hcw])⟩

include hT hcover in
/-- The comparison is locally surjective. -/
theorem isLocallySurjective_chartPointsToComponents :
    Presheaf.IsLocallySurjective (zariskiTopology k) (chartPointsToComponents Z) where
  imageSieve_mem {T} x := by
    induction x using Quot.ind with
    | mk p =>
      refine not_not.1 fun hne => ?_
      obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
      have := hQ.isPrime
      obtain ⟨r, hr, hchart⟩ := exists_chart_near hT hcover p Q
      refine hr (hle (Ideal.subset_span fun S g hg => ?_))
      obtain ⟨y, a, hya⟩ := hchart S g hg
      exact ⟨Quot.mk _ ⟨y, a⟩, hya⟩

include hT in
/-- **The classical scheme is the classical truncation**: the Zariski sheaf of the components of
the points over discrete algebras. -/
theorem nonempty_classicalSchemePoints_iso_truncation (hstack : IsDerivedStack Z.obj)
    (hcover : HasAffineOpenCover Z) :
    Nonempty (classicalSchemePoints Z hstack hcover ≅
      sheafify (zariskiTopology k) (unopUnop _ ⋙ componentPoints Z)) := by
  let J := zariskiTopology k
  have := isLocallyInjective_chartPointsToComponents (Z := Z) hT
  have := isLocallySurjective_chartPointsToComponents (Z := Z) hT hcover
  have : IsIso ((presheafToSheaf J (Type (u + 1))).map (chartPointsToComponents Z)) :=
    (J.W_iff _).1 (J.W_of_isLocallyBijective _)
  exact ⟨@asIso _ _ _ _ (sheafifyMap J (chartPointsToComponents Z))
    (Functor.map_isIso (sheafToPresheaf J (Type (u + 1)))
      ((presheafToSheaf J (Type (u + 1))).map (chartPointsToComponents Z)))⟩

/-- **A chart is a monomorphism**: distinct points of one chart stay distinct in the classical
scheme. -/
theorem mono_classicalMap (hstack : IsDerivedStack Z.obj) (hcover : HasAffineOpenCover Z)
    (y : AffineChart Z) : Mono (y.classicalMap hstack hcover) := by
  let J := zariskiTopology k
  let P := (unopUnop _ ⋙ chartPoints Z : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1))
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ (y.classicalMap hstack hcover) fun T => ?_
  rw [mono_iff_injective]
  rintro ⟨a⟩ ⟨a'⟩ h
  refine ULift.ext _ _ (Quiver.Hom.unop_inj ?_)
  have hη : uliftYonedaEquiv.{u + 1}.symm
      (Quot.mk _ ⟨y, 𝟙 y.classicalAlgebra⟩ : P.obj (op (op y.classicalAlgebra))) ≫
        toSheafify J P = y.classicalMap hstack hcover := uliftYonedaEquiv_symm_comp _ _
  rw [← hη] at h
  have hsieve := Presheaf.equalizerSieve_mem J (toSheafify J P)
    (Quot.mk _ ⟨y, 𝟙 _ ≫ a.unop⟩ : P.obj T) (Quot.mk _ ⟨y, 𝟙 _ ≫ a'.unop⟩) h
  refine hom_ext_of_span_eq_top (top_le_iff.1 (hsieve.ge.trans (Ideal.span_mono fun r hr S g hg => ?_)))
  have heq := congrArg ((chartPointsToComponents Z).app (op (op S))) (hr S g hg)
  exact chartElement_injective y ((congrArg (fun m => (Quot.mk _ ⟨discretised y.1.1.1,
    chartElement y (m ≫ g)⟩ : (componentPoints Z).obj S)) (Category.id_comp a.unop).symm).trans
      (heq.trans (congrArg (fun m => (Quot.mk _ ⟨discretised y.1.1.1,
        chartElement y (m ≫ g)⟩ : (componentPoints Z).obj S)) (Category.id_comp a'.unop))))

end

end FurtherTheory.QuasiSmooth
