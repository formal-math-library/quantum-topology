import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredLocus
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.FamilySections
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.SSet.DiscreteOfNullSpheres
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The points of a prestack classified by a family

Let a map send a category of objects over algebras, cofibred in groupoids, to a left fibration
over animated algebras, a weak equivalence onto the fibres over ordinary algebras.  Then its
values are, up to edges, all points over ordinary algebras, and two values are joined by an edge
only when their objects are joined by a map.  So membership in the part covered by a value is a
condition on objects, and objects that lift to the chart after an étale covering give points that
do.

## Main results

* `LanglandsSpectral.exists_familyPoint_edges`, `LanglandsSpectral.exists_hom_of_familyPoint_edge`:
  the points.
* `LanglandsSpectral.familyPoint_mem_coveredLocus_iff`: the criterion on objects.
* `LanglandsSpectral.exists_etaleCovering_edge`: the lifts.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry.DeRhamLine.LinePoint (fibreFamily)

noncomputable section

namespace LanglandsSpectral

open DerivedGeometry

/-- A map over a field sees the kernel of a map to a field. -/
private theorem exists_comap_eq_of_field {k : Type u} [CommRing k] {A K K₁ K' : CommAlgCat.{u} k}
    (hK : IsField K) (hK' : IsField K') (φ : A ⟶ K) (i : K₁ ⟶ K) [IsIso i] (m : A ⟶ K₁)
    (m₁ : K₁ ⟶ K') (mm : A ⟶ K') (hm : m ≫ i = φ) (hmm : m ≫ m₁ = mm) (q : PrimeSpectrum A)
    (hq : RingHom.ker φ.hom = q.asIdeal) :
    q ∈ Set.range (PrimeSpectrum.comap mm.hom.toRingHom) := by
  let := hK.toField
  let := hK'.toField
  subst hm hmm
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)⟩
  rw [← hq]
  have hi : Function.Injective i.hom := (ConcreteCategory.bijective_of_isIso i).1
  have hj : Function.Injective ((inv i ≫ m₁).hom : K → K') :=
    RingHom.injective (inv i ≫ m₁).hom.toRingHom
  have e : (inv i ≫ m₁).hom ((m ≫ i).hom a) = (m ≫ m₁).hom a :=
    congrArg (fun F : A ⟶ K' ↦ F.hom a)
      (show (m ≫ i) ≫ inv i ≫ m₁ = m ≫ m₁ by simp)
  change (m ≫ m₁).hom a ∈ (⊥ : Ideal K') ↔ _
  rw [Ideal.mem_bot, RingHom.mem_ker, ← e]
  exact ⟨fun h ↦ hj (h.trans (map_zero _).symm), fun h ↦ by
    rw [show (m ≫ i).hom a = 0 from h, map_zero]⟩

/-- A prime seen along the map of a map is seen along the map on `π₀`. -/
private theorem mem_range_pointMap {k : Type u} [CommRing k] {A A' R R' : CommAlgCat.{u} k}
    (α : A ≅ R) (β : A' ≅ R') (g : A ⟶ A') (φ : R ⟶ R') (h : α.inv ≫ g ≫ β.hom = φ)
    (P : PrimeSpectrum A) (q : PrimeSpectrum R')
    (hq : PrimeSpectrum.comap φ.hom.toRingHom q = PrimeSpectrum.comap α.inv.hom.toRingHom P) :
    P ∈ Set.range (PrimeSpectrum.comap g.hom.toRingHom) := by
  refine ⟨PrimeSpectrum.comap β.hom.hom.toRingHom q, ?_⟩
  have e : g ≫ β.hom = α.hom ≫ φ := by rw [← h, Iso.hom_inv_id_assoc]
  have e' := congrArg (fun F : A ⟶ R' ↦ PrimeSpectrum.comap F.hom.toRingHom q) e
  refine e'.trans ?_
  change PrimeSpectrum.comap α.hom.hom.toRingHom (PrimeSpectrum.comap φ.hom.toRingHom q) = P
  rw [hq]
  exact congrArg (fun F : A ⟶ A ↦ PrimeSpectrum.comap F.hom.toRingHom P) α.hom_inv_id

/-- A constant map on an edge is degenerate. -/
private theorem const_app_edge {X Y : SSet.{u + 1}} (y : Y _⦋0⦌) (s : X _⦋1⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋1⦌) s = (Edge.id y).edge :=
  congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ ↦ Y.map g.op y) (Subsingleton.elim _ _)

/-- The map of discrete algebras of a faithfully flat étale map is an étale covering. -/
private theorem discreteEdge_mem_etaleCoverings {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k}
    {φ : R ⟶ S} (het : φ.hom.toRingHom.Etale) (hff : φ.hom.toRingHom.FaithfullyFlat) :
    (discreteEdge φ).edge ∈ etaleCoverings k :=
  have hflat : animatedAlgebras.IsFlat (discreteEdge φ).edge :=
    ⟨(DiscreteValues.ringHom_discreteEdge_iff φ RingHom.Flat.respectsIso).2 hff.flat,
      DiscreteValues.isSemilinearBaseChange_discreteEdge φ⟩
  ⟨⟨hflat, (DiscreteValues.ringHom_discreteEdge_iff φ RingHom.Etale.respectsIso).2 het⟩,
    hflat, (DiscreteValues.ringHom_discreteEdge_iff φ RingHom.FaithfullyFlat.respectsIso).2 hff⟩

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
  {W : Over (animatedAlgebras k : SSet.{u + 1})}
  (f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W)

/-- The edge of a transport of algebras is degenerate. -/
private theorem discreteEdge_eqToHom {S T : CommAlgCat.{u} k} (h : S = T) :
    (discreteEdge (eqToHom h)).edge = (Edge.id (discreteVertex T)).edge := by
  subst h
  exact (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
    (congrArg Edge.edge (nerve.edgeMk_id S))).trans
      (congrArg Edge.edge (Edge.map_id _ (animatedAlgebras.ofAlgebraFunctor k)))

/-- The point of an object. -/
def familyPoint (c : C) : DiscretePoint W.hom where
  pt := f.left.app _ (nerveEquiv.symm c)
  R := r.obj c
  over := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋0⦌)) _).trans ?_
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The edge of a map. -/
def familyEdge {c c' : C} (m : c ⟶ c') : Edge (familyPoint f c).pt (familyPoint f c').pt :=
  (nerve.edgeMk m).map f.left

/-- The edge of a map lies over the map of algebras. -/
theorem familyEdge_over {c c' : C} (m : c ⟶ c') :
    W.hom.app _ (familyEdge f m).edge = (discreteEdge (r.map m)).edge := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋1⦌)) _).trans ?_
  exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl (by
      change r.map m = 𝟙 _ ≫ r.map m ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))

/-- The map of algebras of the edge of a map. -/
theorem hom_familyEdge {c c' : C} (m : c ⟶ c') :
    DiscretePoint.hom (familyEdge f m) = r.map m :=
  DiscretePoint.hom_eq_of_edge (familyEdge_over f m)

/-- The family is a weak equivalence onto the fibres over ordinary algebras. -/
abbrev IsFamilyEquivalence : Prop :=
  ∀ R : CommAlgCat.{u} k, ∀ h, HigherCat.IsWeakEquivalence
    (fibreFamily R r (Functor.Fiber.fiberInclusion (p := r) (S := R)) f h)

variable {f}

/-- The inclusion of a fibre category lies over its algebra. -/
private theorem nerveMap_fiberInclusion (R : CommAlgCat.{u} k) :
    nerveMap (Functor.Fiber.fiberInclusion (p := r) (S := R) ⋙ r) ≫
        animatedAlgebras.ofAlgebraFunctor k =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)) := by
  rw [Functor.Fiber.fiberInclusion_comp_eq_const]
  refine Eq.trans (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) ?_) (SSet.const_comp _ _)
  ext n s
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp; rfl

/-- The first component of the value of the family at an object of a fibre category. -/
private theorem fst_fibreFamily {R : CommAlgCat.{u} k} (h : nerveMap
      (Functor.Fiber.fiberInclusion (p := r) (S := R) ⋙ r) ≫ animatedAlgebras.ofAlgebraFunctor k =
        SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
    (a : r.Fiber R) :
    (pullback.fst W.hom _).app (op ⦋0⦌)
      ((fibreFamily R r (Functor.Fiber.fiberInclusion (p := r) (S := R)) f h).app _
        (nerveEquiv.symm a)) = (familyPoint f a.1).pt := by
  have key : fibreFamily R r (Functor.Fiber.fiberInclusion (p := r) (S := R)) f h ≫
      pullback.fst W.hom _ = nerveMap Functor.Fiber.fiberInclusion ≫ f.left :=
    pullback.lift_fst _ _ _
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋0⦌))
    (nerveEquiv.symm a)).trans ?_
  exact congrArg (f.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

variable (hW : leftFibrations W.hom) (hf : IsFamilyEquivalence f)
include hW hf

/-- **Every point over an ordinary algebra is the point of an object**, up to edges over the
identity. -/
theorem exists_familyPoint_edges (z : DiscretePoint W.hom) :
    ∃ c : C, r.obj c = z.R ∧ Nonempty (Edge (familyPoint f c).pt z.pt) ∧
      ∃ e : Edge z.pt (familyPoint f c).pt,
        W.hom.app _ e.edge = (Edge.id (discreteVertex z.R)).edge := by
  let b := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm z.R)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  let z₀ : (pullback W.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const z.pt) (𝟙 _) (by
      rw [SSet.const_comp, Category.id_comp]
      exact congrArg SSet.const z.over))
  have hz₀ : (pullback.fst W.hom _).app (op ⦋0⦌) z₀ = z.pt := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
    exact SSet.yonedaEquiv_const _
  obtain ⟨q, hq⟩ := (hf z.R (nerveMap_fiberInclusion z.R)).bijective_mapπ₀.2 (SSet.π₀.mk z₀)
  obtain ⟨n, rfl⟩ := SSet.π₀.mk_surjective q
  rw [SSet.mapπ₀_mk] at hq
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective n
  obtain ⟨e⟩ := SSet.exists_edge_of_π₀_eq hq
  obtain ⟨e'⟩ := SSet.exists_edge_of_π₀_eq hq.symm
  refine ⟨a.1, a.2,
    ⟨(e.map (pullback.fst _ _)).ofEq (fst_fibreFamily (nerveMap_fiberInclusion z.R) a) hz₀⟩,
    (e'.map (pullback.fst _ _)).ofEq hz₀ (fst_fibreFamily (nerveMap_fiberInclusion z.R) a), ?_⟩
  have key : pullback.fst W.hom (SSet.const (X := Δ[0]) b) ≫ W.hom = SSet.const b :=
    pullback.condition.trans (SSet.comp_const _ _)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋1⦌)) e'.edge).trans
    (const_app_edge b _)

variable (hlift : ∀ (c : C) {R : CommAlgCat.{u} k} (φ : r.obj c ⟶ R),
    ∃ (c' : C) (m : c ⟶ c') (h : r.obj c' = R), r.map m ≫ eqToHom h = φ)
  (hiso : ∀ {c c' : C} (m : c ⟶ c'), IsIso (r.map m) → IsIso m)
include hlift hiso

/-- **An edge between points of objects comes with a map of the objects** over its map. -/
theorem exists_hom_of_familyPoint_edge {c c' : C}
    (e : Edge (familyPoint f c).pt (familyPoint f c').pt) :
    ∃ m : c ⟶ c', r.map m = DiscretePoint.hom e := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨c₁, m, h₁, hm⟩ := hlift c (DiscretePoint.hom e)
  let R := r.obj c'
  let b := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  obtain ⟨w, hw, -⟩ := DiscretePoint.exists_factor hW (familyEdge f m) e (φ := eqToHom h₁)
    (by rw [hom_familyEdge]; exact hm)
  have hconst : W.hom.app _ w.edge = (animatedAlgebras k).σ 0 b := by
    exact hw.trans (discreteEdge_eqToHom h₁)
  let l : Δ[1] ⟶ pullback W.hom (SSet.const (X := Δ[0]) b) :=
    pullback.lift (SSet.yonedaEquiv.symm w.edge) (SSet.stdSimplex.isTerminalObj₀.from _) (by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hconst, SSet.comp_const]
      exact (const_app_edge (X := Δ[1]) b (SSet.yonedaEquiv (𝟙 _))).symm)
  let g : Edge ((pullback W.hom (SSet.const (X := Δ[0]) b)).δ 1 (SSet.yonedaEquiv l))
      ((pullback W.hom (SSet.const (X := Δ[0]) b)).δ 0 (SSet.yonedaEquiv l)) :=
    Edge.mk' _
  have hl : (pullback.fst W.hom _).app (op ⦋1⦌) (SSet.yonedaEquiv l) = w.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  let F := fibreFamily R r (Functor.Fiber.fiberInclusion (p := r) (S := R)) f
    (nerveMap_fiberInclusion R)
  have hvert : ∀ (v : (pullback W.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌) (a : r.Fiber R),
      (pullback.fst W.hom _).app (op ⦋0⦌) v = (familyPoint f a.1).pt →
        v = F.app (op ⦋0⦌) (nerveEquiv.symm a) := fun v a hv ↦ by
    refine SSet.yonedaEquiv.symm.injective
      (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hv, fst_fibreFamily]
  let a₁ : r.Fiber R := Functor.Fiber.mk h₁
  let a' : r.Fiber R := Functor.Fiber.mk (rfl : r.obj c' = R)
  have hsrc := hvert _ a₁ ((δ_naturality_apply _ 1 _).trans
    ((congrArg (W.left.δ 1) hl).trans w.src_eq))
  have htgt := hvert _ a' ((δ_naturality_apply _ 0 _).trans
    ((congrArg (W.left.δ 0) hl).trans w.tgt_eq))
  let n₁ : (nerve (r.Fiber R)) _⦋0⦌ := nerveEquiv.symm a₁
  let n' : (nerve (r.Fiber R)) _⦋0⦌ := nerveEquiv.symm a'
  have hcls : SSet.π₀.mk n₁ = SSet.π₀.mk n' := by
    refine (hf R (nerveMap_fiberInclusion R)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact SSet.π₀.sound (g.ofEq hsrc htgt)
  have hmaps : ∀ {a a' : r.Fiber R} (g : a ⟶ a'), r.map g.1 = eqToHom (a.2.trans a'.2.symm) :=
    fun {a a'} g ↦ by
      have := g.2
      exact (IsHomLift.fac' r (𝟙 R) g.1).trans (by simp)
  have hzig : ∀ {x y : (nerve (r.Fiber R)) _⦋0⦌}, SSet.π₀.mk x = SSet.π₀.mk y →
      ∃ n : (nerveEquiv x).1 ⟶ (nerveEquiv y).1,
        r.map n = eqToHom ((nerveEquiv x).2.trans (nerveEquiv y).2.symm) := by
    intro x y hxy
    induction (SSet.π₀.mk_eq_mk_iff x y).1 hxy with
    | rel x y e => exact ⟨(nerve.homEquiv e.some).1, hmaps _⟩
    | refl x => exact ⟨𝟙 _, r.map_id _⟩
    | symm x y h ih =>
      obtain ⟨n, hn⟩ := ih ((SSet.π₀.mk_eq_mk_iff x y).2 h)
      have := hiso n (hn ▸ inferInstance)
      refine ⟨inv n, ?_⟩
      rw [Functor.map_inv]
      exact IsIso.inv_eq_of_hom_inv_id (by rw [hn]; simp)
    | trans x y z h₁ h₂ ih₁ ih₂ =>
      obtain ⟨n₁, hn₁⟩ := ih₁ ((SSet.π₀.mk_eq_mk_iff x y).2 h₁)
      obtain ⟨n₂, hn₂⟩ := ih₂ ((SSet.π₀.mk_eq_mk_iff y z).2 h₂)
      exact ⟨n₁ ≫ n₂, by rw [r.map_comp, hn₁, hn₂]; simp⟩
  obtain ⟨n, hn⟩ : ∃ n : c₁ ⟶ c', r.map n = eqToHom h₁ := hzig hcls
  refine ⟨m ≫ n, ?_⟩
  rw [r.map_comp, hn, ← hm]
  rfl

/-- **The part covered by the point of an object**: the points of the objects all whose primes
are seen by maps to targets of maps from that object. -/
theorem familyPoint_mem_coveredLocus_iff {c₀ c : C} :
    (familyPoint f c).pt ∈ coveredLocus (animatedAlgebras.piZero k) W.hom
        (fun _ : PUnit.{u + 2} ↦ (familyPoint f c₀).pt) ↔
      ∀ q : PrimeSpectrum (r.obj c), ∃ (c' : C) (m : c ⟶ c') (_ : c₀ ⟶ c'),
        q ∈ Set.range (PrimeSpectrum.comap (r.map m).hom.toRingHom) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hW
  constructor
  · intro hc q
    obtain ⟨K, φ, hK, hφ⟩ := exists_map_field q
    obtain ⟨c₁, m, h₁, hm⟩ := hlift c φ
    have hK₁ : IsField (r.obj c₁) := h₁ ▸ hK
    obtain ⟨z, hz, ⟨e⟩, -, ⟨d⟩⟩ := (mem_coveredLocus_iff_fields hW).1
      (coveredLocus_forward hW (familyEdge f m) hc) (familyPoint f c₁) hK₁ (Edge.id _)
    obtain ⟨c', h', -, a, -⟩ := exists_familyPoint_edges hW hf z
    obtain ⟨e₁, -⟩ := InfinityCat.exists_compStruct e a
    obtain ⟨d₁, -⟩ := InfinityCat.exists_compStruct d a
    obtain ⟨m₁, -⟩ := exists_hom_of_familyPoint_edge hW hf hlift hiso e₁
    obtain ⟨n, -⟩ := exists_hom_of_familyPoint_edge hW hf hlift hiso d₁
    have hK' : IsField (r.obj c') := h'.symm ▸ hz
    exact ⟨c', m ≫ m₁, n, exists_comap_eq_of_field hK hK' φ (eqToHom h₁) (r.map m) (r.map m₁)
      (r.map (m ≫ m₁)) hm (r.map_comp m m₁).symm q hφ⟩
  · intro h P
    obtain ⟨c', m, n, q', hq'⟩ := h (PrimeSpectrum.comap
      (familyPoint f c).ringIso.inv.hom.toRingHom P)
    exact ⟨⟨⟩, (familyPoint f c').pt, familyEdge f m, familyEdge f n,
      mem_range_pointMap (familyPoint f c).ringIso (familyPoint f c').ringIso
        (pointMap (animatedAlgebras.piZero k) W.hom (familyEdge f m)) (r.map m)
        (hom_familyEdge f m) P q' hq'⟩

/-- **Objects that lift after an étale covering give points that do.** -/
theorem exists_etaleCovering_edge {c₀ : C}
    (hloc : ∀ c : C, (∀ q : PrimeSpectrum (r.obj c), ∃ (c' : C) (m : c ⟶ c') (_ : c₀ ⟶ c'),
        q ∈ Set.range (PrimeSpectrum.comap (r.map m).hom.toRingHom)) →
      ∃ (c' : C) (m : c ⟶ c') (_ : c₀ ⟶ c'),
        (r.map m).hom.toRingHom.Etale ∧ (r.map m).hom.toRingHom.FaithfullyFlat)
    (z : DiscretePoint W.hom)
    (hz : z.pt ∈ coveredLocus (animatedAlgebras.piZero k) W.hom
      (fun _ : PUnit.{u + 2} ↦ (familyPoint f c₀).pt)) :
    ∃ (y : DiscretePoint W.hom) (e : Edge z.pt y.pt), W.hom.app _ e.edge ∈ etaleCoverings k ∧
      Nonempty (Edge (familyPoint f c₀).pt y.pt) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hW
  obtain ⟨c, -, -, a', ha'⟩ := exists_familyPoint_edges hW hf z
  obtain ⟨c', m, n, het, hff⟩ := hloc c ((familyPoint_mem_coveredLocus_iff hW hf hlift hiso).1
    (coveredLocus_forward hW a' hz))
  obtain ⟨g, ⟨t⟩⟩ := InfinityCat.exists_compStruct a' (familyEdge f m)
  refine ⟨familyPoint f c', g, ?_, ⟨familyEdge f n⟩⟩
  have ha : (a'.map W.hom).edge ∈ etaleCoverings k := by
    change W.hom.app _ a'.edge ∈ etaleCoverings k
    rw [ha']
    exact id_mem_etaleCoverings _
  have hb : ((familyEdge f m).map W.hom).edge ∈ etaleCoverings k := by
    change W.hom.app _ (familyEdge f m).edge ∈ etaleCoverings k
    rw [familyEdge_over]
    exact discreteEdge_mem_etaleCoverings het hff
  have t' := t.map W.hom
  have h₁ : animatedAlgebras.IsEtale (g.map W.hom).edge :=
    animatedAlgebras.IsEtale.comp t' ha.1 hb.1
  have h₂ : animatedAlgebras.IsFaithfullyFlat (g.map W.hom).edge :=
    animatedAlgebras.IsFaithfullyFlat.comp t' ha.2 hb.2
  exact ⟨h₁, h₂⟩

end LanglandsSpectral

end
