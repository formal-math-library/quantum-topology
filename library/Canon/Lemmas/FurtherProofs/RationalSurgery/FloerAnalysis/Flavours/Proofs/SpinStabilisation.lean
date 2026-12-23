/-
A stabilisation next to the basepoint gives plus equivalence on a set of generators and the set
over it.
-/
import Canon.Lemmas.FloerAnalysis.Stab.StabilisedGenerators
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusPersistence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusStabilisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.Uniqueness

/-!
# Stabilisation on labelled generators

The generators of a stabilised diagram lie one over each generator of the diagram, at the crossing
of the new circles.  A set of generators closed under classes, as those of a Spin^c structure, and
the set over it are plus equivalent when the point of the connected sum is in the region of the
basepoint and for each multiplicity one model at such a point has equivalent counts on the two
sets: stabilisations at points of one region differ by a diffeomorphism that carries the
generators over a generator to those over it, so no handleslide enters (Ozsváth and Szabó,
Holomorphic disks, Section 10).

## Main definitions

* `FloerAnalysis.FlavourLevels.IsStabilisedSet f S S'`: the generators of `S'` are those over
  generators of `S`.
* `FloerAnalysis.FlavourLevels.stabilisedSet`: that set.
* `FloerAnalysis.FlavourLevels.HasPlusModelInvarianceOn`: what is used about the models.

## Main results

* `FloerAnalysis.FlavourLevels.IsClassClosed.of_isImageSet`: closed sets along diffeomorphisms.
* `FloerAnalysis.FlavourLevels.exists_modelDiffeomorph`: a model carried to a stabilisation.
* `FloerAnalysis.FlavourLevels.arePlusEquivalentOn_of_isStabilisationMap`: the invariance.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis.SymFamily
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels
open FurtherProofs.RationalSurgery
open PointedDiagram Stab SymmetricProductSpace

/-- A generator of `D'` whose points include the images under `f` of those of a generator of `D`
is in `S'` exactly when that generator is in `S`. -/
def IsStabilisedSet {D D' : PointedDiagram} (f : D.Surface → D'.Surface) (S : Set D.Generator)
    (S' : Set D'.Generator) : Prop :=
  ∀ x y, (∀ a ∈ points x.1, f a ∈ points y.1) → (x ∈ S ↔ y ∈ S')

/-- The generators over those of `S`. -/
def stabilisedSet {D : PointedDiagram} (D' : PointedDiagram) (f : D.Surface → D'.Surface)
    (S : Set D.Generator) : Set D'.Generator :=
  {y | ∃ x ∈ S, ∀ a ∈ points x.1, f a ∈ points y.1}

variable {D D' : PointedDiagram} {p : D.Surface}
  {f : OpenPartialHomeomorph D.Surface D'.Surface}

/-- For a map forming a connected sum the generators over those of `S` are the stabilised set. -/
theorem isStabilisedSet_stabilisedSet (hf : IsStabilisationMap D D' p f) (S : Set D.Generator) :
    IsStabilisedSet f S (stabilisedSet D' f S) :=
  fun x y hxy => ⟨fun hx => ⟨x, hx, hxy⟩, fun ⟨_, hx', hxy'⟩ =>
    (hf.existsUnique_over y).unique hxy' hxy ▸ hx'⟩

/-- The preimage of a set closed under classes under a diffeomorphism of diagrams is closed. -/
theorem IsClassClosed.of_isImageSet {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
    (he : D.IsPointedDiffeomorphism D' e) {S : Set D.Generator} {S' : Set D'.Generator}
    (hS' : IsClassClosed D' S') (himg : IsImageSet e S S') : IsClassClosed D S := by
  obtain ⟨g', k', d', hd1', hd0', T, hT, lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  obtain ⟨-, hl, hu, -⟩ := he
  have hd : d' = D.d := by
    have hi : Injective fun i => range (e ∘ D.lower i) := fun i i' hii' =>
      Transport.injective_range_of_disjoint D.lower_disjoint
        ((show Injective (⇑e) from e.injective).image_injective (by
          simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq hi
      (Transport.injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hd
  -- the tori go onto each other
  have maps : ∀ {c : Fin D.d → Circle → D.Surface} {c' : Fin D.d → Circle → T}
      {π : Equiv.Perm (Fin D.d)}, (∀ k, (range ∘ c') k = e '' (range ∘ c) (π k)) →
      MapsTo (symmetricHomeomorph e) (torus (range ∘ c)) (torus (range ∘ c')) ∧
        MapsTo (symmetricHomeomorph e).symm (torus (range ∘ c')) (torus (range ∘ c)) := by
    intro c c' π hπ
    constructor
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨fun k => e (q (π k)), fun k => hπ k ▸ mem_image_of_mem e (hq (π k)), ?_⟩
      exact ((mk_eq_mk_iff _ _).2 ⟨π, rfl⟩).symm.trans (symmetricMap_mk e q).symm
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨fun k => e.symm (q (π.symm k)), fun k => ?_, ?_⟩
      · obtain ⟨z, hz, hze⟩ := hπ (π.symm k) ▸ hq (π.symm k)
        rw [π.apply_symm_apply] at hz
        show e.symm (q (π.symm k)) ∈ (range ∘ c) k
        rwa [← hze, e.symm_apply_apply]
      · exact ((mk_eq_mk_iff _ _).2 ⟨π.symm, rfl⟩).symm.trans (symmetricMap_mk e.symm q).symm
  have hinj : Injective (⇑e) := e.injective
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq hinj D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq hinj D.upper_disjoint hud' hu
  intro x y ⟨φ⟩
  have himg' : ∀ z : D.Generator, z ∈ S ↔ (⟨symmetricHomeomorph e z.1, (maps ha).1 z.2.1,
      (maps hb).1 z.2.2⟩ : PointedDiagram.Generator _) ∈ S' := fun z => by
    obtain ⟨q, hq⟩ := mk_surjective z.1
    exact himg rfl z _ q hq.symm
      ((congrArg (symmetricMap e) hq.symm).trans (symmetricMap_mk e q))
  rw [himg' x, himg' y]
  exact hS' _ _ ⟨PlaneModel.whitneyClassEquiv (symmetricHomeomorph e) (maps ha).1 (maps hb).1
    (maps ha).2 (maps hb).2 rfl rfl φ⟩

/-- A point of a generator is on a lower circle. -/
theorem mem_iUnion_lower_of_mem_points {x : D.Generator} {a : D.Surface} (ha : a ∈ points x.1) :
    a ∈ ⋃ i, range (D.lower i) := by
  obtain ⟨q, hq, hxq⟩ := x.2.1
  obtain ⟨i, rfl⟩ := mem_points_mk.1 (hxq.symm ▸ ha : a ∈ points (SymmetricProductSpace.mk q))
  exact mem_iUnion.2 ⟨i, hq i⟩

/-- For each `N` every admissible diagram with one basepoint has a model at some point in the
region of the basepoint whose counts up to `N` on every stabilised pair of closed sets are
equivalent by maps that pass degrees. -/
def HasPlusModelInvarianceOn : Prop :=
  ∀ D : PointedDiagram, D.k = 1 → D.IsAdmissible → ∀ N : ℕ,
    ∃ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = Metric.ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (f : OpenPartialHomeomorph D.Surface (modelDiagram D c hc hdis).Surface),
      (∃ m, c.point 0 ∈
        connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) ∧
      IsStabilisationMap D (modelDiagram D c hc hdis) (c.point 0) f ∧
      f '' range D.w = range (modelDiagram D c hc hdis).w ∧
      ∀ (S : Set D.Generator) (S' : Set (modelDiagram D c hc hdis).Generator),
        IsClassClosed D S → IsClassClosed (modelDiagram D c hc hdis) S' → IsStabilisedSet f S S' →
        ∀ (A : AnalyticData D) (A' : AnalyticData (modelDiagram D c hc hdis)) (J : PlusPath D)
          (J' : PlusPath (modelDiagram D c hc hdis)), IsPlusRegular A J → IsPlusRegular A' J' →
          ∀ (m : Fin D.k) (m' : Fin (modelDiagram D c hc hdis).k),
            AreDegreeEquivalentUpTo N (setDegree D S) (setDegree (modelDiagram D c hc hdis) S')
              (setCount D m J S) (setCount (modelDiagram D c hc hdis) m' J' S')

/-- **A model next to the basepoint is carried to every stabilisation next to it**, the
generators over those of a set to the stabilised set. -/
theorem exists_modelDiffeomorph (hk : D.k = 1) (hf : IsStabilisationMap D D' p f)
    (hw : f '' range D.w = range D'.w)
    (hp : ∃ m, p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = Metric.ball 0 4}
    {hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
    {f₁ : OpenPartialHomeomorph D.Surface (modelDiagram D c hc hdis).Surface}
    (hc₁ : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    (hf₁ : IsStabilisationMap D (modelDiagram D c hc hdis) (c.point 0) f₁)
    (hw₁ : f₁ '' range D.w = range (modelDiagram D c hc hdis).w) :
    ∃ Φ, (modelDiagram D c hc hdis).IsPointedDiffeomorphism D' Φ ∧
      ∀ (S : Set D.Generator) (S' : Set D'.Generator), IsStabilisedSet f S S' →
        ∀ S₁, IsStabilisedSet f₁ S S₁ → IsImageSet Φ S₁ S' := by
  obtain ⟨l₁, hc₁⟩ := hc₁
  obtain ⟨l, hpl⟩ := hp
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  rw [Subsingleton.elim l l₁] at hpl
  have := SmoothEmbedding.isManifold_real D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  -- the region without the basepoint is connected
  set U : Set D.Surface := ⋃ j, range (D.lower j) ∪ range (D.upper j) with hU
  have hUopen : IsOpen Uᶜ := (isClosed_iUnion_of_finite fun j =>
    (D.isClosed_circles j).1.union (D.isClosed_circles j).2).isOpen_compl
  set R : Set D.Surface := connectedComponentIn Uᶜ (D.w l₁) \ range D.w
  have hR : IsOpen R := hUopen.connectedComponentIn.sdiff (finite_range D.w).isClosed
  have hRc : IsPreconnected R := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hUopen.connectedComponentIn
    (isPreconnected_connectedComponentIn (x := D.w l₁))
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_range D.w)
  have hpw : p ∉ range D.w := fun h => by
    obtain ⟨_, _, _, hp', -⟩ := hf
    exact hp' (Or.inr h)
  obtain ⟨mv, hmd, hmp, hmfix⟩ := Stab.exists_diffeomorph_moving hR hRc ⟨hpl, hpw⟩
    (show c.point 0 ∈ R from
      ⟨hc₁, fun h => Set.disjoint_left.1 hdis (c.point_mem 0) (Or.inr h)⟩)
  have hfixed : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w,
      mv x = x := fun x hx => hmfix x fun hxR => hx.elim
    (fun h => connectedComponentIn_subset _ _ hxR.1 (hU ▸ iUnion_union_distrib _ _ ▸ h)) hxR.2
  obtain ⟨g, hg, hgf⟩ := hf₁.of_diffeomorph mv (fun x _ => hmd x) hfixed hmp
  -- the model is carried to the stabilisation
  obtain ⟨Φ, hor, hl, hu, hΦ⟩ := hg.exists_diffeomorph isClosed_empty (notMem_empty p) hf
  have hgw : g '' range D.w = range (modelDiagram D c hc hdis).w :=
    (image_congr fun x hx => (hgf x).trans (congrArg f₁ (hfixed x (Or.inr hx)))).trans hw₁
  have hΦd : (modelDiagram D c hc hdis).IsPointedDiffeomorphism D' Φ :=
    ⟨hor, hl, hu, by
      rw [← hgw, ← hw, image_image]
      exact image_congr fun x hx => hΦ x (Or.inl (Or.inr hx))⟩
  have hg₁ : ∀ {x : D.Generator} {a}, a ∈ points x.1 → g a = f₁ a := fun {x a} ha =>
    (hgf a).trans (congrArg f₁ (hfixed a (Or.inl (Or.inl (mem_iUnion_lower_of_mem_points ha)))))
  refine ⟨Φ, hΦd, fun S S' hSS' S₁ hS₁ h y y' q hy hy' => ?_⟩
  obtain ⟨x, hx, -⟩ := hg.existsUnique_over y
  refine (hS₁ x y fun a ha => hg₁ ha ▸ hx a ha).symm.trans (hSS' x y' fun a ha => ?_)
  obtain ⟨i, hi⟩ := mem_points_mk.1 (hy ▸ hx a ha)
  rw [hy', ← hΦ a (Or.inl (Or.inl (Or.inl (mem_iUnion_lower_of_mem_points ha)))), ← hi]
  exact mem_points_mk.2 ⟨Fin.cast h.symm i, rfl⟩

/-- **A stabilisation next to the basepoint gives plus equivalence on a closed set and the set
over it**, given the models. -/
theorem arePlusEquivalentOn_of_isStabilisationMap (hmodel : HasPlusModelInvarianceOn)
    (hk : D.k = 1) (hD : D.IsAdmissible) (hf : IsStabilisationMap D D' p f)
    (hw : f '' range D.w = range D'.w)
    (hp : ∃ m, p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    {S : Set D.Generator} {S' : Set D'.Generator} (hS : IsClassClosed D S)
    (hS' : IsClassClosed D' S') (hSS' : IsStabilisedSet f S S') :
    ArePlusEquivalentOn D S D' S' := by
  intro A A' J J' hJ hJ' m m' N
  obtain ⟨c, hc, hdis, f₁, hc₁, hf₁, hw₁, he⟩ := hmodel D hk hD N
  obtain ⟨Φ, hΦd, himg⟩ := exists_modelDiffeomorph hk hf hw hp hc₁ hf₁ hw₁
  set S₁ := stabilisedSet (modelDiagram D c hc hdis) f₁ S
  have hS₁ : IsStabilisedSet f₁ S S₁ := isStabilisedSet_stabilisedSet hf₁ S
  have himg₁ := himg S S' hSS' S₁ hS₁
  have hS₁' : IsClassClosed (modelDiagram D c hc hdis) S₁ := hS'.of_isImageSet hΦd himg₁
  obtain ⟨hadm, hk₁⟩ := admissible_and_k_of_isStabilisationAt hk hD
    (isStabilisationAt_model hc hdis)
  have hdiff := arePlusEquivalentOn_of_isPointedDiffeomorphism hasPlusPersistence hk₁ hadm Φ hΦd
    hS₁' hS' himg₁
  obtain ⟨A₁⟩ := Diag.nonempty_analyticData (modelDiagram D c hc hdis)
  obtain ⟨K, hK⟩ := exists_isPlusRegular A₁
  have := D.finite_generator
  have := (modelDiagram D c hc hdis).finite_generator
  have := D'.finite_generator
  exact (he S S₁ hS hS₁' hS₁ A A₁ J K hJ hK m ⟨0, hk₁.symm ▸ Nat.one_pos⟩).trans
    (hdiff A₁ A' K J' hK hJ' _ m' N) (setCount_of_neg m J S) (setCount_of_neg _ K S₁)
    (setCount_of_neg m' J' S')

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
