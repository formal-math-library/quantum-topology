/-
Smooth families of irreducible connections and the universal bundle.
-/
import Canon.Geometry.Manifold.VectorBundle.RealChernWeilClass
import Canon.InstantonFloer.Admissible.UniversalClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Frame

/-!
# The universal bundle over a family of connections

A smooth map from a manifold `N` to the space `B*` of irreducible connections on an `SO(3)` bundle
`P` over `M`, modulo gauge transformations, is given by local lifts: connections that depend
smoothly on the points of an open set of `N`, and gauge transformations between them on the overlaps.
The pull-back to `N × M` of the adjoint of the universal bundle over `B* × M` is glued from copies of
`P` by these gauge transformations.

## Main definitions

* `InstantonFloer.Admissible.ConnectionFamily`: a smooth map from a manifold to `B*`.
* `InstantonFloer.Admissible.ConnectionFamily.velocity`: the tangent vectors of the connections.
* `InstantonFloer.Admissible.ConnectionFamily.universalBundle`: the universal bundle over `N × M`.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis.ConvexCharts GaugeAnalysis.Marking
open FurtherProofs.InstantonKnot.Official

noncomputable section

namespace InstantonFloer.Admissible

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') (N : Type*) [TopologicalSpace N] [ChartedSpace H' N]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- A smooth map from the manifold `N` to the space `B*` of irreducible connections on the bundle `P`
modulo gauge transformations: local lifts to connections, and the gauge transformations between
them.  All depend smoothly on the points of `N` and of `M` together. -/
structure ConnectionFamily (P : BifoldBundle A) where
  /-- The local lifts. -/
  Index : Type
  /-- The set on which a lift is given. -/
  baseSet : Index → Set N
  /-- These sets are open. -/
  isOpen_baseSet : ∀ a, IsOpen (baseSet a)
  /-- A lift at each point. -/
  indexAt : N → Index
  /-- The point lies in its set. -/
  mem_baseSet_at : ∀ t, t ∈ baseSet (indexAt t)
  /-- The connections of a lift. -/
  connection : Index → N → FrameOneForm A
  /-- They are irreducible. -/
  isIrreducible : ∀ a, ∀ t ∈ baseSet a, P.IsIrreducible (connection a t)
  /-- They are smooth in the points of `N` and `M`. -/
  contMDiffOn_connection : ∀ a i μ, ContMDiffOn (J.prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, End3) ∞
    (fun q : N × Coord 3 => connection a q.1 i q.2 μ) (baseSet a ×ˢ A.domain i)
  /-- The gauge transformation from one lift to another. -/
  change : Index → Index → N → FrameZeroForm A
  /-- It is an automorphism of the bundle. -/
  isBundleIso_change : ∀ a b, ∀ t ∈ baseSet a ∩ baseSet b, P.IsBundleIso P (change a b t)
  /-- It carries the connection of the one lift to that of the other. -/
  carries_change : ∀ a b, ∀ t ∈ baseSet a ∩ baseSet b,
    Carries (change a b t) (connection a t) (connection b t)
  /-- It is smooth in the points of `N` and `M`. -/
  contMDiffOn_change : ∀ a b i, ContMDiffOn (J.prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, End3) ∞
    (fun q : N × Coord 3 => change a b q.1 i q.2) ((baseSet a ∩ baseSet b) ×ˢ A.domain i)
  /-- From a lift to itself it is the identity. -/
  change_self : ∀ a, ∀ t ∈ baseSet a, ∀ i, ∀ x ∈ A.domain i, change a a t i x = 1
  /-- The cocycle law. -/
  change_comp : ∀ a b c, ∀ t ∈ baseSet a ∩ baseSet b ∩ baseSet c, ∀ i, ∀ x ∈ A.domain i,
    change b c t i x * change a b t i x = change a c t i x

variable {J N}

namespace ConnectionFamily

variable {P : BifoldBundle A} (F : ConnectionFamily J N P)

/-- The tangent vector of the connections of the lift `a` at the point `t` in the direction `v`. -/
def velocity (a : F.Index) (t : N) (v : TangentSpace J t) : FrameOneForm A := fun i x μ =>
  mfderiv J 𝓘(ℝ, End3) (fun s => F.connection a s i x μ) t v

/-- The changes of frames of the universal bundle are smooth. -/
theorem contMDiffOn_frameChange [IsManifold I ∞ M] (hA : ∀ i, Convex ℝ (A.domain i))
    (k l : F.Index × A.Index) : ContMDiffOn (J.prod I) 𝓘(ℝ, End3) ∞
      (fun q : N × M => P.transition k.2 l.2 (inv A k.2 q.2) (inv A l.2 q.2) *
        F.change k.1 l.1 q.1 k.2 (inv A k.2 q.2))
      ((F.baseSet k.1 ×ˢ (A.chart k.2 '' A.domain k.2)) ∩
        (F.baseSet l.1 ×ˢ (A.chart l.2 '' A.domain l.2))) := by
  rintro q ⟨⟨h1, h2⟩, h3, h4⟩
  have h5 : ContMDiffAt I 𝓘(ℝ, Coord 3) ∞ (inv A k.2) q.2 :=
    (wholeSection (hA k.2)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA k.2)).isOpen_baseSet.mem_nhds h2)
  have h6 := (F.contMDiffOn_change k.1 l.1 k.2).contMDiffAt (x := (q.1, inv A k.2 q.2))
    ((((F.isOpen_baseSet k.1).inter (F.isOpen_baseSet l.1)).prod (A.isOpen_domain k.2)).mem_nhds
      ⟨⟨h1, h3⟩, (inv_spec h2).1⟩)
  have h7 : ContMDiffAt (J.prod I) I ∞ (Prod.snd : N × M → M) q := contMDiffAt_snd
  have h8 := (contMDiffAt_cocycle (P := P) (ρ := wholeSection (hA l.2)) (σ := wholeSection (hA k.2))
    (p := q.2) h4 h2).comp q h7
  have h9 : ContMDiffAt (J.prod I) (J.prod 𝓘(ℝ, Coord 3)) ∞
      (fun q : N × M => (q.1, inv A k.2 q.2)) q :=
    contMDiffAt_fst.prodMk (h5.comp q h7)
  exact (h8.clm_comp (h6.comp q h9)).contMDiffWithinAt

/-- The universal bundle of the family over `N × M`: the bundle `P` for each lift, glued by the
gauge transformations.  The frames are those of `P` in the charts of `M`. -/
def universalBundle [IsManifold I ∞ M] (hA : ∀ i, Convex ℝ (A.domain i)) :
    VectorBundleCore ℝ (N × M) (EuclideanSpace ℝ (Fin 3)) (F.Index × A.Index) where
  baseSet k := F.baseSet k.1 ×ˢ (A.chart k.2 '' A.domain k.2)
  isOpen_baseSet k :=
    (F.isOpen_baseSet k.1).prod (A.isOpen_image k.2 _ (A.isOpen_domain k.2) Subset.rfl)
  indexAt q := (F.indexAt q.1, (A.exists_chart q.2).choose)
  mem_baseSet_at q := ⟨F.mem_baseSet_at q.1, (A.exists_chart q.2).choose_spec⟩
  coordChange k l q := P.transition k.2 l.2 (inv A k.2 q.2) (inv A l.2 q.2) *
    F.change k.1 l.1 q.1 k.2 (inv A k.2 q.2)
  coordChange_self := by
    rintro k q ⟨hq, hp⟩ v
    have hx := (inv_spec hp).1
    rw [P.transition_self _ _ (isRegularPoint_of_mem_domain hx), F.change_self _ _ hq _ _ hx]
    rfl
  continuousOn_coordChange k l := (F.contMDiffOn_frameChange hA k l).continuousOn
  coordChange_comp := by
    rintro i j k q ⟨⟨⟨hi, hi'⟩, hj, hj'⟩, hk, hk'⟩ v
    have h1 := isRegularPoint_of_mem_domain (inv_spec hi').1
    have h2 := isRegularPoint_of_mem_domain (inv_spec hj').1
    have h3 := isRegularPoint_of_mem_domain (inv_spec hk').1
    have h4 := (inv_spec hi').2.trans (inv_spec hj').2.symm
    have h5 := (inv_spec hj').2.trans (inv_spec hk').2.symm
    have h6 := (F.isBundleIso_change j.1 k.1 q.1 ⟨hj, hk⟩).2.2 _ _ _ _ h1 h2 h4
    rw [← P.transition_comp _ _ _ _ _ _ h1 h2 h3 h4 h5,
      ← F.change_comp i.1 j.1 k.1 q.1 ⟨⟨hi, hj⟩, hk⟩ _ _ h1.1]
    show (_ * _ : End3) ((_ * _ : End3) v) = _
    rw [← mul_apply_eq_comp]
    congr 1
    rw [mul_assoc, mul_assoc, ← mul_assoc (F.change j.1 k.1 q.1 j.2 _), ← h6]
    simp only [mul_assoc]

/-- The universal bundle is smooth. -/
instance isContMDiff_universalBundle [IsManifold I ∞ M] (hA : ∀ i, Convex ℝ (A.domain i)) :
    (F.universalBundle hA).IsContMDiff (J.prod I) ∞ :=
  ⟨F.contMDiffOn_frameChange hA⟩

/-- The addition in the fibres is continuous. -/
instance [IsManifold I ∞ M] (hA : ∀ i, Convex ℝ (A.domain i)) (q : N × M) :
    IsTopologicalAddGroup ((F.universalBundle hA).Fiber q) :=
  inferInstanceAs (IsTopologicalAddGroup (EuclideanSpace ℝ (Fin 3)))

/-- The multiplication with real numbers is continuous. -/
instance [IsManifold I ∞ M] (hA : ∀ i, Convex ℝ (A.domain i)) (q : N × M) :
    ContinuousSMul ℝ ((F.universalBundle hA).Fiber q) :=
  inferInstanceAs (ContinuousSMul ℝ (EuclideanSpace ℝ (Fin 3)))

end ConnectionFamily

end InstantonFloer.Admissible
