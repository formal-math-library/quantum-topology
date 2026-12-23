/-
Surfaces which stand still near closed sets.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.GroundBundles
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.TiltedNeck

/-!
# Surfaces which stand still

A surface in the product of the line with a 3-manifold may stand still near disjoint closed sets.
There it is the product of the line with links.  So the surface has a metric and a bundle which are
there those of the links, and which do not depend on the time.

## Main definitions

* `FurtherProofs.Orbifold.Ground.IsSlice G C N q`: the closed three-orbifold `N` is the link `C`.
* `FurtherProofs.Orbifold.Ground.IsNeck G N c`: the neck `c` runs along a graph near which the
  surface stands still.

## Main results

* `FurtherProofs.Orbifold.Ground.exists_isTotal_agreesAt`: metrics which are given on closed sets.
* `FurtherProofs.Orbifold.Ground.IsLink.agreesAt_cylinder`: the bundles there.
* `FurtherProofs.Orbifold.Ground.exists_isTotal_isTiltedNeck`: bundles of surfaces with necks.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join OrbifoldSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

namespace Ground

variable {G : Ground Y} {C : ConeStructure (𝓡 3) Y}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}

/-- The metric of the ground as one of the manifold with its link. -/
private theorem exists_agreesAt_point (G : Ground Y) :
    ∃ S : MetricFrame (𝓡 3) (ConeManifold G.link) 3, S.IsPositiveOver G.base ∧
      ∀ x, G.frame.AgreesAt S G.point x := by
  obtain ⟨S₀, hS₀⟩ := ConeManifold.exists_isPositiveOver (D := G.link) G.base
  obtain ⟨S, hS, -, h⟩ := hS₀.exists_agreesAt (κ := Unit) (T' := fun _ => G.frame)
    (q := fun _ => G.point) (fun _ _ => G.det_pos) (A := fun _ => univ) (fun _ => isOpen_univ)
    (fun _ _ h => (h rfl).elim) (fun _ x _ => G.isLocalDiffeomorphAt x) (C := fun _ => univ)
    (fun _ => isClosed_univ) (fun _ => subset_rfl) isOpen_empty fun _ _ _ h => h.elim
  exact ⟨S, hS, fun x => h () x trivial⟩

/-- A surface which stands still near the region has metrics which are there those of the ground. -/
private theorem exists_isIdentification_still
    (hD : (univ ×ˢ closure G.region : Set (ℝ × Y)) ⊆ G.link.stillSet D) :
    ∃ R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4,
      R.IsPositiveOver G.base.cylinder ∧ G.frame.cylinder.IsIdentification R (G.still D) := by
  obtain ⟨S, hS, hSG⟩ := G.exists_agreesAt_point
  obtain ⟨R₀, hR₀⟩ := ConeManifold.exists_isPositiveOver (D := D) G.base.cylinder
  obtain ⟨R, hR, -, h⟩ := hR₀.exists_agreesAt (κ := Unit) (X' := fun _ => ℝ × ConeManifold G.link)
    (T' := fun _ => S.cylinder) (q := fun _ => Homeomorph.refl (ℝ × Y))
    (fun _ _ => hS.det_cylinder_pos) (A := fun _ => G.link.stillSet D)
    (fun _ => G.link.isOpen_stillSet D) (fun _ _ h => (h rfl).elim)
    (fun _ _ => ConeManifold.isLocalDiffeomorphAt_cylinderChange)
    (C := fun _ => univ ×ˢ closure G.region) (fun _ => isClosed_univ.prod isClosed_closure)
    (fun _ => hD) isOpen_empty fun _ _ _ h => h.elim
  refine ⟨R, hR, .of_forall fun p hp => ?_⟩
  exact MetricFrame.AgreesAt.comp (T' := S.cylinder) (a := Prod.map id G.point)
    (h () (p.1, G.point p.2) ⟨trivial, subset_closure hp.2.2⟩) ((hSG p.2).prodMap p.1)

/-- **Bundles of surfaces which stand still** near disjoint closed sets.  The metrics are there
those of given links and do not depend on the time. -/
theorem exists_isTotal_agreesAt
    (hD : (univ ×ˢ closure G.region : Set (ℝ × Y)) ⊆ G.link.stillSet D) {κ : Type*} [Finite κ]
    {C : κ → ConeStructure (𝓡 3) Y} {S : ∀ k, MetricFrame (𝓡 3) (ConeManifold (C k)) 3}
    {B : ∀ k, QuaternionBundle (S k)} (hB : ∀ k, G.IsLink (B k)) {A : κ → Set (ℝ × Y)}
    (hA : ∀ k, IsClosed (A k)) (hAD : ∀ k, A k ⊆ (C k).stillSet D)
    (hd : Pairwise (onFun Disjoint A)) :
    ∃ (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T), G.IsTotal F ∧ ∀ k, ∀ p ∈ A k,
        (S k).cylinder.AgreesAt T (ConeManifold.cylinderChange (C k) D) p := by
  obtain ⟨R₀, hR₀, h0⟩ := exists_isIdentification_still hD
  obtain ⟨s, hs, hsd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun k => 𝓝ˢ (A k))
    fun k l hkl => disjoint_nhdsSet_nhdsSet (hA k) (hA l) (hd hkl)
  have ho : IsOpen (univ ×ˢ G.region : Set (ℝ × Y)) := isOpen_univ.prod G.isOpen_region
  have hG (k : κ) (p : ℝ × Y) (hp : p.2 ∈ G.region) :
      (S k).cylinder.AgreesAt R₀ (ConeManifold.cylinderChange (C k) D) p := by
    have h1 : (S k).AgreesAt G.frame (G.part (C k)).symm p.2 :=
      (hB k).isIdentification.symm.agreesAt ⟨hp, mem_univ _⟩
    have h2 : G.point (G.point.symm p.2) = p.2 := G.point.apply_symm_apply p.2
    have h3 : G.frame.cylinder.AgreesAt R₀ (G.still D) (p.1, G.point.symm p.2) :=
      h0.agreesAt ⟨mem_univ _, mem_univ _, (congrArg (· ∈ G.region) h2).mpr hp⟩
    have h4 := MetricFrame.AgreesAt.comp (T'' := (S k).cylinder) (w := p) h3 (h1.prodMap p.1)
    exact h4.congr (.of_forall fun z => Prod.ext rfl (G.point.apply_symm_apply z.2).symm)
  obtain ⟨R, hR, h1, h2⟩ := hR₀.exists_agreesAt (X' := fun k => ℝ × ConeManifold (C k))
    (T' := fun k => (S k).cylinder) (q := fun _ => Homeomorph.refl (ℝ × Y))
    (fun k _ => (hB k).isPositiveOver.det_cylinder_pos)
    (A := fun k => interior (s k) ∩ (C k).stillSet D)
    (fun k => isOpen_interior.inter ((C k).isOpen_stillSet D))
    (fun k l hkl => (hsd hkl).mono (inter_subset_left.trans interior_subset)
      (inter_subset_left.trans interior_subset))
    (fun _ _ h => ConeManifold.isLocalDiffeomorphAt_cylinderChange h.2) hA
    (fun k => subset_inter (subset_interior_iff_mem_nhdsSet.2 (hs k)) (hAD k)) ho
    fun k p _ hp => hG k p hp.2
  obtain ⟨T, F, h3, hF⟩ := exists_isTotal hR (.of_forall fun p hp =>
    MetricFrame.AgreesAt.comp (f := id) (a := G.still D) (h1 _ ⟨trivial, hp.2.2⟩) (h0.agreesAt hp))
  exact ⟨T, F, hF, fun k p hp => (h3.symm.agreesAt trivial).comp (h2 k p hp)⟩

/-- **Where the metric of a surface is that of a link**, so is the bundle. -/
theorem IsLink.agreesAt_cylinder {S : MetricFrame (𝓡 3) (ConeManifold C) 3} {B : QuaternionBundle S}
    (hB : G.IsLink B)
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
    (hF : G.IsTotal F) {p : ℝ × Y}
    (h : S.cylinder.AgreesAt T (ConeManifold.cylinderChange C D) p) :
    B.cylinder.AgreesAt F.toMetricBundle (ConeManifold.cylinderChange C D) p := by
  by_cases hp : p.2 ∈ G.region
  · have h1 : B.AgreesAt G.bundle.toMetricBundle (G.part C).symm p.2 :=
      hB.agreesAlong_part.symm.agreesAt ⟨hp, mem_univ _⟩
    have h2 : G.point (G.point.symm p.2) = p.2 := G.point.apply_symm_apply p.2
    have h3 : G.bundle.cylinder.AgreesAt F.toMetricBundle (G.still D) (p.1, G.point.symm p.2) :=
      hF.agreesAlong_still.agreesAt ⟨mem_univ _, mem_univ _, (congrArg (· ∈ G.region) h2).mpr hp⟩
    have h4 := MetricBundle.AgreesAt.comp (F'' := B.cylinder.toMetricBundle) (w := p) h3
      (h1.prodMap p.1)
    exact h4.congr (.of_forall fun z => Prod.ext rfl (G.point.apply_symm_apply z.2).symm)
  · have hp' : p.2 ∉ G.core := fun h => hp (G.core_subset h)
    obtain ⟨j, hj, h1, h2⟩ := h
    have h3 := S.isIdentification_selfDualAlgebra_cylinder.trans h2.selfDualAlgebra_isIdentification
    have h4 : B.AgreesAt S.formAlgebra.toMetricBundle id p.2 := hB.agreesAlong.agreesAt hp'
    have h5 : S.formAlgebra.cylinder.AgreesAt T.selfDualAlgebra.toMetricBundle
        (ConeManifold.cylinderChange C D) p :=
      ⟨(OpenPartialHomeomorph.refl _).trans j, ⟨trivial, hj⟩, h1,
        h3.toIsIdentification.isPositive, h3.isCovered⟩
    have h6 : T.selfDualAlgebra.AgreesAt F.toMetricBundle id p :=
      hF.agreesAlong.symm.agreesAt fun h => hp' h.2
    exact MetricBundle.AgreesAt.comp (f := id) h6 (h5.comp (h4.prodMap p.1))

/-- The closed three-orbifold `N` is the manifold with the link `C`, which stands on the ground; the
points are given by `q`. -/
def IsSlice (G : Ground Y) (C : ConeStructure (𝓡 3) Y) (N : SliceDatum (𝓡 3)) (q : N.Slice ≃ₜ Y) :
    Prop :=
  ∃ (S : MetricFrame (𝓡 3) (ConeManifold C) 3) (B : QuaternionBundle S), G.IsLink B ∧
    ∀ x, N.frame.AgreesAt S q x ∧ N.bundle.AgreesAt B.toMetricBundle q x

theorem IsLink.isSlice {S : MetricFrame (𝓡 3) (ConeManifold C) 3} {B : QuaternionBundle S}
    (hB : G.IsLink B) {N : SliceDatum (𝓡 3)} {q : N.Slice ≃ₜ ConeManifold C}
    (h : N.bundle.toMetricBundle.IsIdentification B.toMetricBundle q.toOpenPartialHomeomorph) :
    G.IsSlice C N q :=
  ⟨S, B, hB, fun x => ⟨h.toIsIdentification.agreesAt (x := x) trivial,
    q.toOpenPartialHomeomorph, trivial, .rfl, h.toIsIdentification.isPositive, h.isCovered⟩⟩

end Ground

variable {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {N : SliceDatum (𝓡 3)} {q : N.Slice ≃ₜ Y} {h : C(Y, ℝ)} {ε : ℝ}
  {c : OpenPartialHomeomorph (ℝ × N.Slice) (ConeManifold D)}

/-- **Necks along graphs** near which the metric and the bundle do not depend on the time. -/
theorem QuaternionBundle.isTiltedNeck_of_agreesAt (hh : IsSmoothFunction (𝓡 3) (h ∘ q)) (hε : 0 < ε)
    (hc : IsGraphNeck (Homeomorph.refl (ℝ × Y)) q h ε c)
    (hF : ∀ p : ℝ × N.Slice, |p.1 - h (q p.2)| < ε → N.frame.cylinder.AgreesAt T (Prod.map id q) p ∧
      N.bundle.cylinder.AgreesAt F.toMetricBundle (Prod.map id q) p) :
    F.IsTiltedNeck N.bundle c := by
  have hW : IsOpen {p : ℝ × N.Slice | |p.1 - h (q p.2)| < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  let φ : OpenPartialHomeomorph (ℝ × N.Slice) (ConeManifold D) :=
    ((Homeomorph.refl ℝ).prodCongr q).toOpenPartialHomeomorph.restrOpen _ hW
  refine ⟨hc.source_eq, φ, h.comp ⟨q, q.continuous⟩, ε, hε, .of_forall fun p hp => (hF p hp.2).1,
    .of_forall fun p hp => (hF p hp.2).2, hh, fun p hp => ⟨⟨mem_univ _, ?_⟩, ?_⟩⟩
  · have h1 : p.1 ∈ Ioo (-1 : ℝ) 1 := (hc.source_eq.le hp).1
    show |h (q p.2) + ε * p.1 - h (q p.2)| < ε
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε (abs_lt.2 h1)
  · exact hc.apply_eq p.2 (hc.source_eq.le hp).1

namespace Ground

/-- The neck `c` runs along the graph of a function near which the surface `D` stands still.  The
closed three-orbifold `N` is the link there. -/
def IsNeck (G : Ground Y) (N : SliceDatum (𝓡 3))
    (c : OpenPartialHomeomorph (ℝ × N.Slice) (ConeManifold D)) : Prop :=
  ∃ (C : ConeStructure (𝓡 3) Y) (q : N.Slice ≃ₜ Y) (h : C(Y, ℝ)) (ε : ℝ), G.IsSlice C N q ∧
    IsSmoothFunction (𝓡 3) (h ∘ q) ∧ 0 < ε ∧ IsGraphNeck (Homeomorph.refl (ℝ × Y)) q h ε c ∧
      closure c.target ⊆ C.stillSet D

/-- **Bundles of surfaces with given necks.** -/
theorem exists_isTotal_isTiltedNeck {G : Ground Y}
    (hD : (univ ×ˢ closure G.region : Set (ℝ × Y)) ⊆ G.link.stillSet D) {κ : Type*} [Finite κ]
    {N : κ → SliceDatum (𝓡 3)} {c : ∀ k, OpenPartialHomeomorph (ℝ × (N k).Slice) (ConeManifold D)}
    (hc : ∀ k, G.IsNeck (N k) (c k))
    (hd : Pairwise (onFun Disjoint fun k => closure (c k).target)) :
    ∃ (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T), G.IsTotal F ∧ ∀ k, F.IsTiltedNeck (N k).bundle (c k) := by
  choose C q h ε hN hh hε hc hcl using hc
  choose S B hB hSB using hN
  obtain ⟨T, F, hF, h1⟩ := exists_isTotal_agreesAt hD hB (fun _ => isClosed_closure) hcl hd
  refine ⟨T, F, hF, fun k => QuaternionBundle.isTiltedNeck_of_agreesAt (hh k) (hε k) (hc k)
    fun p hp => ?_⟩
  rw [abs_lt] at hp
  obtain ⟨t, y, h2, h3, h4⟩ := ((hc k).exists_apply_eq_iff (hε k) le_rfl le_rfl
    (x := (p.1, q k p.2))).2 ⟨show h k (q k p.2) + ε k * -1 < p.1 by linarith,
      show p.1 < h k (q k p.2) + ε k * 1 by linarith⟩
  have h5 := h1 k (p.1, q k p.2) (subset_closure (h4 ▸ (c k).map_source
    ((hc k).source_eq.ge ⟨⟨h2, h3⟩, trivial⟩)))
  exact ⟨MetricFrame.AgreesAt.comp (T' := (S k).cylinder) (a := Prod.map id (q k)) h5
    ((hSB k p.2).1.prodMap p.1), MetricBundle.AgreesAt.comp (F' := (B k).cylinder.toMetricBundle)
      (a := Prod.map id (q k)) ((hB k).agreesAt_cylinder hF h5) ((hSB k p.2).2.prodMap p.1)⟩

end Ground

end FurtherProofs.Orbifold
