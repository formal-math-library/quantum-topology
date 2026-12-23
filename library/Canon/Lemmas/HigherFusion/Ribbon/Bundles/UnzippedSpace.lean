import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Stratified

/-!
# Constructible bundles as spaces over the simplex

A constructible bundle over the simplex, of manifolds with walls, is a space with a map to the
simplex such that the closure of every stratum has an unzip, its blow-up along the lower strata.
This is a family of manifolds with walls over the cube that maps properly to the space and is a
fibre bundle over the stratum.  The parts over the faces of the cube are the links.  Their maps to
the lower unzips are determined by the space.

## Main definitions

* `HigherFusion.UnzippedSpace P n`: these spaces over the parameters and the `n`-simplex.
* `HigherFusion.UnzippedSpace.toBundle`: the bundle given by the unzips and the link maps.
* `HigherFusion.WalledBundle.toUnzippedSpace`: the total space of a bundle.

## Main results

* `HigherFusion.UnzippedSpace.existsUnique_bundle`: every such space is the total space of exactly
  one constructible bundle.
* `HigherFusion.UnzippedSpace.existsUnique_link`: the link maps are determined by the space.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

/-- A family over `P` of constructible bundles over the `n`-simplex, of manifolds with walls, as a
space over the parameters and the simplex.  The closure of every stratum has an unzip, a family of
manifolds with walls over the cube that maps properly to the space and is a fibre bundle over the
stratum.  Over the face towards a lower stratum this map lifts to the unzip of its closure, by a
proper map that is a submersion onto the strata. -/
@[ext]
structure UnzippedSpace (P : ParameterSpace) (n : ℕ) where
  /-- The points of the space. -/
  Total : Type
  [topologicalSpace : TopologicalSpace Total]
  /-- The projection. -/
  proj : Total → P.Point × stdSimplex ℝ (Fin (n + 1))
  /-- The unzips of the closures of the strata. -/
  unzip : ∀ j : Fin (n + 1), WalledFamily (P.prod (cube j))
  isManifold : ∀ j, (unzip j).IsManifold (overCube P j)
  isFibreBundle : ∀ j, ((unzip j).withFrame 0).IsFibreBundle (overStratum P j)
  /-- The point of the space under a point of an unzip. -/
  point : ∀ j, (unzip j).space → Total
  isProperMap_point : ∀ j, IsProperMap (point j)
  proj_point : ∀ j w, proj (point j w) =
    (w.1.2.1, Region.simplexPoint j ⟨w.1.2.2, (isManifold j).mem_base w.2⟩)
  existsUnique_point : ∀ j z, (proj z).2 ∈ Region.stratum j → ∃! w, point j w = z
  exists_link : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∃ l, ∃ hl : (unzip j).IsLinkMap (unzip i)
    (Prod.map id (lower h)) {b | b.2 ∈ face i j} l, ∀ (w : (unzip j).space)
      (hw : w.1.2.2 ∈ face i j), point i ⟨(l w, w.1.2.1, lower h w.1.2.2), hl.mapsTo w w.2 hw⟩ =
        point j w

namespace UnzippedSpace

variable {P : ParameterSpace} {n : ℕ} {X : UnzippedSpace P n} {i j k : Fin (n + 1)}

instance : TopologicalSpace X.Total := X.topologicalSpace

variable (X) in
/-- The link maps. -/
def link (i j : Fin (n + 1)) (h : i ≤ j) :
    (P.prod (cube j)).Points (X.unzip j).dim → Fin (X.unzip i).dim → ℝ :=
  (X.exists_link i j h).choose

variable (X) in
/-- The conditions on the link maps. -/
theorem isLinkMap (i j : Fin (n + 1)) (h : i ≤ j) : (X.unzip j).IsLinkMap (X.unzip i)
    (Prod.map id (lower h)) {b | b.2 ∈ face i j} (X.link i j h) :=
  (X.exists_link i j h).choose_spec.choose

variable (X) in
/-- The link maps lift the maps to the space. -/
theorem point_link (i j : Fin (n + 1)) (h : i ≤ j) (w : (X.unzip j).space)
    (hw : w.1.2.2 ∈ face i j) : X.point i ⟨(X.link i j h w, w.1.2.1, lower h w.1.2.2),
      (X.isLinkMap i j h).mapsTo w w.2 hw⟩ = X.point j w :=
  (X.exists_link i j h).choose_spec.choose_spec w hw

/-- The points of an unzip over the open cube are the points of the stratum. -/
theorem eq_of_point_eq {w v : (X.unzip i).space} (hw : ∀ l, 0 < w.1.2.2 l)
    (h : X.point i w = X.point i v) : w = v := by
  have hw' : ∀ l, w.1.2.2 l ∈ Ioc 0 1 := fun l => ⟨hw l, ((X.isManifold i).mem_base w.2 l).2⟩
  have hs : (X.proj (X.point i w)).2 ∈ Region.stratum i :=
    (congrArg (fun z => z.2 ∈ Region.stratum i) (X.proj_point i w)).mpr
      (Region.cubeStratum i ⟨w.1.2.2, hw'⟩).2
  exact (X.existsUnique_point i _ hs).unique rfl h.symm

/-- Two continuous maps from a part of an unzip to a lower unzip, over the projection of the cubes,
are equal if they lead to the same points of the space.  With a point this part must contain those
that differ from it in the coordinates before `i` only. -/
theorem eqOn_of_point_eq {S : Set ((P.prod (cube k)).Points (X.unzip k).dim)} (h : i ≤ k)
    (hS : S ⊆ (X.unzip k).space) (hS' : ∀ w ∈ S, ∀ v ∈ (X.unzip k).space,
      (∀ l : Fin k, (i : ℕ) ≤ l → v.2.2 l = w.2.2 l) → v ∈ S)
    {f g : (P.prod (cube k)).Points (X.unzip k).dim → Fin (X.unzip i).dim → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (H : ∀ w ∈ S, ∃ hf hg, X.point i ⟨(f w, w.2.1, lower h w.2.2), hf⟩ =
      X.point i ⟨(g w, w.2.1, lower h w.2.2), hg⟩) : EqOn f g S := by
  intro w hw
  obtain ⟨y, hy, hyW⟩ := (X.isManifold k).exists_tendsto_pos (hS hw) i
  have hyS : ∀ᶠ ε in 𝓝[>] 0, y ε ∈ S ∧ f (y ε) = g (y ε) := by
    filter_upwards [hyW] with ε ⟨h1, h2⟩
    have h3 := hS' w hw _ h1 fun l => (h2 l).2
    obtain ⟨h4, h5, h6⟩ := H _ h3
    exact ⟨h3, congrArg (fun z => z.1.1) (eq_of_point_eq (fun l => (h2 _).1 l.2) h6)⟩
  have hyS' : Tendsto y (𝓝[>] 0) (𝓝[S] w) :=
    tendsto_nhdsWithin_iff.2 ⟨hy, hyS.mono fun _ h => h.1⟩
  exact tendsto_nhds_unique ((hf w hw).tendsto.comp hyS')
    (((hg w hw).tendsto.comp hyS').congr' (hyS.mono fun _ h => h.2.symm))

variable (X) in
/-- **The link maps are determined by the space**: they are the only continuous lifts of the maps to
the space. -/
theorem existsUnique_link (h : i ≤ j) :
    ∃! l : (P.prod (cube j)).Points (X.unzip j).dim → Fin (X.unzip i).dim → ℝ,
      (∀ w, ¬(w ∈ (X.unzip j).space ∧ w.2.2 ∈ face i j) → l w = 0) ∧
        ContinuousOn l {w | w ∈ (X.unzip j).space ∧ w.2.2 ∈ face i j} ∧
          ∀ (w : (X.unzip j).space), w.1.2.2 ∈ face i j →
            ∃ hl, X.point i ⟨(l w, w.1.2.1, lower h w.1.2.2), hl⟩ = X.point j w := by
  refine ⟨X.link i j h, ⟨(X.isLinkMap i j h).eq_zero,
    (X.isLinkMap i j h).continuousOn_map, fun w hw => ⟨_, X.point_link i j h w hw⟩⟩, ?_⟩
  rintro l ⟨h0, hc, hl⟩
  funext w
  by_cases hw : w ∈ (X.unzip j).space ∧ w.2.2 ∈ face i j
  · refine eqOn_of_point_eq h (S := {w | w ∈ (X.unzip j).space ∧ w.2.2 ∈ face i j})
      (fun w hw => hw.1) (fun w hw v hv hvw => ⟨hv, (X.isManifold j).mem_base hv,
        fun h => (hvw _ le_rfl).trans (hw.2.2 h)⟩) hc (X.isLinkMap i j h).continuousOn_map
          (fun w hw => ?_) hw
    obtain ⟨hl, e⟩ := hl ⟨w, hw.1⟩ hw.2
    exact ⟨hl, _, e.trans (X.point_link i j h ⟨w, hw.1⟩ hw.2).symm⟩
  · exact (h0 w hw).trans ((X.isLinkMap i j h).eq_zero w hw).symm

/-- The whole unzip lies over the face towards its own stratum. -/
theorem mem_face_self (w : (X.unzip j).space) : w.1.2.2 ∈ face j j :=
  ⟨(X.isManifold j).mem_base w.2, fun h => absurd h (lt_irrefl _)⟩

/-- The link map of a stratum to itself is the identity. -/
theorem link_self {w : (P.prod (cube j)).Points (X.unzip j).dim} (hw : w ∈ (X.unzip j).space) :
    X.link j j le_rfl w = w.1 := by
  refine eqOn_of_point_eq le_rfl subset_rfl (fun _ _ _ h _ => h)
    ((X.isLinkMap j j le_rfl).continuousOn_map.mono fun w hw => ⟨hw, mem_face_self ⟨w, hw⟩⟩)
      continuous_fst.continuousOn (fun w hw => ?_) hw
  exact ⟨_, hw, X.point_link j j le_rfl ⟨w, hw⟩ (mem_face_self ⟨w, hw⟩)⟩

/-- The link maps compose. -/
theorem link_link (h : i ≤ j) (h' : j ≤ k) {w : (P.prod (cube k)).Points (X.unzip k).dim}
    (hw : w ∈ (X.unzip k).space) (hi : w.2.2 ∈ face i k) (hj : w.2.2 ∈ face j k) :
    X.link i j h (X.link j k h' w, w.2.1, lower h' w.2.2) = X.link i k (h.trans h') w := by
  have hl : Continuous (lower h' : (Fin k → ℝ) → _) := continuous_pi fun _ => continuous_apply _
  have hm {w} (hw : w ∈ (X.unzip k).space) (hj : w.2.2 ∈ face j k) :=
    (X.isLinkMap j k h').mapsTo w hw hj
  refine eqOn_of_point_eq (h.trans h')
    (S := {w | w ∈ (X.unzip k).space ∧ w.2.2 ∈ face i k ∧ w.2.2 ∈ face j k})
      (f := fun w => X.link i j h (X.link j k h' w, w.2.1, lower h' w.2.2)) (fun w hw => hw.1)
        (fun w hw v hv hvw => ⟨hv, ⟨(X.isManifold k).mem_base hv, fun h => ?_⟩,
          (X.isManifold k).mem_base hv, fun h => ?_⟩) ?_ ?_ (fun w hw => ?_) ⟨hw, hi, hj⟩
  · exact (hvw _ le_rfl).trans (hw.2.1.2 h)
  · exact (hvw ⟨j, h⟩ ‹i ≤ j›).trans (hw.2.2.2 h)
  · refine (X.isLinkMap i j h).continuousOn_map.comp (ContinuousOn.prodMk
      ((X.isLinkMap j k h').continuousOn_map.mono fun w hw => ⟨hw.1, hw.2.2⟩) (by fun_prop))
        fun w hw => ⟨hm hw.1 hw.2.2, Region.lower_mem_face h' hw.2.1⟩
  · exact (X.isLinkMap i k _).continuousOn_map.mono fun w hw => ⟨hw.1, hw.2.1⟩
  · exact ⟨_, _, (X.point_link i j h ⟨_, hm hw.1 hw.2.2⟩ (Region.lower_mem_face h' hw.2.1)).trans
      ((X.point_link j k h' ⟨w, hw.1⟩ hw.2.2).trans (X.point_link i k _ ⟨w, hw.1⟩ hw.2.1).symm)⟩

variable (X) in
/-- The constructible bundle given by the unzips and the link maps. -/
def toBundle : WalledBundle P n where
  unzip := X.unzip
  link := X.link
  isManifold := X.isManifold
  isFibreBundle := X.isFibreBundle
  isLinkMap := X.isLinkMap
  refl _ _ := link_self
  trans _ _ _ h h' _ := link_link h h'

open WalledBundle

/-- The point of the space under a point of the total space of its bundle. -/
def ofTotal (z : X.toBundle.TotalSpace) : X.Total :=
  X.point z.1 ⟨z.2.1, z.2.2.1⟩

/-- It is the point of the space under the point of an unzip. -/
theorem ofTotal_toTotal (w : (X.toBundle.unzip j).space) : ofTotal (toTotal w) = X.point j w := by
  obtain ⟨i, h, hg⟩ := exists_toUnzip w
  rw [toTotal_eq h hg]
  exact X.point_link i j h.1 w h.2

/-- It has the same image in the simplex. -/
theorem proj_ofTotal (z : X.toBundle.TotalSpace) : X.proj (ofTotal z) = base z :=
  X.proj_point z.1 ⟨z.2.1, z.2.2.1⟩

variable (X) in
/-- The points of the space are those of the total space of its bundle. -/
theorem bijective_ofTotal : Function.Bijective (ofTotal (X := X)) := by
  refine ⟨?_, fun z => ?_⟩
  · rintro ⟨i, w⟩ ⟨j, v⟩ h
    have hz : ∀ z : X.toBundle.TotalSpace, (X.proj (ofTotal z)).2 ∈ Region.stratum z.1 := fun z =>
      (congrArg (fun b => b.2 ∈ Region.stratum z.1) (proj_ofTotal z)).mpr
        (Region.cubeStratum z.1 ⟨z.2.1.2.2, z.2.2.2⟩).2
    obtain rfl : i = j := Region.eq_of_mem_stratum (hz ⟨i, w⟩) (h ▸ hz ⟨j, v⟩)
    have e := eq_of_point_eq (w := ⟨w.1, w.2.1⟩) (v := ⟨v.1, v.2.1⟩) (fun l => (w.2.2 l).1) h
    exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.mk.inj e))
  · obtain ⟨j, hj⟩ : ∃ j, (X.proj z).2 ∈ Region.stratum j := ⟨_, last_eq_iff.1 rfl⟩
    obtain ⟨w, rfl, -⟩ := X.existsUnique_point j z hj
    rw [X.proj_point] at hj
    exact ⟨⟨j, w.1, w.2, fun l => ⟨Region.pos_of_mem_stratum hj l,
      ((X.isManifold j).mem_base w.2 l).2⟩⟩, rfl⟩

variable (X) in
/-- The space is the total space of its bundle. -/
def totalHomeomorph : X.toBundle.TotalSpace ≃ₜ X.Total :=
  (Equiv.ofBijective _ X.bijective_ofTotal).toHomeomorphOfContinuousClosed
    (continuous_totalSpace_iff.2 fun j =>
      (X.isProperMap_point j).continuous.congr fun w => (ofTotal_toTotal w).symm) fun C hC => by
    have h : ofTotal '' C = ⋃ j, X.point j '' {w | toTotal (X := X.toBundle) w ∈ C} := by
      refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨j, w, rfl⟩ := exists_toTotal_eq z
        exact mem_iUnion.2 ⟨j, w, hz, (ofTotal_toTotal w).symm⟩
      · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hy
        exact ⟨_, hw, ofTotal_toTotal w⟩
    exact h ▸ isClosed_iUnion_of_finite fun j =>
      (X.isProperMap_point j).isClosedMap _ (hC.preimage continuous_toTotal)

end UnzippedSpace

open WalledBundle UnzippedSpace

variable {P : ParameterSpace} {n : ℕ}

/-- The total space of a constructible bundle, with the unzips. -/
def WalledBundle.toUnzippedSpace (B : WalledBundle P n) : UnzippedSpace P n where
  Total := B.TotalSpace
  proj := base
  unzip := B.unzip
  isManifold := B.isManifold
  isFibreBundle := B.isFibreBundle
  point _ := toTotal
  isProperMap_point := B.isProperMap_toTotal
  proj_point _ := base_toTotal
  existsUnique_point j z hz := by
    obtain ⟨w, rfl⟩ := range_ofStratum.ge hz
    have hw : ∀ k, w.1.2.2 k ∈ Ioc 0 1 := w.2.2
    refine ⟨⟨w.1, w.2.1⟩, toTotal_eq_totalPoint (x := ⟨w.1, w.2.1⟩) hw, fun v hv => ?_⟩
    have hv' : ∀ k, v.1.2.2 k ∈ Ioc 0 1 := fun k => ⟨Region.pos_of_mem_stratum
      ((congrArg (fun b => b.2 ∈ Region.stratum j) ((base_toTotal v).symm.trans
        (congrArg base hv))).mpr hz) k, (mem_overCube v.2 k).2⟩
    have e := (toTotal_eq_totalPoint hv').symm.trans hv
    exact Subtype.ext (Subtype.mk.inj (eq_of_heq (Sigma.mk.inj e).2))
  exists_link i j h := ⟨B.link i j h, B.isLinkMap i j h, fun w hw =>
    toTotal_toUnzip (x := w) ⟨h, hw⟩⟩

/-- The same space, with its points replaced along a homeomorphism. -/
def UnzippedSpace.copy (X : UnzippedSpace P n) {T : Type} [TopologicalSpace T] (e : X.Total ≃ₜ T) :
    UnzippedSpace P n where
  Total := T
  proj := X.proj ∘ e.symm
  unzip := X.unzip
  isManifold := X.isManifold
  isFibreBundle := X.isFibreBundle
  point j := e ∘ X.point j
  isProperMap_point j := e.isProperMap.comp (X.isProperMap_point j)
  proj_point j w := (congrArg X.proj (e.symm_apply_apply _)).trans (X.proj_point j w)
  existsUnique_point j z hz := by
    simpa only [Function.comp_apply, e.eq_symm_apply.symm, eq_comm] using
      X.existsUnique_point j (e.symm z) hz
  exists_link i j h := ⟨X.link i j h, X.isLinkMap i j h, fun w hw =>
    congrArg e (X.point_link i j h w hw)⟩

/-- The bundle of the total space of a constructible bundle. -/
theorem WalledBundle.toBundle_copy (B : WalledBundle P n) {T : Type} [TopologicalSpace T]
    (e : B.TotalSpace ≃ₜ T) : (B.toUnzippedSpace.copy e).toBundle = B := by
  refine WalledBundle.ext rfl (heq_of_eq (funext fun i => funext fun j => funext fun h => ?_))
  let Y := B.toUnzippedSpace.copy e
  exact (Y.existsUnique_link h).unique ⟨(Y.isLinkMap i j h).eq_zero,
    (Y.isLinkMap i j h).continuousOn_map, fun w hw => ⟨_, Y.point_link i j h w hw⟩⟩
      ⟨(B.isLinkMap i j h).eq_zero, (B.isLinkMap i j h).continuousOn_map, fun w hw =>
        ⟨_, congrArg e (toTotal_toUnzip (x := w) ⟨h, hw⟩)⟩⟩

/-- **A constructible bundle is a space over the simplex with unzips of the closures of the
strata.**  Every such space is the total space of exactly one constructible bundle. -/
theorem UnzippedSpace.existsUnique_bundle (X : UnzippedSpace P n) :
    ∃! B : WalledBundle P n, ∃ e : B.TotalSpace ≃ₜ X.Total, B.toUnzippedSpace.copy e = X := by
  refine ⟨X.toBundle, ⟨X.totalHomeomorph, UnzippedSpace.ext rfl HEq.rfl (heq_of_eq (funext fun z =>
    ?_)) rfl (heq_of_eq (funext fun j => funext (ofTotal_toTotal (X := X))))⟩,
      fun B ⟨e, he⟩ => (B.toBundle_copy e).symm.trans (congrArg toBundle he)⟩
  exact (proj_ofTotal _).symm.trans (congrArg X.proj (X.totalHomeomorph.apply_symm_apply z))

end HigherFusion

end
