import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ConicallySmooth
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Product
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Stratified
import Canon.Lemmas.Topology.Conical.Folds.Basic

/-!
# Constructible bundles over the edge are open mapping cylinders

Let `X` be a constructible bundle over the 1-simplex, without parameters.  Its unzip over the end is
an open part of the product of the fibre over the end with the edge.  So the total space without its
end is the open mapping cylinder of a proper map to the fibre over the start, the link map, from an
open part of the fibre over the end.

## Main definitions

* `HigherFusion.WalledBundle.belowEnd`: the total space without the fibre over the end.
* `HigherFusion.WalledBundle.linkPart`: the part of the fibre over the end that goes to the start.
* `HigherFusion.WalledBundle.linkMap`: the link map on this part.

## Main results

* `HigherFusion.WalledBundle.isOpenCylinder`: the open mapping cylinder.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face)

/-- A family that is an open part of a product is homeomorphic to this part. -/
def FramedFamily.IsOpenProduct.homeomorph {P : ParameterSpace} {j : ℕ}
    {W : FramedFamily (P.prod (cube j))} {U : Set ((P.prod (cube j)).Points W.dim)}
    {f g : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ} (h : W.IsOpenProduct U f g) :
    W.space ≃ₜ (W.fibreProduct ∩ U : Set ((P.prod (cube j)).Points W.dim)) where
  toFun w := ⟨(f w.1, w.1.2), (h.fst w.1 w.2).1⟩
  invFun v := ⟨(g v.1, v.1.2), (h.snd v.1 v.2).1⟩
  left_inv w := Subtype.ext (Prod.ext (h.fst w.1 w.2).2.1 rfl)
  right_inv v := Subtype.ext (Prod.ext (h.snd v.1 v.2).2.1 rfl)
  continuous_toFun := (h.smooth_fst.continuousOn.domRestrict.prodMk
    (continuous_snd.comp' continuous_subtype_val)).subtype_mk _
  continuous_invFun := (h.smooth_snd.continuousOn.domRestrict.prodMk
    (continuous_snd.comp' continuous_subtype_val)).subtype_mk _

namespace WalledBundle

variable {P : ParameterSpace}

/-- A set in the total space is a neighbourhood of a point if this is so in all unzips. -/
theorem mem_nhds_of_forall {n : ℕ} {X : WalledBundle P n} {z : X.TotalSpace} {M : Set X.TotalSpace}
    (h : ∀ j, ∀ x : (X.unzip j).space, toTotal x = z → ∀ᶠ y in 𝓝 x, toTotal y ∈ M) : M ∈ 𝓝 z := by
  filter_upwards [eventually_all.2 fun j =>
    (X.isProperMap_toTotal j).isClosedMap.eventually_nhds_fiber z (h j)] with y hy
  obtain ⟨j, x, rfl⟩ := exists_toTotal_eq y
  exact hy j x rfl

variable (P) in
/-- The point `t` of the edge over the only parameter. -/
def edge (t : ℝ) : (P.prod (cube (1 : Fin 2))).Point := (P.retract 0, fun _ => t)

variable (P) in
/-- The start of the edge. -/
def start : (P.prod (cube (0 : Fin 2))).Point := (P.retract 0, fun _ => 0)

variable {X : WalledBundle P 1} {U : Set ((P.prod (cube (1 : Fin 2))).Points (X.unzip 1).dim)}
  {f g : (P.prod (cube (1 : Fin 2))).Points (X.unzip 1).dim → Fin (X.unzip 1).dim → ℝ}

/-- The points of the unzip over the start lie over the start. -/
theorem base_toTotal_zero (x : (X.unzip 0).space) : (base (toTotal x)).2.1 1 = 0 := by
  rw [base_toTotal]
  change Region.mass x.1.2.2 1 - Region.mass x.1.2.2 2 = 0
  rw [Region.mass_of_lt _ (k := 2) (by decide), Region.mass_of_lt _ (k := 1) (by decide), sub_self]

/-- The point of the edge under a point of the unzip over the end. -/
theorem base_toTotal_one (x : (X.unzip 1).space) :
    (base (toTotal x)).2.1 1 = x.1.2.2 (0 : Fin 1) := by
  rw [base_toTotal]
  change Region.mass x.1.2.2 1 - Region.mass x.1.2.2 2 = _
  rw [Region.mass_of_lt x.1.2.2 (k := 2) (by decide), sub_zero, Region.mass, Finset.prod_range_one]
  exact dif_pos (by decide)

/-- Off the start of the edge the open part of the product is the whole product. -/
theorem mem_part_iff (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g)
    {y : Fin (X.unzip 1).dim → ℝ} {t : ℝ} (ht : 0 < t) :
    (y, edge P t) ∈ ((X.unzip 1).withFrame 0).fibreProduct ∩ U ↔
      y ∈ (X.unzip 1).points (edge P 1) ∧ t ≤ 1 := by
  refine ⟨fun hy => ⟨hy.1.1, (hy.1.2 (0 : Fin 1)).2⟩, fun hy => ⟨⟨hy.1, fun _ => ?_⟩, ?_⟩⟩
  · exact ⟨ht.le, hy.2⟩
  · exact h.mem_of_overStratum _ fun _ => ⟨ht, hy.2⟩

variable (X) in
/-- The part of the total space over the edge without its end. -/
abbrev belowEnd : Set X.TotalSpace := {z | (base z).2.1 1 < 1}

/-- The points of the fibre over the start, in the total space. -/
def ofStart (x : (X.unzip 0).points (start P)) : X.belowEnd :=
  ⟨toTotal ⟨(x.1, start P), x.2⟩, by
    change (base _).2.1 1 < 1
    rw [base_toTotal_zero]
    exact one_pos⟩

/-- The points of the product of the fibre over the end with the open edge, in the total space. -/
def ofEdge (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g)
    (z : ((X.unzip 1).points (edge P 1) ×ˢ Ioo (0 : ℝ) 1 : Set ((Fin (X.unzip 1).dim → ℝ) × ℝ))) :
    X.belowEnd :=
  ⟨toTotal (h.homeomorph.symm ⟨(z.1.1, edge P z.1.2),
      (mem_part_iff h z.2.2.1).2 ⟨z.2.1, z.2.2.2.le⟩⟩), by
    change (base _).2.1 1 < 1
    rw [base_toTotal_one]
    exact z.2.2.2⟩

/-- The second coordinate is the point of the edge. -/
theorem base_ofEdge (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) (z) :
    (base (ofEdge h z).1).2.1 1 = z.1.2 := by
  rw [ofEdge, base_toTotal_one]
  rfl

/-- The product with the open edge maps continuously to the total space. -/
theorem continuous_ofEdge (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) :
    Continuous (ofEdge h) := by
  refine Continuous.subtype_mk (continuous_toTotal.comp' (h.homeomorph.symm.continuous.comp' ?_)) _
  refine Continuous.subtype_mk ((continuous_fst.comp' continuous_subtype_val).prodMk ?_) _
  exact continuous_const.prodMk (continuous_pi fun _ => continuous_snd.comp' continuous_subtype_val)

/-- The points of the fibre over the start lie over the start. -/
theorem base_ofStart (x : (X.unzip 0).points (start P)) : (base (ofStart x).1).2.1 1 = 0 :=
  base_toTotal_zero _

/-- The start of the edge lies on its face. -/
theorem edge_zero_mem : (edge P 0).2 ∈ face (0 : Fin 2) (1 : Fin 2) :=
  ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => rfl⟩

/-- The unzip over the start is a part of the total space. -/
theorem injective_toTotal_zero : Function.Injective (toTotal : (X.unzip 0).space → _) := by
  intro x y e
  have h (x : (X.unzip 0).space) : ∀ k, x.1.2.2 k ∈ Ioc 0 1 := fun k => Fin.elim0 k
  rw [toTotal_eq_totalPoint (h x), toTotal_eq_totalPoint (h y)] at e
  exact Subtype.ext (Subtype.mk.inj (eq_of_heq (Sigma.mk.inj e).2))

variable (X U) in
/-- The part of the fibre over the end that goes to the start. -/
def linkPart : Set (Fin (X.unzip 1).dim → ℝ) :=
  {y | (y, edge P 1) ∈ (X.unzip 1).space ∧ (y, edge P 0) ∈ U}

/-- It is the part over the start of the open part of the product. -/
theorem mem_linkPart_iff {y : Fin (X.unzip 1).dim → ℝ} :
    (y, edge P 0) ∈ ((X.unzip 1).withFrame 0).fibreProduct ∩ U ↔ y ∈ linkPart X U :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, edge_zero_mem.1⟩, h.2⟩⟩

variable (X U g) in
/-- The link map on this part, `0` elsewhere. -/
def linkMap : (Fin (X.unzip 1).dim → ℝ) → Fin (X.unzip 0).dim → ℝ :=
  (linkPart X U).indicator fun y => X.link 0 1 (Fin.zero_le 1) (g (y, edge P 0), edge P 0)

/-- The link map is the link map of the bundle. -/
theorem linkMap_of_mem {y : Fin (X.unzip 1).dim → ℝ} (hy : y ∈ linkPart X U) :
    linkMap X U g y = X.link 0 1 (Fin.zero_le 1) (g (y, edge P 0), edge P 0) :=
  indicator_of_mem hy fun y => X.link 0 1 (Fin.zero_le 1) (g (y, edge P 0), edge P 0)

variable [Subsingleton P.Point]

/-- Every point of the edge is `edge P t` for some `t`. -/
theorem eq_edge (b : (P.prod (cube (1 : Fin 2))).Point) : b = edge P (b.2 (0 : Fin 1)) :=
  Prod.ext (Subsingleton.elim _ _)
    (funext fun _ => congrArg b.2 (Subsingleton.elim (α := Fin 1) _ _))

/-- There is only one point at the start. -/
theorem eq_start (b : (P.prod (cube (0 : Fin 2))).Point) : b = start P :=
  Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim (α := Fin 0 → ℝ) _ _)

/-- A point over the open edge in terms of the product. -/
theorem exists_ofEdge_eq (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) (x : (X.unzip 1).space)
    (hx : x.1.2.2 (0 : Fin 1) ∈ Ioo 0 1) :
    ∃ hz, (ofEdge h ⟨(f x.1, x.1.2.2 (0 : Fin 1)), hz⟩).1 = toTotal x := by
  have e := eq_edge x.1.2
  have h1 : (f x.1, edge P (x.1.2.2 (0 : Fin 1))) ∈ _ := e ▸ (h.fst x.1 x.2).1
  refine ⟨⟨((mem_part_iff h hx.1).1 h1).1, hx⟩, congrArg toTotal ?_⟩
  exact h.homeomorph.symm_apply_eq.2 (Subtype.ext (Prod.ext rfl e.symm))

/-- Every point lies over the start or over the open edge. -/
theorem exists_eq_or (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) (z : X.belowEnd) :
    (∃ x, ofStart x = z) ∨ ∃ z', ofEdge h z' = z := by
  obtain ⟨⟨j, w, hw, hw'⟩, hz⟩ := z
  revert j
  refine Fin.forall_fin_two.2 ⟨fun w hw hw' hz => .inl ?_, fun w hw hw' hz => .inr ?_⟩
  · obtain ⟨y, b⟩ := w
    obtain rfl := eq_start b
    exact ⟨⟨y, hw⟩, Subtype.ext (toTotal_eq_totalPoint hw')⟩
  · have e := toTotal_eq_totalPoint (x := (⟨w, hw⟩ : (X.unzip 1).space)) hw'
    have hz : (base (totalPoint (⟨w, hw⟩ : (X.unzip 1).space) hw')).2.1 1 < 1 := hz
    rw [← e, base_toTotal_one] at hz
    obtain ⟨hz', h'⟩ := exists_ofEdge_eq h ⟨w, hw⟩ ⟨(hw' (0 : Fin 1)).1, hz⟩
    exact ⟨_, Subtype.ext (h'.trans e)⟩

/-- The fibre over the start is the complement of the part over the open edge. -/
theorem range_ofStart (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) :
    range (ofStart (X := X)) = (range (ofEdge h))ᶜ := by
  refine Set.ext fun z => ⟨?_, fun hz => (exists_eq_or h z).resolve_right hz⟩
  rintro ⟨x, rfl⟩ ⟨z, hz⟩
  have h1 := base_ofEdge h z
  rw [hz, base_ofStart] at h1
  exact z.2.2.1.ne h1

/-- The part over the open edge is the product with the fibre over the end. -/
theorem isOpenEmbedding_ofEdge (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) :
    IsOpenEmbedding (ofEdge h) := by
  refine ⟨.of_comp (continuous_ofEdge h) continuous_subtype_val ?_, ?_⟩
  · let k (z : ((X.unzip 1).points (edge P 1) ×ˢ Ioo (0 : ℝ) 1 :
        Set ((Fin (X.unzip 1).dim → ℝ) × ℝ))) :
        {w // w ∈ (X.unzip 1).space ∧ w.2 ∈ overStratum P (1 : Fin 2)} :=
      have hz := (mem_part_iff h z.2.2.1).2 ⟨z.2.1, z.2.2.2.le⟩
      ⟨(h.homeomorph.symm ⟨(z.1.1, edge P z.1.2), hz⟩).1, (h.homeomorph.symm ⟨_, hz⟩).2,
        fun _ => ⟨z.2.2.1, z.2.2.2.le⟩⟩
    have hk : IsEmbedding k := by
      refine .of_comp (g := fun w => (f w.1, w.1.2.2 (0 : Fin 1))) ?_ ?_ ?_
      · refine Continuous.subtype_mk (continuous_subtype_val.comp'
          (h.homeomorph.symm.continuous.comp' ?_)) _
        refine Continuous.subtype_mk ((continuous_fst.comp' continuous_subtype_val).prodMk ?_) _
        exact continuous_const.prodMk
          (continuous_pi fun _ => continuous_snd.comp' continuous_subtype_val)
      · refine (h.smooth_fst.continuousOn.comp_continuous continuous_subtype_val
          fun w => w.2.1).prodMk ?_
        exact (continuous_apply _).comp' (by fun_prop)
      · refine (congrArg IsEmbedding (funext fun z => ?_)).mp IsEmbedding.subtypeVal
        exact Prod.ext (h.snd _ ((mem_part_iff h z.2.2.1).2 ⟨z.2.1, z.2.2.2.le⟩)).2.1.symm rfl
    refine (congrArg IsEmbedding (funext fun z => ?_)).mp (isEmbedding_ofStratum.comp hk)
    exact (toTotal_eq_totalPoint (fun _ => ⟨z.2.2.1, z.2.2.2.le⟩)).symm
  · have hc : Continuous fun z : X.belowEnd => (base z.1).2.1 1 := (continuous_apply _).comp'
      (continuous_subtype_val.comp' (continuous_snd.comp' (continuous_base.comp'
        continuous_subtype_val)))
    refine (congrArg IsOpen (Set.ext fun z => ⟨fun hz => ?_, ?_⟩)).mp
      ((isOpen_Ioi (a := (0 : ℝ))).preimage hc)
    · refine (exists_eq_or h z).resolve_left ?_
      rintro ⟨x, rfl⟩
      exact (base_ofStart x).not_gt hz
    · rintro ⟨z, rfl⟩
      exact lt_of_lt_of_eq z.2.2.1 (base_ofEdge h z).symm

/-- The part of the fibre that goes to the start is the part of the unzip over the face. -/
def linkHomeomorph (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) :
    linkPart X U ≃ₜ X.overFace 0 1 where
  toFun y := ⟨h.homeomorph.symm ⟨(y.1, edge P 0), mem_linkPart_iff.2 y.2⟩, Fin.zero_le 1,
    edge_zero_mem⟩
  invFun x := ⟨f x.1.1, by
    have e : x.1.1.2 = edge P 0 := (eq_edge _).trans (congrArg _ (x.2.2.2 one_pos))
    exact mem_linkPart_iff.1 (e ▸ (h.fst x.1.1 x.1.2).1)⟩
  left_inv y := Subtype.ext (h.snd _ (mem_linkPart_iff.2 y.2)).2.1
  right_inv x := by
    have e : x.1.1.2 = edge P 0 := (eq_edge _).trans (congrArg _ (x.2.2.2 one_pos))
    refine Subtype.ext (h.homeomorph.symm_apply_eq.2 (Subtype.ext (Prod.ext rfl e.symm)))
  continuous_toFun := by
    refine Continuous.subtype_mk (h.homeomorph.symm.continuous.comp' ?_) _
    exact Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact h.smooth_fst.continuousOn.comp_continuous
      (continuous_subtype_val.comp' continuous_subtype_val) fun x => x.1.2

variable (X) in
/-- The fibre over the start is the whole unzip over the start. -/
def startHomeomorph : (X.unzip 0).points (start P) ≃ₜ (X.unzip 0).space where
  toFun x := ⟨(x.1, start P), x.2⟩
  invFun x := ⟨x.1.1, (congrArg (fun b => (x.1.1, b) ∈ (X.unzip 0).space) (eq_start x.1.2)).mp x.2⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl (eq_start x.1.2).symm)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The link map from the part of the fibre to the fibre over the start. -/
def linkFibre (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) (y : linkPart X U) :
    (X.unzip 0).points (start P) :=
  (startHomeomorph X).symm (X.toUnzip 0 1 (linkHomeomorph h y))

/-- This is the link map. -/
theorem linkFibre_val (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) (y : linkPart X U) :
    (linkFibre h y).1 = linkMap X U g y :=
  (linkMap_of_mem y.2).symm

/-- The link map is proper. -/
theorem isProperMap_linkFibre (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) :
    IsProperMap (linkFibre h) :=
  (startHomeomorph X).symm.isProperMap.comp
    (isProperMap_toUnzip.comp (linkHomeomorph h).isProperMap)

/-- The image of a point under the link map is the same point of the total space. -/
theorem ofStart_linkFibre (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) (y : linkPart X U) :
    (ofStart (linkFibre h y)).1 =
      toTotal (h.homeomorph.symm ⟨(y.1, edge P 0), mem_linkPart_iff.2 y.2⟩) :=
  (congrArg toTotal ((startHomeomorph X).apply_symm_apply _)).trans
    (toTotal_toUnzip (linkHomeomorph h y).2)

/-- A point over the start in terms of the link map. -/
theorem exists_ofStart_eq (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g)
    (x : (X.unzip 1).space) (hx : x.1.2.2 (0 : Fin 1) = 0) :
    ∃ hy : f x.1 ∈ linkPart X U, (ofStart (linkFibre h ⟨f x.1, hy⟩)).1 = toTotal x := by
  have e : x.1.2 = edge P 0 := (eq_edge _).trans (congrArg _ hx)
  have hy : (f x.1, edge P 0) ∈ ((X.unzip 1).withFrame 0).fibreProduct ∩ U :=
    e ▸ (h.fst x.1 x.2).1
  refine ⟨mem_linkPart_iff.1 hy, (ofStart_linkFibre h _).trans (congrArg toTotal ?_)⟩
  exact h.homeomorph.symm_apply_eq.2 (Subtype.ext (Prod.ext rfl e.symm))

/-- **The total space over the edge without its end is the open mapping cylinder of the link map.**
-/
theorem isOpenCylinder (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) :
    Topology.Fold.IsOpenCylinder ((X.unzip 0).points (start P)) ((X.unzip 1).points (edge P 1))
      (linkPart X U) (linkMap X U g) (ofStart (X := X)) (ofEdge h) where
  isOpenEmbedding := isOpenEmbedding_ofEdge h
  injective x y e := (startHomeomorph X).injective (injective_toTotal_zero (congrArg Subtype.val e))
  range_eq := range_ofStart h
  hasBasis x := by
    refine ⟨fun T => ⟨fun hT => ?_, fun ⟨O, hO, hOT⟩ => mem_of_superset ?_ hOT⟩⟩
    · have hc : Continuous (ofStart (X := X)) := by
        exact Continuous.subtype_mk (continuous_toTotal.comp' (startHomeomorph X).continuous) _
      obtain ⟨O, hO, hOT⟩ := (mem_nhds_subtype _ _ _).1 (hc.continuousAt.preimage_mem_nhds hT)
      have H := ((isProperMap_linkFibre h).prodMap
        (isProperMap_id (X := ℝ))).isClosedMap.eventually_nhds_fiber (x, 0)
          (p := fun z => ∀ hz, ofEdge h ⟨(z.1.1, z.2), hz⟩ ∈ T) ?_
      · obtain ⟨O', hO', I, hI, H⟩ := mem_nhds_prod_iff.1 H
        obtain ⟨O'', hO'', hO'⟩ := (mem_nhds_subtype _ _ _).1 hO'
        obtain ⟨ε, hε, hI⟩ := Metric.mem_nhds_iff.1 hI
        refine ⟨(O ∩ O'', ε), ⟨inter_mem hO hO'', hε⟩, union_subset ?_ ?_⟩
        · rintro _ ⟨y, hy, rfl⟩
          exact hOT hy.1
        · rintro _ ⟨z, hz, rfl⟩
          refine H (a := (linkFibre h ⟨z.1.1, hz.1⟩, z.1.2)) ⟨hO' ?_, hI ?_⟩
            (⟨z.1.1, hz.1⟩, z.1.2) rfl z.2
          · exact (congrArg (· ∈ O'') (linkFibre_val h ⟨z.1.1, hz.1⟩)).mpr hz.2.1.2
          rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos z.2.2.1]
          exact hz.2.2
      · rintro ⟨y, t⟩ e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e : (linkFibre h y, t) = (x, 0))
        obtain ⟨T', hT', hT⟩ := (mem_nhds_subtype _ _ _).1 hT
        rw [ofStart_linkFibre] at hT'
        obtain ⟨V, hV, hVT⟩ := (mem_nhds_subtype _ _ _).1
          ((continuous_toTotal.comp' h.homeomorph.symm.continuous).continuousAt hT')
        have hc : Continuous fun z : linkPart X U × ℝ => (z.1.1, edge P z.2) :=
          (by fun_prop : Continuous fun z : linkPart X U × ℝ => z.1.1).prodMk
            (continuous_const.prodMk (continuous_pi fun _ => continuous_snd))
        filter_upwards [hc.continuousAt hV] with z hz hz'
        exact hT (hVT (a := ⟨_, (mem_part_iff h hz'.2.1).2 ⟨hz'.1, hz'.2.2.le⟩⟩) hz)
    · refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (mem_nhds_of_forall (M := {z | ∀ hz, (⟨z, hz⟩ : X.belowEnd) ∈ _})
          (Fin.forall_fin_two.2 ⟨fun y hy => ?_, fun y hy => ?_⟩))) fun z hz => hz z.2
      · obtain rfl := injective_toTotal_zero hy
        have hc : Continuous fun y : (X.unzip 0).space => y.1.1 := by fun_prop
        filter_upwards [hc.continuousAt hO.1] with y hy hy'
        exact .inl ⟨(startHomeomorph X).symm y, hy, Subtype.ext
          (congrArg toTotal ((startHomeomorph X).apply_symm_apply y))⟩
      · have h0 : y.1.2.2 (0 : Fin 1) = 0 := by
          rw [← base_toTotal_one, hy]
          exact base_ofStart x
        obtain ⟨hy', e⟩ := exists_ofStart_eq h y h0
        have ex : linkFibre h ⟨f y.1, hy'⟩ = x :=
          (startHomeomorph X).injective (injective_toTotal_zero (e.trans hy))
        have hO' : {z : (X.unzip 0).points (start P) | z.1 ∈ O.1} ∈ 𝓝 (linkFibre h ⟨f y.1, hy'⟩) :=
          ex ▸ continuous_subtype_val.continuousAt hO.1
        obtain ⟨V, hV, hVO⟩ := (mem_nhds_subtype _ _ _).1
          ((isProperMap_linkFibre h).continuous.continuousAt hO')
        have hf : Continuous fun z : (X.unzip 1).space => f z.1 :=
          h.smooth_fst.continuousOn.domRestrict
        have ht : Continuous fun z : (X.unzip 1).space => z.1.2.2 (0 : Fin 1) :=
          (continuous_apply _).comp' (by fun_prop)
        filter_upwards [hf.continuousAt hV, (hf.prodMk continuous_const).continuousAt.eventually
          (h.isOpen.mem_nhds hy'.2), ht.continuousAt.eventually_lt_const (h0.trans_lt hO.2)]
          with z h1 h2 h3 hz
        rcases (mem_overCube z.2 (0 : Fin 1)).1.eq_or_lt with h4 | h4
        · obtain ⟨h5, h6⟩ := exists_ofStart_eq h z h4.symm
          exact .inl ⟨_, hVO (a := ⟨_, h5⟩) h1, Subtype.ext h6⟩
        · have h5 : f z.1 ∈ linkPart X U := by
            refine ⟨?_, h2⟩
            exact (congrArg (fun p => (f z.1, p, 1) ∈ (X.unzip 1).space)
              (Subsingleton.elim z.1.2.1 (P.retract 0))).mp (h.fst z.1 z.2).1.1.1
          obtain ⟨h6, h7⟩ := exists_ofEdge_eq h z ⟨h4, (base_toTotal_one z).symm.trans_lt hz⟩
          exact .inr ⟨⟨_, h6⟩, ⟨h5, (congrArg (· ∈ O.1) (linkFibre_val h ⟨_, h5⟩)).mp
            (hVO (a := ⟨_, h5⟩) h1), h3⟩, Subtype.ext h7⟩

end WalledBundle

end HigherFusion
