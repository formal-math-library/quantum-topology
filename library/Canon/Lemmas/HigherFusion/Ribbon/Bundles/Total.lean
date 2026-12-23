import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Sections
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.UnframedOperators
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators
import Canon.Lemmas.HigherFusion.Ribbon.Strata.UnzippedSimplex
import Canon.Lemmas.Topology.ProperPieces
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The total space of a constructible bundle

The total space of a constructible bundle over the simplex consists of the fibres over the points of
the strata.  The unzip of the closure of every stratum maps to it, a point to its image in the unzip
of the stratum over which it lies.  There is exactly one topology for which these maps are proper,
the quotient topology.  The total space is separated, it maps continuously to the parameters and the
simplex, and over every stratum it is the part of the unzip over the open cube.

## Main definitions

* `HigherFusion.WalledBundle.TotalSpace`: the total space.
* `HigherFusion.WalledBundle.toTotal`: the maps of the unzips.
* `HigherFusion.WalledBundle.base`: the projection.

## Main results

* `HigherFusion.WalledBundle.isProperMap_toTotal`,
  `HigherFusion.WalledBundle.eq_of_isProperMap`: the topology.
* `HigherFusion.WalledBundle.isEmbedding_ofStratum`: the strata.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

/-- The parameters are first countable. -/
theorem ParameterSpace.firstCountableTopology (P : ParameterSpace) :
    FirstCountableTopology P.Point :=
  (Function.LeftInverse.isEmbedding P.retract_vec P.continuous_retract
    P.continuous_vec).isInducing.firstCountableTopology

namespace WalledBundle

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace} {n : ℕ} {X : WalledBundle P n} {i j k : Fin (n + 1)}

variable (X) in
/-- The total space of a constructible bundle over the simplex: over the stratum `j`, the part of
the cube where no coordinate is zero, it consists of the points of the unzip `j`. -/
def TotalSpace : Type :=
  Σ j : Fin (n + 1), {w : (P.prod (cube j)).Points (X.unzip j).dim // w ∈ (X.unzip j).space ∧
    ∀ k, w.2.2 k ∈ Ioc 0 1}

variable (X) in
/-- The part of the unzip `j` over the face towards the stratum `i`. -/
def overFace (i j : Fin (n + 1)) : Set (X.unzip j).space := {w | i ≤ j ∧ w.1.2.2 ∈ face i j}

variable (X) in
/-- The image in the unzip `i` of a point over the face towards the stratum `i`. -/
def toUnzip (i j : Fin (n + 1)) (w : X.overFace i j) : (X.unzip i).space :=
  ⟨(X.link i j w.2.1 w.1, w.1.1.2.1, lower w.2.1 w.1.1.2.2),
    (X.isLinkMap i j w.2.1).mapsTo w.1 w.1.2 w.2.2⟩

/-- The point of the total space of a point of an unzip that lies over the open cube. -/
def totalPoint (y : (X.unzip i).space) (hy : ∀ k, y.1.2.2 k ∈ Ioc 0 1) : X.TotalSpace :=
  ⟨i, y.1, y.2, hy⟩

/-- A point of an unzip has its image in the unzip of the stratum over which it lies. -/
theorem exists_toUnzip (x : (X.unzip j).space) :
    ∃ i, ∃ h : x ∈ X.overFace i j, ∀ k, (X.toUnzip i j ⟨x, h⟩).1.2.2 k ∈ Ioc 0 1 := by
  have hx : ∀ k, x.1.2.2 k ∈ Icc 0 1 := mem_overCube x.2
  obtain ⟨i, hi, hm⟩ := WellFounded.has_min (r := ((· < ·) : Fin (n + 1) → Fin (n + 1) → Prop))
    wellFounded_lt {i | x ∈ X.overFace i j} ⟨j, le_rfl, hx, fun h => absurd h (lt_irrefl _)⟩
  refine ⟨i, hi, fun k => ⟨lt_of_le_of_ne (hx _).1 fun h => ?_, (hx _).2⟩⟩
  refine hm ⟨k, k.2.trans i.2⟩ ⟨(Fin.mk_le_of_le_val k.2.le).trans hi.1, hx, fun _ => h.symm⟩ k.2

/-- The stratum over which a point lies is unique. -/
theorem eq_of_toUnzip_mem {x : (X.unzip j).space} {i i' : Fin (n + 1)} (h : x ∈ X.overFace i j)
    (h' : x ∈ X.overFace i' j) (hg : ∀ k, (X.toUnzip i j ⟨x, h⟩).1.2.2 k ∈ Ioc 0 1)
    (hg' : ∀ k, (X.toUnzip i' j ⟨x, h'⟩).1.2.2 k ∈ Ioc 0 1) : i = i' := by
  rcases lt_trichotomy i i' with hi | hi | hi
  · exact absurd (h.2.2 (lt_of_lt_of_le hi h'.1)) (ne_of_gt (hg' ⟨i, hi⟩).1)
  · exact hi
  · exact absurd (h'.2.2 (lt_of_lt_of_le hi h.1)) (ne_of_gt (hg ⟨i', hi⟩).1)

/-- The point of the total space under a point of an unzip. -/
def toTotal (x : (X.unzip j).space) : X.TotalSpace :=
  totalPoint (X.toUnzip _ j ⟨x, (exists_toUnzip x).choose_spec.choose⟩)
    (exists_toUnzip x).choose_spec.choose_spec

/-- The point of the total space under a point that lies over the stratum `i`. -/
theorem toTotal_eq {x : (X.unzip j).space} {i : Fin (n + 1)} (h : x ∈ X.overFace i j)
    (hg : ∀ k, (X.toUnzip i j ⟨x, h⟩).1.2.2 k ∈ Ioc 0 1) : toTotal x = totalPoint _ hg := by
  have H : ∀ (i' : Fin (n + 1)) (h' : x ∈ X.overFace i' j)
      (hg' : ∀ k, (X.toUnzip i' j ⟨x, h'⟩).1.2.2 k ∈ Ioc 0 1),
        totalPoint _ hg' = totalPoint _ hg := by
    intro i' h' hg'
    obtain rfl := eq_of_toUnzip_mem h' h hg' hg
    rfl
  exact H _ _ (exists_toUnzip x).choose_spec.choose_spec

/-- A point of an unzip over the open cube is a point of the total space. -/
theorem toTotal_eq_totalPoint {x : (X.unzip j).space} (hx : ∀ k, x.1.2.2 k ∈ Ioc 0 1) :
    toTotal x = totalPoint x hx := by
  have h : x ∈ X.overFace j j := ⟨le_rfl, mem_overCube x.2, fun h => absurd h (lt_irrefl _)⟩
  have e : X.toUnzip j j ⟨x, h⟩ = x := Subtype.ext (Prod.ext (X.refl j x x.2) rfl)
  have H : ∀ (y : (X.unzip j).space) (hy : ∀ k, y.1.2.2 k ∈ Ioc 0 1), y = x →
      totalPoint y hy = totalPoint x hx := by
    rintro _ _ rfl
    rfl
  exact (toTotal_eq h (e.symm ▸ hx)).trans (H _ _ e)

/-- The total space has the quotient topology of the unzips. -/
instance : TopologicalSpace X.TotalSpace :=
  .coinduced (fun z : Σ j, (X.unzip j).space => toTotal z.2) inferInstance

/-- A map of the total space is continuous if it is so on every unzip. -/
theorem continuous_totalSpace_iff {Y : Type*} [TopologicalSpace Y] {f : X.TotalSpace → Y} :
    Continuous f ↔ ∀ j, Continuous fun x : (X.unzip j).space => f (toTotal x) :=
  continuous_coinduced_dom.trans continuous_sigma_iff

/-- The unzips map continuously to the total space. -/
theorem continuous_toTotal : Continuous (toTotal : (X.unzip j).space → X.TotalSpace) :=
  continuous_totalSpace_iff.1 continuous_id j

/-- The projection to the parameters and the simplex. -/
def base (z : X.TotalSpace) : P.Point × stdSimplex ℝ (Fin (n + 1)) :=
  (z.2.1.2.1, Region.cubeStratum z.1 ⟨z.2.1.2.2, z.2.2.2⟩)

variable (X i j) in
/-- The points over a face that have their images over the stratum are dense. -/
theorem dense_overFace :
    Dense {x : X.overFace i j | ∀ k, (X.toUnzip i j x).1.2.2 k ∈ Ioc 0 1} := by
  rintro ⟨⟨w, hw⟩, hij, hi⟩
  obtain ⟨y, hy, hyW⟩ := (X.isManifold j).exists_tendsto_pos hw i
  refine closure_subtype.2 (closure_subtype.2 (mem_closure_of_tendsto hy ?_))
  filter_upwards [hyW] with ε ⟨h, hl⟩
  have hu : ∀ k, (y ε).2.2 k ∈ Icc 0 1 := mem_overCube h
  exact ⟨⟨_, h⟩, ⟨⟨⟨_, h⟩, hij, hu, fun h => ((hl _).2 le_rfl).trans (hi.2 h)⟩,
    fun k => ⟨(hl _).1 k.2, (hu _).2⟩, rfl⟩, rfl⟩

/-- The map of a face of an unzip to a lower unzip is continuous. -/
theorem continuous_toUnzip : Continuous (X.toUnzip i j) := by
  by_cases h : i ≤ j
  swap
  · have : IsEmpty (X.overFace i j) := ⟨fun x => h x.2.1⟩
    exact continuous_of_const fun x => isEmptyElim x
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk (by fun_prop) ?_)) _
  · exact (X.isLinkMap i j h).continuousOn_map.comp_continuous
      (continuous_subtype_val.comp' continuous_subtype_val) fun w => ⟨w.1.2, w.2.2⟩
  · have hl : Continuous (lower h : (Fin j → ℝ) → _) := continuous_pi fun k => continuous_apply _
    exact hl.comp' (by fun_prop)

/-- The map of a face of an unzip to a lower unzip is proper. -/
theorem isProperMap_toUnzip : IsProperMap (X.toUnzip i j) := by
  have := P.t2Space
  have := P.firstCountableTopology
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_toUnzip, fun K hK => ?_⟩
  by_cases h : i ≤ j
  swap
  · have : IsEmpty (X.overFace i j) := ⟨fun x => h x.2.1⟩
    exact (Set.eq_empty_of_isEmpty (X.toUnzip i j ⁻¹' K)) ▸ isCompact_empty
  have hl : Continuous (lower h : (Fin j → ℝ) → _) := continuous_pi fun k => continuous_apply _
  have hK := hK.image continuous_subtype_val
  let r : (P.prod (cube j)).Points (X.unzip i).dim → (P.prod (cube i)).Points (X.unzip i).dim :=
    fun z => (z.1, z.2.1, lower h z.2.2)
  have hr : Continuous r := by
    exact continuous_fst.prodMk ((continuous_fst.comp' continuous_snd).prodMk
      (hl.comp' (continuous_snd.comp' continuous_snd)))
  have hF : IsCompact (face i j) := by
    refine (isCompact_univ_pi fun _ : Fin j => isCompact_Icc (a := (0 : ℝ)) (b := 1))
      |>.of_isClosed_subset (Region.isClosed_face i j) fun u hu k _ => hu.1 k
  have hK' : IsCompact (r ⁻¹' (Subtype.val '' K) ∩ {z | z.2.2 ∈ face i j}) := by
    refine ((hK.image continuous_fst).prod ((hK.image (continuous_fst.comp' continuous_snd)).prod
      hF)).of_isClosed_subset ((hK.isClosed.preimage hr).inter
        ((Region.isClosed_face i j).preimage (continuous_snd.comp' continuous_snd))) ?_
    intro z hz
    exact ⟨⟨_, hz.1, rfl⟩, ⟨_, hz.1, rfl⟩, hz.2⟩
  have H := (X.isLinkMap i j h).proper _ (fun z hz => ⟨?_, hz.2⟩) hK'
  · refine (Subtype.isCompact_iff.2 (Subtype.isCompact_iff.2 ?_))
    refine (congrArg IsCompact (Set.ext fun w => ⟨fun hw => ?_, ?_⟩)).mp H
    · obtain ⟨⟨k, hk, e⟩, hw'⟩ := hw.2.2
      have e : k = X.toUnzip i j ⟨⟨w, hw.1⟩, h, hw.2.1⟩ := Subtype.ext e
      exact ⟨⟨w, hw.1⟩, ⟨⟨⟨w, hw.1⟩, h, hw.2.1⟩, (congrArg (· ∈ K) e).mp hk, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w.1.2, w.2.2, ⟨_, hw, rfl⟩, w.2.2⟩
  · obtain ⟨k, hk, e⟩ := hz.1
    exact (congrArg (· ∈ (X.unzip i).space) e).mp k.2

/-- Points of the unzips and their images have the same point in the total space. -/
theorem toTotal_toUnzip {x : (X.unzip j).space} (h : x ∈ X.overFace i j) :
    toTotal (X.toUnzip i j ⟨x, h⟩) = toTotal x := by
  obtain ⟨i', h', hg⟩ := exists_toUnzip (X.toUnzip i j ⟨x, h⟩)
  have hx : x ∈ X.overFace i' j := by
    refine ⟨h'.1.trans h.1, h.2.1, fun hi => ?_⟩
    rcases h'.1.lt_or_eq with hlt | rfl
    · exact h'.2.2 hlt
    · exact h.2.2 hi
  have e : X.toUnzip i' i ⟨X.toUnzip i j ⟨x, h⟩, h'⟩ = X.toUnzip i' j ⟨x, hx⟩ :=
    Subtype.ext (Prod.ext (X.trans i' i j h'.1 h.1 x x.2 hx.2 h.2) rfl)
  rw [toTotal_eq h' hg]
  generalize X.toUnzip i' i ⟨X.toUnzip i j ⟨x, h⟩, h'⟩ = y at hg e
  subst e
  exact (toTotal_eq hx hg).symm

/-- Points of two unzips have the same point in the total space if and only if they have the same
image in a third one. -/
theorem toTotal_eq_toTotal_iff {x : (X.unzip j).space} {y : (X.unzip k).space} :
    toTotal x = toTotal y ↔ ∃ i, ∃ (hx : x ∈ X.overFace i j) (hy : y ∈ X.overFace i k),
      X.toUnzip i j ⟨x, hx⟩ = X.toUnzip i k ⟨y, hy⟩ := by
  refine ⟨fun h => ?_, fun ⟨i, hx, hy, h⟩ => ?_⟩
  · obtain ⟨i, hx, hgx⟩ := exists_toUnzip x
    obtain ⟨i', hy, hgy⟩ := exists_toUnzip y
    rw [toTotal_eq hx hgx, toTotal_eq hy hgy] at h
    obtain rfl : i = i' := congrArg Sigma.fst h
    exact ⟨i, hx, hy, Subtype.ext (Subtype.mk.inj (eq_of_heq (Sigma.mk.inj h).2))⟩
  · rw [← toTotal_toUnzip hx, h, toTotal_toUnzip hy]

/-- Every point of the total space lies under a point of an unzip. -/
theorem exists_toTotal_eq (z : X.TotalSpace) : ∃ j, ∃ x : (X.unzip j).space, toTotal x = z :=
  ⟨z.1, ⟨z.2, z.2.2.1⟩, toTotal_eq_totalPoint z.2.2.2⟩

variable (X i j) in
/-- The faces of an unzip are closed. -/
theorem isClosed_overFace : IsClosed (X.overFace i j) := by
  by_cases h : i ≤ j
  · have hu : Continuous fun x : (X.unzip j).space => x.1.2.2 := by fun_prop
    refine Eq.mpr (congrArg IsClosed (Set.ext fun x => ?_)) ((Region.isClosed_face i j).preimage hu)
    exact and_iff_right h
  · exact Eq.mpr (congrArg IsClosed (Set.eq_empty_of_forall_notMem fun x hx => h hx.1))
      isClosed_empty

variable (X j) in
/-- **The unzips map properly to the total space.** -/
theorem isProperMap_toTotal : IsProperMap (toTotal : (X.unzip j).space → X.TotalSpace) :=
  isProperMap_coinduced exists_toTotal_eq X.isClosed_overFace (fun _ _ => isProperMap_toUnzip)
    (fun _ _ _ _ => toTotal_eq_toTotal_iff) j

/-- There is no other topology for which the unzips map properly to the total space. -/
theorem eq_of_isProperMap {τ : TopologicalSpace X.TotalSpace}
    (h : ∀ j, @IsProperMap (X.unzip j).space X.TotalSpace _ τ toTotal) :
    τ = instTopologicalSpaceTotalSpace :=
  eq_coinduced_of_isProperMap h exists_toTotal_eq

/-- The total space is separated. -/
instance : T2Space X.TotalSpace := by
  have := P.t2Space
  exact t2Space_of_isProperMap X.isProperMap_toTotal exists_toTotal_eq

/-- The projection on the unzips. -/
theorem base_toTotal (x : (X.unzip j).space) :
    base (toTotal x) = (x.1.2.1, Region.simplexPoint j ⟨x.1.2.2, mem_overCube x.2⟩) := by
  obtain ⟨i, h, hg⟩ := exists_toUnzip x
  rw [toTotal_eq h hg]
  refine Prod.ext rfl (Subtype.ext (funext fun k => ?_))
  have e := Region.mass_lower h.1 h.2
  exact congrArg₂ (· - ·) (congrFun e k) (congrFun e (k + 1))

/-- The projection of the total space is continuous. -/
theorem continuous_base : Continuous (base : X.TotalSpace → _) := by
  refine continuous_totalSpace_iff.2 fun j => ?_
  simp only [base_toTotal]
  refine Continuous.prodMk (by fun_prop) ((Region.continuous_simplexPoint j).comp' ?_)
  exact Continuous.subtype_mk (by fun_prop) _

variable (X j) in
/-- The points of the total space over the stratum `j`. -/
def ofStratum (w : {w // w ∈ (X.unzip j).space ∧ w.2 ∈ overStratum P j}) : X.TotalSpace :=
  ⟨j, w.1, w.2⟩

/-- All points over the stratum `j` are of this kind. -/
theorem range_ofStratum : range (X.ofStratum j) = {z | (base z).2 ∈ Region.stratum j} := by
  refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
  · rintro ⟨w, rfl⟩
    exact (Region.cubeStratum j ⟨w.1.2.2, w.2.2⟩).2
  · obtain ⟨i, w, hw⟩ := z
    obtain rfl : i = j := Region.eq_of_mem_stratum (Region.cubeStratum i ⟨w.2.2, hw.2⟩).2 hz
    exact ⟨⟨w, hw⟩, rfl⟩

/-- Over every stratum the total space is the part of the unzip over the open cube. -/
theorem isEmbedding_ofStratum : IsEmbedding (X.ofStratum j) := by
  let S : Set X.TotalSpace := {z | (base z).2 ∈ Region.stratum j}
  have hu : ∀ x : (toTotal ⁻¹' S : Set (X.unzip j).space), ∀ k, x.1.1.2.2 k ∈ Ioc 0 1 :=
    fun x k => by
      have hx : (base (toTotal x.1)).2 ∈ Region.stratum j := x.2
      rw [base_toTotal] at hx
      exact ⟨Region.pos_of_mem_stratum hx k, (mem_overCube x.1.2 k).2⟩
  have hi : InjOn toTotal (toTotal ⁻¹' S : Set (X.unzip j).space) := fun x hx y hy h => by
    rw [toTotal_eq_totalPoint (hu ⟨x, hx⟩), toTotal_eq_totalPoint (hu ⟨y, hy⟩)] at h
    exact Subtype.ext (Subtype.mk.inj (eq_of_heq (Sigma.mk.inj h).2))
  have hf (w : {w // w ∈ (X.unzip j).space ∧ w.2 ∈ overStratum P j}) :
      toTotal ⟨w.1, w.2.1⟩ = X.ofStratum j w :=
    toTotal_eq_totalPoint (x := ⟨w.1, w.2.1⟩) w.2.2
  let e (w : {w // w ∈ (X.unzip j).space ∧ w.2 ∈ overStratum P j}) :
      (toTotal ⁻¹' S : Set (X.unzip j).space) :=
    ⟨⟨w.1, w.2.1⟩, (congrArg (· ∈ S) (hf w)).mpr (range_ofStratum.le ⟨w, rfl⟩)⟩
  have he : IsEmbedding e := by
    refine Function.LeftInverse.isEmbedding (f := fun x => ⟨x.1.1, x.1.2, hu x⟩)
      (fun _ => rfl) ?_ ?_ <;> fun_prop
  exact (congrArg IsEmbedding (funext hf)).mp ((isEmbedding_of_isProperMap
    (X.isProperMap_toTotal j) hi).comp he)

end WalledBundle

end HigherFusion

end
