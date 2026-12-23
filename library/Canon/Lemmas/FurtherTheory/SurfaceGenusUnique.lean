/-
A space is a surface of at most one genus.
-/
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.Lemmas.ContinuousLog.Double
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Genus
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.TypeGenus
import Mathlib.Topology.TietzeExtension


/-!
# The genus of a surface with boundary is unique

`Surface.HasGenus S g` says that `S` is homeomorphic to the closed surface of genus `g` without
finitely many open discs, the closed discs being topologically embedded and disjoint.  We show
that `g` is then determined by `S`.  No flattening of the rims is needed: the rim points are the
points of `S` that are not planar, and the nowhere vanishing functions on `S` which have a
logarithm on this set, modulo exponentials, are those of the closed surface, which form a free
group of rank `2 g`.

## Main results

* `FurtherTheory.SurfaceGenus.not_isPlanarAt_iff`: the rim is the set of non-planar points.
* `FurtherTheory.SurfaceGenus.hasGenus_unique`: a space has at most one genus.
* `FurtherTheory.SurfaceGenus.genus_eq`: `Surface.genus S = g` when `S` has genus `g`.
-/

open Set Metric Topology ContinuousLog
open Canon.Skein (Disc ClosedSurface BorderedSurface toDisc)
open StableMappingClass.Moduli.PolygonModel (isOfType_closedSurface)

noncomputable section

namespace FurtherTheory.SurfaceGenus

variable (B : BorderedSurface)

/-- The union of the closed discs of a bordered polygon model. -/
def discs : Set (ClosedSurface B.genus) := ⋃ i, range (B.hole i)

/-- The points that the bordered polygon model keeps. -/
def kept : Set (ClosedSurface B.genus) :=
  {x | ∀ i (z : Disc), ‖(z : ℂ)‖ < 1 → B.hole i z ≠ x}

/-- The rims of the closed discs. -/
def rims : Set (ClosedSurface B.genus) := ⋃ i, B.hole i '' {z | ‖(z : ℂ)‖ = 1}

/-- The polygon model is compact. -/
theorem compactSpace_closedSurface (g : ℕ) : CompactSpace (ClosedSurface g) :=
  (isOfType_closedSurface g).compactSpace

/-- The polygon model is a Hausdorff space. -/
theorem t2Space_closedSurface (g : ℕ) : T2Space (ClosedSurface g) := by
  obtain ⟨-, ⟨e⟩⟩ := (isOfType_closedSurface g).homeomorph_standard_of_isPlanarAt
    (isOfType_closedSurface g).isPlanarAt_of_closed
  exact e.symm.t2Space

/-- The rim of a disc is the common part of the disc and the kept points. -/
theorem kept_inter_range (i : Fin B.holes) :
    kept B ∩ range (B.hole i) = B.hole i '' {z | ‖(z : ℂ)‖ = 1} := by
  ext x
  constructor
  · rintro ⟨hx, z, rfl⟩
    refine ⟨z, (le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun h => hx i z h rfl)), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun j w hw h => ?_, z, rfl⟩
    rcases eq_or_ne j i with rfl | hji
    · rw [(B.isEmbedding_hole _).injective h] at hw
      exact hw.ne hz
    · exact (B.pairwise_disjoint_hole hji).le_bot ⟨mem_range_self w, h ▸ mem_range_self z⟩

/-- The kept points and the closed discs cover the closed surface. -/
theorem kept_union_discs : kept B ∪ discs B = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ kept B
  · exact Or.inl hx
  · simp only [kept, mem_ofPred_eq, not_forall, exists_prop, not_ne_iff] at hx
    obtain ⟨i, z, -, rfl⟩ := hx
    exact Or.inr (mem_iUnion.2 ⟨i, mem_range_self z⟩)

/-- The common part of the kept points and the closed discs is the union of the rims. -/
theorem kept_inter_discs : kept B ∩ discs B = rims B := by
  rw [discs, inter_iUnion]
  exact iUnion_congr (kept_inter_range B)

/-- Each closed disc is compact. -/
theorem isCompact_range_hole (i : Fin B.holes) : IsCompact (range (B.hole i)) :=
  isCompact_range (B.isEmbedding_hole i).continuous

/-- Each rim is compact. -/
theorem isCompact_rim (i : Fin B.holes) :
    IsCompact (B.hole i '' {z | ‖(z : ℂ)‖ = 1}) :=
  ((isClosed_eq (continuous_subtype_val.norm) continuous_const).isCompact).image
    (B.isEmbedding_hole i).continuous

/-- The clamp `toDisc` is continuous. -/
theorem continuous_toDisc : Continuous toDisc :=
  (continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
    fun _ => Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (le_max_left _ _)).ne').subtype_mk _

/-- The clamp `toDisc` fixes the closed disc. -/
theorem toDisc_coe (z : Disc) : toDisc (z : ℂ) = z :=
  Subtype.ext (by simp [toDisc, max_eq_left (mem_closedBall_zero_iff.1 z.2)])

/-- The open part of a closed disc is open in the closed surface, by invariance of domain. -/
theorem isOpen_hole_image_ball (i : Fin B.holes) :
    IsOpen (B.hole i '' {z | ‖(z : ℂ)‖ < 1}) := by
  have : T2Space (ClosedSurface B.genus) := t2Space_closedSurface _
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := hx
  let T := {w : Disc | ‖(w : ℂ)‖ < 1}
  have hplanar : Surface.IsPlanarAt (⟨B.hole i z, z, hz, rfl⟩ : ↥(B.hole i '' T)) := by
    let e : T ≃ₜ ↥(B.hole i '' T) :=
      ((B.isEmbedding_hole i).comp IsEmbedding.subtypeVal).toHomeomorph.trans
        (Homeomorph.setCongr (by ext; simp [T]))
    have he : e ⟨z, hz⟩ = (⟨B.hole i z, z, hz, rfl⟩ : ↥(B.hole i '' T)) := Subtype.ext rfl
    rw [← he, Surface.isPlanarAt_homeomorph_iff]
    let e' : T ≃ₜ ball (0 : ℂ) 1 :=
      { toFun := fun w => ⟨w.1.1, mem_ball_zero_iff.2 w.2⟩
        invFun := fun w => ⟨⟨w.1, ball_subset_closedBall w.2⟩, mem_ball_zero_iff.1 w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    rw [← Surface.isPlanarAt_homeomorph_iff e']
    exact (Surface.isPlanarAt_subtype_iff isOpen_ball).1 (Surface.isPlanarAt_complex _)
  exact Surface.IsPlanarAt.mem_nhds_of_subtype _
    ((isOfType_closedSurface B.genus).isPlanarAt_of_closed _) hplanar

/-- The kept points form a closed set. -/
theorem isClosed_kept : IsClosed (kept B) := by
  have h : (kept B)ᶜ = ⋃ i, B.hole i '' {z | ‖(z : ℂ)‖ < 1} := by
    ext x
    simp [kept]
  exact isOpen_compl_iff.1 (h ▸ isOpen_iUnion (isOpen_hole_image_ball B))

/-- A bordered polygon model is compact. -/
theorem compactSpace_carrier : CompactSpace B.Carrier :=
  haveI := compactSpace_closedSurface B.genus
  isCompact_iff_compactSpace.1 (isClosed_kept B).isCompact

/-- The rim consists of the points of a bordered polygon model that are not planar. -/
theorem not_isPlanarAt_iff (x : B.Carrier) : ¬ Surface.IsPlanarAt x ↔ x.1 ∈ rims B := by
  have : T2Space (ClosedSurface B.genus) := t2Space_closedSurface _
  constructor
  · intro hx
    by_contra hr
    refine hx ?_
    have hd : x.1 ∉ discs B := fun hd => hr (kept_inter_discs B ▸ ⟨x.2, hd⟩)
    have hsub : (discs B)ᶜ ⊆ kept B := fun y hy =>
      ((kept_union_discs B).symm ▸ mem_univ y : y ∈ kept B ∪ discs B).resolve_right hy
    have hop : IsOpen (discs B)ᶜ :=
      (isClosed_iUnion_of_finite fun i => (isCompact_range_hole B i).isClosed).isOpen_compl
    exact Surface.IsPlanarAt.of_mem_interior (interior_maximal hsub hop hd)
      ((isOfType_closedSurface B.genus).isPlanarAt_of_closed _)
  · intro hx
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hx
    refine Surface.not_isPlanarAt_of_mem_closure_compl (A := kept B) x.2
      ((isOfType_closedSurface B.genus).isPlanarAt_of_closed _) ?_
    rw [← hzx, ← toDisc_coe z]
    refine closure_mono ?_ (image_closure_subset_closure_image
      ((B.isEmbedding_hole i).continuous.comp continuous_toDisc)
      (⟨z, ?_, rfl⟩ : B.hole i (toDisc z) ∈
        (fun w : ℂ => B.hole i (toDisc w)) '' closure (ball 0 1)))
    · rintro _ ⟨w, hw, rfl⟩ hk
      refine hk i (toDisc w) ?_ rfl
      rw [show toDisc w = ⟨w, ball_subset_closedBall hw⟩ from
        toDisc_coe ⟨w, ball_subset_closedBall hw⟩]
      exact mem_ball_zero_iff.1 hw
    · rw [closure_ball _ one_ne_zero]
      exact z.2

/-- A nowhere vanishing continuous function has a logarithm on each closed disc. -/
theorem hasLogOn_range_hole {F : ClosedSurface B.genus → ℂ} (hF : Continuous F)
    (h0 : ∀ x, F x ≠ 0) (i : Fin B.holes) : HasLogOn F (range (B.hole i)) := by
  obtain ⟨φ, hφ, hf⟩ := hasLogOn_of_isCompact_convex (isCompact_closedBall (0 : ℂ) 1)
    (convex_closedBall _ _)
    ((hF.comp ((B.isEmbedding_hole i).continuous.comp continuous_toDisc)).continuousOn)
    fun z _ => h0 _
  let e := (B.isEmbedding_hole i).toHomeomorph
  classical
  refine ⟨fun x => if hx : x ∈ range (B.hole i) then φ (e.symm ⟨x, hx⟩ : ℂ) else 0, ?_,
    fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((hφ.comp_continuous (continuous_subtype_val.comp e.symm.continuous)
      fun x => (e.symm x).2)).congr fun x => ?_
    simp [Set.domRestrict, x.2]
  · show F x = Complex.exp (if hx : x ∈ range (B.hole i) then φ (e.symm ⟨x, hx⟩ : ℂ) else 0)
    rw [dif_pos hx, ← hf _ (e.symm ⟨x, hx⟩).2]
    simp only [Function.comp_apply, toDisc_coe]
    exact congrArg F (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)).symm

/-- A function on the closed surface that has a logarithm on the kept points has one on the
whole closed surface: the discs are glued on along connected rims. -/
theorem hasLogOn_univ {F : ClosedSurface B.genus → ℂ} (hF : Continuous F) (h0 : ∀ x, F x ≠ 0)
    (h : HasLogOn F (kept B)) : HasLogOn F univ := by
  have : T2Space (ClosedSurface B.genus) := t2Space_closedSurface _
  suffices H : ∀ s : Finset (Fin B.holes), HasLogOn F (kept B ∪ ⋃ i ∈ s, range (B.hole i)) by
    have hs := H Finset.univ
    simp only [Finset.mem_univ, iUnion_true] at hs
    rwa [← discs, kept_union_discs] at hs
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert i s hi ih =>
    have hcl : IsClosed (kept B ∪ ⋃ j ∈ s, range (B.hole j)) :=
      (isClosed_kept B).union
        (s.isCompact_biUnion fun j _ => isCompact_range_hole B j).isClosed
    have heq : (kept B ∪ ⋃ j ∈ s, range (B.hole j)) ∩ range (B.hole i) =
        B.hole i '' {z | ‖(z : ℂ)‖ = 1} := by
      rw [union_inter_distrib_right, kept_inter_range, union_eq_left]
      rintro x ⟨hx, hxi⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      exact absurd hxi (Set.disjoint_left.1
        (B.pairwise_disjoint_hole (ne_of_mem_of_not_mem hj hi)) hxj)
    have hcon : IsPreconnected (B.hole i '' {z | ‖(z : ℂ)‖ = 1}) := by
      have hS : IsPreconnected ({z | ‖(z : ℂ)‖ = 1} : Set Disc) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image]
        have : (Subtype.val '' ({z | ‖(z : ℂ)‖ = 1} : Set Disc)) = sphere (0 : ℂ) 1 := by
          ext z
          exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ mem_sphere_zero_iff_norm.2 hw,
            fun hz => ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩⟩
        rw [this]
        exact (isConnected_sphere (by simp [Complex.rank_real_complex]) 0
          zero_le_one).isPreconnected
      exact hS.image _ (B.isEmbedding_hole i).continuous.continuousOn
    have := ih.union hcl (isCompact_range_hole B i).isClosed (heq ▸ hcon)
      (hasLogOn_range_hole B hF h0 i)
    rw [Finset.set_biUnion_insert]
    rwa [union_assoc, union_comm (⋃ j ∈ s, range (B.hole j))] at this

/-- A nowhere vanishing function on a bordered polygon model with a logarithm on the rim extends
to a nowhere vanishing function on the closed surface. -/
theorem exists_extension {f : B.Carrier → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0)
    (hlog : HasLogOn f {x | ¬ Surface.IsPlanarAt x}) :
    ∃ F : ClosedSurface B.genus → ℂ, Continuous F ∧ (∀ x, F x ≠ 0) ∧
      ∀ x : B.Carrier, F x.1 = f x := by
  classical
  have : T2Space (ClosedSurface B.genus) := t2Space_closedSurface _
  have := compactSpace_closedSurface B.genus
  obtain ⟨φ, hφ, hφf⟩ := hlog
  have hr : IsClosed (rims B) :=
    (isCompact_iUnion (isCompact_rim B)).isClosed
  have hmem : rims B ⊆ kept B := by
    rw [← kept_inter_discs B]
    exact inter_subset_left
  let φr : C(rims B, ℂ) :=
    ⟨fun x => φ ⟨x.1, hmem x.2⟩, hφ.comp_continuous (continuous_subtype_val.subtype_mk _)
      fun x => (not_isPlanarAt_iff B _).2 x.2⟩
  obtain ⟨ψ, hψ⟩ := φr.exists_restrict_eq hr
  let F : ClosedSurface B.genus → ℂ := fun x =>
    if hx : x ∈ kept B then f ⟨x, hx⟩ else Complex.exp (ψ x)
  have hK : ∀ x : B.Carrier, F x.1 = f x := fun x => by
    simp only [F]
    exact dif_pos x.2
  have hD : ∀ x ∈ discs B, F x = Complex.exp (ψ x) := fun x hx => by
    by_cases hk : x ∈ kept B
    · have hxr : x ∈ rims B := kept_inter_discs B ▸ ⟨hk, hx⟩
      refine ((hK ⟨x, hk⟩).trans (hφf _ ((not_isPlanarAt_iff B _).2 hxr))).trans ?_
      exact congrArg Complex.exp (DFunLike.congr_fun hψ ⟨x, hxr⟩).symm
    · simp only [F, dif_neg hk]
  refine ⟨F, ?_, fun x => ?_, hK⟩
  · rw [← continuousOn_univ, ← kept_union_discs B]
    refine ContinuousOn.union_of_isClosed ?_
      ((Complex.continuous_exp.comp ψ.continuous).continuousOn.congr hD) (isClosed_kept B)
      (isCompact_iUnion (isCompact_range_hole B)).isClosed
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr fun x => (hK x).symm
  · by_cases hk : x ∈ kept B
    · rw [show F x = f ⟨x, hk⟩ from hK ⟨x, hk⟩]
      exact h0 _
    · simp only [F, dif_neg hk]
      exact Complex.exp_ne_zero _

/-- The nowhere vanishing continuous functions with a logarithm on the non-planar points. -/
def rimLogFunctions (S : Type*) [TopologicalSpace S] : Subgroup (unitFunctions S) where
  carrier := {f | HasLogOn (fun x => ((f : S → ℂˣ) x : ℂ)) {x | ¬ Surface.IsPlanarAt x}}
  mul_mem' {f g} hf hg := (HasLogOn.mul hf hg).congr fun x _ => by simp
  one_mem' := (hasLogOn_const one_ne_zero _).congr fun x _ => by simp
  inv_mem' {f} hf := (HasLogOn.inv hf).congr fun x _ => by simp

/-- A space of genus `g` has `2 g` functions forming a basis of the nowhere vanishing functions
with a logarithm on the non-planar points, modulo exponentials. -/
theorem exists_basis {S : Type*} [TopologicalSpace S] {g : ℕ} (h : Surface.HasGenus S g) :
    ∃ v : Fin g ⊕ Fin g → rimLogFunctions S,
      (∀ f : rimLogFunctions S, ∃ n : Fin g ⊕ Fin g → ℤ,
        f / ∏ i, v i ^ n i ∈ (expFunctions S).subgroupOf (rimLogFunctions S)) ∧
      ∀ n : Fin g ⊕ Fin g → ℤ,
        ∏ i, v i ^ n i ∈ (expFunctions S).subgroupOf (rimLogFunctions S) → n = 0 := by
  obtain ⟨B, rfl, ⟨e⟩⟩ := h
  obtain ⟨-, ⟨ε⟩⟩ := (isOfType_closedSurface B.genus).homeomorph_standard_of_isPlanarAt
    (isOfType_closedSurface B.genus).isPlanarAt_of_closed
  obtain ⟨V, hV⟩ : ∃ V : Fin B.genus ⊕ Fin B.genus → ClosedSurface B.genus → ℂ, IsLogBasis V :=
    ⟨_, (isLogBasis_double (Surface.isHoleData_standard B.genus)).comp_homeomorph ε⟩
  let q : S → ClosedSurface B.genus := fun s => (e s).1
  have hq : Continuous q := continuous_subtype_val.comp e.continuous
  have hrim : ∀ i, HasLogOn (fun s => V i (q s)) {s | ¬ Surface.IsPlanarAt s} := fun i => by
    have hd : HasLogOn (V i) (rims B) := by
      classical
      choose φ hφ hφV using hasLogOn_range_hole B (hV.1 i) (hV.2.1 i)
      have : T2Space (ClosedSurface B.genus) := t2Space_closedSurface _
      refine ⟨fun x => ∑ j, if x ∈ range (B.hole j) then φ j x else 0, ?_, ?_⟩
      · have hsub : rims B ⊆ discs B := by
          rw [← kept_inter_discs B]
          exact inter_subset_right
        refine ContinuousOn.mono ?_ hsub
        refine (locallyFinite_of_finite _).continuousOn_iUnion
          (fun j => (isCompact_range_hole B j).isClosed) fun j => ?_
        refine (hφ j).congr fun x hx => ?_
        rw [Finset.sum_eq_single j (fun k _ hkj => if_neg fun hk =>
          Set.disjoint_left.1 (B.pairwise_disjoint_hole hkj) hk hx) (by simp), if_pos hx]
      · intro x hx
        rw [← kept_inter_discs B] at hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx.2
        show V i x = Complex.exp (∑ k, if x ∈ range (B.hole k) then φ k x else 0)
        rw [Finset.sum_eq_single j (fun k _ hkj => if_neg fun hk =>
          Set.disjoint_left.1 (B.pairwise_disjoint_hole hkj) hk hj) (by simp), if_pos hj]
        exact hφV j x hj
    refine hd.comp hq.continuousOn fun s hs => (not_isPlanarAt_iff B (e s)).1 ?_
    rwa [Surface.isPlanarAt_homeomorph_iff]
  let v : Fin B.genus ⊕ Fin B.genus → rimLogFunctions S := fun i =>
    ⟨toUnitFunctions (fun s => V i (q s)) ((hV.1 i).comp hq) fun s => hV.2.1 i _, hrim i⟩
  have hval : ∀ (n : Fin B.genus ⊕ Fin B.genus → ℤ) (s : S),
      ((((∏ i, v i ^ n i : rimLogFunctions S) : unitFunctions S) : S → ℂˣ) s : ℂ) =
        ∏ i, V i (q s) ^ n i := fun n s => by
    simp [v, toUnitFunctions]
  refine ⟨v, fun f => ?_, fun n hn => ?_⟩
  · let f' : B.Carrier → ℂ := fun x => (((f : unitFunctions S) : S → ℂˣ) (e.symm x) : ℂ)
    have hf' : HasLogOn f' {x | ¬ Surface.IsPlanarAt x} :=
      HasLogOn.comp (f := fun s => (((f : unitFunctions S) : S → ℂˣ) s : ℂ)) f.2
        e.symm.continuous.continuousOn fun x hx => by
          rwa [mem_ofPred_eq, Surface.isPlanarAt_homeomorph_iff]
    obtain ⟨F, hF, hF0, hFf⟩ := exists_extension B
      ((f : unitFunctions S).2.comp e.symm.continuous) (fun x => Units.ne_zero _) hf'
    obtain ⟨n, φ, hφ, hn⟩ := hV.2.2.1 F hF hF0
    refine ⟨n, fun s => φ (q s), hφ.comp hq, fun s => ?_⟩
    have h1 : (((f : unitFunctions S) : S → ℂˣ) s : ℂ) = F (q s) := by
      rw [show F (q s) = f' (e s) from hFf (e s)]
      simp [f']
    have h2 : ∏ i, V i (q s) ^ n i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hV.2.1 i _)
    simp only [Subgroup.coe_subtype, Subgroup.coe_div, Pi.div_apply, Units.val_div_eq_div_val,
      hval, h1]
    rw [hn (q s)]
    field_simp
  · obtain ⟨φ, hφ, hn⟩ := hn
    have hk : HasLogOn (fun x => ∏ i, V i x ^ n i) (kept B) := by
      classical
      let ψ : ClosedSurface B.genus → ℂ := fun x =>
        if hx : x ∈ kept B then φ (e.symm ⟨x, hx⟩) else 0
      have hψ : ∀ x : B.Carrier, ψ x.1 = φ (e.symm x) := fun x => by
        simp only [ψ]
        exact dif_pos x.2
      refine ⟨ψ, ?_, fun x hx => ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        exact (hφ.comp e.symm.continuous).congr fun x => (hψ x).symm
      · refine Eq.trans ?_ (((hn (e.symm ⟨x, hx⟩))).trans
          (congrArg Complex.exp (hψ ⟨x, hx⟩).symm))
        refine Eq.trans ?_ (hval n (e.symm ⟨x, hx⟩)).symm
        exact (Finset.prod_congr rfl fun i _ => congrArg (fun y : B.Carrier => V i y.1 ^ n i)
          (e.apply_symm_apply ⟨x, hx⟩)).symm
    obtain ⟨Φ, hΦ, hΦe⟩ := hasLogOn_univ B
      (continuous_finsetProd _ fun i _ => (hV.1 i).zpow₀ _ fun x => Or.inl (hV.2.1 i x))
      (fun x => Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hV.2.1 i _)) hk
    exact hV.2.2.2 n ⟨Φ, continuousOn_univ.1 hΦ, fun x => hΦe x (mem_univ x)⟩

/-- **A space has at most one genus.** -/
theorem hasGenus_unique {S : Type*} [TopologicalSpace S] {g g' : ℕ}
    (h : Surface.HasGenus S g) (h' : Surface.HasGenus S g') : g = g' := by
  obtain ⟨v, hv, hv'⟩ := exists_basis h
  obtain ⟨w, hw, hw'⟩ := exists_basis h'
  have := card_eq_of_mem _ v w hv hv' hw hw'
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- **The genus of a surface of genus `g` is `g`.** -/
theorem genus_eq {S : Type*} [TopologicalSpace S] {g : ℕ} (h : Surface.HasGenus S g) :
    Surface.genus S = g :=
  hasGenus_unique (Nat.sInf_mem (s := {g | Surface.HasGenus S g}) ⟨g, h⟩) h

end FurtherTheory.SurfaceGenus
