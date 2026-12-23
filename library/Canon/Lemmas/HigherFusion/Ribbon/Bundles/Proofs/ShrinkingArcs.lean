import Canon.Lemmas.HigherFusion.Ribbon.Bundles.CleanLinks
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Proofs.Cells
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Stratified
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentLifts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TotalIsomorphisms
import Canon.Lemmas.HigherFusion.Ribbon.Links.ChainBundles
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Interval

/-!
# Arcs over a wall that shrink to points

The slide of the stratified space of a cell towards the collapse of its slabs is a family of framed
maps.  They give bundles over the 1-simplex, and the link maps of each of these are constructible
bundles.  For the whole family this is not so: over a wall the fibres are points until the end of
the slide, and arcs there.  The total space does not see this: it is that of the constant family.
So `HigherFusion.ConstructibleBundle.HasConstructibleLinks` is a condition on the members only.

## Main definitions

* `HigherFusion.Cell.mapBundle`: the constructible bundle of a framed map of a cell to itself.

## Main results

* `HigherFusion.Cell.hasConstructibleLinks_thinSlide`: the link maps of the members.
* `HigherFusion.Cell.not_isConstructibleMap_thinSlide`: the link map of the family.
* `HigherFusion.Cell.exists_homeomorph_thinSlide`: the total space.
-/

open Set Filter Topology CategoryTheory Simplicial HigherBord

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

namespace WalledBundle

variable {P : ParameterSpace} {n : ℕ} {X Y : WalledBundle P n}
  {h : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (X.unzip j).dim → Fin (Y.unzip j).dim → ℝ}
  (hf : ∀ j : Fin (n + 1), (X.unzip j).IsSmoothMap (Y.unzip j) id (overCube P j) (h j))
  (hp : ∀ j : Fin (n + 1), (X.unzip j).IsLinkMap (Y.unzip j) id (overCube P j) (h j))

include hp in
/-- Maps of the unzips that satisfy the conditions on link maps are proper. -/
theorem isProperMap_unzipMap (j : Fin (n + 1)) : IsProperMap (unzipMap hf j) := by
  have := P.t2Space
  have := P.firstCountableTopology
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_unzipMap hf j, fun K hK => ?_⟩
  have H := (hp j).proper (Subtype.val '' K) (by
    rintro _ ⟨z, -, rfl⟩
    exact ⟨z.2, mem_overCube z.2⟩) (hK.image continuous_subtype_val)
  refine Subtype.isCompact_iff.2 ((congrArg IsCompact (Set.ext fun w => ⟨fun hw => ?_, ?_⟩)).mp H)
  · obtain ⟨z, hz, e⟩ := hw.2.2
    exact ⟨⟨w, hw.1⟩, (congrArg (· ∈ K) (Subtype.ext e)).mp hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, mem_overCube x.2, _, hx, rfl⟩

include hp in
/-- The map of the total spaces given by such maps of the unzips is closed if these are compatible
with the link maps. -/
theorem isClosedMap_totalMap (hl : ∀ (i j : Fin (n + 1)) (hij : i ≤ j), ∀ w ∈ (X.unzip j).space,
      w.2.2 ∈ face i j → Y.link i j hij (h j w, w.2) =
        h i (X.link i j hij w, w.2.1, lower hij w.2.2)) : IsClosedMap (totalMap hf) := by
  intro A hA
  have e : totalMap hf '' A = ⋃ j, toTotal '' (unzipMap hf j '' (toTotal ⁻¹' A)) := by
    refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨j, x, rfl⟩ := exists_toTotal_eq z
      exact mem_iUnion.2 ⟨j, _, ⟨x, hz, rfl⟩, (totalMap_toTotal hf hl x).symm⟩
    · obtain ⟨j, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_iUnion.1 hz
      exact ⟨_, hx, totalMap_toTotal hf hl x⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun j => (Y.isProperMap_toTotal j).isClosedMap _
    ((isProperMap_unzipMap hf hp j).isClosedMap _ (hA.preimage continuous_toTotal))

end WalledBundle

namespace Cell

open WalledBundle Region

open ParameterSpace (simplex line IsSmooth)

variable (J : Cell)

/-- Before its end the slide is strictly increasing in the height. -/
theorem strictMono_slide {z : ((simplex J.dim).prod line).Point} (hz : z.2 < 1) :
    StrictMono (J.slide · z) := fun y y' h => by
  have hc : J.collapse y z.1 ≤ J.collapse y' z.1 := monotone_of_hasDerivAt_nonneg
    (J.hasDerivAt_collapse · z.1) (J.collapseSlope_nonneg · z.1) h.le
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h
    (sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one hz)))
      (mul_le_mul_of_nonneg_left hc (Real.smoothTransition.nonneg _))

/-- Before its end the slide is injective. -/
theorem injective_liftPoint_slide {z : ((simplex J.dim).prod line).Point} (hz : z.2 < 1) :
    Function.Injective fun y : Fin 3 → ℝ => liftPoint J.slide (y, z) := fun y y' h => by
  funext i
  fin_cases i
  exacts [congrFun h 0, congrFun h 1, (J.strictMono_slide hz).injective (congrFun h 2)]

/-- The slide fixes the walls. -/
theorem slide_middle (j : Fin (J.len 2 + 1)) (z : ((simplex J.dim).prod line).Point) :
    J.slide (J.middle j z.1) z = J.middle j z.1 := by
  have h := J.middle_mem j z.1
  exact J.slide_mem (convex_singleton _) rfl (J.collapse_eq j ⟨h.1.le, h.2.le⟩)

/-- The slide takes the heights between the first and the last wall onto themselves. -/
theorem exists_slide_eq {z : ((simplex J.dim).prod line).Point} {y : ℝ}
    (hy : J.middle 0 z.1 ≤ y ∧ y ≤ J.middle (Fin.last _) z.1) :
    ∃ y', (J.middle 0 z.1 ≤ y' ∧ y' ≤ J.middle (Fin.last _) z.1) ∧ J.slide y' z = y := by
  have hc : Continuous (J.slide · z) :=
    continuous_iff_continuousAt.2 fun y => (J.hasDerivAt_slide y z).continuousAt
  have h := intermediate_value_Icc (hy.1.trans hy.2) hc.continuousOn
  rw [J.slide_middle, J.slide_middle] at h
  exact h hy

/-- The constructible bundle over the 1-simplex of a framed map of the stratified space of a cell to
itself. -/
def mapBundle (f : Map J.region J.region) : ConstructibleBundle (simplex J.dim) 1 :=
  f.bundle.toConstructible
    (Fin.forall_fin_two.2 ⟨J.isBoundedManifold_region, J.isBoundedManifold_region⟩)

variable {J} in
/-- The unzips of the bundle of a framed map that is defined everywhere. -/
theorem mem_bundle_iff {f : Map J.region J.region} (hf : f.U = J.region.space) : ∀ (j : Fin 2)
    (x : ((simplex J.dim).prod (cube j)).Space), x ∈ f.bundle.U j ↔
      (x.1, x.2.1) ∈ J.region.space ∧ x.2 ∈ overCube (simplex J.dim) j := by
  refine Fin.forall_fin_two.2 ⟨fun x => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun k =>
    k.elim0⟩⟩, fun x => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun k _ => ?_⟩⟩⟩
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact hf.ge h.1

/-- The walls of the unzips. -/
theorem mem_wall_iff (f : Map J.region J.region) : ∀ (j : Fin 2)
    (x : ((simplex J.dim).prod (cube j)).Space), x ∈ ((J.mapBundle f).unzip j).wall ↔
      x ∈ f.bundle.U j ∧ ∃ i, x.1 2 = J.middle i x.2.1 :=
  Fin.forall_fin_two.2 ⟨fun _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩,
    fun _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩⟩

variable (β : (Δ[1] : SSet.{0}) _⦋J.dim⦌)

/-- The link map of the bundle of a slide. -/
theorem link_thinSlide {w : ((simplex J.dim).prod (cube (1 : Fin 2))).Space}
    (hw : w ∈ ((J.mapBundle (J.thinSlide β)).unzip 1).space)
    (hi : w.2.2 ∈ face (0 : Fin 2) (1 : Fin 2)) :
    (J.mapBundle (J.thinSlide β)).link 0 1 (Fin.zero_le 1) w =
      liftPoint J.slide (w.1, (w.2.1, clock β w.2.1)) :=
  (SimplexBundle.ofMaps_of_mem (Fin.zero_le 1) hw.2 hi).1.trans
    (Map.vertical_ψ J.isVertical_slide (x := (w.1, (w.2.1, clock β w.2.1))) hw.1)

/-- For every member of the slide the link maps are constructible bundles. -/
theorem hasConstructibleLinks_thinSlide :
    (J.mapBundle (J.thinSlide β)).HasConstructibleLinks := by
  refine SimplexBundle.IsConstructible.hasConstructibleLinks
    (SimplexBundle.isConstructible_ofMaps_iff.2 fun i j hij => ?_) _
  have h := (Map.isClean_id J.region).comp_thinSlide β
  rw [Map.id_comp] at h
  rcases hij.lt_or_eq with hlt | rfl
  · obtain ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1) i j hlt
    exact h
  · rw [(J.thinSlide β).arrow_self]
    exact Map.isClean_id _

/-- **For the whole family the link map of the slide is not a constructible bundle** if the slide
comes to its end and is not always there: the arcs over a wall shrink to points. -/
theorem not_isConstructibleMap_thinSlide (hJ : ∀ s, ∃ y, (y, s) ∈ J.tubeSpace) (h2 : J.len 2 ≠ 0)
    {s t : ExtSimplex J.dim} (hs : clock β s ≠ 1) (ht : clock β t = 1) :
    ¬((J.mapBundle (J.thinSlide β)).unzip 1).IsConstructibleMap
      ((J.mapBundle (J.thinSlide β)).unzip 0) (Prod.map id (lower (Fin.zero_le (1 : Fin 2))))
        {b | b.2 ∈ face (0 : Fin 2) (1 : Fin 2)}
          ((J.mapBundle (J.thinSlide β)).link 0 1 (Fin.zero_le 1)) := by
  intro h
  -- a parameter at which the slide comes to its end
  obtain ⟨p, hp, hpf⟩ : ∃ p, clock β p = 1 ∧ ∃ᶠ q in 𝓝 p, clock β q ≠ 1 := by
    have := ExtSimplex.pathConnectedSpace J.dim
    by_contra! H
    have hc := (isClopen_iff.1 ⟨isClosed_eq (continuous_clock β) continuous_const,
      isOpen_iff_mem_nhds.2 H⟩).resolve_left (Set.Nonempty.ne_empty ⟨t, ht⟩)
    exact hs (hc.ge (mem_univ s))
  obtain ⟨x, hx⟩ := hJ p
  -- the points of the first wall over `x`
  let y (q : ExtSimplex J.dim) : Fin 3 → ℝ := ![x 0, x 1, J.middle 0 q]
  let Z (q : ExtSimplex J.dim) :
      ((cube 3).prod ((simplex J.dim).prod (cube (1 : Fin 2)))).Point := (y q, q, 0)
  have hyc : Continuous y := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [continuous_const, continuous_const, J.continuous_middle 0]
  have hlt : (J.I 2).b 0 p < J.middle (Fin.last _) p :=
    (J.separated 2 (Fin.pos_iff_ne_zero.2 fun h => h2 (congrArg Fin.val h)) p).trans
      (J.middle_mem _ p).1
  have hm := J.middle_mem 0 p
  have hT {u : ℝ} (h0 : J.middle 0 p ≤ u) (h1 : u ≤ (J.I 2).b 0 p) :
      (![x 0, x 1, u], p) ∈ J.region.space :=
    ⟨J.mem_tubeSpace_of_eq hx rfl rfl ⟨hm.1.trans_le h0, h1.trans_lt
      (hlt.trans (J.middle_mem _ p).2)⟩, h0, h1.trans hlt.le⟩
  have hB (q) (hq : (y q, q) ∈ J.tubeSpace) : ((Z q).1,
      Prod.map id (lower (Fin.zero_le (1 : Fin 2))) (Z q).2) ∈
        ((J.mapBundle (J.thinSlide β)).unzip 0).wall ∧ (Z q).2.2 ∈ face (0 : Fin 2) (1 : Fin 2) :=
    ⟨(J.mem_wall_iff _ 0 _).2 ⟨(mem_bundle_iff (f := J.thinSlide β) rfl 0 _).2
      ⟨⟨hq, le_rfl, (J.strictMono_middle q).monotone (Fin.zero_le _)⟩, fun k => k.elim0⟩, 0, rfl⟩,
        zero_mem_face⟩
  obtain ⟨O, hO, τ, σ, -, -, -, hσ⟩ := h.1 (Z p) (hB p (hT le_rfl hm.2.le).1)
  have hc : Continuous fun q => (y q, q) := hyc.prodMk continuous_id
  have hZ : Continuous Z := hyc.prodMk (continuous_id.prodMk continuous_const)
  obtain ⟨q, hq, hqT, hqO⟩ := (hpf.and_eventually ((hc.continuousAt.eventually
    (J.isOpen_tubeSpace.mem_nhds (hT le_rfl hm.2.le).1)).and
      (hZ.continuousAt.eventually hO))).exists
  -- an arc over the wall at `p`, and its image over a single point at `q`
  have key {u : ℝ} (h0 : J.middle 0 p ≤ u) (h1 : u ≤ (J.I 2).b 0 p) :
      liftPoint J.slide (σ (![x 0, x 1, u], Z q), (q, clock β q)) = y q ∧
        τ (σ (![x 0, x 1, u], Z q), Z q) = ![x 0, x 1, u] := by
    have hw : (![x 0, x 1, u], p, 0) ∈ ((J.mapBundle (J.thinSlide β)).unzip 1).space :=
      ⟨hT h0 h1, (mem_bundle_iff (f := J.thinSlide β) rfl 1 _).2
        ⟨hT h0 h1, fun _ => ⟨le_rfl, zero_le_one⟩⟩⟩
    have hv := hσ (![x 0, x 1, u], Z q) ⟨hw, (J.link_thinSlide β hw zero_mem_face).trans ?_⟩
      ⟨hqO, hB q hqT⟩
    · exact ⟨(J.link_thinSlide β hv.1.1 zero_mem_face).symm.trans hv.1.2, hv.2⟩
    · have e : J.slide u (p, clock β p) = J.middle 0 p := by
        simp [slide, hp, J.collapse_eq 0 ⟨hm.1.le.trans h0, h1⟩]
      funext i
      fin_cases i
      exacts [rfl, rfl, e]
  have k₁ := key le_rfl hm.2.le
  have k₂ := key hm.2.le le_rfl
  have e := J.injective_liftPoint_slide (lt_of_le_of_ne (clock_le_one β q) hq)
    (k₁.1.trans k₂.1.symm)
  exact hm.2.ne (congrFun (k₁.2.symm.trans ((congrArg (fun v => τ (v, Z q)) e).trans k₂.2)) 2)

/-- The parameter and the time of the slide at a point over the cube: the slide is at rest where all
coordinates are one, and the link map is its value where one is zero. -/
def cubeClock (j : ℕ) (z : ((simplex J.dim).prod (cube j)).Point) :
    ((simplex J.dim).prod line).Point :=
  (z.1, clock β z.1 * (1 - ∏ k, z.2 k))

/-- The slide over the cube is a framed map of the unzips. -/
theorem exists_isFramedMap_cubeClock (j : ℕ) {U V : Set ((simplex J.dim).prod (cube j)).Space}
    (hU : ∀ x, x ∈ U ↔ (x.1, x.2.1) ∈ J.region.space ∧ x.2 ∈ overCube (simplex J.dim) j)
    (hV : ∀ x, x ∈ V ↔ (x.1, x.2.1) ∈ J.region.space ∧ x.2 ∈ overCube (simplex J.dim) j) :
    ∃ f F, (unzipFamily J.region U).IsFramedMap (unzipFamily J.region V) id
      (overCube (simplex J.dim) j) f F ∧
        ∀ x ∈ U, f x = liftPoint J.slide (x.1, J.cubeClock β j x.2) := by
  obtain rfl : V = U := Set.ext fun x => (hV x).trans (hU x).symm
  have hg : IsSmooth (J.cubeClock β j) := by
    refine (contDiff_retractToSimplex J.dim).comp contDiff_fst |>.prodMk ?_
    refine ((contDiff_clock β).comp contDiff_fst).mul (contDiff_const.sub ?_)
    exact contDiff_prod fun k _ => (contDiff_apply ℝ ℝ k).comp contDiff_snd
  let M := (Map.vertical J.isVertical_slide).pull (J.cubeClock β j) hg
  have ho : IsOpenPart J.region V := ⟨univ, isOpen_univ, (univ_inter _).symm ▸ Set.ext hU⟩
  have h : IsFramedMap (resolved J.region V) (resolved J.region V) V (V.indicator M.ψ)
      (V.indicator M.frame) :=
    M.isFramedMap.restrictParam (isClosed_overCube _ j) (fun x => (hU x).trans and_comm)
      (fun x => ⟨fun h => ⟨((hU x).1 h.2).2, h.1⟩, fun h => ⟨h.2, (hU x).2 h.symm⟩⟩)
        inter_subset_left (fun x hx hS => ⟨hx, (hU x).2 ⟨hx, hS⟩⟩) rfl rfl rfl rfl
  refine ⟨_, _, (isFramedMap_unzip_iff_id J.isBoundedManifold_region J.isBoundedManifold_region ho
    ho).1 h, fun x hx => (indicator_of_mem hx _).trans ?_⟩
  exact Map.vertical_ψ J.isVertical_slide (x := (x.1, J.cubeClock β j x.2)) ((hU x).1 hx).1

/-- **The total space does not see arcs that shrink to points**: the total space of the bundle with
the slide as link map is that of the constant bundle, over the parameters and the simplex, and the
walls are the same. -/
theorem exists_homeomorph_thinSlide :
    ∃ e : (J.mapBundle (J.thinSlide β)).shape.TotalSpace ≃ₜ
        (J.mapBundle (Map.id J.region)).shape.TotalSpace,
      ∀ z, base (e z) = base z ∧ (e z ∈ (J.mapBundle (Map.id J.region)).shape.walls ↔
        z ∈ (J.mapBundle (J.thinSlide β)).shape.walls) := by
  let X := (J.mapBundle (J.thinSlide β)).shape
  let Y := (J.mapBundle (Map.id J.region)).shape
  have hX := mem_bundle_iff (f := J.thinSlide β) rfl
  have hY := mem_bundle_iff (f := Map.id J.region) rfl
  have key : ∀ j : Fin 2, ∃ f, (X.unzip j).IsLinkMap (Y.unzip j) id (overCube (simplex J.dim) j) f ∧
      ∀ x ∈ (J.thinSlide β).bundle.U j, f x = liftPoint J.slide (x.1, J.cubeClock β j x.2) := by
    have h : ∀ j : Fin 2, ∃ f F, ((J.mapBundle (J.thinSlide β)).unzip j).IsFramedMap
        ((J.mapBundle (Map.id J.region)).unzip j) id (overCube (simplex J.dim) j) f F ∧
          ∀ x ∈ (J.thinSlide β).bundle.U j, f x = liftPoint J.slide (x.1, J.cubeClock β j x.2) :=
      Fin.forall_fin_two.2 ⟨J.exists_isFramedMap_cubeClock β 0 (hX 0) (hY 0),
        J.exists_isFramedMap_cubeClock β 1 (hX 1) (hY 1)⟩
    exact fun j => have ⟨f, _, hf, hh⟩ := h j
      ⟨f, hf.isLinkMap ((J.mapBundle _).isManifold j) ((J.mapBundle _).isManifold j), hh⟩
  choose h hp hh using key
  have hf := fun j => (hp j).toIsSmoothMap
  have hl : ∀ (i j : Fin 2) (hij : i ≤ j), ∀ w ∈ (X.unzip j).space, w.2.2 ∈ face i j →
      Y.link i j hij (h j w, w.2) = h i (X.link i j hij w, w.2.1, lower hij w.2.2) := by
    intro i j hij w hw hi
    rcases hij.lt_or_eq with hlt | rfl
    · obtain ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1) i j hlt
      have h0 : w.2.2 (0 : Fin 1) = 0 := hi.2 zero_lt_one
      have hm := (hf 1).mapsTo w hw (mem_overCube hw)
      have e₁ : J.cubeClock β 1 w.2 = (w.2.1, clock β w.2.1) := by simp [cubeClock, h0]
      have e₂ (u) : J.cubeClock β 0 (w.2.1, u) = (w.2.1, 0) := by simp [cubeClock]
      have e₃ (y : Fin 3 → ℝ) : liftPoint J.slide (y, w.2.1, (0 : ℝ)) = y := by
        funext i
        fin_cases i <;> simp [liftPoint, slide]
      refine ((SimplexBundle.ofMaps_of_mem hij hm.2 hi).1.trans (Map.id_ψ hm.1)).trans ?_
      refine ((hh 1 w hw.2).trans (congrArg (fun c => liftPoint J.slide (w.1, c)) e₁)).trans ?_
      refine (J.link_thinSlide β hw hi).symm.trans ?_
      exact ((hh 0 _ ((X.isLinkMap 0 1 hij).mapsTo w hw hi).2).trans
        ((congrArg (fun c => liftPoint J.slide (_, c)) (e₂ _)).trans (e₃ _))).symm
    · rw [Y.refl i (h i w, w.2) ((hf i).mapsTo w hw (mem_overCube hw))]
      exact congrArg (h i) (Prod.ext (X.refl i w hw).symm rfl)
  -- over the strata the slide does not come to its end
  have ht {j : ℕ} (b : ((simplex J.dim).prod (cube j)).Point) (hb : ∀ k, b.2 k ∈ Ioc 0 1) :
      (J.cubeClock β j b).2 < 1 := by
    have h1 : 0 < ∏ k, b.2 k := Finset.prod_pos fun k _ => (hb k).1
    have h2 : ∏ k, b.2 k ≤ 1 := Finset.prod_le_one (fun k _ => (hb k).1.le) fun k _ => (hb k).2
    exact (mul_le_of_le_one_left (sub_nonneg.2 h2) (clock_le_one β _)).trans_lt (sub_lt_self _ h1)
  have hinj : Function.Injective (totalMap hf) := by
    rintro ⟨j, w, hw⟩ ⟨j', w', hw'⟩ e
    obtain rfl : j = j' := congrArg Sigma.fst e
    have e : (h j w, w.2) = (h j w', w'.2) := Subtype.mk.inj (eq_of_heq (Sigma.mk.inj e).2)
    obtain ⟨y, b⟩ := w
    obtain ⟨y', b'⟩ := w'
    obtain rfl : b = b' := congrArg Prod.snd e
    obtain rfl : y = y' := J.injective_liftPoint_slide (ht b hw.2)
      ((hh j _ hw.1.2).symm.trans ((congrArg Prod.fst e).trans (hh j _ hw'.1.2)))
    rfl
  have hsurj : Function.Surjective (totalMap hf) := by
    rintro ⟨j, (w : ((simplex J.dim).prod (cube j)).Space), hw⟩
    have hwJ := (hY j w).1 hw.1.2
    obtain ⟨y, hy, e⟩ := J.exists_slide_eq (z := J.cubeClock β j w.2) hwJ.1.2
    have hv : (![w.1 0, w.1 1, y], w.2) ∈ (J.thinSlide β).bundle.U j :=
      (hX j _).2 ⟨⟨J.mem_tubeSpace_of_eq hwJ.1.1 rfl rfl ⟨(J.middle_mem 0 w.2.1).1.trans_le hy.1,
        hy.2.trans_lt (J.middle_mem _ w.2.1).2⟩, hy⟩, hwJ.2⟩
    refine ⟨⟨j, (![w.1 0, w.1 1, y], w.2), ⟨((J.thinSlide β).bundle.subset j _ hv).1, hv⟩, hw.2⟩,
      congrArg (Sigma.mk j) (Subtype.ext (Prod.ext ((hh j _ hv).trans (funext fun i => ?_)) rfl))⟩
    fin_cases i
    exacts [rfl, rfl, e]
  refine ⟨(isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨(continuous_totalMap_iff hf).2 hl, isClosedMap_totalMap hf hp hl, hinj, hsurj⟩).homeomorph,
      fun z => ⟨rfl, ?_⟩⟩
  obtain ⟨j, (w : ((simplex J.dim).prod (cube j)).Space), hw⟩ := z
  refine (J.mem_wall_iff _ j _).trans (Iff.trans ?_ (J.mem_wall_iff _ j w).symm)
  have hm := ((hf j).mapsTo w hw.1 (mem_overCube hw.1)).2
  refine (and_iff_right hm).trans (Iff.trans (exists_congr fun i => ?_) (and_iff_right hw.1.2).symm)
  refine (iff_of_eq (congrArg (fun v : Fin 3 → ℝ => v 2 = J.middle i w.2.1)
    (hh j w hw.1.2))).trans ?_
  exact (iff_of_eq (congrArg (J.slide (w.1 2) (J.cubeClock β j w.2) = ·)
    (J.slide_middle i (J.cubeClock β j w.2)).symm)).trans
      (J.strictMono_slide (ht w.2 hw.2)).injective.eq_iff

end Cell

end HigherFusion

end
