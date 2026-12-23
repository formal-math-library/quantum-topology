/-
The torus without an open disc, as a space.
-/
import Canon.TopManifold.RelativeFundamentalClass
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.SingularHomology.CellAttachment
import Canon.Lemmas.SingularHomology.TorusLocalClass
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Topology.TorusChain.Genus
import Canon.Lemmas.TopManifold.RelativeFundamentalClass

/-!
# The holed torus

The torus without the open unit disc of a chart is a surface of genus one with one boundary
circle.  Its class modulo the circle comes from the class of the torus by excision, and a loop
off the disc runs once round the first factor.

## Main results

* `HomologyCylinder.HoledTorus.exists_rOrientation`: a fundamental class of an orientation.
* `HomologyCylinder.HoledTorus.exists_surjective_hom`: the fundamental group maps onto `ℤ`.
-/

open CategoryTheory Set Metric Topology AlgebraicTopology TopManifold
open StandardSurface.TorusChain.Genus (distSqTo)

noncomputable section

namespace HomologyCylinder.HoledTorus

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The chart about the point `(1, 1)`. -/
abbrev chart : Plane → Circle × Circle := StandardSurface.TorusChain.Genus.disc 1

/-- The chart is an open embedding of the plane. -/
theorem isOpenEmbedding_chart : IsOpenEmbedding chart :=
  StandardSurface.TorusChain.Genus.isOpenEmbedding_disc 1

/-- The torus without the open unit disc of the chart, in the form of `Surface.IsOfType`. -/
def holed : Set (Circle × Circle) := ((⋃ _ : Fin 1, chart '' ball 0 1) ∪ ∅)ᶜ

/-- A point of the torus is in the holed torus when it is outside the open unit disc of the chart.
-/
theorem mem_holed_iff (p : Circle × Circle) : p ∈ holed ↔ p ∉ chart '' ball 0 1 := by
  simp [holed]

/-- The circle bounding the holed torus, in the torus. -/
def rim : Set (Circle × Circle) := chart '' sphere 0 1

/-- The rim lies in the holed torus. -/
theorem rim_subset : rim ⊆ holed := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_holed_iff]
  rintro ⟨w, hw, e⟩
  rw [isOpenEmbedding_chart.injective e] at hw
  exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hv)

/-- The torus is planar at every point. -/
theorem isPlanarAt_torus (x : Circle × Circle) : Surface.IsPlanarAt x :=
  exists_planeChart_torus x

/-- The boundary of the holed torus is the rim. -/
theorem manifoldBoundary_holed :
    manifoldBoundary 2 ↥holed = {p : ↥holed | (p : Circle × Circle) ∈ rim} := by
  ext p
  have h := Surface.mem_boundary_compl_discs_iff (fun _ : Fin 1 => chart) ∅ isPlanarAt_torus
    (fun _ => isOpenEmbedding_chart) Subsingleton.pairwise finite_empty (fun _ => disjoint_empty _) p
  refine h.trans ?_
  simp only [mem_iUnion, exists_const]
  rfl

/-- The boundary of the holed torus is closed. -/
theorem isClosed_manifoldBoundary : IsClosed (manifoldBoundary 2 ↥holed) := by
  rw [manifoldBoundary_holed]
  exact (((isCompact_sphere _ _).image isOpenEmbedding_chart.continuous).isClosed).preimage
    continuous_subtype_val

/-- The holed torus has genus one, one boundary circle and no punctures. -/
theorem isOfType_holed : Surface.IsOfType ↥holed 1 1 0 := by
  refine (StandardSurface.TorusChain.Genus.isOfType_compl_discs ![1]
    Subsingleton.pairwise).of_homeomorph (Homeomorph.setCongr ?_)
  ext p
  rw [mem_holed_iff, StandardSurface.TorusChain.Genus.image_disc_ball]
  simp

/-- The closed disc of the chart. -/
def cap : Set (Circle × Circle) := chart '' closedBall 0 1

/-- The open disc of radius two of the chart. -/
def bigCap : Set (Circle × Circle) := chart '' ball 0 2

/-- The unit circle is a deformation retract of the annulus `1 ≤ ‖v‖ < 2`. -/
theorem exists_homotopyEquiv_circle_annulus :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(sphere (0 : Plane) 1)
        ↥{v : Plane | 1 ≤ ‖v‖ ∧ ‖v‖ < 2},
      ∀ v, (e v : Plane) = v := by
  have hpos : ∀ v : ↥{v : Plane | 1 ≤ ‖v‖ ∧ ‖v‖ < 2}, 0 < ‖(v : Plane)‖ := fun v =>
    lt_of_lt_of_le one_pos v.2.1
  have hcinv : Continuous fun v : ↥{v : Plane | 1 ≤ ‖v‖ ∧ ‖v‖ < 2} => ‖(v : Plane)‖⁻¹ :=
    (continuous_norm.comp continuous_subtype_val).inv₀ fun v => (hpos v).ne'
  have hi : ∀ v : ↥(sphere (0 : Plane) 1), (v : Plane) ∈ {v : Plane | 1 ≤ ‖v‖ ∧ ‖v‖ < 2} := by
    intro v
    have h : ‖(v : Plane)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    exact ⟨h.ge, by rw [h]; norm_num⟩
  let i : C(↥(sphere (0 : Plane) 1), ↥{v : Plane | 1 ≤ ‖v‖ ∧ ‖v‖ < 2}) :=
    ⟨fun v => ⟨v.1, hi v⟩, continuous_subtype_val.subtype_mk hi⟩
  let r : C(↥{v : Plane | 1 ≤ ‖v‖ ∧ ‖v‖ < 2}, ↥(sphere (0 : Plane) 1)) :=
    ⟨fun v => ⟨‖(v : Plane)‖⁻¹ • (v : Plane), mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos v).ne'])⟩,
      (hcinv.smul continuous_subtype_val).subtype_mk _⟩
  have hH : ∀ p : unitInterval × ↥{v : Plane | 1 ≤ ‖v‖ ∧ ‖v‖ < 2},
      ((p.1 : ℝ) + (1 - (p.1 : ℝ)) * ‖(p.2 : Plane)‖⁻¹) • (p.2 : Plane) ∈
        {v : Plane | 1 ≤ ‖v‖ ∧ ‖v‖ < 2} := by
    intro p
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have hn := p.2.2.1
    have hn' := p.2.2.2
    have hc := inv_pos.2 (hpos p.2)
    have key : ‖((p.1 : ℝ) + (1 - (p.1 : ℝ)) * ‖(p.2 : Plane)‖⁻¹) • (p.2 : Plane)‖ =
        (p.1 : ℝ) * ‖(p.2 : Plane)‖ + (1 - (p.1 : ℝ)) := by
      rw [norm_smul, Real.norm_of_nonneg (by nlinarith), add_mul, mul_assoc,
        inv_mul_cancel₀ (hpos p.2).ne', mul_one]
    constructor <;> rw [key] <;> nlinarith
  let H : C(unitInterval × ↥{v : Plane | 1 ≤ ‖v‖ ∧ ‖v‖ < 2},
      ↥{v : Plane | 1 ≤ ‖v‖ ∧ ‖v‖ < 2}) :=
    ⟨fun p => ⟨_, hH p⟩, Continuous.subtype_mk
      (((continuous_subtype_val.comp continuous_fst).add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (hcinv.comp continuous_snd))).smul (continuous_subtype_val.comp continuous_snd)) _⟩
  have hri : r.comp i = ContinuousMap.id _ := by
    ext1 v
    apply Subtype.ext
    change ‖(v : Plane)‖⁻¹ • (v : Plane) = v
    rw [mem_sphere_zero_iff_norm.1 v.2, inv_one, one_smul]
  refine ⟨⟨i, r, ?_, ⟨⟨H, fun v => ?_, fun v => ?_⟩⟩⟩, fun v => rfl⟩
  · rw [hri]
  · apply Subtype.ext
    simp [H, i, r]
  · apply Subtype.ext
    simp [H]

/-- The inclusion into the torus maps the rim into the closed disc of the chart. -/
theorem mapsTo_val_cap :
    MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥holed, Circle × Circle))
      {p : ↥holed | (p : Circle × Circle) ∈ rim} cap :=
  fun _ hp => image_mono sphere_subset_closedBall hp

/-- `H_k(Σ, ∂Σ) → H_k(T, D)` is bijective: excise the open disc. -/
theorem bijective_map_val_cap (k : ℕ) :
    Function.Bijective (relativeHomology.map ℤ
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥holed, Circle × Circle))
      (subset_univ {p : ↥holed | (p : Circle × Circle) ∈ rim}) (subset_univ cap) (mapsTo_univ _ _)
      mapsTo_val_cap k).hom := by
  have b₁ := relativeHomology.isIso_map_subtype_val ℤ rim_subset k
  -- enlarge the circle to the part of the bigger disc
  have hA : MapsTo (ContinuousMap.id (Circle × Circle)) rim (bigCap \ chart '' ball 0 1) := by
    rintro _ ⟨v, hv, rfl⟩
    have hn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    exact ⟨⟨v, mem_ball_zero_iff.2 (by rw [hn]; norm_num), rfl⟩,
      (mem_holed_iff _).1 (rim_subset ⟨v, hv, rfl⟩)⟩
  have hholed : holed = univ \ chart '' ball 0 1 := by
    ext p
    simp [mem_holed_iff]
  have hsub : bigCap \ chart '' ball 0 1 ⊆ holed := fun p hp => (mem_holed_iff p).2 hp.2
  obtain ⟨e, he⟩ := exists_homotopyEquiv_circle_annulus
  have hann : bigCap \ chart '' ball 0 1 = chart '' {v : Plane | 1 ≤ ‖v‖ ∧ ‖v‖ < 2} := by
    rw [bigCap, ← image_sdiff isOpenEmbedding_chart.injective]
    congr 1
    ext v
    simp [and_comm]
  have b₂ := relativeHomology.isIso_map_of_quasiIso ℤ (ContinuousMap.id (Circle × Circle))
    rim_subset hsub (mapsTo_id holed) hA (quasiIso_singularChainMap_restrictPair_id_self ℤ _)
    (quasiIso_singularChainMap_restrictPair_of_image ℤ isOpenEmbedding_chart.isEmbedding e he rfl
      hann hA) k
  have b₃ := relativeHomology.isIso_map_excision' ℤ (Z := chart '' ball 0 1) (O := bigCap)
    (subset_univ bigCap) hsub hholed rfl (isOpenEmbedding_chart.isOpenMap _ isOpen_ball)
    (fun p hp => by
      have h := closure_minimal (image_mono ball_subset_closedBall)
        (((isCompact_closedBall (0 : Plane) 1).image isOpenEmbedding_chart.continuous).isClosed)
        hp.1
      exact image_mono (closedBall_subset_ball one_lt_two) h)
    inter_subset_left (mapsTo_univ _ _) (fun _ hp => hp.1) k
  -- the closed disc and the bigger open disc are contractible
  have hcap : MapsTo (ContinuousMap.id (Circle × Circle)) cap bigCap := fun p hp =>
    image_mono (closedBall_subset_ball one_lt_two) hp
  have : ContractibleSpace ↥(closedBall (0 : Plane) 1) :=
    (convex_closedBall (0 : Plane) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace ↥(ball (0 : Plane) 2) :=
    (convex_ball (0 : Plane) 2).contractibleSpace ⟨0, mem_ball_self two_pos⟩
  have : ContractibleSpace ↥cap :=
    contractibleSpace_image isOpenEmbedding_chart.isEmbedding _ rfl
  have : ContractibleSpace ↥bigCap :=
    contractibleSpace_image isOpenEmbedding_chart.isEmbedding _ rfl
  have b₄ := relativeHomology.isIso_map_of_quasiIso ℤ (ContinuousMap.id (Circle × Circle))
    (subset_univ cap) (subset_univ bigCap) (mapsTo_univ _ _) hcap
    (quasiIso_singularChainMap_restrictPair_id_self ℤ _)
    (quasiIso_singularChainMap_of_contractibleSpace ℤ _) k
  set val : C(↥holed, Circle × Circle) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : relativeHomology.map ℤ val (subset_univ {p : ↥holed | (p : Circle × Circle) ∈ rim})
        (subset_univ cap) (mapsTo_univ _ _) mapsTo_val_cap k ≫
      relativeHomology.map ℤ (ContinuousMap.id _) (subset_univ cap) (subset_univ bigCap)
        (mapsTo_univ _ _) hcap k =
      relativeHomology.map ℤ val (subset_univ {p : ↥holed | (p : Circle × Circle) ∈ rim})
          rim_subset (fun p _ => p.2) (fun _ hp => hp) k ≫
        relativeHomology.map ℤ (ContinuousMap.id _) rim_subset hsub (mapsTo_id holed) hA k ≫
        relativeHomology.map ℤ (ContinuousMap.id _) hsub (subset_univ bigCap) (mapsTo_univ _ _)
          (fun _ hp => hp.1) k := by
    refine (relativeHomology.map_comp ℤ val (ContinuousMap.id _) _ _ _ _ _ _ _ k).symm.trans ?_
    refine Eq.trans ?_ (congrArg (relativeHomology.map ℤ val (subset_univ _) rim_subset
      (fun p _ => p.2) (fun _ hp => hp) k ≫ ·) (relativeHomology.map_comp ℤ (ContinuousMap.id _)
        (ContinuousMap.id _) rim_subset hsub (subset_univ bigCap) (mapsTo_id holed) hA
        (mapsTo_univ _ _) (fun _ hp => hp.1) k))
    exact relativeHomology.map_comp ℤ val _ _ rim_subset (subset_univ bigCap) _ _
      (mapsTo_univ _ _) (fun p hp => (hA hp).1) k
  have hiso : IsIso (relativeHomology.map ℤ val
      (subset_univ {p : ↥holed | (p : Circle × Circle) ∈ rim}) (subset_univ cap) (mapsTo_univ _ _)
      mapsTo_val_cap k ≫ relativeHomology.map ℤ (ContinuousMap.id _) (subset_univ cap)
        (subset_univ bigCap) (mapsTo_univ _ _) hcap k) := by
    rw [hcomp]
    infer_instance
  have := IsIso.of_isIso_comp_right (relativeHomology.map ℤ val
      (subset_univ {p : ↥holed | (p : Circle × Circle) ∈ rim}) (subset_univ cap) (mapsTo_univ _ _)
      mapsTo_val_cap k) (relativeHomology.map ℤ (ContinuousMap.id _) (subset_univ cap)
        (subset_univ bigCap) (mapsTo_univ _ _) hcap k)
  exact ConcreteCategory.bijective_of_isIso _

/-- A class of the holed torus modulo its circle restricting to generators. -/
theorem exists_class :
    ∃ z : relativeHomology ℤ (univ : Set ↥holed) {p : ↥holed | (p : Circle × Circle) ∈ rim}
        (subset_univ _) 2,
      ∀ (x : ↥holed) (_ : (x : Circle × Circle) ∉ rim)
        (hm : MapsTo (ContinuousMap.id ↥holed) {p : ↥holed | (p : Circle × Circle) ∈ rim}
          ({x}ᶜ : Set ↥holed)),
        Submodule.span ℤ {(relativeHomology.map ℤ (ContinuousMap.id ↥holed)
          (subset_univ {p : ↥holed | (p : Circle × Circle) ∈ rim}) (subset_univ ({x}ᶜ : Set _))
          (mapsTo_univ _ _) hm 2).hom z} = ⊤ := by
  obtain ⟨β, hβ⟩ := exists_torus_span_local
  obtain ⟨z, hz⟩ := (bijective_map_val_cap 2).2
    ((relativeHomology.fromAbsolute ℤ univ cap (subset_univ _) 2).hom β)
  refine ⟨z, fun x hx hm => ?_⟩
  set val : C(↥holed, Circle × Circle) := ⟨Subtype.val, continuous_subtype_val⟩
  have hxcap : (x : Circle × Circle) ∉ cap := by
    rintro ⟨v, hv, e⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hv) with h | h
    · exact (mem_holed_iff _).1 x.2 ⟨v, mem_ball_zero_iff.2 h, e⟩
    · exact hx ⟨v, mem_sphere_zero_iff_norm.2 h, e⟩
  have hm₁ : MapsTo (ContinuousMap.id (Circle × Circle)) cap ({x.1}ᶜ : Set _) := fun p hp h =>
    hxcap (mem_singleton_iff.1 h ▸ hp)
  have hm₂ : MapsTo val ({x}ᶜ : Set ↥holed) ({x.1}ᶜ : Set _) := fun p hp h =>
    hp (Subtype.ext h)
  -- both local groups receive an open piece of the interior
  let U : Set ↥holed := {p | (p : Circle × Circle) ∉ cap}
  have hcapc : IsClosed cap :=
    ((isCompact_closedBall (0 : Plane) 1).image isOpenEmbedding_chart.continuous).isClosed
  have hU : IsOpen U := hcapc.isOpen_compl.preimage continuous_subtype_val
  let j : C(↥U, ↥holed) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal
  have hvj : IsOpenEmbedding (val.comp j) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have : range (val.comp j) = capᶜ := by
      ext p
      constructor
      · rintro ⟨u, rfl⟩
        exact u.2
      · intro hp
        exact ⟨⟨⟨p, (mem_holed_iff p).2 fun h => hp (image_mono ball_subset_closedBall h)⟩, hp⟩,
          rfl⟩
    rw [this]
    exact hcapc.isOpen_compl
  have hm₃ : MapsTo j ({(⟨x, hxcap⟩ : U)}ᶜ : Set U) ({x}ᶜ : Set _) := fun y hy h =>
    hy (Subtype.ext h)
  have b₁ := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ j hj ⟨x, hxcap⟩
    isClosed_singleton hm₃ 2
  have b₂ := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ (val.comp j) hvj
    ⟨x, hxcap⟩ isClosed_singleton (hm₂.comp hm₃) 2
  have e₂ : relativeHomology.map ℤ (val.comp j) (subset_univ ({(⟨x, hxcap⟩ : U)}ᶜ : Set U))
      (subset_univ ({x.1}ᶜ : Set _)) (mapsTo_univ _ _) (hm₂.comp hm₃) 2 =
      relativeHomology.map ℤ j (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm₃ 2 ≫
        relativeHomology.map ℤ val (subset_univ ({x}ᶜ : Set _)) (subset_univ _) (mapsTo_univ _ _)
          hm₂ 2 :=
    relativeHomology.map_comp ℤ j val (subset_univ _) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) hm₃ (mapsTo_univ _ _) hm₂ 2
  replace b₂ := e₂ ▸ b₂
  have b₃ := (Function.Bijective.of_comp_iff _ b₁).1 b₂
  refine LinearMap.span_singleton_eq_top_of_apply _ b₃.1 ?_
  -- the torus class modulo the disc, restricted
  have e₃ : relativeHomology.map ℤ (ContinuousMap.id ↥holed)
        (subset_univ {p : ↥holed | (p : Circle × Circle) ∈ rim}) (subset_univ ({x}ᶜ : Set _))
        (mapsTo_univ _ _) hm 2 ≫
      relativeHomology.map ℤ val (subset_univ ({x}ᶜ : Set _)) (subset_univ ({x.1}ᶜ : Set _))
        (mapsTo_univ _ _) hm₂ 2 =
      relativeHomology.map ℤ val (subset_univ {p : ↥holed | (p : Circle × Circle) ∈ rim})
        (subset_univ cap) (mapsTo_univ _ _) mapsTo_val_cap 2 ≫
      relativeHomology.map ℤ (ContinuousMap.id _) (subset_univ cap)
        (subset_univ ({x.1}ᶜ : Set _)) (mapsTo_univ _ _) hm₁ 2 := by
    rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
    rfl
  have e₄ := relativeHomology.fromAbsolute_naturality ℤ (ContinuousMap.id (Circle × Circle))
    (subset_univ cap) (subset_univ ({x.1}ᶜ : Set _)) (mapsTo_univ _ _) hm₁ 2
  rw [show singularChainMap ℤ (restrictPair (ContinuousMap.id (Circle × Circle))
    (mapsTo_univ _ (univ : Set (Circle × Circle)))) = 𝟙 _ from singularChainMap_id ℤ,
    HomologicalComplex.homologyMap_id, Category.id_comp] at e₄
  refine Eq.trans ?_ (hβ x.1)
  congr 2
  exact (congrArg (fun φ => φ.hom z) e₃).trans ((congrArg _ hz).trans
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e₄) β))

/-- A base point on the circle. -/
def base : ↥holed :=
  ⟨chart (EuclideanSpace.single 0 1), rim_subset ⟨_, by simp, rfl⟩⟩

/-- The base point has angles `1 / 2` and `0`. -/
theorem base_eq : (base : Circle × Circle) = (Circle.exp (1 / 2), Circle.exp 0) := by
  simp [base, chart, StandardSurface.TorusChain.Genus.disc,
    StandardSurface.TorusChain.Genus.point, StandardSurface.TorusChain.Genus.shrink]
  norm_num

/-- The holed torus has the fundamental class of an orientation. -/
theorem exists_rOrientation :
    ∃ (z : relativeHomology ℤ (univ : Set ↥holed) (manifoldBoundary 2 ↥holed) (subset_univ _) 2)
      (μ : ROrientation ℤ 2 ↥(manifoldBoundary 2 ↥holed)ᶜ), IsRelativeFundamentalClass μ z := by
  obtain ⟨z, hz⟩ := exists_class
  have hcl := isClosed_manifoldBoundary
  obtain ⟨μ, hμ⟩ := exists_rOrientation_of_span_map_eq_top hcl
    (manifoldBoundary_holed.symm ▸ z :) fun x => by
      have key : ∀ (B : Set ↥holed) (hB : {p : ↥holed | (p : Circle × Circle) ∈ rim} = B)
          (hm : MapsTo (ContinuousMap.id ↥holed) B ({x.1}ᶜ : Set _)), Submodule.span ℤ
            {(relativeHomology.map ℤ (ContinuousMap.id ↥holed) (subset_univ B)
              (subset_univ ({x.1}ᶜ : Set _)) (mapsTo_univ _ _) hm 2).hom (hB ▸ z :)} = ⊤ := by
        rintro B rfl hm
        exact hz x.1 (fun h => x.2 ((Set.ext_iff.1 manifoldBoundary_holed x.1).2 h)) hm
      exact key _ manifoldBoundary_holed.symm _
  exact ⟨_, μ, fun x => (hμ x).symm⟩

/-- The base point lies on the circle. -/
theorem base_mem : base ∈ manifoldBoundary 2 ↥holed :=
  (Set.ext_iff.1 manifoldBoundary_holed base).2 ⟨_, by simp, rfl⟩

/-- The fundamental group of the holed torus maps onto the integers. -/
theorem exists_surjective_hom :
    ∃ f : FundamentalGroup ↥holed base →* Multiplicative ℤ, Function.Surjective f := by
  -- the degree on the first circle
  let pr : C(↥holed, Circle) := ⟨fun p => (p : Circle × Circle).1, by fun_prop⟩
  refine ⟨(Circle.fundamentalGroupEquiv (pr base)).toMonoidHom.comp
    (FundamentalGroup.map pr base), ?_⟩
  intro m
  obtain ⟨k, rfl⟩ : ∃ k, Multiplicative.ofAdd k = m := ⟨m.toAdd, rfl⟩
  -- a loop at the height `-1`, with the path up to it
  have harg : ∀ s : ℝ, 0 ≤ s → s ≤ Real.pi →
      Complex.arg ((Circle.exp s : Circle) : ℂ) = s := fun s h0 h1 =>
    Circle.arg_exp (by linarith [Real.pi_pos]) h1
  have hhigh : ∀ s : ℝ, (Circle.exp s, Circle.exp Real.pi) ∈ holed := by
    intro s
    rw [mem_holed_iff, StandardSurface.TorusChain.Genus.image_disc_ball]
    intro h
    have h' : distSqTo 1 (Circle.exp s, Circle.exp Real.pi) < 1 / 4 := h
    rw [StandardSurface.TorusChain.Genus.distSqTo_one] at h'
    change Complex.arg _ ^ 2 + Complex.arg ((Circle.exp Real.pi : Circle) : ℂ) ^ 2 < 1 / 4 at h'
    rw [harg Real.pi Real.pi_pos.le le_rfl] at h'
    nlinarith [Real.pi_gt_three, sq_nonneg (Complex.arg ((Circle.exp s : Circle) : ℂ))]
  have hside : ∀ s : unitInterval,
      (Circle.exp (1 / 2), Circle.exp ((s : ℝ) * Real.pi)) ∈ holed := by
    intro s
    rw [mem_holed_iff, StandardSurface.TorusChain.Genus.image_disc_ball]
    intro h
    have h' : distSqTo 1 (Circle.exp (1 / 2), Circle.exp ((s : ℝ) * Real.pi)) < 1 / 4 := h
    rw [StandardSurface.TorusChain.Genus.distSqTo_one] at h'
    change Complex.arg ((Circle.exp (1 / 2) : Circle) : ℂ) ^ 2 + Complex.arg _ ^ 2 < 1 / 4 at h'
    rw [harg (1 / 2) (by norm_num) (by linarith [Real.pi_gt_three])] at h'
    nlinarith [sq_nonneg (Complex.arg ((Circle.exp ((s : ℝ) * Real.pi) : Circle) : ℂ))]
  let q : ↥holed := ⟨(Circle.exp (1 / 2), Circle.exp Real.pi), hhigh _⟩
  let δ : Path base q :=
    { toFun := fun s => ⟨_, hside s⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := Subtype.ext (by rw [base_eq]; simp)
      target' := Subtype.ext (by simp [q]) }
  let γ : Path q q :=
    { toFun := fun t => ⟨(Circle.loop (1 / 2) k t, Circle.exp Real.pi), hhigh _⟩
      continuous_toFun := ((Circle.loop (1 / 2) k).continuous.prodMk continuous_const).subtype_mk _
      source' := Subtype.ext (Prod.ext (Circle.loop (1 / 2) k).source rfl)
      target' := Subtype.ext (Prod.ext (Circle.loop (1 / 2) k).target rfl) }
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((δ.trans γ).trans δ.symm)), ?_⟩
  have hb : Circle.exp (1 / 2) = pr base := by
    change _ = (base : Circle × Circle).1
    rw [base_eq]
  -- its image is the loop running `k` times round the circle
  have hpath : ((δ.trans γ).trans δ.symm).map pr.continuous =
      (((Path.refl (Circle.exp (1 / 2))).trans (Circle.loop (1 / 2) k)).trans
        (Path.refl (Circle.exp (1 / 2))).symm).cast hb.symm hb.symm := by
    ext t
    simp only [Path.map_coe, Function.comp_apply, Path.cast_coe, Path.trans_apply]
    split_ifs <;> rfl
  have hhom : ((((Path.refl (Circle.exp (1 / 2))).trans (Circle.loop (1 / 2) k)).trans
      (Path.refl (Circle.exp (1 / 2))).symm)).Homotopic (Circle.loop (1 / 2) k) := by
    rw [Path.refl_symm]
    exact ⟨(Path.Homotopy.transRefl _).trans (Path.Homotopy.reflTrans _)⟩
  have key : ∀ (c : Circle) (hc : Circle.exp (1 / 2) = c) (p : Path (Circle.exp (1 / 2))
      (Circle.exp (1 / 2))), p.Homotopic (Circle.loop (1 / 2) k) →
      Circle.fundamentalGroupEquiv c (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (p.cast hc.symm hc.symm))) = Multiplicative.ofAdd k := by
    rintro c rfl p hp
    rw [show Path.Homotopic.Quotient.mk (p.cast rfl rfl) =
      Path.Homotopic.Quotient.mk (Circle.loop (1 / 2) k) from Quotient.sound hp]
    exact Circle.fundamentalGroupEquiv_loop (1 / 2) k
  refine Eq.trans ?_ (key _ hb _ hhom)
  change Circle.fundamentalGroupEquiv (pr base) _ = _
  congr 1
  exact congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) hpath

end HomologyCylinder.HoledTorus
