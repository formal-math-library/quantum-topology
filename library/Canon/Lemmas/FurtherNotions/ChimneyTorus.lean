/-
Hyperbolic manifolds glued from one chimney, above a polygon whose sides are glued to a torus.
-/
import Canon.Geometry.GX.Holonomy
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Covering.OrbitSpace
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Geometry.GX.Developing
import Canon.Lemmas.FurtherNotions.PlaneSimilarity
import Mathlib.Analysis.Complex.Convex

/-!
# Hyperbolic manifolds glued from a chimney

Let a torus with a similarity structure be glued from one convex polygon by similarities. The
product of the torus and a half-line is then glued from the chimney above the polygon, the set of
the points of the upper half-space that lie above it, by the isometries that extend the
similarities.

## Main definitions

* `FurtherNotions.ChimneyTorus`: a torus with a similarity structure, glued from a convex polygon.
* `FurtherNotions.ChimneyTorus.Space T`: the product of the torus and a half-line.
* `FurtherNotions.ChimneyTorus.pair T`: its hyperbolic structure, with developing map and holonomy.
-/

open Topology Filter Hyperbolic
open scoped Complex

noncomputable section

namespace FurtherNotions

open planeSimilarities

/-- A torus `ℂ / Λ` with a similarity structure, given by its developing map and holonomy, which is
glued from a convex polygon. -/
structure ChimneyTorus where
  /-- The lattice of the torus. -/
  Λ : AddSubgroup ℂ
  /-- The lattice is discrete. -/
  isDiscrete : IsDiscrete (Λ : Set ℂ)
  /-- The developing map of the torus. -/
  dev : ℂ → ℂ
  /-- The developing map is a local homeomorphism. -/
  isLocalHomeomorph_dev : IsLocalHomeomorph dev
  /-- The holonomy of the torus. -/
  hol : Multiplicative Λ →* planeSimilarities
  /-- The developing map is equivariant. -/
  dev_smul : ∀ (γ : Multiplicative Λ) (w : ℂ), dev (γ • w) = hol γ • dev w
  /-- A scale for the heights above the points of the plane. -/
  size : ℂ → ℝ
  /-- The scale is continuous. -/
  continuous_size : Continuous size
  /-- The scale is positive. -/
  size_pos : ∀ w, 0 < size (dev w)
  /-- The holonomy multiplies the scale by its stretch factors. -/
  size_smul : ∀ γ w, size (hol γ • dev w) = stretch (hol γ) * size (dev w)
  /-- The vertices of the polygon. -/
  V : Set ℂ
  /-- The polygon has finitely many vertices. -/
  finite_V : V.Finite
  /-- An interior point of the polygon. -/
  centre : ℂ
  /-- The images of this point under the reflections in the sides of the polygon. -/
  A : Set ℂ
  /-- The polygon has finitely many sides. -/
  finite_A : A.Finite
  /-- The polygon is cut out by its sides. -/
  hull_eq : convexHull ℝ V = {z | ∀ a ∈ A, ‖z - centre‖ ≤ ‖z - a‖}
  /-- A lift of the polygon to the universal cover. -/
  sec : ℂ → ℂ
  /-- The lift is continuous. -/
  continuousOn_sec : ContinuousOn sec (convexHull ℝ V)
  /-- The lift develops to the polygon. -/
  dev_sec : ∀ z ∈ convexHull ℝ V, dev (sec z) = z
  /-- The translates of the lifted polygon cover the plane. -/
  exists_smul_sec : ∀ w, ∃ γ : Multiplicative Λ, ∃ z ∈ convexHull ℝ V, γ • sec z = w
  /-- No interior point of the polygon is glued to another point. -/
  eq_of_smul_sec : ∀ z ∈ interior (convexHull ℝ V), ∀ z' ∈ convexHull ℝ V,
    ∀ γ : Multiplicative Λ, γ • sec z = sec z' → z = z'
  /-- The holonomy takes convex polygons to convex polygons. -/
  smul_hull : ∀ γ, (fun z => hol γ • z) '' convexHull ℝ V = convexHull ℝ ((fun z => hol γ • z) '' V)

namespace ChimneyTorus

variable (T : ChimneyTorus)

/-- The product of the torus and a half-line. -/
abbrev Space : Type := (ℂ ⧸ T.Λ) × Set.Ioi (0 : ℝ)

/-- The lattice acts on the universal cover of the product by translations of the plane. -/
@[reducible]
def action : MulAction (Multiplicative T.Λ) (ℂ × Set.Ioi (0 : ℝ)) where
  smul γ p := (γ • p.1, p.2)
  one_smul p := Prod.ext (one_smul _ p.1) rfl
  mul_smul γ δ p := Prod.ext (mul_smul γ δ p.1) rfl

attribute [local instance] action

/-- The plane is the universal cover of the torus. -/
theorem isQuotientCoveringMap_mk :
    IsQuotientCoveringMap (QuotientAddGroup.mk : ℂ → ℂ ⧸ T.Λ) (Multiplicative T.Λ) :=
  (T.Λ.isAddQuotientCoveringMap_of_comm T.isDiscrete).toMultiplicative

/-- The projection of the universal cover to the product of the torus and a half-line. -/
def proj : ℂ × Set.Ioi (0 : ℝ) → T.Space := Prod.map QuotientAddGroup.mk id

/-- The projection of the universal cover is continuous. -/
theorem continuous_proj : Continuous T.proj :=
  continuous_quot_mk.prodMap continuous_id

/-- The product of the plane and a half-line is the universal cover of the product of the torus and
a half-line. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap T.proj (Multiplicative T.Λ) := by
  have h := T.isQuotientCoveringMap_mk
  refine
    { toIsQuotientMap := ((h.isOpenQuotientMap).prodMap .id).isQuotientMap
      continuous_const_smul := fun γ =>
        ((h.continuous_const_smul γ).comp continuous_fst).prodMk continuous_snd
      apply_eq_iff_mem_orbit := fun {p q} => ?_
      disjoint := fun p => ?_ }
  · constructor
    · intro hpq
      obtain ⟨γ, hγ⟩ := h.apply_eq_iff_mem_orbit.1 (congrArg Prod.fst hpq)
      exact ⟨γ, Prod.ext hγ (congrArg Prod.snd hpq).symm⟩
    · rintro ⟨γ, rfl⟩
      exact Prod.ext (h.map_smul γ) rfl
  · obtain ⟨U, hU, hγ⟩ := h.disjoint p.1
    refine ⟨U ×ˢ Set.univ, prod_mem_nhds hU univ_mem, fun γ => ?_⟩
    rintro ⟨_, ⟨q, hq, rfl⟩, hq'⟩
    exact hγ γ ⟨_, ⟨q.1, hq.1, rfl⟩, hq'.1⟩

/-- The developing map of the product: heights are multiplied by the scale. -/
def develop (p : ℂ × Set.Ioi (0 : ℝ)) : Hyperbolic.UpperHalfSpace :=
  .mk (T.dev p.1) (p.2 * T.size (T.dev p.1)) (mul_pos p.2.2 (T.size_pos _))

/-- The developing map of the torus is continuous. -/
theorem continuous_dev : Continuous T.dev := T.isLocalHomeomorph_dev.continuous

/-- The developing map of the product is a local homeomorphism. -/
theorem isLocalHomeomorph_develop : IsLocalHomeomorph T.develop := by
  have hs : Continuous fun w => T.size (T.dev w) := T.continuous_size.comp T.continuous_dev
  let B : ℂ × Set.Ioi (0 : ℝ) ≃ₜ ℂ × Set.Ioi (0 : ℝ) :=
    { toFun p := (p.1, ⟨p.2 * T.size (T.dev p.1), mul_pos p.2.2 (T.size_pos _)⟩)
      invFun p := (p.1, ⟨p.2 / T.size (T.dev p.1), div_pos p.2.2 (T.size_pos _)⟩)
      left_inv p := Prod.ext rfl (Subtype.ext (mul_div_cancel_right₀ _ (T.size_pos _).ne'))
      right_inv p := Prod.ext rfl (Subtype.ext (div_mul_cancel₀ _ (T.size_pos _).ne'))
      continuous_toFun := continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).mul
        (hs.comp continuous_fst)).subtype_mk _)
      continuous_invFun := continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).div
        (hs.comp continuous_fst) fun p => (T.size_pos _).ne').subtype_mk _) }
  have hC : Continuous fun p : ℂ × Set.Ioi (0 : ℝ) =>
      (⟨(p.1, (p.2 : ℝ)), p.2.2⟩ : {q : ℂ × ℝ // 0 < q.2}) :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let C : ℂ × Set.Ioi (0 : ℝ) ≃ₜ Hyperbolic.UpperHalfSpace :=
    { toFun p := .mk p.1 p.2 p.2.2
      invFun p := (p.z, ⟨p.t, p.t_pos⟩)
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := Hyperbolic.UpperHalfSpace.homeomorphSubtype.symm.continuous.comp hC
      continuous_invFun :=
        (continuous_fst.comp Hyperbolic.UpperHalfSpace.continuous_coords).prodMk
          ((continuous_snd.comp Hyperbolic.UpperHalfSpace.continuous_coords).subtype_mk _) }
  have h : IsLocalHomeomorph (Prod.map T.dev (id : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ))) := by
    intro p
    obtain ⟨e, he, h⟩ := T.isLocalHomeomorph_dev p.1
    exact ⟨e.prod (OpenPartialHomeomorph.refl _), ⟨he, trivial⟩, by rw [h]; rfl⟩
  exact C.isLocalHomeomorph.comp (h.comp B.isLocalHomeomorph)

/-- The hyperbolic structure of the product, with its developing map and holonomy. -/
def pair : DevelopingPair T.isQuotientCoveringMap_proj.homeomorphQuotient := by
  have hcl : IsClosed (T.Λ : Set ℂ) := by
    have : DiscreteTopology T.Λ := T.isDiscrete.1
    exact T.Λ.isClosed_of_discrete
  have h1 : SimplyConnectedSpace (Set.Ioi (0 : ℝ)) := by
    have := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, Set.mem_Ioi.2 one_pos⟩
    exact SimplyConnectedSpace.ofContractible _
  refine DevelopingPair.ofDev _ T.isQuotientCoveringMap_proj.quotientMk SimplyConnectedSpace.prod
    T.develop (extend.comp T.hol) T.isLocalHomeomorph_develop fun γ p =>
      Hyperbolic.UpperHalfSpace.ext (T.dev_smul γ p.1) ?_
  change (p.2 : ℝ) * T.size (T.dev (γ • p.1)) = stretch (T.hol γ) * (p.2 * T.size (T.dev p.1))
  rw [T.dev_smul, T.size_smul]
  ring

/-- The polygon. -/
abbrev hull : Set ℂ := convexHull ℝ T.V

/-- The polygon is compact. -/
theorem isCompact_hull : IsCompact T.hull := T.finite_V.isCompact_convexHull ℝ

/-- The scale is positive on the polygon. -/
theorem size_pos_of_mem {z : ℂ} (hz : z ∈ T.hull) : 0 < T.size z := by
  rw [← T.dev_sec z hz]
  exact T.size_pos _

/-- The chimney above the polygon. -/
def chimney : Set Hyperbolic.UpperHalfSpace := {p | p.z ∈ T.hull}

/-- A point of the universal cover that develops to a given point of the chimney. -/
def lift (p : T.chimney) : ℂ × Set.Ioi (0 : ℝ) :=
  (T.sec p.1.z, ⟨p.1.t / T.size p.1.z, div_pos p.1.t_pos (T.size_pos_of_mem p.2)⟩)

/-- The gluing of the chimney. -/
def glue (p : T.chimney) : T.Space := T.proj (T.lift p)

/-- The lift of a point of the chimney develops to this point. -/
theorem develop_lift (p : T.chimney) : T.develop (T.lift p) = p.1 := by
  refine Hyperbolic.UpperHalfSpace.ext (T.dev_sec _ p.2) ?_
  change p.1.t / T.size p.1.z * T.size (T.dev (T.sec p.1.z)) = p.1.t
  rw [T.dev_sec _ p.2, div_mul_cancel₀ _ (T.size_pos_of_mem p.2).ne']

/-- The plane coordinate of the upper half-space is continuous. -/
theorem continuous_z : Continuous fun p : Hyperbolic.UpperHalfSpace => p.z :=
  continuous_fst.comp Hyperbolic.UpperHalfSpace.continuous_coords

/-- The height in the upper half-space is continuous. -/
theorem continuous_t : Continuous fun p : Hyperbolic.UpperHalfSpace => p.t :=
  continuous_snd.comp Hyperbolic.UpperHalfSpace.continuous_coords

/-- The plane coordinate of the upper half-space is an open map. -/
theorem isOpenMap_z : IsOpenMap fun p : Hyperbolic.UpperHalfSpace => p.z :=
  isOpenMap_fst.comp Hyperbolic.UpperHalfSpace.isOpenEmbedding_coords.isOpenMap

/-- The lift of the chimney to the universal cover is continuous. -/
theorem continuous_lift : Continuous T.lift := by
  refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
  · exact T.continuousOn_sec.comp_continuous (continuous_z.comp continuous_subtype_val) fun p => p.2
  · exact (continuous_t.comp continuous_subtype_val).div (T.continuous_size.comp
      (continuous_z.comp continuous_subtype_val)) fun p => (T.size_pos_of_mem p.2).ne'

/-- The product of the torus and a half-line is a quotient space of the chimney. -/
theorem isQuotientMap_glue : IsQuotientMap T.glue := by
  have hcl : IsClosed (T.Λ : Set ℂ) := by
    have : DiscreteTopology T.Λ := T.isDiscrete.1
    exact T.Λ.isClosed_of_discrete
  have : CompactSpace T.hull := isCompact_iff_compactSpace.1 T.isCompact_hull
  let c : T.chimney ≃ₜ T.hull × Set.Ioi (0 : ℝ) :=
    { toFun p := (⟨p.1.z, p.2⟩, ⟨p.1.t / T.size p.1.z, div_pos p.1.t_pos (T.size_pos_of_mem p.2)⟩)
      invFun q := ⟨.mk q.1 (q.2 * T.size q.1) (mul_pos q.2.2 (T.size_pos_of_mem q.1.2)), q.1.2⟩
      left_inv p := Subtype.ext (Hyperbolic.UpperHalfSpace.ext rfl
        (div_mul_cancel₀ _ (T.size_pos_of_mem p.2).ne'))
      right_inv q := Prod.ext rfl (Subtype.ext (mul_div_cancel_right₀ _
        (T.size_pos_of_mem q.1.2).ne'))
      continuous_toFun := by
        refine Continuous.prodMk ((continuous_z.comp continuous_subtype_val).subtype_mk _)
          (Continuous.subtype_mk ?_ _)
        exact (continuous_t.comp continuous_subtype_val).div (T.continuous_size.comp
          (continuous_z.comp continuous_subtype_val)) fun p => (T.size_pos_of_mem p.2).ne'
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h : Continuous fun q : T.hull × Set.Ioi (0 : ℝ) =>
            (⟨((q.1 : ℂ), (q.2 : ℝ) * T.size q.1), mul_pos q.2.2 (T.size_pos_of_mem q.1.2)⟩ :
              {q : ℂ × ℝ // 0 < q.2}) := by
          refine Continuous.subtype_mk ?_ _
          exact (continuous_subtype_val.comp continuous_fst).prodMk
            ((continuous_subtype_val.comp continuous_snd).mul
              (T.continuous_size.comp (continuous_subtype_val.comp continuous_fst)))
        exact Hyperbolic.UpperHalfSpace.homeomorphSubtype.symm.continuous.comp h }
  have hsec : Continuous fun z : T.hull => (QuotientAddGroup.mk (T.sec z) : ℂ ⧸ T.Λ) :=
    continuous_quot_mk.comp (continuousOn_iff_continuous_domRestrict.1 T.continuousOn_sec)
  have h : IsProperMap T.glue :=
    (hsec.isProperMap.prodMap isProperMap_id).comp c.isProperMap
  refine h.isClosedMap.isQuotientMap h.continuous fun x => ?_
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective x.1
  obtain ⟨γ, z, hz, hγ⟩ := T.exists_smul_sec w
  refine ⟨c.symm (⟨z, hz⟩, x.2), Prod.ext ?_
    (congrArg Prod.snd (c.apply_symm_apply (⟨z, hz⟩, x.2)) :)⟩
  change (QuotientAddGroup.mk (T.sec z) : ℂ ⧸ T.Λ) = x.1
  rw [← hw, ← hγ]
  exact (T.isQuotientCoveringMap_mk.map_smul γ).symm

/-- An interior point of the chimney is not glued to any other point. -/
theorem eq_of_glue_eq (p q : T.chimney) (h : T.glue p = T.glue q)
    (hp : p.1 ∈ interior T.chimney) : p = q := by
  have h1 : p.1.z ∈ interior T.hull :=
    isOpenMap_z.interior_preimage_subset_preimage_interior (s := T.hull) hp
  obtain ⟨γ, hγ⟩ := T.isQuotientCoveringMap_mk.apply_eq_iff_mem_orbit.1 (congrArg Prod.fst h).symm
  have h2 : p.1.z = q.1.z := T.eq_of_smul_sec _ h1 _ q.2 γ hγ
  have h3 : p.1.t / T.size p.1.z = q.1.t / T.size q.1.z := congrArg (fun x => (x.2 : ℝ)) h
  rw [← h2, div_left_inj' (T.size_pos_of_mem p.2).ne'] at h3
  exact Subtype.ext (Hyperbolic.UpperHalfSpace.ext h2 h3)

/-- Finitely many isometries do the gluing of the chimney. -/
theorem exists_isometries : ∃ S : Set (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
    S.Finite ∧ ∀ p q : T.chimney, T.glue p = T.glue q → ∃ g ∈ S, g p = q := by
  have : DiscreteTopology T.Λ := T.isDiscrete.1
  have hK : IsCompact (T.sec '' T.hull) := T.isCompact_hull.image_of_continuousOn T.continuousOn_sec
  have hΛ : IsClosed (T.Λ : Set ℂ) := T.Λ.isClosed_of_discrete
  have hfin : {γ : T.Λ | (γ : ℂ) ∈ (fun p : ℂ × ℂ => p.2 - p.1) ''
      ((T.sec '' T.hull) ×ˢ (T.sec '' T.hull))}.Finite := by
    refine IsCompact.finite_of_discrete (hΛ.isClosedEmbedding_subtypeVal.isCompact_preimage ?_)
    exact (hK.prod hK).image (continuous_snd.sub continuous_fst)
  refine ⟨_, hfin.image fun γ => extend (T.hol (.ofAdd γ)), fun p q h => ?_⟩
  obtain ⟨γ, hγ⟩ := T.isQuotientCoveringMap_mk.apply_eq_iff_mem_orbit.1 (congrArg Prod.fst h).symm
  have hγ' : (γ.toAdd : ℂ) + T.sec p.1.z = T.sec q.1.z := hγ
  have hz : T.hol γ • p.1.z = q.1.z := by
    rw [← T.dev_sec _ p.2, ← T.dev_smul, ← T.dev_sec _ q.2]
    exact congrArg T.dev hγ
  have ht : p.1.t / T.size p.1.z = q.1.t / T.size q.1.z := congrArg (fun x => (x.2 : ℝ)) h
  refine ⟨extend (T.hol γ), ⟨γ.toAdd, ⟨(T.sec p.1.z, T.sec q.1.z),
    ⟨Set.mem_image_of_mem _ p.2, Set.mem_image_of_mem _ q.2⟩, (eq_sub_of_add_eq hγ').symm⟩, rfl⟩,
    Hyperbolic.UpperHalfSpace.ext hz ?_⟩
  have h1 := T.size_smul γ (T.sec p.1.z)
  rw [T.dev_sec _ p.2, hz] at h1
  rw [h1, div_eq_div_iff (T.size_pos_of_mem p.2).ne' (by
    rw [← h1]
    exact (T.size_pos_of_mem q.2).ne')] at ht
  change stretch (T.hol γ) * p.1.t = q.1.t
  refine mul_right_cancel₀ (T.size_pos_of_mem p.2).ne' ?_
  linarith

/-- The gluing of the chimney is locally an isometry. -/
theorem glue_eventuallyEq (p : T.chimney) (φ : OpenPartialHomeomorph T.Space _)
    (hφ : φ ∈ T.pair.atlas) (hp : T.glue p ∈ φ.source) :
    ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ∀ᶠ q in 𝓝 p,
      φ (T.glue q) = g q := by
  obtain ⟨g, hg⟩ := hφ (T.lift p) hp
  refine ⟨g, ?_⟩
  filter_upwards [(T.continuous_lift.tendsto p).eventually hg] with q hq
  exact hq.trans (congrArg g (T.develop_lift q))

/-- Comparing the distances from two points of height one compares distances in the plane. -/
theorem dist_mk_one_le_iff (p : Hyperbolic.UpperHalfSpace) (a b : ℂ) :
    dist p (.mk a 1 one_pos) ≤ dist p (.mk b 1 one_pos) ↔ ‖p.z - a‖ ≤ ‖p.z - b‖ := by
  have ht := p.t_pos
  rw [← abs_of_nonneg (dist_nonneg (x := p) (y := .mk a 1 one_pos)),
    ← abs_of_nonneg (dist_nonneg (x := p) (y := .mk b 1 one_pos)), ← Real.cosh_le_cosh,
    Hyperbolic.UpperHalfSpace.cosh_dist, Hyperbolic.UpperHalfSpace.cosh_dist, add_le_add_iff_left,
    Hyperbolic.UpperHalfSpace.mk_z, Hyperbolic.UpperHalfSpace.mk_z,
    Hyperbolic.UpperHalfSpace.mk_t, Hyperbolic.UpperHalfSpace.mk_t,
    div_le_div_iff_of_pos_right (by positivity), add_le_add_iff_right,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- The chimney is the intersection of finitely many half-spaces with a common interior point. -/
theorem exists_halfSpaces : ∃ (c : Hyperbolic.UpperHalfSpace) (A : Set Hyperbolic.UpperHalfSpace),
    A.Finite ∧ T.chimney = {p | ∀ a ∈ A, dist p c ≤ dist p a} := by
  refine ⟨.mk T.centre 1 one_pos, (fun a => .mk a 1 one_pos) '' T.A, T.finite_A.image _, ?_⟩
  ext p
  rw [Set.mem_ofPred_eq, Set.forall_mem_image]
  simp only [dist_mk_one_le_iff]
  change p.z ∈ convexHull ℝ T.V ↔ _
  rw [T.hull_eq]
  rfl

/-- The similarity structure of the torus. -/
def link : GX.Structure planeSimilarities ℂ (MulAction.orbitRel.Quotient (Multiplicative T.Λ) ℂ) :=
  GX.Structure.ofDeveloping T.isQuotientCoveringMap_mk.quotientMk T.isLocalHomeomorph_dev T.hol
    T.dev_smul

/-- The maps `dev` and `hol` are a developing map and the holonomy of the torus. -/
theorem isHolonomy : T.link.IsHolonomy (Quotient.mk (MulAction.orbitRel (Multiplicative T.Λ) ℂ))
    T.dev T.hol := by
  have hp := T.isQuotientCoveringMap_mk.quotientMk
  have hD := T.isLocalHomeomorph_dev
  obtain ⟨φ, hφ, h0, h⟩ := GX.exists_mem_developingCharts_eventually_eq
    hp.isCoveringMap.isLocalHomeomorph hD 0
  exact ⟨hp, ⟨φ, 0, eq_of_forall_mem_smul_eq, hp.isCoveringMap, hp.surjective,
    GX.Structure.developingCharts_subset_atlas_ofDeveloping hp hD T.hol T.dev_smul hφ, h0, h,
    fun e _ hψ he => GX.Structure.eventually_eq_smul_of_mem_atlas_ofDeveloping hp hD T.hol
      T.dev_smul e hψ he⟩, T.dev_smul⟩

/-- The torus is compact. -/
theorem compactSpace_link :
    CompactSpace (MulAction.orbitRel.Quotient (Multiplicative T.Λ) ℂ) := by
  have : CompactSpace T.hull := isCompact_iff_compactSpace.1 T.isCompact_hull
  have h : Continuous fun z : T.hull =>
      Quotient.mk (MulAction.orbitRel (Multiplicative T.Λ) ℂ) (T.sec z) :=
    continuous_quot_mk.comp (continuousOn_iff_continuous_domRestrict.1 T.continuousOn_sec)
  refine ⟨Set.range_eq_univ.2 (fun x => ?_) ▸ isCompact_range h⟩
  obtain ⟨w, rfl⟩ := Quotient.exists_rep x
  obtain ⟨γ, z, hz, rfl⟩ := T.exists_smul_sec w
  exact ⟨⟨z, hz⟩, (T.isQuotientCoveringMap_mk.quotientMk.map_smul γ).symm⟩

/-- The point of height `t` on the ray over the point `x` of the universal cover of the torus. -/
def ray (x : ℂ) (t : ℝ) (ht : 0 < t) : T.Space :=
  T.proj (x, ⟨t / T.size (T.dev x), div_pos ht (T.size_pos _)⟩)

/-- Two points of rays agree when a covering transformation takes one to the other. -/
theorem ray_eq_iff (x y : ℂ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    T.ray x s hs = T.ray y t ht ↔
      ∃ γ : Multiplicative T.Λ, γ • x = y ∧ stretch (T.hol γ) * s = t := by
  have h := T.isQuotientCoveringMap_mk
  constructor
  · intro hpq
    obtain ⟨γ, hγ⟩ := h.apply_eq_iff_mem_orbit.1 (congrArg Prod.fst hpq).symm
    refine ⟨γ, hγ, ?_⟩
    have h3 : s / T.size (T.dev x) = t / T.size (T.dev y) := congrArg (fun x => (x.2 : ℝ)) hpq
    have h4 : T.size (T.dev y) = stretch (T.hol γ) * T.size (T.dev x) := by
      rw [← T.size_smul, ← T.dev_smul]
      exact congrArg _ (congrArg _ hγ.symm)
    have h5 := T.size_pos x
    have h6 := stretch_pos (T.hol γ)
    rw [h4] at h3
    field_simp at h3
    linarith
  · rintro ⟨γ, rfl, rfl⟩
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact (h.map_smul γ).symm
    · change s / T.size (T.dev x) = stretch (T.hol γ) * s / T.size (T.dev (γ • x))
      rw [T.dev_smul, T.size_smul, mul_div_mul_left _ _ (stretch_pos _).ne']

/-- The point of height `t` on the ray over `x` has the coordinates `(dev x, t)`, up to an isometry,
in each chart. -/
theorem ray_eventuallyEq (x : ℂ) (t : Set.Ioi (0 : ℝ)) (φ : OpenPartialHomeomorph T.Space _)
    (hφ : φ ∈ T.pair.atlas) (hx : T.ray x t t.2 ∈ φ.source) :
    ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      ∀ᶠ q : ℂ × Set.Ioi (0 : ℝ) in 𝓝 (x, t), T.ray q.1 q.2 q.2.2 ∈ φ.source ∧
        φ (T.ray q.1 q.2 q.2.2) = g (.mk (T.dev q.1) q.2 q.2.2) := by
  obtain ⟨g, hg⟩ := hφ (x, ⟨t / T.size (T.dev x), div_pos t.2 (T.size_pos _)⟩) hx
  refine ⟨g, ?_⟩
  have hc : Continuous fun q : ℂ × Set.Ioi (0 : ℝ) =>
      ((q.1, ⟨q.2 / T.size (T.dev q.1), div_pos q.2.2 (T.size_pos _)⟩) :
        ℂ × Set.Ioi (0 : ℝ)) := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    exact (continuous_subtype_val.comp continuous_snd).div (T.continuous_size.comp
      (T.continuous_dev.comp continuous_fst)) fun q => (T.size_pos _).ne'
  filter_upwards [(hc.tendsto (x, t)).eventually hg,
    (T.continuous_proj.comp hc).continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hx)]
    with q hq hq'
  refine ⟨hq', hq.trans (congrArg g (Hyperbolic.UpperHalfSpace.ext rfl ?_))⟩
  exact div_mul_cancel₀ _ (T.size_pos q.1).ne'

/-- Each ray lies in an isometric copy of the chimney above a polygon of the developed torus. -/
theorem exists_corner (x : ℂ) : ∃ (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (U V : Set ℂ), x ∈ U ∧ IsCompact U ∧ Set.InjOn T.dev U ∧ V.Finite ∧
      T.dev '' U = convexHull ℝ V ∧
      (∀ q : Hyperbolic.UpperHalfSpace, g q ∈ T.chimney ↔ q.z ∈ T.dev '' U) ∧
      ∀ y ∈ U, ∀ (t : ℝ) (ht : 0 < t), ∃ hp : g (.mk (T.dev y) t ht) ∈ T.chimney,
        T.ray y t ht = T.glue ⟨_, hp⟩ := by
  obtain ⟨γ, z, hz, rfl⟩ := T.exists_smul_sec x
  have hdev (w : ℂ) (hw : w ∈ T.hull) : T.dev (γ • T.sec w) = T.hol γ • w := by
    rw [T.dev_smul, T.dev_sec w hw]
  have hU : T.dev '' ((fun w => γ • T.sec w) '' T.hull) = (fun w => T.hol γ • w) '' T.hull := by
    rw [Set.image_image]
    exact Set.image_congr hdev
  have hmem (q : Hyperbolic.UpperHalfSpace) :
      (extend (T.hol γ)).symm q ∈ T.chimney ↔ q.z ∈ (fun w => T.hol γ • w) '' T.hull := by
    have h1 : q.z = T.hol γ • ((extend (T.hol γ)).symm q).z := by
      rw [← extend_z, IsometryEquiv.apply_symm_apply]
    constructor
    · exact fun h => ⟨_, h, h1.symm⟩
    · rintro ⟨w, hw, h⟩
      rw [h1] at h
      obtain rfl : w = ((extend (T.hol γ)).symm q).z := MulAction.injective (T.hol γ) h
      exact hw
  refine ⟨(extend (T.hol γ)).symm, (fun w => γ • T.sec w) '' T.hull, (fun w => T.hol γ • w) '' T.V,
    ⟨z, hz, rfl⟩, ?_, ?_, T.finite_V.image _, hU.trans (T.smul_hull γ), fun q => ?_, ?_⟩
  · exact T.isCompact_hull.image_of_continuousOn
      ((T.isQuotientCoveringMap_mk.continuous_const_smul γ).comp_continuousOn T.continuousOn_sec)
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
    have h1 : T.hol γ • w = T.hol γ • w' := (hdev w hw).symm.trans (h.trans (hdev w' hw'))
    exact congrArg (fun w => γ • T.sec w) (MulAction.injective (T.hol γ) h1)
  · rw [hU]
    exact hmem q
  · rintro _ ⟨w, hw, rfl⟩ t ht
    have hd := hdev w hw
    let q : Hyperbolic.UpperHalfSpace := .mk (T.dev (γ • T.sec w)) t ht
    refine ⟨(hmem q).2 ⟨w, hw, hd.symm⟩, ?_⟩
    have hz : ((extend (T.hol γ)).symm q).z = w := MulAction.injective (T.hol γ) (by
      change T.hol γ • _ = T.hol γ • w
      rw [← extend_z, IsometryEquiv.apply_symm_apply]
      exact hd)
    have ht : stretch (T.hol γ) * ((extend (T.hol γ)).symm q).t = t := by
      rw [← extend_t, IsometryEquiv.apply_symm_apply]
      rfl
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change (QuotientAddGroup.mk (γ • T.sec w) : ℂ ⧸ T.Λ) =
        QuotientAddGroup.mk (T.sec ((extend (T.hol γ)).symm q).z)
      rw [hz]
      exact T.isQuotientCoveringMap_mk.map_smul γ
    · change t / T.size (T.dev (γ • T.sec w)) =
        ((extend (T.hol γ)).symm q).t / T.size ((extend (T.hol γ)).symm q).z
      rw [hz, ← ht, hd, ← T.dev_sec w hw, T.size_smul, mul_div_mul_left _ _ (stretch_pos _).ne']

end ChimneyTorus

end FurtherNotions
