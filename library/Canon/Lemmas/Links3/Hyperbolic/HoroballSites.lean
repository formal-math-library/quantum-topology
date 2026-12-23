/-
The canonical cells of a hyperbolic 3-manifold, orientable or not, as cells of a system of sites.
-/
import Canon.Lemmas.Links3.Hyperbolic.ConeMap
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CanonicalCells

/-!
# The horoballs of a cusped hyperbolic 3-manifold as sites

The vectors of the horoballs at the cusps of a hyperbolic 3-manifold form a system of sites, also
when some deck transformations reverse the orientation.  So a polyhedron of the canonical
decomposition has finitely many vertices.  The deck transformations permute the polyhedra, and only
the identity maps one of them to itself.

## Main definitions

* `Hyperbolic.CompleteStructure.horoballSites`: the system of sites.

## Main results

* `Hyperbolic.CompleteStructure.IsCanonicalCell.finite`: a polyhedron has finitely many vertices.
* `Hyperbolic.CompleteStructure.IsCanonicalCell.image_sphereMap`: deck transformations carry
  polyhedra to polyhedra.
* `Hyperbolic.CompleteStructure.IsCanonicalCell.eq_one`: they do so freely.
-/

noncomputable section

open Set Matrix Topology
open SpineCalculus.EpsteinPenner Hyperbolic.SiteCells
open scoped MatrixGroups OnePoint

namespace Hyperbolic

namespace SiteCells

/-- The polar form is continuous in both arguments. -/
theorem continuous_polar_prod : Continuous fun x : Space × Space => polar x.1 x.2 := by
  simp only [polar_apply]
  fun_prop

/-- Vectors of the light cone that pair to at least one with each other are finitely many below a
bound. -/
theorem finite_polar_le {V : Set Space} (hV : ∀ v ∈ V, v ∈ causal ∧ quad v = 0)
    (h1 : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → 1 ≤ polar v w) {D : Set Space} (hD : IsCompact D)
    (hDf : D ⊆ future) (r : ℝ) : {v ∈ V | ∃ x ∈ D, polar v x ≤ r}.Finite := by
  let u : Space := (1, 1, 0)
  have hu : u ∈ future := ⟨one_pos, by simp [u, quad]⟩
  -- a fixed multiple of `u` below all points of `D`
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ D, y - δ • u ∈ causal := by
    have hopen : IsOpen {p : ℝ × Space | p.2 - p.1 • u ∈ future} :=
      isOpen_future.preimage (by fun_prop)
    obtain ⟨U, V, hU, -, h0, hDV, hUV⟩ := generalized_tube_lemma isCompact_singleton hD hopen
      (fun p hp => by
        obtain ⟨h1, h2⟩ := hp
        rw [mem_singleton_iff] at h1
        show p.2 - p.1 • u ∈ future
        rw [h1, zero_smul, sub_zero]
        exact hDf h2)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 (h0 rfl)
    refine ⟨ε / 2, half_pos hε, fun y hy =>
      future_subset_causal (@hUV (ε / 2, y) ⟨?_, hDV hy⟩)⟩
    exact hball (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; linarith)
  have hfin : (V ∩ {v | v ∈ causal ∧ polar u v ≤ r / δ}).Finite := by
    refine (isCompact_polar_le hu (r / δ)).induction_on (p := fun s => (V ∩ s).Finite) (by simp)
      (fun s t hst ht => ht.subset (inter_subset_inter_right V hst))
      (fun s t hs ht => by rw [inter_union_distrib_left]; exact hs.union ht) fun z _ => ?_
    by_cases hz : quad z = 0
    · have h0 : polar z z < 1 := by rw [polar_self, hz, mul_zero]; exact one_pos
      obtain ⟨U, W, hU, hzU, hW, hzW, hUW⟩ := mem_nhds_prod_iff'.1
        ((isOpen_lt continuous_polar_prod continuous_const).mem_nhds
          (show (z, z) ∈ {p : Space × Space | polar p.1 p.2 < 1} from h0))
      refine ⟨U ∩ W, nhdsWithin_le_nhds ((hU.inter hW).mem_nhds ⟨hzU, hzW⟩),
        Set.Subsingleton.finite fun v hv w hw => by_contra fun hne => ?_⟩
      exact (h1 v hv.1 w hw.1 hne).not_gt (hUW (mk_mem_prod hv.2.1 hw.2.2))
    · refine ⟨{v | quad v ≠ 0}, nhdsWithin_le_nhds
        ((isOpen_ne_fun continuous_quad continuous_const).mem_nhds hz),
        Set.Subsingleton.finite fun v hv => absurd (hV v hv.1).2 hv.2⟩
  refine hfin.subset fun v ⟨hv, x, hx, hvx⟩ => ⟨hv, (hV v hv).1, ?_⟩
  rw [le_div_iff₀ hδ, mul_comm, polar_comm]
  have := polar_nonneg (hV v hv).1 (hδD x hx)
  rw [map_sub, map_smul, smul_eq_mul] at this
  linarith

/-- An affine subspace spanned by a set is everything when only the zero function vanishes on the
set. -/
theorem affineSpan_eq_top_iff_forall_affineMap {s : Set (Fin 3 → ℝ)} :
    affineSpan ℝ s = ⊤ ↔ ∀ f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, (∀ x ∈ s, f x = 0) → f = 0 := by
  refine ⟨fun h f hf => AffineMap.ext_on h fun x hx => hf x hx, fun h => ?_⟩
  by_contra hne
  obtain ⟨p, hp⟩ : ∃ p, p ∉ affineSpan ℝ s := by
    by_contra! hall
    exact hne (eq_top_iff.2 fun p _ => hall p)
  rcases s.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · have := congrArg (fun f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ => f 0)
      (h (AffineMap.const ℝ _ 1) (by simp))
    simp at this
  · have hq' := subset_affineSpan ℝ s hq
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem
      (p := (affineSpan ℝ s).direction) (v := p -ᵥ q)
      fun h' => hp ((AffineSubspace.vsub_right_mem_direction_iff_mem hq' p).1 h')
    have h0 := h (φ.toAffineMap - AffineMap.const ℝ _ (φ q)) fun x hx => by
      have := hker ((affineSpan ℝ s).vsub_mem_direction (subset_affineSpan ℝ s hx) hq')
      simpa using this
    have := congrArg (fun f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ => f p) h0
    exact hφ (by simpa using this)

/-- Every affine function of the Klein model is the polar form with a vector. -/
theorem exists_polarAffine_eq (f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) : ∃ d, polarAffine d = f := by
  obtain ⟨d, hd⟩ := exists_polar_eq (f.linear ∘ₗ kleinMap + f 0 • height)
  refine ⟨d, AffineMap.ext fun x => ?_⟩
  have hk : kleinMap (ofKlein x) = x := by
    have := klein_ofKlein x
    rwa [klein, height_ofKlein, inv_one, one_smul] at this
  rw [polarAffine_apply, hd]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, hk, height_ofKlein,
    smul_eq_mul, mul_one]
  exact (congrFun f.decomp x).symm

/-- Vectors of positive height span if and only if their points span the Klein model affinely. -/
theorem affineSpan_klein_eq_top_iff {A : Set Space} (hA : ∀ x ∈ A, height x ≠ 0) :
    affineSpan ℝ (klein '' A) = ⊤ ↔ Submodule.span ℝ A = ⊤ := by
  have key : ∀ d, (∀ x ∈ klein '' A, polarAffine d x = 0) ↔ ∀ x ∈ A, polar d x = 0 := fun d => by
    rw [forall_mem_image]
    refine forall₂_congr fun x hx => ?_
    rw [← height_mul_polarAffine_klein d (hA x hx), mul_eq_zero, or_iff_right (hA x hx)]
  have hzero : ∀ d, polarAffine d = 0 ↔ d = 0 := fun d => by
    refine ⟨fun h => ?_, fun h => by ext x; simp [h, polarAffine_apply]⟩
    refine eq_of_forall_polar_ofPoint_eq fun p => ?_
    have hp := (height_pos (future_subset_causal (ofPoint_mem_future p))
      fun h0 => zero_notMem_future (h0 ▸ ofPoint_mem_future p)).ne'
    rw [← height_mul_polarAffine_klein d hp, h]
    simp
  rw [affineSpan_eq_top_iff_forall_affineMap]
  constructor
  · intro h
    by_contra hne
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨d, rfl⟩ := exists_polar_eq φ
    refine hφ ?_
    rw [(hzero d).1 (h _ ((key d).2 fun x hx => hker (Submodule.subset_span hx))), map_zero]
  · intro h f hf
    obtain ⟨d, rfl⟩ := exists_polarAffine_eq f
    refine (hzero d).2 (eq_zero_of_forall_polar_eq_zero fun y => ?_)
    have hle : Submodule.span ℝ A ≤ LinearMap.ker (polar d) :=
      Submodule.span_le.2 fun x hx => (key d).1 hf x hx
    exact hle (h.symm ▸ Submodule.mem_top)

/-- The centres of some horoballs span the Klein model affinely if and only if their vectors
span. -/
theorem affineSpan_kleinPoint_eq_top_iff (A : Set SL(2, ℂ)) :
    affineSpan ℝ (kleinPoint '' ((fun G => moebiusAtInfinity G ∞) '' A)) = ⊤ ↔
      Submodule.span ℝ (horoballVector '' A) = ⊤ := by
  rw [← affineSpan_klein_eq_top_iff, image_image, image_image]
  · refine iff_of_eq (congrArg (affineSpan ℝ · = ⊤) (image_congr fun G _ => ?_))
    rw [klein_eq_kleinPoint (horoballVector_mem G).1 (horoballVector_mem G).2.1
      (horoballVector_mem G).2.2, nullPoint_horoballVector]
  · rintro _ ⟨G, -, rfl⟩
    exact (height_pos (horoballVector_mem G).1 (horoballVector_mem G).2.1).ne'

/-- An isometry keeps the points at infinity that do not lie in a plane of the Klein model. -/
theorem affineSpan_image_sphereMap_eq_top_iff (f : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (P : Set (OnePoint ℂ)) : affineSpan ℝ (kleinPoint '' (sphereMap f '' P)) = ⊤ ↔
      affineSpan ℝ (kleinPoint '' P) = ⊤ := by
  have key : ∀ (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (P : Set (OnePoint ℂ)),
      affineSpan ℝ (kleinPoint '' P) = ⊤ → affineSpan ℝ (kleinPoint '' (sphereMap f '' P)) = ⊤ := by
    intro f P h
    choose φ hφ using exists_image_horoball f
    have hP : (fun G => moebiusAtInfinity G ∞) '' {G | moebiusAtInfinity G ∞ ∈ P} = P := by
      ext p
      constructor
      · rintro ⟨G, hG, rfl⟩
        exact hG
      · intro hp
        obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq p
        exact ⟨G, hp, rfl⟩
    rw [← hP] at h ⊢
    have e : sphereMap f '' ((fun G => moebiusAtInfinity G ∞) '' {G | moebiusAtInfinity G ∞ ∈ P}) =
        (fun G => moebiusAtInfinity G ∞) '' (φ '' {G | moebiusAtInfinity G ∞ ∈ P}) := by
      rw [image_image, image_image]
      exact image_congr fun G _ => sphereMap_moebiusAtInfinity (hφ G)
    rw [affineSpan_kleinPoint_eq_top_iff] at h
    rw [e, affineSpan_kleinPoint_eq_top_iff, image_image,
      image_congr fun G _ => (coneMap_horoballVector (hφ G)).symm, ← image_image (coneMap f),
      Submodule.span_image, h, Submodule.map_top, LinearMap.range_eq_top]
    exact fun x => ⟨_, coneMap_apply_inv f x⟩
  refine ⟨fun h => ?_, key f P⟩
  have := key f⁻¹ _ h
  simpa [image_image, sphereMap_inv_apply] using this

end SiteCells

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {m l : Fin k → S.Γ} {a b : Fin k → ℂ} {P : Set (OnePoint ℂ)}
  {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {G G' : SL(2, ℂ)}

/-- Deck transformations carry the horoballs of the orbit to such horoballs. -/
theorem exists_mem_horoballOrbit (hγ : γ ∈ S.Γ) (hG : G ∈ S.horoballOrbit g) :
    ∃ G' ∈ S.horoballOrbit g, γ '' horoball G = horoball G' := by
  obtain ⟨i, δ, hδ, e⟩ := hG
  obtain ⟨G', e'⟩ := exists_image_horoball γ G
  exact ⟨G', ⟨i, γ * δ, mul_mem hγ hδ, by rw [IsometryEquiv.coe_mul, image_comp, e, e']⟩, e'⟩

variable (h : S.IsCuspCoordinates m l g a b)
include h

/-- Two horoballs of the orbit with a common point are equal. -/
theorem IsCuspCoordinates.horoball_eq (hG : G ∈ S.horoballOrbit g) (hG' : G' ∈ S.horoballOrbit g)
    {p : UpperHalfSpace} (hp : p ∈ horoball G) (hp' : p ∈ horoball G') :
    horoball G = horoball G' := by
  obtain ⟨i, γ, hγ, e⟩ := hG
  obtain ⟨j, δ, hδ, e'⟩ := hG'
  rw [← e] at hp
  rw [← e'] at hp'
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨q', hq', he⟩ := hp'
  have hqq : (δ⁻¹ * γ) q = q' := by
    rw [IsometryEquiv.mul_apply, ← he, IsometryEquiv.inv_apply_self]
  obtain ⟨rfl, hmem⟩ := h.eq_of_nonempty i j (δ⁻¹ * γ) (mul_mem (inv_mem hδ) hγ)
    ⟨q', ⟨q, hq, hqq⟩, hq'⟩
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hmem
  have himg : (δ⁻¹ * γ) '' horoball (g i) = horoball (g i) := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨UpperHalfSpace.shift w p, hp, (hw p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨g i • UpperHalfSpace.shift (-w) p, ⟨UpperHalfSpace.shift (-w) p, hp, rfl⟩,
        (hw _).trans ?_⟩
      exact congrArg (g i • ·) (UpperHalfSpace.ext (neg_add_cancel_right _ _) rfl)
  calc horoball G = γ '' horoball (g i) := e.symm
    _ = (δ * (δ⁻¹ * γ)) '' horoball (g i) := by rw [mul_inv_cancel_left]
    _ = horoball G' := by rw [IsometryEquiv.coe_mul, image_comp, himg, e']

/-- The vectors of two different horoballs of the orbit pair to at least one. -/
theorem IsCuspCoordinates.one_le_polar (hG : G ∈ S.horoballOrbit g) (hG' : G' ∈ S.horoballOrbit g)
    (hne : horoballVector G ≠ horoballVector G') :
    1 ≤ polar (horoballVector G) (horoballVector G') := by
  by_contra! hlt
  obtain ⟨hv, hv0, hq⟩ := horoballVector_mem G
  obtain ⟨hv', -, hq'⟩ := horoballVector_mem G'
  suffices ∃ p, polar (horoballVector G) (ofPoint p) < 1 ∧
      polar (horoballVector G') (ofPoint p) < 1 by
    obtain ⟨p, h1, h2⟩ := this
    exact hne (horoballVector_eq_of_horoball_eq (h.horoball_eq hG hG'
      ((polar_horoballVector_lt_iff _ _).1 h1) ((polar_horoballVector_lt_iff _ _).1 h2)))
  set v := horoballVector G with hvdef
  set v' := horoballVector G'
  rcases (polar_nonneg hv hv').eq_or_lt with h0 | hpos
  · obtain ⟨c, hc⟩ := exists_smul_eq_of_polar_eq_zero hv' hv hv0 h0.symm
    set T : ℝ := |c| + 2
    have hT0 : 0 < T := by positivity
    have hval : polar v (ofPoint (G • UpperHalfSpace.mk 0 T hT0)) = 1 / T :=
      polar_horoballVector G _
    refine ⟨G • UpperHalfSpace.mk 0 T hT0, ?_, ?_⟩
    · rw [hval, div_lt_one hT0]
      linarith [abs_nonneg c]
    · rw [← hc, map_smul, LinearMap.smul_apply, hval, smul_eq_mul, mul_one_div, div_lt_one hT0]
      linarith [le_abs_self c]
  · set P := polar v v'
    have hy : v + v' ∈ future := mem_future_of_quad_pos (add_mem_causal hv hv')
      (by rw [quad_add, hq, hq']; linarith)
    have hs : √(quad (v + v')) = √P := by rw [quad_add, hq, hq', zero_add, zero_add]
    have hsqrt : 0 < √P := Real.sqrt_pos.2 hpos
    have hmul := smul_ofPoint_rayPoint hy
    rw [hs] at hmul
    have key : ∀ u : Space, polar u (v + v') = P → polar u (ofPoint (rayPoint _ hy)) < 1 :=
      fun u hu => by
        rw [← hmul, map_smul, smul_eq_mul] at hu
        have h1 : √P * √P = P := Real.mul_self_sqrt hpos.le
        have h2 : polar u (ofPoint (rayPoint _ hy)) = √P :=
          mul_left_cancel₀ hsqrt.ne' (hu.trans h1.symm)
        rw [h2]
        nlinarith
    refine ⟨rayPoint _ hy, key v ?_, key v' ?_⟩
    · rw [map_add, polar_self, hq, mul_zero, zero_add]
    · rw [map_add, polar_self, hq', mul_zero, add_zero, polar_comm]

/-- At every point the vector of some horoball of the orbit is below a fixed bound. -/
theorem IsCuspCoordinates.exists_polar_le (hk : 0 < k) :
    ∃ C : ℝ, ∀ p, ∃ G ∈ S.horoballOrbit g, polar (horoballVector G) (ofPoint p) ≤ C := by
  obtain ⟨K, hK, hcov⟩ := h.exists_cover
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((continuous_polar (horoballVector (g ⟨0, hk⟩))).comp continuous_ofPoint).continuousOn
  refine ⟨max 1 C, fun p => ?_⟩
  obtain ⟨γ, hγ, hp⟩ := hcov p
  have hback : ∀ i, ∃ G ∈ S.horoballOrbit g, polar (horoballVector G) (ofPoint p) =
      polar (horoballVector (g i)) (ofPoint (γ p)) := fun i => by
    obtain ⟨G, e⟩ := exists_image_horoball γ⁻¹ (g i)
    refine ⟨G, ⟨i, γ⁻¹, inv_mem hγ, e⟩, ?_⟩
    rw [← coneMap_horoballVector e, ← polar_coneMap γ⁻¹ _ (ofPoint (γ p)), coneMap_ofPoint,
      IsometryEquiv.inv_apply_self]
  rcases hp with hp | hp
  · obtain ⟨G, hG, e⟩ := hback ⟨0, hk⟩
    exact ⟨G, hG, e.trans_le (((le_abs_self _).trans (hC _ hp)).trans (le_max_right _ _))⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨G, hG, e⟩ := hback i
    exact ⟨G, hG, e.trans_le (((polar_horoballVector_lt_iff _ _).2 hi).le.trans (le_max_left _ _))⟩

omit h in
/-- **The horoballs of a cusped hyperbolic manifold as sites**: the vectors of the horoballs of the
orbit. -/
def horoballSites (hk : 0 < k) (h : S.IsCuspCoordinates m l g a b) :
    Sites {v : Space // ∃ G ∈ S.horoballOrbit g, horoballVector G = v} where
  site := Subtype.val
  site_mem := by rintro ⟨_, G, -, rfl⟩; exact (horoballVector_mem G).1
  site_ne := by rintro ⟨_, G, -, rfl⟩; exact (horoballVector_mem G).2.1
  polar_lt := by
    rintro ⟨_, G, hG, rfl⟩ ⟨_, G', hG', rfl⟩ hne
    rw [polar_self, (horoballVector_mem G).2.2, mul_zero]
    exact one_pos.trans_le (h.one_le_polar hG hG' fun e => hne (Subtype.ext e))
  bound := (h.exists_polar_le hk).choose
  exists_le x hx := by
    obtain ⟨G, hG, hv⟩ := (h.exists_polar_le hk).choose_spec (rayPoint x hx)
    refine ⟨⟨_, G, hG, rfl⟩, ?_⟩
    conv_lhs => rw [← smul_ofPoint_rayPoint hx]
    rw [map_smul, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _)
  finite_le D hD hDf r := by
    refine Set.Finite.of_finite_image ((finite_polar_le
      (V := {v | ∃ G ∈ S.horoballOrbit g, horoballVector G = v}) ?_ ?_ hD hDf r).subset ?_)
      Subtype.val_injective.injOn
    · rintro _ ⟨G, -, rfl⟩
      exact ⟨(horoballVector_mem G).1, (horoballVector_mem G).2.2⟩
    · rintro _ ⟨G, hG, rfl⟩ _ ⟨G', hG', rfl⟩ hne
      exact h.one_le_polar hG hG' hne
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨v.2, hv⟩

/-- The horoballs of a polyhedron of the canonical decomposition: those of the orbit at which the
form of the polyhedron is one. -/
theorem IsCuspCoordinates.exists_isVertex (hk : 0 < k) (hP : S.IsCanonicalCell g P) :
    ∃ x, IsVertex (horoballSites hk h) x ∧
      P = (fun v => nullPoint v.1) '' contact (horoballSites hk h) x := by
  obtain ⟨-, L, hL, hP, hspan⟩ := hP
  obtain ⟨x, hx⟩ := exists_polar_eq (L ∘ₗ toMatrix)
  have hval : ∀ G, polar (horoballVector G) x = L (lightConePoint G) := fun G => by
    rw [polar_comm, hx, LinearMap.comp_apply, toMatrix_horoballVector]
  have hP' : P = (fun v => nullPoint v.1) '' contact (horoballSites hk h) x := by
    rw [hP]
    ext p
    constructor
    · rintro ⟨G, hG, rfl, h1⟩
      exact ⟨⟨_, G, hG, rfl⟩, (hval G).trans h1, nullPoint_horoballVector G⟩
    · rintro ⟨⟨_, G, hG, rfl⟩, hv, rfl⟩
      exact ⟨G, hG, (nullPoint_horoballVector G).symm, (hval G).symm.trans hv⟩
  refine ⟨x, ⟨?_, ?_⟩, hP'⟩
  · rintro ⟨_, G, hG, rfl⟩
    exact (hL G hG).trans_eq (hval G).symm
  · refine (affineSpan_klein_eq_top_iff ?_).1 (hspan ▸ ?_)
    · rintro _ ⟨⟨_, G, -, rfl⟩, -, rfl⟩
      exact (height_pos (horoballVector_mem G).1 (horoballVector_mem G).2.1).ne'
    · rw [hP', image_image, image_image]
      refine congrArg _ (image_congr ?_)
      rintro ⟨_, G, -, rfl⟩ -
      exact klein_eq_kleinPoint (horoballVector_mem G).1 (horoballVector_mem G).2.1
        (horoballVector_mem G).2.2

omit h

/-- A polyhedron of the canonical decomposition has finitely many vertices. -/
theorem IsCanonicalCell.finite (hP : S.IsCanonicalCell g P) : P.Finite := by
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hP.1
  obtain ⟨x, hx, e⟩ := h.exists_isVertex (pos_of_isCanonicalCell hP) hP
  exact (hx.1.finite_contact.image _).subset e.subset

/-- Deck transformations carry polyhedra of the canonical decomposition to such polyhedra. -/
theorem IsCanonicalCell.image_sphereMap (hP : S.IsCanonicalCell g P) (hγ : γ ∈ S.Γ) :
    S.IsCanonicalCell g (sphereMap γ '' P) := by
  have hspan' := (affineSpan_image_sphereMap_eq_top_iff γ P).2 hP.2.choose_spec.2.2
  obtain ⟨hg, L, hL, hP, -⟩ := hP
  have hval : ∀ {G G'}, γ '' horoball G = horoball G' →
      (L ∘ₗ toMatrix ∘ₗ coneMap γ⁻¹ ∘ₗ ofMatrix) (lightConePoint G') = L (lightConePoint G) :=
    fun {G G'} e => by
      simp only [LinearMap.comp_apply]
      rw [← toMatrix_horoballVector, ofMatrix_toMatrix, ← coneMap_horoballVector e,
        coneMap_inv_apply, toMatrix_horoballVector]
  have hback : ∀ {G'}, G' ∈ S.horoballOrbit g → ∃ G ∈ S.horoballOrbit g,
      γ '' horoball G = horoball G' := fun {G'} hG' => by
    obtain ⟨G, hG, e⟩ := exists_mem_horoballOrbit (inv_mem hγ) hG'
    exact ⟨G, hG, by rw [← e, ← image_comp, ← IsometryEquiv.coe_mul, mul_inv_cancel,
      IsometryEquiv.coe_one, image_id]⟩
  refine ⟨hg, L ∘ₗ toMatrix ∘ₗ coneMap γ⁻¹ ∘ₗ ofMatrix, fun G' hG' => ?_, ?_, hspan'⟩
  · obtain ⟨G, hG, e⟩ := hback hG'
    exact (hL G hG).trans_eq (hval e).symm
  · rw [hP]
    ext p
    constructor
    · rintro ⟨_, ⟨G, hG, rfl, h1⟩, rfl⟩
      obtain ⟨G', hG', e⟩ := exists_mem_horoballOrbit hγ hG
      exact ⟨G', hG', (sphereMap_moebiusAtInfinity e).symm, (hval e).trans h1⟩
    · rintro ⟨G', hG', rfl, h1⟩
      obtain ⟨G, hG, e⟩ := hback hG'
      exact ⟨_, ⟨G, hG, rfl, (hval e).symm.trans h1⟩, sphereMap_moebiusAtInfinity e⟩

/-- Only the identity carries a polyhedron of the canonical decomposition to itself. -/
theorem IsCanonicalCell.eq_one (hP : S.IsCanonicalCell g P) (hγ : γ ∈ S.Γ)
    (hγP : sphereMap γ '' P = P) : γ = 1 := by
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hP.1
  obtain ⟨x, hx, e⟩ := h.exists_isVertex (pos_of_isCanonicalCell hP) hP
  have hfix : x = coneMap γ x := by
    refine hx.eq_of_contact_subset ?_
    rintro ⟨_, G, hG, rfl⟩ hv
    have hmem : moebiusAtInfinity G ∞ ∈ P := e ▸ ⟨_, hv, nullPoint_horoballVector G⟩
    rw [← hγP, e] at hmem
    obtain ⟨_, ⟨⟨_, G₁, hG₁, rfl⟩, hv₁, rfl⟩, hG₁G⟩ := hmem
    obtain ⟨G₂, hG₂, e₂⟩ := exists_mem_horoballOrbit hγ hG₁
    have hinf : nullPoint (horoballVector G₂) = nullPoint (horoballVector G) := by
      rw [nullPoint_horoballVector, nullPoint_horoballVector, ← hG₁G,
        ← sphereMap_moebiusAtInfinity e₂]
      exact congrArg _ (nullPoint_horoballVector G₁).symm
    have heq : horoballVector G₂ = horoballVector G := by
      by_contra hne
      have := h.one_le_polar hG₂ hG hne
      rw [polar_eq_zero_of_nullPoint_eq (horoballVector_mem G₂).2.2 (horoballVector_mem G).2.2
        hinf] at this
      exact absurd this (by norm_num)
    show polar (horoballVector G) (coneMap γ x) = 1
    rw [← heq, ← coneMap_horoballVector e₂, polar_coneMap]
    exact hv₁
  have hf := hx.1.mem_future
  have h1 := smul_ofPoint_rayPoint hf
  refine S.free γ hγ (rayPoint x hf) (ofPoint_injective
    (smul_right_injective Space (Real.sqrt_pos.2 hf.2).ne' ?_))
  show √(quad x) • ofPoint (γ (rayPoint x hf)) = √(quad x) • ofPoint (rayPoint x hf)
  rw [← coneMap_ofPoint, ← map_smul, h1, ← hfix]

end CompleteStructure

end Hyperbolic
