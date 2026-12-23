/-
The meridian lemma: the chart meridian of a locally flat sphere of codimension two generates the
first homology of the complement.
-/
import Canon.Lemmas.FoxMilnor.MeridianGeneration
import Canon.Lemmas.FoxMilnor.SphereCap
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.SubtypeChart
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Topology.CircleDegree

/-!
# The meridian lemma

Let `S` be a Hausdorff space in which the complement of every embedded `k`-cell has no first
integral homology, for instance a topological `(k + 2)`-sphere.  Let `Z` be the image of an
injective continuous map from the standard `k`-sphere to `S`, and let `Φ` be a flat chart of
`(S, Z)`: a homeomorphism from an open subset of `S` onto an open subset of `ℝᵏ⁺²` that carries
`Z` onto the coordinate `k`-plane.  A *chart meridian* is a circle `u ↦ Φ⁻¹ (a, ζ u)` around a
point `(a, 0)` of the plane, in a normal disc that lies in the image of the chart.  The meridian
lemma says that the chart meridian generates the first homology of the complement of `Z`: every
homomorphism of the fundamental group of the complement *onto* the infinite cyclic group takes
the value `1` or `-1` on it.  In particular the monodromy of an infinite cyclic covering of the
complement with path-connected total space carries the meridian to a generator of the group of
deck transformations.

No tameness of `Z` is assumed away from the chart.  The proof removes from `Z` a small round cap
around the centre of the meridian.  What remains is the image of a cell, so its complement has no
first homology; the cap has a tube of constant radius in the chart, whose complement of the core
is the product of the circle and a simply connected space; and the Mayer–Vietoris sequence shows
that the first homology of the punctured tube maps onto that of the complement of `Z`.

## Main definitions and results

* `FoxMilnor.flatCoord`: the coordinates `ℝᵏ × ℂ` on `ℝᵏ⁺²`, in which the coordinate `k`-plane is
  `z = 0`.
* `FoxMilnor.exists_eq_zsmul_loopClass_of_tube`: the Mayer–Vietoris argument for an abstract
  tube.
* `FoxMilnor.exists_eq_zsmul_loopClass_of_meridian`: the meridian lemma, in the form that the
  homology class of the chart meridian generates the first integral homology of the complement.
* `FoxMilnor.eq_ofAdd_one_or_neg_one_of_meridian`: the meridian lemma for homomorphisms onto the
  infinite cyclic group.
* `FoxMilnor.exists_meridianCircle`: the chart meridian as a map to the complement.
* `FoxMilnor.monodromyInt_meridian`, `FoxMilnor.liftPath_meridian_eq_vadd`: the monodromy of an
  infinite cyclic covering along the meridian, and the end point of the lifted meridian.
-/

open Set Metric Topology CategoryTheory Limits AlgebraicTopology

namespace FoxMilnor

section Polar

/-- Polar coordinates: the map `(u, s) ↦ s u` from the product of the unit circle and an interval
of positive radii to the plane is a topological embedding. -/
theorem isEmbedding_polar (δ : ℝ) :
    IsEmbedding (fun p : Circle × ↥(Ioo (0 : ℝ) δ) => ((p.2 : ℝ) : ℂ) * (p.1 : ℂ)) := by
  have hne : ∀ p : Circle × ↥(Ioo (0 : ℝ) δ), ((p.2 : ℝ) : ℂ) * (p.1 : ℂ) ≠ 0 := fun p =>
    mul_ne_zero (by exact_mod_cast p.2.2.1.ne') (Circle.coe_ne_zero _)
  let f : Circle × ↥(Ioo (0 : ℝ) δ) → ↥({0}ᶜ : Set ℂ) := fun p => ⟨_, hne p⟩
  let r : ↥({0}ᶜ : Set ℂ) → Circle × ℝ := fun z => (Circle.unitVector z.1 z.2, ‖z.1‖)
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hr : Continuous r :=
    (Circle.unitVectorMap (fun z : ↥({0}ᶜ : Set ℂ) => z.1) continuous_subtype_val
      (fun z => z.2)).continuous.prodMk continuous_subtype_val.norm
  have hrf : r ∘ f = Prod.map id Subtype.val := by
    funext p
    obtain ⟨hv, hu⟩ := Circle.eq_unitVector (u := p.1) p.2.2.1 rfl
    refine Prod.ext hu.symm ?_
    show ‖((p.2 : ℝ) : ℂ) * (p.1 : ℂ)‖ = p.2
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg p.2.2.1.le]
  have h1 : IsEmbedding (r ∘ f) := by
    rw [hrf]
    exact IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hf hr h1)

/-- Polar coordinates with a parameter: if the restriction of a map `τ` on `X × ℂ` to the product
of `X` and the open disc of radius `δ` is a topological embedding, then so is the map
`(u, x, s) ↦ τ (x, s u)` on the product of the circle, `X` and the interval of radii
`(0, δ)`. -/
theorem isEmbedding_comp_polar {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {δ : ℝ}
    (τ : X × ℂ → S) (hτ : IsEmbedding (fun p : X × ↥(ball (0 : ℂ) δ) => τ (p.1, p.2))) :
    IsEmbedding (fun p : Circle × (X × ↥(Ioo (0 : ℝ) δ)) =>
      τ (p.2.1, ((p.2.2 : ℝ) : ℂ) * (p.1 : ℂ))) := by
  have hnorm : ∀ p : Circle × (X × ↥(Ioo (0 : ℝ) δ)), ‖((p.2.2 : ℝ) : ℂ) * (p.1 : ℂ)‖ < δ := by
    intro p
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg p.2.2.2.1.le]
    exact p.2.2.2.2
  let ρ : Circle × (X × ↥(Ioo (0 : ℝ) δ)) → X × ↥(ball (0 : ℂ) δ) := fun p =>
    (p.2.1, ⟨((p.2.2 : ℝ) : ℂ) * (p.1 : ℂ), mem_ball_zero_iff.2 (hnorm p)⟩)
  have hρc : Continuous ρ :=
    (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk (by fun_prop) _)
  have hρ : IsEmbedding ρ := by
    let σ : Circle × (X × ↥(Ioo (0 : ℝ) δ)) ≃ₜ X × (Circle × ↥(Ioo (0 : ℝ) δ)) :=
      { toFun := fun p => (p.2.1, (p.1, p.2.2))
        invFun := fun p => (p.2.1, (p.1, p.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h2 : IsEmbedding (Prod.map (id : X → X)
        (fun q : Circle × ↥(Ioo (0 : ℝ) δ) => ((q.2 : ℝ) : ℂ) * (q.1 : ℂ))) :=
      IsEmbedding.id.prodMap (isEmbedding_polar δ)
    have h3 : IsEmbedding (Prod.map (id : X → X) (Subtype.val : ↥(ball (0 : ℂ) δ) → ℂ) ∘ ρ) :=
      h2.comp σ.isEmbedding
    exact IsEmbedding.of_comp hρc (continuous_id.prodMap continuous_subtype_val) h3
  exact hτ.comp hρ

end Polar

section Tube

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]

/-- **The meridians of a tube that carries the first homology.**  Let `Z` be a subset of a
space `S`, `X` a simply connected space and `τ` a map on `X × ℂ`, and suppose that the punctured
tube `(u, x, s) ↦ τ (x, s u)`, for `u` on the circle and `0 < s < δ`, is a continuous map `χ`
to the complement of `Z` that is surjective on first integral homology.  Then every class in
the first integral homology of the complement of `Z` is an integral multiple of the homology
class of any element of the fundamental group that represents a meridian circle
`u ↦ τ (x₀, s₀ u₀ u)` of the tube. -/
theorem exists_eq_zsmul_loopClass_of_surjective_tube [SimplyConnectedSpace X] {Z : Set S}
    {δ : ℝ} (τ : X × ℂ → S) (χ : C(Circle × (X × ↥(Ioo (0 : ℝ) δ)), ↥Zᶜ))
    (hχ : ∀ p, ((χ p : ↥Zᶜ) : S) = τ (p.2.1, ((p.2.2 : ℝ) : ℂ) * (p.1 : ℂ)))
    (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom χ)).hom)
    (x₀ : X) {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀δ : s₀ < δ) (u₀ : Circle)
    (μ : C(Circle, ↥Zᶜ))
    (hμ : ∀ u : Circle, ((μ u : ↥Zᶜ) : S) = τ (x₀, (s₀ : ℂ) * ((u₀ : ℂ) * (u : ℂ))))
    {x : ↥Zᶜ} {g : FundamentalGroup ↥Zᶜ x} (hg : FundamentalGroup.RepresentsLoop g μ)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥Zᶜ)) :
    ∃ i : ℤ, h = i • Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x
      (Additive.ofMul g) := by
  have hIoo : ContractibleSpace ↥(Ioo (0 : ℝ) δ) :=
    (convex_Ioo 0 δ).contractibleSpace ⟨s₀, hs₀, hs₀δ⟩
  have hY₀ : SimplyConnectedSpace (X × ↥(Ioo (0 : ℝ) δ)) := SimplyConnectedSpace.prod
  -- the meridian circle in the parameter space
  let ℓ : C(Circle, Circle × (X × ↥(Ioo (0 : ℝ) δ))) :=
    ⟨fun u => (u₀ * u, (x₀, ⟨s₀, hs₀, hs₀δ⟩)), by fun_prop⟩
  have hℓ : Circle.degree ((ContinuousMap.fst.comp
      ((Homeomorph.refl (Circle × (X × ↥(Ioo (0 : ℝ) δ))) :
        C(Circle × (X × ↥(Ioo (0 : ℝ) δ)), Circle × (X × ↥(Ioo (0 : ℝ) δ)))))).comp ℓ) = 1 := by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective u₀
    refine Circle.degree_eq_of_lift (F := fun t => θ + t) (by fun_prop) (fun t => ?_) (t := 0)
      (d := 1) ?_
    · show Circle.exp (θ + t) = u₀ * Circle.exp t
      rw [Circle.exp_add, hθ]
    · push_cast
      ring
  have hμ' : μ = χ.comp ℓ := by
    ext u
    rw [hμ]
    show τ _ = ((χ (ℓ u) : ↥Zᶜ) : S)
    rw [hχ]
    show τ _ = τ (x₀, (s₀ : ℂ) * ((u₀ * u : Circle) : ℂ))
    rw [Circle.coe_mul]
  rw [hμ'] at hg
  exact exists_eq_zsmul_loopClass_of_representsLoop
    (Homeomorph.refl (Circle × (X × ↥(Ioo (0 : ℝ) δ)))) χ hsurj ℓ hℓ hg h

/-- **A tube around a part of a closed set.**  Let `Z` be a closed subset of a space `S` and
let `Z'` be a subset of `Z` whose complement has no first homology.  Suppose that the rest of
`Z` is the core of a tube: there are a simply connected space `X`, a radius `δ` and a map `τ` on
`X × ℂ` whose restriction to the product of `X` and the open disc of radius `δ` is an open
embedding into the complement of `Z'` that meets `Z` exactly in `X × {0}`, and every point of
`Z` off `Z'` is of the form `τ (x, 0)`.

Then every class in the first integral homology of the complement of `Z` is an integral
multiple of the homology class of any element of the fundamental group that represents a
meridian circle `u ↦ τ (x₀, s₀ u₀ u)` of the tube. -/
theorem exists_eq_zsmul_loopClass_of_tube [SimplyConnectedSpace X] {Z Z' : Set S}
    (hZ : IsClosed Z) (hZ' : Z' ⊆ Z)
    (hH : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥Z'ᶜ)))
    {δ : ℝ} (τ : X × ℂ → S)
    (hτ : IsOpenEmbedding (fun p : X × ↥(ball (0 : ℂ) δ) => τ (p.1, p.2)))
    (hτZ : ∀ (x : X) (z : ℂ), ‖z‖ < δ → (τ (x, z) ∈ Z ↔ z = 0))
    (hτZ' : ∀ (x : X) (z : ℂ), ‖z‖ < δ → τ (x, z) ∉ Z')
    (hcover : ∀ s ∈ Z, s ∉ Z' → ∃ x : X, τ (x, 0) = s)
    (x₀ : X) {s₀ : ℝ} (hs₀ : 0 < s₀) (hs₀δ : s₀ < δ) (u₀ : Circle)
    (μ : C(Circle, ↥Zᶜ))
    (hμ : ∀ u : Circle, ((μ u : ↥Zᶜ) : S) = τ (x₀, (s₀ : ℂ) * ((u₀ : ℂ) * (u : ℂ))))
    {x : ↥Zᶜ} {g : FundamentalGroup ↥Zᶜ x} (hg : FundamentalGroup.RepresentsLoop g μ)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥Zᶜ)) :
    ∃ i : ℤ, h = i • Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x
      (Additive.ofMul g) := by
  have hδ : 0 < δ := hs₀.trans hs₀δ
  have hnorm : ∀ p : Circle × (X × ↥(Ioo (0 : ℝ) δ)), ‖((p.2.2 : ℝ) : ℂ) * (p.1 : ℂ)‖ < δ := by
    intro p
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg p.2.2.2.1.le]
    exact p.2.2.2.2
  have hne : ∀ p : Circle × (X × ↥(Ioo (0 : ℝ) δ)), ((p.2.2 : ℝ) : ℂ) * (p.1 : ℂ) ≠ 0 :=
    fun p => mul_ne_zero (by exact_mod_cast p.2.2.2.1.ne') (Circle.coe_ne_zero _)
  -- the parametrisation of the punctured tube, through the tube
  let ρ : Circle × (X × ↥(Ioo (0 : ℝ) δ)) → X × ↥(ball (0 : ℂ) δ) := fun p =>
    (p.2.1, ⟨((p.2.2 : ℝ) : ℂ) * (p.1 : ℂ), mem_ball_zero_iff.2 (hnorm p)⟩)
  let χ₀ : Circle × (X × ↥(Ioo (0 : ℝ) δ)) → S := fun p =>
    τ (p.2.1, ((p.2.2 : ℝ) : ℂ) * (p.1 : ℂ))
  have hχ₀ : IsEmbedding χ₀ := isEmbedding_comp_polar τ hτ.isEmbedding
  have hχ₀Z : ∀ p, χ₀ p ∈ Zᶜ := fun p h => hne p ((hτZ _ _ (hnorm p)).1 h)
  let χ : C(Circle × (X × ↥(Ioo (0 : ℝ) δ)), ↥Zᶜ) :=
    ⟨fun p => ⟨χ₀ p, hχ₀Z p⟩, Continuous.subtype_mk hχ₀.continuous _⟩
  -- the tube
  have hN : IsOpen (range fun p : X × ↥(ball (0 : ℂ) δ) => τ (p.1, p.2)) := hτ.isOpen_range
  have hNZ' : (range fun p : X × ↥(ball (0 : ℂ) δ) => τ (p.1, p.2)) ⊆ Z'ᶜ := by
    rintro _ ⟨p, rfl⟩
    exact hτZ' p.1 p.2 (mem_ball_zero_iff.1 p.2.2)
  let χN : C(Circle × (X × ↥(Ioo (0 : ℝ) δ)),
      ↥(range fun p : X × ↥(ball (0 : ℂ) δ) => τ (p.1, p.2))) :=
    ⟨fun p => ⟨χ₀ p, ρ p, rfl⟩, Continuous.subtype_mk hχ₀.continuous _⟩
  -- the Mayer–Vietoris square
  have square : SingularHomology.IsMayerVietorisSquare (TopCat.ofHom χ) (TopCat.ofHom χN)
      (SingularHomology.subspaceInclusion (compl_subset_compl.2 hZ'))
      (SingularHomology.subspaceInclusion hNZ') :=
    { w := rfl
      isEmbedding_fst := IsEmbedding.of_comp χ.continuous continuous_subtype_val hχ₀
      isEmbedding_left := IsEmbedding.inclusion (compl_subset_compl.2 hZ')
      isEmbedding_right := IsEmbedding.inclusion hNZ'
      exists_of_eq := by
        rintro ⟨y, hy⟩ ⟨_, ⟨q, rfl⟩⟩ hyq
        obtain rfl : y = τ (q.1, q.2) := congrArg Subtype.val hyq
        have hq : ‖(q.2 : ℂ)‖ < δ := mem_ball_zero_iff.1 q.2.2
        have hz : (q.2 : ℂ) ≠ 0 := fun h0 => hy ((hτZ q.1 q.2 hq).2 h0)
        have hpol : (((‖(q.2 : ℂ)‖ : ℝ) : ℂ) * (Circle.unitVector (q.2 : ℂ) hz : ℂ)) = q.2 :=
          (Circle.norm_mul_unitVector (q.2 : ℂ) hz).symm
        refine ⟨(Circle.unitVector (q.2 : ℂ) hz, (q.1, ⟨‖(q.2 : ℂ)‖, norm_pos_iff.2 hz, hq⟩)),
          Subtype.ext ?_, Subtype.ext ?_⟩
        · show τ (q.1, ((‖(q.2 : ℂ)‖ : ℝ) : ℂ) * (Circle.unitVector (q.2 : ℂ) hz : ℂ)) = _
          rw [hpol]
        · show τ (q.1, ((‖(q.2 : ℂ)‖ : ℝ) : ℂ) * (Circle.unitVector (q.2 : ℂ) hz : ℂ)) = _
          rw [hpol]
      cover := by
        have o₁ : IsOpen (range (inclusion (compl_subset_compl.2 hZ'))) := by
          rw [range_inclusion]
          exact hZ.isOpen_compl.preimage continuous_subtype_val
        have o₂ : IsOpen (range (inclusion hNZ')) := by
          rw [range_inclusion]
          exact hN.preimage continuous_subtype_val
        change interior (range (inclusion (compl_subset_compl.2 hZ'))) ∪
          interior (range (inclusion hNZ')) = univ
        rw [o₁.interior_eq, o₂.interior_eq, range_inclusion, range_inclusion]
        ext ⟨y, hy⟩
        simp only [mem_union, mem_univ, iff_true]
        by_cases hyZ : y ∈ Z
        · obtain ⟨x', rfl⟩ := hcover y hyZ hy
          exact Or.inr ⟨(x', ⟨0, mem_ball_self hδ⟩), rfl⟩
        · exact Or.inl hyZ }
  exact exists_eq_zsmul_loopClass_of_surjective_tube τ χ (fun _ => rfl)
    (surjective_homologyMap_of_isMayerVietorisSquare square hH) x₀ hs₀ hs₀δ u₀ μ hμ hg h

end Tube

section FlatCoord

variable {k : ℕ}

/-- Coordinates on `ℝᵏ⁺²` adapted to the coordinate `k`-plane: a point of `ℝᵏ` and a complex
number `z`, whose real and imaginary parts are the last two coordinates.  The coordinate
`k`-plane is `z = 0`. -/
noncomputable def flatCoord (k : ℕ) :
    EuclideanSpace ℝ (Fin k) × ℂ ≃ₜ EuclideanSpace ℝ (Fin (k + 2)) :=
  ((Homeomorph.refl (EuclideanSpace ℝ (Fin k))).prodCongr
    Complex.orthonormalBasisOneI.repr.toHomeomorph).trans (TopManifold.euclideanAppend k 2)

/-- The adapted coordinates in terms of the concatenation of coordinates. -/
theorem flatCoord_apply (a : EuclideanSpace ℝ (Fin k)) (z : ℂ) :
    flatCoord k (a, z) =
      TopManifold.euclideanAppend k 2 (a, Complex.orthonormalBasisOneI.repr z) := rfl

/-- In the adapted coordinates the coordinate `k`-plane is `z = 0`. -/
theorem flatCoord_mem_coordPlane {a : EuclideanSpace ℝ (Fin k)} {z : ℂ} :
    flatCoord k (a, z) ∈ TopManifold.coordPlane (k + 2) k ↔ z = 0 := by
  rw [flatCoord_apply, TopManifold.euclideanAppend_mem_coordPlane]
  exact LinearIsometryEquiv.map_eq_zero_iff _

end FlatCoord

section Chart

variable {k : ℕ} {S : Type} [TopologicalSpace S] [T2Space S]

/-- **The meridian lemma.**  Let `S` be a Hausdorff space and `γ` an injective continuous map
from the standard `k`-sphere to `S`, with image `Z`, such that the complement of the image of
every injective continuous map from the `k`-cube to `Z` has no first integral homology.  Let
`Φ` be a flat chart of `(S, Z)`: a homeomorphism from an open subset of `S` onto an open subset
of `ℝᵏ⁺²` carrying `Z` onto the coordinate `k`-plane.  Let `a` be a point of `ℝᵏ` and `ζ` a
nonzero complex number such that the chart image contains the closed normal disc of radius
`‖ζ‖` at `a`, and let `μ` be the meridian circle `u ↦ Φ⁻¹ (a, ζ u)` of `Z`.

Then every class in the first integral homology of the complement of `Z` is an integral
multiple of the homology class of any element of the fundamental group that represents `μ`: the
chart meridian generates the first homology of the complement. -/
theorem exists_eq_zsmul_loopClass_of_meridian
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, S)) (hγ : Function.Injective γ)
    (hcell : ∀ j : C(Fin k → unitInterval, S), Function.Injective j → range j ⊆ range γ →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of ↥(range j)ᶜ)))
    (Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (k + 2))))
    (hΦ : Φ '' (Φ.source ∩ range γ) = Φ.target ∩ TopManifold.coordPlane (k + 2) k)
    (a : EuclideanSpace ℝ (Fin k)) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → flatCoord k (a, z) ∈ Φ.target)
    (μ : C(Circle, ↥(range γ)ᶜ))
    (hμ : ∀ u : Circle, ((μ u : ↥(range γ)ᶜ) : S) = Φ.symm (flatCoord k (a, ζ * (u : ℂ))))
    {x : ↥(range γ)ᶜ} {g : FundamentalGroup ↥(range γ)ᶜ x}
    (hg : FundamentalGroup.RepresentsLoop g μ)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(range γ)ᶜ)) :
    ∃ i : ℤ, h = i • Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x
      (Additive.ofMul g) := by
  have hmemZ : ∀ {s : S}, s ∈ Φ.source →
      (s ∈ range γ ↔ Φ s ∈ TopManifold.coordPlane (k + 2) k) :=
    fun hs => TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ hs
  have hsymmZ : ∀ {b : EuclideanSpace ℝ (Fin k)} {z : ℂ}, flatCoord k (b, z) ∈ Φ.target →
      (Φ.symm (flatCoord k (b, z)) ∈ range γ ↔ z = 0) := by
    intro b z hbz
    rw [hmemZ (Φ.map_target hbz), Φ.right_inv hbz, flatCoord_mem_coordPlane]
  -- the centre of the meridian, on the sphere
  have ha0 : flatCoord k (a, 0) ∈ Φ.target := hdisc 0 (by simp)
  obtain ⟨q₀, hq₀⟩ := (hsymmZ ha0).2 rfl
  have hv : ‖(q₀ : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 q₀.2
  -- a small cap around it, carried into the chart
  have hV : IsOpen (γ ⁻¹' Φ.source) := Φ.open_source.preimage γ.continuous
  have hq₀V : (⟨(q₀ : EuclideanSpace ℝ (Fin (k + 1))), mem_sphere_zero_iff_norm.2 hv⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ∈ γ ⁻¹' Φ.source := by
    show γ q₀ ∈ Φ.source
    rw [hq₀]
    exact Φ.map_target ha0
  obtain ⟨t, ht, hcap⟩ := exists_one_le_setOf_le_inner_subset hv hV hq₀V
  have hCK₁ : sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1))) ((t ^ 2 - 1) / (t ^ 2 + 1)) ⊆
      {q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
        (t ^ 2 - 1) / (t ^ 2 + 1) ≤ inner ℝ (q₀ : EuclideanSpace ℝ (Fin (k + 1))) (q : _)} :=
    fun q hq => show _ ≤ _ from le_of_lt (mem_sphereCap.1 hq)
  have hCK : sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1))) ((t ^ 2 - 1) / (t ^ 2 + 1)) ⊆
      γ ⁻¹' Φ.source := fun q hq => hcap (hCK₁ hq)
  have hCcontr : ContractibleSpace
      ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1))) ((t ^ 2 - 1) / (t ^ 2 + 1))) :=
    contractibleSpace_sphereCap hv ht
  -- the rest of the sphere is a cell, and the complement of its image has no homology
  obtain ⟨j, hj, hjr⟩ := exists_continuousMap_range_eq_compl_sphereCap hv
    (lt_of_lt_of_le one_pos ht)
  have hv0 : (q₀ : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 := fun h => by simp [h] at hv
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hF : Module.finrank ℝ ↥(ℝ ∙ (q₀ : EuclideanSpace ℝ (Fin (k + 1))))ᗮ = k :=
    Submodule.finrank_orthogonal_span_singleton hv0
  obtain ⟨d⟩ := Metric.nonempty_homeomorph_closedBall_cube
    ↥(ℝ ∙ (q₀ : EuclideanSpace ℝ (Fin (k + 1))))ᗮ hF
  have hjd : range ((γ.comp j).comp (d.symm : C(Fin k → unitInterval, _))) =
      range (γ.comp j) := by
    rw [ContinuousMap.coe_comp]
    exact d.symm.surjective.range_comp _
  have hH : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(range (γ.comp j))ᶜ)) := by
    rw [← hjd]
    exact hcell _ ((hγ.comp hj).comp d.symm.injective)
      (hjd ▸ range_comp_subset_range j γ)
  have hnotC : ∀ {q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1},
      γ q ∈ range (γ.comp j) ↔
        q ∉ sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1))) ((t ^ 2 - 1) / (t ^ 2 + 1)) := by
    intro q
    rw [← mem_compl_iff, ← hjr]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, hγ hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
  -- the coordinate of the chart along the plane
  let gc : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → EuclideanSpace ℝ (Fin k) := fun q =>
    ((flatCoord k).symm (Φ (γ q))).1
  have hgc : ∀ {q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1}, γ q ∈ Φ.source →
      flatCoord k (gc q, 0) = Φ (γ q) := by
    intro q hq
    have h1 : Φ (γ q) ∈ TopManifold.coordPlane (k + 2) k := (hmemZ hq).1 ⟨q, rfl⟩
    have h2 : flatCoord k ((flatCoord k).symm (Φ (γ q))) = Φ (γ q) :=
      (flatCoord k).apply_symm_apply _
    have h3 : ((flatCoord k).symm (Φ (γ q))).2 = 0 := by
      rw [← h2] at h1
      exact flatCoord_mem_coordPlane.1 h1
    rw [← h2]
    exact congrArg (flatCoord k) (Prod.ext rfl h3.symm)
  have hgcsymm : ∀ {q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1}, γ q ∈ Φ.source →
      Φ.symm (flatCoord k (gc q, 0)) = γ q := by
    intro q hq
    rw [hgc hq, Φ.left_inv hq]
  have hgccont : ContinuousOn gc (γ ⁻¹' Φ.source) :=
    continuous_fst.comp_continuousOn ((flatCoord k).symm.continuous.comp_continuousOn
      (Φ.continuousOn.comp γ.continuous.continuousOn fun q hq => hq))
  -- a tube of constant radius around the closed cap
  have hK₁ : IsCompact {q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
      (t ^ 2 - 1) / (t ^ 2 + 1) ≤ inner ℝ (q₀ : EuclideanSpace ℝ (Fin (k + 1))) (q : _)} :=
    (isClosed_setOf_le_inner _ _).isCompact
  have hK₂ := hK₁.image_of_continuousOn (hgccont.mono hcap)
  have hT₀ : IsOpen ((flatCoord k) ⁻¹' Φ.target) := Φ.open_target.preimage (flatCoord k).continuous
  have hK₂T : (gc '' {q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
      (t ^ 2 - 1) / (t ^ 2 + 1) ≤ inner ℝ (q₀ : EuclideanSpace ℝ (Fin (k + 1))) (q : _)}) ×ˢ
      ({0} : Set ℂ) ⊆ (flatCoord k) ⁻¹' Φ.target := by
    rintro ⟨b, z⟩ ⟨⟨q, hq, rfl⟩, hz⟩
    obtain rfl : z = 0 := hz
    show flatCoord k (gc q, 0) ∈ Φ.target
    rw [hgc (hcap hq)]
    exact Φ.map_source (hcap hq)
  obtain ⟨U, V, -, hVo, hK₂U, h0V, hUV⟩ :=
    generalized_tube_lemma hK₂ isCompact_singleton hT₀ hK₂T
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hVo 0 (h0V rfl)
  have htube : ∀ q ∈ sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1))) ((t ^ 2 - 1) / (t ^ 2 + 1)),
      ∀ z : ℂ, ‖z‖ < δ → flatCoord k (gc q, z) ∈ Φ.target := fun q hq z hz =>
    hUV (mk_mem_prod (hK₂U ⟨q, hCK₁ hq, rfl⟩) (hball (mem_ball_zero_iff.2 hz)))
  -- the tube map
  let τ : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1))) ((t ^ 2 - 1) / (t ^ 2 + 1))) × ℂ → S :=
    fun p => Φ.symm (flatCoord k (gc p.1, p.2))
  -- the plane coordinate is an open embedding of the cap
  have hψ : IsEmbedding (fun q : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
      ((t ^ 2 - 1) / (t ^ 2 + 1))) => (flatCoord k).symm (Φ (γ q))) := by
    have h1 : IsEmbedding (fun q : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
        ((t ^ 2 - 1) / (t ^ 2 + 1))) => γ q) :=
      (γ.continuous.isClosedEmbedding hγ).isEmbedding.comp IsEmbedding.subtypeVal
    exact (flatCoord k).symm.isEmbedding.comp
      (Φ.isOpenEmbedding_restrict.isEmbedding.comp (h1.codRestrict Φ.source fun q => hCK q.2))
  have hgemb : IsEmbedding (fun q : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
      ((t ^ 2 - 1) / (t ^ 2 + 1))) => gc q) := by
    refine IsEmbedding.of_comp (continuous_fst.comp hψ.continuous)
      (Continuous.prodMk_left (0 : ℂ)) ?_
    have h2 : ((fun b : EuclideanSpace ℝ (Fin k) => (b, (0 : ℂ))) ∘
        fun q : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
          ((t ^ 2 - 1) / (t ^ 2 + 1))) => gc q) =
        fun q : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
          ((t ^ 2 - 1) / (t ^ 2 + 1))) => (flatCoord k).symm (Φ (γ q)) := by
      funext q
      show (gc q, (0 : ℂ)) = (flatCoord k).symm (Φ (γ q))
      rw [← hgc (hCK q.2), Homeomorph.symm_apply_apply]
    rw [h2]
    exact hψ
  have hgrange : range (fun q : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
      ((t ^ 2 - 1) / (t ^ 2 + 1))) => gc q) =
      (fun b : EuclideanSpace ℝ (Fin k) => flatCoord k (b, 0)) ⁻¹'
        (Φ.symm.source ∩ Φ.symm ⁻¹' (range (γ.comp j))ᶜ) := by
    ext b
    constructor
    · rintro ⟨q, rfl⟩
      have hq : γ q ∈ Φ.source := hCK q.2
      refine ⟨?_, ?_⟩
      · show flatCoord k (gc q, 0) ∈ Φ.target
        rw [hgc hq]
        exact Φ.map_source hq
      · show Φ.symm (flatCoord k (gc q, 0)) ∉ range (γ.comp j)
        rw [hgcsymm hq, hnotC, not_not]
        exact q.2
    · rintro ⟨hb, hb'⟩
      have hb1 : flatCoord k (b, 0) ∈ Φ.target := hb
      obtain ⟨q, hq⟩ := (hsymmZ hb1).2 rfl
      have hqC : q ∈ sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
          ((t ^ 2 - 1) / (t ^ 2 + 1)) := by
        by_contra hqC
        exact hb' (hq ▸ hnotC.2 hqC)
      refine ⟨⟨q, hqC⟩, ?_⟩
      have h4 : flatCoord k (gc q, 0) = flatCoord k (b, 0) := by
        rw [hgc (hCK hqC), hq, Φ.right_inv hb1]
      exact congrArg Prod.fst ((flatCoord k).injective h4)
  have hgopen : IsOpenEmbedding (fun q : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
      ((t ^ 2 - 1) / (t ^ 2 + 1))) => gc q) := by
    refine ⟨hgemb, ?_⟩
    rw [hgrange]
    exact (Φ.symm.isOpen_inter_preimage
      (isCompact_range (γ.comp j).continuous).isClosed.isOpen_compl).preimage
        ((flatCoord k).continuous.comp (Continuous.prodMk_left (0 : ℂ)))
  have hτ : IsOpenEmbedding (fun p : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
      ((t ^ 2 - 1) / (t ^ 2 + 1))) × ↥(ball (0 : ℂ) δ) => τ (p.1, p.2)) := by
    have h1 : IsOpenEmbedding (fun p : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
        ((t ^ 2 - 1) / (t ^ 2 + 1))) × ↥(ball (0 : ℂ) δ) => flatCoord k (gc p.1, p.2)) :=
      (flatCoord k).isOpenEmbedding.comp
        (hgopen.prodMap (isOpen_ball.isOpenEmbedding_subtypeVal))
    have hsub : ∀ p : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
        ((t ^ 2 - 1) / (t ^ 2 + 1))) × ↥(ball (0 : ℂ) δ),
        flatCoord k (gc p.1, p.2) ∈ Φ.target := fun p =>
      htube p.1 p.1.2 p.2 (mem_ball_zero_iff.1 p.2.2)
    refine ⟨Φ.symm.isOpenEmbedding_restrict.isEmbedding.comp
      (h1.isEmbedding.codRestrict Φ.target hsub), ?_⟩
    have h2 : (range fun p : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
        ((t ^ 2 - 1) / (t ^ 2 + 1))) × ↥(ball (0 : ℂ) δ) => τ (p.1, p.2)) =
        Φ.symm '' (range fun p : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
          ((t ^ 2 - 1) / (t ^ 2 + 1))) × ↥(ball (0 : ℂ) δ) => flatCoord k (gc p.1, p.2)) := by
      rw [← range_comp]
      rfl
    rw [h2]
    exact Φ.isOpen_image_symm_of_subset_target h1.isOpen_range (range_subset_iff.2 hsub)
  have hτZ : ∀ (q : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
      ((t ^ 2 - 1) / (t ^ 2 + 1)))) (z : ℂ), ‖z‖ < δ → (τ (q, z) ∈ range γ ↔ z = 0) :=
    fun q z hz => hsymmZ (htube q q.2 z hz)
  have hτZ' : ∀ (q : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
      ((t ^ 2 - 1) / (t ^ 2 + 1)))) (z : ℂ), ‖z‖ < δ → τ (q, z) ∉ range (γ.comp j) := by
    intro q z hz hmem
    have hz0 : z = 0 := (hτZ q z hz).1 (range_comp_subset_range j γ hmem)
    subst hz0
    have h5 : τ (q, 0) = γ q := hgcsymm (hCK q.2)
    rw [h5, hnotC] at hmem
    exact hmem q.2
  have hcover : ∀ s ∈ range γ, s ∉ range (γ.comp j) →
      ∃ q : ↥(sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1))) ((t ^ 2 - 1) / (t ^ 2 + 1))),
        τ (q, 0) = s := by
    rintro _ ⟨q, rfl⟩ hq
    have hqC : q ∈ sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
        ((t ^ 2 - 1) / (t ^ 2 + 1)) := by
      by_contra hqC
      exact hq (hnotC.2 hqC)
    exact ⟨⟨q, hqC⟩, hgcsymm (hCK hqC)⟩
  -- the small meridian
  have hq₀C : q₀ ∈ sphereCap (q₀ : EuclideanSpace ℝ (Fin (k + 1)))
      ((t ^ 2 - 1) / (t ^ 2 + 1)) := mem_sphereCap_self hv (capHeight_lt_one t)
  have hgq₀ : gc q₀ = a := by
    have h6 : flatCoord k (gc q₀, 0) = flatCoord k (a, 0) := by
      rw [hgc (hCK hq₀C), hq₀, Φ.right_inv ha0]
    exact congrArg Prod.fst ((flatCoord k).injective h6)
  have hζpos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hs₀ : 0 < min (δ / 2) ‖ζ‖ := lt_min (half_pos hδ) hζpos
  have hs₀δ : min (δ / 2) ‖ζ‖ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hpolar : ζ = ((‖ζ‖ : ℝ) : ℂ) * (Circle.unitVector ζ hζ : ℂ) :=
    Circle.norm_mul_unitVector ζ hζ
  -- the radial homotopy from the given meridian to the small one
  have hrad : ∀ (r : unitInterval) (u : Circle),
      ‖((((1 - (r : ℝ)) * ‖ζ‖ + (r : ℝ) * min (δ / 2) ‖ζ‖ : ℝ) : ℂ)) *
        ((Circle.unitVector ζ hζ : ℂ) * (u : ℂ))‖ =
        (1 - (r : ℝ)) * ‖ζ‖ + (r : ℝ) * min (δ / 2) ‖ζ‖ := by
    intro r u
    have h0 : 0 ≤ (1 - (r : ℝ)) * ‖ζ‖ + (r : ℝ) * min (δ / 2) ‖ζ‖ :=
      add_nonneg (mul_nonneg (sub_nonneg.2 r.2.2) hζpos.le) (mul_nonneg r.2.1 hs₀.le)
    rw [norm_mul, norm_mul, Complex.norm_real, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Real.norm_of_nonneg h0]
  have hradpos : ∀ r : unitInterval, 0 < (1 - (r : ℝ)) * ‖ζ‖ + (r : ℝ) * min (δ / 2) ‖ζ‖ := by
    intro r
    have h1 : min (δ / 2) ‖ζ‖ ≤ ‖ζ‖ := min_le_right _ _
    have h2 := r.2.1
    have h3 := r.2.2
    nlinarith
  have hradle : ∀ r : unitInterval, (1 - (r : ℝ)) * ‖ζ‖ + (r : ℝ) * min (δ / 2) ‖ζ‖ ≤ ‖ζ‖ := by
    intro r
    have h1 : min (δ / 2) ‖ζ‖ ≤ ‖ζ‖ := min_le_right _ _
    have h2 := r.2.1
    nlinarith
  have hHtgt : ∀ p : unitInterval × Circle,
      flatCoord k (a, ((((1 - (p.1 : ℝ)) * ‖ζ‖ + (p.1 : ℝ) * min (δ / 2) ‖ζ‖ : ℝ) : ℂ)) *
        ((Circle.unitVector ζ hζ : ℂ) * (p.2 : ℂ))) ∈ Φ.target := fun p =>
    hdisc _ (by rw [hrad]; exact hradle p.1)
  have hHZ : ∀ p : unitInterval × Circle,
      Φ.symm (flatCoord k (a, ((((1 - (p.1 : ℝ)) * ‖ζ‖ + (p.1 : ℝ) * min (δ / 2) ‖ζ‖ : ℝ) : ℂ)) *
        ((Circle.unitVector ζ hζ : ℂ) * (p.2 : ℂ)))) ∈ (range γ)ᶜ := by
    intro p hmem
    have h7 := (hsymmZ (hHtgt p)).1 hmem
    have h8 := hrad p.1 p.2
    rw [h7, norm_zero] at h8
    exact (hradpos p.1).ne h8
  have hHcont : Continuous fun p : unitInterval × Circle =>
      Φ.symm (flatCoord k (a, ((((1 - (p.1 : ℝ)) * ‖ζ‖ + (p.1 : ℝ) * min (δ / 2) ‖ζ‖ : ℝ) : ℂ)) *
        ((Circle.unitVector ζ hζ : ℂ) * (p.2 : ℂ)))) := by
    refine Φ.continuousOn_symm.comp_continuous ?_ hHtgt
    exact (flatCoord k).continuous.comp (by fun_prop)
  let μ' : C(Circle, ↥(range γ)ᶜ) :=
    ⟨fun u => ⟨τ (⟨q₀, hq₀C⟩, ((min (δ / 2) ‖ζ‖ : ℝ) : ℂ) *
      ((Circle.unitVector ζ hζ : ℂ) * (u : ℂ))), by
        have h9 := hHZ (1, u)
        simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul] at h9
        show Φ.symm (flatCoord k (gc q₀, _)) ∈ (range γ)ᶜ
        rw [hgq₀]
        exact h9⟩,
      by
        refine Continuous.subtype_mk ?_ _
        have h10 := hHcont.comp (Continuous.prodMk_right (1 : unitInterval))
        simp only [Function.comp_def, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul] at h10
        show Continuous fun u : Circle => Φ.symm (flatCoord k (gc q₀, _))
        rw [hgq₀]
        exact h10⟩
  have hhom : μ.Homotopic μ' := by
    refine ⟨{ toFun := fun p => ⟨_, hHZ p⟩
              continuous_toFun := Continuous.subtype_mk hHcont _
              map_zero_left := fun u => Subtype.ext ?_
              map_one_left := fun u => Subtype.ext ?_ }⟩
    · show Φ.symm (flatCoord k (a, ((((1 - ((0 : unitInterval) : ℝ)) * ‖ζ‖ +
        ((0 : unitInterval) : ℝ) * min (δ / 2) ‖ζ‖ : ℝ) : ℂ)) *
        ((Circle.unitVector ζ hζ : ℂ) * (u : ℂ)))) = (μ u : S)
      rw [hμ, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, ← mul_assoc, ← hpolar]
    · show Φ.symm (flatCoord k (a, ((((1 - ((1 : unitInterval) : ℝ)) * ‖ζ‖ +
        ((1 : unitInterval) : ℝ) * min (δ / 2) ‖ζ‖ : ℝ) : ℂ)) *
        ((Circle.unitVector ζ hζ : ℂ) * (u : ℂ)))) = Φ.symm (flatCoord k (gc q₀, _))
      rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, hgq₀]
  exact exists_eq_zsmul_loopClass_of_tube (isCompact_range γ.continuous).isClosed
    (range_comp_subset_range j γ) hH τ hτ hτZ hτZ' hcover ⟨q₀, hq₀C⟩ hs₀ hs₀δ
    (Circle.unitVector ζ hζ) μ' (fun u => rfl) (hg.of_homotopic hhom) h

/-- **The meridian lemma for homomorphisms onto the infinite cyclic group.**  In the situation
of `FoxMilnor.exists_eq_zsmul_loopClass_of_meridian`, suppose that the complement of `Z` is path
connected.  Then every surjective homomorphism from the fundamental group of the complement of
`Z` to the infinite cyclic group takes the value `1` or `-1` on every element that represents
the chart meridian `μ`. -/
theorem eq_ofAdd_one_or_neg_one_of_meridian
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, S)) (hγ : Function.Injective γ)
    (hcell : ∀ j : C(Fin k → unitInterval, S), Function.Injective j → range j ⊆ range γ →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of ↥(range j)ᶜ)))
    [PathConnectedSpace ↥(range γ)ᶜ]
    (Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (k + 2))))
    (hΦ : Φ '' (Φ.source ∩ range γ) = Φ.target ∩ TopManifold.coordPlane (k + 2) k)
    (a : EuclideanSpace ℝ (Fin k)) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → flatCoord k (a, z) ∈ Φ.target)
    (μ : C(Circle, ↥(range γ)ᶜ))
    (hμ : ∀ u : Circle, ((μ u : ↥(range γ)ᶜ) : S) = Φ.symm (flatCoord k (a, ζ * (u : ℂ))))
    {x : ↥(range γ)ᶜ} {g : FundamentalGroup ↥(range γ)ᶜ x}
    (hg : FundamentalGroup.RepresentsLoop g μ)
    (m : FundamentalGroup ↥(range γ)ᶜ x →* Multiplicative ℤ) (hm : Function.Surjective m) :
    m g = Multiplicative.ofAdd 1 ∨ m g = Multiplicative.ofAdd (-1) :=
  eq_ofAdd_one_or_neg_one_of_forall_exists_zsmul_loopClass
    (exists_eq_zsmul_loopClass_of_meridian γ hγ hcell Φ hΦ a hζ hdisc μ hμ hg) m hm

end Chart

section Covering

variable {k : ℕ} {S : Type} [TopologicalSpace S]

/-- The adapted coordinates in terms of the last two real coordinates. -/
theorem flatCoord_apply' (a : EuclideanSpace ℝ (Fin k)) (z : ℂ) :
    flatCoord k (a, z) = TopManifold.euclideanAppend k 2 (a, !₂[z.re, z.im]) := rfl

/-- **The chart meridian.**  For a flat chart `Φ` of a pair `(S, Z)`, a point `a` of `ℝᵏ` and a
nonzero complex number `ζ` such that the chart image contains the closed normal disc of radius
`‖ζ‖` at `a`, the circle `u ↦ Φ⁻¹ (a, ζ u)` is a continuous map to the complement of `Z`. -/
theorem exists_meridianCircle {Z : Set S}
    (Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (k + 2))))
    (hΦ : Φ '' (Φ.source ∩ Z) = Φ.target ∩ TopManifold.coordPlane (k + 2) k)
    (a : EuclideanSpace ℝ (Fin k)) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → flatCoord k (a, z) ∈ Φ.target) :
    ∃ μ : C(Circle, ↥Zᶜ), ∀ u : Circle,
      ((μ u : ↥Zᶜ) : S) = Φ.symm (flatCoord k (a, ζ * (u : ℂ))) := by
  have hnorm : ∀ u : Circle, ‖ζ * (u : ℂ)‖ = ‖ζ‖ := fun u => by
    rw [norm_mul, Circle.norm_coe, mul_one]
  have htgt : ∀ u : Circle, flatCoord k (a, ζ * (u : ℂ)) ∈ Φ.target := fun u =>
    hdisc _ (hnorm u).le
  have hZ : ∀ u : Circle, Φ.symm (flatCoord k (a, ζ * (u : ℂ))) ∈ Zᶜ := by
    intro u hmem
    have h1 := (TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target (htgt u))).1 hmem
    rw [Φ.right_inv (htgt u), flatCoord_mem_coordPlane] at h1
    exact mul_ne_zero hζ (Circle.coe_ne_zero u) h1
  refine ⟨⟨fun u => ⟨_, hZ u⟩, Continuous.subtype_mk ?_ _⟩, fun u => rfl⟩
  exact Φ.continuousOn_symm.comp_continuous ((flatCoord k).continuous.comp (by fun_prop)) htgt

/-- **The meridians of a chart tube that carries the first homology.**  Let `Φ` be a chart of a
space `S` with values in `ℝᵏ⁺²` and `Z` a subset of `S`.  Let `T₀` be a convex subset of `ℝᵏ`
and `δ` a radius such that the chart image contains the tube `T₀ × {‖z‖ < δ}`, in the adapted
coordinates, and suppose that the punctured tube `Φ⁻¹ (T₀ × {0 < ‖z‖ < δ})` lies in the
complement of `Z` and that its inclusion is surjective on first integral homology.  Then every
class in the first integral homology of the complement of `Z` is an integral multiple of the
homology class of any element of the fundamental group that represents a chart meridian
`u ↦ Φ⁻¹ (a, ζ u)` with `a` in `T₀` and `0 < ‖ζ‖ < δ`. -/
theorem exists_eq_zsmul_loopClass_of_surjective_chart_tube {Z : Set S}
    (Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (k + 2))))
    {T₀ : Set (EuclideanSpace ℝ (Fin k))} (hT₀ : Convex ℝ T₀) {δ : ℝ}
    (hT : flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) ⊆ Φ.target)
    (hsub : Φ.symm '' (flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) \
      TopManifold.coordPlane (k + 2) k) ⊆ Zᶜ)
    (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (SingularHomology.subspaceInclusion hsub)).hom)
    {a : EuclideanSpace ℝ (Fin k)} (ha : a ∈ T₀) {ζ : ℂ} (hζ : ζ ≠ 0) (hζδ : ‖ζ‖ < δ)
    (μ : C(Circle, ↥Zᶜ))
    (hμ : ∀ u : Circle, ((μ u : ↥Zᶜ) : S) = Φ.symm (flatCoord k (a, ζ * (u : ℂ))))
    {x : ↥Zᶜ} {g : FundamentalGroup ↥Zᶜ x} (hg : FundamentalGroup.RepresentsLoop g μ)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥Zᶜ)) :
    ∃ i : ℤ, h = i • Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x
      (Additive.ofMul g) := by
  have hcontr : ContractibleSpace ↥T₀ := hT₀.contractibleSpace ⟨a, ha⟩
  -- the tube map
  let τ : ↥T₀ × ℂ → S := fun q => Φ.symm (flatCoord k ((q.1 : EuclideanSpace ℝ (Fin k)), q.2))
  have hmemT : ∀ q : ↥T₀ × ↥(ball (0 : ℂ) δ),
      flatCoord k ((q.1 : EuclideanSpace ℝ (Fin k)), (q.2 : ℂ)) ∈ Φ.target := fun q =>
    hT ⟨(q.1, q.2), ⟨q.1.2, q.2.2⟩, rfl⟩
  have hτ : IsEmbedding (fun q : ↥T₀ × ↥(ball (0 : ℂ) δ) => τ (q.1, q.2)) := by
    have h1 : IsEmbedding (fun q : ↥T₀ × ↥(ball (0 : ℂ) δ) =>
        flatCoord k ((q.1 : EuclideanSpace ℝ (Fin k)), (q.2 : ℂ))) :=
      (flatCoord k).isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
    exact Φ.symm.isOpenEmbedding_restrict.isEmbedding.comp (h1.codRestrict Φ.target hmemT)
  -- the punctured tube, in polar coordinates
  have hemb := isEmbedding_comp_polar τ hτ
  have hrange : range (fun p : Circle × (↥T₀ × ↥(Ioo (0 : ℝ) δ)) =>
      τ (p.2.1, ((p.2.2 : ℝ) : ℂ) * (p.1 : ℂ))) =
      Φ.symm '' (flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) \ TopManifold.coordPlane (k + 2) k) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      have hp0 : ((p.2.2 : ℝ) : ℂ) * (p.1 : ℂ) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast p.2.2.2.1.ne') (Circle.coe_ne_zero _)
      have hpn : ‖((p.2.2 : ℝ) : ℂ) * (p.1 : ℂ)‖ < δ := by
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg p.2.2.2.1.le]
        exact p.2.2.2.2
      exact ⟨_, ⟨⟨(p.2.1, _), ⟨p.2.1.2, mem_ball_zero_iff.2 hpn⟩, rfl⟩,
        fun hpl => hp0 (flatCoord_mem_coordPlane.1 hpl)⟩, rfl⟩
    · rintro ⟨_, ⟨⟨⟨b, z⟩, ⟨hb, hz⟩, rfl⟩, hpl⟩, rfl⟩
      have hz0 : z ≠ 0 := fun h0 => hpl (flatCoord_mem_coordPlane.2 h0)
      have hzδ : ‖z‖ < δ := mem_ball_zero_iff.1 hz
      refine ⟨(Circle.unitVector z hz0, (⟨b, hb⟩, ⟨‖z‖, norm_pos_iff.2 hz0, hzδ⟩)), ?_⟩
      show Φ.symm (flatCoord k (b, ((‖z‖ : ℝ) : ℂ) * (Circle.unitVector z hz0 : ℂ))) = _
      rw [← Circle.norm_mul_unitVector z hz0]
  let eW : Circle × (↥T₀ × ↥(Ioo (0 : ℝ) δ)) ≃ₜ
      ↥(Φ.symm '' (flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) \ TopManifold.coordPlane (k + 2) k)) :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let χ : C(Circle × (↥T₀ × ↥(Ioo (0 : ℝ) δ)), ↥Zᶜ) :=
    ⟨fun p => inclusion hsub (eW p), (continuous_inclusion hsub).comp eW.continuous⟩
  have hχsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom χ)).hom := by
    have hcomp : TopCat.ofHom χ = TopCat.ofHom (eW : C(_, _)) ≫
        SingularHomology.subspaceInclusion hsub := rfl
    rw [hcomp, Functor.map_comp, ModuleCat.hom_comp]
    exact hsurj.comp (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) 1 eW).surjective
  refine exists_eq_zsmul_loopClass_of_surjective_tube τ χ (fun _ => rfl) hχsurj ⟨a, ha⟩
    (norm_pos_iff.2 hζ) hζδ (Circle.unitVector ζ hζ) μ (fun u => ?_) hg h
  rw [hμ, ← mul_assoc, ← Circle.norm_mul_unitVector ζ hζ]

variable [T2Space S]

variable {E : Type} [TopologicalSpace E] [AddAction ℤ E] [PathConnectedSpace E]

/-- **Monodromy of the meridian.**  Let `Z` be the image of an injective continuous map from the
standard `k`-sphere to a Hausdorff space in which the complements of the `k`-cells in `Z` have
no first integral homology, `Φ` a flat chart of the pair, and `μ` the chart meridian
`u ↦ Φ⁻¹ (a, ζ u)`, in a closed normal disc inside the chart image.  For every infinite cyclic
covering of the complement of `Z` with path-connected total space, the monodromy character
takes the value `1` or `-1` on every element of the fundamental group that represents `μ`. -/
theorem monodromyInt_meridian
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, S)) (hγ : Function.Injective γ)
    (hcell : ∀ j : C(Fin k → unitInterval, S), Function.Injective j → range j ⊆ range γ →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of ↥(range j)ᶜ)))
    (Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (k + 2))))
    (hΦ : Φ '' (Φ.source ∩ range γ) = Φ.target ∩ TopManifold.coordPlane (k + 2) k)
    (a : EuclideanSpace ℝ (Fin k)) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → flatCoord k (a, z) ∈ Φ.target)
    (μ : C(Circle, ↥(range γ)ᶜ))
    (hμ : ∀ u : Circle, ((μ u : ↥(range γ)ᶜ) : S) = Φ.symm (flatCoord k (a, ζ * (u : ℂ))))
    {p : E → ↥(range γ)ᶜ} (hp : IsAddQuotientCoveringMap p ℤ) (y : E)
    {g : FundamentalGroup ↥(range γ)ᶜ (p y)} (hg : FundamentalGroup.RepresentsLoop g μ) :
    Hurewicz.monodromyInt hp y g = Multiplicative.ofAdd 1 ∨
      Hurewicz.monodromyInt hp y g = Multiplicative.ofAdd (-1) := by
  have := pathConnectedSpace_of_isAddQuotientCoveringMap hp
  exact eq_ofAdd_one_or_neg_one_of_meridian γ hγ hcell Φ hΦ a hζ hdisc μ hμ hg _
    (Hurewicz.monodromyInt_surjective hp y)

/-- **The lifted meridian.**  In the situation of `FoxMilnor.monodromyInt_meridian`, let `c` be a
loop at `p y` that runs once around the chart meridian: `c s = Φ⁻¹ (a, ζ e^{2πis})`.  Then the
lift of `c` starting at `y` ends at `1 +ᵥ y` or at `(-1) +ᵥ y`: the meridian is carried to a
generator of the group of deck transformations. -/
theorem liftPath_meridian_eq_vadd
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, S)) (hγ : Function.Injective γ)
    (hcell : ∀ j : C(Fin k → unitInterval, S), Function.Injective j → range j ⊆ range γ →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of ↥(range j)ᶜ)))
    (Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (k + 2))))
    (hΦ : Φ '' (Φ.source ∩ range γ) = Φ.target ∩ TopManifold.coordPlane (k + 2) k)
    (a : EuclideanSpace ℝ (Fin k)) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → flatCoord k (a, z) ∈ Φ.target)
    {p : E → ↥(range γ)ᶜ} (hp : IsAddQuotientCoveringMap p ℤ) (y : E) (c : Path (p y) (p y))
    (hc : ∀ s : unitInterval, ((c s : ↥(range γ)ᶜ) : S) =
      Φ.symm (flatCoord k (a, ζ * (Circle.exp (2 * Real.pi * s) : ℂ)))) :
    hp.isCoveringMap.liftPath c y c.source 1 = (1 : ℤ) +ᵥ y ∨
      hp.isCoveringMap.liftPath c y c.source 1 = (-1 : ℤ) +ᵥ y := by
  obtain ⟨μ, hμ⟩ := exists_meridianCircle Φ hΦ a hζ hdisc
  have hrep := FundamentalGroup.representsLoop_fromPath c μ
    (fun s => Subtype.ext (by rw [hμ, hc]))
  rcases monodromyInt_meridian γ hγ hcell Φ hΦ a hζ hdisc μ hμ hp y hrep with h | h
  · exact Or.inl (liftPath_eq_vadd_of_monodromyInt_eq hp y c 1 h)
  · exact Or.inr (liftPath_eq_vadd_of_monodromyInt_eq hp y c (-1) h)

omit [T2Space S] in
/-- **The lifted meridian of a chart tube that carries the first homology.**  Let `Φ` be a flat
chart of a pair `(S, Z)`, `T₀` a convex subset of `ℝᵏ` and `δ` a radius such that the chart
image contains the tube `T₀ × {‖z‖ < δ}`, and suppose that the inclusion of the punctured tube
`Φ⁻¹ (T₀ × {0 < ‖z‖ < δ})` into the complement of `Z` is surjective on first integral
homology.  Let `p : E → Zᶜ` be an infinite cyclic covering with path-connected total space and
`c` a loop at `p y` that runs once around a chart meridian of the tube:
`c s = Φ⁻¹ (a, ζ e^{2πis})` with `a` in `T₀` and `0 < ‖ζ‖ < δ`.  Then the lift of `c` starting
at `y` ends at `1 +ᵥ y` or at `(-1) +ᵥ y`. -/
theorem liftPath_meridian_eq_vadd_of_surjective_chart_tube {Z : Set S}
    (Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (k + 2))))
    (hΦ : Φ '' (Φ.source ∩ Z) = Φ.target ∩ TopManifold.coordPlane (k + 2) k)
    {T₀ : Set (EuclideanSpace ℝ (Fin k))} (hT₀ : Convex ℝ T₀) {δ : ℝ}
    (hT : flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) ⊆ Φ.target)
    (hsub : Φ.symm '' (flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) \
      TopManifold.coordPlane (k + 2) k) ⊆ Zᶜ)
    (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (SingularHomology.subspaceInclusion hsub)).hom)
    {a : EuclideanSpace ℝ (Fin k)} (ha : a ∈ T₀) {ζ : ℂ} (hζ : ζ ≠ 0) (hζδ : ‖ζ‖ < δ)
    {p : E → ↥Zᶜ} (hp : IsAddQuotientCoveringMap p ℤ) (y : E) (c : Path (p y) (p y))
    (hc : ∀ s : unitInterval, ((c s : ↥Zᶜ) : S) =
      Φ.symm (flatCoord k (a, ζ * (Circle.exp (2 * Real.pi * s) : ℂ)))) :
    hp.isCoveringMap.liftPath c y c.source 1 = (1 : ℤ) +ᵥ y ∨
      hp.isCoveringMap.liftPath c y c.source 1 = (-1 : ℤ) +ᵥ y := by
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → flatCoord k (a, z) ∈ Φ.target := fun z hz =>
    hT ⟨(a, z), ⟨ha, mem_ball_zero_iff.2 (hz.trans_lt hζδ)⟩, rfl⟩
  obtain ⟨μ, hμ⟩ := exists_meridianCircle Φ hΦ a hζ hdisc
  have hrep := FundamentalGroup.representsLoop_fromPath c μ
    (fun s => Subtype.ext (by rw [hμ, hc]))
  have := pathConnectedSpace_of_isAddQuotientCoveringMap hp
  rcases eq_ofAdd_one_or_neg_one_of_forall_exists_zsmul_loopClass
    (exists_eq_zsmul_loopClass_of_surjective_chart_tube Φ hT₀ hT hsub hsurj ha hζ hζδ μ hμ hrep)
    _ (Hurewicz.monodromyInt_surjective hp y) with h | h
  · exact Or.inl (liftPath_eq_vadd_of_monodromyInt_eq hp y c 1 h)
  · exact Or.inr (liftPath_eq_vadd_of_monodromyInt_eq hp y c (-1) h)

end Covering

end FoxMilnor
