/-
The exterior of a hyperbolic knot.
-/
import Canon.Knot.HyperbolicKnot
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Knot.ExteriorDouble
import Canon.Lemmas.Knot.TorusKnotNoFiniteVolume
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Manifold3.EmptyFamily
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.FurtherTheorems.GraphKnot.CyclicEnd
import Canon.Lemmas.FurtherTheorems.GraphKnot.SeifertExterior

/-!
# The exterior of a hyperbolic knot

The boundary torus of the exterior of a hyperbolic knot is injective on fundamental groups:
otherwise the tube of the knot without its core is an end with cyclic group, and the volume is
infinite.  If the exterior were Seifert fibred then the group of the knot would have a centre, and
the volume would be infinite as well.

## Main results

* `FurtherTheorems.GraphKnot.isPi1Injective_boundary_exterior`
* `FurtherTheorems.GraphKnot.isEmpty_seifertFibration_exterior`
* `FurtherTheorems.GraphKnot.isGeometricDecomposition_empty_exterior`
-/

noncomputable section

open Set Topology FundamentalGroup Manifold3
open scoped Manifold

namespace FurtherTheorems.GraphKnot

/-- A homomorphism from `ℤ²` to a group without torsion is injective or has cyclic image. -/
theorem injective_or_exists_forall_mem_zpowers {G : Type*} [Group G]
    (htf : ∀ g : G, IsOfFinOrder g → g = 1) (ρ : Multiplicative ℤ × Multiplicative ℤ →* G) :
    Function.Injective ρ ∨ ∃ c, ∀ x, ρ x ∈ Subgroup.zpowers c := by
  refine or_iff_not_imp_left.2 fun h => ?_
  rw [injective_iff_map_eq_one] at h
  push Not at h
  obtain ⟨⟨m, n⟩, h1, hne⟩ := h
  obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective m
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective n
  have hd : 0 < Int.gcd m n := Int.gcd_pos_iff.2 (by
    by_contra! h0
    exact hne (by rw [h0.1, h0.2]; rfl))
  obtain ⟨m', n', hcop, hm, hn⟩ := Int.exists_gcd_one hd
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hcop
  set d := Int.gcd m n
  have h0 : ρ (Multiplicative.ofAdd m', Multiplicative.ofAdd n') = 1 := by
    refine htf _ (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, ?_⟩)
    rw [← map_pow, ← h1]
    refine congrArg ρ (Prod.ext ?_ ?_)
    · show Multiplicative.ofAdd m' ^ d = _
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
      exact congrArg Multiplicative.ofAdd hm.symm
    · show Multiplicative.ofAdd n' ^ d = _
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
      exact congrArg Multiplicative.ofAdd hn.symm
  refine ⟨ρ (Multiplicative.ofAdd (-v), Multiplicative.ofAdd u), fun ⟨s, t⟩ => ?_⟩
  obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective s
  obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
  refine ⟨m' * t - n' * s, ?_⟩
  have hst : (Multiplicative.ofAdd s, Multiplicative.ofAdd t) =
      (Multiplicative.ofAdd m', Multiplicative.ofAdd n') ^ (u * s + v * t) *
        (Multiplicative.ofAdd (-v), Multiplicative.ofAdd u) ^ (m' * t - n' * s) := by
    refine Prod.ext (congrArg Multiplicative.ofAdd ?_) (congrArg Multiplicative.ofAdd ?_)
    · show s = (u * s + v * t) * m' + (m' * t - n' * s) * (-v)
      linear_combination -s * huv
    · show t = (u * s + v * t) * n' + (m' * t - n' * s) * u
      linear_combination -t * huv
  show ρ _ ^ _ = _
  rw [hst, map_mul, map_zpow, map_zpow, h0, one_zpow, one_mul]

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The solid torus of a tube without its core, parametrised by the torus and the line. -/
def puncturedTube (T : Knot.Tube K) : C((Circle × Circle) × ℝ, ↥K.complement) where
  toFun p := ⟨T 0 (Complex.arg (p.1.1 : ℂ), (Real.exp p.2 : ℂ) * (p.1.2 : ℂ)),
    T.mem_complement 0 _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
      (Circle.coe_ne_zero _))⟩
  continuous_toFun := (T.isOpenEmbedding_apply_arg.continuous.comp
    (by fun_prop : Continuous fun p : (Circle × Circle) × ℝ =>
      (p.1.1, (Real.exp p.2 : ℂ) * (p.1.2 : ℂ)))).subtype_mk _

/-- The parametrisation is an open embedding. -/
theorem isOpenEmbedding_puncturedTube (T : Knot.Tube K) : IsOpenEmbedding (puncturedTube T) := by
  have h1 : IsOpenEmbedding (Prod.map id fun p : Circle × ℝ => (Real.exp p.2 : ℂ) * (p.1 : ℂ) :
      Circle × (Circle × ℝ) → Circle × ℂ) :=
    IsOpenEmbedding.id.prodMap Manifold3.StandardTorus.isOpenEmbedding_coe_polar
  exact IsOpenEmbedding.of_comp _ K.complement.isOpen.isOpenEmbedding_subtypeVal
    (T.isOpenEmbedding_apply_arg.comp (h1.comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding))

/-- The solid torus of a tube covers the complement of the knot up to a compact set. -/
theorem isCompact_compl_range_puncturedTube (T : Knot.Tube K) :
    IsCompact (range (puncturedTube T))ᶜ := by
  have h : IsClosed (range fun p : Circle × ℂ => T 0 (Complex.arg (p.1 : ℂ), p.2))ᶜ :=
    T.isOpenEmbedding_apply_arg.isOpen_range.isClosed_compl
  refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  convert h.isCompact using 1
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨⟨z, w⟩, hzw⟩
    have hw : w ≠ 0 := fun hw => (K.mem_complement _).1 x.2 0 (Complex.arg (z : ℂ)) (by
      rw [← T.core, ← hzw, hw])
    refine hx ⟨((z, Circle.ofNormOne (w / ‖w‖) (by simp [hw])), Real.log ‖w‖), Subtype.ext ?_⟩
    refine Eq.trans (congrArg (fun v => T 0 (Complex.arg (z : ℂ), v)) ?_) hzw
    show ((Real.exp (Real.log ‖w‖) : ℝ) : ℂ) * (w / ‖w‖) = w
    rw [Real.exp_log (norm_pos_iff.2 hw),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]
  · intro hx
    have hxK : x ∈ K.complement := (K.mem_complement x).2 fun i t h => hx ⟨(Circle.exp t, 0), by
      rw [← h, ← T.core, Subsingleton.elim i 0]
      exact T.apply_arg_exp 0 t 0⟩
    exact ⟨⟨x, hxK⟩, fun ⟨p, hp⟩ => hx ⟨(p.1.1, _), congrArg Subtype.val hp⟩, rfl⟩

/-- The complement of a knot is not compact. -/
theorem not_compactSpace_complement
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ CompactSpace ↥K.complement := fun h => by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hc : IsClopen (K.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨(isCompact_iff_compactSpace.2 h).isClosed, K.complement.isOpen⟩
  have := K.pathConnectedSpace_complement_knot
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥K.complement)
  have hu : K 0 0 ∈ (K.complement : Set _) := by
    rw [hc.eq_univ ⟨x, x.2⟩]
    trivial
  exact (K.mem_complement (K 0 0)).1 hu 0 0 rfl

/-- **The boundary torus of a hyperbolic knot is injective on fundamental groups.** -/
theorem isPi1Injective_boundary_exterior (hK : K.IsHyperbolicKnot) (T : Knot.Tube K) :
    IsPi1Injective (TopManifold.boundary 3 ↥T.exterior) := by
  obtain ⟨H, hΓ, hvol⟩ := hK
  have htf : ∀ (x : ↥K.complement) (g : FundamentalGroup ↥K.complement x),
      IsOfFinOrder g → g = 1 := fun x g hg => by
    obtain ⟨p, rfl⟩ := H.proj_surj x
    let e := H.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨p, rfl⟩
    obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
    let w : H.Γ := (e g).unop
    have hw : w ^ n = 1 := by
      rw [← MulOpposite.unop_pow, ← map_pow, hgn, map_one, MulOpposite.unop_one]
    have hw1 : (w : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) = 1 :=
      Hyperbolic.eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hΓ H.free w.2
        (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, congrArg Subtype.val hw⟩)
    exact e.map_eq_one_iff.1 (MulOpposite.unop_injective (Subtype.ext hw1))
  have key : ∀ p, Function.Injective (FundamentalGroup.map (boundaryMap T) p) := fun p => by
    let ι : C(Circle × Circle, (Circle × Circle) × ℝ) := ⟨fun q => (q, 0), by fun_prop⟩
    let f := (puncturedTube T).comp ι
    have hf : f = T.exteriorInclusion.comp (boundaryMap T) := by
      refine ContinuousMap.ext fun q => Subtype.ext ?_
      show T 0 (_, (Real.exp 0 : ℂ) * _) = _
      rw [Real.exp_zero, Complex.ofReal_one, one_mul]
      rfl
    have hsurj : Function.Surjective (FundamentalGroup.map ι p) := fun α => by
      have hinj : Function.Injective (FundamentalGroup.map
          (ContinuousMap.fst : C((Circle × Circle) × ℝ, Circle × Circle)) (p, 0)) := fun β γ h => by
        rw [← Path.Homotopic.prod_projLeft_projRight β, ← Path.Homotopic.prod_projLeft_projRight γ]
        exact congrArg₂ Path.Homotopic.prod h (Subsingleton.elim _ _)
      let β : FundamentalGroup (Circle × Circle) p :=
        FundamentalGroup.map ContinuousMap.fst (p, (0 : ℝ)) α
      exact ⟨β, hinj ((map_comp_apply ContinuousMap.fst ι p β).symm.trans (map_id_apply p β))⟩
    rcases injective_or_exists_forall_mem_zpowers (htf _)
      ((FundamentalGroup.map f p).comp (torusEquiv p.1 p.2).symm.toMonoidHom) with h | ⟨c, hc⟩
    · refine fun α β hαβ => (torusEquiv p.1 p.2).injective (h ?_)
      show FundamentalGroup.map f p ((torusEquiv p.1 p.2).symm (torusEquiv p.1 p.2 α)) =
        FundamentalGroup.map f p ((torusEquiv p.1 p.2).symm (torusEquiv p.1 p.2 β))
      rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
      have hmap : ∀ g : C(Circle × Circle, ↥K.complement),
          g = T.exteriorInclusion.comp (boundaryMap T) →
            FundamentalGroup.map g p α = FundamentalGroup.map g p β := by
        rintro _ rfl
        rw [map_comp_apply, map_comp_apply, hαβ]
      exact hmap f hf
    · refine absurd (volume_eq_top_of_isOpenEmbedding H hΓ (not_compactSpace_complement K)
        (isOpenEmbedding_puncturedTube T) (isCompact_compl_range_puncturedTube T) (y := (p, 0))
        (c := c) fun α => ?_) hvol.ne
      obtain ⟨β, rfl⟩ := hsurj α
      have h := hc (torusEquiv p.1 p.2 β)
      have hβ : (FundamentalGroup.map f p) ((torusEquiv p.1 p.2).symm (torusEquiv p.1 p.2 β)) =
          FundamentalGroup.map (puncturedTube T) (p, 0) (FundamentalGroup.map ι p β) := by
        rw [MulEquiv.symm_apply_apply]
        exact map_comp_apply _ _ _ _
      exact hβ ▸ h
  have hb : IsEmbedding (boundaryMap T) :=
    ((boundaryMap T).continuous.isClosedEmbedding (boundaryMap_injective T)).isEmbedding
  rw [← range_boundaryMap T]
  rintro ⟨_, p, rfl⟩
  refine Function.Injective.of_comp_right (fun α β h => key p ?_)
    (FundamentalGroup.map_homeomorph_bijective hb.toHomeomorph p).2
  exact ((map_comp_apply _ _ _ _).trans h).trans (map_comp_apply _ _ _ _).symm

/-- **The exterior of a hyperbolic knot is not Seifert fibred.** -/
theorem isEmpty_seifertFibration_exterior (hK : K.IsHyperbolicKnot) (T : Knot.Tube K) :
    IsEmpty (SeifertFibration ↥T.exterior) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨x, d, hd, hdc⟩ := exists_ne_one_forall_mul_comm T S
    (isPi1Injective_boundary_exterior hK T)
  obtain ⟨H, -, hvol⟩ := hK
  have := K.pathConnectedSpace_complement_knot
  let p := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  let E : FundamentalGroup ↥T.exterior x ≃* FundamentalGroup ↥K.complement (H.proj p) :=
    (mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x).trans
      (fundamentalGroupMulEquivOfPathConnected _ _)
  obtain ⟨w, hw, hw1, hwc⟩ := H.exists_mem_ne_one_forall_mul_comm p (z := E d)
    (fun h => hd (E.map_eq_one_iff.1 h)) fun c => by
      apply E.symm.injective
      simp only [map_mul, MulEquiv.symm_apply_apply]
      exact hdc _
  exact hvol.ne (H.volume_eq_top_of_central w hw hw1 hwc)

/-- No torus is needed to cut the exterior of a hyperbolic knot into geometric pieces. -/
theorem isGeometricDecomposition_empty_exterior (hK : K.IsHyperbolicKnot) (T : Knot.Tube K) :
    IsGeometricDecomposition (∅ : Set (Set T.exterior)) := by
  obtain ⟨H, -, hvol⟩ := hK
  have := K.pathConnectedSpace_complement_knot
  have := T.pathConnectedSpace_exterior
  obtain ⟨e⟩ := T.nonempty_complement_homeomorph_interior_exterior
  refine isGeometricDecomposition_empty_of_hyperbolic_compl (H.transport
    ((T.isOpenEmbedding_interior_exterior.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr
      (T.range_interior_exterior.trans T.interior_exterior.symm))).trans e.symm)) ?_
  rwa [Hyperbolic.CompleteStructure.transport_volume]

end FurtherTheorems.GraphKnot
