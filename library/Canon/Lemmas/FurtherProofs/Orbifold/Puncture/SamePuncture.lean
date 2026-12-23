/-
Bundles over four-orbifolds which are isomorphic without some points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Existence
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ExtendedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.FlatCone
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Removable

/-!
# Bundles with the same punctures

Let two bundles over a four-orbifold be isomorphic without finitely many points, near which the
second is a cone.  If the automorphisms of the bundles over the links of the points join all flat
connections, then the second bundle is isomorphic to one which is the first off these points and
has the same puncture.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_isRelative_of_isBundleMap`
-/

open scoped Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_apply)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type*} [Finite ι] {N : κ → SliceDatum J}
  {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T T₂ : MetricFrame I M 4} {T' : MetricFrame I M' 4}
  {F : QuaternionBundle T} {F₂ : QuaternionBundle T₂} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K O : Set M} {hO : IsOpen O}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (N₀ i).Slice) M} {r : ι → ℝ}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}

/-- **Bundles which are isomorphic without the points** have the same punctures, after a change near
the points. -/
theorem exists_isRelative_of_isBundleMap (p : Puncture W' W j q K)
    (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0)
    (ht : ∀ i, Subsingleton ((N₀ i).Orbit (N₀ i).bundle.automorphisms))
    (hT : T₂.IsIdentification T (.refl M)) (hF₂ : ∀ i, F₂.IsConeAt (N₀ i) (q i) (c i) (r i))
    (hOq : ∀ x, x ∈ O ↔ ∀ i, x ≠ q i) (hU : F₂.IsBundleMap F (.ofSet O hO) U (fun _ => 1) b) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (h : F₁.IsRelative F (interior K)ᶜ)
      (hW : ∀ x, 0 < W.time x → x ∈ (interior K)ᶜ) (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (d : M → FormSpace),
      Nonempty (Puncture W' (h.ends W hW) j q K) ∧
        F₂.IsBundleMap F₁ (.refl M) V (fun _ => 1) d ∧
          ∀ x ∉ K, lift x ∈ (regular : Set (Cover I M)) → V x = U x := by
  have hjs (y : M') : y ∈ j.source := p.source_eq ▸ mem_univ y
  have hOj : O = j.target := by
    ext x
    rw [hOq, p.target_eq, mem_compl_iff, mem_range, not_exists]
    exact forall_congr' fun i => ne_comm
  -- a connection of `F₂` which is flat near the points
  choose A₀ hA₀ hf using fun i => (hF₂ i).exists_curvature_eq_zero
  obtain ⟨A₂, hA₂, hAA⟩ := exists_isConnection_near (F := F₂) p.injective hA₀
  have hflat (i : ι) : ∀ᶠ x in 𝓝 (q i), x ≠ q i → ∀ k l, F₂.curvature A₂ k l x = 0 := by
    filter_upwards [(hAA i).eventuallyEq_nhds, (hF₂ i).mem_nhds 0] with x hx hxc hxq k l
    obtain ⟨z, hz, rfl⟩ := hxc.resolve_left hxq
    rw [curvature_congr hx, hf i _ ((c i).map_source ((hF₂ i).source_eq.ge hz))]
  -- it is one without the points
  have hUp : T₂.IsPositive T (.ofSet O hO) := (hT.isPositive.restrOpen hO).of_eqOnSource
    ⟨(univ_inter O).symm, fun _ _ => rfl⟩
  obtain ⟨b₂, hQ⟩ : ∃ b₂, F'.IsBundleMap F₂ j (fun y => (p.turn y).trans (U (j y)).symm)
      p.matrix b₂ := by
    have h1 := (p.isBundleMap.trans (hU.symm hUp)).of_eqOnSource (i := j)
      ⟨ext fun y => ⟨fun _ => ⟨hjs y, hOj.superset (j.map_source (hjs y))⟩, fun _ => hjs y⟩,
        fun _ _ => rfl⟩
    simp only [inv_one, mul_one] at h1
    exact ⟨_, h1⟩
  have hpos := p.isPositive.trans hT.symm.isPositive
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at hpos
  set A' : M' → FormSpace := fun y =>
    formMap (p.matrix y) ((p.turn y).trans (U (j y)).symm).symm (A₂ (j y)) + b₂ y
  have hA' : F'.IsConnection A' := hQ.isConnection p.source_eq hA₂
  obtain ⟨R, hR⟩ : ∃ R, ∀ i (z : ℝ × (N₀ i).Slice), R < z.1 → ∀ k l,
      F'.curvature A' k l ((W'.endAt (.inr i)).map z) = 0 := by
    obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_all.2 fun i =>
      eventually_comap.1 ((p.tendsto i).eventually (hflat i)))
    refine ⟨R, fun i z hz k l => ?_⟩
    have h1 := hR z.1 hz.le i z rfl fun h => p.target_eq.subset (j.map_source (hjs _)) ⟨i, h.symm⟩
    refine (hQ.curvature_eq_of_conformal p.source_eq p.factor_pos p.matrix_mul_transpose hpos
      (hA₂.1.isSmoothAt _) k l).trans ((congrArg _ (Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun b _ => ?_)).trans (map_zero _))
    exact (congrArg (_ • ·) (h1 a b)).trans (smul_zero _)
  obtain ⟨g, hg, hg1, hgb⟩ := W'.exists_gaugeTransform_eq_liftForm hA' (s := range Sum.inr) (R := R)
    (by
      rintro _ ⟨i, rfl⟩ z hz
      exact hR i z (hz.trans_eq (one_mul z.1)))
  have hgb' (i : ι) : ∃ b : (N₀ i).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
      (N₀ i).bundle.IsConnection b ∧ (∀ k m y, (N₀ i).bundle.curvature b k m y = 0) ∧
        ∀ t y, max R (1 / 4) < t →
          F'.gaugeTransform g A' ((W'.endAt (.inr i)).map (t, y)) = liftForm (b y) := by
    obtain ⟨b, hb, hb0, h1⟩ := hgb (.inr i) (mem_range_self i)
    exact ⟨b, hb, hb0, fun t y ht => h1 t y (ht.trans_eq (one_mul t).symm)⟩
  choose B hB hB0 hgB using hgb'
  -- the bundle which is changed at the points
  obtain ⟨A₁, R₁, hA₁, hβ⟩ := p.exists_static
  choose β hβ using hβ
  choose v a hv hvB using fun i => SliceDatum.exists_carry_eq (ht i)
    ⟨β i, p.isCritical hA₁ (h0 i) (hβ i)⟩ ⟨B i, hB i, fun k y => by
      rw [h0, PiLp.zero_apply, add_zero]
      exact hB0 i _ _ y⟩
  obtain ⟨T₁, F₁, h, hW, p₁, A₃, R₃, hA₃, h3⟩ :=
    p.exists_carry_eq hv hA₁ fun i z hz => hβ i z _ hz rfl
  obtain ⟨A₄, hA₄, h4⟩ := p₁.exists_pull_eq (hA'.gaugeTransform hg) hA₃ fun i => by
    refine ⟨0, 1, max (max R (1 / 4)) R₃, one_pos, fun z y hz hy => ?_⟩
    have h4 : F'.gaugeTransform g A' y - p₁.pull A₃ y = 0 := by
      rw [← hy, h3 i z ((le_max_right _ _).trans_lt hz), hvB i]
      exact sub_eq_zero.2 (hgB i z.1 z.2 ((le_max_left _ _).trans_lt hz))
    have h5 (k l : Fin 4) : F'.curvature (F'.gaugeTransform g A') k l y = 0 := by
      rw [curvature_gaugeTransform (hA'.1.isDiffAt _) (hg.1.isSmoothAt _)
        (ne_zero_of_mem_gaugeGroup hg _), ← hy,
        hR i z ((le_max_left R (1 / 4)).trans_lt ((le_max_left _ _).trans_lt hz)), mul_zero,
        zero_mul]
    refine ⟨by rw [h4, PiLp.zero_apply], by simp [h4], fun k l => by simp [h5], fun k => ?_⟩
    simp [selfDualCurvature, PropertyP.selfDual, h5]
  -- the isomorphism
  choose S hS using fun y => exists_forall_eq_mul_mul_inv (hg.2 y)
  have hSg (y : M') (q : ℍ[ℝ]) : (S y).symm q = (g y)⁻¹ * q * g y :=
    (S y).symm_apply_eq.2 (by simp [hS, mul_assoc, ne_zero_of_mem_gaugeGroup hg])
  have h5 := (isBundleMap_of_mem_gaugeGroup hg hSg).trans hQ
  rw [OpenPartialHomeomorph.refl_trans] at h5
  have hT₁ : T₂.IsIdentification T₁ (.refl M) := by
    simpa using hT.trans h.isIdentification_frame.symm
  obtain ⟨V, d, hV, -, hVU⟩ := p₁.isBundleMap.exists_isBundleMap_of_eq h5 p.source_eq p.target_eq
    (finite_range q) hpos hT₁ hA₄ hA₂ fun y => by
      have h6 : F'.gaugeTransform g A' y = formMap 1 ((S y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A' y) +
          F'.gaugeTransform g 0 y := PiLp.ext fun i => by
        rw [PiLp.add_apply, formMap_one_apply]
        simp [gaugeTransform_apply, hSg]
      refine (congrFun h4 y).trans (h6.trans ?_)
      rw [map_add, formMap_formMap, add_right_comm, add_assoc]
      rfl
  refine ⟨T₁, F₁, h, hW, V, d, ⟨p₁⟩, hV, fun x hx hr => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, j y = x := ⟨_, j.right_inv (p.mem_target hx)⟩
  obtain ⟨e, R, C, d, he⟩ := p.isBundleMap.exists_lift (hjs y)
  have hgy : g y = 1 := hg1 y <| by
    rintro _ ⟨i, rfl⟩ hy
    have h6 := (W'.endAt (.inr i)).map.map_target hy
    refine hx ?_
    rw [← (W'.endAt (.inr i)).map.right_inv hy]
    exact p.apply_inr_mem i _ (((((W'.endAt (.inr i)).mem_source_map _).1 h6)).trans_eq (one_mul _))
  have hSy : S y = .refl ℝ ℍ[ℝ] := LinearIsometryEquiv.ext fun q => by simp [hS, hgy]
  refine (hVU y ((he.mem_regular_iff he.lift_mem_source).1 (he.apply_lift ▸ hr))).trans
    (LinearIsometryEquiv.ext fun v => ?_)
  show p₁.turn y ((S y).symm ((p.turn y).symm (U (j y) v))) = U (j y) v
  rw [hSy, (p.eq_of_notMem hx).1, (p₁.eq_of_notMem hx).1]
  rfl

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
