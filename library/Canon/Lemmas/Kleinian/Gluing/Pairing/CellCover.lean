/-
The map of two matched bent surfaces is locally made of finitely many controlled parts.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.CellPiece

/-!
# Covering the domain by pieces

Near a point of the domain the feet are in finitely many cells and their components along finitely
many planes.  So if every foot lies in a face of a cell with planes filling up four dimensions, the
map is controlled, with the factor of comparison of the cells, on finitely many closed parts
covering a relative neighbourhood, and so are its conjugates by isometries.

## Main results

* `Kleinian.Gluing.Pairing.comparable_map`: symmetries keep the comparison of cells.
* `Kleinian.Gluing.Pairing.IsMatched.exists_finite_controlled`: the covering.
-/

open Set Filter Topology MeasureTheory
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped OnePoint

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι V : Type*}

/-- Lorentz maps which permute the vertices on both surfaces carry the comparison of a cell to
that of its image. -/
theorem comparable_map {pos pos' : V → Fin 4 → ℝ} {L : ℝ} {c : Finset V}
    (h : Comparable L (cellForm pos) (cellForm pos') (coords {c})) (τ : V ≃ V)
    {M M' : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (hM : ∀ x y, lorentz (M x) (M y) = lorentz x y)
    (hM' : ∀ x y, lorentz (M' x) (M' y) = lorentz x y) (hτ : ∀ v ∈ c, pos (τ v) = M (pos v))
    (hτ' : ∀ v ∈ c, pos' (τ v) = M' (pos' v)) :
    Comparable L (cellForm pos) (cellForm pos') (coords {c.map τ.toEmbedding}) := by
  classical
  set g : (V →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ τ.symm
  have happ : ∀ (x : V →₀ ℝ) v, g x v = x (τ v) := fun x v => by
    simp [g, Finsupp.mapDomain_equiv_apply]
  have hsupp : ∀ x ∈ coords {c.map τ.toEmbedding}, (g x).support ⊆ c :=
    fun x ⟨_, t, ht, hx⟩ v hv => by
    rw [Finsupp.mem_support_iff, happ] at hv
    have := (mem_singleton_iff.1 ht) ▸ hx (Finsupp.mem_support_iff.2 hv)
    simpa [Finset.mem_map_equiv] using this
  have hback : ∀ (q : V → Fin 4 → ℝ) (N : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)),
      (∀ v ∈ c, q (τ v) = N (q v)) → ∀ x ∈ coords {c.map τ.toEmbedding},
      point q x = N (point q (g x)) := fun q N hN x hx => by
    have e : Finsupp.lmapDomain ℝ ℝ τ (g x) = x := by
      ext v
      obtain ⟨u, rfl⟩ := τ.surjective v
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply τ.injective, happ]
    conv_lhs => rw [← e]
    rw [Finsupp.lmapDomain_apply, point, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun v hv => by
      rw [Function.comp_apply, hN v (hsupp x hx hv), map_smul]
  refine (h.comp g fun x hx => ⟨fun v => by rw [happ]; exact hx.1 _, c, rfl, hsupp x hx⟩).congr
    (fun x hx y hy => ?_) fun x hx y hy => ?_
  · rw [LinearMap.compl₁₂_apply, cellForm_apply, cellForm_apply, hback pos M hτ x hx,
      hback pos M hτ y hy, hM]
  · rw [LinearMap.compl₁₂_apply, cellForm_apply, cellForm_apply, hback pos' M' hτ' x hx,
      hback pos' M' hτ' y hy, hM']

/-- A point has a closed neighbourhood with null frontier missing finitely many others. -/
theorem exists_closed_nhds_disjoint {y : OnePoint ℂ} {B : Set (OnePoint ℂ)} (hB : B.Finite)
    (hy : y ∉ B) : ∃ D ∈ 𝓝 y, IsClosed D ∧ volume (frontier ((↑) ⁻¹' D : Set ℂ)) = 0 ∧
      Disjoint D B := by
  have hunit : ∀ w, lorentz (unitLift w) (unitLift w) = 0 ∧ unitLift w 0 = 1 := fun w => by
    refine ⟨?_, ?_⟩
    · simp [unitLift, lorentz_nullLift_self]
    · simp [unitLift, inv_mul_cancel₀ (nullLift_zero_pos w).ne']
  set X := unitLift y
  have hneg : ∀ q ∈ B, lorentz (unitLift q) X < 0 := fun q hq => by
    refine (lorentz_nonpos_of_future (hunit q).1.le (by simp [(hunit q).2]) (hunit y).1.le
      (by simp [(hunit y).2])).lt_of_ne fun h => hy ?_
    have e := eq_smul_of_lorentz_eq_zero (hunit q).1.le (by simp [(hunit q).2]) (hunit y).1.le h
    simp only [(hunit q).2, (hunit y).2, div_one, one_smul] at e
    rwa [← nullPoint_unitLift y, e, nullPoint_unitLift]
  obtain ⟨ε, hε, hεB⟩ : ∃ ε > (0 : ℝ), ∀ q ∈ B, ε < -lorentz (unitLift q) X := by
    have := hB.eventually_all.2 fun q hq =>
      (eventually_lt_nhds (neg_pos.2 (hneg q hq))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  let φ : Unit → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun _ => lorentz X + ε • LinearMap.proj 0
  have hval : ∀ w, φ () (unitLift w) = lorentz X (unitLift w) + ε := fun w => by
    simp [φ, (hunit w).2]
  have hφ : ∀ i, φ i ≠ 0 := fun i h => by
    have := hval y
    rw [show φ () = 0 from h, LinearMap.zero_apply, (hunit y).1] at this
    linarith
  obtain ⟨hc, hfr⟩ := isClosed_setOf_unitLift φ hφ
  refine ⟨_, ?_, hc, hfr, Set.disjoint_left.2 fun w hw hwB => ?_⟩
  · have hcont : Continuous fun w => φ () (unitLift w) :=
      (φ ()).continuous_of_finiteDimensional.comp continuous_unitLift
    filter_upwards [hcont.continuousAt.eventually_const_lt
      (show 0 < φ () (unitLift y) by rw [hval, (hunit y).1]; linarith)] with w hw i
    exact hw.le
  · have h1 := hw ()
    rw [hval, lorentz_comm] at h1
    linarith [hεB w hwB]

namespace IsMatched

variable {P P' : RightAngledWalls ι} {A : Set ι} {S : Set (Finset V)}
  {pos pos' : V → Fin 4 → ℝ}

/-- **The covering.** If every foot is in a face of a cell with planes filling up four dimensions
which the two surfaces reverse, then near every point of the domain a conjugate of the map by
isometries of one orientation is controlled, by the factor of comparison of the cells, on finitely
many closed parts of the translated domain covering a relative neighbourhood. -/
theorem exists_finite_controlled (h : IsMatched P P' A S pos pos') (hP : P.IsLocallyFinite)
    (hv : IsPosed P S pos) (hv' : IsPosed P' S pos') {L : ℝ}
    (hL : ∀ c ∈ S, Comparable L (cellForm pos) (cellForm pos') (coords {c}))
    (hpairs : ∀ k ∈ coords S, point pos k ∈ feetDomain P A → ∀ N : Finset ι, ↑N ⊆ A →
      (∀ i ∈ N, lorentz (P.wall i).normalVector (point pos k) = 0) →
      (N.Nonempty → lorentz (point pos k) (point pos k) < 0) →
      ∃ s T, k.support ⊆ s ∧ N ⊆ T ∧ IsPair P S pos s T ∧ IsPair P' S pos' s T ∧
        IsReversedPair P P' pos pos' s T)
    {g g₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : 0 < LinearMap.det (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) *
      LinearMap.det (lorentzMap g₁ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)))
    {F : OnePoint ℂ → OnePoint ℂ}
    (hF : ∀ w ∈ chamberDomain P A, F (Hyperbolic.sphereMap g w) =
      Hyperbolic.sphereMap g₁ (pairMap P P' A S pos pos' w))
    {x : OnePoint ℂ} (hx : x ∈ chamberDomain P A) :
    ∃ 𝒞 : Set (Set (OnePoint ℂ)), 𝒞.Finite ∧
      (∀ C ∈ 𝒞, Controlled (3 * L ^ 2) F C ∧ C ⊆ Hyperbolic.sphereMap g '' chamberDomain P A) ∧
      ⋃₀ 𝒞 ∈ 𝓝[Hyperbolic.sphereMap g '' chamberDomain P A] Hyperbolic.sphereMap g x := by
  classical
  have hX := unitLift_mem_capLifts hx
  obtain ⟨-, -, hfootc⟩ := h.left.exists_eventually_support_capWeight hP hX
  obtain ⟨U, hU, hcells⟩ := h.left.locallyFinite _ (capFoot_mem_feetDomain hX)
  set cells := {c ∈ S | (U ∩ point pos '' coords {c}).Nonempty}
  set verts := ⋃ c ∈ cells, (c : Set V)
  have hverts : verts.Finite := hcells.biUnion fun c _ => c.finite_toSet
  set planes := ⋃ v ∈ {v ∈ verts | 0 < pos v 0 ∧ lorentz (pos v) (pos v) < 0},
    {i | lorentz (P.wall i).normalVector (pos v) = 0}
  have hplanes : planes.Finite := (hverts.subset (sep_subset _ _)).biUnion fun v hv => by
    obtain ⟨W, hW, hWfin⟩ := RightAngledWalls.exists_finite_nonpos hP hv.2.2 hv.2.1
    exact hWfin.subset fun i hi => ⟨pos v, mem_of_mem_nhds hW, (le_of_eq hi)⟩
  set pairs := {p : Finset V × Finset ι | ↑p.1 ⊆ verts ∧ ↑p.2 ⊆ planes ∧
    IsPair P S pos p.1 p.2 ∧ IsPair P' S pos' p.1 p.2 ∧ IsReversedPair P P' pos pos' p.1 p.2}
  have hpairsFin : pairs.Finite :=
    (hverts.toFinset.powerset.finite_toSet.prod hplanes.toFinset.powerset.finite_toSet).subset
      fun p hp => ⟨Finset.mem_powerset.2 fun v hv => hverts.mem_toFinset.2 (hp.1 hv),
        Finset.mem_powerset.2 fun i hi => hplanes.mem_toFinset.2 (hp.2.1 hi)⟩
  set y := Hyperbolic.sphereMap g x
  set bad := (fun v => Hyperbolic.sphereMap g (nullPoint (pos v))) '' verts \
    Hyperbolic.sphereMap g '' chamberDomain P A
  obtain ⟨D, hD, hDc, hDfr, hDbad⟩ := exists_closed_nhds_disjoint (y := y)
    ((hverts.image _).subset sdiff_subset : bad.Finite) fun hy => hy.2 (mem_image_of_mem _ hx)
  have key : ∀ p ∈ pairs, ∃ C, Controlled (3 * L ^ 2) F C ∧
      C ⊆ Hyperbolic.sphereMap g '' chamberDomain P A ∧
      ∀ w ∈ chamberDomain P A, Hyperbolic.sphereMap g w ∈ D → ∀ k : V →₀ ℝ, (∀ v, 0 ≤ k v) →
        k.support ⊆ p.1 → point pos k = P.capFoot A (unitLift w) →
        Function.support (P.capWeight A (unitLift w)) ⊆ p.2 → Hyperbolic.sphereMap g w ∈ C := by
    rintro p ⟨hp1, -, hp, hp', hrev⟩
    obtain ⟨C₀, hsub, hmem, hctrl⟩ := h.exists_controlled_of_pair hv hv' hL hp hp' hrev
    have hin : ∀ w ∈ C₀, Hyperbolic.sphereMap g w ∈ D → w ∈ chamberDomain P A := by
      intro w hw hwD
      by_contra hnot
      obtain ⟨_, ⟨v, ⟨hvp, -⟩, rfl⟩, rfl⟩ := (hsub hw).resolve_left hnot
      refine disjoint_left.1 hDbad hwD ⟨mem_image_of_mem _ (hp1 hvp), fun ⟨u, hu, e⟩ => ?_⟩
      have := congrArg (Hyperbolic.sphereMap g⁻¹) e
      rw [Hyperbolic.sphereMap_inv_apply, Hyperbolic.sphereMap_inv_apply] at this
      exact hnot (this ▸ hu)
    refine ⟨Hyperbolic.sphereMap g '' C₀ ∩ D,
      hctrl g g₁ hg F D hDc hDfr fun w hw hwD => hF w (hin w hw hwD), ?_,
      fun w hw hwD k hk hks hkY hT => ⟨mem_image_of_mem _ (hmem w hw k hk hks hkY hT), hwD⟩⟩
    rintro _ ⟨⟨w, hw, rfl⟩, hwD⟩
    exact mem_image_of_mem _ (hin w hw hwD)
  choose C hC hCsub hCmem using key
  have hfinC : (range fun p : pairs => C p p.2).Finite :=
    have := hpairsFin.to_subtype
    finite_range _
  refine ⟨_, hfinC, forall_mem_range.2 fun p => ⟨hC p p.2, hCsub p p.2⟩, ?_⟩
  have hnhds : ∀ᶠ w in 𝓝[chamberDomain P A] x,
      P.capFoot A (unitLift w) ∈ U ∧ Hyperbolic.sphereMap g w ∈ D := by
    refine Filter.Eventually.and ?_ ?_
    · have hu : Tendsto unitLift (𝓝[chamberDomain P A] x) (𝓝[capLifts P A] (unitLift x)) :=
        tendsto_nhdsWithin_iff.2 ⟨continuous_unitLift.continuousWithinAt,
          eventually_mem_nhdsWithin.mono fun w hw => unitLift_mem_capLifts hw⟩
      exact hu.eventually (hfootc.eventually_mem hU)
    · exact ((continuous_sphereMap g).continuousAt.eventually_mem hD).filter_mono nhdsWithin_le_nhds
  have hback : Tendsto (Hyperbolic.sphereMap g⁻¹) (𝓝[Hyperbolic.sphereMap g '' chamberDomain P A] y)
      (𝓝[chamberDomain P A] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono ?_⟩
    · have := (continuous_sphereMap g⁻¹).continuousWithinAt
        (s := Hyperbolic.sphereMap g '' chamberDomain P A) (x := y)
      rwa [ContinuousWithinAt, Hyperbolic.sphereMap_inv_apply] at this
    · rintro _ ⟨w, hw, rfl⟩
      rwa [Hyperbolic.sphereMap_inv_apply]
  filter_upwards [hback.eventually hnhds, eventually_mem_nhdsWithin] with z hz hzdom
  obtain ⟨w, hw, rfl⟩ := hzdom
  rw [Hyperbolic.sphereMap_inv_apply] at hz
  have hwX := unitLift_mem_capLifts hw
  obtain ⟨hn, h0⟩ := hwX.1
  obtain ⟨k, hkS, hkY⟩ := h.left.cover (capFoot_mem_feetDomain hwX)
  set N := (RightAngledWalls.finite_support_capWeight (P := P) A hn h0).toFinset
  have hN : ∀ i ∈ N, P.capWeight A (unitLift w) i ≠ 0 := fun i hi => (Finite.mem_toFinset _).1 hi
  obtain ⟨s, T, hks, hNT, hp, hp', hrev⟩ := hpairs k hkS (hkY ▸ capFoot_mem_feetDomain hwX) N
    (fun i hi => (RightAngledWalls.capWeight_ne_zero (hN i hi)).1)
    (fun i hi => by rw [hkY]; exact RightAngledWalls.lorentz_capFoot_eq_zero hn h0 (hN i hi))
    fun ⟨i, hi⟩ => by rw [hkY]; exact RightAngledWalls.lorentz_capFoot_self_neg hn h0 (hN i hi)
  obtain ⟨c, hc, hsc⟩ := hp.exists_cell
  have hcell : c ∈ cells :=
    ⟨hc, _, hz.1, k, ⟨hkS.1, c, rfl, hks.trans hsc⟩, hkY⟩
  have hsv : (s : Set V) ⊆ verts := fun v hvs => mem_biUnion hcell (hsc hvs)
  have hTp : (T : Set ι) ⊆ planes := fun i hi => by
    obtain ⟨v, hvs, hvv⟩ := hp.timelike
    exact mem_biUnion (show v ∈ {v ∈ verts | 0 < pos v 0 ∧ lorentz (pos v) (pos v) < 0} from
      ⟨hsv hvs, (hv.future c hc v (hsc hvs)).1, hvv⟩) (hp.zero v hvs i hi)
  refine mem_sUnion.2 ⟨_, mem_range_self ⟨(s, T), hsv, hTp, hp, hp', hrev⟩, ?_⟩
  exact hCmem _ _ w hw hz.2 k hkS.1 hks hkY fun i hi => hNT ((Finite.mem_toFinset _).2 hi)

end IsMatched

end Kleinian.Gluing.Pairing
