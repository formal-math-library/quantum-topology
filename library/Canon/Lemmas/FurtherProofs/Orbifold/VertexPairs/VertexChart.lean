/-
Charts near the vertices of a three-orbifold in which unit sections extend.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Order
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.UnitExtension
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.VertexSigns

/-!
# Charts near a vertex

Near a vertex of a three-orbifold, where the local group has order four, there is a chart in which
the points over the same point differ by even sign changes, and a frame of a twisted bundle of
quaternion algebras in which the moves are constant.  So sections of norm one over a collar round
the vertex extend over the vertex, after a change near the inner end of the collar.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsVertexChart F φ R`: such charts.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isVertexChart`: they exist.
-/

open scoped Manifold ContDiff Topology Quaternion
open Filter Metric Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}

/-- In the chart `φ` on the ball of radius `R` the points over the same point differ by even sign
changes, and sections of norm one extend from collars to the ball. -/
structure IsVertexChart (F : QuaternionBundle T)
    (φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (EuclideanSpace ℝ (Fin 3)) (Cover I X)
      ∞) (R : ℝ) : Prop where
  pos : 0 < R
  source_eq : φ.source = ball 0 R
  proj_eq_iff {v w : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ ball 0 R) (hw : w ∈ ball 0 R) :
    proj (φ v) = (proj (φ w) : X) ↔ ∃ σ : Fin 3 → ℤˣ, ∏ k, σ k = 1 ∧
      ∀ k, w k = ((σ k : ℤ) : ℝ) * v k
  exists_extension {a r r' : ℝ} (ha : 0 ≤ a) (har : a < r) (hr : r < r') (hr' : r' ≤ R)
    {f : X → ℍ[ℝ]} (hf : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r', a < ‖z‖ →
      F.IsSmoothAt f (proj (φ z)) ∧ ‖f (proj (φ z))‖ = 1) :
    ∃ g : X → ℍ[ℝ], (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r',
      F.IsSmoothAt g (proj (φ z)) ∧ ‖g (proj (φ z))‖ = 1) ∧
        ∀ x ∉ (fun z => (proj (φ z) : X)) '' ball 0 r, g x = f x

variable [I.Boundaryless]

/-- The number of moves which keep a vertex. -/
private theorem card_eq_four {y : Cover I X} {W : Set (Cover I X)} {s : Finset (Move I X)}
    (hW : IsUniformized W s) (hy : y ∈ W) (hs : ∀ m ∈ s, move m y = y) (h4 : HasOrderAt I 4 y)
    (h2 : ¬ IsDoubleAt I y) : s.card = 4 := by
  obtain ⟨V, hV, hVW, h1⟩ := h4 W (hW.isOpen.mem_nhds hy)
  have h3 : ∀ᶠ u in 𝓝 y, ∀ m ∈ s, move m u ∈ V := (Finset.eventually_all s).2 fun m hm =>
    (hW.tendsto_move hy hs hm).eventually_mem hV
  obtain ⟨u, hu, hr⟩ := dense_regular.inter_nhds_nonempty (inter_mem h3 hV)
  have h5 : V ∩ proj ⁻¹' {proj u} = W ∩ proj ⁻¹' {proj u} := by
    refine subset_antisymm (inter_subset_inter_left _ hVW) fun z hz => ⟨?_, hz.2⟩
    obtain ⟨m, hm, rfl⟩ := hW.surjOn (hVW hr.2) hz
    exact hr.1 m hm
  have h6 := h1 u hr.2 hu
  rw [h5, ncard, hW.encard_eq (hVW hr.2) hu, ENat.toNat_natCast] at h6
  have h7 : 2 < s.card := by
    by_contra! h7
    refine h2 ⟨W, hW.isOpen.mem_nhds hy, fun u hu => ?_⟩
    refine ((encard_le_encard (hW.surjOn hu)).trans (encard_image_le _ _)).trans ?_
    rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast h7
  have h8 := Nat.le_of_dvd (by norm_num) h6
  interval_cases s.card <;> omega

/-- **Charts near a vertex.** -/
theorem exists_isVertexChart (F : QuaternionBundle T) {x : X}
    (h4 : HasOrderAt I 4 (lift x : Cover I X)) (h2 : ¬ IsDoubleAt I (lift x : Cover I X))
    (hd : ∀ᶠ y in 𝓝[≠] x, IsDoubleAt I (lift y : Cover I X))
    (ht : ∀ᶠ y in 𝓝[≠] x, y ∈ singularSet I X → F.IsTwistedAt y) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ φ R, F.IsVertexChart φ R ∧ proj (φ 0) = x ∧ ∀ z ∈ ball 0 R, proj (φ z) ∈ V := by
  classical
  have hk := T.cover.mem_source_index (lift x : Cover I X)
  set k := T.cover.index (lift x : Cover I X)
  have hU : {u : Cover I X | proj u ∈ V ∧ (proj u ≠ x → IsDoubleAt I u ∧
      (proj u ∈ singularSet I X → F.IsTwistedAt (proj u)))} ∈ 𝓝 (lift x : Cover I X) := by
    have h1 := (eventually_nhdsWithin_iff.1 (hd.and ht)).and (eventually_mem_set.2 hV)
    rw [← proj_lift (I := I) x] at h1
    filter_upwards [continuous_proj.continuousAt.eventually h1] with u hu
    rw [proj_lift] at hu
    exact ⟨hu.2, fun h => ⟨hasOrderAt_two_iff.1 ((hasOrderAt_two_iff.2 (hu.1 h).1).of_proj_eq
      (proj_lift _)), (hu.1 h).2⟩⟩
  obtain ⟨p, r, R, s, L, hp, hp0, hpU⟩ := T.exists_isLinearChart hk hU one_pos
  have hR := mem_ball_self (x := (0 : EuclideanSpace ℝ (Fin 3))) hp.pos
  have hx0 : proj (p 0 : Cover I X) = x := by rw [hp0, proj_lift]
  have hz {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ ball 0 R) (h0 : z ≠ 0) :
      proj (p z : Cover I X) ≠ x := fun h => by
    obtain ⟨m, hm, h1 : move m (p 0 : Cover I X) = p z⟩ :=
      hp.isUniformized.surjOn ⟨0, hR, rfl⟩ ⟨⟨z, hz, rfl⟩, h.trans hx0.symm⟩
    rw [← hp.apply_isometry hm hR, map_zero] at h1
    exact h0 (hp.eq_of_val_eq hz hR h1.symm)
  obtain ⟨G, C, hG⟩ := hp.exists_isLinearFrame F
  obtain ⟨b, e, he, hre, hσ, hσ'⟩ := hG.exists_signs hp
    (fun z h h0 => ((hpU ⟨z, h, rfl⟩).2 (hz h h0)).1)
    (fun z h h0 => ((hpU ⟨z, h, rfl⟩).2 (hz h h0)).2)
    (card_eq_four hp.isUniformized ⟨0, hR, hp0⟩ (fun m hm => by
      rw [← hp0, ← hp.apply_isometry hm hR, map_zero]) h4 h2)
  let c := b.repr
  have hc {z : EuclideanSpace ℝ (Fin 3)} : c.symm z ∈ ball 0 R ↔ z ∈ ball 0 R := by simp
  let r' (w : Cover I X) : EuclideanSpace ℝ (Fin 3) :=
    if hw : w ∈ T.cover.source k then r ⟨w, hw⟩ else 0
  have hr' (w : T.cover.piece k) : r' w = r w := dif_pos w.2
  let φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (EuclideanSpace ℝ (Fin 3))
      (Cover I X) ∞ :=
    { toFun z := p (c.symm z)
      invFun u := c (r' u)
      source := ball 0 R
      target := (fun z => (p z : Cover I X)) '' ball 0 R
      map_source' z hz := ⟨_, hc.2 hz, rfl⟩
      map_target' := by
        rintro _ ⟨z, hz, rfl⟩
        rw [hr', hp.left_inv z hz]
        simpa using hz
      left_inv' z hz := by
        rw [hr', hp.left_inv _ (hc.2 hz), c.apply_symm_apply]
      right_inv' := by
        rintro _ ⟨z, hz, rfl⟩
        rw [hr', hp.left_inv z hz, c.symm_apply_apply]
      open_source := isOpen_ball
      open_target := hp.isUniformized.isOpen
      contMDiffOn_toFun z hz := ((hp.contMDiffAt_val (hc.2 hz)).comp z
        c.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
      contMDiffOn_invFun := by
        rintro _ ⟨z, hz, rfl⟩
        refine (c.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp _
          ((hp.contMDiffAt_iff le_rfl hz).2 (contDiffAt_id.congr_of_eventuallyEq ?_)))
            |>.contMDiffWithinAt
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy
        rw [hr', hp.left_inv y hy, id] }
  have hφ (z : EuclideanSpace ℝ (Fin 3)) : φ z = p (c.symm z) := rfl
  -- the moves in the coordinates
  have hL {m : Move I X} {σ : Fin 3 → ℤˣ} (h1 : ∀ i, L m (b i) = ((σ i : ℤ) : ℝ) • b i)
      (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : c (L m z) i = ((σ i : ℤ) : ℝ) * c z i := by
    have h2 := (L m).inner_map_map (b i) z
    rw [h1, inner_smul_left, ← b.repr_apply_apply, ← b.repr_apply_apply] at h2
    rw [← h2, ← mul_assoc]
    rcases Int.units_eq_one_or (σ i) with h3 | h3 <;> simp [h3, c]
  refine ⟨φ, R, ⟨hp.pos, rfl, fun {v w} hv hw => ?_, fun {a r r'} ha har hr hr' f hf => ?_⟩, ?_,
    fun z hz => ?_⟩
  · rw [hφ, hφ]
    constructor
    · intro h
      obtain ⟨m, hm, h1 : move m (p (c.symm v) : Cover I X) = p (c.symm w)⟩ :=
        hp.isUniformized.surjOn ⟨_, hc.2 hv, rfl⟩ ⟨⟨_, hc.2 hw, rfl⟩, h.symm⟩
      obtain ⟨σ, hσ1, h2⟩ := hσ m hm
      rw [← hp.apply_isometry hm (hc.2 hv)] at h1
      refine ⟨σ, hσ1, fun i => ?_⟩
      rw [← c.apply_symm_apply w, ← hp.eq_of_val_eq (by simpa using hv) (hc.2 hw) h1,
        hL fun i => (h2 i).1, c.apply_symm_apply]
    · rintro ⟨σ, hσ1, h1⟩
      obtain ⟨m, hm, h2⟩ := hσ' σ hσ1
      have h3 : c.symm w = L m (c.symm v) := c.injective (by
        ext i
        rw [hL h2, c.apply_symm_apply, c.apply_symm_apply, h1])
      rw [h3, hp.proj_isometry hm (hc.2 hv)]
  · have hb {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ ball 0 r') : z ∈ ball 0 R :=
      ball_subset_ball hr' hz
    have hc' {z : EuclideanSpace ℝ (Fin 3)} : c.symm z ∈ ball 0 r' ↔ z ∈ ball 0 r' := by simp
    replace hf {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ ball 0 r') (haz : a < ‖z‖) :=
      hf (c z) (by simpa using hz) (by rwa [c.norm_map])
    simp only [hφ, c.symm_apply_apply] at hf
    obtain ⟨w, hw, hw', hwC⟩ := exists_unit_extension b.toBasis he hre ha har hr
      (v := fun z => G z (f (proj (p z : Cover I X)))) fun z hz haz =>
        ⟨(hG.isSmoothAt_iff (hb hz)).1 (hf hz haz).1, by rw [(G z).norm_map, (hf hz haz).2]⟩
    have hwL {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ ball 0 r') (m : Move I X) (hm : m ∈ s) :
        w (L m z) = C m (w z) := by
      have h1 : C m 1 = 1 := (mul_eq_left₀ (show C m 1 ≠ 0 by simp)).1 (by
        rw [← hG.map_mul_const hp hm, mul_one])
      obtain ⟨σ, -, h2⟩ := hσ m hm
      refine hwC (L m) (AlgHom.ofLinearMap (C m).toLinearEquiv.toLinearMap h1
        (hG.map_mul_const hp hm)) (fun i z => ?_) (fun z hz haz => ?_) z hz
      · have h3 (z : EuclideanSpace ℝ (Fin 3)) : b.toBasis.coord i z = c z i := by simp [c]
        rw [h3, h3, hL fun i => (h2 i).1, mul_comm, mul_smul, ← (h2 i).2]
        rfl
      · rw [hp.proj_isometry hm (hb hz)]
        exact hG.apply_section (hb hz) hp ((hG.isDiffAt_iff (hb hz)).2
          (((hG.isSmoothAt_iff (hb hz)).1 (hf hz haz).1).of_le (by simp))) hm
    obtain ⟨g₀, hg₀, -⟩ := hG.exists_section w f
    set B := (fun z => proj (p z : Cover I X)) '' ball 0 r'
    let g := B.piecewise g₀ f
    have hg {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ ball 0 r') :
        G z (g (proj (p z : Cover I X))) = w z := by
      rw [show g (proj (p z : Cover I X)) = _ from B.piecewise_eq_of_mem _ _ ⟨z, hz, rfl⟩]
      exact hg₀ z (hb hz) (hwL hz)
    refine ⟨g, fun z hz => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · rw [hφ, hG.isSmoothAt_iff (hb (hc'.2 hz))]
      refine (hw _ (hc'.2 hz)).1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (hc'.2 hz)] with y hy using hg hy
    · rw [hφ, ← (G (c.symm z)).norm_map, hg (hc'.2 hz), (hw _ (hc'.2 hz)).2]
    · by_cases h1 : x ∈ B
      · obtain ⟨z, hz, rfl⟩ := h1
        refine (G z).injective ((hg hz).trans (hw' z (not_lt.1 fun h1 => hx ⟨c z, ?_, ?_⟩)))
        · simpa using h1
        · simp only [hφ, c.symm_apply_apply]
      · exact B.piecewise_eq_of_notMem _ _ h1
  · rw [hφ, map_zero, hx0]
  · exact (hpU ⟨_, hc.2 hz, rfl⟩).1

end FurtherProofs.Orbifold.QuaternionBundle
