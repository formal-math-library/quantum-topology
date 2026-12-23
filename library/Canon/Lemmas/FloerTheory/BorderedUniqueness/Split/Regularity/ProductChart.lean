/-
The product of chart families along the two factors of a triangle in a block.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleProduct
import Canon.Lemmas.FloerAnalysis.GLUA.FibreInverse
import Canon.Lemmas.FloerAnalysis.TRI.TriangleAtlas
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart

/-!
# Products of chart families

Chart families of one radius along the factors of a triangle in a block, with values in the block
and off the further points of the tori on the edges, glue to a chart family for the tori of the
block.

## Main definitions

* `FloerTheory.BorderedUniqueness.pairHomeo`: gluing on the block as an open piece.
* `FloerTheory.BorderedUniqueness.pairChart`: the glued family.

## Main results

* `FloerTheory.BorderedUniqueness.exists_pairChart`: it is a chart family.
-/

open Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {d m : ℕ}

/-- The first coordinates of a vector of the block. -/
def leftVec (w : Fin (d + m) → ℂ) : Fin d → ℂ := fun k => w (Fin.castAdd m k)

/-- The last coordinates of a vector of the block. -/
def rightVec (w : Fin (d + m) → ℂ) : Fin m → ℂ := fun k => w (Fin.natAdd d k)

/-- A vector is real exactly when its parts are. -/
theorem mem_realVectors_iff_parts {w : Fin (d + m) → ℂ} :
    w ∈ realVectors (d + m) ↔ leftVec w ∈ realVectors d ∧ rightVec w ∈ realVectors m := by
  simp only [realVectors, mem_ofPred_eq, leftVec, rightVec]
  exact ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h k => Fin.addCases h.1 h.2 k⟩

/-- The parts of a vector of a ball lie in the balls. -/
theorem parts_mem_ball {w : Fin (d + m) → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : w ∈ ball 0 ρ) :
    leftVec w ∈ ball 0 ρ ∧ rightVec w ∈ ball 0 ρ := by
  rw [mem_ball_zero_iff] at h ⊢
  rw [mem_ball_zero_iff]
  exact ⟨(pi_norm_lt_iff hρ).2 fun k => (norm_le_pi_norm w _).trans_lt h,
    (pi_norm_lt_iff hρ).2 fun k => (norm_le_pi_norm w _).trans_lt h⟩

/-- The parts of a vector are smooth in it. -/
theorem contDiff_parts :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × (Fin (d + m) → ℂ) => (q.1, leftVec q.2)) ∧
      ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin (d + m) → ℂ) => (q.1, rightVec q.2) :=
  ⟨contDiff_fst.prodMk (contDiff_pi.2 fun _ => (contDiff_apply ℝ ℂ _).comp contDiff_snd),
    contDiff_fst.prodMk (contDiff_pi.2 fun _ => (contDiff_apply ℝ ℂ _).comp contDiff_snd)⟩

/-- The glued family. -/
def pairChart (e : OpenPartialHomeomorph S S')
    (ΦR : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (ΦL : (ℝ × ℝ) × (Fin m → ℂ) → SymmetricProductSpace S' m)
    (q : (ℝ × ℝ) × (Fin (d + m) → ℂ)) : SymmetricProductSpace S' (d + m) :=
  gluePair e (ΦR (q.1, leftVec q.2), ΦL (q.1, rightVec q.2))

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] {e : OpenPartialHomeomorph S S'} {U : Set S'}

section

variable (e) (hU : IsOpen U) (hd : Disjoint e.target U)

/-- Gluing on the block as an open piece. -/
def pairHomeo : OpenPartialHomeomorph (SymmetricProductSpace S d × SymmetricProductSpace S' m)
    (SymmetricProductSpace S' (d + m)) :=
  ((Stab.mapPoints d e).prod (OpenPartialHomeomorph.refl _)).trans
    (Stab.blockChart e.open_target hU hd)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S'] in
/-- The values and the domain of the piece. -/
theorem mem_pairHomeo_source {q : SymmetricProductSpace S d × SymmetricProductSpace S' m} :
    (q ∈ (pairHomeo e hU hd).source ↔ q ∈ blockPairs e U) ∧
      pairHomeo e hU hd q = gluePair e q := by
  refine ⟨⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, mem_univ _⟩, ?_⟩⟩, rfl⟩
  exact ⟨fun x hx => (Stab.mapPoints d e).map_source h.1 x hx, h.2⟩

variable (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)

include he hes in
/-- The inverse of the piece is smooth. -/
theorem contMDiffOn_pairHomeo_symm :
    ContMDiffOn 𝓘(ℝ, Fin (d + m) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) ∞
      (pairHomeo (d := d) (m := m) e hU hd).symm (pairHomeo e hU hd).target := by
  intro z hz
  obtain ⟨hzt, hzm⟩ := hz
  have hsym := ((Stab.contMDiffOn_blockChart_symm_real (a := d) (b := m) e.open_target hU
    hd).contMDiffAt ((Stab.blockChart e.open_target hU hd).open_target.mem_nhds hzt))
  have hm := (Stab.contMDiffOn_mapPoints_symm_real (d := d) he hes).contMDiffAt
    ((Stab.mapPoints d e).open_target.mem_nhds hzm.1)
  exact ((hm.comp z (contMDiffAt_fst.comp z hsym)).prodMk
    (contMDiffAt_snd.comp z hsym)).contMDiffWithinAt

end

variable (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
  (hU : IsOpen U) (hd : Disjoint e.target U)
  {a b c : Fin d → Set S} {α β γ : Fin m → Set S'} {A B C : Fin (d + m) → Set S'}
  {ZA ZB ZC : Set (SymmetricProductSpace S' m)}
  {xR yR vR : SymmetricProductSpace S d} {xL yL vL : SymmetricProductSpace S' m}
  {ΦR : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {ΨR : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {VR : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {WR : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {RR : ℝ}
  {ΦL : (ℝ × ℝ) × (Fin m → ℂ) → SymmetricProductSpace S' m}
  {ΨL : (ℝ × ℝ) × SymmetricProductSpace S' m → Fin m → ℂ} {VL : Set ((ℝ × ℝ) × (Fin m → ℂ))}
  {WL : Set ((ℝ × ℝ) × SymmetricProductSpace S' m)} {RL ρ : ℝ}

include he hes hU hd in
/-- **The product chart family**, with the sections that the factors have. -/
theorem exists_pairChart
    (hR : IsTriangleChart (torus a) (torus b) (torus c) xR yR vR ΦR ΨR VR WR ρ RR)
    (hL : IsTriangleChart (torus α) (torus β) (torus γ) xL yL vL ΦL ΨL VL WL ρ RL)
    (hRe : ∀ q ∈ VR, ∀ x ∈ points (ΦR q), x ∈ e.source)
    (hLU : ∀ q ∈ VL, ∀ x ∈ points (ΦL q), x ∈ U)
    (hA : IsTorusBlock e U a α A ZA) (hB : IsTorusBlock e U b β B ZB)
    (hC : IsTorusBlock e U c γ C ZC)
    (hZ : ∀ w ∈ ball (0 : Fin m → ℂ) ρ, (∀ q ∈ openEdge 0, ΦL (q, w) ∉ ZA) ∧
      (∀ q ∈ openEdge 1, ΦL (q, w) ∉ ZB) ∧ ∀ q ∈ openEdge 2, ΦL (q, w) ∉ ZC) :
    ∃ Ψ V W R, IsTriangleChart (torus A) (torus B) (torus C) (gluePair e (xR, xL))
        (gluePair e (yR, yL)) (gluePair e (vR, vL)) (pairChart e ΦR ΦL) Ψ V W ρ R ∧
      ∀ q ∈ triangleStrip, ∀ zR zL, (q, zR) ∈ WR → (q, zL) ∈ WL →
        (q, gluePair e (zR, zL)) ∈ W ∧
          Ψ (q, gluePair e (zR, zL)) = Fin.append (ΨR (q, zR)) (ΨL (q, zL)) := by
  set P := pairHomeo (d := d) (m := m) e hU hd with hP
  have hρ := hR.radius_pos
  obtain ⟨hpR, hpL⟩ := contDiff_parts (d := d) (m := m)
  set V : Set ((ℝ × ℝ) × (Fin (d + m) → ℂ)) :=
    {q | (q.1, leftVec q.2) ∈ VR ∧ (q.1, rightVec q.2) ∈ VL}
  have hVo : IsOpen V := (hR.isOpen_source.preimage hpR.continuous).inter
    (hL.isOpen_source.preimage hpL.continuous)
  have hblock : ∀ q ∈ V, (ΦR (q.1, leftVec q.2), ΦL (q.1, rightVec q.2)) ∈ blockPairs e U :=
    fun q hq => ⟨hRe _ hq.1, hLU _ hq.2⟩
  have hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin (d + m) → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ) ∞
      (pairChart e ΦR ΦL) V := fun q hq => by
    have h1 := (hR.contMDiffOn.contMDiffAt (hR.isOpen_source.mem_nhds hq.1)).comp q
      hpR.contMDiff.contMDiffAt
    have h2 := (hL.contMDiffOn.contMDiffAt (hL.isOpen_source.mem_nhds hq.2)).comp q
      hpL.contMDiff.contMDiffAt
    exact ((contMDiffAt_gluePair he hes hU hd (hblock q hq)).comp q
      (h1.prodMk h2)).contMDiffWithinAt
  set W : Set ((ℝ × ℝ) × SymmetricProductSpace S' (d + m)) :=
    {q | q.2 ∈ P.target ∧ ((q.1, (P.symm q.2).1) ∈ WR ∧ (q.1, (P.symm q.2).2) ∈ WL)}
  have hWo : IsOpen W := by
    have hc : ContinuousOn (fun q : (ℝ × ℝ) × SymmetricProductSpace S' (d + m) =>
        (q.1, P.symm q.2)) (Prod.snd ⁻¹' P.target) :=
      continuous_fst.continuousOn.prodMk
        (P.continuousOn_symm.comp continuous_snd.continuousOn fun q hq => hq)
    exact hc.isOpen_inter_preimage (P.open_target.preimage continuous_snd)
      ((hR.isOpen_target.preimage
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
        (hL.isOpen_target.preimage
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  set Ψ : (ℝ × ℝ) × SymmetricProductSpace S' (d + m) → Fin (d + m) → ℂ := fun q =>
    Fin.append (ΨR (q.1, (P.symm q.2).1)) (ΨL (q.1, (P.symm q.2).2))
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin (d + m) → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ) ∞
      Ψ W := fun q hq => by
    have hfst : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin (d + m) → ℂ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (Prod.fst : (ℝ × ℝ) × SymmetricProductSpace S' (d + m) → ℝ × ℝ) q := contMDiffAt_fst
    have hs := ((contMDiffOn_pairHomeo_symm e hU hd he hes).contMDiffAt
      (P.open_target.mem_nhds hq.1)).comp q (contMDiffAt_snd (I := 𝓘(ℝ, ℝ × ℝ))
        (M := ℝ × ℝ) (p := q))
    have h1 := (hR.contMDiffOn_inverse.contMDiffAt (hR.isOpen_target.mem_nhds hq.2.1)).comp q
      (hfst.prodMk (contMDiffAt_fst.comp q hs))
    have h2 := (hL.contMDiffOn_inverse.contMDiffAt (hL.isOpen_target.mem_nhds hq.2.2)).comp q
      (hfst.prodMk (contMDiffAt_snd.comp q hs))
    refine (contMDiffAt_pi_space.2 fun k => Fin.addCases (fun i => ?_) (fun i => ?_) k
      ).contMDiffWithinAt
    · simpa only [Ψ, Fin.append_left, Function.comp_def, hP] using contMDiffAt_pi_space.1 h1 i
    · simpa only [Ψ, Fin.append_right, Function.comp_def, hP] using contMDiffAt_pi_space.1 h2 i
  have hPsymm : ∀ z ∈ blockPairs e U, gluePair e z ∈ P.target ∧ P.symm (gluePair e z) = z :=
    fun z hz => by
      have hs := (mem_pairHomeo_source e hU hd).1.2 hz
      rw [← (mem_pairHomeo_source e hU hd (q := z)).2]
      exact ⟨P.map_source hs, P.left_inv hs⟩
  have happ : ∀ w : Fin (d + m) → ℂ, Fin.append (leftVec w) (rightVec w) = w := fun w =>
    Fin.append_castAdd_natAdd
  have hleft : ∀ q ∈ V, (q.1, pairChart e ΦR ΦL q) ∈ W ∧ Ψ (q.1, pairChart e ΦR ΦL q) = q.2 :=
    fun q hq => by
      obtain ⟨h1, h2⟩ := hPsymm _ (hblock q hq)
      obtain ⟨l1, l2⟩ := hR.left_inv _ hq.1
      obtain ⟨r1, r2⟩ := hL.left_inv _ hq.2
      exact ⟨⟨h1, by rw [show P.symm (pairChart e ΦR ΦL q) = _ from h2]; exact ⟨l1, r1⟩⟩, by
        simp only [Ψ, show P.symm (pairChart e ΦR ΦL q) = _ from h2]
        rw [l2, r2]
        exact happ q.2⟩
  have hzero : leftVec (0 : Fin (d + m) → ℂ) = 0 ∧ rightVec (0 : Fin (d + m) → ℂ) = 0 :=
    ⟨rfl, rfl⟩
  have hedge : ∀ {T : Fin (d + m) → Set S'} {t : Fin d → Set S} {τ : Fin m → Set S'} {Z}
      (_ : IsTorusBlock e U t τ T Z) {q : ℝ × ℝ} {w : Fin (d + m) → ℂ},
      (q, w) ∈ V → ΦL (q, rightVec w) ∉ Z →
      (ΦR (q, leftVec w) ∈ torus t ↔ leftVec w ∈ realVectors d) →
      (ΦL (q, rightVec w) ∈ torus τ ↔ rightVec w ∈ realVectors m) →
      (pairChart e ΦR ΦL (q, w) ∈ torus T ↔ w ∈ realVectors (d + m)) := by
    intro T t τ Z hT q w hq hZq h1 h2
    rw [mem_realVectors_iff_parts, ← h1, ← h2]
    exact hT.gluePair_mem_iff (hblock _ hq) hZq
  refine ⟨Ψ, V, W, max RR RL,
    { radius_pos := hρ
      time_nonneg := hR.time_nonneg.trans (le_max_left _ _)
      isOpen_source := hVo
      isOpen_target := hWo
      subset_source := fun q hq => ⟨hR.subset_source ⟨hq.1, (parts_mem_ball hρ hq.2).1⟩,
        hL.subset_source ⟨hq.1, (parts_mem_ball hρ hq.2).2⟩⟩
      contMDiffOn := hΦ
      isInvertible := fun q hq => ?_
      contMDiffOn_inverse := hΨ
      left_inv := hleft
      right_inv := fun q hq => ?_
      static_pos := fun q t hq h1 h2 => ?_
      static_neg := fun q t hq h1 h2 => ?_
      static_corner := fun q p hq h0 h0' h1 h2 h3 => ?_
      zero_pos := fun p hp h1 => ?_
      zero_neg := fun p hp h1 => ?_
      zero_corner := fun p hp h1 => ?_
      edge_one := fun t w hw => ?_
      edge_lower := fun t ht w hw => ?_
      edge_upper := fun t ht w hw => ?_ }, fun q hq zR zL hzR hzL => ?_⟩
  · refine GLUA.isInvertible_fibreDeriv hWo hΨ
      ((hΦ.contMDiffAt (hVo.mem_nhds hq)).mdifferentiableAt (by simp)) (hleft q hq).1 ?_
    filter_upwards [(Continuous.prodMk_right q.1).continuousAt.preimage_mem_nhds
      (hVo.mem_nhds hq)] with w hw
    exact (hleft _ hw).2
  · obtain ⟨ht, h1, h2⟩ := hq
    obtain ⟨l1, l2⟩ := hR.right_inv _ h1
    obtain ⟨r1, r2⟩ := hL.right_inv _ h2
    have hl : leftVec (Ψ q) = ΨR (q.1, (P.symm q.2).1) := funext fun k => Fin.append_left _ _ k
    have hr : rightVec (Ψ q) = ΨL (q.1, (P.symm q.2).2) := funext fun k => Fin.append_right _ _ k
    refine ⟨⟨by rw [hl]; exact l1, by rw [hr]; exact r1⟩, ?_⟩
    simp only [pairChart, hl, hr, l2, r2]
    rw [← (mem_pairHomeo_source e hU hd).2]
    exact P.right_inv ht
  · obtain ⟨l1, l2⟩ := hR.static_pos _ t hq.1 ((le_max_left _ _).trans_lt h1)
      ((le_max_left _ _).trans_lt h2)
    obtain ⟨r1, r2⟩ := hL.static_pos _ t hq.2 ((le_max_right _ _).trans_lt h1)
      ((le_max_right _ _).trans_lt h2)
    exact ⟨⟨l1, r1⟩, by simp only [pairChart]; rw [l2, r2]⟩
  · obtain ⟨l1, l2⟩ := hR.static_neg _ t hq.1 (h1.trans_le (neg_le_neg (le_max_left _ _)))
      (h2.trans_le (neg_le_neg (le_max_left _ _)))
    obtain ⟨r1, r2⟩ := hL.static_neg _ t hq.2 (h1.trans_le (neg_le_neg (le_max_right _ _)))
      (h2.trans_le (neg_le_neg (le_max_right _ _)))
    exact ⟨⟨l1, r1⟩, by simp only [pairChart]; rw [l2, r2]⟩
  · obtain ⟨l1, l2⟩ := hR.static_corner _ p hq.1 h0 h0'
      (h1.trans_le (neg_le_neg (le_max_left _ _))) (h2.trans_le (neg_le_neg (le_max_left _ _))) h3
    obtain ⟨r1, r2⟩ := hL.static_corner _ p hq.2 h0 h0'
      (h1.trans_le (neg_le_neg (le_max_right _ _))) (h2.trans_le (neg_le_neg (le_max_right _ _))) h3
    exact ⟨⟨l1, r1⟩, by simp only [pairChart]; rw [l2, r2]⟩
  · simp only [pairChart, hzero.1, hzero.2]
    rw [hR.zero_pos p hp.1 ((le_max_left _ _).trans_lt h1),
      hL.zero_pos p hp.2 ((le_max_right _ _).trans_lt h1)]
  · simp only [pairChart, hzero.1, hzero.2]
    rw [hR.zero_neg p hp.1 (h1.trans_le (neg_le_neg (le_max_left _ _))),
      hL.zero_neg p hp.2 (h1.trans_le (neg_le_neg (le_max_right _ _)))]
  · simp only [pairChart, hzero.1, hzero.2]
    rw [hR.zero_corner p hp (h1.trans_le (neg_le_neg (le_max_left _ _))),
      hL.zero_corner p hp (h1.trans_le (neg_le_neg (le_max_right _ _)))]
  · obtain ⟨hl, hr⟩ := parts_mem_ball hρ hw
    have hp : ((1, t) : ℝ × ℝ) ∈ openEdge 0 := by simp [openEdge]
    have hs := (openEdge_subset 0 hp).2
    exact hedge hA ⟨hR.subset_source ⟨hs, hl⟩, hL.subset_source ⟨hs, hr⟩⟩ ((hZ _ hr).1 _ hp)
      (hR.edge_one t _ hl) (hL.edge_one t _ hr)
  · obtain ⟨hl, hr⟩ := parts_mem_ball hρ hw
    have hp : ((0, t) : ℝ × ℝ) ∈ openEdge 1 := by simp [openEdge, ht]
    have hs := (openEdge_subset 1 hp).2
    exact hedge hB ⟨hR.subset_source ⟨hs, hl⟩, hL.subset_source ⟨hs, hr⟩⟩ ((hZ _ hr).2.1 _ hp)
      (hR.edge_lower t ht _ hl) (hL.edge_lower t ht _ hr)
  · obtain ⟨hl, hr⟩ := parts_mem_ball hρ hw
    have hp : ((0, t) : ℝ × ℝ) ∈ openEdge 2 := by simp [openEdge, ht]
    have hs := (openEdge_subset 2 hp).2
    exact hedge hC ⟨hR.subset_source ⟨hs, hl⟩, hL.subset_source ⟨hs, hr⟩⟩ ((hZ _ hr).2.2 _ hp)
      (hR.edge_upper t ht _ hl) (hL.edge_upper t ht _ hr)
  · obtain ⟨l1, l2⟩ := hR.right_inv _ hzR
    obtain ⟨r1, r2⟩ := hL.right_inv _ hzL
    have hz : (zR, zL) ∈ blockPairs e U :=
      ⟨fun x hx => hRe _ l1 x (by rw [l2]; exact hx),
        fun x hx => hLU _ r1 x (by rw [r2]; exact hx)⟩
    obtain ⟨h1, h2⟩ := hPsymm _ hz
    exact ⟨⟨h1, by rw [h2]; exact ⟨hzR, hzL⟩⟩, by simp only [Ψ, h2]⟩

end FloerTheory.BorderedUniqueness

end
