/-
The parts of the edge of a filling of one suture.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CoreBand
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EdgeParts

/-!
# The parts of the edge of a filling of one suture

A part of the edge of a filling of one suture is that of the piece with a disc in the place of a
collar of the filled suture, so its Euler characteristic is greater by one.

## Main definitions

* `FurtherTheorems.ZeroSurgery.halfAnnulus`

## Main results

* `FurtherTheorems.ZeroSurgery.eulerCharacteristic_part_add_one`
* `FurtherTheorems.ZeroSurgery.not_hasFilledSphere_of_filling`
* `FurtherTheorems.ZeroSurgery.exists_isSideChoice_filling`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}

/-- The filled sutures are inside the filling. -/
theorem notMem_edge_of_filled (hQ : IsFilling ι γ P Q) {x : N} (hx : x ∈ P.filled) :
    ι x ∉ Q.edge := by
  obtain ⟨e, τ, he, -⟩ := hQ.exists_charts
  obtain ⟨⟨z, t⟩, ⟨hz, rfl⟩, hzx⟩ := ((he x hx).circle.symm.subset
    (mem_image_of_mem ι (mem_connectedComponentIn hx)))
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have hp : ((z, 0) : ℂ × ℝ) ∈ handleBox :=
    ⟨mem_ball_zero_iff.2 (by linarith), by norm_num, by norm_num⟩
  rw [← hzx, (he x hx).mem_edge_iff hp]
  exact ((he x hx).pos (z, 0) ⟨mem_closedBall_zero_iff.2 hz1.le, by norm_num, by norm_num⟩).ne'

/-- The half of the annulus in a part of the edge, from its core. -/
def halfAnnulus (c : Circle × ℝ → N) (b : Bool) : Circle × I → N :=
  fun p => c (p.1, Piece.sideSign b * p.2)

namespace IsOneCap

variable (hc : IsOneCap ι P Q c f)
include hc

omit hc in
private theorem sideSign_mul_mem (b : Bool) (t : I) : Piece.sideSign b * t ∈ Icc (-1 : ℝ) 1 := by
  cases b <;> simp only [Piece.sideSign] <;> constructor <;> linarith [t.2.1, t.2.2]

/-- The half annulus is embedded. -/
theorem isClosedEmbedding_halfAnnulus [T2Space N] (b : Bool) :
    IsClosedEmbedding (halfAnnulus c b) := by
  have h2 (p : Circle × I) : (p.1, Piece.sideSign b * (p.2 : ℝ)) ∈
      (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 2 :=
    ⟨trivial, Icc_subset_Icc (by norm_num) (by norm_num) (sideSign_mul_mem b p.2)⟩
  refine (hc.continuousOn.comp_continuous (by fun_prop) h2).isClosedEmbedding fun p q h => ?_
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hc.injOn (h2 p) (h2 q) h)
  refine Prod.ext h3 (Subtype.ext ?_)
  cases b <;> simpa [Piece.sideSign] using h4

/-- The half annulus lies in the part of the edge, and in the core only at its end. -/
theorem halfAnnulus_mem (b : Bool) (p : Circle × I) :
    halfAnnulus c b p ∈ P.part b ∧ (halfAnnulus c b p ∈ coreEdge P c ↔ p.2 = 1) := by
  obtain ⟨z, t⟩ := p
  have h1 := sideSign_mul_mem b t
  have h2 : Piece.sideSign b * t ∈ Icc (-2 : ℝ) 2 := Icc_subset_Icc (by norm_num) (by norm_num) h1
  obtain ⟨h3, h4⟩ := hc.sign z _ h2
  refine ⟨Piece.mem_part_iff.2 ⟨hc.mapsTo ⟨trivial, h2⟩, ?_⟩, fun h => ?_, fun h => ?_⟩
  · rcases t.2.1.eq_or_lt with h0 | h0
    · rw [halfAnnulus, h4.2 (by rw [← h0, mul_zero]), mul_zero]
    · cases b <;> simp only [Piece.sideSign, halfAnnulus] at h3 h4 ⊢
      · rw [neg_mul, one_mul, Left.nonneg_neg_iff]
        exact not_lt.1 fun h' => by linarith [h3.1 h']
      · rw [one_mul]
        exact (h3.2 (by linarith)).le
  · by_contra hne
    have h5 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h' => hne (Subtype.ext h')
    refine h.2 ⟨(z, _), ⟨trivial, ?_⟩, rfl⟩
    cases b <;> simp only [Piece.sideSign] <;> constructor <;> linarith [t.2.1]
  · obtain rfl : t = 1 := h
    simpa [halfAnnulus] using hc.mem_coreEdge z b

/-- A part of the edge is its core with the half annulus. -/
theorem part_eq (b : Bool) : P.part b = coreEdge P c ∩ P.part b ∪ range (halfAnnulus c b) := by
  refine Subset.antisymm (fun y hy => ?_) (union_subset inter_subset_right ?_)
  · rcases mem_coreEdge_or (c := c) (Piece.part_subset_edge b hy) with h | ⟨z, t, ht, rfl⟩
    · exact .inl ⟨h, hy⟩
    · obtain ⟨h3, h4⟩ := hc.sign z t (Ioo_subset_Icc_self (Ioo_subset_Ioo (by norm_num)
        (by norm_num) ht))
      have h5 := (Piece.mem_part_iff.1 hy).2
      refine .inr ⟨(z, ⟨Piece.sideSign b * t, ?_⟩), ?_⟩
      · cases b <;> simp only [Piece.sideSign] at h5 ⊢
        · have : t ≤ 0 := not_lt.1 fun h => by linarith [h3.2 h]
          constructor <;> linarith [ht.1]
        · have : 0 ≤ t := not_lt.1 fun h => by
            have := not_lt.1 (h3.not.2 h.not_gt)
            exact h.ne (h4.1 (by linarith))
          constructor <;> linarith [ht.2]
      · cases b <;> simp [halfAnnulus, Piece.sideSign]
  · rintro _ ⟨p, rfl⟩
    exact (hc.halfAnnulus_mem b p).1

/-- The rim of a disc of the filling is the end of the half annulus. -/
theorem exists_eq_cap (b : Bool) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ z, ι (halfAnnulus c b (z, 1)) = f b w := by
  obtain ⟨_, ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩, hz⟩ :=
    (hc.rim_cap b).le ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩
  exact ⟨z, by simpa [halfAnnulus] using hz⟩

/-- A disc of the filling meets the core in its rim. -/
theorem cap_mem_iff (b : Bool) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    f b w ∈ ι '' (coreEdge P c ∩ P.part b) ↔ ‖w‖ = 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨y, hy, hyw⟩
    refine (mem_closedBall_zero_iff.1 hw).antisymm (not_lt.1 fun h => ?_)
    exact (hc.core y hy.1).2 b ⟨w, mem_ball_zero_iff.2 h, hyw.symm⟩
  · obtain ⟨z, hz⟩ := hc.exists_eq_cap b h
    exact ⟨_, ⟨(hc.halfAnnulus_mem b _).2.2 rfl, (hc.halfAnnulus_mem b _).1⟩, hz⟩

/-- A part of the edge of the filling is the core with the disc. -/
theorem part_filling_eq (hQ : IsFilling ι γ P Q) (b : Bool) :
    Q.part b = ι '' (coreEdge P c ∩ P.part b) ∪ f b '' closedBall 0 1 := by
  have hpart {y} (hy : y ∈ coreEdge P c) : ι y ∈ Q.part b ↔ y ∈ P.part b := by
    rw [Piece.mem_part_iff, Piece.mem_part_iff]
    exact mem_outerPart_iff hQ hy.1 (hc.core y hy).1 b
  refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)
  · rcases hc.cover x (Piece.part_subset_edge b hx) with ⟨y, hy, rfl⟩ | ⟨b', w, hw, rfl⟩
    · exact .inl ⟨y, ⟨hy, (hpart hy).1 hx⟩, rfl⟩
    · have h1 := (hc.mapsTo_cap b' hw).2
      have h2 := (Piece.mem_part_iff.1 hx).2
      obtain rfl : b' = b := by
        cases b <;> cases b' <;> simp only [Piece.sideSign] at h1 h2 <;> first | rfl | linarith
      exact .inr ⟨w, ball_subset_closedBall hw, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hpart hy.1).2 hy.2
  · rintro _ ⟨w, hw, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · have h1 := hc.mapsTo_cap b (mem_ball_zero_iff.2 h)
      exact Piece.mem_part_iff.2 ⟨h1.1, h1.2.le⟩
    · obtain ⟨y, hy, hyw⟩ := (hc.cap_mem_iff b hw).2 h
      exact hyw ▸ (hpart hy.1).2 hy.2

end IsOneCap

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [T2Space M]

/-- A part of the edge of the filling has an Euler characteristic greater by one. -/
theorem eulerCharacteristic_part_add_one (o : ManifoldOrientation (𝓡 3) N)
    (hQ : IsFilling ι γ P Q) (hc : IsOneCap ι P Q c f) (b : Bool) :
    eulerCharacteristic (P.part b) + 1 = eulerCharacteristic (Q.part b) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation o
  obtain ⟨χ, hχ⟩ : ∃ χ, HasEulerChar (P.part b) χ := by
    cases b
    exacts [P.exists_hasEulerChar_rMinus hN, P.exists_hasEulerChar_rPlus hN]
  set A := coreEdge P c ∩ P.part b
  have hpc : IsClosed (P.part b) := by
    cases b
    exacts [P.isCompact_rMinus.isClosed, P.isCompact_rPlus.isClosed]
  have hA : IsCompact A := hc.isCompact_coreEdge.inter_right hpc
  -- the part shrinks onto its core
  let k : Circle × I → P.part b := fun p => ⟨halfAnnulus c b p, (hc.halfAnnulus_mem b p).1⟩
  have hk : IsClosedEmbedding k :=
    ((hc.isClosedEmbedding_halfAnnulus b).continuous.subtype_mk _).isClosedEmbedding
      fun p q h => (hc.isClosedEmbedding_halfAnnulus b).injective (congrArg Subtype.val h)
  let e := hk.isEmbedding.toHomeomorph
  obtain ⟨g⟩ := exists_homotopyEquiv_of_part (A := (Subtype.val ⁻¹' A : Set (P.part b)))
    (hA.isClosed.preimage continuous_subtype_val) hk.isClosed_range
    (eq_univ_of_forall fun x => ((hc.part_eq b).le x.2).imp id fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩)
    ⟨fun q => e ((e.symm q.2).1, σ (σ (e.symm q.2).2 * σ q.1)), by fun_prop⟩
    (fun x => by simp) (fun x => ⟨(hc.halfAnnulus_mem b _).2.2 (by simp), Subtype.coe_prop _⟩)
    fun s x hx => by
      obtain ⟨p, rfl⟩ := e.surjective x
      have hp : p.2 = 1 := (hc.halfAnnulus_mem b p).2.1 hx.1
      exact congrArg e (Prod.ext (by simp) (by simp [hp]))
  obtain ⟨hιc, hιi⟩ := continuousOn_injOn_side hQ
  have hAP : A ⊆ P.side := fun y hy => Piece.edge_subset_side hy.1.1
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hι : IsClosedEmbedding fun y : A => ι y :=
    (hιc.mono hAP).domRestrict.isClosedEmbedding ((hιi.mono hAP).injective)
  have hιA : HasEulerChar (ι '' A) χ :=
    (hχ.of_homotopyEquiv g.symm).of_homeomorph ((subsetHomeomorph inter_subset_right).symm.trans
      (hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (image_eq_range ι A).symm)))
  have h := hιA.union_disc (hA.image_of_continuousOn (hιc.mono hAP)).isClosed
    (hc.continuousOn_cap b) (hc.injOn_cap b) fun w hw => hc.cap_mem_iff b hw
  rw [← hc.part_filling_eq hQ] at h
  rw [h.eulerCharacteristic_eq, hχ.eulerCharacteristic_eq]

variable [IsManifold (𝓡 3) ∞ M] [SigmaCompactSpace M]

omit [SigmaCompactSpace N] in
/-- When the edge of the filling has no sphere, no component of the edge of the piece off the filled
sutures caps to one. -/
theorem not_hasFilledSphere_of_filling (o : ManifoldOrientation (𝓡 3) M) (hQ : IsFilling ι γ P Q)
    (hns : ∀ x ∈ Q.edge, IsEmpty (connectedComponentIn Q.edge x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ¬ P.HasFilledSphere := by
  rintro ⟨y, hy, hy2⟩
  obtain ⟨b', hb', hK, hn⟩ := P.exists_bands_of_component hy
  obtain ⟨b, x, hb, hx, hchar⟩ := hQ.exists_cappedComponent o (y := y)
    ⟨hy.1, fun h => hy.2 ⟨y, h, mem_connectedComponentIn
      ⟨hy.1, by simp [show P.sign y = 0 from (P.filled_subset h).2]⟩⟩⟩
  have := P.finite_filledCircles.to_subtype
  obtain ⟨e, -⟩ := hb.exists_homotopyEquiv (y := y)
  obtain ⟨e', -⟩ := hb'.exists_homotopyEquiv (y := y)
  simp only at hy2
  rw [hn, hK, eulerCharacteristic_eq_of_homotopyEquiv (e'.trans e.symm), ← hb.bandSides_eq hb',
    hchar] at hy2
  obtain ⟨g, hg, hg0⟩ := Q.isCompactSide.exists_genus_component o (show Q.height x = 0 from hx)
  have h2 : eulerCharacteristic (connectedComponentIn Q.edge x) = 2 - 2 * (g : ℤ) :=
    hg.eulerCharacteristic_eq
  exact (hns x hx).false (hg0 (by omega)).some

/-- If the parts of the edge of the filling are connected, sides of the sutures of the piece that
point away from its small parts give such sides for the filling. -/
theorem exists_isSideChoice_filling {C δ : ℝ} {o : N → ℝ} (oN : ManifoldOrientation (𝓡 3) N)
    (hQ : IsFilling ι γ P Q) (hc : IsOneCap ι P Q c f) (hm : IsMatched ι P Q c f C)
    (hcon : ∀ b, IsConnected (Q.part b)) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (ho : P.IsSideChoice (δ / C) o) (hoa : P.SidesAway o) :
    ∃ o' : M → ℝ, Q.IsSideChoice δ o' ∧ Q.SidesAway o' ∧
      ∀ y ∈ coreEdge P c, C * |P.sign y| ≤ δ → o' (ι y) = o y := by
  have hC : 0 < C := one_pos.trans_le hm.one_le
  obtain ⟨hιc, hιi⟩ := continuousOn_injOn_side hQ
  have hCP : coreEdge P c ⊆ P.side := fun y hy => Piece.edge_subset_side hy.1
  have : Nonempty N := ⟨c (1, 0)⟩
  set κ := invFunOn ι (coreEdge P c)
  have hκ : ContinuousOn κ (ι '' coreEdge P c) :=
    continuousOn_invFunOn hc.isCompact_coreEdge (hιc.mono hCP) (hιi.mono hCP)
  have hκι {y} (hy : y ∈ coreEdge P c) : κ (ι y) = y := (hιi.mono hCP).leftInvOn_invFunOn hy
  -- the sides read in the filling
  set T := {x | x ∈ Q.edge ∧ |Q.sign x| ≤ δ}
  have hT {x} (hx : x ∈ T) : x ∈ ι '' coreEdge P c ∧ (o (κ x) = 0 ∨ o (κ x) = 1) := by
    obtain ⟨y, hy, rfl, hs⟩ := hm.exists_eq hc hx.1 (hx.2.trans hδ.2)
    refine ⟨mem_image_of_mem ι hy, ?_⟩
    rw [hκι hy]
    refine ho.eq_zero_or_one hy.1 ((le_div_iff₀' hC).2 ?_)
    have := hx.2
    rwa [hs, abs_mul, abs_of_pos hC] at this
  have hoc : ContinuousOn (o ∘ κ) T :=
    ho.contMDiff.continuous.comp_continuousOn (hκ.mono fun x hx => (hT hx).1)
  have hconst {L : Set M} (hL : IsPreconnected L) (hLT : L ⊆ T) {x y} (hx : x ∈ L) (hy : y ∈ L) :
      o (κ x) = o (κ y) :=
    eq_of_isPreconnected_of_int hL (hoc.mono hLT) (fun z hz => (hT (hLT hz)).2.elim
      (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩) hx hy
  obtain ⟨o', ho', hO⟩ := Piece.exists_isSideChoice_eq (P := Q) hδ.2 {K | ∃ x ∈ K, o (κ x) = 1}
  have hsT : Q.sutures ⊆ T := fun x hx => ⟨hx.1, by rw [hx.2, abs_zero]; exact hδ.1.le⟩
  have hsut {x} (hx : x ∈ Q.sutures) : o' x = o (κ x) := by
    rcases (hT (hsT hx)).2 with h | h
    · refine ((hO x hx).2 fun ⟨y, hy, hy1⟩ => ?_).trans h.symm
      have h1 := hconst isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans hsT) (mem_connectedComponentIn hx) hy
      exact zero_ne_one (h.symm.trans (h1.trans hy1))
    · exact ((hO x hx).1 ⟨x, mem_connectedComponentIn hx, h⟩).trans h.symm
  obtain ⟨m, e, hm1, he, hes, her, he0⟩ := Q.exists_openBand
  have hband {x} (hx : x ∈ T) : o' x = o (κ x) := by
    obtain ⟨⟨a, s⟩, hp⟩ := her ⟨x, hx.1⟩ ((hx.2.trans hδ.2).trans_lt hm1)
    obtain rfl : (e (a, s)).1 = x := congrArg Subtype.val hp
    have hr (r : I) : (r : ℝ) * s ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 <| by
      rw [abs_mul, abs_of_nonneg r.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) r.2.2).trans_lt (abs_lt.2 s.2)
    let u : I → M := fun r => (e (a, ⟨r * s, hr r⟩)).1
    have hu : IsPreconnected (range u) := isPreconnected_range
      (continuous_subtype_val.comp (he.continuous.comp (by fun_prop)))
    have huT : range u ⊆ T := by
      rintro _ ⟨r, rfl⟩
      refine ⟨(e _).2, le_trans ?_ hx.2⟩
      rw [hes, hes, mul_left_comm, abs_mul, abs_of_nonneg r.2.1]
      exact mul_le_of_le_one_left (abs_nonneg _) r.2.2
    have h0 : u 0 = a := by simpa [u] using he0 a
    have h1 : u 1 = (e (a, s)).1 := by simp [u]
    have h2 := eq_of_isPreconnected_of_int hu ho'.contMDiff.continuous.continuousOn
      (fun z hz => (ho'.eq_zero_or_one (huT hz).1 (huT hz).2).elim (fun h => ⟨0, by simp [h]⟩)
        fun h => ⟨1, by simp [h]⟩) ⟨1, rfl⟩ ⟨0, rfl⟩
    rw [← h1, h2, hconst hu huT ⟨1, rfl⟩ ⟨0, rfl⟩, h0]
    exact hsut a.2
  refine ⟨o', ho', fun s x hx hne hχ => ?_, fun y hy hys => ?_⟩
  · rw [(hcon s).isPreconnected.connectedComponentIn hx] at hne hχ ⊢
    have hf : IsConnected P.filled := by
      rw [← hc.zero]
      exact (isConnected_univ.prod isConnected_singleton).image _
        (hc.continuousOn.mono (prod_mono_right (by norm_num)))
    have hP : IsConnected (P.part s) := by
      obtain ⟨h1, h2⟩ := isConnected_parts hQ hf (hcon true).isPreconnected
        (hcon false).isPreconnected
      cases s
      exacts [h2, h1]
    have hfC {y} (hy : y ∈ P.sutures) : y ∈ coreEdge P c ↔ y ∉ P.filled := by
      rw [← hc.zero]
      refine ⟨fun h ⟨p, hp, hpy⟩ => h.2 ⟨p, ⟨trivial, ?_⟩, hpy⟩, fun h =>
        (mem_coreEdge_or hy.1).resolve_right fun ⟨z, t, ht, hzt⟩ => h ⟨(z, t), ⟨trivial, ?_⟩, hzt⟩⟩
      · rw [mem_singleton_iff.1 hp.2]
        norm_num
      · exact (hc.sign z t (by constructor <;> linarith [ht.1, ht.2])).2.1 (hzt ▸ hy.2)
    obtain ⟨_, -, hx', -⟩ := hne
    obtain ⟨y, hy, rfl, hys⟩ := hm.exists_eq hc hx'.1 (by rw [hx'.2, abs_zero]; exact zero_le_one)
    have hyS : y ∈ P.sutures :=
      ⟨hy.1, (mul_eq_zero.1 (hys.symm.trans hx'.2)).resolve_left hC.ne'⟩
    have hyp : y ∈ P.part s := Piece.sutures_subset_part s hyS
    have h := hoa s y hyp
    rw [hP.isPreconnected.connectedComponentIn hyp] at h
    have h1 : (connectedComponentIn P.filled '' (P.filled ∩ P.part s)).ncard = 1 := by
      obtain ⟨x₀, hx₀⟩ := hf.nonempty
      rw [image_congr fun x hx => hf.isPreconnected.connectedComponentIn hx.1,
        (show (P.filled ∩ P.part s).Nonempty from
          ⟨x₀, hx₀, Piece.sutures_subset_part s (P.filled_subset hx₀)⟩).image_const,
        ncard_singleton]
    rw [hQ.filled, ← eulerCharacteristic_part_add_one oN hQ hc] at hχ
    obtain ⟨z, ⟨-, hz, hzf⟩, hzo⟩ := h ⟨y, hyp, hyS, (hfC hyS).1 hy⟩ (by rw [h1]; simpa using hχ)
    have hzC := (hfC hz).2 hzf
    have hιz : ι z ∈ Q.sutures :=
      ⟨(hc.core z hzC).1, (hQ.sign z hz.1 (hc.core z hzC).1).2.1 hz.2⟩
    refine ⟨ι z, ⟨Piece.sutures_subset_part s hιz, hιz, hQ.filled ▸ notMem_empty _⟩, ?_⟩
    rw [hsut hιz, hκι hzC, hzo]
  · rw [hband ⟨(hc.core y hy).1, ?_⟩, hκι hy]
    rw [(hm.eventually_eq y hy (.inr (hys.trans hδ.2))).self_of_nhds, abs_mul, abs_of_pos hC]
    exact hys

end FurtherTheorems.ZeroSurgery
