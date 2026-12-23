/-
Weighted signatures of a free action with a tubed section, a push and a cap.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.OpenPiece
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.SeamTranslates
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.SectionBasic
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.Reflection

/-!
# Equal signatures for all weights

Let a group `G`, embedded in the circle by `χ`, act on a closed oriented 4-manifold `M`, keeping
the orientation, with a section transforming by `χ` whose zeros have a tube, a push of the phase
and a cap.  Then the tube contributes nothing to the weighted signatures of `M`, nor does the cap
to those of the capped manifold; the latter is cut along levels of its map to the circle into
translates of one piece.  So every weighted signature is the signature times the signature of the
circulant form of the weight, divided by the order of `G`.

## Main results

* `AlgebraicTopology.TubedSection.card_mul_signatureOn_weighted_of_cap`.
-/

open Set Topology Pointwise
open scoped unitInterval

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology
open FurtherProofs.RationalSurgery

/-- Pull-back along an invariant map intertwines the action with any map of the source which is
homotopic to the action there. -/
theorem map_cohomologyRep_of_homotopic {G : Type} [Group G] {M Y : Type} [TopologicalSpace M]
    [TopologicalSpace Y] [MulAction G M] [ContinuousConstSMul G M] {k : ℕ} {ι : C(Y, M)} (g : G)
    {act : C(Y, Y)} (h : (((Homeomorph.smul g⁻¹ : M ≃ₜ M) : C(M, M)).comp ι).Homotopic (ι.comp act))
    (x : singularCohomologyB ℚ M ℚ k) :
    singularCohomologyB.map ℚ ℚ k ι (cohomologyRep G M k g x) =
      singularCohomologyB.map ℚ ℚ k act (singularCohomologyB.map ℚ ℚ k ι x) := by
  show (singularCohomologyB.map ℚ ℚ k ι ∘ₗ
    singularCohomologyB.map ℚ ℚ k ((Homeomorph.smul g⁻¹ : M ≃ₜ M) : C(M, M))) x = _
  rw [← singularCohomologyB.map_comp, singularCohomologyB.map_eq_of_homotopic ℚ ℚ k h,
    singularCohomologyB.map_comp]
  rfl

/-- A self-map of the source which commutes with one homotopic to the action there carries
pull-backs which agree to pull-backs which agree. -/
theorem map_cohomologyRep_comp_of_commute {G : Type} [Group G] {M Y : Type} [TopologicalSpace M]
    [TopologicalSpace Y] [MulAction G M] [ContinuousConstSMul G M] {k : ℕ} {ι : C(Y, M)} (g : G)
    {act r : C(Y, Y)}
    (h : (((Homeomorph.smul g⁻¹ : M ≃ₜ M) : C(M, M)).comp ι).Homotopic (ι.comp act))
    (hc : r.comp act = act.comp r) {x x' : singularCohomologyB ℚ M ℚ k}
    (hx : singularCohomologyB.map ℚ ℚ k ι x = singularCohomologyB.map ℚ ℚ k (ι.comp r) x') :
    singularCohomologyB.map ℚ ℚ k ι (cohomologyRep G M k g x) =
      singularCohomologyB.map ℚ ℚ k (ι.comp r) (cohomologyRep G M k g x') := by
  rw [singularCohomologyB.map_comp] at hx ⊢
  rw [LinearMap.comp_apply] at hx ⊢
  rw [map_cohomologyRep_of_homotopic g h, map_cohomologyRep_of_homotopic g h, hx]
  show (singularCohomologyB.map ℚ ℚ k act ∘ₗ singularCohomologyB.map ℚ ℚ k r) _ =
    (singularCohomologyB.map ℚ ℚ k r ∘ₗ singularCohomologyB.map ℚ ℚ k act) _
  rw [← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp, hc]

namespace TubedSection

variable {G : Type} [CommGroup G] [Fintype G] {χ : G →* Circle} {M : Type} [TopologicalSpace M]
  [T2Space M] [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M] {F : Type}
  [TopologicalSpace F] [CompactSpace F] [MulAction G F] {S : TubedSection χ M F}
  {O : singularChain M 4 → M → Prop} {H M' : Type} [TopologicalSpace H] [T2Space H]
  [MulAction G H] [ContinuousConstSMul G H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H]
  [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [MulAction G M'] [ContinuousConstSMul G M']

namespace Cap

variable (D : S.Cap O H M')

/-- The inner part of the filling. -/
def inner : Set H := (D.collar '' (univ ×ˢ Ici ⟨1 / 4, by norm_num⟩))ᶜ

omit [Fintype G] [T2Space M] [CompactSpace M] [CompactSpace F] [ContinuousConstSMul G M] [T2Space H]
  [ContinuousConstSMul G H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [T2Space M']
  [CompactSpace M'] in
/-- The inner part is invariant. -/
theorem smul_mem_inner (g : G) {h : H} (hh : h ∈ D.inner) : g • h ∈ D.inner := by
  rintro ⟨⟨x, r⟩, ⟨-, hr⟩, hgh⟩
  let θ : Circle := χ g * 1
  set y := S.polar (x, r, θ) with hy
  have h1 : g • D.cap (h, 1) = D.body y := by
    rw [D.cap_smul, ← hgh, D.cap_collar]
  have h2 : D.body ⟨g⁻¹ • (y : M), S.smul_ne_zero g⁻¹ y⟩ = D.cap (h, 1) := by
    rw [← D.body_smul, ← h1, inv_smul_smul]
  obtain ⟨x', r', rfl⟩ := D.exists_collar_of_eq _ _ _ h2
  rw [D.cap_collar] at h2
  have h3 : ‖S.fn (g⁻¹ • (y : M))‖ = ‖S.fn (S.polar (x', r', 1) : M)‖ :=
    congrArg (fun z : S.Punctured => ‖S.fn (z : M)‖) (D.isOpenEmbedding_body.injective h2)
  rw [S.norm_fn_smul, hy, S.norm_fn_polar, S.norm_fn_polar] at h3
  exact hh ⟨(x', r'), ⟨mem_univ _, by rw [mem_Ici, ← Subtype.ext h3]; exact hr⟩, rfl⟩

/-- The inner part of the cap, as a set. -/
def core : Set M' := D.cap '' (D.inner ×ˢ univ)

/-- The image of the part away from the zeros. -/
def outer : Set M' := D.body '' (Subtype.val ⁻¹' S.outer)

/-- The annulus between them. -/
def seam : Set M' := D.body '' (Subtype.val ⁻¹' S.seam)

omit [Fintype G] [T2Space M] [CompactSpace M] [CompactSpace F] [ContinuousConstSMul G M] [T2Space H]
  [ContinuousConstSMul G H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [T2Space M']
  [CompactSpace M'] in
/-- The three parts cover. -/
theorem outer_union_core_union_seam : D.outer ∪ D.core ∪ D.seam = univ := by
  refine eq_univ_of_forall fun q => ?_
  have hbody : ∀ y : S.Punctured, ¬ ‖S.fn (y : M)‖ < 1 / 4 → D.body y ∈ D.outer ∪ D.core ∪
    D.seam := by
    intro y hy
    rcases eq_or_lt_of_le (not_lt.1 hy) with h | h
    · exact Or.inr ⟨y, ⟨by rw [← h]; norm_num, by rw [← h]; norm_num⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨y, h, rfl⟩)
  have hcap : ∀ h θ, D.cap (h, θ) ∈ D.outer ∪ D.core ∪ D.seam := by
    intro h θ
    by_cases hh : h ∈ D.inner
    · exact Or.inl (Or.inr ⟨(h, θ), ⟨hh, mem_univ _⟩, rfl⟩)
    · obtain ⟨⟨x, r⟩, ⟨-, hr⟩, rfl⟩ := not_not.1 hh
      rw [D.cap_collar]
      refine hbody _ ?_
      rw [S.norm_fn_polar]
      exact not_lt.2 hr
  rcases D.range_union.ge (mem_univ q) with ⟨y, rfl⟩ | ⟨⟨h, θ⟩, rfl⟩
  · by_cases hy : ‖S.fn (y : M)‖ < 1 / 4
    · obtain ⟨x, r, θ, rfl, -⟩ := S.exists_polar y (by linarith)
      rw [← D.cap_collar]
      exact hcap _ _
    · exact hbody y hy
  · exact hcap h θ

omit [Fintype G] [T2Space M] [CompactSpace M] [CompactSpace F] [ContinuousConstSMul G M] [T2Space H]
  [ContinuousConstSMul G H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [T2Space M']
  [CompactSpace M'] in
/-- The two parts are disjoint. -/
theorem disjoint_outer_core : Disjoint D.outer D.core := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨⟨h, θ⟩, ⟨hh, -⟩, heq⟩
  obtain ⟨x, r, rfl⟩ := D.exists_collar_of_eq y h θ heq.symm
  rw [D.cap_collar] at heq
  have hy' : y = S.polar (x, r, θ) := D.isOpenEmbedding_body.injective heq.symm
  refine hh ⟨(x, r), ⟨mem_univ _, ?_⟩, rfl⟩
  have : (1 : ℝ) / 4 < r := by rw [← S.norm_fn_polar x r θ, ← hy']; exact hy
  exact this.le

omit [Fintype G] [T2Space M] [CompactSpace M] [CompactSpace F] [ContinuousConstSMul G M] [T2Space H]
  [ContinuousConstSMul G H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [T2Space M']
  [CompactSpace M'] in
/-- The outer part is invariant. -/
theorem smul_outer (g : G) : g • D.outer = D.outer := by
  have hsub : ∀ g : G, g • D.outer ⊆ D.outer := by
    rintro g _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, show 1 / 4 < ‖S.fn (g • (y : M))‖ by rw [S.norm_fn_smul]; exact hy,
      (D.body_smul g y).symm⟩
  refine (hsub g).antisymm fun x hx => ?_
  rw [mem_smul_set_iff_inv_smul_mem]
  exact hsub g⁻¹ ⟨x, hx, rfl⟩

omit [Fintype G] [T2Space M] [CompactSpace M] [CompactSpace F] [ContinuousConstSMul G M] [T2Space H]
  [ContinuousConstSMul G H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [T2Space M']
  [CompactSpace M'] in
/-- The core is invariant. -/
theorem smul_core (g : G) : g • D.core = D.core := by
  have hsub : ∀ g : G, g • D.core ⊆ D.core := by
    rintro g _ ⟨_, ⟨⟨h, θ⟩, ⟨hh, -⟩, rfl⟩, rfl⟩
    exact ⟨(g • h, χ g * θ), ⟨D.smul_mem_inner g hh, mem_univ _⟩, (D.cap_smul g h θ).symm⟩
  refine (hsub g).antisymm fun x hx => ?_
  rw [mem_smul_set_iff_inv_smul_mem]
  exact hsub g⁻¹ ⟨x, hx, rfl⟩

omit [Fintype G] [T2Space M] [CompactSpace M] [CompactSpace F] [ContinuousConstSMul G M] [T2Space H]
  [ContinuousConstSMul G H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [T2Space M']
  [CompactSpace M'] in
/-- The core is open. -/
theorem isOpen_core : IsOpen D.core :=
  D.isOpenEmbedding_cap.isOpenMap _ ((D.isClosed_collar _).isOpen_compl.prod isOpen_univ)

omit [T2Space M] [CompactSpace M] [CompactSpace F] [ContinuousConstSMul G M] in
/-- The inner part of the cap carries weighted signature zero. -/
theorem signatureOn_core (w : MonoidAlgebra ℚ G) :
    ((Oriented.selfPairing D.isOrientation (k := 2) rfl).weighted
      (cohomologyRep G M' 2) w).signatureOn (classesIn D.core 2) = 0 := by
  have hIn : IsOpen D.inner := (D.isClosed_collar _).isOpen_compl
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) D.inner :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (⟨D.inner, hIn⟩ : TopologicalSpace.Opens H))
  let ι : C(D.inner × Circle, M') := ⟨fun p => D.cap ((p.1 : H), p.2), by fun_prop⟩
  have hι : IsOpenEmbedding ι :=
    D.isOpenEmbedding_cap.comp (hIn.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  have hrange : range ι = D.core := by
    ext q
    exact ⟨fun ⟨p, hp⟩ => ⟨((p.1 : H), p.2), ⟨p.1.2, mem_univ _⟩, hp⟩,
      fun ⟨p, hp, hq⟩ => ⟨(⟨p.1, hp.1⟩, p.2), hq⟩⟩
  have hO' := D.isOrientation.pullback hι.isLocalHomeomorph
  let r : (D.inner × Circle) ≃ₜ (D.inner × Circle) :=
    (Homeomorph.refl _).prodCongr (Homeomorph.inv Circle)
  have hr : MapsOrientation (ι.comp (r : C(_, _))) (pullbackOrientation ι D.orientation)
      fun z x => D.orientation (-z) x := by
    intro z p hz
    have h1 := mapsOrientation_pullbackOrientation_self D.isOrientation hι.injective _ _
      (mapsOrientation_reverse_prod_inv hO' z p hz)
    show D.orientation _ _
    rw [singularChainPush_comp, ← map_neg]
    exact h1
  let act : G → C(D.inner × Circle, D.inner × Circle) := fun g =>
    ⟨fun p => (⟨g⁻¹ • (p.1 : H), D.smul_mem_inner g⁻¹ p.1.2⟩, p.2),
      (((continuous_const_smul g⁻¹).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
        _).prodMk continuous_snd⟩
  have hact : ∀ g, (((Homeomorph.smul g⁻¹ : M' ≃ₜ M') : C(M', M')).comp ι).Homotopic
      (ι.comp (act g)) := fun g => by
    obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : Circle) (χ g⁻¹)
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun q => ι ((act g q.2).1, γ q.1 * q.2.2), by fun_prop⟩,
      fun p => ?_, fun p => ?_⟩⟩
    · show ι ((act g p).1, γ 0 * p.2) = ι (act g p)
      rw [γ.source, one_mul]
      rfl
    · show D.cap (g⁻¹ • (p.1 : H), γ 1 * p.2) = g⁻¹ • D.cap ((p.1 : H), p.2)
      rw [γ.target, D.cap_smul]
  let rc : C(D.inner × Circle, D.inner × Circle) := r
  have hrc : ∀ {g}, rc.comp (act g) = (act g).comp rc := fun {g} => rfl
  have hcomm : ∀ g, ∀ x x' : singularCohomologyB ℚ M' ℚ 2,
      singularCohomologyB.map ℚ ℚ 2 ι x = singularCohomologyB.map ℚ ℚ 2 (ι.comp rc) x' →
      singularCohomologyB.map ℚ ℚ 2 ι (cohomologyRep G M' 2 g x) =
        singularCohomologyB.map ℚ ℚ 2 (ι.comp rc) (cohomologyRep G M' 2 g x') := fun g x x' hx =>
    map_cohomologyRep_comp_of_commute (k := 2) g (hact g) hrc hx
  rw [← hrange]
  exact Oriented.signatureOn_classesIn_eq_zero_of_reversing (k := 2) (by norm_num) rfl ⟨1, rfl⟩
    hO' D.isOrientation hι (mapsOrientation_pullbackOrientation_self D.isOrientation hι.injective)
    r hr (fun g => by rw [hrange]; exact D.smul_core g) (fun g x _ x' _ hx => hcomm g x x' hx) w

omit [Fintype G] [T2Space M] [CompactSpace M] [CompactSpace F] [ContinuousConstSMul G M] [T2Space H]
  [ContinuousConstSMul G H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [T2Space M']
  [CompactSpace M'] in
/-- The push of the phase extends to the capped manifold. -/
theorem exists_homotopic_phase_push (P : S.Push) :
    ∃ h : C(M', M'), h.Homotopic (ContinuousMap.id M') ∧
      ∀ q, D.angle (h q) = P.rot (1, D.angle q) := by
  have hagree : ∀ t y h θ, D.body y = D.cap (h, θ) →
      D.body (P.move (t, y)) = D.cap (h, P.rot (t, θ)) := by
    intro t y h θ he
    obtain ⟨x, r, rfl⟩ := D.exists_collar_of_eq y h θ he
    rw [D.cap_collar] at he
    rw [D.isOpenEmbedding_body.injective he, P.move_polar, D.cap_collar]
  let Q : I × M' → M' := fun q => Function.extend D.body (fun y => D.body (P.move (q.1, y)))
    (fun x => Function.extend D.cap (fun p => D.cap (p.1, P.rot (q.1, p.2))) id x) q.2
  have hbody : ∀ t y, Q (t, D.body y) = D.body (P.move (t, y)) := fun t y =>
    D.isOpenEmbedding_body.injective.extend_apply _ _ _
  have hcap : ∀ t h θ, Q (t, D.cap (h, θ)) = D.cap (h, P.rot (t, θ)) := by
    intro t h θ
    by_cases hr : ∃ y, D.body y = D.cap (h, θ)
    · obtain ⟨y, hy⟩ := hr
      rw [← hy, hbody]
      exact hagree t y h θ hy
    · show Function.extend D.body _ _ _ = _
      rw [Function.extend_apply' _ _ _ hr]
      exact D.isOpenEmbedding_cap.injective.extend_apply _ _ (h, θ)
  have hQ : Continuous Q := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    rcases D.range_union.ge (mem_univ q.2) with ⟨y, hy⟩ | ⟨p, hp⟩
    · have hemb : IsOpenEmbedding (Prod.map (id : I → I) D.body) :=
        IsOpenEmbedding.id.prodMap D.isOpenEmbedding_body
      rw [show q = Prod.map (id : I → I) D.body (q.1, y) from Prod.ext rfl hy.symm,
        ← hemb.continuousAt_iff]
      exact (D.body.continuous.comp P.move.continuous).continuousAt.congr
        (Filter.Eventually.of_forall fun a => (hbody a.1 a.2).symm)
    · have hemb : IsOpenEmbedding (Prod.map (id : I → I) D.cap) :=
        IsOpenEmbedding.id.prodMap D.isOpenEmbedding_cap
      rw [show q = Prod.map (id : I → I) D.cap (q.1, p) from Prod.ext rfl hp.symm,
        ← hemb.continuousAt_iff]
      have hc : Continuous fun a : I × (H × Circle) => D.cap (a.2.1, P.rot (a.1, a.2.2)) := by
        fun_prop
      exact hc.continuousAt.congr
        (Filter.Eventually.of_forall fun a => (hcap a.1 a.2.1 a.2.2).symm)
  have h0 : ∀ x, Q (0, x) = x := fun x => by
    rcases D.range_union.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨⟨h, θ⟩, rfl⟩
    · rw [hbody, P.move_zero]
    · rw [hcap, P.rot_zero]
  let h1 : C(M', M') := ⟨fun x => Q (1, x), hQ.comp (continuous_const.prodMk continuous_id)⟩
  have hh : ((ContinuousMap.id M').Homotopy h1) := ⟨⟨Q, hQ⟩, h0, fun _ => rfl⟩
  refine ⟨h1, ⟨hh.symm⟩, fun x => ?_⟩
  show D.angle (Q (1, x)) = _
  rcases D.range_union.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨⟨h, θ⟩, rfl⟩
  · rw [hbody, D.angle_body, D.angle_body, P.phase_move]
  · rw [hcap, D.angle_cap, D.angle_cap]

end Cap

variable (hO : IsOrientation O)
  (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
  (D : S.Cap O H M') {w : MonoidAlgebra ℚ G} (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w)

include hO hg D hu hw

/-- The manifold and the capped manifold have one weighted signature. -/
theorem signatureOn_weighted_eq_cap :
    ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G M 2) w).signatureOn ⊤ =
      ((Oriented.selfPairing D.isOrientation (k := 2) rfl).weighted
        (cohomologyRep G M' 2) w).signatureOn ⊤ := by
  -- the pieces of `M`
  obtain ⟨h, hh, hpush⟩ := S.exists_homotopic_outward (j := S.incl)
    (isOpen_ne_fun S.fn.continuous continuous_const).isOpenEmbedding_subtypeVal
  obtain ⟨d, hd, hdisp⟩ := S.exists_homotopic_displace_core
  rw [Oriented.signatureOn_weighted_of_cut hO hg (by norm_num) rfl (⟨1, rfl⟩ : Even 2) hu hw
    S.isOpen_outer
    S.isOpen_core S.isOpen_seam S.outer_union_core_union_seam S.disjoint_outer_core S.smul_outer
    S.smul_core (fun b hb hbU _ => mem_coboundariesOn_of_homotopic hb hbU hh fun x hx => ?_),
    Oriented.signatureOn_classesIn_eq_zero_of_displaceable hO rfl (by norm_num) S.isOpen_core d hd
      hdisp S.smul_core w, add_zero]
  swap
  · have hx0 : S.fn x ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) hx.1)
    obtain ⟨y', hy', he⟩ := hpush ⟨x, hx0⟩ hx
    have he' : h x = (y' : M) := he
    rw [he']
    exact hy'
  -- the pieces of `M'`
  obtain ⟨h', hh', hpush'⟩ := S.exists_homotopic_outward D.isOpenEmbedding_body
  have hop : ∀ {A : Set M}, IsOpen A → IsOpen (D.body '' (Subtype.val ⁻¹' A)) := fun hA =>
    D.isOpenEmbedding_body.isOpenMap _ (hA.preimage continuous_subtype_val)
  rw [Oriented.signatureOn_weighted_of_cut D.isOrientation D.mapsOrientation_smul (by norm_num) rfl
    (⟨1, rfl⟩ : Even 2) hu hw (hop S.isOpen_outer) D.isOpen_core (hop S.isOpen_seam)
    D.outer_union_core_union_seam D.disjoint_outer_core D.smul_outer D.smul_core
    (fun b hb hbU _ => mem_coboundariesOn_of_homotopic hb hbU hh' fun x hx => ?_),
    D.signatureOn_core w, add_zero]
  swap
  · obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨y', hy', he⟩ := hpush' y hy
    exact ⟨y', hy', he.symm⟩
  -- the common part
  let incl' : C(S.outer, S.Punctured) :=
    ⟨fun x => ⟨x.1, norm_pos_iff.1 (lt_trans (by norm_num) (show (1 : ℝ) / 4 < _ from x.2))⟩,
      by fun_prop⟩
  have hincl : IsOpenEmbedding incl' :=
    IsOpenEmbedding.of_comp _
      (isOpen_ne_fun S.fn.continuous continuous_const).isOpenEmbedding_subtypeVal
      S.isOpen_outer.isOpenEmbedding_subtypeVal
  let ι : C(S.outer, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := S.isOpen_outer.isOpenEmbedding_subtypeVal
  have hι' : IsOpenEmbedding (D.body.comp incl') := D.isOpenEmbedding_body.comp hincl
  have hr : range ι = S.outer := Subtype.range_coe
  have hr' : range (D.body.comp incl') = D.outer := by
    ext q
    exact ⟨fun ⟨x, hx⟩ => ⟨incl' x, x.2, hx⟩, fun ⟨y, hy, hq⟩ => ⟨⟨(y : M), hy⟩, hq⟩⟩
  have hor : MapsOrientation (D.body.comp incl') (pullbackOrientation ι O) D.orientation := by
    intro z x hz
    rw [singularChainPush_comp]
    exact D.mapsOrientation_body _ _ (mapsOrientation_pullbackOrientation_of_comp_eq
      hincl.injective hincl.isOpenMap (p' := S.incl) (fun _ => rfl) _ _ hz)
  let act : G → C(S.outer, S.outer) := fun g =>
    ⟨fun x => ⟨g⁻¹ • (x : M), show 1 / 4 < ‖S.fn (g⁻¹ • (x : M))‖ by
      rw [S.norm_fn_smul]; exact x.2⟩, ((continuous_const_smul g⁻¹).comp
        continuous_subtype_val).subtype_mk _⟩
  have key := Oriented.signatureOn_classesIn_eq_of_isOpenEmbedding (k := 2) (by norm_num) rfl
    (⟨1, rfl⟩ : Even 2) (hO.pullback hι.isLocalHomeomorph) hO D.isOrientation hι
    (mapsOrientation_pullbackOrientation_self hO hι.injective) hι' hor
    (fun g => by rw [hr]; exact S.smul_outer g) (fun g => by rw [hr']; exact D.smul_outer g)
    (fun g x _ x' _ hx => ?_) w
  · rw [hr, hr'] at key
    exact key
  have hact : ((Homeomorph.smul g⁻¹ : M' ≃ₜ M') : C(M', M')).comp (D.body.comp incl') =
      (D.body.comp incl').comp (act g) := ContinuousMap.ext fun a => D.body_smul g⁻¹ _
  rw [map_cohomologyRep_of_homotopic (act := act g) g (ContinuousMap.Homotopic.refl _),
    map_cohomologyRep_of_homotopic (act := act g) g (by rw [hact]), hx]

/-- **Equal signatures for all weights.**  With a tubed section, a push of its phase and a cap,
the order of the group times a weighted signature is the signature of the circulant form times
the signature. -/
theorem card_mul_signatureOn_weighted_of_cap (hχ : Function.Injective χ) (P : S.Push) :
    (Fintype.card G : ℤ) *
        ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G M 2) w).signatureOn ⊤ =
      (MonoidAlgebra.circulantForm w).signatureOn ⊤ *
        (Oriented.selfPairing hO (k := 2) rfl).signatureOn ⊤ := by
  have h1 := signatureOn_weighted_eq_cap hO hg D (w := 1) isUnit_one
    (by simp [MonoidAlgebra.one_def])
  rw [LinearMap.BilinForm.weighted_one, LinearMap.BilinForm.weighted_one] at h1
  rw [signatureOn_weighted_eq_cap hO hg D hu hw, h1]
  obtain ⟨h, hh, hang⟩ := D.exists_homotopic_phase_push P
  exact Oriented.card_mul_signatureOn_weighted_of_circleMap D.isOrientation D.mapsOrientation_smul
    (by norm_num) rfl (⟨1, rfl⟩ : Even 2) hu hw hχ D.angle D.angle_smul P.isOpen_nhd P.mem_nhd hh
    fun x hx g => by rw [hang]; exact P.rot_one _ hx g

end TubedSection

end FurtherProofs.RationalSurgery.AlgebraicTopology
