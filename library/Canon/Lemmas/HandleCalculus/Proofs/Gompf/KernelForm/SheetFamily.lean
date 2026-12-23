/-
Disjoint sheets with handles for the triangles of a cycle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FibreHandles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HandleSheet
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HandleSpan
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.LinkForm
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Skeleton

/-!
# The sheets over the triangles of a cycle

Let `P` be the union of the triangles of a cycle modulo two in a closed four-manifold `N`, and `V`
an open neighbourhood of `P`.  Let a map be regular over the triangles and one to one over their
edges, and change it to a homeomorphism over the complement of `V`.  Then there are disjoint sheets
with handles for the triangles, and off these sheets and `V \ P` the map is one to one.

## Main results

* `HandleCalculus.Gompf.exists_sheetFamily`: the sheets.
-/

open Set Function Filter Topology Metric
open EulerVect (carrier coords mem_carrier mem_carrier_iff_pos mem_simplex_iff_carrier_subset
  continuous_coords coords_mem_stdSimplex)
open HandleCalculus.Wall (ClosedFour squash norm_squash_lt squashFactor_pos squash_zero
  squash_eq_zero_iff univBall_eq_squash)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-! ### Neighbourhoods of the open triangles -/

section Near

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {k : ℕ}

/-- The points that are nearer to a simplex than to the other simplices of its dimension. -/
def nearSet (s : T.Simplex k) : Set X :=
  {q | ∀ v ∈ s.1, ∀ w ∉ s.1, coords T q w < coords T q v}

/-- The set is open. -/
theorem isOpen_nearSet (s : T.Simplex k) : IsOpen (nearSet s) := by
  simp only [nearSet, ofPred_forall]
  exact isOpen_biInter_finset fun v _ => isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite
    fun _ => isOpen_lt ((continuous_apply w).comp continuous_coords)
      ((continuous_apply v).comp continuous_coords)

/-- The open simplex lies in the set. -/
theorem mem_nearSet {s : T.Simplex k} {q : X} (hq : carrier T q = s.1) : q ∈ nearSet s := by
  intro v hv w hw
  rw [← hq] at hv hw
  rw [not_not.1 (mt mem_carrier.2 hw)]
  exact mem_carrier_iff_pos.1 hv

/-- Two different simplices of the same dimension. -/
theorem exists_mem_notMem {s t : T.Simplex k} (h : s ≠ t) : ∃ v ∈ s.1, v ∉ t.1 := by
  by_contra! h1
  exact h (Subtype.ext (Finset.eq_of_subset_of_card_le h1 (by rw [s.2.2, t.2.2])))

/-- The sets of different simplices are disjoint. -/
theorem disjoint_nearSet {s t : T.Simplex k} (h : s ≠ t) : Disjoint (nearSet s) (nearSet t) := by
  obtain ⟨v, hv, hvt⟩ := exists_mem_notMem h
  obtain ⟨w, hw, hws⟩ := exists_mem_notMem h.symm
  exact Set.disjoint_left.2 fun q h1 h2 => lt_asymm (h1 v hv w hws) (h2 w hw v hvt)

/-- No other simplex of the same dimension meets the set. -/
theorem eq_of_mem_nearSet {s t : T.Simplex k} {q : X} (hq : q ∈ nearSet s)
    (ht : carrier T q ⊆ t.1) : t = s := by
  by_contra h
  obtain ⟨v, hv, hvs⟩ := exists_mem_notMem h
  obtain ⟨w, hw, hwt⟩ := exists_mem_notMem (Ne.symm h)
  have h1 := hq w hw v hvs
  rw [not_not.1 (mt mem_carrier.2 fun h2 => hwt (ht h2))] at h1
  exact h1.not_ge ((coords_mem_stdSimplex q).1 v)

end Near

/-! ### The sheet over a triangle -/

/-- The radial map onto a ball is an open embedding. -/
theorem isOpenEmbedding_squash {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ}
    (hr : 0 < r) : IsOpenEmbedding (squash r : E → E) := by
  rw [← funext (univBall_eq_squash (E := E) hr)]
  exact (OpenPartialHomeomorph.univBall (0 : E) r).isOpenEmbedding (by simp)

/-- **Thin tubes in a tube.**  An open neighbourhood of the zero section contains the image of an
open embedding that keeps the rays of the fibres. -/
theorem exists_thinTube {S E : Type*} [TopologicalSpace S] [T2Space S] [ParacompactSpace S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O : Set (S × E)} (hO : IsOpen O)
    (h0 : ∀ p, (p, (0 : E)) ∈ O) :
    ∃ k : S × E → E, IsOpenEmbedding (fun q : S × E => (q.1, k q)) ∧ (∀ q, (q.1, k q) ∈ O) ∧
      ∀ q, ∃ r : ℝ, 0 < r ∧ k q = r • q.2 := by
  obtain ⟨η, hη⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun p : S => {r : ℝ | 0 < r ∧ ∀ w : E, ‖w‖ < r → (p, w) ∈ O})
    (fun p => convex_iff_ordConnected.2 ⟨fun r hr r' hr' s hs =>
      ⟨hr.1.trans_le hs.1, fun w hw => hr'.2 w (hw.trans_le hs.2)⟩⟩) fun p => by
      have h1 := hO.mem_nhds (h0 p)
      rw [nhds_prod_eq, mem_prod_iff] at h1
      obtain ⟨A, hA, B, hB, hAB⟩ := h1
      obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
      exact ⟨r, eventually_of_mem hA fun p' hp' =>
        ⟨hr, fun w hw => hAB ⟨hp', hrB (mem_ball_zero_iff.2 hw)⟩⟩⟩
  let m : S × E ≃ₜ S × E :=
    { toFun := fun q => (q.1, η q.1 • q.2), invFun := fun q => (q.1, (η q.1)⁻¹ • q.2)
      left_inv := fun q => Prod.ext rfl (inv_smul_smul₀ (hη q.1).1.ne' _)
      right_inv := fun q => Prod.ext rfl (smul_inv_smul₀ (hη q.1).1.ne' _)
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_fst.prodMk
        (((η.continuous.comp continuous_fst).inv₀ fun q => (hη q.1).1.ne').smul continuous_snd) }
  refine ⟨fun q => η q.1 • squash 1 q.2, ?_, fun q => (hη q.1).2 _ ?_, fun q => ?_⟩
  · exact m.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap (isOpenEmbedding_squash one_pos))
  · rw [norm_smul, Real.norm_of_nonneg (hη q.1).1.le]
    exact mul_lt_of_lt_one_right (hη q.1).1 (norm_squash_lt one_pos _)
  · exact ⟨η q.1 * (1 / √(1 + ‖q.2‖ ^ 2)), mul_pos (hη q.1).1 (squashFactor_pos one_pos _),
      smul_smul _ _ _⟩

variable {M N : ClosedFour} {T : TriangulationB N.carrier}

/-- **The sheet over a triangle** in a neighbourhood of the open triangle. -/
theorem HasArf.exists_isHandleSheet (hT : T.IsOfClass (𝓡∂ 4) ∞) {s : T.Simplex 2}
    {f : C(M.carrier, N.carrier)} (hb : ∀ q, carrier T q ⊂ s.1 → IsStandardAt f q) {a : ZMod 2}
    (h : HasArf f (T.simplex s.1) a) {V : Set N.carrier} (hV : IsOpen V)
    (hsV : ∀ q, carrier T q = s.1 → q ∈ V) :
    ∃ (g : ℕ) (φ : CellModel 2 2 → N.carrier) (e : Fin g → HandleModel → M.carrier),
      IsHandleSheet f (T.simplex s.1)ᶜ φ e ∧ range φ ⊆ V ∧
      T.simplex s.1 ⊆ {q | IsStandardAt f q} ∪ range φ ∧
      a = ∑ i, tubeParity (firstTube (e i)) * tubeParity (secondTube (e i)) := by
  obtain ⟨φ, hφ, hφV, hφD, hs, -, S, _, _, _, _, o, t, ht, hti, hto, htr, ⟨δ, hδ, htf⟩, g, ε, hε,
    hF, ha⟩ := h.exists_fibreHandles hT hb hV hsV one_lt_two
  -- the tube over the disc of radius two
  let ψ : CellModel 2 2 → N.carrier := φ ∘ Prod.map (squash 2) id
  have hψ : IsOpenEmbedding ψ :=
    (hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective hφ.injective).comp
      ((isOpenEmbedding_squash two_pos).prodMap .id)
  have hψ0 : ψ '' {p | p.2 = 0} = φ '' {p | ‖p.1‖ < 2 ∧ p.2 = 0} := by
    ext y
    constructor
    · rintro ⟨p, hp : p.2 = 0, rfl⟩
      exact ⟨(squash 2 p.1, p.2), ⟨norm_squash_lt two_pos _, hp⟩, rfl⟩
    · rintro ⟨⟨x, w⟩, ⟨hx, rfl : w = 0⟩, rfl⟩
      obtain ⟨a, rfl⟩ := exists_squash_eq two_pos hx
      exact ⟨(a, 0), rfl, rfl⟩
  have hφψ : φ '' {p | ‖p.1‖ < 1 ∧ p.2 = 0} ⊆ ψ '' {p | p.2 = 0} :=
    (image_mono fun _ => And.imp_left (lt_trans · one_lt_two)).trans hψ0.ge
  have hte : IsOpenEmbedding t := ht.isLocalHomeomorph.isOpenEmbedding_of_injective hti
  have ht0 : IsEmbedding fun p => t (p, 0) := hte.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have := Manifold.metrizableSpace (𝓡∂ 4) M.carrier
  have := ht0.metrizableSpace
  let _ : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  have : PathConnectedSpace S := by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let E : S ≃ₜ ↥(f ⁻¹' (ψ '' {p | p.2 = 0})) :=
    ht0.toHomeomorph.trans (.setCongr (htr.trans (congrArg _ hψ0.symm)))
  have hE : ∀ p, (E p : M.carrier) = t (p, 0) := fun _ => rfl
  have hfψ : ∀ p, f (t (p, 0)) ∈ range ψ := fun p => image_subset_range _ _ (E p).2
  have hψt : ∀ q : S × EuclideanSpace ℝ (Fin 2), f (t q) ∈ range ψ →
      ∃ x, f (t q) = ψ (x, squash δ q.2) := fun q ⟨p, hp⟩ => by
    obtain ⟨x, hx⟩ := htf q.1 q.2
    have h1 := hφ.injective (show φ (squash 2 p.1, p.2) = _ from hp.trans hx)
    exact ⟨p.1, hp.symm.trans (congrArg ψ (Prod.ext rfl (Prod.ext_iff.1 h1).2))⟩
  have hψn : ∀ p, ∀ᶠ q in 𝓝 (p, 0), ∃ x, f (t q) = ψ (x, squash δ q.2) := fun p =>
    eventually_of_mem (((hψ.isOpen_range.preimage f.continuous).preimage hte.continuous).mem_nhds
      (hfψ p)) hψt
  obtain ⟨k, hk, hkO, hkr⟩ := exists_thinTube
    ((hψ.isOpen_range.preimage f.continuous).preimage hte.continuous) hfψ
  -- the handles
  have he : ∀ i, ∀ p ∈ wedge, ContinuousAt (fun q : HandleModel => (ε i q.1, q.2)) (p, 0) :=
    fun i p hp => ((hε.isLocalDiffeomorphAt i p hp).contMDiffAt.continuousAt.comp
      (f := Prod.fst) (x := ((p, 0) : HandleModel)) continuousAt_fst).prodMk continuousAt_snd
  have hH : ∀ i, IsHandle f (T.simplex s.1) fun q => t (ε i q.1, q.2) := fun i =>
    { isLocalDiffeomorphAt p hp := ((hε.isLocalDiffeomorphAt i p hp).prodMap
        ((Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph 0)).comp _ _
          (ht _)
      preservesAt p hp := (hto _).comp ((hε.preservesAt i p hp).prodMap
        ((Manifold.Orientation.euclidean 2).preservesAt_id 0)
        ((hε.isLocalDiffeomorphAt i p hp).mdifferentiableAt (by simp)) mdifferentiableAt_id)
          ((ht _).mdifferentiableAt (by simp)) (((hε.isLocalDiffeomorphAt i p hp).mdifferentiableAt
            (by simp)).prodMap mdifferentiableAt_id)
      injOn p hp q hq hpq := hε.injOn i hp hq (congrArg Prod.fst (hti hpq))
      exists_tube := ⟨_, hφ.thin_normal hδ, fun p => (hφD _).trans (squash_eq_zero_iff hδ),
        fun p hp => .of_forall fun q => htf _ _⟩ }
  have hd : Pairwise fun i j => Disjoint ((fun p => t (ε i p, 0)) '' wedge)
      ((fun p => t (ε j p, 0)) '' wedge) := fun i j hij => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    exact Set.disjoint_left.1 (hε.disjoint hij) ⟨p, hp, rfl⟩ ⟨q, hq, congrArg Prod.fst (hti hpq)⟩
  refine ⟨g, ψ, fun i q => t (ε i q.1, q.2), ⟨hψ, fun p => not_congr (hφD _), ?_, ?_,
    fun i => (hH i).isLocalDiffeomorphAt, fun i => (hH i).preservesAt, fun i => (hH i).injOn, hd,
    ⟨δ, hδ, fun i p hp => (he i p hp).eventually (hψn _)⟩, fun A _ => ?_⟩,
    (range_comp_subset_range _ _).trans hφV, hs.trans (union_subset_union_right _ ?_), ha⟩
  · exact isPathConnected_iff_pathConnectedSpace.2 (E.surjective.pathConnectedSpace E.continuous)
  · refine ⟨fun q => t (E.symm q.1, k (E.symm q.1, q.2)), ?_, fun p => ?_, fun p v => ?_⟩
    · exact (hte.comp hk).comp (E.symm.isOpenEmbedding.prodMap .id)
    · obtain ⟨r, -, hr⟩ := hkr (E.symm p, 0)
      simp only [hr, smul_zero]
      rw [← hE, E.apply_symm_apply]
    · obtain ⟨x, hx⟩ := hψt _ (hkO (E.symm p, v))
      obtain ⟨r, hr, hr'⟩ := hkr (E.symm p, v)
      refine ⟨x, _, mul_pos (squashFactor_pos hδ (k (E.symm p, v))) hr, hx.trans ?_⟩
      rw [mul_smul, ← hr']
      rfl
  · have := contractibleSpace_simplex T s.2.1
    have h1 : (φ ∘ Prod.map (squash 2) (squash δ)) '' {p | p.2 = 0} = ψ '' {p | p.2 = 0} :=
      image_congr fun p (hp : p.2 = 0) => congrArg φ (Prod.ext rfl (by simp [hp, squash_zero]))
    have h2 : ∀ p : S, f (t (p, 0)) ∈ (φ ∘ Prod.map (squash 2) (squash δ)) '' {p | p.2 = 0} :=
      fun p => h1.ge (E p).2
    rw [← h1]
    exact exists_iSup_range_pushHomology_eq_top A hF hH hd (hφ.thin two_pos hδ)
      (fun p => (hφD _).trans (squash_eq_zero_iff hδ)) (fun q hq hq' => (hs hq).resolve_right
        fun h => hq' (image_subset_range _ _ (h1.ge (hφψ h)))) fun i p _ =>
          image_subset_range _ _ (h2 _)
  · exact fun q hq => image_subset_range _ _ (hφψ hq)

/-- **The sheets over the triangles of a cycle.**  The map `F` is `G` near the triangles, and the
homeomorphism `h` near the complement of `V`. -/
theorem exists_sheetFamily (hT : T.IsOfClass (𝓡∂ 4) ∞) {h : M.carrier ≃ₜ N.carrier}
    {z : T.Simplex 2 → ZMod 2} {V : Set N.carrier} (hV : IsOpen V) (hzV : cycleBody z ⊆ V)
    {G F : C(M.carrier, N.carrier)} (hG : IsStandardOver G (skeleton T 2))
    {o : T.Simplex 2 → ZMod 2} (ho : ∀ s, HasArf G (T.simplex s.1) (o s)) {U U' : Set N.carrier}
    (hU : IsOpen U) (hzU : cycleBody z ⊆ U) (hFG : ∀ x, F x ∈ U ↔ G x ∈ U)
    (hFG' : ∀ x, G x ∈ U → F x = G x) (hU' : IsOpen U') (hVU' : Vᶜ ⊆ U')
    (hFh : ∀ x, F x ∈ U' ↔ h x ∈ U') (hFh' : ∀ x, h x ∈ U' → F x = h x) :
    ∃ (g : {s // z s ≠ 0} → ℕ) (φ : {s // z s ≠ 0} → CellModel 2 2 → N.carrier)
      (e : ∀ s, Fin (g s) → HandleModel → M.carrier),
      (∀ s, IsHandleSheet F (V \ cycleBody z) (φ s) (e s)) ∧ (∀ s, range (φ s) ⊆ V) ∧
      (Pairwise fun s t => Disjoint (range (φ s)) (range (φ t))) ∧
      (∀ s, o s.1 = ∑ i, tubeParity (firstTube (e s i)) * tubeParity (secondTube (e s i))) ∧
      ∀ q ∉ V \ cycleBody z, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, F x = q' := by
  have hb : ∀ s : T.Simplex 2, ∀ q, carrier T q ⊂ s.1 → IsStandardAt G q := fun s q hq =>
    hG q (by
      have h1 := Finset.card_lt_card hq
      rw [s.2.2] at h1
      exact Nat.lt_succ_iff.1 h1)
  choose g φ e hs hφ hφs he using fun s : {s // z s ≠ 0} =>
    (ho s.1).exists_isHandleSheet hT (hb s.1) (V := nearSet s.1 ∩ (U ∩ V))
      ((isOpen_nearSet s.1).inter (hU.inter hV)) fun q hq => ⟨mem_nearSet hq,
        hzU ⟨s.1, s.2, hq.le⟩, hzV ⟨s.1, s.2, hq.le⟩⟩
  refine ⟨g, φ, e, fun s => ?_, fun s q hq => (hφ s hq).2.2, fun s t hst => ?_, he, fun q hq => ?_⟩
  · refine (hs s).comp (σ := id) (hs s).isOpenEmbedding (fun p => ?_) (fun x _ =>
      (Diffeomorph.refl (𝓡∂ 4) M.carrier ∞).isLocalDiffeomorph x) (fun x _ =>
        M.orientation.preservesAt_id x) ?_ fun x p hx => ?_
    · refine Iff.trans ⟨fun h1 h2 => h1.2 ⟨s.1, s.2, mem_simplex_iff_carrier_subset.1 h2⟩,
        fun h1 => ⟨(hφ s (mem_range_self p)).2.2, fun ⟨t, ht, htp⟩ => h1 ?_⟩⟩ ((hs s).mem_iff p)
      rw [eq_of_mem_nearSet (hφ s (mem_range_self p)).1 htp] at htp
      exact mem_simplex_iff_carrier_subset.2 htp
    · have h1 : G ⁻¹' range (φ s) = F ⁻¹' range (φ s) := by
        ext x
        constructor
        · intro hx
          rwa [mem_preimage, hFG' x (hφ s hx).2.1]
        · intro hx
          rwa [mem_preimage, ← hFG' x ((hFG x).1 (hφ s hx).2.1)]
      rw [h1]
      exact bijOn_id _
    · exact (hFG' x (hx ▸ (hφ s (mem_range_self p)).2.1)).trans hx
  · exact (disjoint_nearSet fun h => hst (Subtype.ext h)).mono (fun q hq => (hφ s hq).1)
      fun q hq => (hφ t hq).1
  by_cases hqV : q ∈ V
  · obtain ⟨s, hs, hqs⟩ := not_not.1 fun h => hq ⟨hqV, h⟩
    refine ((hφs ⟨s, hs⟩ (mem_simplex_iff_carrier_subset.2 hqs)).symm.imp (fun h => ⟨_, h⟩)
      fun h => ?_)
    filter_upwards [h.eventually_existsUnique G.continuous, hU.mem_nhds (hzU ⟨s, hs, hqs⟩)]
      with q' ⟨y, hy, hy'⟩ hq'
    refine ⟨y, (hFG' y (hy.symm ▸ hq')).trans hy, fun x hx => hy' x ?_⟩
    exact (hFG' x ((hFG x).1 (show F x ∈ U from hx.symm ▸ hq'))).symm.trans hx
  · right
    filter_upwards [hU'.mem_nhds (hVU' hqV)] with q' hq'
    have h₀ : h (h.symm q') ∈ U' := (h.apply_symm_apply q').symm ▸ hq'
    refine ⟨h.symm q', (hFh' _ h₀).trans (h.apply_symm_apply q'), fun y hy => ?_⟩
    have hy' := (hFh y).1 (show F y ∈ U' from hy.symm ▸ hq')
    rw [← hy, hFh' y hy', h.symm_apply_apply]

end HandleCalculus.Gompf
