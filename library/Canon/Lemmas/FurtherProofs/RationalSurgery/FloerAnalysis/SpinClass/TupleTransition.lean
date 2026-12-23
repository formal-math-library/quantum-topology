/-
Two tuples of one class give a function whose logarithms jump as the tuples.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.BandEdges
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.FieldIndependence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TransitionLogs

/-!
# The transition of two tuples

Let two tuples of crossings of a diagram on a Riemann surface have one class, for any compatible
fields and balls.  Homotopic lifts of the two fields over either handlebody, compared along the
segments between the fields on the surface, give a function off the crossings with logarithms off
the lower and off the upper circles, which turns round each crossing the difference of the two
tuples there, up to one sign.

## Main results

* `FloerAnalysis.SpinClass.exists_transition_logs`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree EulerVect HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery
open Classical in
/-- An injective tuple counts each of its points once. -/
theorem count_points_mk {S : Type*} [TopologicalSpace S] {d : ℕ} {x : Fin d → S} (hx : Injective x)
    (p : S) : ((SymmetricProductSpace.points (SymmetricProductSpace.mk x)).count p : ℤ) =
      if p ∈ range x then 1 else 0 := by
  rw [SymmetricProductSpace.points_mk]
  split_ifs with h
  · rw [Multiset.count_eq_one_of_mem]
    · simp
    · exact Multiset.coe_nodup.2 (List.nodup_ofFn.2 hx)
    · simpa [mem_range] using h
  · rw [Multiset.count_eq_zero_of_notMem]
    · simp
    · simpa [mem_range] using h

/-- A compact set less traces of open sets is compact. -/
theorem isCompact_sdiff_traces {X κ : Type*} [TopologicalSpace X] {K O U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (hO : O = U ∩ K) {B W : κ → Set X} (hW : ∀ k, IsOpen (W k))
    (hB : ∀ k, B k = W k ∩ K) (q : κ → Prop) :
    IsCompact (K \ (O ∪ ⋃ k, ⋃ _ : q k, B k)) := by
  have e : K \ (O ∪ ⋃ k, ⋃ _ : q k, B k) = K \ (U ∪ ⋃ k, ⋃ _ : q k, W k) := by
    refine Set.ext fun r => ⟨fun h => ⟨h.1, fun h' => h.2 (h'.imp (fun h' => hO ▸ ⟨h', h.1⟩) ?_)⟩,
      fun h => ⟨h.1, fun h' => h.2 (h'.imp (fun h' => (hO ▸ h' : r ∈ U ∩ K).1)
        fun h' => iUnion₂_mono (fun k _ => (hB k).le.trans inter_subset_left) h')⟩⟩
    intro h'
    obtain ⟨k, hk, hr⟩ := mem_iUnion₂.1 h'
    exact mem_iUnion₂.2 ⟨k, hk, hB k ▸ ⟨hr, h.1⟩⟩
  rw [e]
  exact hK.diff (hU.union (isOpen_iUnion fun k => isOpen_iUnion fun _ => hW k))

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {g : ℕ} {H₁ H₂ : Set M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [PreconnectedSpace S]
  {ι : S → M}

open Classical in
/-- **The transition.**  Two tuples of one class have a function off the crossings with logarithms
off either family which turns their difference round each crossing. -/
theorem exists_transition_logs
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : H₁ ∪ H₂ = univ)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ q, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι q)) (hrange : range ι = H₁ ∩ H₂)
    {a b : Fin g → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {z : S} (hza : ∀ i, z ∉ range (a i)) (hzb : ∀ i, z ∉ range (b i))
    {w w' v v' : ∀ q : M, TangentSpace (𝓡 3) q}
    (hw : IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w)
    (hw' : IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w')
    {x y : Fin g → S} (σx τx σy τy : Equiv.Perm (Fin g)) (hxa : ∀ k, x k ∈ range (a (σx k)))
    (hxb : ∀ k, x k ∈ range (b (τx k))) (hya : ∀ k, y k ∈ range (a (σy k)))
    (hyb : ∀ k, y k ∈ range (b (τy k)))
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    (hbx : SpinBalls.IsBallChange w (ι z) (ι ∘ x) v)
    (hby : SpinBalls.IsBallChange w' (ι z) (ι ∘ y) v')
    (hcl : Manifold.VectorFieldClass.mk v hv = Manifold.VectorFieldClass.mk v' hv') :
    ∃ (h lA lB : S → ℂ) (o : ℤ), (o = 1 ∨ o = -1) ∧
      ContinuousOn lA (⋃ k, range (a k))ᶜ ∧
      (∀ p ∉ ⋃ k, range (a k), Complex.exp (lA p) = h p) ∧
      ContinuousOn lB (⋃ k, range (b k))ᶜ ∧
      (∀ p ∉ ⋃ k, range (b k), Complex.exp (lB p) = h p) ∧
      ∀ p ∈ (⋃ k, range (a k)) ∩ ⋃ k, range (b k), ∀ Ψ : OpenPartialHomeomorph S ℂ,
        IsStraightening 1 p Ψ →
        (∀ q ∈ Ψ.source, (q ∈ ⋃ k, range (a k)) ↔ (Ψ q).im = 0) →
        (∀ q ∈ Ψ.source, (q ∈ ⋃ k, range (b k)) ↔ (Ψ q).re = 0) →
        Winds (fun θ => h (Ψ.symm ((1 + Complex.I) / 2 * rim θ)))
          (o * (((SymmetricProductSpace.points (SymmetricProductSpace.mk x)).count p : ℤ) -
            (SymmetricProductSpace.points (SymmetricProductSpace.mk y)).count p)) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  have : T2Space S := hemb.t2Space
  have : Nonempty S := ⟨z⟩
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨F', hFb', hFl', hFc'⟩ := exists_lowerFlow hw' hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  obtain ⟨G', hGb', hGl', hGc'⟩ := exists_lowerFlow (isCompatibleField_neg hw')
    ((union_comm _ _).trans hH)
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  have hlev' : F'.level = F.level := hFl'.trans hFl.symm
  have hlevG' : G'.level = F.level := (hGl'.trans hGl.symm).trans hlev
  set L := frameMap he
  set L₂ : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ := fun q => -L q
  have hLi : ∀ q, Injective (L q) := injective_frameMap he
  have hLc : Continuous fun p : TangentBundle (𝓡 3) M => L p.1 p.2 := continuous_frameMap he
  have hL₂ : ∀ q (u : TangentSpace (𝓡 3) q), L₂ q (-u) = L q u := fun q u => by simp [L₂]
  have hιl : range ι = F.level := hrange.trans hFl.symm
  have hlevel : ∀ q, ι q ∈ F.level := fun q => hιl.le (mem_range_self q)
  have hCa : ∀ i q, ι q ∈ F.circle i ↔ q ∈ range (a i) := fun i q => by
    rw [hFc i, range_comp, hemb.injective.mem_set_image]
  have hCb : ∀ i q, ι q ∈ G.circle i ↔ q ∈ range (b i) := fun i q => by
    rw [hGc i, range_comp, hemb.injective.mem_set_image]
  have hciF : ∀ i, F.circle i = F'.circle i := fun i => (hFc i).trans (hFc' i).symm
  have hciG : ∀ i, G.circle i = G'.circle i := fun i => (hGc i).trans (hGc' i).symm
  have hCF : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hCG : ∀ i, IsCompact (G.circle i) := fun i =>
    hGc i ▸ isCompact_range (hemb.continuous.comp (hb.continuous i))
  have hneF : ∀ i, (F.circle i).Nonempty := fun i => hFc i ▸ range_nonempty _
  have hneG : ∀ i, (G.circle i).Nonempty := fun i => hGc i ▸ range_nonempty _
  -- separated circles and bands
  obtain ⟨V, hVo, hCV, hVz, hVd⟩ := exists_pairwise_separated hCF (isCompact_singleton (x := ι z))
    (fun i j hij => disjoint_left.2 fun q hqi hqj =>
      hij (F.injective (tendsto_nhds_unique hqi.2 hqj.2)))
    fun i => disjoint_singleton_right.2 (mt (hCa i z).1 (hza i))
  obtain ⟨W, hWo, hCW, hWz, hWd⟩ := exists_pairwise_separated hCG (isCompact_singleton (x := ι z))
    (fun i j hij => disjoint_left.2 fun q hqi hqj =>
      hij (G.injective (tendsto_nhds_unique hqi.2 hqj.2)))
    fun i => disjoint_singleton_right.2 (mt (hCb i z).1 (hzb i))
  obtain ⟨R, ε, K₁, K₁', hB⟩ := F.exists_band_edges F' (hFb.trans hFb'.symm) hlev'.symm hciF hCF
    hneF L hLc hLi hVo hCV
  choose hR hε0 hε hcr hinj hbV hK₁c hK₁'c hK₁ hK₁' hK₁cap hedge hedge0 using hB
  obtain ⟨R', ε', J, J', hB'⟩ := F'.exists_band_edges F' rfl rfl (fun i => rfl)
    (fun i => hciF i ▸ hCF i) (fun i => hciF i ▸ hneF i) L hLc hLi hVo fun i => hciF i ▸ hCV i
  choose hR' hε'0 hε' hcr' hinj' hbV' hJc _hJ'c hJ _hJ' hJcap _hedge' _hedge'0 using hB'
  obtain ⟨R₂, ε₂, K₂, K₂', hB₂⟩ := G.exists_band_edges G' (hGb.trans hGb'.symm)
    (hlev.trans hlevG'.symm) hciG hCG hneG L₂ hLc.neg (fun q => neg_injective.comp (hLi q)) hWo hCW
  choose hR₂ hε₂0 hε₂ hcr₂ hinj₂ hbW hK₂c hK₂'c hK₂ hK₂' _hK₂cap hedge₂ hedge₂0 using hB₂
  have hd3 : ∀ (H : ∀ i, 0 < ε i), ∀ i, IsCompact (F.band i (R i) (ε i)) := fun H i =>
    (LowerFlow.exists_band_disc F i (hR i) (H i) (hε i) (hcr i) (hinj i) (θ₀ := 0) one_pos
      (by linarith [Real.pi_gt_three])).1
  have hbc : ∀ i, IsCompact (F.band i (R i) (ε i)) := hd3 hε0
  have hbc' : ∀ i, IsCompact (F'.band i (R' i) (ε' i)) := fun i =>
    (LowerFlow.exists_band_disc F' i (hR' i) (hε'0 i) (hε' i) (hcr' i) (hinj' i) (θ₀ := 0) one_pos
      (by linarith [Real.pi_gt_three])).1
  have hbc₂ : ∀ i, IsCompact (G.band i (R₂ i) (ε₂ i)) := fun i =>
    (LowerFlow.exists_band_disc G i (hR₂ i) (hε₂0 i) (hε₂ i) (hcr₂ i) (hinj₂ i) (θ₀ := 0) one_pos
      (by linarith [Real.pi_gt_three])).1
  have hrim : ∀ i, ∃ U, IsOpen U ∧ (∀ θ, F.annulus i (R i) (0, θ) ∈ U) ∧
      ∀ δ, |δ| = ε i → ∀ θ, F.annulus i (R i) (δ, θ) ∈ F.band i (R i) (ε i) \ U := fun i => by
    obtain ⟨-, hbl, ⟨U, hU, hUe⟩, h0, -, -, -, hed, -⟩ :=
      LowerFlow.exists_band_disc F i (hR i) (hε0 i) (hε i) (hcr i) (hinj i) (θ₀ := 0) one_pos
        (by linarith [Real.pi_gt_three])
    exact ⟨U, hU, fun θ => (hUe ▸ h0 θ : _ ∈ U ∩ F.level).1, fun δ hδ θ => ⟨(hed δ hδ θ).1,
      fun h => (hed δ hδ θ).2 (hUe ▸ ⟨h, hbl (hed δ hδ θ).1⟩)⟩⟩
  choose U hUo hU0 hUed using hrim
  have hrim₂ : ∀ i, ∃ U, IsOpen U ∧ (∀ θ, G.annulus i (R₂ i) (0, θ) ∈ U) ∧
      ∀ δ, |δ| = ε₂ i → ∀ θ, G.annulus i (R₂ i) (δ, θ) ∈ G.band i (R₂ i) (ε₂ i) \ U := fun i => by
    obtain ⟨-, hbl, ⟨U, hU, hUe⟩, h0, -, -, -, hed, -⟩ :=
      LowerFlow.exists_band_disc G i (hR₂ i) (hε₂0 i) (hε₂ i) (hcr₂ i) (hinj₂ i) (θ₀ := 0) one_pos
        (by linarith [Real.pi_gt_three])
    exact ⟨U, hU, fun θ => (hUe ▸ h0 θ : _ ∈ U ∩ G.level).1, fun δ hδ θ => ⟨(hed δ hδ θ).1,
      fun h => (hed δ hδ θ).2 (hUe ▸ ⟨h, hbl (hed δ hδ θ).1⟩)⟩⟩
  choose U₂ hU₂o hU₂0 hU₂ed using hrim₂
  -- the crossings
  set X : Set S := (⋃ i, range (a i)) ∩ ⋃ i, range (b i) with hX
  have : Finite ↥X := (finite_curves_inter ha hb hab).to_subtype
  have hia : ∀ p : ↥X, ∃ i, (p : S) ∈ range (a i) := fun p => mem_iUnion.1 p.2.1
  have hib : ∀ p : ↥X, ∃ j, (p : S) ∈ range (b j) := fun p => mem_iUnion.1 p.2.2
  choose ia hia using hia
  choose ib hib using hib
  have hxX : ∀ k, x k ∈ X := fun k =>
    ⟨mem_iUnion.2 ⟨_, hxa k⟩, mem_iUnion.2 ⟨_, hxb k⟩⟩
  have hyX : ∀ k, y k ∈ X := fun k =>
    ⟨mem_iUnion.2 ⟨_, hya k⟩, mem_iUnion.2 ⟨_, hyb k⟩⟩
  have hia' : ∀ (p : ↥X) i, (p : S) ∈ range (a i) → ia p = i := fun p i hi =>
    not_ne_iff.1 fun hne => disjoint_left.1 (ha.disjoint hne) (hia p) hi
  set avoid : Set M := (⋃ i, F.band i (R i) (ε i) \ U i) ∪ (⋃ i, G.band i (R₂ i) (ε₂ i) \ U₂ i) ∪
    {ι z}
  have havoid : IsCompact avoid := ((isCompact_iUnion fun i => (hbc i).diff (hUo i)).union
    (isCompact_iUnion fun i => (hbc₂ i).diff (hU₂o i))).union isCompact_singleton
  have hpav : ∀ p : ↥X, ι p ∉ avoid := fun p => by
    rintro ((h | h) | h)
    · obtain ⟨i, hi, hiU⟩ := mem_iUnion.1 h
      have hc := (hCa (ia p) p).2 (hia p)
      have ei : i = ia p := not_ne_iff.1 fun hne =>
        disjoint_left.1 (hVd hne) (hbV i hi) (hCV _ hc)
      obtain ⟨θ, hθ⟩ := (LowerFlow.mem_circle_iff (hR _) (hCF _) (hneF _)).1 hc
      exact hiU (ei ▸ hθ ▸ hU0 (ia p) θ)
    · obtain ⟨i, hi, hiU⟩ := mem_iUnion.1 h
      have hc := (hCb (ib p) p).2 (hib p)
      have ei : i = ib p := not_ne_iff.1 fun hne =>
        disjoint_left.1 (hWd hne) (hbW i hi) (hCW _ hc)
      obtain ⟨θ, hθ⟩ := (LowerFlow.mem_circle_iff (hR₂ _) (hCG _) (hneG _)).1 hc
      exact hiU (ei ▸ hθ ▸ hU₂0 (ib p) θ)
    · exact hza (ia p) (hemb.injective h ▸ hia p)
  obtain ⟨Up, hUpo, hpUp, hUpav, hUpd⟩ := exists_pairwise_separated
    (C := fun p : ↥X => ({ι p} : Set M)) (fun _ => isCompact_singleton) havoid
    (fun p q hpq => disjoint_singleton.2 fun e => hpq (Subtype.ext (hemb.injective e)))
    fun p => disjoint_singleton_left.2 (hpav p)
  -- discs about the crossings
  set u₀ : ↥X → ℂ := fun p => chartAt ℂ (p : S) (p : S)
  set j : ↥X → ℂ → M := fun p u => ι ((chartAt ℂ (p : S)).symm u) with hj
  have hju : ∀ p, j p (u₀ p) = ι p := fun p =>
    congrArg ι ((chartAt ℂ (p : S)).left_inv (mem_chart_source ℂ _))
  have hnbhd : ∀ p : ↥X, ∀ᶠ u in 𝓝 (u₀ p), u ∈ (chartAt ℂ (p : S)).target ∧
      j p u ∈ Up p ∩ V (ia p) := fun p => by
    have hu := mem_chart_target ℂ (p : S)
    refine (eventually_mem_set.2 ((chartAt ℂ (p : S)).open_target.mem_nhds hu)).and
      ((hemb.continuous.continuousAt.comp ((chartAt ℂ (p : S)).continuousAt_symm hu)).eventually
        (((hUpo p).inter (hVo _)).mem_nhds ?_))
    show j p (u₀ p) ∈ _
    rw [hju]
    exact ⟨hpUp p rfl, hCV _ ((hCa _ _).2 (hia p))⟩
  choose r hr hrsub using fun p => Metric.eventually_nhds_iff.1 (hnbhd p)
  set ρ₁ : ↥X → ℝ := fun p => r p / 2
  have hρ₁ : ∀ p, 0 < ρ₁ p := fun p => half_pos (hr p)
  set Dd : ↥X → Set M := fun p => j p '' closedBall (u₀ p) (ρ₁ p)
  have hball : ∀ p, ∀ u ∈ closedBall (u₀ p) (ρ₁ p),
      u ∈ (chartAt ℂ (p : S)).target ∧ j p u ∈ Up p ∩ V (ia p) :=
    fun p u hu => hrsub p (lt_of_le_of_lt (mem_closedBall.1 hu) (half_lt_self (hr p)))
  have hDdUp : ∀ p, Dd p ⊆ Up p ∩ V (ia p) := fun p => image_subset_iff.2 fun u hu =>
    (hball p u hu).2
  have hjc : ∀ p, ContinuousOn (j p) (closedBall (u₀ p) (ρ₁ p)) := fun p =>
    hemb.continuous.comp_continuousOn
      ((chartAt ℂ (p : S)).continuousOn_symm.mono fun u hu => (hball p u hu).1)
  have hDdc : ∀ p, IsCompact (Dd p) := fun p =>
    (isCompact_closedBall _ _).image_of_continuousOn (hjc p)
  have hDdd : Pairwise fun p q => Disjoint (Dd p) (Dd q) := fun p q hpq =>
    (hUpd hpq).mono (fun m hm => (hDdUp p hm).1) fun m hm => (hDdUp q hm).1
  have hjinj : ∀ p, InjOn (j p) (closedBall (u₀ p) (ρ₁ p)) := fun p u hu u' hu' e =>
    (chartAt ℂ (p : S)).symm.injOn (hball p u hu).1 (hball p u' hu').1 (hemb.injective e)
  -- the sign of the fields at the surface
  have hw0 : ∀ q ∈ F.level, w q ≠ 0 := fun q hq => F.ne_zero_of_level hq
  have hw'0 : ∀ q ∈ F.level, w' q ≠ 0 := fun q hq => F'.ne_zero_of_level (hlev'.ge hq)
  have hfc : ∀ q, F'.f (ι q) = F'.c := fun q => hlev'.ge (hlevel q)
  have hpos : ∀ q, 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f (ι q) (w (ι q))) := fun q =>
    F.increasing_level F' (hFb.trans hFb'.symm) hlev'.symm (hlevel q)
  have hpos' : ∀ q, 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f (ι q) (w' (ι q))) := fun q =>
    F'.increasing _ (hw'0 _ (hlevel q))
  obtain ⟨o, ho, hside⟩ := exists_surfaceSign (L := L) hι hdι hLc hLi F'.f_smooth hfc
    (continuous_frame hLc hw.1.continuous) fun q => (hpos q).ne'
  have hside' : ∀ (p₀ : S), ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (o : ℝ) * surfaceTriple ι L w' (chartAt ℂ p₀) u := fun p₀ u hu => by
    have h1 := hside p₀ u hu
    have h2 := surfaceTriple_mul_pos (L := L) hι hdι hLi F'.f_smooth hfc hpos hpos' p₀ hu
    have h3 := mul_pos h1 h2
    nlinarith [mul_self_pos.2 (show surfaceTriple ι L w (chartAt ℂ p₀) u ≠ 0 from
      fun e => by simp [e] at h1)]
  -- the radii
  have hcrossF : ∀ p : ↥X, ∃ θ, F.annulus (ia p) (R (ia p)) (0, θ) = ι p := fun p =>
    (LowerFlow.mem_circle_iff (hR _) (hCF _) (hneF _)).1 ((hCa _ _).2 (hia p))
  have hcrossF' : ∀ p : ↥X, ∃ θ, F'.annulus (ia p) (R' (ia p)) (0, θ) = ι p := fun p =>
    (LowerFlow.mem_circle_iff (hR' _) (hciF _ ▸ hCF _) (hciF _ ▸ hneF _)).1
      (hciF _ ▸ (hCa _ _).2 (hia p))
  choose θF hθF using hcrossF
  choose θF' hθF' using hcrossF'
  choose ρF hρF hρFlt hturnF using fun p : ↥X => LowerFlow.winds_factor_crossing (L := L) hι hemb
    hdι hιl (hR (ia p)) (hε _) (hcr _) hLc hLi (hε0 _) (hinj _) ho hside (hθF p) (hρ₁ p)
    fun u hu => (hball p u hu).1
  choose ρF' hρF' hρF'lt hturnF' using fun p : ↥X => LowerFlow.winds_factor_crossing (L := L) hι
    hemb hdι (hιl.trans hlev'.symm) (hR' (ia p)) (hε' _) (hcr' _) hLc hLi (hε'0 _) (hinj' _) ho
    hside' (hθF' p) (hρ₁ p) fun u hu => (hball p u hu).1
  set ρ : ↥X → ℝ := fun p => min (ρF p) (ρF' p)
  have hρ : ∀ p, 0 < ρ p := fun p => lt_min (hρF p) (hρF' p)
  have hρρ : ∀ p, ρ p < ρ₁ p := fun p => (min_le_left _ _).trans_lt (hρFlt p)
  set Bo : ↥X → Set M := fun p => j p '' ball (u₀ p) (ρ p)
  have hBD : ∀ p, Bo p ⊆ Dd p := fun p =>
    image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (hρρ p).le))
  have hBo : ∀ p, ∃ O, IsOpen O ∧ Bo p = O ∩ F.level := fun p => by
    have ho' : IsOpen ((chartAt ℂ (p : S)).symm '' ball (u₀ p) (ρ p)) :=
      (chartAt ℂ (p : S)).isOpen_image_symm_of_subset_target isOpen_ball fun u hu =>
        (hball p u (closedBall_subset_closedBall (hρρ p).le (ball_subset_closedBall hu))).1
    obtain ⟨O, hO, e⟩ := hemb.isInducing.isOpen_iff.1 ho'
    refine ⟨O, hO, ?_⟩
    rw [← hιl, ← image_preimage_eq_inter_range, e, image_image]
  choose Ob hObo hObe using hBo
  -- the disc at the base point
  have hzD : ∀ p, ι z ∉ Dd p := fun p h =>
    disjoint_left.1 (hUpav p) (hDdUp p h).1 (Or.inr rfl)
  obtain ⟨O₀, D₀, hzO, hOD₀, hD₀, hD₀c, ⟨Oz, hOzo, hOze⟩, -, -, -, hext⟩ :=
    F.exists_sourceDisc (hlevel z)
      ((F.tendsto_atBot_of_level (hlevel z)).resolve_right fun ⟨i, hi⟩ => hza i ((hCa i z).1 hi))
      (V := ((⋃ i, F.band i (R i) (ε i)) ∪ (⋃ i, F'.band i (R' i) (ε' i)) ∪
        (⋃ i, G.band i (R₂ i) (ε₂ i)) ∪ ⋃ p, Dd p)ᶜ)
      ((((isCompact_iUnion hbc).union (isCompact_iUnion hbc')).union (isCompact_iUnion hbc₂)).union
        (isCompact_iUnion hDdc)).isClosed.isOpen_compl (by
      rintro (((h | h) | h) | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exacts [disjoint_left.1 (hVz i) (hbV i hi) rfl, disjoint_left.1 (hVz i) (hbV' i hi) rfl,
        disjoint_left.1 (hWz i) (hbW i hi) rfl, hzD i hi])
  have hD₀b : ∀ q ∈ D₀, (∀ i, q ∉ F.band i (R i) (ε i)) ∧ (∀ i, q ∉ F'.band i (R' i) (ε' i)) ∧
      (∀ i, q ∉ G.band i (R₂ i) (ε₂ i)) ∧ ∀ p, q ∉ Dd p := fun q hq =>
    ⟨fun i h => (hD₀ hq).2 (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, h⟩)))),
      fun i h => (hD₀ hq).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, h⟩)))),
      fun i h => (hD₀ hq).2 (Or.inl (Or.inr (mem_iUnion.2 ⟨i, h⟩))),
      fun p h => (hD₀ hq).2 (Or.inr (mem_iUnion.2 ⟨p, h⟩))⟩
  -- the surface less discs
  set Pt : Set S → Set M := fun T => F.level \ (O₀ ∪ ⋃ p : ↥X, ⋃ _ : (p : S) ∈ T, Bo p)
  have hPtc : ∀ T, IsCompact (Pt T) := fun T =>
    isCompact_sdiff_traces F.isClosed_level.isCompact hOzo hOze hObo hObe fun p => (p : S) ∈ T
  set P := Pt univ with hPdef
  have hPsub : ∀ T, P ⊆ Pt T := fun T => sdiff_subset_sdiff_right (union_subset_union_right O₀
    (iUnion_mono fun p => iUnion_subset fun _ =>
      subset_iUnion (fun _ : (p : S) ∈ univ => Bo p) (mem_univ _)))
  have hPl : ∀ T, Pt T ⊆ F.level := fun T q hq => hq.1
  have hnotDd : ∀ q, q ∈ F.level → q ∈ avoid → q ∉ O₀ → q ∈ P := fun q hq hqa hqO =>
    ⟨hq, fun h => h.elim hqO fun h => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 h
      obtain ⟨-, hp⟩ := mem_iUnion.1 hp
      exact disjoint_left.1 (hUpav p) (hDdUp p (hBD p hp)).1 hqa⟩
  have hPb : ∀ i δ, |δ| = ε i → ∀ θ, F.annulus i (R i) (δ, θ) ∈ P := fun i δ hδ θ =>
    hnotDd _ (F.exit_mem_level (hcr i δ θ hδ.le))
      (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hUed i δ hδ θ⟩)))
      fun h => (hD₀b _ (hOD₀ h)).1 i (hUed i δ hδ θ).1
  have hPb₂ : ∀ i δ, |δ| = ε₂ i → ∀ θ, G.annulus i (R₂ i) (δ, θ) ∈ P := fun i δ hδ θ =>
    hnotDd _ (hlev ▸ G.exit_mem_level (hcr₂ i δ θ hδ.le))
      (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hU₂ed i δ hδ θ⟩)))
      fun h => (hD₀b _ (hOD₀ h)).2.2.1 i (hU₂ed i δ hδ θ).1
  -- sets off the trajectories
  have hoff : ∀ {u : ∀ q : M, TangentSpace (𝓡 3) q} (F₀ : LowerFlow u g)
      (G₀ : LowerFlow (fun q => -u q) g), F₀.level = F.level → G₀.level = F.level →
      ∀ {A A₂ : Set M} {pt : Fin g → S} (σ τ : Equiv.Perm (Fin g)),
      (∀ k, pt k ∈ range (a (σ k))) → (∀ k, pt k ∈ range (b (τ k))) →
      (∀ q ∈ A, u q ≠ 0 ∧ (q ∈ F₀.crossing → ∃ i, F₀.exit q ∈ V i \ F.circle i)) →
      (∀ q ∈ A₂, -u q ≠ 0 ∧ (q ∈ G₀.crossing → ∃ i, G₀.exit q ∈ W i \ G.circle i)) →
      ∀ γ : ℝ → M, IsMIntegralCurve γ u → (γ 0 = ι z ∨ ∃ k, γ 0 = (ι ∘ pt) k) →
        Disjoint (Pt (range pt) ∪ A ∪ A₂) (closure (range γ)) := by
    intro u F₀ G₀ hF₀ hG₀ A A₂ pt σ τ hpa hpb hA hA₂ γ hγ h0
    have hlv : γ 0 ∈ F.level := by
      rcases h0 with h | ⟨k, h⟩ <;> rw [h] <;> exact hlevel _
    refine ((F₀.disjoint_trajectory hγ (hF₀.ge hlv) fun q hq => ?_).union_left
      (F₀.disjoint_trajectory hγ (hF₀.ge hlv) fun q hq => ⟨(hA q hq).1, fun hc e => ?_⟩)).union_left
        ?_
    · have hqF : q ∈ F₀.level := hF₀.ge hq.1
      refine ⟨F₀.ne_zero_of_level hqF, fun _ e => hq.2 ?_⟩
      rw [F₀.exit_level hqF] at e
      rcases h0 with h | ⟨k, h⟩
      · exact Or.inl (e ▸ h ▸ hzO)
      · refine Or.inr (mem_iUnion₂.2 ⟨⟨pt k, mem_iUnion.2 ⟨_, hpa k⟩, mem_iUnion.2 ⟨_, hpb k⟩⟩,
          mem_range_self k, u₀ _, mem_ball_self (hρ _), ?_⟩)
        rw [hju, e, h]
        rfl
    · obtain ⟨i, hi, hic⟩ := (hA q hq).2 hc
      rw [e] at hi hic
      rcases h0 with h | ⟨k, h⟩
      · exact disjoint_left.1 (hVz i) (h ▸ hi) rfl
      · rw [h] at hi hic
        have hk : ι (pt k) ∈ F.circle (σ k) := (hCa _ _).2 (hpa k)
        by_cases ei : i = σ k
        · exact hic (ei ▸ hk)
        · exact disjoint_left.1 (hVd ei) hi (hCV _ hk)
    · have hr' : range (fun t => γ (-t)) = range γ := (neg_surjective (G := ℝ)).range_comp γ
      rw [← hr']
      refine G₀.disjoint_trajectory (isMIntegralCurve_comp_neg hγ) (by simpa using hG₀.ge hlv)
        fun q hq => ⟨(hA₂ q hq).1, fun hc e => ?_⟩
      obtain ⟨i, hi, hic⟩ := (hA₂ q hq).2 hc
      simp only [neg_zero] at e
      rw [e] at hi hic
      rcases h0 with h | ⟨k, h⟩
      · exact disjoint_left.1 (hWz i) (h ▸ hi) rfl
      · rw [h] at hi hic
        have hk : ι (pt k) ∈ G.circle (τ k) := (hCb _ _).2 (hpb k)
        by_cases ei : i = τ k
        · exact hic (ei ▸ hk)
        · exact disjoint_left.1 (hWd ei) hi (hCW _ hk)
  -- the fields changed off the compact sets
  set A : Set M := ⋃ i, K₁ i
  set A₂ : Set M := ⋃ i, K₂ i
  set A' : Set M := ⋃ i, K₁' i ∪ J i
  set A₂' : Set M := ⋃ i, K₂' i
  obtain ⟨u, hu, hueq, huP⟩ := SpinBalls.exists_eqOn_compact hw σx τx
    (fun k => range_comp ι (a (σx k)) ▸ mem_image_of_mem ι (hxa k))
    (fun k => range_comp ι (b (τx k)) ▸ mem_image_of_mem ι (hxb k)) (hrange.le (mem_range_self z))
    hv hbx (((hPtc (range x)).union (isCompact_iUnion hK₁c)).union (isCompact_iUnion hK₂c))
    (hoff F G rfl hlev σx τx hxa hxb (fun q hq => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact ⟨(hK₁ i q hi).2.1, fun hc => ⟨i, (hK₁ i q hi).2.2 hc⟩⟩) fun q hq => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact ⟨(hK₂ i q hi).2.1, fun hc => ⟨i, (hK₂ i q hi).2.2 hc⟩⟩)
  obtain ⟨u', hu', hueq', huP'⟩ := SpinBalls.exists_eqOn_compact hw' σy τy
    (fun k => range_comp ι (a (σy k)) ▸ mem_image_of_mem ι (hya k))
    (fun k => range_comp ι (b (τy k)) ▸ mem_image_of_mem ι (hyb k)) (hrange.le (mem_range_self z))
    hv' hby (((hPtc (range y)).union (isCompact_iUnion fun i => (hK₁'c i).union (hJc i))).union
      (isCompact_iUnion hK₂'c))
    (hoff F' G' hlev' hlevG' σy τy hya hyb (fun q hq => by
      obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hq
      · exact ⟨(hK₁' i q hi).2.1, fun hc => ⟨i, (hK₁' i q hi).2.2 hc⟩⟩
      · exact ⟨(hJ i q hi).2.1, fun hc => ⟨i, hciF i ▸ (hJ i q hi).2.2 hc⟩⟩) fun q hq => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact ⟨(hK₂' i q hi).2.1, fun hc => ⟨i, (hK₂' i q hi).2.2 hc⟩⟩)
  -- lifts, transported along the homotopy
  obtain ⟨H, hH', hH0, hH1⟩ := (Quotient.exact (hueq.trans (hcl.trans hueq'.symm)) :
    SmoothEulerStructure.Homologous (𝓡 3) u u') F.a₀
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hH' hH0 hH1
  have hnc' : Continuous fun q => L q (u' q) := continuous_frame hLc hu'.1
  obtain ⟨t₁, ht₁, ht₁p⟩ := F.exists_lift_below hnc' fun q e =>
    hu'.2.1 q (hLi q (e.trans (map_zero _).symm))
  obtain ⟨t₂, ht₂, ht₂p⟩ := G.exists_lift_below hnc' fun q e =>
    hu'.2.1 q (hLi q (e.trans (map_zero _).symm))
  have hlb : F.level ⊆ F.below := fun q hq => F.mem_below_of_level hq
  have hlb₂ : F.level ⊆ G.below := fun q hq => G.mem_below_of_level (hlev.ge hq)
  have hAb : F.level ∪ A ⊆ F.below := union_subset hlb (iUnion_subset fun i q hq => (hK₁ i q hq).1)
  have hAb₂ : F.level ∪ A₂ ⊆ G.below :=
    union_subset hlb₂ (iUnion_subset fun i q hq => (hK₂ i q hq).1)
  have havz : ∀ q ∈ (F.level ∪ A) ∪ (F.level ∪ A₂), q ∈ (univ : Set M) \ {F.a₀} := by
    refine fun q hq => ⟨mem_univ q, fun e => ?_⟩
    rw [mem_singleton_iff] at e
    subst e
    rcases hq with (h | h) | (h | h)
    · exact F.ne_zero_of_level h F.field_a₀
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (hK₁ i _ hi).2.1 F.field_a₀
    · exact F.ne_zero_of_level h F.field_a₀
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (hK₂ i _ hi).2.1 (by simp [F.field_a₀])
  obtain ⟨s₁, s₂, ℓ, hs₁, hs₁p, hs₂, hs₂p, hℓ, hℓe⟩ := exists_transported_lifts
    F.isClosed_level.isCompact (F.isClosed_level.isCompact.union (isCompact_iUnion hK₁c))
    (F.isClosed_level.isCompact.union (isCompact_iUnion hK₂c)) subset_union_left subset_union_left
    (f := fun p => L p.2 (H p.1 p.2))
    (Continuous.comp_continuousOn (g := fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
      (f := fun p : ℝ × M => (⟨p.2, H p.1 p.2⟩ : TangentBundle (𝓡 3) M)) hLc
      (hH'.mono (Set.prod_mono le_rfl havz)))
    (fun p hp e => (hH0 p.1 hp.1 p.2 (havz p.2 hp.2)).1 (hLi _ (e.trans (map_zero _).symm)))
    (t₁ := t₁) (t₂ := t₂) (ht₁.mono hAb)
    (fun q hq => by
      show IsSpinor (L q (H 1 q)) _ ∧ _
      rw [(hH1 q (havz q (Or.inl hq))).2]
      exact ht₁p q (hAb hq))
    (ht₂.mono hAb₂) fun q hq => by
      show IsSpinor (L q (H 1 q)) _ ∧ _
      rw [(hH1 q (havz q (Or.inr hq))).2]
      exact ht₂p q (hAb₂ hq)
  have hsp₁ : ∀ q ∈ Pt (range x) ∪ A, IsSpinor (L q (w q)) (s₁ q) ∧ s₁ q ≠ 0 := fun q hq => by
    have hq' : q ∈ F.level ∪ A := hq.imp (fun h => h.1) id
    have h : IsSpinor (L q (H 0 q)) (s₁ q) ∧ s₁ q ≠ 0 := hs₁p q hq'
    rwa [show H 0 q = u q from (hH1 q (havz q (Or.inl hq'))).1, huP q (Or.inl hq)] at h
  have hsp₂ : ∀ q ∈ Pt (range x) ∪ A₂, IsSpinor (L q (w q)) (s₂ q) ∧ s₂ q ≠ 0 := fun q hq => by
    have hq' : q ∈ F.level ∪ A₂ := hq.imp (fun h => h.1) id
    have h : IsSpinor (L q (H 0 q)) (s₂ q) ∧ s₂ q ≠ 0 := hs₂p q hq'
    rwa [show H 0 q = u q from (hH1 q (havz q (Or.inr hq'))).1,
      huP q (hq.elim (fun h => Or.inl (Or.inl h)) Or.inr)] at h
  have hA'b : Pt (range y) ∪ A' ⊆ F.below := union_subset ((hPl _).trans hlb)
    (iUnion_subset fun i =>
    union_subset (fun q hq => (hFb.trans hFb'.symm).ge (hK₁' i q hq).1)
      fun q hq => (hFb.trans hFb'.symm).ge (hJ i q hq).1)
  have hA₂'b : Pt (range y) ∪ A₂' ⊆ G.below := union_subset ((hPl _).trans hlb₂)
    (iUnion_subset fun i q hq => (hGb.trans hGb'.symm).ge (hK₂' i q hq).1)
  have htp₁ : ∀ q ∈ Pt (range y) ∪ A', IsSpinor (L q (w' q)) (t₁ q) ∧ t₁ q ≠ 0 := fun q hq => by
    have := ht₁p q (hA'b hq)
    rwa [huP' q (Or.inl hq)] at this
  have htp₂ : ∀ q ∈ Pt (range y) ∪ A₂', IsSpinor (L q (w' q)) (t₂ q) ∧ t₂ q ≠ 0 := fun q hq => by
    have := ht₂p q (hA₂'b hq)
    rwa [huP' q (hq.elim (fun h => Or.inl (Or.inl h)) Or.inr)] at this
  -- the path of lifts and the transition
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ F.level, segmentAt τ (L q (w q)) (L q (w' q)) ≠ 0 :=
    fun τ hτ q hq => F.segmentAt_ne_zero F' L (hFb.trans hFb'.symm) hlev'.symm hLi hτ hq
  obtain ⟨Γ, hΓ, hΓp, hΓ0⟩ := exists_lift_path (hPtc univ)
    (a := fun q => L q (w q)) (b := fun q => L q (w' q))
    (continuous_frame hLc hw.1.continuous).continuousOn
    (continuous_frame hLc hw'.1.continuous).continuousOn (fun τ hτ q hq => hseg τ hτ q hq.1)
    (s := s₁) (hs₁.mono fun q hq => Or.inl hq.1) fun q hq => hsp₁ q (Or.inl (hPsub _ hq))
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hb1 : ∀ q, segmentAt 1 (L q (w q)) (L q (w' q)) = L q (w' q) := fun q => by simp [segmentAt]
  have hL0 : ∀ {u : ∀ q : M, TangentSpace (𝓡 3) q}, (∀ q ∈ F.level, u q ≠ 0) →
      ∀ q ∈ F.level, L q (u q) ≠ 0 :=
    fun hu0 q hq e => hu0 q hq (hLi q (e.trans (map_zero _).symm))
  set φ : M → ℂ := fun q => spinorFactor (s₁ q) (s₂ q)
  set μ : M → ℂ := fun q => spinorFactor (t₁ q) (Γ (1, q))
  have hΓ1 : ∀ q ∈ P, IsSpinor (L q (w' q)) (Γ (1, q)) ∧ Γ (1, q) ≠ 0 := fun q hq =>
    hb1 q ▸ hΓp 1 h1 q hq
  have hty : ∀ q ∈ P, IsSpinor (L q (w' q)) (t₁ q) ∧ t₁ q ≠ 0 := fun q hq =>
    htp₁ q (Or.inl (hPsub _ hq))
  have hμc : ContinuousOn μ P := continuousOn_spinorFactor (ht₁.mono ((hPl univ).trans hlb))
    (hΓ.comp (f := fun q => ((1 : ℝ), q)) (continuousOn_const.prodMk continuousOn_id)
      fun q hq => ⟨h1, hq⟩) fun q hq => (hty q hq).2
  have hμ0 : ∀ q ∈ P, μ q ≠ 0 := fun q hq => spinorFactor_ne_zero (hL0 hw'0 q hq.1) (hty q hq).1
    (hty q hq).2 (hΓ1 q hq).1 (hΓ1 q hq).2
  -- no turns along the edges
  have hwlow : ∀ i δ, |δ| = ε i → Winds (fun θ => μ (F.annulus i (R i) (δ, θ))) 0 := by
    intro i δ hδ
    have hi : K₁ i ⊆ F.level ∪ A := (subset_iUnion K₁ i).trans subset_union_right
    have hi' : K₁' i ∪ P ⊆ Pt (range y) ∪ A' := union_subset
      ((subset_union_left.trans (subset_iUnion (fun i => K₁' i ∪ J i) i)).trans subset_union_right)
      ((hPsub _).trans subset_union_left)
    exact hedge0 i δ hδ (hPb i δ hδ) (hPl univ) (hs₁.mono hi)
      (fun q hq => hsp₁ q (Or.inr (mem_iUnion.2 ⟨i, hq⟩))) (ht₁.mono (hi'.trans hA'b))
      (fun q hq => htp₁ q (hi' hq)) hΓ hΓp hΓ0
  have hφ : ∀ q ∈ P, s₂ q = (φ q * (s₁ q).1, φ q * (s₁ q).2) ∧ φ q ≠ 0 := fun q hq => by
    have a1 := hsp₁ q (Or.inl (hPsub _ hq))
    have a2 := hsp₂ q (Or.inl (hPsub _ hq))
    exact ⟨eq_spinorFactor (hL0 hw0 q hq.1) a1.1 a1.2 a2.1,
      spinorFactor_ne_zero (hL0 hw0 q hq.1) a1.1 a1.2 a2.1 a2.2⟩
  set Γ₂ : ℝ × M → ℂ × ℂ := fun p => (φ p.2 * (Γ p).1, φ p.2 * (Γ p).2)
  have hφc : ContinuousOn φ P := continuousOn_spinorFactor (hs₁.mono fun q hq => Or.inl hq.1)
    (hs₂.mono fun q hq => Or.inl hq.1) fun q hq => (hsp₁ q (Or.inl (hPsub _ hq))).2
  have hΓ₂ : ContinuousOn Γ₂ (Icc 0 1 ×ˢ P) :=
    ((hφc.comp continuous_snd.continuousOn fun p hp => hp.2).mul hΓ.fst).prodMk
      ((hφc.comp continuous_snd.continuousOn fun p hp => hp.2).mul hΓ.snd)
  have hwup : ∀ i δ, |δ| = ε₂ i → Winds (fun θ =>
      μ (G.annulus i (R₂ i) (δ, θ)) * Complex.exp (-ℓ (G.annulus i (R₂ i) (δ, θ)))) 0 := by
    intro i δ hδ
    have hi : K₂ i ⊆ F.level ∪ A₂ := (subset_iUnion K₂ i).trans subset_union_right
    have hi' : K₂' i ∪ P ⊆ Pt (range y) ∪ A₂' := union_subset
      ((subset_iUnion K₂' i).trans subset_union_right) ((hPsub _).trans subset_union_left)
    have h := hedge₂0 i δ hδ (hPb₂ i δ hδ) (fun q hq => hlev.ge hq.1) (S := Γ₂) (hs₂.mono hi)
      (fun q hq => by rw [hL₂]; exact hsp₂ q (Or.inr (mem_iUnion.2 ⟨i, hq⟩)))
      (ht₂.mono (hi'.trans hA₂'b)) (fun q hq => by rw [hL₂]; exact htp₂ q (hi' hq)) hΓ₂
      (fun τ hτ q hq => by
        simp only [hL₂]
        obtain ⟨c, d⟩ := hΓp τ hτ q hq
        refine ⟨c.mul _, fun e => d ?_⟩
        exact Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left (hφ q hq).2)
          ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left (hφ q hq).2))
      fun q hq => by
        show (φ q * (Γ (0, q)).1, φ q * (Γ (0, q)).2) = _
        rw [hΓ0 q hq, ← (hφ q hq).1]
    refine (congrArg (Winds · 0) (funext fun θ => ?_)).mp h
    set q := G.annulus i (R₂ i) (δ, θ)
    have hq : q ∈ P := hPb₂ i δ hδ θ
    have hv0 := hL0 hw'0 q hq.1
    have ht2 := htp₂ q (Or.inl (hPsub _ hq))
    obtain ⟨hΓc, hΓd⟩ := hΓ1 q hq
    show spinorFactor (t₂ q) (φ q * (Γ (1, q)).1, φ q * (Γ (1, q)).2) = μ q * Complex.exp (-ℓ q)
    have e : spinorFactor (t₁ q) (t₂ q) * spinorFactor (t₂ q) (φ q * (Γ (1, q)).1,
      φ q * (Γ (1, q)).2)
        = φ q * μ q := by
      rw [spinorFactor_trans hv0 (hty q hq).1 (hty q hq).2 ht2.1 ht2.2 (hΓc.mul _)]
      conv_lhs => rw [eq_spinorFactor hv0 (hty q hq).1 (hty q hq).2 hΓc, ← mul_assoc, ← mul_assoc]
      exact spinorFactor_mul (hty q hq).2 _
    rw [hℓe q hq.1] at e
    rw [Complex.exp_neg]
    have := (hφ q hq).2
    have := Complex.exp_ne_zero (ℓ q)
    field_simp
    refine mul_left_cancel₀ (hφ q hq).2 ?_
    linear_combination e
  -- the turns round the crossings
  have hone : ∀ (T : Set S) {u : ∀ q : M, TangentSpace (𝓡 3) q},
      Continuous (fun q => L q (u q)) → (∀ q ∈ F.level, u q ≠ 0) → ∀ {s : M → ℂ × ℂ},
      ContinuousOn s (Pt T) → (∀ q ∈ Pt T, IsSpinor (L q (u q)) (s q) ∧ s q ≠ 0) → ∀ p : ↥X,
      ((p : S) ∈ T → ∀ r : M → ℂ × ℂ, ContinuousOn r (Dd p) →
        (∀ q ∈ Dd p, IsSpinor (L q (u q)) (r q) ∧ r q ≠ 0) →
        Winds (fun θ => spinorFactor (r (j p (u₀ p + ρ₁ p * rim θ)))
          (s (j p (u₀ p + ρ₁ p * rim θ)))) o) →
      ∃ r : M → ℂ × ℂ, ContinuousOn r (Dd p) ∧
        (∀ q ∈ Dd p, IsSpinor (L q (u q)) (r q) ∧ r q ≠ 0) ∧
        Winds (fun θ => spinorFactor (r (j p (u₀ p + ρ₁ p * rim θ)))
          (s (j p (u₀ p + ρ₁ p * rim θ)))) (o * if (p : S) ∈ T then 1 else 0) := by
    intro T u huc hu0 s hs hsp p hturn
    have hDl : Dd p ⊆ F.level := image_subset_iff.2 fun _ _ => hlevel _
    by_cases hp : (p : S) ∈ T
    · obtain ⟨r, hr, hrp⟩ := exists_lift_disc (hρ₁ p) (hjc p) (hjinj p) huc.continuousOn
        fun q hq => hL0 hu0 q (hDl hq)
      exact ⟨r, hr, hrp, by simpa [if_pos hp] using hturn hp r hr hrp⟩
    · have hsub : Dd p ⊆ Pt T := fun q hq => ⟨hDl hq, fun h => h.elim
        (fun h => (hD₀b q (hOD₀ h)).2.2.2 p hq) fun h => by
          obtain ⟨p', hp', hqp⟩ := mem_iUnion₂.1 h
          exact disjoint_left.1 (hDdd fun e : p = p' => hp (e ▸ hp')) hq (hBD p' hqp)⟩
      refine ⟨s, hs.mono hsub, fun q hq => hsp q (hsub hq), ?_⟩
      rw [if_neg hp, mul_zero]
      refine ⟨0, continuous_const, fun θ => ?_, by simp⟩
      have hmem : j p (u₀ p + ρ₁ p * rim θ) ∈ Dd p := mem_image_of_mem _ (by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul_rim (hρ₁ p).le])
      show Complex.exp 0 = _
      rw [Complex.exp_zero]
      exact (spinorFactor_mul (hsp _ (hsub hmem)).2 1).symm.trans (by simp)
  have hQ : ∀ {pt : Fin g → S} (σ : Equiv.Perm (Fin g)), (∀ k, pt k ∈ range (a (σ k))) →
      ∀ {ρ' : ℝ} {B : Set M} (p : ↥X), ρ p ≤ ρ' → (p : S) ∈ range pt → B ⊆ F.level →
      B ⊆ V (ia p) → (∀ q ∈ D₀, q ∉ B) →
      B \ j p '' ball (u₀ p) ρ' ⊆ Pt (range pt) := by
    intro pt σ hpa ρ' B p hρ' hp hBl hBV hBD₀ q hq
    refine ⟨hBl hq.1, fun h => h.elim (fun h => hBD₀ q (hOD₀ h) hq.1) fun h => ?_⟩
    obtain ⟨p', hp', hqp⟩ := mem_iUnion₂.1 h
    by_cases epp : p' = p
    · subst epp
      exact hq.2 (image_mono (ball_subset_ball hρ') hqp)
    · obtain ⟨k, hk⟩ := hp
      obtain ⟨k', hk'⟩ := hp'
      have hkk : k ≠ k' := fun e => epp (Subtype.ext (by rw [← hk, ← hk', e]))
      have h1 : ia p = σ k := hia' p _ (hk ▸ hpa k)
      have h2 : ia p' = σ k' := hia' p' _ (hk' ▸ hpa k')
      refine disjoint_left.1 (hVd (i := ia p) (j := ia p') ?_) (hBV hq.1) (hDdUp p' (hBD p' hqp)).2
      rw [h1, h2]
      exact σ.injective.ne hkk
  have hring : ∀ (T : Set S) (p : ↥X) {ρ' : ℝ}, ρ p ≤ ρ' →
      j p '' (closedBall (u₀ p) (ρ₁ p) \ ball (u₀ p) ρ') ⊆ Pt T := by
    rintro T p ρ' hρ' _ ⟨u, hu, rfl⟩
    have hq : j p u ∈ Dd p := mem_image_of_mem _ hu.1
    refine ⟨hlevel _, fun h => h.elim (fun h => (hD₀b _ (hOD₀ h)).2.2.2 p hq) fun h => ?_⟩
    obtain ⟨p', -, hqp⟩ := mem_iUnion₂.1 h
    by_cases epp : p = p'
    · subst epp
      obtain ⟨u', hu', e⟩ := hqp
      have := hjinj p (closedBall_subset_closedBall (hρρ p).le (ball_subset_closedBall hu')) hu.1 e
      exact hu.2 (ball_subset_ball hρ' (this ▸ hu'))
    · exact disjoint_left.1 (hDdd epp) hq (hBD p' hqp)
  have hturn : ∀ p : ↥X, Winds (fun θ => μ (j p (u₀ p + ρ₁ p * rim θ)))
      (o * (((SymmetricProductSpace.points (SymmetricProductSpace.mk x)).count (p : S) : ℤ) -
        (SymmetricProductSpace.points (SymmetricProductSpace.mk y)).count (p : S))) := fun p => by
    have hxi : Injective x := fun k l e => σx.injective
      (not_ne_iff.1 fun hne => disjoint_left.1 (ha.disjoint hne) (hxa k) (e ▸ hxa l))
    have hyi : Injective y := fun k l e => σy.injective
      (not_ne_iff.1 fun hne => disjoint_left.1 (ha.disjoint hne) (hya k) (e ▸ hya l))
    rw [count_points_mk hxi, count_points_mk hyi, mul_sub]
    obtain ⟨r, hr, hrp, hrw⟩ := hone (range x) (continuous_frame hLc hw.1.continuous) hw0
      (hs₁.mono fun q hq => Or.inl hq.1) (fun q hq => hsp₁ q (Or.inl hq)) p fun hp r hr hrp =>
        hturnF p (Q := Pt (range x) ∪ A)
          ((hQ σx hxa p (min_le_left _ _) hp
              (by rintro _ ⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩; exact F.exit_mem_level (hcr _ δ θ (abs_le.2 hδ)))
              (hbV _) fun q hq => (hD₀b q hq).1 _).trans subset_union_left)
          (fun δ hδ => (hK₁cap _ δ hδ).trans ((subset_iUnion K₁ _).trans subset_union_right))
          ((hring _ p (min_le_left _ _)).trans subset_union_left)
          (hs₁.mono (union_subset_union_left _ (hPl _))) hsp₁ hr hrp
    obtain ⟨r', hr', hr'p, hr'w⟩ := hone (range y) (continuous_frame hLc hw'.1.continuous) hw'0
      (ht₁.mono ((hPl _).trans hlb)) (fun q hq => htp₁ q (Or.inl hq)) p fun hp r hr hrp =>
        hturnF' p (Q := Pt (range y) ∪ A')
          ((hQ σy hya p (min_le_right _ _) hp
              (by
                rintro _ ⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩
                exact hlev' ▸ F'.exit_mem_level (hcr' _ δ θ (abs_le.2 hδ)))
              (hbV' _) fun q hq => (hD₀b q hq).2.1 _).trans subset_union_left)
          (fun δ hδ => (hJcap _ δ hδ).trans (subset_union_of_subset_right
            (subset_iUnion_of_subset (t := fun i => K₁' i ∪ J i) (ia p) subset_union_right) _))
          ((hring _ p (min_le_right _ _)).trans subset_union_left)
          (ht₁.mono hA'b) htp₁ hr hrp
    have hrimP : ∀ θ, j p (u₀ p + ρ₁ p * rim θ) ∈ P := fun θ => hring univ p le_rfl
      ⟨_, ⟨by rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul_rim (hρ₁ p).le],
        fun hb => by
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul_rim (hρ₁ p).le] at hb
          exact (hρρ p).not_gt hb⟩, rfl⟩
    refine winds_factor_transport (a := fun q => L q (w q)) (b := fun q => L q (w' q)) (hjc p)
      (continuous_frame hLc hw.1.continuous).continuousOn
      (continuous_frame hLc hw'.1.continuous).continuousOn
      (fun τ hτ q hq => hseg τ hτ q (hq.elim (fun h => h.1) fun ⟨u, _, e⟩ => e ▸ hlevel _))
      (hρ₁ p).le hrimP hΓ hΓp (ht₁.mono ((hPl univ).trans hlb)) hty hr hrp hr' hr'p ?_
      (by convert hr'w)
    simp only [hΓ0 _ (hrimP _)]
    convert hrw
  -- logarithms
  obtain ⟨h, lA, lB, hlA, heA, hlB, heB, hwind⟩ := exists_logs_of_transition F G hemb hιl hlev
    ha.continuous hb.continuous hFc hGc hza hzb hR hε0 hε hcr hinj
    (fun i k hik => (hVd hik).mono (hbV i) (hbV k)) hR₂ hε₂0 hε₂ hcr₂ hinj₂
    (fun i k hik => (hWd hik).mono (hbW i) (hbW k)) hOD₀ hD₀c.isClosed
    (fun i => disjoint_left.2 fun q hq => (hD₀b q hq).1 i) hext
    (K := ↥X) (p := Subtype.val) Subtype.range_coe (ρ := ρ) (ρ₁ := ρ₁) hρ hρρ
    (fun p u hu => (hball p u hu).1)
    (fun p q hpq => (disjoint_image_iff hemb.injective).1 (by
      rw [image_image, image_image]
      exact hDdd hpq))
    (fun p => by
      rw [image_image]
      exact disjoint_left.2 fun q hq => (hD₀b q hq).2.2.2 p)
    (P := P) (by simp only [hPdef, Pt, Bo, hj, image_image, mem_univ, iUnion_true]; rfl) hPb hPb₂
    hμc hμ0 hℓ hwlow hwup hturn
  exact ⟨h, lA, lB, o, ho, hlA, heA, hlB, heB, fun p hp => hwind ⟨p, hp⟩⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
