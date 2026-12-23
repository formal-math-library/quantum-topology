/-
Fibres of fibrations over the circle are visible in the cut three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.DiscInclusion
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PointLists
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.PairingParity
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Complexity

/-!
# Visible fibres of fibrations

The fibres of a fibration over the circle are visible in the cut three-manifold as soon as surfaces
are visible in discs with three holes.  For the first label there are two cases: it is `1`, or its
product with the second one is odd.

## Main results

* `FurtherProofs.PropertyP.IsCollar.isCutVisible`
* `FurtherProofs.PropertyP.isCutVisible_of_isDiscVisible`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ}

/-- **The fibre of a fibration is visible** in the cut three-manifold if it is visible in a disc
with three holes. -/
theorem IsCollar.isCutVisible {n : Counting} (hn : IsInvariant n) {α : ℝ} {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S] [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ} (hJ : IsCollar E J ρ)
    (hρ : ρ ≤ Real.pi) (hE : IsCircleMap E) (hE0 : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0)
    (ha : IsCircleMap a) (hb : IsCircleMap b)
    (h : ∃ (o : Manifold.Orientation (𝓡 2) S) (u : S → ℂ) (m : ℤ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧
      (∀ s, ‖u s‖ = 1) ∧ Odd m ∧ circlePairing o u (fun s => b (J (s, 0))) = m)
    (hV : ∀ {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
        (hJ.neck hf ha hb h).IsDiscVisible ![-1 / 4, 0, 1 / 4] n α) :
    IsCutVisible n α N a b E := by
  have H : IsStack a b [(0, E)] := ⟨ha, hb, by simpa using ⟨hE.contMDiff, hE.norm_eq_one⟩⟩
  refine ⟨‹_›, ‹_›, ‹_›, H, fun f hf v hv => ⟨1, one_pos, fun δ hδ hδ1 => ?_⟩⟩
  let K := hJ.neck hf ha hb h
  have hK : K.complexity = complexity E := hJ.complexity_eq.symm
  obtain ⟨X, j, hj, l, hX, hl, hlj, hg⟩ : K.IsDiscVisible _ n α := hV hf
  obtain ⟨m, hm, hms, hmp, hmv⟩ := H.exists_cutDiscMap hE0 hJ hρ hf hv h ⟨hδ.1, hδ1⟩
  refine ⟨X, j ∘ m, ⟨hj.isPart.comp hmp, hj.carriesField.comp hmv hj.isPart hmp⟩, l, hX, hl,
    fun p hp => (hlj p hp).mono_right (range_comp_subset_range _ _), ?_⟩
  have hc := (K.isPlaneMap_discPlane ![-1 / 4, 0, 1 / 4]).map hj.isPart
  let C : X.toPiece → ℂ := Function.extend j (K.discPlane _) 0
  have hC : ∀ x, C (j x) = K.discPlane _ x := fun x => hj.isPart.injective.extend_apply _ _ x
  -- copies of the fibre in the cut cylinder
  have hδ' : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ.1, hδ1⟩
  have hre : ∀ t : ℝ, (Real.pi + t * Complex.I).re ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ) := fun t => by
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    constructor <;> linarith [hδ.1, hδ.2, Real.pi_pos]
  have hP : ∀ t (ht : t ∈ Ioo (-1 : ℝ) 0), ((H.cutPlace hf δ ht hδ).map
      (hj.isPart.comp hmp)).IsPoint C (j '' univ) (cutDisc δ (Real.pi + t * Complex.I)) :=
    fun t ht => by
      have h0 := cutDenominator_ne_zero hδ' (hre t).1
      obtain ⟨w, hw, hQ⟩ := exists_hasStrictDerivAt_cutDiscInverse hδ' h0
      obtain ⟨L, hL, hL'⟩ := exists_hasStrictFDerivAt hQ hw
      have hz := (H.isPoint_cutPlace hf ht hδ).zeros_eq
      refine Place.isPoint_map (hj.isPart.comp hmp)
        (Q := fun z => cutDiscInverse δ z - (Real.pi + t * Complex.I)) ?_
        (hL.hasFDerivAt.sub_const _) hL' (fun x hx => ⟨⟨m x, trivial, rfl⟩, ?_, .of_forall
          fun x => ?_⟩) fun y hy hyz => ?_
      · rw [cutDiscInverse_cutDisc hδ' h0, sub_self]
      · rw [hz] at hx
        rw [Function.comp_apply, hC, hm, hx.2]
      · rw [Function.comp_apply, hC, hm, cutDiscInverse_cutDisc hδ' (cutDenominator_ne_zero hδ'
          (H.cutPlane_re_mem hf x).1)]
        simp only [IsStack.cutPlace, IsStack.cutPlane]
        push_cast
        ring
      · obtain ⟨y, -, rfl⟩ := hy
        rw [hC] at hyz
        have h1 : Real.pi + t * Complex.I ∈ H.cutDomain hf δ := fun p hp => by
          have h2 := hre t
          rw [← hp] at h2
          simpa using H.mem_part_cutCylinder hf δ ht h2
        obtain ⟨x, rfl, hx⟩ := hms _ h1 (hre t) y hyz
        exact ⟨x, by rw [hz]; exact ⟨trivial, hx⟩, rfl⟩
  -- half of the disc
  let U : Set ℂ := {z | ‖z‖ < 1 ∧ z.im < 0}
  have hU : Convex ℝ U := by
    have h1 : U = Metric.ball 0 1 ∩ {z | z.im < 0} := by
      ext z
      simp [U]
    rw [h1]
    exact (convex_ball 0 1).inter (convex_halfSpace_im_lt 0)
  have hUD : U ⊆ {z | ‖z‖ < 1 ∧ ∀ i, z ≠ (![-1 / 4, 0, 1 / 4] i : ℝ)} := fun z hz =>
    ⟨hz.1, fun i h => hz.2.ne (by rw [h, Complex.ofReal_im])⟩
  have hslot : Function.Injective slotTime := (strictMono_nat_of_lt_succ fun i =>
    slotTime_lt i.lt_succ_self).injective
  let z : ℕ → ℂ := fun i => cutDisc δ (Real.pi + (slotTime i - 1 : ℝ) * Complex.I)
  let z' : ℕ → ℂ := fun i => -(slotTime i * Complex.I)
  have hz : Function.Injective z := fun i i' h => by
    have h1 := congrArg (cutDiscInverse δ) h
    simp only [z, cutDiscInverse_cutDisc hδ' (cutDenominator_ne_zero hδ' (hre _).1)] at h1
    simpa [hslot.eq_iff] using congrArg Complex.im h1
  have hz' : Function.Injective z' := fun i i' h => by
    simpa [z', hslot.eq_iff] using h
  have hzU : ∀ i, z i ∈ U := fun i => by
    refine ⟨norm_cutDisc_lt hδ' (hre _).1, ?_⟩
    have h1 : (Real.pi + (slotTime i - 1 : ℝ) * Complex.I).im = slotTime i - 1 := by simp
    rw [im_cutDisc, h1]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (mul_pos Real.pi_pos hδ.1)
      (sub_pos.2 hδ.2)) (sub_neg.2 (slotTime_mem i).2))
        (Complex.normSq_pos.2 (cutDenominator_ne_zero hδ' (hre _).1))
  have hzU' : ∀ i, z' i ∈ U := fun i =>
    ⟨(SurfaceNeck.slotTime_mem_disc ![-1 / 4, 0, 1 / 4] i).1, by
      simpa [z'] using (slotTime_mem i).1⟩
  have hsep : ∀ {f : ℕ → Place X.toPiece} {z : ℕ → ℂ} (k : ℕ), Function.Injective z →
      (∀ i, (f i).IsPoint C (j '' univ) (z i)) → IsSeparated ((List.range k).map f ++ l) :=
    fun {f z} k hz hf => by
      refine List.pairwise_append.2 ⟨List.pairwise_map.2 (List.nodup_range.imp fun hij =>
        (hf _).disjoint (hf _) (hz.ne hij)), hl, List.forall_mem_map.2 fun i _ p hp => ?_⟩
      refine ((hlj p hp).mono_right ?_).symm
      rw [(hf i).zeros_eq]
      exact fun x hx => image_subset_range _ _ hx.1
  have key : ∀ k, n X ((List.range k).map (fun i => (H.cutPlace hf δ (t := slotTime i - 1)
      ⟨by linarith [(slotTime_mem i).1], by linarith [(slotTime_mem i).2]⟩ hδ).map
        (hj.isPart.comp hmp)) ++ l) = n X (SurfaceNeck.discPlaces hj.isPart k ++ l) := fun k => by
    have h1 : ∀ i, (((K.isPlaneMap_discPlane ![-1 / 4, 0, 1 / 4]).place
        (SurfaceNeck.slotTime_mem_disc _ i)).map hj.isPart).IsPoint C (j '' univ) (z' i) :=
      fun i => (IsPlaneMap.isPoint_place _ _).map hj.isPart
    refine hn.eq_of_isPoint_of_convex hX hc hU (infinite_of_injective_forall_mem hz' hzU') hUD ?_
      (List.forall_mem_map.2 fun i _ => ⟨_, hzU i, hP _ _⟩)
      (List.forall_mem_map.2 fun i _ => ⟨_, hzU' i, h1 i⟩) (hsep k hz fun i => hP _ _)
      (hsep k hz' h1) fun p hp x hx hxV => ?_
    · simp [SurfaceNeck.discPlaces]
    · exact (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxV)).elim
  simpa only [key, hK] using hg

/-- **Fibres of fibrations are visible** in the cut three-manifold if surfaces are visible in discs
with three holes. -/
theorem isCutVisible_of_isDiscVisible {n : Counting} (hn : IsInvariant n) {α : ℝ}
    (h : ∀ K : SurfaceNeck, 0 < K.complexity → (K.left = 1 ∨ ∃ (o : Manifold.Orientation (𝓡 2) K)
      (m : ℤ), Odd m ∧ circlePairing o K.left K.right = m) →
        K.IsDiscVisible ![-1 / 4, 0, 1 / 4] n α)
    [ConnectedSpace N] (o : Manifold.Orientation (𝓡 3) N) (hE : IsOddFibre a b E)
    (hE0 : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) (u : N → ℂ) (hu : u ∈ ({1, a} : Set (N → ℂ))) :
    IsCutVisible n α N u b E := by
  have ha : IsCircleMap a := ⟨hE.contMDiff_left, hE.norm_left⟩
  have hu1 : IsCircleMap u := by
    rcases hu with rfl | rfl
    exacts [⟨contMDiff_const, fun _ => norm_one⟩, ha]
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ :=
    exists_isCollar hE.contMDiff hE.norm_eq_one hE.mfderiv_ne_zero hE.isConnected
  obtain ⟨o'⟩ := hJ.nonempty_orientation hρ.le hE.contMDiff o
  obtain ⟨k, hk, hk'⟩ := hE.exists_odd_circlePairing_eq hJ o'
  have h1 (h : u = a) :
      circlePairing o' (fun s => u (J (s, 0))) (fun s => b (J (s, 0))) = k := h ▸ hk'
  exact hJ.isCutVisible hn hρ.le ⟨hE.contMDiff, hE.norm_eq_one⟩ hE0 hu1
    ⟨hE.contMDiff_right, hE.norm_right⟩ ⟨o', fun s => a (J (s, 0)), k, ha.contMDiff.comp
      (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)), fun _ => hE.norm_left _, hk, hk'⟩
    fun hf => h _ (lt_of_lt_of_eq (hE.complexity_pos o) hJ.complexity_eq)
      (hu.imp (fun h => funext fun s => congrFun h (J (s, 0))) fun h => ⟨o', k, hk, h1 h⟩)

end FurtherProofs.PropertyP
