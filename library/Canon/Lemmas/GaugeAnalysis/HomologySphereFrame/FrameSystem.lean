/-
Quaternion lifts of the frame changes near every point, with one sign on small triples.
-/
import Canon.Lemmas.GaugeAnalysis.HomologySphereFrame.LocalFrames
import Canon.Lemmas.GaugeAnalysis.HomologySphereFrame.QuaternionLift
import Canon.Lemmas.Manifold.CechDeRham.Retract
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Lifts on small tuples

A closed oriented Riemannian three-manifold in Euclidean space has at every point one of finitely
many positive orthonormal frames and for every close pair a smooth unit quaternion over the change
of their frames.  On close triples these multiply up to a sign, which satisfies the cocycle law on
close quadruples.

* `GaugeAnalysis.HomologySphereFrame.exists_frameSystem`: the frames, the lifts and the signs.
-/

open Bundle Matrix Module Set Metric Quaternion SeibergWitten
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace GaugeAnalysis.HomologySphereFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M]

/-- Two residues with the same sign are equal. -/
theorem eq_of_sign_eq {u v : ZMod 2} (h : (-1 : ℝ) ^ u.val = (-1) ^ v.val) : u = v := by
  fin_cases u <;> fin_cases v <;> first | rfl | (simp [ZMod.val] at h; norm_num at h)

/-- Signs multiply as residues add. -/
theorem sign_add (u v : ZMod 2) : (-1 : ℝ) ^ u.val * (-1) ^ v.val = (-1) ^ (u + v).val := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, ZMod.val_add]

/-- **Frames, lifts and signs on small sets.** -/
theorem exists_frameSystem (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (o : Manifold.Orientation (𝓡 3) M)
    (R : CechDeRham.Retract 3 M) :
    ∃ (δ : ℝ) (U : M → Set M) (e : M → Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (P : M → M → M → ℍ[ℝ]) (sgn : M → M → M → ZMod 2),
      0 < δ ∧ (∀ p, IsFrame g o (U p) (e p)) ∧
      (∀ z, ∀ p, dist (R.emb p) (R.emb z) < δ → ∀ x, dist (R.emb x) (R.emb z) < δ → x ∈ U p) ∧
      (∀ z p q x, dist (R.emb p) (R.emb z) < δ → dist (R.emb q) (R.emb z) < δ →
        dist (R.emb x) (R.emb z) < δ →
          ‖P p q x‖ = 1 ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (P p q) x ∧
            ∀ v, imQ (coord g (e p) x v) * P p q x = P p q x * imQ (coord g (e q) x v)) ∧
      (∀ z p q r x, dist (R.emb p) (R.emb z) < δ → dist (R.emb q) (R.emb z) < δ →
        dist (R.emb r) (R.emb z) < δ → dist (R.emb x) (R.emb z) < δ →
          P p q x * P q r x = (-1 : ℝ) ^ (sgn p q r).val • P p r x) ∧
      ∀ v : Fin 4 → M, R.Near δ v →
        CechDeRham.coboundary (fun w : Fin 3 → M => sgn (w 0) (w 1) (w 2)) v = 0 := by
  classical
  let _ : MetricSpace M :=
    ((R.smooth_emb.continuous.isClosedEmbedding R.injective).isEmbedding).comapMetricSpace R.emb
  have hdist : ∀ x y : M, dist x y = dist (R.emb x) (R.emb y) := fun _ _ => rfl
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let S : M → Set M := fun x => (chartAt (EuclideanSpace ℝ (Fin 3)) x).source
  have hSo : ∀ x, IsOpen (S x) := fun x => (chartAt _ x).open_source
  choose f hf using fun x : M => exists_isFrame g o x
  choose K hKn hKc hKS using fun x : M =>
    exists_mem_nhds_isClosed_subset ((hSo x).mem_nhds (mem_chart_source _ x))
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun x _ => hKn x
  choose a ha using fun p : M => mem_iUnion₂.1 (ht (mem_univ p))
  have hloc : ∀ z, ∃ D : M → M → ℍ[ℝ], ∀ᶠ x in 𝓝 z, ∀ i ∈ t,
      (x ∈ K i → z ∈ K i) ∧ (z ∈ K i → x ∈ S i) ∧
        ∀ j ∈ t, z ∈ K i → z ∈ K j → average (change g (f i) (f j) x) (D i j) ≠ 0 := by
    intro z
    choose D hD using fun i j => exists_average_ne_zero (change g (f i) (f j) z)
    refine ⟨D, t.eventually_all.2 fun i _ => .and ?_ (.and ?_ (t.eventually_all.2 fun j _ => ?_))⟩
    · by_cases h : z ∈ K i
      · exact .of_forall fun _ _ => h
      · exact ((hKc i).isOpen_compl.eventually_mem h).mono fun x hx hx' => absurd hx' hx
    · by_cases h : z ∈ K i
      · exact ((hSo i).eventually_mem (hKS i h)).mono fun x hx _ => hx
      · exact .of_forall fun _ h' => absurd h' h
    · by_cases h : z ∈ K i ∧ z ∈ K j
      · have hc := ((contDiff_average (D i j)).continuous.continuousAt.comp
          (((hf i).contMDiffOn_change (hf j)).continuousOn.continuousAt
            (((hSo i).inter (hSo j)).mem_nhds ⟨hKS i h.1, hKS j h.2⟩))).eventually_ne
              (hD i j)
        exact hc.mono fun x hx _ _ => hx
      · exact .of_forall fun _ h₁ h₂ => absurd ⟨h₁, h₂⟩ h
  choose D hD using hloc
  choose N hN hNo hzN using fun z => _root_.eventually_nhds_iff.1 (hD z)
  obtain ⟨η, hη, hηN⟩ := lebesgue_number_lemma_of_metric isCompact_univ hNo
    fun z _ => mem_iUnion.2 ⟨z, hzN z⟩
  choose ζ hζ using fun p : M => hηN p (mem_univ p)
  obtain ⟨δ, hδ, hδC⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun z : M => (isOpen_ball (x := z) (ε := η / 4)).connectedComponentIn)
    fun z _ => mem_iUnion.2 ⟨z, mem_connectedComponentIn (mem_ball_self (by linarith))⟩
  let e : M → Fin 3 → (x : M) → TangentSpace (𝓡 3) x := fun p => f (a p)
  let P : M → M → M → ℍ[ℝ] := fun p q x =>
    unitLift (change g (e p) (e q) x) (D (ζ p) (a p) (a q))
  -- the good connected set round a point
  have hgood : ∀ z, ∃ C, IsPreconnected C ∧ ball z δ ⊆ C ∧ ∀ p ∈ C, C ⊆ S (a p) ∧
      ∀ q ∈ C, ∀ x ∈ C, average (change g (e p) (e q) x) (D (ζ p) (a p) (a q)) ≠ 0 := by
    intro z
    obtain ⟨c, hc⟩ := hδC z (mem_univ z)
    refine ⟨connectedComponentIn (ball c (η / 4)) c, isPreconnected_connectedComponentIn, hc,
      fun p hp => ?_⟩
    have hnear : ∀ x ∈ connectedComponentIn (ball c (η / 4)) c, x ∈ N (ζ p) := fun x hx => by
      refine hζ p (mem_ball.2 ?_)
      have h₁ := mem_ball.1 (connectedComponentIn_subset _ _ hp)
      have h₂ := mem_ball.1 (connectedComponentIn_subset _ _ hx)
      linarith [dist_triangle x c p, dist_comm c p]
    have hK : ∀ q ∈ connectedComponentIn (ball c (η / 4)) c, ζ p ∈ K (a q) := fun q hq =>
      ((hN (ζ p) q (hnear q hq)) (a q) (ha q).1).1 (ha q).2
    exact ⟨fun x hx => ((hN (ζ p) x (hnear x hx)) (a p) (ha p).1).2.1 (hK p hp), fun q hq x hx =>
      ((hN (ζ p) x (hnear x hx)) (a p) (ha p).1).2.2 (a q) (ha q).1 (hK p hp) (hK q hq)⟩
  -- one lift
  have hspec : ∀ {C}, (∀ p ∈ C, C ⊆ S (a p) ∧ ∀ q ∈ C, ∀ x ∈ C,
      average (change g (e p) (e q) x) (D (ζ p) (a p) (a q)) ≠ 0) → ∀ p ∈ C, ∀ q ∈ C, ∀ x ∈ C,
      ‖P p q x‖ = 1 ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (P p q) x ∧
        ∀ w, rotQ (change g (e p) (e q) x) w * P p q x = P p q x * w := by
    intro C hC p hp q hq x hx
    obtain ⟨h1, h2⟩ := unitLift_spec
      ((hf (a p)).change_mul_transpose (hf (a q)) ((hC p hp).1 hx) ((hC q hq).1 hx))
      ((hf (a p)).det_change (hf (a q)) ((hC p hp).1 hx) ((hC q hq).1 hx))
      ((hC p hp).2 q hq x hx)
    refine ⟨h1, ?_, h2⟩
    exact (contDiffAt_unitLift (a := fun k l => change g (e p) (e q) x k l)
      ((hC p hp).2 q hq x hx)).comp_contMDiffAt
        (f := fun y k l => change g (e p) (e q) y k l)
        (((hf (a p)).contMDiffOn_change (hf (a q))).contMDiffAt
          (((hSo (a p)).inter (hSo (a q))).mem_nhds ⟨(hC p hp).1 hx, (hC q hq).1 hx⟩))
  let sgn : M → M → M → ZMod 2 := fun p q r => if P p q p * P q r p = P p r p then 0 else 1
  have hmul : ∀ {C}, IsPreconnected C → (∀ p ∈ C, C ⊆ S (a p) ∧ ∀ q ∈ C, ∀ x ∈ C,
      average (change g (e p) (e q) x) (D (ζ p) (a p) (a q)) ≠ 0) → ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C,
      ∀ x ∈ C, P p q x * P q r x = (-1 : ℝ) ^ (sgn p q r).val • P p r x := by
    intro C hCc hC p hp q hq r hr
    have hor : ∀ y ∈ C, P p q y * P q r y = P p r y ∨ P p q y * P q r y = -P p r y := fun y hy => by
      obtain ⟨n₁, -, i₁⟩ := hspec hC p hp q hq y hy
      obtain ⟨n₂, -, i₂⟩ := hspec hC q hq r hr y hy
      obtain ⟨n₃, -, i₃⟩ := hspec hC p hp r hr y hy
      refine eq_or_eq_neg_of_intertwines (by rw [norm_mul, n₁, n₂, one_mul]) n₃ (fun w => ?_) i₃
      rw [← (hf (a q)).change_mul ((hC q hq).1 hy) (e p) (e r), ← rotQ_rotQ, ← mul_assoc, i₁,
        mul_assoc, i₂, mul_assoc]
    let h : M → ℝ := fun y => (star (P p r y) * (P p q y * P q r y)).re
    have hval : ∀ y ∈ C, ∀ t : ℝ, P p q y * P q r y = t • P p r y → h y = t := fun y hy t ht => by
      show (star (P p r y) * (P p q y * P q r y)).re = t
      rw [ht, mul_smul_comm, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
        (hspec hC p hp r hr y hy).1]
      simp
    have hsq : EqOn (h ^ 2) ((fun _ => (1 : ℝ)) ^ 2) C := fun y hy => by
      rcases hor y hy with ht | ht
      · simp [hval y hy 1 (by rw [ht, one_smul])]
      · simp [hval y hy (-1) (by rw [ht, neg_one_smul])]
    have hh : ContinuousOn h C := fun y hy => by
      refine ((Quaternion.continuous_re.continuousAt.comp ?_)).continuousWithinAt
      exact (hspec hC p hp r hr y hy).2.1.continuousAt.star.mul
        ((hspec hC p hp q hq y hy).2.1.continuousAt.mul (hspec hC q hq r hr y hy).2.1.continuousAt)
    obtain ⟨s, hs, hsp⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ P p q p * P q r p = s • P p r p := by
      rcases hor p hp with ht | ht
      · exact ⟨1, Or.inl rfl, by rw [ht, one_smul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [ht, neg_one_smul]⟩
    have hsgn : (-1 : ℝ) ^ (sgn p q r).val = s := by
      by_cases hE : P p q p * P q r p = P p r p
      · have : s = 1 := (hval p hp s hsp).symm.trans (hval p hp 1 (by rw [hE, one_smul]))
        simp [sgn, hE, this]
      · rcases hs with rfl | rfl
        · exact absurd (hsp.trans (one_smul _ _)) hE
        · simp [sgn, hE, ZMod.val_one]
    intro x hx
    rw [hsgn]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, P p q x * P q r x = u • P p r x := by
      rcases hor x hx with ht | ht
      · exact ⟨1, by rw [ht, one_smul]⟩
      · exact ⟨-1, by rw [ht, neg_one_smul]⟩
    suffices u = s from this ▸ hu
    rw [← hval x hx u hu, ← hval p hp s hsp]
    rcases hCc.eq_or_eq_neg_of_sq_eq hh continuousOn_const hsq (fun _ => one_ne_zero) with h' | h' <;>
      simp [h' hx, h' hp]
  refine ⟨δ, fun p => S (a p), e, P, sgn, hδ, fun p => hf (a p), fun z p hp x hx => ?_,
    fun z p q x hp hq hx => ?_, fun z p q r x hp hq hr hx => ?_, fun v hv => ?_⟩
  · obtain ⟨C, -, hzC, hC⟩ := hgood z
    exact (hC p (hzC hp)).1 (hzC hx)
  · obtain ⟨C, -, hzC, hC⟩ := hgood z
    obtain ⟨h1, h2, h3⟩ := hspec hC p (hzC hp) q (hzC hq) x (hzC hx)
    refine ⟨h1, h2, fun v => ?_⟩
    rw [← (hf (a q)).mulVec_coord ((hC q (hzC hq)).1 (hzC hx)) (e p) v, ← rotQ_imQ]
    exact h3 _
  · obtain ⟨C, hCc, hzC, hC⟩ := hgood z
    exact hmul hCc hC p (hzC hp) q (hzC hq) r (hzC hr) x (hzC hx)
  · obtain ⟨C, hCc, hzC, hC⟩ := hgood (v 0)
    have hm : ∀ i, v i ∈ C := fun i => hzC (hv i 0)
    have h012 := hmul hCc hC _ (hm 0) _ (hm 1) _ (hm 2) _ (hm 0)
    have h023 := hmul hCc hC _ (hm 0) _ (hm 2) _ (hm 3) _ (hm 0)
    have h123 := hmul hCc hC _ (hm 1) _ (hm 2) _ (hm 3) _ (hm 0)
    have h013 := hmul hCc hC _ (hm 0) _ (hm 1) _ (hm 3) _ (hm 0)
    have hne : P (v 0) (v 3) (v 0) ≠ 0 := fun h0 => by
      simpa [h0] using (hspec hC _ (hm 0) _ (hm 3) _ (hm 0)).1
    have h := mul_assoc (P (v 0) (v 1) (v 0)) (P (v 1) (v 2) (v 0)) (P (v 2) (v 3) (v 0))
    rw [h012, h123, smul_mul_assoc, mul_smul_comm, h023, h013, smul_smul, smul_smul, sign_add,
      sign_add] at h
    have h' := eq_of_sign_eq (smul_left_injective ℝ hne h)
    simp [CechDeRham.coboundary, Fin.sum_univ_four, Fin.removeNth, Fin.succAbove]
    generalize sgn (v 0) (v 1) (v 2) = u, sgn (v 0) (v 2) (v 3) = w,
      sgn (v 1) (v 2) (v 3) = s, sgn (v 0) (v 1) (v 3) = r at h' ⊢
    revert u w s r
    decide

end GaugeAnalysis.HomologySphereFrame

end
