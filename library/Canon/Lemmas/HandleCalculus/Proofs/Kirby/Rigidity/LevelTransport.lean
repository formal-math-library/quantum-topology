/-
Maps of levels follow the handles of the second node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.InnerTube
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Isotopy

/-!
# Maps of levels and nodes with the same handles

An isotopy of the tubes of the second node is followed by a diffeomorphism of its level, and a
change of their parameters is followed by the same change on the first node.  So a map of levels
follows the second node through all nodes with the same handles.

## Main results

* `HandleCalculus.IsLevelMap.exists_of_haveSameHandles`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] {o' : Manifold.Orientation (𝓡 4) M'}
  {N : Cerf.Node M} {B C : Cerf.Node M'}

omit [IsManifold (𝓡 4) ∞ M'] in
/-- The framed circle of a tube with changed parameters is the old one with its parameter
changed. -/
theorem nodeBand_eq_of_reparam (hB : B.IsRegular) {q : Fin B.count} {r : Fin C.count} {a ε : ℝ}
    {l : ℂ → ℂ} (hl : l = id ∨ l = starRingEnd ℂ)
    (h : ∀ s w, C.tube r (s, w) = B.tube q (a + ε * s, l w)) (t : ℝ) :
    nodeBand C r t = nodeBand B q (a / (2 * Real.pi) + ε * t) := by
  obtain ⟨L, hL, hL1⟩ : ∃ L : ℂ →L[ℝ] ℂ, (L : ℂ → ℂ) = l ∧ L 1 = 1 := by
    rcases hl with h | h
    · exact ⟨ContinuousLinearMap.id ℝ ℂ, h.symm, rfl⟩
    · exact ⟨Complex.conjCLE, h ▸ rfl, map_one (starRingEnd ℂ)⟩
  let A : ℝ × ℂ → ℝ × ℂ := fun p => (a + ε * p.1, L p.2)
  have hA : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) A
      (2 * Real.pi * t, 0)
      (((ContinuousLinearMap.toSpanSingleton ℝ (ε * 1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℂ)).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :=
    ((((hasDerivAt_id _).const_mul ε).const_add a).hasFDerivAt.hasMFDerivAt.comp _
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) _)).prodMk
        (L.hasMFDerivAt.comp _ (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) _))
  have hrA : C.tube r = B.tube q ∘ A := funext fun p => by
    show C.tube r (p.1, p.2) = B.tube q (a + ε * p.1, L p.2)
    rw [h, hL]
  have e : A (2 * Real.pi * t, 0) = (2 * Real.pi * (a / (2 * Real.pi) + ε * t), (0 : ℂ)) := by
    simp only [A, map_zero]
    congr 1
    field_simp
  unfold nodeBand
  rw [hrA, mfderiv_comp _ ((hB.isTubeSystem.contMDiff q).mdifferentiableAt (by simp))
    hA.mdifferentiableAt, hA.mfderiv, Function.comp_apply, e]
  refine congrArg (fun v => (⟨_, v⟩ : TangentBundle (𝓡 4) M')) ?_
  refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (B.tube q) _) ?_
  exact Prod.ext (zero_smul ℝ (ε * 1)) hL1

omit [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] in
/-- Changes of parameters are undone by changes of parameters. -/
theorem Cerf.Node.IsReparam.symm (h : B.IsReparam C) : C.IsReparam B := by
  obtain ⟨hlow, hlevel, e, he⟩ := h
  refine ⟨hlow.symm, hlevel.symm, e.symm, fun r => ?_⟩
  obtain ⟨q, rfl⟩ := e.surjective r
  obtain ⟨a, ε, l, hε, hl, hCB⟩ := he q
  refine ⟨-(ε * a), ε, l, hε, hl, fun s w => ?_⟩
  rw [e.symm_apply_apply, hCB]
  have hll : l (l w) = w := by rcases hl with rfl | rfl <;> simp
  rw [hll]
  congr 2
  rcases hε with rfl | rfl <;> ring

variable [T2Space M']

/-- A map of levels follows an isotopy of the tubes of the second node. -/
theorem IsLevelMap.of_isTubeIsotopy (hB : B.IsRegular) (hC : C.IsRegular)
    (h : IsLevelMap N o B o') (hI : B.IsTubeIsotopy C) : IsLevelMap N o C o' := by
  obtain ⟨Y, Y', j, j', φ, e, T, hj, hj', hφ, hT, hT'⟩ := h
  obtain ⟨hlow, hlevel, σ, H, hH, hsys, hH0, hH1⟩ := hI
  choose S hS hjS using fun i => hj'.exists_lift hB
    (J := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (hH i) fun q => (hsys q.1).mem i q.2
  have hSd : ∀ u i p, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun q => S i (u, q)) p :=
    fun u i p => ((hS i).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hjd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 4) j' y := fun y =>
    hj'.1.mdifferentiableAt (by simp)
  obtain ⟨ψ, hψ, hψS⟩ := exists_diffeomorph_of_tubeFamily (fun u i q => S i (u, q))
    (fun i => hS i) (fun u i w s => hj'.2.1.injective (by
      show j' (S i (u, (s + 2 * Real.pi, w))) = j' (S i (u, (s, w)))
      rw [hjS, hjS]
      exact (hsys u).periodic i s w))
    (fun u i p a b hab => (hsys u).mfderiv_injective i p (by
      rw [show H u i = j' ∘ fun q => S i (u, q) from funext fun q => (hjS i (u, q)).symm,
        mfderiv_comp p (hjd _) (hSd u i p)]
      exact congrArg (mfderiv (𝓡 3) (𝓡 4) j' _) hab))
    fun u i l s s' v v' hv => (hsys u).injective i l s s' v v' (by
      simpa only [hjS] using congrArg j' hv)
  have hψd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) ψ y := fun y =>
    ψ.contMDiff.mdifferentiableAt (by simp)
  refine ⟨Y, Y', j, j', φ.trans ψ, e.trans σ, T, hj, hj'.of_low_eq hB hC hlow hlevel,
    hφ.diffeomorph_trans hψ, hT, fun i t => ?_⟩
  let v : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (ℝ × ℂ) :=
    ⟨(2 * Real.pi * t, 0), ((0 : ℝ), (1 : ℂ))⟩
  have h0 : tangentMap (𝓡 3) (𝓡 3) φ (T i t) =
      tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun q => S (e i) (0, q)) v := by
    refine hj'.tangentMap_injective ?_
    rw [hT' i t, ← tangentMap_comp_at _ (hjd _) (hSd 0 _ _),
      show (j' ∘ fun q => S (e i) (0, q)) = B.tube (e i) from
        funext fun q => (hjS _ (0, q)).trans (congrFun (congrFun hH0 _) q)]
    rfl
  rw [show ((φ.trans ψ) : Y.carrier → Y'.carrier) = ψ ∘ φ from rfl,
    tangentMap_comp_at _ (hψd _) (φ.contMDiff.mdifferentiableAt (by simp)), h0,
    ← tangentMap_comp_at _ (hψd _) (hSd 0 _ _),
    ← tangentMap_comp_at _ (hjd _) ((hψd _).comp _ (hSd 0 _ _))]
  refine (Canon.RibbonValue.tangentMap_congr_nhds (g := C.tube (σ (e i))) ?_).trans rfl
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (closedBall_mem_nhds (0 : ℂ) one_pos)] with q hq
  show j' (ψ (S (e i) (0, q))) = _
  rw [hψS _ q.1 q.2 (mem_closedBall_zero_iff.1 hq), hjS, ← hH1 (e i)]

variable [T2Space M]

/-- A map of levels follows a change of parameters of the second node by the same change on the
first. -/
theorem IsLevelMap.exists_of_isReparam (hN : N.IsRegular) (hB : B.IsRegular) (hC : C.IsRegular)
    (h : IsLevelMap N o B o') (hR : B.IsReparam C) :
    ∃ A : Cerf.Node M, A.IsRegular ∧ HaveSameHandles N A ∧ IsLevelMap A o C o' := by
  obtain ⟨Y, Y', j, j', φ, e, T, hj, hj', hφ, hT, hT'⟩ := h
  obtain ⟨hlow, hlevel, σ, hσ⟩ := hR
  choose a ε l hε hl hCB using hσ
  let S : Fin N.count → ℝ × ℂ → M := fun i p => N.tube i (a (e i) + ε (e i) * p.1, id p.2)
  let A : Cerf.Node M := N.withTube S
  have hsys : Cerf.IsTubeSystem N.level S := hN.isTubeSystem.comp_normals _ (fun i => hε (e i))
    (g := fun _ => id) (fun _ => contDiff_id) (fun _ => injective_id)
    (fun _ w => by rw [fderiv_id]; exact injective_id)
  have hA : A.IsRegular := hN.withTube hsys
  refine ⟨A, hA, .rel _ _ ⟨hN, hA, .inr ⟨rfl, rfl, Equiv.refl _, fun i =>
    ⟨_, _, id, hε (e i), .inl rfl, fun s w => rfl⟩⟩⟩, Y, Y', j, j', φ, e.trans σ,
    fun i t => T i (a (e i) / (2 * Real.pi) + ε (e i) * t),
    hj.of_low_eq hN hA rfl rfl, hj'.of_low_eq hB hC hlow hlevel, hφ, fun i t => ?_, fun i t => ?_⟩
  · rw [nodeBand_eq_of_reparam (C := A) (B := N) (q := i) (r := i) hN (.inl rfl)
      (fun s w => rfl) t]
    exact hT i _
  · show _ = nodeBand C (σ (e i)) t
    rw [nodeBand_eq_of_reparam hB (hl (e i)) (hCB (e i)) t]
    exact hT' i _

/-- **Maps of levels follow the handles**: a node with the handles of the second node corresponds
to a node with the handles of the first. -/
theorem IsLevelMap.exists_of_haveSameHandles (hN : N.IsRegular) (h : IsLevelMap N o B o')
    (hs : HaveSameHandles B C) :
    ∃ A : Cerf.Node M, A.IsRegular ∧ HaveSameHandles N A ∧ IsLevelMap A o C o' := by
  have key : ∀ {P Q : Cerf.Node M'}, HaveSameHandles P Q →
      ((∃ A : Cerf.Node M, A.IsRegular ∧ HaveSameHandles N A ∧ IsLevelMap A o P o') ↔
        ∃ A : Cerf.Node M, A.IsRegular ∧ HaveSameHandles N A ∧ IsLevelMap A o Q o') := by
    have step : ∀ {P Q : Cerf.Node M'}, P.IsRegular → Q.IsRegular →
        P.IsTubeIsotopy Q ∨ P.IsReparam Q →
        (∃ A : Cerf.Node M, A.IsRegular ∧ HaveSameHandles N A ∧ IsLevelMap A o P o') →
        ∃ A : Cerf.Node M, A.IsRegular ∧ HaveSameHandles N A ∧ IsLevelMap A o Q o' := by
      rintro P Q hP hQ hPQ ⟨A, hA, hNA, hAP⟩
      rcases hPQ with hI | hR
      · exact ⟨A, hA, hNA, hAP.of_isTubeIsotopy hP hQ hI⟩
      · obtain ⟨A', hA', hAA', h'⟩ := hAP.exists_of_isReparam hA hP hQ hR
        exact ⟨A', hA', .trans _ _ _ hNA hAA', h'⟩
    intro P Q hPQ
    induction hPQ with
    | rel P Q hr =>
      obtain ⟨hP, hQ, hr⟩ := hr
      exact ⟨step hP hQ hr, step hQ hP (hr.imp (fun h => h.symm) fun h => h.symm)⟩
    | refl P => rfl
    | symm P Q _ ih => exact ih.symm
    | trans P Q R _ _ ih ih' => exact ih.trans ih'
  exact (key hs).1 ⟨N, hN, .refl _, h⟩

end HandleCalculus

end
