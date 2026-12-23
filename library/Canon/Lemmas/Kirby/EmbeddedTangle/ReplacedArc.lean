/-
An arc of a Kirby tangle is replaced by another one, which may cross other disks.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Heights
import Canon.Lemmas.Kirby.EmbeddedTangle.PushedArc
import Canon.Lemmas.Tangle.CurveTangent

/-!
# Arcs that cross other disks

An arc of a Kirby tangle in a flat piece of a surface is replaced by another one.  If no disk is in
between, this is an isotopy.  In general it changes the points of intersection with the disks.

## Main results

* `Kirby.CubeTangle.exists_of_areSpanningDisks`: the same tangle with other disks.
* `Kirby.CubeTangle.exists_isIsotopic_piece`: an arc is moved in a piece without disks.
* `Kirby.CubeTangle.exists_replaced_arc`: **an arc is replaced by another one**.
-/

open Set Function Metric TangleB StatementNotions Filter
open scoped ContDiff Topology

noncomputable section

namespace Kirby

/-- **Tangles that agree near a point** have the same tangent line there. -/
theorem exists_smul_mem_orientedCarrier_of_eventually {a c a' c' : ℕ} {T : TangleB a c}
    {T' : TangleB a' c'} {p v : ℝ × ℝ × ℝ} (hp : p ∈ openBox T.width T.height)
    (h : (p, v) ∈ T.orientedCarrier) (hT : ∀ᶠ q in 𝓝 p, q ∈ T.carrier → q ∈ T'.carrier) :
    ∃ r : ℝ, (p, r • v) ∈ T'.orientedCarrier := by
  have key : ∀ {γ : ℝ → ℝ × ℝ × ℝ} {t k : ℝ}, ContDiff ℝ ∞ γ → deriv γ t ≠ 0 → 0 < k →
      (p, v) = (γ t, k • deriv γ t) → (∀ᶠ s in 𝓝 t, γ s ∈ T.carrier) →
        ∃ r : ℝ, (p, r • v) ∈ T'.orientedCarrier := by
    intro γ t k hγ hd hk e hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨v, hv, r, hr⟩ := exists_deriv_eq_smul_of_mem_carrier T'
      (hγ.differentiable (by simp) t)
      ((hm.and (hγ.continuous.continuousAt.eventually hT)).mono fun s hs => hs.2 hs.1)
    have h0 : k * r ≠ 0 := mul_ne_zero hk.ne' fun h => hd (by rw [hr, h, zero_smul])
    exact ⟨(k * r)⁻¹, by rwa [hr, smul_smul k, inv_smul_smul₀ h0]⟩
  obtain ⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩ := h
  · refine key (T.arc_contDiff i) (T.arc_deriv_ne_zero i t ht) hk e ?_
    have h1 := TangleB.notMem_endLines_of_mem_openBox hp
    rw [(Prod.mk.inj e).1] at h1
    filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne fun h => h1 (h ▸ T.arc_zero_mem i))
      (ht.2.lt_of_ne fun h => h1 (h ▸ T.arc_one_mem i))] with s hs
    exact Or.inl (mem_iUnion.2 ⟨i, s, Ioo_subset_Icc_self hs, rfl⟩)
  · exact key (T.circle_contDiff j) (T.circle_deriv_ne_zero j t) hk e
      (Filter.Eventually.of_forall fun s => Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩))

namespace CubeTangle

variable {X Y : Finset ℝ}

/-- The disks of a Kirby tangle are replaced by others. -/
theorem exists_of_areSpanningDisks (K : CubeTangle X Y) {m : ℕ} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}
    (hΔ : AreSpanningDisks K.toKirbyTangle.toTangleB Δ) : ∃ K' : CubeTangle X Y,
      K'.undotted = K.undotted ∧ K'.disks = range fun i => Δ i '' closedBall 0 1 :=
  ⟨⟨.ofDisks K.toKirbyTangle.toFramedTangleB Δ K.toKirbyTangle.isBlackboard hΔ, K.width_eq,
    K.height_eq, K.toKirbyTangle.endSet_eq.1.trans K.source_eq,
      K.toKirbyTangle.endSet_eq.2.trans K.target_eq, K.hasVerticalEnds⟩, rfl, rfl⟩

/-- An arc is moved in a flat piece of a surface, if no disk is in between. -/
theorem exists_isIsotopic_piece {K : CubeTangle X Y} {p : ℝ × ℝ → ℝ × ℝ × ℝ} {f h : ℝ → ℝ}
    {R : Set (ℝ × ℝ)} {α β : ℝ} (hαβ : α < β) (hp : IsFlatPiece p R) (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) (hfh : graphStrip f h (Icc α β) ⊆ R)
    (hK : K.undotted ∩ p '' R = (fun x => p (x, f x)) '' Icc α β) {J : Set ℝ} (hJ : IsClosed J)
    (hJI : J ⊆ Ioo α β) (hfh' : ∀ x ∉ J, f x = h x)
    (hd : ∀ Δ ∈ K.disks, ∀ q ∈ graphStrip f h J, p q ∉ Δ) :
    ∃ K' : CubeTangle X Y, K.IsIsotopic K' ∧ K'.disks = K.disks ∧
      K'.undotted = K.undotted \ (fun x => p (x, f x)) '' Icc α β ∪
        (fun x => p (x, h x)) '' Icc α β := by
  have h0 : ∀ x z : ℝ, pieceSlab p (x, 0, z) = p (x, z) := fun x z => by simp [pieceSlab]
  obtain ⟨K', h1, h2, h3⟩ := K.exists_isIsotopic_strip hαβ (isSlab_pieceSlab hp.1 hp.2.1 hp.2.2.2)
    (fun q hq => (h0 q.1 q.2).symm ▸ hp.2.2.1 hq) hf hh hfh (by simpa only [h0] using hK) hJ hJI
    hfh' (fun _ _ _ _ => ⟨0, by simp [fderiv_pieceSlab hp.1, Prod.mk_zero_zero]⟩)
    fun Δ hΔ q hq => by
      have h4 := fun q hq =>
        (isCompact_of_mem_disks hΔ).isClosed.isOpen_compl.mem_nhds (hd Δ hΔ q hq)
      have h5 : Tendsto (pieceSlab p) (𝓝 (q.1, 0, q.2)) (𝓝 (p q)) :=
        (contDiff_pieceSlab hp.1).continuous.tendsto' _ _ (h0 _ _)
      have h6 : Tendsto (fun v : ℝ × ℝ × ℝ => p (v.1, f v.1)) (𝓝 (q.1, 0, q.2))
          (𝓝 (p (q.1, f q.1))) :=
        (hp.1.continuous.comp (continuous_fst.prodMk (hf.continuous.comp continuous_fst))).tendsto'
          _ _ rfl
      filter_upwards [h5.eventually (h4 q hq), h6.eventually (h4 _ ⟨hq.1, left_mem_uIcc⟩)] with v h7
        h8
      exact iff_of_false h7 (by rwa [h0])
  exact ⟨K', h1, h2, by simpa only [h0] using h3⟩

/-- **An arc is replaced by another one** in a flat piece of a surface.  The new arc crosses the
disks transversally. -/
theorem exists_replaced_arc {K : CubeTangle X Y} {p : ℝ × ℝ → ℝ × ℝ × ℝ} {f h : ℝ → ℝ}
    {R : Set (ℝ × ℝ)} {α β : ℝ} (hαβ : α < β) (hp : IsFlatPiece p R) (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) (hfh : graphStrip f h (Icc α β) ⊆ R)
    (hK : K.undotted ∩ p '' R = (fun x => p (x, f x)) '' Icc α β) {J : Set ℝ} (hJ : IsCompact J)
    (hJI : J ⊆ Ioo α β) (hfh' : ∀ x ∉ J, f x = h x)
    (hd : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ x ∈ J, K.toKirbyTangle.disk i w = p (x, h x) →
      ‖w‖ < 1 ∧ deriv (fun x => p (x, h x)) x ∉ range (fderiv ℝ (K.toKirbyTangle.disk i) w)) :
    ∃ K' : CubeTangle X Y, K'.disks = K.disks ∧
      K'.undotted = K.undotted \ (fun x => p (x, f x)) '' Icc α β ∪
        (fun x => p (x, h x)) '' Icc α β := by
  obtain ⟨K₀, hu₀, hd₀⟩ := K.exists_of_areSpanningDisks (Δ := fun i : Fin 0 => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  rw [range_eq_empty] at hd₀
  obtain ⟨L, -, -, hL⟩ := K₀.exists_isIsotopic_piece hαβ hp hf hh hfh (hu₀ ▸ hK) hJ.isClosed hJI
    hfh' (by simp [hd₀])
  rw [hu₀] at hL
  obtain ⟨h1, h2, h3, h4⟩ := K.toKirbyTangle.areSpanningDisks
  rw [K.width_eq.trans L.width_eq.symm, K.height_eq.trans L.height_eq.symm] at h3
  have hhJ : IsClosed ((fun x => p (x, h x)) '' J) :=
    (hJ.image (hp.1.continuous.comp (continuous_id.prodMk hh.continuous))).isClosed
  obtain ⟨K', hu, hd'⟩ := L.exists_of_areSpanningDisks (Δ := K.toKirbyTangle.disk) (by
    refine ⟨h1, h2, h3, fun i w hw v hv => ?_⟩
    by_cases hJq : K.toKirbyTangle.disk i w ∈ (fun x => p (x, h x)) '' J
    · -- the new arc
      obtain ⟨x, hx, e⟩ := hJq
      obtain ⟨h5, h6⟩ := hd i w hw x hx e.symm
      obtain ⟨v₀, hv₀, r, hr⟩ := exists_deriv_eq_smul_of_mem_carrier L.toKirbyTangle.toTangleB
        (γ := fun x => p (x, h x)) ((hp.1.comp (contDiff_id.prodMk hh)).differentiable (by simp) x)
          (by
          filter_upwards [Icc_mem_nhds (hJI hx).1 (hJI hx).2] with x' hx'
          exact hL.superset (Or.inr (mem_image_of_mem _ hx')))
      obtain ⟨k, hk, rfl⟩ := L.toKirbyTangle.exists_pos_smul_eq_of_mem_orientedCarrier hv₀ (e ▸ hv)
      exact ⟨h5, fun ⟨u, hu⟩ => h6 ⟨r • k⁻¹ • u, by
        rw [map_smul, map_smul, hu, inv_smul_smul₀ hk.ne', hr]⟩⟩
    · -- the other points
      obtain ⟨r, h6⟩ := exists_smul_mem_orientedCarrier_of_eventually
        (T' := K.toKirbyTangle.toTangleB) (h3 i w hw).2 hv (by
          filter_upwards [hhJ.isOpen_compl.mem_nhds hJq] with q hq hqL
          obtain h7 | ⟨x, hx, rfl⟩ := hL.subset hqL
          · exact h7.1
          · have h8 := hfh' x fun h => hq (mem_image_of_mem _ h)
            simp only [← h8]
            exact (hK.superset (mem_image_of_mem _ hx)).1)
      obtain ⟨h7, h8⟩ := h4 i w hw _ h6
      exact ⟨h7, fun ⟨u, hu⟩ => h8 ⟨r • u, by rw [map_smul, hu]⟩⟩)
  exact ⟨K', hd', hu.trans hL⟩

end CubeTangle

end Kirby

end
