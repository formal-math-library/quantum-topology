import Canon.Lemmas.Manifold.ProperSubmanifoldEnds
import Canon.Lemmas.FurtherNotions.EmbeddedCut.Curves
import Canon.Lemmas.FurtherNotions.EmbeddedCut.Embeddings
import Canon.Lemmas.FurtherNotions.EmbeddedCut.ImageMap
import Canon.Lemmas.FurtherNotions.EmbeddedCut.Sublevels

/-!
# The lower part of a proper submanifold

If a member `N` of `Sub(V)` meets the level `V × {b}` transversely, the part of `N` below it,
stretched to `V × [0, 1]`, is a member of `Sub(V)` that depends continuously on `b` and `N`.

## Main results

* `FurtherNotions.EmbeddedCut.lowerPart_mem`: the lower part is in `Sub(V)`.
* `FurtherNotions.EmbeddedCut.continuous_lowerPart`: it varies continuously.
-/

open Set Function Topology Filter Manifold ComparisonTheorems.CobordismCategory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.EmbeddedCut

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  [NeZero n] {N : Set (V × ℝ)} {b : ℝ}

/-- The points between the two ends are interior points. -/
theorem isInteriorPoint_of_mem_Ioo (hN : N ∈ properSubmanifolds V n)
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
    (h : IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, V × ℝ) ∞ (Subtype.val : N → V × ℝ)) {x : N}
    (hx : x.1.2 ∈ Ioo 0 1) : (𝓡∂ n).IsInteriorPoint x := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.1
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  rcases (preimage_ends_eq_boundary h (Subtype.range_coe.symm ▸ hN)).ge hb with h | h
  exacts [hx.1.ne' h, hx.2.ne h]

/-- The lower part of `N` is in `Sub(V)`, and the lower parts of the submanifolds near `N` are near
it. -/
theorem exists_lowerPart (hN : N ∈ properSubmanifolds V n) (hb : b ∈ Ioo 0 1)
    (h : IsTransverseAt V N b) :
    ∃ h : rescale V 0 b (N ∩ slab V 0 b) ∈ properSubmanifolds V n,
      ∀ W : Set (properSubmanifolds V n), IsOpen W → ⟨_, h⟩ ∈ W →
        ∀ᶠ p : ℝ × properSubmanifolds V n in 𝓝 (b, ⟨N, hN⟩),
          ∀ h' : rescale V 0 p.1 (p.2 ∩ slab V 0 p.1) ∈ properSubmanifolds V n, ⟨_, h'⟩ ∈ W := by
  obtain ⟨hK, hsub, cs, hM, hval, -⟩ := id hN
  have : CompactSpace N := isCompact_iff_compactSpace.1 hK
  let j₀ : Emb (V × ℝ) (𝓡∂ n) N := ⟨⟨Subtype.val, hval.contMDiff⟩, hval⟩
  have hj₀ : range j₀.1 = N := Subtype.range_coe
  have hbx (x : N) : (𝓡∂ n).IsBoundaryPoint x ↔ x.1.2 = 0 ∨ x.1.2 = 1 :=
    (Set.ext_iff.1 (preimage_ends_eq_boundary hval (hj₀.symm ▸ hN)) x).symm
  have hreg (x : N) (hx : x.1.2 = b) : (𝓡∂ n).IsInteriorPoint x ∧
      mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (fun x : N => x.1.2) x ≠ 0 := by
    have hi := isInteriorPoint_of_mem_Ioo hN hval (hx ▸ hb)
    refine ⟨hi, mfderiv_height_ne_zero hval hi ?_⟩
    rwa [Subtype.range_coe, hx]
  obtain ⟨cQ, hQ, hi, hd, hQb⟩ := exists_manifold_sublevel
    (h := fun x : N => x.1.2) (contDiff_snd.contMDiff.comp hval.contMDiff) hreg
  let Q : Set N := {x | x.1.2 ≤ b}
  have : CompactSpace Q := isCompact_iff_compactSpace.1
    (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const).isCompact
  -- the parts of the embeddings near `j₀` that go to `Q`, stretched
  have hb2 (c : ℝ) : 0 < max c (b / 2) := lt_max_of_lt_right (half_pos hb.1)
  obtain ⟨S, hS, hSx⟩ := exists_emb_affine_comp (T := ℝ × Emb (V × ℝ) (𝓡∂ n) N) (Q := Q) hi
    Subtype.val_injective hd continuous_snd
    (A := fun q => (ContinuousLinearMap.inl ℝ V ℝ).comp (.fst ℝ V ℝ) +
      (max q.1 (b / 2))⁻¹ • (ContinuousLinearMap.inr ℝ V ℝ).comp (.snd ℝ V ℝ))
    (continuous_const.add (((continuous_fst.max continuous_const).inv₀ fun q => (hb2 _).ne').smul
      continuous_const)) (fun q p p' hp => by
        simpa [Prod.ext_iff, (hb2 q.1).ne'] using hp) (c := 0) continuous_const
  have hSx' {c : ℝ} (hc : b / 2 ≤ c) (g : Emb (V × ℝ) (𝓡∂ n) N) (x : Q) :
      (S (c, g)).1 x = ((g.1 x).1, c⁻¹ * (g.1 x).2) := by
    rw [hSx, max_eq_left hc]
    simp
  have hSr {c : ℝ} (hc : b / 2 ≤ c) (g : Emb (V × ℝ) (𝓡∂ n) N) :
      range (S (c, g)).1 = rescale V 0 c (g.1 '' Q) := by
    have hc0 : c ≠ 0 := ((half_pos hb.1).trans_le hc).ne'
    ext ⟨v, s⟩
    constructor
    · rintro ⟨x, hx⟩
      rw [hSx' hc, Prod.mk_inj] at hx
      exact ⟨x, x.2, by simp [← hx.1, ← hx.2, hc0]⟩
    · rintro ⟨x, hx, hgx⟩
      exact ⟨⟨x, hx⟩, by simp [hSx' hc, hgx, hc0]⟩
  have hbb : b / 2 ≤ b := (half_lt_self hb.1).le
  have hj₀Q : j₀.1 '' Q = N ∩ slab V 0 b := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, (hsub x.2).1, hx⟩
    · exact fun hp => ⟨⟨p, hp.1⟩, hp.2.2, rfl⟩
  have h0 := hSr hbb j₀
  rw [hj₀Q] at h0
  rw [← h0]
  refine ⟨range_mem_properSubmanifolds (S (b, j₀)).2 (fun x => ?_) ?_, fun W hW hmem => ?_⟩
  · rw [hSx' hbb]
    exact ⟨mul_nonneg (inv_nonneg.2 hb.1.le) (hsub x.1.2).1,
      (inv_mul_le_iff₀ hb.1).2 ((mul_one b).symm ▸ x.2)⟩
  · ext x
    have hx : x.1.1.2 ≤ b := x.2
    rw [mem_preimage, mem_ofPred_eq, hSx' hbb, ModelWithCorners.boundary]
    refine Iff.trans ?_ (hQb x).symm
    rw [hbx, inv_mul_eq_one₀ hb.1.ne', eq_comm (a := b), mul_eq_zero, inv_eq_zero,
      or_iff_right hb.1.ne', or_iff_left (hx.trans_lt hb.2).ne]
    rfl
  -- the parts of the manifolds near `N`
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1
    ((isOpen_imageTopology_iff (V × ℝ) (𝓡∂ n)).1 hW Q inferInstance cQ hQ inferInstance)
  have hOW' (f : Emb (V × ℝ) (𝓡∂ n) Q) (hf : range f.1 ∈ properSubmanifolds V n) :
      f ∈ O ↔ ⟨range f.1, hf⟩ ∈ W := Set.ext_iff.1 hOW ⟨f, hf⟩
  have hr : 0 < min b (1 - b) := lt_min hb.1 (sub_pos.2 hb.2)
  have hr' (x : N) (hx : |x.1.2 - b| ≤ min b (1 - b) / 2) : (𝓡∂ n).IsInteriorPoint x := by
    have h1 := min_le_left b (1 - b)
    have h2 := min_le_right b (1 - b)
    obtain ⟨h3, h4⟩ := abs_le.1 hx
    exact isInteriorPoint_of_mem_Ioo hN hval ⟨by linarith, by linarith⟩
  obtain ⟨g, hg, hgr⟩ := exists_emb_sublevel j₀ (half_pos hr) hr' fun x hx => (hreg x hx).2
  have h1 : ∀ᶠ q in 𝓝 (b, j₀), S (q.1, g q) ∈ O :=
    (hS.continuousAt (x := (b, j₀))).tendsto.comp (continuousAt_fst.tendsto.prodMk_nhds hg)
      |>.eventually (hO.mem_nhds ((hOW' _ _).2 hmem))
  have h2 : ∀ᶠ q : ℝ × Emb (V × ℝ) (𝓡∂ n) N in 𝓝 (b, j₀), range q.2.1 ∈ properSubmanifolds V n →
      ∀ h' : rescale V 0 q.1 (range q.2.1 ∩ slab V 0 q.1) ∈ properSubmanifolds V n,
        ⟨_, h'⟩ ∈ W := by
    filter_upwards [h1, hgr, continuousAt_fst.eventually (eventually_ge_nhds (half_lt_self hb.1))]
      with q hq1 hq2 hq3 h3 h'
    have h4 : range (S (q.1, g q)).1 = rescale V 0 q.1 (range q.2.1 ∩ slab V 0 q.1) := by
      rw [hSr hq3]
      refine congrArg _ (hq2.trans (Set.ext fun p => and_congr_right fun hp => ?_))
      exact (and_iff_right (h3.2.1 hp).1).symm
    simpa only [h4] using (hOW' _ (h4 ▸ h')).1 hq1
  rw [nhds_prod_eq] at h2 ⊢
  obtain ⟨pa, ha, pb, hpb, hp⟩ := eventually_prod_iff.1 h2
  have h5 := eventually_exists_range_eq (S := properSubmanifolds V n) (f₀ := j₀)
    (hj₀.symm ▸ hN) hpb
  simp only [hj₀] at h5
  filter_upwards [ha.prod_mk h5] with p hp1
  obtain ⟨f, hf, hfp⟩ := hp1.2
  simpa only [hfp, p.2.2, true_imp_iff] using hp hp1.1 hf

/-- The part of `N` below a transverse level, stretched to `V × [0, 1]`, lies in `Sub(V)`. -/
theorem lowerPart_mem (hN : N ∈ properSubmanifolds V n) (hb : b ∈ Ioo 0 1)
    (h : IsTransverseAt V N b) : rescale V 0 b (N ∩ slab V 0 b) ∈ properSubmanifolds V n :=
  (exists_lowerPart hN hb h).fst

/-- The part of a submanifold below a transverse level varies continuously. -/
theorem continuous_lowerPart {T : Type*} [TopologicalSpace T] {b : T → ℝ} (hb : Continuous b)
    {N P : T → properSubmanifolds V n} (hN : Continuous N) (h01 : ∀ t, b t ∈ Ioo 0 1)
    (h : ∀ t, IsTransverseAt V (N t) (b t))
    (hP : ∀ t, (P t : Set (V × ℝ)) = rescale V 0 (b t) (N t ∩ slab V 0 (b t))) : Continuous P := by
  refine continuous_iff_continuousAt.2 fun t => tendsto_nhds.2 fun W hW ht => ?_
  have hP' (t : T) : P t ∈ W ↔ ∀ h', ⟨rescale V 0 (b t) (N t ∩ slab V 0 (b t)), h'⟩ ∈ W := by
    simp only [← hP]
    exact ⟨fun h _ => h, fun h => h (P t).2⟩
  obtain ⟨h1, h2⟩ := exists_lowerPart (N t).2 (h01 t) (h t)
  exact ((hb.continuousAt.prodMk hN.continuousAt).eventually (h2 W hW ((hP' t).1 ht h1))).mono
    fun t' => (hP' t').2

end FurtherNotions.EmbeddedCut
