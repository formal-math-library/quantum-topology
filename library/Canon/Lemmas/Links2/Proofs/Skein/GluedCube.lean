import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Glue
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepEnds

/-!
# Gluing a tangle into a cube

Let a closed ribbon graph and a tangle in a cube show the same near the top and the bottom of the
cube.  Then there is a closed graph that shows the tangle in the cube and the first graph outside.

## Main result

* `Published2.Links.RibbonSkein.exists_graph_of_collars`
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.RibbonSkein

open Canon Canon.Skein Canon.Skein.RibbonTangle

universe v u w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ : ℝ}

/-- A boxed tangle has finitely many points at a height near the top or the bottom. -/
theorem finite_ribbonSet_height (hG : IsBoxed G δ) {h : ℝ} (hh : 1 - δ ≤ |h|) :
    {z ∈ (RibbonPicture.ofGraph G).ribbonSet | z 1 = h}.Finite := by
  have hfin : ∀ i, {t ∈ Icc (0 : ℝ) 1 | G.curve (.inr i) t 1 = h}.Finite := fun i => by
    have hc : IsCompact {t ∈ Icc (0 : ℝ) 1 | G.curve (.inr i) t 1 = h} :=
      isCompact_Icc.of_isClosed_subset
        ((continuousOn_coord G (.inr i) 1).preimage_isClosed_of_isClosed isClosed_Icc
          (isClosed_singleton : IsClosed {h})) fun t ht => ht.1
    refine hc.finite (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
    have hne := (hasDerivWithinAt_coord G (.inr i) 1 ht.1).eventually_ne (c := h)
      (hG.collar i t ht.1 (hh.trans_eq (congrArg abs ht.2.symm))).2.1
    refine Filter.inf_principal_eq_bot.2 (mem_nhdsWithin_iff_eventually.2 ?_)
    filter_upwards [eventually_nhdsWithin_iff.1 hne] with x hx hxt hxS
    exact hx ⟨hxS.1, hxt⟩ hxS.2
  refine (finite_iUnion fun i => (hfin i).image (G.curve (.inr i))).subset ?_
  rintro _ ⟨⟨_, ⟨i | i, t, ht, r, -, rfl⟩, rfl⟩, hz⟩
  · have := (hG.loop_mem i t).2
    change G.curve (.inl i) t 1 = h at hz
    change |G.curve (.inl i) t 1| < _ at this
    rw [hz] at this
    linarith
  · exact mem_iUnion.2 ⟨i, t, ⟨ht, hz⟩, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- **A tangle can be glued into a cube** of a closed graph that shows the same in collars of the
top and the bottom of the cube.  Outside the cube the graph does not change. -/
theorem exists_graph_of_collars {φ : EuclideanSpace ℝ (Fin 3) → M}
    {T₁ : ClosedEmbeddedRibbonGraph κ Coupon I M} {η : ℝ} (hφ : IsPositiveEmbedding o φ)
    (hG : IsBoxed G δ) (hη : 0 < η) (hηδ : η ≤ δ)
    (hside : ∀ z ∈ closedBox, φ z ∈ (RibbonPicture.ofGraph T₁.1).ribbonSet → |z 0| < 1 ∧ |z 2| < 1)
    (hcoupon : ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, T₁.1.coupon c p ∈
        φ '' {z ∈ modelBox | |z 1| < 1 - η}) ∨
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T₁.1.coupon c p ∉ φ '' closedBox)
    (hcollar : ∀ q : RibbonPoint κ I M, q.framed.proj ∈ φ '' {z ∈ closedBox | 1 - η ≤ |z 1|} →
      (q ∈ (RibbonPicture.ofGraph T₁.1).ribbons ↔
        q ∈ ((RibbonPicture.ofGraph G).map φ : RibbonPicture κ Coupon I M).ribbons)) :
    ∃ T : ClosedEmbeddedRibbonGraph κ Coupon I M,
      (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox) = (RibbonPicture.ofGraph G).map φ ∧
      (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ =
        (RibbonPicture.ofGraph T₁.1).restrict (φ '' closedBox)ᶜ := by
  have hinj := hφ.1.injective
  have himm : ∀ z, Function.Injective (mfderiv (𝓡 3) I φ z) := fun z => (hφ.bijective_mfderiv z).1
  set S := G.map hφ.2.1 hinj himm
  have hS : RibbonPicture.ofGraph S =
      ((RibbonPicture.ofGraph G).map φ : RibbonPicture κ Coupon I M) :=
    G.ofGraph_map hφ.2.1 hinj himm
  have hSset : (RibbonPicture.ofGraph S).ribbonSet = φ '' (RibbonPicture.ofGraph G).ribbonSet := by
    rw [hS]
    exact (image_image _ _ _).trans (image_image φ
      (fun d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => d.framed.proj) _).symm
  have hbox : ∀ z ∈ (RibbonPicture.ofGraph G).ribbonSet, |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1 := by
    rintro _ ⟨_, ⟨e, t, ht, r, -, rfl⟩, rfl⟩
    obtain ⟨h0, h1, h1', h2⟩ := hG.curve_mem e ht
    exact ⟨h0, abs_le.2 ⟨h1, h1'⟩, h2⟩
  obtain ⟨c, hηc, hc⟩ : ∃ c, 1 - η < c ∧ c < 1 := exists_between (by linarith)
  set U₀ : Set (EuclideanSpace ℝ (Fin 3)) := {z | |z 0| < 1 ∧ |z 1| < c ∧ |z 2| < 1}
  have hU₀ : IsOpen U₀ := by
    simp only [U₀, ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have hU : IsOpen (φ '' U₀) := hφ.1.isOpenMap _ hU₀
  have hUK : ∀ z ∈ U₀, z ∈ closedBox := fun z hz j => by
    fin_cases j
    exacts [hz.1.le, (hz.2.1.trans hc).le, hz.2.2.le]
  have hK : IsCompact {z ∈ closedBox | |z 1| ≤ c} :=
    isCompact_closedBox.inter_right
      (isClosed_le (f := fun z : EuclideanSpace ℝ (Fin 3) => |z 1|) (by fun_prop) continuous_const)
  have hcl : closure (φ '' U₀) ⊆ φ '' {z ∈ closedBox | |z 1| ≤ c} :=
    closure_minimal (image_mono fun z hz => ⟨hUK z hz, hz.2.1.le⟩)
      (hK.image hφ.1.continuous).isClosed
  set X₀ : Set (EuclideanSpace ℝ (Fin 3)) := {z ∈ (RibbonPicture.ofGraph G).ribbonSet | |z 1| = c}
  have hX₀ : X₀.Finite := by
    have h1 : 1 - δ ≤ |c| := le_abs.2 (.inl (by linarith))
    refine ((finite_ribbonSet_height hG h1).union
      (finite_ribbonSet_height hG (h := -c) (by rwa [abs_neg]))).subset ?_
    rintro z ⟨hz, h⟩
    exact (eq_or_eq_neg_of_abs_eq h).imp (⟨hz, ·⟩) (⟨hz, ·⟩)
  have hX : ((hX₀.image φ).toFinset : Set M) = φ '' X₀ := Finite.coe_toFinset _
  have hXU : ∀ z, φ z ∈ φ '' U₀ ∪ φ '' X₀ → |z 1| ≤ c := by
    rintro z (h | h)
    exacts [((hinj.mem_set_image.1 h).2.1).le, (hinj.mem_set_image.1 h).2.le]
  have hUXK : φ '' U₀ ∪ φ '' X₀ ⊆ φ '' closedBox := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact mem_image_of_mem φ (hUK z hz)
    · obtain ⟨h0, h1, h2⟩ := hbox z hz.1
      refine mem_image_of_mem φ fun j => ?_
      fin_cases j
      exacts [h0.le, h1, h2.le]
  have hcU : {z ∈ modelBox | |z 1| < 1 - η} ⊆ U₀ := fun z hz =>
    ⟨hz.1 0, hz.2.trans hηc, hz.1 2⟩
  have hcol : ∀ z ∈ closedBox, 1 - η ≤ |z 1| → φ z ∈ (RibbonPicture.ofGraph T₁.1).ribbonSet →
      z ∈ (RibbonPicture.ofGraph G).ribbonSet := by
    rintro z hz h1 ⟨q, hq, hqz⟩
    obtain ⟨d, hd, rfl⟩ := (hcollar q ⟨z, ⟨hz, h1⟩, hqz.symm⟩).1 hq
    exact ⟨d, hd, hinj hqz⟩
  have hSc : ∀ i, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.coupon i p ∈ φ '' U₀ := fun i p hp => by
    obtain ⟨h, h1⟩ := hG.coupon_mem i p hp
    exact mem_image_of_mem φ ⟨h 0, by linarith, h 2⟩
  obtain ⟨T', hT'⟩ := RibbonPicture.exists_glue T₁ S hU (hX₀.image φ).toFinset
    (by
      rw [hX, disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ h
      exact (hinj.mem_set_image.1 h).2.1.ne hz.2)
    (by
      rw [hX]
      rintro p ⟨hp, hpT⟩
      obtain ⟨z, ⟨hz, hz1⟩, rfl⟩ := hcl (closure_mono inter_subset_right hp)
      obtain ⟨h0, h2⟩ := hside z hz hpT
      rcases hz1.lt_or_eq with h | h
      · exact .inl (mem_image_of_mem φ ⟨h0, h, h2⟩)
      · exact .inr (mem_image_of_mem φ ⟨hcol z hz (by linarith) hpT, h⟩))
    (by
      rw [hX, hSset]
      rintro p ⟨hp, hpT⟩
      obtain ⟨z, ⟨hz, hz1⟩, rfl⟩ := hcl (closure_mono inter_subset_right hp)
      have hzG := hinj.mem_set_image.1 hpT
      rcases hz1.lt_or_eq with h | h
      · exact .inl (mem_image_of_mem φ ⟨(hbox z hzG).1, h, (hbox z hzG).2.2⟩)
      · exact .inr (mem_image_of_mem φ ⟨hzG, h⟩))
    (fun i => (hcoupon i).imp
      (fun h p hp => image_mono hcU (h p hp))
      fun h p hp hm => h p hp (hUXK (by rwa [hX] at hm)))
    (fun i => .inl (hSc i))
    (fun i b k hk hm => by
      rw [hX] at hm
      have h := hXU (G.edge i ((b : ℕ) : ℝ)).proj hm
      rw [(hG.free_mem i b ⟨k, hk⟩).2.1] at h
      exact hc.not_ge h)
    fun p hp => by
      rw [← Finset.mem_coe, hX] at hp
      obtain ⟨z, hz, rfl⟩ := hp
      obtain ⟨h0, -, h2⟩ := hbox z hz.1
      refine ⟨φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ 1 - η < |z 1| ∧ |z 1| < 1}, hφ.1.isOpenMap _ ?_,
        mem_image_of_mem φ ⟨h0, h2, hηc.trans_eq hz.2.symm, hz.2.trans_lt hc⟩, fun q hq => ?_⟩
      · simp only [ofPred_and]
        exact (isOpen_lt (by fun_prop) continuous_const).inter
          ((isOpen_lt (by fun_prop) continuous_const).inter
            ((isOpen_lt continuous_const (by fun_prop)).inter
              (isOpen_lt (by fun_prop) continuous_const)))
      · obtain ⟨y, ⟨h0, h2, h1, h1'⟩, hy⟩ := hq
        rw [hS]
        refine hcollar q ⟨y, ⟨fun j => ?_, h1.le⟩, hy⟩
        fin_cases j
        exacts [h0.le, h1'.le, h2.le]
  have hoff : ∀ z ∈ closedBox, |z 0| < 1 → |z 2| < 1 → φ z ∉ φ '' U₀ → 1 - η ≤ |z 1| :=
    fun z hz h0 h2 h => by
      by_contra hlt
      exact h (mem_image_of_mem φ ⟨h0, by linarith, h2⟩)
  refine ⟨T', ?_, ?_⟩
  · rw [hT', ← hS]
    refine Prod.ext (Set.ext fun q => ⟨?_, fun hq => ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨⟨hq, hn⟩ | ⟨hq, -⟩, z, hz, hzq⟩
      · have hqz : φ z ∈ (RibbonPicture.ofGraph T₁.1).ribbonSet := ⟨q, hq, hzq.symm⟩
        obtain ⟨h0, h2⟩ := hside z hz hqz
        rw [hS]
        exact (hcollar q ⟨z, ⟨hz, hoff z hz h0 h2 (hzq ▸ hn)⟩, hzq⟩).1 hq
      · exact hq
    · obtain ⟨z, hz, hzq⟩ : q.framed.proj ∈ φ '' (RibbonPicture.ofGraph G).ribbonSet :=
        hSset ▸ mem_image_of_mem _ hq
      obtain ⟨h0, h1, h2⟩ := hbox z hz
      have hzK : z ∈ closedBox := fun j => by
        fin_cases j
        exacts [h0.le, h1, h2.le]
      refine ⟨?_, z, hzK, hzq⟩
      by_cases hm : q.framed.proj ∈ φ '' U₀
      · exact .inr ⟨hq, hm⟩
      · exact .inl ⟨(hcollar q ⟨z, ⟨hzK, hoff z hzK h0 h2 (hzq ▸ hm)⟩, hzq⟩).2 (hS ▸ hq), hm⟩
    · rintro ⟨⟨⟨i, rfl⟩, p, hp⟩ | ⟨hw, -⟩, r, hr⟩
      · rcases hcoupon i with h | h
        · exact absurd (image_mono hcU (h p p.2)) hp
        · exact absurd hr (h r r.2)
      · exact hw
    · rintro ⟨i, rfl⟩
      let p : Icc (0 : ℝ × ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
      exact ⟨.inr ⟨⟨i, rfl⟩, p, hSc i p p.2⟩, p, image_mono hUK (hSc i p p.2)⟩
  · rw [hT']
    refine Prod.ext (Set.ext fun q => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨⟨hq, -⟩ | ⟨-, hm⟩, hn⟩
      · exact ⟨hq, hn⟩
      · exact absurd (image_mono hUK hm) hn
    · rintro ⟨hq, hn⟩
      exact ⟨.inl ⟨hq, fun hm => hn (image_mono hUK hm)⟩, hn⟩
    · rintro ⟨⟨hw, -⟩ | ⟨⟨i, rfl⟩, -⟩, r, hr⟩
      · exact ⟨hw, r, hr⟩
      · exact absurd (image_mono hUK (hSc i r r.2)) hr
    · rintro ⟨hw, r, hr⟩
      exact ⟨.inl ⟨hw, r, fun hm => hr (image_mono hUK hm)⟩, r, hr⟩

end Published2.Links.RibbonSkein

end
