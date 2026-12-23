/-
Isotopy classes and skein relations of framed oriented links under embeddings beside fixed bands.
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.UpdateComp
import Mathlib.Topology.Homotopy.Basic

/-!
# Embeddings beside a fixed family of bands

Let `j : M → N` be a smooth injective orientation-preserving map and `c` a family of bands of `N`
missing its range.  Isotopy classes of framed oriented links, skein triples, twists of the
framing and trivial circles of `M` are carried to those of `N` by placing `c` beside the image.

## Main statements

* `Skein.OrientedLinkClass.mk_eq_of_reindex`: renumbered families have the same class.
* `Skein.OrientedFramedLink.Isotopic.mk_comp_append`: isotopic links go to equal classes.
* `Homfly.IsFramedSkeinTriple.comp_append`, `Skein.IsFramingTwistAt.comp_append`,
  `Homfly.circleBand_comp`: the three relations are carried along.
-/


namespace Skein

open scoped Manifold ContDiff
open Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two families which differ by the numbering of their bands have the same isotopy class. -/
theorem OrientedLinkClass.mk_eq_of_reindex {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (σ : Fin n ≃ Fin n') (h : ∀ i, b i = b' (σ i)) :
    OrientedLinkClass.mk b hb = OrientedLinkClass.mk b' hb' :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨fun _ => b, σ, fun _ => 1,
    fun i => (hb.1 i).comp contDiff_snd.contMDiff, fun _ _ => hb, fun _ => abs_one, rfl,
    fun i s t => by simp [h i]⟩)

/-- Two families put together in either order have the same isotopy class. -/
theorem OrientedLinkClass.mk_append_comm {n m : ℕ} {b : Fin n → ℝ × ℝ → M}
    {c : Fin m → ℝ × ℝ → M} (h : IsBandFamily I (Fin.append b c))
    (h' : IsBandFamily I (Fin.append c b)) :
    OrientedLinkClass.mk (Fin.append b c) h = OrientedLinkClass.mk (Fin.append c b) h' := by
  refine mk_eq_of_reindex h h'
    (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)) fun i => ?_
  induction i using Fin.addCases <;> simp

/-- The last two of three families put together can be exchanged. -/
theorem OrientedLinkClass.mk_append_right_comm {n m l : ℕ} {b : Fin n → ℝ × ℝ → M}
    {c : Fin m → ℝ × ℝ → M} {d : Fin l → ℝ × ℝ → M}
    (h : IsBandFamily I (Fin.append (Fin.append b c) d))
    (h' : IsBandFamily I (Fin.append (Fin.append b d) c)) :
    OrientedLinkClass.mk (Fin.append (Fin.append b c) d) h =
      OrientedLinkClass.mk (Fin.append (Fin.append b d) c) h' := by
  refine mk_eq_of_reindex h h'
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      (((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        (Equiv.sumAssoc _ _ _).symm)).trans
        ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)))) fun i => ?_
  induction i using Fin.addCases with
  | left i => induction i using Fin.addCases <;> simp
  | right i => simp

/-- A family without bands is a family of bands. -/
theorem IsBandFamily.of_fin_zero (b : Fin 0 → ℝ × ℝ → M) : IsBandFamily I b :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The second of two families which form a family of bands together is one. -/
theorem IsBandFamily.of_append_right {n m : ℕ} {b : Fin n → ℝ × ℝ → M} {c : Fin m → ℝ × ℝ → M}
    (h : IsBandFamily I (Fin.append b c)) : IsBandFamily I c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i i' s t s' t' ht ht' he => ?_,
    fun i s t ht => ?_⟩
  · have := h1 (Fin.natAdd n i); rwa [Fin.append_right] at this
  · have := h2 (Fin.natAdd n i) s t; rwa [Fin.append_right] at this
  · have := h3 (Fin.natAdd n i) s t ht; rwa [Fin.append_right] at this
  · obtain ⟨hi, hk⟩ := h4 (Fin.natAdd n i) (Fin.natAdd n i') s t s' t' ht ht'
      (by rw [Fin.append_right, Fin.append_right]; exact he)
    exact ⟨(Fin.natAdd_inj n).1 hi, hk⟩
  · have := h5 (Fin.natAdd n i) s t ht; rwa [Fin.append_right] at this

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

omit [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] in
/-- Composition with a map respects putting two families together. -/
theorem comp_append_bands {n m : ℕ} (j : M → N) (b : Fin n → ℝ × ℝ → M)
    (c : Fin m → ℝ × ℝ → M) :
    (fun i p => j (Fin.append b c i p)) =
      Fin.append (fun i p => j (b i p)) fun i p => j (c i p) := by
  funext i p
  induction i using Fin.addCases <;> simp

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Replacing a band of the first of two families put together. -/
theorem append_update_left {n m : ℕ} (b : Fin n → ℝ × ℝ → M) (c : Fin m → ℝ × ℝ → M)
    (k : Fin n) (a : ℝ × ℝ → M) :
    Fin.append (update b k a) c = update (Fin.append b c) (Fin.castAdd m k) a := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    rcases eq_or_ne i k with rfl | hi
    · simp
    · rw [update_of_ne hi, update_of_ne ((Fin.castAdd_injective n m).ne hi), Fin.append_left]
  | right i =>
    rw [Fin.append_right, update_of_ne, Fin.append_right]
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
    omega

variable [IsManifold I ∞ M] [IsManifold I' ∞ N] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' N}

/-- Isotopic framed oriented links give, beside a fixed family outside the range of an
embedding, the same isotopy class. -/
theorem OrientedFramedLink.Isotopic.mk_comp_append {L L' : OrientedFramedLink I M}
    (h : L.Isotopic L') {j : M → N} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {m : ℕ} {c : Fin m → ℝ × ℝ → N} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) :
    OrientedLinkClass.mk (Fin.append (fun i p => j (L.2.1 i p)) c)
        (L.2.2.comp_append hj hinj ho hc hdisj).1 =
      OrientedLinkClass.mk (Fin.append (fun i p => j (L'.2.1 i p)) c)
        (L'.2.2.comp_append hj hinj ho hc hdisj).1 := by
  induction h with
  | rel L L' h =>
    obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := h
    refine Quotient.sound (Relation.EqvGen.rel _ _
      ⟨fun u => Fin.append (fun i p => j (F u i p)) c,
        finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl _)).trans finSumFinEquiv),
        Fin.append e fun _ => 1,
        contMDiff_bands_append (F := fun u i p => j (F u i p)) (F' := fun _ => c)
          (fun i => hj.comp (hF i)) (contMDiff_bands_const hc),
        fun u hu => ((hfam u hu).comp_append hj hinj ho hc hdisj).1, fun i => ?_, ?_, ?_⟩)
    · induction i using Fin.addCases <;> simp [he]
    · show Fin.append (fun i p => j (F 0 i p)) c = _
      rw [h0]
    · intro i s t
      induction i using Fin.addCases <;> simp [h1]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A positive twist of the framing stays one beside a fixed family outside the range of an
embedding. -/
theorem IsFramingTwistAt.comp_append [T2Space N] {n : ℕ} {b : Fin n → ℝ × ℝ → M} {k : Fin n}
    {a : ℝ × ℝ → M} (h : IsFramingTwistAt o b k a) {j : M → N} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Preserves o' j) {m : ℕ} {c : Fin m → ℝ × ℝ → N}
    (hc : IsBandFamily I' c) (hdisj : Disjoint (range j) (bandSet c)) :
    IsFramingTwistAt o' (Fin.append (fun i p => j (b i p)) c) (Fin.castAdd m k)
      fun p => j (a p) := by
  obtain ⟨hb, hb', ⟨ρ, hρ, hcore⟩, L, L', hL, hL', φ, hφ, ⟨l, d, hd, hLd, hflat⟩, e1, e2, e3⟩ := h
  have hB := hb.comp_append hj hinj ho hc hdisj
  have hB' := hb'.comp_append hj hinj ho hc hdisj
  rw [← update_comp_left j b k a, append_update_left] at hB'
  have hd' := hd.comp_append hj hinj ho hc hdisj
  refine ⟨hB.1, hB'.1, ⟨ρ, hρ, fun s => by rw [Fin.append_left]; exact congrArg j (hcore s)⟩,
    ⟨_, _, _, hB.1, rfl⟩, ⟨_, _, _, hB'.1, rfl⟩, rfl, rfl, j ∘ φ, hφ.comp hj hinj ho,
    ⟨_, _, hd'.1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show bandSet _ = bandSet _
    rw [hB.2, hd'.2, ← hL, hLd]
  · obtain ⟨i, t₀, c₀, e₀, hc₀, he₀, hwin⟩ := hflat
    exact ⟨Fin.castAdd m i, t₀, c₀, e₀, hc₀, he₀,
      fun t ht s hs => by rw [Fin.append_left]; exact congrArg j (hwin t ht s hs)⟩
  · show bandSet _ ∩ _ = _
    rw [hB.2, image_comp, image_comp, image_union_inter_image hinj hdisj, ← hL, e1]
  · show bandSet _ ∩ _ = _
    rw [hB'.2, image_comp, image_comp, image_union_inter_image hinj hdisj, ← hL', e2]
  · show bandSet _ \ _ = bandSet _ \ _
    rw [hB.2, hB'.2, image_comp, image_union_diff_image hinj hdisj,
      image_union_diff_image hinj hdisj, ← hL, ← hL', e3]

end Skein

namespace Homfly

open scoped Manifold ContDiff
open Set Function Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' N}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] in
/-- The trivial circle of a composed ball is the image of the trivial circle. -/
theorem circleBand_comp (j : M → N) (φ : EuclideanSpace ℝ (Fin 3) → M) :
    circleBand (j ∘ φ) = fun i p => j (circleBand φ i p) :=
  rfl

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] in
/-- The trivial circle of a ball lies in the ball. -/
theorem bandSet_circleBand_subset (φ : EuclideanSpace ℝ (Fin 3) → M) :
    bandSet (circleBand φ) ⊆ φ '' standardBall := by
  rintro x ⟨i, s, t, ht, rfl⟩
  refine mem_image_of_mem φ fun k => ?_
  have habs := abs_le.1 ht
  have hr : |3 / 2 + t / 2| ≤ (2 : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
  have key : ∀ w : ℝ, |w| ≤ 1 → |3 / 2 + t / 2| * |w| ≤ 3 := fun w hw =>
    le_trans (mul_le_mul hr hw (abs_nonneg _) zero_le_two) (by norm_num)
  fin_cases k
  · simpa [flatRing, abs_mul] using key _ (Real.abs_cos_le_one _)
  · simpa [flatRing, abs_mul] using key _ (Real.abs_sin_le_one _)
  · simp [flatRing]

omit [TopologicalSpace M] [TopologicalSpace N] in
/-- Running along is kept beside a fixed family outside the range of an injective map. -/
theorem RunsAlong.comp_append {n m l : ℕ} {U : Set M} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin m → ℝ × ℝ → M} (h : RunsAlong U b b') {j : M → N} (c : Fin l → ℝ × ℝ → N) :
    RunsAlong (j '' U) (Fin.append (fun i p => j (b i p)) c)
      (Fin.append (fun i p => j (b' i p)) c) := by
  intro i s hs
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left] at hs
    obtain ⟨i', ε, ρ, hε, hρ, he⟩ := h i s fun hmem => hs (mem_image_of_mem j hmem)
    exact ⟨Fin.castAdd l i', ε, ρ, hε, hρ, fun u hu => by
      rw [Fin.append_left, Fin.append_left]; exact congrArg j (he u hu)⟩
  | right i =>
    exact ⟨Fin.natAdd m i, 1, id, one_pos, strictMonoOn_id, fun u _ => by
      rw [Fin.append_right, Fin.append_right]; rfl⟩

/-- A skein triple stays one beside a fixed family outside the range of an embedding. -/
theorem IsFramedSkeinTriple.comp_append {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → M}
    {bz : Fin m → ℝ × ℝ → M} (h : IsFramedSkeinTriple o bp bm bz) {j : M → N}
    (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j) {l : ℕ}
    {c : Fin l → ℝ × ℝ → N} (hc : IsBandFamily I' c) (hdisj : Disjoint (range j) (bandSet c)) :
    IsFramedSkeinTriple o' (Fin.append (fun i p => j (bp i p)) c)
      (Fin.append (fun i p => j (bm i p)) c) (Fin.append (fun i p => j (bz i p)) c) := by
  obtain ⟨φ, hφ, hp, hm, hz, ⟨i, t₀, u, e, hu, he, hwin⟩, ⟨i', t₀', u', e', hu', he', hwin'⟩,
    hinter, hout, hzin, hzout, hr, hr'⟩ := h
  have hP := hp.comp_append hj hinj ho hc hdisj
  have hZ := hz.comp_append hj hinj ho hc hdisj
  refine ⟨j ∘ φ, hφ.comp hj hinj ho, hP.1, (hm.comp_append hj hinj ho hc hdisj).1, hZ.1,
    ⟨Fin.castAdd l i, t₀, u, e, hu, he, fun t ht s hs => ?_⟩,
    ⟨Fin.castAdd l i', t₀', u', e', hu', he', fun t ht s hs => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.append_left, Fin.append_left]
    exact ⟨congrArg j (hwin t ht s hs).1, congrArg j (hwin t ht s hs).2⟩
  · rw [Fin.append_left, Fin.append_left]
    exact ⟨congrArg j (hwin' t ht s hs).1, congrArg j (hwin' t ht s hs).2⟩
  · rw [hP.2, image_comp, image_comp, image_union_inter_image hinj hdisj, hinter]
  · intro k s t ht hn
    induction k using Fin.addCases with
    | left k =>
      rw [Fin.append_left] at hn ⊢
      rw [Fin.append_left]
      refine congrArg j (hout k s t ht fun hmem => hn ?_)
      rw [image_comp]
      exact mem_image_of_mem j hmem
    | right k => rw [Fin.append_right, Fin.append_right]
  · rw [hZ.2, image_comp, image_comp, image_union_inter_image hinj hdisj, hzin]
  · rw [hZ.2, hP.2, image_comp, image_union_diff_image hinj hdisj,
      image_union_diff_image hinj hdisj, hzout]
  · rw [image_comp]
    exact hr.comp_append c
  · rw [image_comp]
    exact hr'.comp_append c

end Homfly
