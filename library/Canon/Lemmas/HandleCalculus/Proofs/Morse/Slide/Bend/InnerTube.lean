/-
A tube put inside a thin neighbourhood of a core among squeezed tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Radial
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.TubeSystem
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Crossing

/-!
# Tubes inside a thin tube

One tube of a system is replaced by a tube read in a thin part of a tube `T` through a map of the
normal disc of radius two, and the others are squeezed into their discs of radius two.  As long as
the map is an embedding with values in the thin part this is a system, and smooth families of such
maps give isotopies.

## Main definitions

* `HandleCalculus.Cerf.IsNormalEmbedding δ F`: an embedding of the disc of radius two with
  values in the disc of radius `δ`.
* `HandleCalculus.Cerf.innerTubes K T j a ε F`: the system.

## Main results

* `HandleCalculus.Cerf.IsTubeSystem.comp_normals`.
* `HandleCalculus.Cerf.areIsotopicTubes_innerTubes`.
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- A smooth map which embeds the open disc of radius two in that of radius `δ`. -/
structure IsNormalEmbedding (δ : ℝ) (F : ℂ → ℂ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ F
  /-- It is injective on the disc. -/
  injOn : InjOn F (ball 0 2)
  /-- It is immersed on the disc. -/
  injective_fderiv : ∀ z ∈ ball (0 : ℂ) 2, Injective (fderiv ℝ F z)
  /-- Its values on the disc are small. -/
  norm_lt : ∀ z ∈ ball (0 : ℂ) 2, ‖F z‖ < δ

/-- The squeeze is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contDiff_id)

/-- The squeezed plane is in the disc of radius two. -/
theorem squeeze_mem_ball (w : ℂ) : squeeze w ∈ ball (0 : ℂ) 2 :=
  mem_ball_zero_iff.2 (norm_squeeze_lt w)

/-- An embedding of the disc after the squeeze is an embedding of the plane. -/
theorem IsNormalEmbedding.comp_squeeze {δ : ℝ} {F : ℂ → ℂ} (hF : IsNormalEmbedding δ F) :
    ContDiff ℝ ∞ (F ∘ squeeze) ∧ Injective (F ∘ squeeze) ∧
      ∀ w, Injective (fderiv ℝ (F ∘ squeeze) w) := by
  refine ⟨hF.contDiff.comp contDiff_squeeze, fun w w' h => injective_squeezeMix le_rfl
    zero_le_one (by norm_num) (hF.injOn (squeeze_mem_ball w) (squeeze_mem_ball w') h), fun w => ?_⟩
  rw [fderiv_comp w (hF.contDiff.differentiable (by simp) _)
    (contDiff_squeeze.differentiable (by simp) _), ContinuousLinearMap.coe_comp]
  exact (hF.injective_fderiv _ (squeeze_mem_ball w)).comp
    (injective_fderiv_squeezeMix le_rfl zero_le_one (by norm_num) w)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- Tubes read in shifted or reflected angles and immersed normal coordinates. -/
theorem IsTubeSystem.comp_normals {m : ℕ} {S : Set M} {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem S T) (a : Fin m → ℝ) {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    {g : Fin m → ℂ → ℂ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hinj : ∀ i, Injective (g i))
    (hd : ∀ i w, Injective (fderiv ℝ (g i) w)) :
    IsTubeSystem S fun i p => T i (a i + ε i * p.1, g i p.2) := by
  refine hT.comp (G := fun i p => (a i + ε i * p.1, g i p.2))
    (fun i => (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      ((hg i).comp contDiff_snd)) (fun i p => ?_) (fun i t w => ⟨rfl, ?_⟩)
    fun i s t w w' h2 hk => ⟨hinj i h2, ?_⟩
  · have h : HasFDerivAt (fun q : ℝ × ℂ => (a i + ε i * q.1, g i q.2))
        ((ε i • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((fderiv ℝ (g i) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
      ((hasFDerivAt_fst.const_mul (ε i)).const_add (a i)).prodMk
        (((hg i).differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
    rw [h.fderiv]
    intro u v e
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd'] at e
    have hε0 : ε i ≠ 0 := by rcases hε i with h | h <;> simp [h]
    exact Prod.ext (mul_left_cancel₀ hε0 e.1) (hd i p.2 e.2)
  · rcases hε i with h | h
    · exact ⟨1, by simp [h]; ring⟩
    · exact ⟨-1, by simp [h]; ring⟩
  · obtain ⟨k, hk⟩ := hk
    rcases hε i with h | h
    · exact ⟨k, by simp [h] at hk; linarith⟩
    · exact ⟨-k, by simp [h] at hk; push_cast; linarith⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Isotopic tubes in the level give a tube isotopy of regular nodes. -/
theorem Node.isTubeIsotopy_of_areIsotopicTubes {N : Node M} (hN : N.IsRegular)
    {K K' : Fin N.count → ℝ × ℂ → M} (h : AreIsotopicTubes N.level K K') :
    (N.withTube K).IsRegular ∧ (N.withTube K').IsRegular ∧
      (N.withTube K).IsTubeIsotopy (N.withTube K') := by
  obtain ⟨H, hs, hH, h0, h1⟩ := h
  exact ⟨hN.withTube (h0 ▸ hH 0), hN.withTube (h1 ▸ hH 1),
    rfl, rfl, Equiv.refl _, H, hs, hH, h0, fun i => congrFun h1 i⟩

variable {m : ℕ}

/-- The tubes `K` squeezed, but the tube `j` replaced by `T` read through `F` after the
squeeze. -/
def innerTubes (K : Fin m → ℝ × ℂ → M) (T : ℝ × ℂ → M) (j : Fin m) (a ε : ℝ) (F : ℂ → ℂ) :
    Fin m → ℝ × ℂ → M :=
  Function.update (fun k p => K k (p.1, squeeze p.2)) j fun p =>
    T (a + ε * p.1, F (squeeze p.2))

variable {S : Set M} {K : Fin m → ℝ × ℂ → M} {T : ℝ × ℂ → M} {j : Fin m} {a ε δ : ℝ}
  (hK : IsTubeSystem S K) (hT : IsTubeSystem S fun _ : Fin 1 => T) (hε : ε = 1 ∨ ε = -1)
  (hav : ∀ k, k ≠ j → ∀ s w t z, ‖w‖ ≤ 2 → ‖z‖ < δ → K k (s, w) ≠ T (t, z))
include hK hT hε hav

omit [IsManifold (𝓡 4) ∞ M] in
/-- An embedding of the disc gives a system. -/
theorem isTubeSystem_innerTubes {F : ℂ → ℂ} (hF : IsNormalEmbedding δ F) :
    IsTubeSystem S (innerTubes K T j a ε F) := by
  obtain ⟨h1, h2, h3⟩ := hF.comp_squeeze
  have hA := hK.comp_normals (fun _ => 0) (ε := fun _ => 1) (fun _ => .inl rfl)
    (g := fun _ => squeeze) (fun _ => contDiff_squeeze)
    (fun _ => injective_squeezeMix le_rfl zero_le_one (by norm_num))
    (fun _ => injective_fderiv_squeezeMix le_rfl zero_le_one (by norm_num))
  simp only [zero_add, one_mul] at hA
  have hB := hT.comp_normals (fun _ => a) (ε := fun _ => ε) (fun _ => hε)
    (g := fun _ => F ∘ squeeze) (fun _ => h1) (fun _ => h2) (fun _ => h3)
  have hj : innerTubes K T j a ε F j = fun p => T (a + ε * p.1, F (squeeze p.2)) :=
    Function.update_self _ _ _
  have hk : ∀ k, k ≠ j → innerTubes K T j a ε F k = fun p => K k (p.1, squeeze p.2) :=
    fun k h => Function.update_of_ne h _ _
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i i' s t w w' e => ?_, fun i => ?_⟩
  · rcases eq_or_ne i j with rfl | h
    exacts [hj ▸ hB.contMDiff 0, hk i h ▸ hA.contMDiff i]
  · rcases eq_or_ne i j with rfl | h
    exacts [hj ▸ hB.periodic 0, hk i h ▸ hA.periodic i]
  · rcases eq_or_ne i j with rfl | h
    exacts [hj ▸ hB.mfderiv_injective 0, hk i h ▸ hA.mfderiv_injective i]
  · rcases eq_or_ne i j with rfl | h <;> rcases eq_or_ne i' i with rfl | h'
    · rw [hj] at e
      exact ⟨rfl, (hB.injective 0 0 s t w w' e).2⟩
    · rw [hj, hk i' h'] at e
      exact absurd e.symm
        (hav i' h' _ _ _ _ (norm_squeeze_lt w').le (hF.norm_lt _ (squeeze_mem_ball w)))
    · rw [hk _ h] at e
      exact hA.injective _ _ s t w w' e
    · rcases eq_or_ne i' j with rfl | h''
      · rw [hk i h, hj] at e
        exact absurd e
          (hav i h _ _ _ _ (norm_squeeze_lt w).le (hF.norm_lt _ (squeeze_mem_ball w')))
      · rw [hk i h, hk i' h''] at e
        exact hA.injective i i' s t w w' e
  · rcases eq_or_ne i j with rfl | h
    exacts [hj ▸ hB.mem 0, hk i h ▸ hA.mem i]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A smooth family of embeddings of the disc gives an isotopy. -/
theorem areIsotopicTubes_innerTubes {G : ℝ → ℂ → ℂ}
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => G q.1 q.2) (u, z))
    (hF : ∀ u ∈ Icc (0 : ℝ) 1, IsNormalEmbedding δ (G u)) :
    AreIsotopicTubes S (innerTubes K T j a ε (G 0)) (innerTubes K T j a ε (G 1)) := by
  set σ := Real.smoothTransition
  refine ⟨fun u => innerTubes K T j a ε (G (σ u)), fun i => ?_, fun u =>
    isTubeSystem_innerTubes hK hT hε hav
      (hF _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩), ?_, ?_⟩
  · rcases eq_or_ne i j with rfl | h
    · simp only [innerTubes, Function.update_self]
      have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (σ q.1, squeeze q.2.2) :=
        (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
          (contDiff_squeeze.comp contDiff_snd.snd)
      have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (a + ε * q.2.1, G (σ q.1) (squeeze q.2.2)) :=
        (contDiff_const.add (contDiff_const.mul contDiff_snd.fst)).prodMk
          (contDiff_iff_contDiffAt.2 fun q => ContDiffAt.comp (g := fun r : ℝ × ℂ => G r.1 r.2) q
            (hG _ ⟨Real.smoothTransition.nonneg q.1, Real.smoothTransition.le_one q.1⟩ _)
            hin.contDiffAt)
      exact (hT.contMDiff 0).comp (contMDiff_triple_of_contDiff hs)
    · simp only [innerTubes, Function.update_of_ne h]
      have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.2.1, squeeze q.2.2) :=
        contDiff_snd.fst.prodMk (contDiff_squeeze.comp contDiff_snd.snd)
      exact (hK.contMDiff i).comp (contMDiff_triple_of_contDiff hs)
  · simp [σ, Real.smoothTransition.zero]
  · simp [σ, Real.smoothTransition.one]

end HandleCalculus.Cerf

end
