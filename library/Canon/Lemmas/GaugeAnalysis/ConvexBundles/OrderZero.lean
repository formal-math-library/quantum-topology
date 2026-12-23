/-
Operators of order zero and the charts of a bifold atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Completions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GradientOrder

/-!
# Operators of order zero and the charts of an atlas

An operator on the smooth sections over the cylinder on a closed bifold has order zero if it has
order zero over some charts which cover.  So the derivative of a holonomy perturbation, which has
order zero over charts with convex domains, has order zero over every oriented atlas.

## Main results

* `InstantonWeb.isOrderZero_part_iff`: operators of order zero over some charts.
* `InstantonWeb.isOrderZero_gradientDeriv`: the derivative of a perturbation.
-/

open scoped Manifold ContDiff NNReal
open Set GaugeAnalysis InstantonFloer.Admissible
open FurtherProofs.InstantonKnot.Official (testSubmodule)

noncomputable section

namespace InstantonWeb

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {A A' : BifoldAtlas 3 I M S}

/-- Isomorphic spaces of sections have the same operators of order zero. -/
private theorem isOrderZero_of_equiv [T2Space M] {P : BifoldBundle A} {P' : BifoldBundle A'}
    (e : testSubmodule P ≃ₗ[ℝ] testSubmodule P')
    (ht : ∀ θ (hθ : ContDiff ℝ ∞ θ) (φ : testSubmodule P),
      (e ⟨timeMul θ φ, timeMul_mem_testSections hθ φ.2⟩ : ℝ → FramePair A') = timeMul θ (e φ))
    (hR : ∀ (φ : testSubmodule P) t, (e φ : ℝ → FramePair A') t = 0 →
      (φ : ℝ → FramePair A) t = 0)
    (hn : ∀ k, ∃ K ∈ compactCovers A, ∃ K' ∈ compactCovers A', ∀ φ : testSubmodule P,
      totalNormSq K' 0 k (e φ) = totalNormSq K 0 k φ)
    {Z : (ℝ → FramePair A) → ℝ → FramePair A} {Z' : (ℝ → FramePair A') → ℝ → FramePair A'}
    (h : IsOrderZero P Z)
    (hZ : ∀ φ : testSubmodule P, Z' (e φ) = e ⟨Z φ, h.mem_testSections φ φ.2⟩) :
    IsOrderZero P' Z' := by
  let W : testSubmodule P →ₗ[ℝ] testSubmodule P :=
    (h.isLinearMap.mk' _).codRestrict _ fun φ => h.mem_testSections φ φ.2
  have hs (φ : testSubmodule P') : Z' φ = e (W (e.symm φ)) := by
    refine Eq.trans ?_ (hZ (e.symm φ))
    rw [e.apply_symm_apply]
  refine ⟨fun φ hφ => ?_, ?_, fun θ hθ φ hφ => ?_, fun K hK R k => ?_⟩
  · rw [hs ⟨φ, hφ⟩]
    exact (e _).2
  · rw [show (fun φ : testSubmodule P' => Z' φ) = _ from funext hs]
    exact ((testSubmodule P').subtype ∘ₗ e.toLinearMap ∘ₗ W ∘ₗ e.symm.toLinearMap).isLinear
  · have h1 : e.symm ⟨timeMul θ φ, timeMul_mem_testSections hθ hφ⟩ =
        ⟨timeMul θ (e.symm ⟨φ, hφ⟩), timeMul_mem_testSections hθ (e.symm ⟨φ, hφ⟩).2⟩ := by
      rw [e.symm_apply_eq]
      refine Subtype.ext ((ht θ hθ _).trans ?_).symm
      rw [e.apply_symm_apply]
    rw [hs ⟨φ, hφ⟩, hs ⟨timeMul θ φ, timeMul_mem_testSections hθ hφ⟩, h1, ← ht θ hθ]
    exact congrArg (fun u => (e u : ℝ → FramePair A'))
      (Subtype.ext (h.timeMul_eq θ hθ _ (e.symm ⟨φ, hφ⟩).2))
  · obtain ⟨C, hC, C', hC', h1⟩ := hn k
    obtain ⟨a, ha, h2⟩ := exists_totalNormSq_le P' hK hC' 0 k
    obtain ⟨b, hb, h3⟩ := exists_totalNormSq_le P' hC' hK 0 k
    obtain ⟨c, h4⟩ := h.exists_le C hC R k
    lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    refine ⟨a * c * b, fun φ hφ hφR => ?_⟩
    have h5 := h1 (e.symm ⟨φ, hφ⟩)
    rw [e.apply_symm_apply] at h5
    rw [hs ⟨φ, hφ⟩]
    refine (h2 _ (e _).2).trans ?_
    rw [h1, ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ((h4 _ (e.symm ⟨φ, hφ⟩).2 fun t ht => hR _ t ?_).trans
      (mul_le_mul' le_rfl (h5.symm.le.trans (h3 φ hφ))))
    rw [e.apply_symm_apply]
    exact hφR t ht

section Part

variable {ι : Type} {κ : ι → A.Index} {hκ : A.Covers κ} (hi : κ.Injective) {Q : BifoldBundle A}
  {B : FrameOneForm A} (hB : Q.IsConnection B) {Z : (ℝ → FramePair A) → ℝ → FramePair A}
  {Z' : (ℝ → FramePair (A.part hκ)) → ℝ → FramePair (A.part hκ)}

/-- Sections are determined by their restrictions. -/
private theorem eq_of_partPath {u v : ℝ → FramePair A} (hu : ∀ t, u t ∈ pairForms Q)
    (hv : ∀ t, v t ∈ pairForms Q) (h : partPath hκ u = partPath hκ v) : u = v := by
  funext t
  have h1 := (pairForms Q).sub_mem (hu t) (hv t)
  have h2 := congrFun h t
  rw [← sub_eq_zero]
  exact Prod.ext (funext fun i => funext fun x => h1.1.eq_zero_of_part hκ fun j y _ _ =>
      sub_eq_zero.2 (congrFun₂ (congrArg Prod.fst h2) j y))
    (funext fun i => funext fun x => h1.2.eq_zero_of_part hκ fun j y _ _ =>
      sub_eq_zero.2 (congrFun₂ (congrArg Prod.snd h2) j y))

include hi hB in
/-- **An operator has order zero exactly if it has order zero over some charts** which cover. -/
theorem isOrderZero_part_iff [CompactSpace M] [T2Space M]
    (hZ : ∀ φ ∈ testSections Q, ∀ t, Z φ t ∈ pairForms Q)
    (h : ∀ φ ∈ testSections Q, Z' (partPath hκ φ) = partPath hκ (Z φ)) :
    IsOrderZero (Q.part hκ) Z' ↔ IsOrderZero Q Z := by
  let e := partSections (hκ := hκ) hi hB
  have he (φ : testSubmodule (Q.part hκ)) : partPath hκ (e.symm φ) = φ :=
    congrArg Subtype.val (e.apply_symm_apply φ)
  have ht {φ : testSubmodule Q} {t : ℝ} (h1 : (e φ : ℝ → FramePair (A.part hκ)) t = 0) :
      (φ : ℝ → FramePair A) t = 0 := by
    have h2 : partPath hκ (fun _ : ℝ => (φ : ℝ → FramePair A) t) = partPath hκ 0 :=
      funext fun _ => h1
    exact congrFun (eq_of_partPath (fun _ => φ.2.1 t) (fun _ => (pairForms Q).zero_mem) h2) 0
  constructor
  · intro h'
    refine isOrderZero_of_equiv e.symm (fun θ hθ φ => ?_) (fun φ t h1 => ?_) (fun k => ?_) h'
      fun φ => ?_
    · exact congrArg Subtype.val (e.symm_apply_eq.2 (Subtype.ext (congrArg (timeMul θ)
        (he φ).symm)) : _ = (⟨timeMul θ (e.symm φ), timeMul_mem_testSections hθ (e.symm φ).2⟩ :
          testSubmodule Q))
    · rw [← he]
      exact congrArg (a₁ := (e.symm φ : ℝ → FramePair A) t) (a₂ := 0)
        (fun v : FramePair A => (v.1 ∘ κ, v.2 ∘ κ)) h1
    · obtain ⟨C, hC, C', hC', h1⟩ := exists_totalNormSq_part (hκ := hκ) hi hB k
      exact ⟨C', hC', C, hC, fun φ => by rw [← h1, LinearEquiv.apply_symm_apply]⟩
    · refine eq_of_partPath (hκ := hκ) (hZ _ (e.symm φ).2) (e.symm _).2.1 ?_
      rw [he, ← h _ (e.symm φ).2, he]
  · intro h'
    exact isOrderZero_of_equiv e (fun _ _ _ => rfl) (fun φ t => ht)
      (exists_totalNormSq_part hi hB) h' fun φ => h φ φ.2

end Part

variable [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- The derivative of a perturbation over the charts `b` of an atlas, if the other charts have
convex domains and the charts `a` too. -/
private theorem isOrderZero_gradientDeriv_of_part {ι κ : Type} {a : ι → A.Index} {b : κ → A.Index}
    (ha : A.Covers a) {hb : A.Covers b} (hia : a.Injective) (hib : b.Injective)
    (hA : ∀ i, Convex ℝ (A.domain (a i))) (hA' : ∀ i ∉ range b, Convex ℝ (A.domain i))
    (ho : A.IsOriented) (g : BifoldMetric A) (π : Perturbation A U w) {P : BifoldBundle (A.part hb)}
    (L : SpinLift P (U \ (S ∪ w))) {C : ℝ → FrameOneForm (A.part hb)}
    (hC : ∀ t, P.IsConnection (C t)) (hs : ∀ i μ, ContDiffOn ℝ ∞
      (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ (A.part hb).domain i)) :
    IsOrderZero P fun u t =>
      (0, (π.onAtlas (A.part hb)).gradientDeriv (g.part hb) L (C t) (u t).2) := by
  obtain ⟨Q, rfl⟩ := exists_part_eq hb hib hA' P
  choose B hB hB' using fun t => exists_isConnection_part (hC t)
  obtain rfl : (fun t => B t ∘ b) = C := funext hB'
  have hu (t) : (((0 : FrameZeroForm A), B t - B 0) : FramePair A) ∈ pairForms Q :=
    ⟨(pairForms Q).zero_mem.1, isOneForm_sub (hB t) (hB 0)⟩
  have hs' := (isSmoothPath_sub_iff (hB 0)).1 ((isExpSmall_partPath_iff (hκ := hb) (T := ∅) hu).1
    ⟨(isSmoothPath_sub_iff ((hB 0).part hb)).2 hs, 1, one_pos, fun _ _ _ _ _ => ⟨0, by simp⟩⟩).1
  have hL : (L.ofPart hib).IsCompatible (L.ofPart hib) (U \ (S ∪ w)) fun _ _ => 1 :=
    BifoldConnection.isCompatible_refl _
  have hL' := (L.ofPart hib).part_isCompatible ha hia
  have h1 := FurtherProofs.Orbifold.Official.isOrderZero_gradientDeriv (g.part ha)
    (fun i j => ho (a i) (a j)) hA (π.onAtlas (A.part ha)) ((L.ofPart hib).part ha hia)
      (fun t => (hB t).part ha) fun i => hs' (a i)
  have hZ (φ) (hφ : φ ∈ testSections Q) (t : ℝ) :
      ((0, π.gradientDeriv g (L.ofPart hib) (B t) (φ t).2) : FramePair A) ∈ pairForms Q :=
    ⟨(pairForms Q).zero_mem.1, isOneForm_gradientDeriv (hB t) π g (hφ.1 t).2⟩
  have h2 := (isOrderZero_part_iff hia (hB 0) hZ fun φ hφ => funext fun t =>
    Prod.ext rfl (gradientDeriv_part (hB t) hL' π g (hφ.1 t).2)).1 h1
  exact (isOrderZero_part_iff hib (hB 0) hZ fun φ hφ => funext fun t =>
    Prod.ext rfl (gradientDeriv_part (hB t) hL π g (hφ.1 t).2)).2 h2

/-- **The derivative of a holonomy perturbation has order zero** along every smooth path of
connections over a closed oriented bifold. -/
theorem isOrderZero_gradientDeriv (g : BifoldMetric A) (ho : A.IsOriented) (π : Perturbation A U w)
    {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) {B : ℝ → FrameOneForm A}
    (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => B q.1 i q.2 μ) (univ ×ˢ A.domain i)) :
    IsOrderZero P fun u t => (0, π.gradientDeriv g L (B t) (u t).2) := by
  obtain ⟨A', h', h'', g', hA', ho', hg⟩ := ho.exists_joint_convex g
  have hC : ∀ i ∉ range (Sum.inr : A.Index → A'.Index ⊕ A.Index),
      Convex ℝ ((Sum.elim A'.domain A.domain : _ → Set (Coord 3)) i) := by
    rintro (i | j) hj
    exacts [hA' i, absurd (mem_range_self j) hj]
  have h1 := isOrderZero_gradientDeriv_of_part (A := A'.joint A h' h'') (a := Sum.inl)
    (b := Sum.inr) A'.exists_chart (hb := A.exists_chart) Sum.inl_injective Sum.inr_injective hA' hC
      ho' hg.joint (π.onAtlas _) (P := P) L hB hs
  rw [π.onAtlas_onAtlas] at h1
  rw [← π.onAtlas_self]
  exact h1

end InstantonWeb
