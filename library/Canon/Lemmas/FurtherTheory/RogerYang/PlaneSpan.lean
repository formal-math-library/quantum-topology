/-
Multicurves span the classical limit.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.ChangeOfCoefficients
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneCurves
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit

/-!
# The classes of multicurves span the classical limit

A crossingless link projects to a multicurve and has its class in the classical limit.  As reduced
links span, so do the classes of multicurves.

## Main definitions and results

* `FurtherTheory.RogerYang.coreCurves c a`: the curves below the cores of bands.
* `Skein.RogerYang.Link.IsCrossingless.multicurve`: the projection of a crossingless link.
* `FurtherTheory.RogerYang.ForgetsHeights.mk_eq_of_isCrossingless`: it has the class of the link.
* `FurtherTheory.RogerYang.ForgetsHeights.span_eq_top`: the classes of multicurves span.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- The core of an immersed band with vertical framing projects to an immersed curve. -/
theorem mfderivWithin_core_ne_zero {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β (S ×ˢ Icc (-1) 1))
    (hv : ∀ q ∈ S ×ˢ Icc (-1 : ℝ) 1, (β q).1 = (β (q.1, 0)).1) {s : ℝ} (hs : s ∈ S)
    (hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β (S ×ˢ Icc (-1) 1) (s, 0))) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (β (s, 0)).1) S s ≠ 0 := by
  intro h0
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hp : (s, (0 : ℝ)) ∈ S ×ˢ Icc (-1 : ℝ) 1 := ⟨hs, h00⟩
  have hT : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (S ×ˢ Icc (-1 : ℝ) 1) (s, (0 : ℝ)) :=
    ((hS.prod (uniqueDiffOn_Icc (by norm_num))) _ hp).uniqueMDiffWithinAt
  have hD := ((hβ _ hp).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h1 := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (β (s, 0))).comp_hasMFDerivWithinAt _ hD
  -- the core
  have hk : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun s => (β (s, 0)).1) S s :=
    contMDiff_fst.contMDiffAt.comp_contMDiffWithinAt s (ContMDiffWithinAt.comp
      (t := S ×ˢ Icc (-1 : ℝ) 1) s (hβ _ hp) (f := fun s : ℝ => ((s, 0) : ℝ × ℝ))
      (contDiff_id.prodMk contDiff_const).contDiffWithinAt.contMDiffWithinAt
      fun t ht => ⟨ht, h00⟩)
  have hk' := (hk.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hf : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ)
      (S ×ˢ Icc (-1 : ℝ) 1) (s, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    (hasFDerivAt_fst.hasFDerivWithinAt).hasMFDerivWithinAt
  have h2 := HasMFDerivWithinAt.comp (s, (0 : ℝ)) (u := S) hk' hf fun q hq => hq.1
  have h3 := h2.congr_mono (f₁ := Prod.fst ∘ β) (fun q hq => hv q hq) rfl subset_rfl
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β (S ×ˢ Icc (-1) 1) (s, 0)
  have hinj : Function.Injective D := hinj
  have h4 : ∀ x, (D x).1 = 0 := fun x =>
    (DFunLike.congr_fun (hT.eq h1 h3) x).trans (DFunLike.congr_fun h0 x.1)
  have h5 : D ((D (0, 1)).2, -(D (1, 0)).2) = D 0 := by
    rw [show ((D (0, 1)).2, -(D (1, 0)).2) =
      (D (0, 1)).2 • ((1 : ℝ), (0 : ℝ)) - (D (1, 0)).2 • ((0 : ℝ), (1 : ℝ)) by simp, map_sub,
      map_smul, map_smul, map_zero]
    exact Prod.ext (by simp [h4]) (by simp [mul_comm])
  have h6 : D (0, 1) = D 0 := by
    rw [map_zero]
    exact Prod.ext (h4 _) (congrArg Prod.fst (hinj h5))
  exact one_ne_zero (α := ℝ) (congrArg Prod.snd (hinj h6))

/-- The curves of the surface below the cores of the bands. -/
def coreCurves {n m : ℕ} (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ) :
    Fin n ⊕ Fin m → ℝ → Sbar :=
  Sum.elim (fun i t => (c i (t, 0)).1) fun j t => (a j (t, 0)).1

variable {V : Set Sbar} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- Bands with vertical framing lie over immersed curves. -/
theorem isShadow_coreCurves (h : IsLinkParam V c a)
    (hc : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = (c i (s, 0)).1)
    (ha : ∀ j, ∀ q ∈ bandRect, (a j q).1 = (a j (q.1, 0)).1) : IsShadow V (coreCurves c a) := by
  obtain ⟨⟨h1, h2, h3, -⟩, h4, h5, h6, -, h7, -⟩ := h
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  refine ⟨fun i => ?_, fun i t => congrArg Prod.fst (h2 i t 0), fun i t => ?_, fun i t => ?_,
    fun j => ?_, fun j t ht => ?_, fun j t ht => h7 j (t, 0) ⟨ht, h00⟩⟩
  · exact contMDiff_fst.comp ((h1 i).comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ))
      (contDiff_id.prodMk contDiff_const).contMDiff)
  · have hmem : univ ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 (t, (0 : ℝ)) :=
      prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
    have := mfderivWithin_core_ne_zero uniqueDiffOn_univ (β := c i) (h1 i).contMDiffOn
      (fun q hq => hc i q.1 q.2 (abs_le.2 hq.2)) (mem_univ t) (by
        rw [mfderivWithin_of_mem_nhds hmem]
        exact h3 i t 0 (by simp))
    rwa [mfderivWithin_univ] at this
  · exact h4 _ ⟨i, t, 0, by simp, rfl⟩
  · exact contMDiff_fst.comp_contMDiffOn ((h5 j).comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ))
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun t ht => ⟨ht, h00⟩)
  · have := mfderivWithin_core_ne_zero (uniqueDiffOn_Icc zero_lt_one) (β := a j) (h5 j) (ha j) ht
      (h6 j (t, 0) ⟨ht, h00⟩)
    have hinj : ∀ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), A ≠ 0 → Function.Injective A :=
      fun A hA x y e => by
        have h8 : (x - y) • A 1 = 0 := by
          rw [← map_smul, smul_eq_mul, mul_one, map_sub, e, sub_self]
        rcases smul_eq_zero.1 h8 with h9 | h9
        · exact sub_eq_zero.1 h9
        · exact absurd (ContinuousLinearMap.ext_ring (by simpa using h9)) hA
    exact hinj _ this

/-- The projection of a crossingless link has no multiple point but the ends of the arcs. -/
theorem finite_multiplePoints_coreCurves [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {L : Link V}
    (h : L.IsCrossingless c a) : (multiplePoints (coreCurves c a)).Finite := by
  obtain ⟨h0, -, -, -, hx⟩ := h
  obtain ⟨⟨-, -, -, h3, -⟩, h4, -, -, h5, h7, -, -, h8⟩ := h0
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  refine ((finite_range fun j => (a j (0, 0)).1).union
    (finite_range fun j => (a j (1, 0)).1)).subset ?_
  rintro x ⟨κ, κ', t, ht, t', ht', e, e', hs⟩
  have hcore : ∀ κ : Fin n ⊕ Fin m, ∀ t ∈ coreDom (n := n) (m := m) κ,
      Sum.elim c a κ (t, 0) ∈ (⋃ i, range fun s => c i (s, 0)) ∪
        ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 := by
    rintro (i | j) t ht
    · exact .inl (mem_iUnion.2 ⟨i, t, rfl⟩)
    · exact .inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)
  have hval : ∀ (κ : Fin n ⊕ Fin m) (t : ℝ), coreCurves c a κ t = (Sum.elim c a κ (t, 0)).1 := by
    rintro (i | j) t <;> rfl
  by_cases hV : x ∈ V
  · have hV' : coreCurves c a κ t ∈ V := e ▸ hV
    rcases κ with i | j
    · exact absurd hV' (h4 _ ⟨i, t, 0, by simp, rfl⟩)
    · rcases (h7 j (t, 0) ⟨ht, h00⟩).1 hV' with h | h
      · obtain rfl : t = 0 := h
        exact .inl ⟨j, e⟩
      · obtain rfl : t = 1 := h
        exact .inr ⟨j, e⟩
  · have h9 := hx _ (hcore κ t ht) _ (hcore κ' t' ht') (by rw [← hval, ← hval, e, e'])
      (by rw [← hval, e]; exact hV)
    refine absurd ?_ hs
    rcases κ with i | j <;> rcases κ' with i' | j'
    · obtain ⟨rfl, -, k, hk⟩ := h3 i i' t 0 t' 0 (by simp) (by simp) h9
      exact ⟨rfl, .inr ⟨rfl, k, hk⟩⟩
    · exact (disjoint_left.1 h8 ⟨i, t, 0, by simp, rfl⟩
        (mem_iUnion.2 ⟨j', (t', 0), ⟨ht', h00⟩, h9.symm⟩)).elim
    · exact (disjoint_left.1 h8 ⟨i', t', 0, by simp, rfl⟩
        (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, h00⟩, h9⟩)).elim
    · obtain ⟨rfl, h10⟩ := h5 j j' (t, 0) ⟨ht, h00⟩ (t', 0) ⟨ht', h00⟩ h9
      exact ⟨rfl, .inl (congrArg Prod.fst h10)⟩

/-- The projection of a crossingless link, as a multicurve. -/
def _root_.Skein.RogerYang.Link.IsCrossingless.multicurve [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    {L : Link V} (h : L.IsCrossingless c a) : Multicurve V :=
  ⟨n, m, coreCurves c a, isShadow_coreCurves h.1 h.2.2.1 h.2.2.2.1,
    finite_multiplePoints_coreCurves h⟩

/-- **The class of a crossingless link is the class of its projection.** -/
theorem ForgetsHeights.mk_eq_of_isCrossingless [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R] {w : V → Rˣ}
    (hw : ForgetsHeights o R w) {L : Link V} (h : L.IsCrossingless c a) :
    ClassicalLimit.mk o R w L = ClassicalLimit.mk o R w h.multicurve.link :=
  hw.mk_eq h.multicurve h.1 h.2.1 h.2.2.1 h.2.2.2.1

/-- **The classes of multicurves span the classical limit**, if reduced links span the skein module
at `q ^ (1/2) = 1` over some ring of coefficients. -/
theorem ForgetsHeights.span_eq_top [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    {S : Type*} {ι : S → Sbar} {o : Manifold.Orientation (𝓡 2) Sbar}
    {R' R : Type*} [CommRing R'] [CommRing R] {w' : ↥(range ι)ᶜ → R'ˣ} {w : ↥(range ι)ᶜ → Rˣ}
    (hw : ForgetsHeights o R w) (f : R' →+* R) (hf : ∀ v, f (w' v) = w v)
    (hspan : Submodule.span R' (Span.reducedSet ι o R' 1 w') = ⊤) :
    Submodule.span R (range fun γ : Multicurve (range ι)ᶜ => ClassicalLimit.mk o R w γ.link) =
      ⊤ := by
  -- the change of coefficients, from the skein module to the classical limit
  obtain ⟨p, hp⟩ : ∃ p : SkeinModule o R' 1 w' →ₛₗ[f] ClassicalLimit o R w,
      ∀ L, p (SkeinModule.mk o R' 1 w' L) = ClassicalLimit.mk o R w L := by
    let := LinkClass.monoid (V := (range ι)ᶜ)
    refine ⟨(Submodule.span R' (relators o R' 1 w')).liftQ
      ((RingQuot.mkAlgHom R _).toLinearMap.comp <|
        (MonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap.comp <|
          Finsupp.mapRange.linearMap f.toSemilinearMap)
      (Submodule.span_le.2 fun _ hx => (RingQuot.mkAlgHom_rel R (by
        rw [sub_zero]; exact mapRange_mem_relators o f (by simp) hf hx)).trans (map_zero _)),
      fun L => (Submodule.liftQ_apply _ _ _).trans ?_⟩
    show RingQuot.mkAlgHom R _
      (MonoidAlgebra.ofCoeff ((Finsupp.single (LinkClass.mk L) (1 : R')).mapRange f (map_zero f))) =
        _
    rw [Finsupp.mapRange_single, map_one, MonoidAlgebra.ofCoeff_single, ClassicalLimit.mk,
      MonoidAlgebra.of_apply]
  have key : ∀ y : SkeinModule o R' 1 w', p y ∈ Submodule.span R
      (range fun γ : Multicurve (range ι)ᶜ => ClassicalLimit.mk o R w γ.link) := fun y => by
    have hy : y ∈ Submodule.span R' (Span.reducedSet ι o R' 1 w') := hspan ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L, n, m, c, a, h, -, -, rfl⟩ := hy
      rw [hp, hw.mk_eq_of_isCrossingless h]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using ClassicalLimit.induction_on with
  | mk L => exact hp L ▸ key _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | smul r a ha => exact Submodule.smul_mem _ r ha

end FurtherTheory.RogerYang
