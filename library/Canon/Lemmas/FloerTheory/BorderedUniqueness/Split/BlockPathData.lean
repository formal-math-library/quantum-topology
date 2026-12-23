/-
Scaled split paths that are paths of data.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DataRefinement
import Canon.Lemmas.FloerApplications.Based.Stab.SplitPair
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPath

/-!
# Scaled split paths of data

Let `C` and `K` be compact cores in disjoint open sets and `J` a nearly symmetric path of the
right tuples that is the complex structure at tuples with a point outside `K`.  For every open set
`N` containing the closed set of the left tuples with a marked point, a repeated point or a point
outside the interior of `C` there is a cut-off whose scaled product is a scaled split path, and a
path of data with the given marked points and metric.

## Main results

* `FloerTheory.BorderedUniqueness.isScaledSplit_blockPath`: scaled products are scaled split paths.
* `FloerTheory.BorderedUniqueness.isNearlySymmetricPathFor_blockPath`: they are nearly symmetric.
* `FloerTheory.BorderedUniqueness.exists_isScaledSplit_isPath`: scaled split paths of data exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter SymmetricProductSpace FloerAnalysis HeegaardFloer FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {dL dR : ℕ} {U W : Set S} (hU : IsOpen U) (hW : IsOpen W) (hd : Disjoint U W) {C K : Set S}
  (hC : IsCompact C) (hCU : C ⊆ U) (hK : IsCompact K) (hKW : K ⊆ W)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
  {V : Set (SymmetricProductSpace S dR)}
  (hV : SymmetricProductSpace.mk '' {p : Fin dR → S | ¬ Function.Injective p} ⊆ V)
  {J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR)}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
  (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace S dR,
    (∃ p ∈ points y, p ∉ K) → ∀ v : Fin dR → ℂ, J s y v = Complex.I • v)
  {χ : SymmetricProductSpace S dL → ℝ} (hχ : ContMDiff 𝓘(ℝ, Fin dL → ℂ) 𝓘(ℝ, ℝ) ∞ χ)
  (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχC : ∀ x, (∃ p ∈ points x, p ∉ C) → χ x = 0)

/-- A scaled map at a tuple with a point outside a core is multiplication by `i`. -/
private theorem scale_eq_mulI {C K : Set S} {χ : SymmetricProductSpace S dL → ℝ}
    {J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR)}
    (hχC : ∀ x, (∃ p ∈ points x, p ∉ C) → χ x = 0)
    (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace S dR,
      (∃ p ∈ points y, p ∉ K) → ∀ v : Fin dR → ℂ, J s y v = Complex.I • v)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : SymmetricProductSpace S dL × SymmetricProductSpace S dR}
    (hq : q ∉ coreBox C K) :
    Scaling.scaleToI (χ q.1) (Scaling.modelMap (J s q.2)) = Scaling.mulI (Fin dR → ℂ) := by
  by_cases h : ∀ a ∈ points q.1, a ∈ C
  · have h2 : ∃ p ∈ points q.2, p ∉ K := by
      by_contra h'
      push Not at h'
      exact hq ⟨h, h'⟩
    rw [show Scaling.modelMap (J s q.2) = Scaling.mulI (Fin dR → ℂ) from
      ContinuousLinearMap.ext (hJK s hs q.2 h2), Scaling.scaleToI_mulI]
  · push Not at h
    rw [hχC q.1 h, Scaling.scaleToI_zero]

include hχC hJK in
/-- Off the unions of pairs of the cores the scaled product is multiplication by `i`. -/
theorem blockPath_apply_of_notMem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {z : SymmetricProductSpace S (dL + dR)}
    (hz : z ∉ Stab.appendTuple '' coreBox (dL := dL) (dR := dR) C K) (v : Fin (dL + dR) → ℂ) :
    blockPath hU hW hd χ J s z v = Complex.I • v := by
  show blockMap hU hW hd χ (J s) z v = _
  rw [blockMap_eq_mulI hU hW hd fun hzt => scale_eq_mulI hχC hJK hs fun hq =>
    hz ⟨_, hq, (Stab.blockChart hU hW hd).right_inv hzt⟩]
  rfl

include hCU hKW hχ hχI hχC hJK in
/-- **Scaled products are scaled split paths**, for cut-offs that are one outside `N`. -/
theorem isScaledSplit_blockPath {N : Set (SymmetricProductSpace S dL)}
    (hN : ∀ x ∉ N, χ x = 1) : IsScaledSplit C K J N (blockPath hU hW hd χ J) :=
  ⟨χ, hχ, hχI, hχC, hN, fun _ hs =>
    ⟨fun _ hq v τ => blockMap_apply hU hW hd (coreBox_subset_source hU hW hd hCU hKW hq) v τ,
      fun _ hz => blockPath_apply_of_notMem hU hW hd hJK hχC hs hz⟩⟩

include hC hCU hK hKW hg hV hJ hJK hχ hχI hχC in
/-- Scaled products are smooth paths of almost complex structures. -/
theorem isAlmostComplexPath_blockPath :
    IsAlmostComplexPath 𝓘(ℝ, Fin (dL + dR) → ℂ) (blockPath hU hW hd χ J) := by
  set Φ := Stab.blockChart (a := dL) (b := dR) hU hW hd with hΦ
  refine ⟨fun s hs y v => blockMap_mul_self hU hW hd (χ := χ) (K := J s) (y := y) (fun _ τ => ?_) v,
    ?_⟩
  · have hu := (Stab.isUnit_scaling hV hg hJ hs (hχI (Φ.symm y).1) (Φ.symm y).2).2
    exact ContinuousLinearMap.ext_iff.1 (Scaling.scaleToI_mul_self hu) τ
  set N := (Stab.appendTuple '' coreBox (dL := dL) (dR := dR) C K)ᶜ with hN
  have hNo : IsOpen N := (isClosed_image_coreBox hU hW hd hC hK hCU hKW).isOpen_compl
  have hproj : Continuous (fun q : ℝ × TangentBundle 𝓘(ℝ, Fin (dL + dR) → ℂ)
      (SymmetricProductSpace S (dL + dR)) => q.2.1) :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  have hN' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (dL + dR) → ℂ).tangent)
      𝓘(ℝ, Fin (dL + dR) → ℂ).tangent ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR)) =>
        (⟨q.2.1, blockPath hU hW hd χ J q.1 q.2.1 q.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR))))
      ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ (fun q => q.2.1) ⁻¹' N) := by
    refine ((ComplexStructurePath.contMDiff_tangent_smul_I.comp
      contMDiff_snd).contMDiffOn).congr fun r hr => ?_
    exact Bundle.TotalSpace.ext rfl (heq_of_eq
      (blockPath_apply_of_notMem hU hW hd hJK hχC hr.1.1 hr.2 r.2.2))
  intro q hq
  have hopen : ∀ {O : Set (SymmetricProductSpace S (dL + dR))}, IsOpen O → q.2.1 ∈ O →
      (fun q : ℝ × TangentBundle 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR)) =>
        q.2.1) ⁻¹' O ∈ 𝓝 q := fun hO hm => (hO.preimage hproj).mem_nhds hm
  by_cases hy : q.2.1 ∈ Φ.target
  · exact (contMDiffWithinAt_inter (hopen Φ.open_target hy)).1 (contMDiffOn_blockMap hU hW hd
      (Stab.contMDiffOn_scaleToI hJ.1 fun s hs t ht x => Stab.isUnit_scaling hV hg hJ hs ht x)
      hχ hχI q ⟨hq, hy⟩)
  · have hyN : q.2.1 ∈ N := by
      rintro ⟨p, hp, he⟩
      exact hy (he ▸ Φ.map_source (coreBox_subset_source hU hW hd hCU hKW hp))
    exact (contMDiffWithinAt_inter (hopen hNo hyN)).1 (hN' q ⟨hq, hyN⟩)

variable {V₁ : Set (SymmetricProductSpace S dL)}
  (hV₁ : SymmetricProductSpace.mk '' {p : Fin dL → S | ¬ Function.Injective p} ⊆ V₁)
  (hχ0 : ∀ x ∈ V₁, χ x = 0)

/-- The open set of a scaled product: off the unions of the cores, and on the block the unions
with left tuple in `V₁` or right tuple in `V`. -/
def blockNearDiagonal (C K : Set S) (V₁ : Set (SymmetricProductSpace S dL))
    (V : Set (SymmetricProductSpace S dR)) : Set (SymmetricProductSpace S (dL + dR)) :=
  (Stab.appendTuple '' coreBox (dL := dL) (dR := dR) C K)ᶜ ∪
    Stab.blockChart hU hW hd '' ((V₁ ×ˢ univ ∪ univ ×ˢ V) ∩ (Stab.blockChart hU hW hd).source)

include hC hCU hK hKW in
/-- The open set of a scaled product is open. -/
theorem isOpen_blockNearDiagonal (hV₁o : IsOpen V₁) (hVo : IsOpen V) :
    IsOpen (blockNearDiagonal hU hW hd C K V₁ V) :=
  (isClosed_image_coreBox hU hW hd hC hK hCU hKW).isOpen_compl.union
    ((Stab.blockChart hU hW hd).isOpen_image_of_subset_source
      (((hV₁o.prod isOpen_univ).union (isOpen_univ.prod hVo)).inter
        (Stab.blockChart hU hW hd).open_source) inter_subset_right)

include hC hCU hK hKW hg hV hJ hJK hχ hχI hχC hV₁ hχ0 in
/-- **Scaled products are nearly symmetric** for their open set. -/
theorem isNearlySymmetricPathFor_blockPath :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (blockNearDiagonal hU hW hd C K V₁ V) g
      (blockPath hU hW hd χ J) := by
  refine ⟨isAlmostComplexPath_blockPath hU hW hd hC hCU hK hKW hg hV hJ hJK hχ hχI hχC,
    fun s hs z hz u => ?_, fun s hs p hp v w hv hw => ?_⟩
  · rcases hz with hz | ⟨q, ⟨hq, hqs⟩, rfl⟩
    · exact blockPath_apply_of_notMem hU hW hd hJK hχC hs hz u
    · show blockMap hU hW hd χ (J s) _ u = _
      rw [blockMap_eq_mulI hU hW hd fun _ => ?_]
      · rfl
      · rw [(Stab.blockChart hU hW hd).left_inv hqs]
        rcases hq with hq | hq
        · rw [hχ0 _ hq.1, Scaling.scaleToI_zero]
        · rw [show Scaling.modelMap (J s q.2) = Scaling.mulI (Fin dR → ℂ) from
            ContinuousLinearMap.ext (hJ.2.1 s hs _ hq.2), Scaling.scaleToI_mulI]
  simp only [blockNearDiagonal, mem_union, not_or, mem_compl_iff, not_not] at hp
  obtain ⟨⟨⟨x, y⟩, hxyK, hxy⟩, hnV⟩ := hp
  have hsrc : (x, y) ∈ (Stab.blockChart hU hW hd).source :=
    coreBox_subset_source hU hW hd hCU hKW hxyK
  have hxV : x ∉ V₁ := fun h => hnV ⟨(x, y), ⟨Or.inl ⟨h, mem_univ _⟩, hsrc⟩, hxy⟩
  have hyV : y ∉ V := fun h => hnV ⟨(x, y), ⟨Or.inr ⟨mem_univ _, h⟩, hsrc⟩, hxy⟩
  obtain ⟨l, rfl⟩ := mk_surjective x
  obtain ⟨r, rfl⟩ := mk_surjective y
  have hlinj : Function.Injective l := by_contra fun h => hxV (hV₁ ⟨l, h, rfl⟩)
  have hrinj : Function.Injective r := by_contra fun h => hyV (hV ⟨r, h, rfl⟩)
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff (Fin.append l r) p).1
    ((Stab.appendTuple_mk l r).symm.trans hxy)
  set p' : Fin (dL + dR) → S := Fin.append l r with hp'
  have hdec : ∀ z : Fin (dL + dR) → ℂ, ∃ (α : Fin dL → ℂ) (c : Fin dR → ℂ),
      z = (Fin.append α c : Fin (dL + dR) → ℂ) ∘ σ := by
    intro z
    refine ⟨fun i => z (σ.symm (Fin.castAdd dR i)), fun k => z (σ.symm (Fin.natAdd dL k)),
      funext fun i => ?_⟩
    obtain ⟨i, rfl⟩ := σ.symm.surjective i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp
  obtain ⟨α, c, rfl⟩ := hdec v
  obtain ⟨β, e, rfl⟩ := hdec w
  have hw' : mkDeriv p' (Fin.append β e) = blockMap hU hW hd χ (J s)
      (Stab.appendTuple (SymmetricProductSpace.mk l, SymmetricProductSpace.mk r))
      (mkDeriv p' (Fin.append α c)) := by
    rw [← mkDeriv_comp_perm σ p', ← mkDeriv_comp_perm σ p', hxy]
    exact hw
  rw [hp', mkDeriv_append, mkDeriv_append, blockMap_apply hU hW hd hsrc] at hw'
  have h1 := (appendDeriv_inverse hU hW hd hsrc).1
  obtain ⟨hβ, he⟩ := Prod.mk.inj
    ((h1 _).symm.trans ((congrArg _ hw').trans (h1 _)))
  have hβ' : β = Complex.I • α :=
    (bijective_mkDeriv hlinj).1 (hβ.trans (mkDeriv_smul_I l α).symm)
  subst hβ'
  have hsum : (∑ k, g.inner ((p' ∘ σ) k)
      (Complex.I * ((Fin.append α c : Fin (dL + dR) → ℂ) ∘ σ) k : ℂ)
      (((Fin.append (Complex.I • α) e : Fin (dL + dR) → ℂ) ∘ σ) k) : ℝ) =
      factorArea g l α (Complex.I • α) + factorArea g r c e := by
    refine (factorArea_comp_perm g σ p' (Fin.append α c) (Fin.append (Complex.I • α) e)).trans ?_
    rw [factorArea, Fin.sum_univ_add, factorArea, factorArea]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun k _ => ?_)
    · rw [show p' (Fin.castAdd dR i) = l i from Fin.append_left _ _ _, Fin.append_left,
        Fin.append_left]
    · rw [show p' (Fin.natAdd dL k) = r k from Fin.append_right _ _ _, Fin.append_right,
        Fin.append_right]
  rw [hsum]
  by_cases hc : c = 0
  · subst hc
    have he0 : e = 0 := by
      refine (bijective_mkDeriv hrinj).1 ?_
      rw [he]
      simp
    subst he0
    rw [show factorArea g r (0 : Fin dR → ℂ) 0 = 0 from
      Finset.sum_eq_zero fun k _ => map_zero (g.inner (r k) (Complex.I * (0 : ℂ))), add_zero]
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra h
      push Not at h
      refine hv (funext fun i => ?_)
      obtain ⟨i, rfl⟩ := σ.symm.surjective i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [h]
    have hii : (Complex.I * α i : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hi
    refine Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ i, g.pos (l i) _ hii⟩
    by_cases hk : Complex.I * α k = 0
    · simp only [Pi.smul_apply, smul_eq_mul, hk]
      exact (map_zero ((g.inner (l k)) (0 : ℂ))).ge
    · exact (g.pos (l k) _ hk).le
  · obtain ⟨B, hs', hI', hp'', hB, hBd⟩ := Scaling.exists_form hV hg hJ hs hyV
    have h2 : 0 < factorArea g r c e :=
      hBd _ (fun z hz => Scaling.scaleToI_pos B hs' hI' hp'' hB.1 hB.2 (hχI _) hz) c e hc he
    linarith [factorArea_smul_I_nonneg g l α]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
include hCU hKW hV hV₁ in
/-- The tuples with a repeated point lie in the open set of a scaled product. -/
theorem diagonal_subset_blockNearDiagonal :
    SymmetricProductSpace.mk '' {p : Fin (dL + dR) → S | ¬ Function.Injective p} ⊆
      blockNearDiagonal hU hW hd C K V₁ V := by
  rintro _ ⟨p, hp, rfl⟩
  by_contra hn
  obtain ⟨⟨x, y⟩, hxyK, hxy⟩ := not_not.1 fun h => hn (Or.inl h)
  have hsrc := coreBox_subset_source hU hW hd hCU hKW hxyK
  obtain ⟨l, rfl⟩ := mk_surjective x
  obtain ⟨r, rfl⟩ := mk_surjective y
  have hl : Function.Injective l := by_contra fun h =>
    hn (Or.inr ⟨_, ⟨Or.inl ⟨hV₁ ⟨l, h, rfl⟩, mem_univ _⟩, hsrc⟩, hxy⟩)
  have hr : Function.Injective r := by_contra fun h =>
    hn (Or.inr ⟨_, ⟨Or.inr ⟨mem_univ _, hV ⟨r, h, rfl⟩⟩, hsrc⟩, hxy⟩)
  have happ : Function.Injective (Fin.append l r) :=
    Fin.append_injective_iff.2 ⟨hl, hr, fun i k h => Set.disjoint_left.1 hd
      (hCU (hxyK.1 _ (mem_points_mk.2 ⟨i, rfl⟩))) (h ▸ hKW (hxyK.2 _ (mem_points_mk.2 ⟨k, rfl⟩)))⟩
  rw [Stab.appendTuple_mk] at hxy
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff _ _).1 hxy
  exact hp (happ.comp σ.injective)

omit [ChartedSpace ℂ S] [RiemannSurface S] in
include hCU hKW in
/-- The tuples with a point of `M` lie in the open set of a scaled product when `V₁` holds the left
tuples with such a point and `V` those of right tuples of the core. -/
theorem divisor_subset_blockNearDiagonal {M : Set S}
    (hM₁ : ∀ x : SymmetricProductSpace S dL, (∃ p ∈ points x, p ∈ M) → x ∈ V₁)
    (hM : ∀ y : SymmetricProductSpace S dR, (∀ p ∈ points y, p ∈ K) →
      (∃ p ∈ points y, p ∈ M) → y ∈ V) :
    SymmetricProductSpace.mk '' {p : Fin (dL + dR) → S | ∃ k, p k ∈ M} ⊆
      blockNearDiagonal hU hW hd C K V₁ V := by
  rintro _ ⟨p, ⟨k, hk⟩, rfl⟩
  by_contra hn
  obtain ⟨⟨x, y⟩, hxyK, hxy⟩ := not_not.1 fun h => hn (Or.inl h)
  have hsrc := coreBox_subset_source hU hW hd hCU hKW hxyK
  have hmem : p k ∈ points (SymmetricProductSpace.mk p) := mem_points_mk.2 ⟨k, rfl⟩
  rw [← hxy, Stab.points_appendTuple] at hmem
  rcases Multiset.mem_add.1 hmem with h | h
  · exact hn (Or.inr ⟨_, ⟨Or.inl ⟨hM₁ x ⟨_, h, hk⟩, mem_univ _⟩, hsrc⟩, hxy⟩)
  · exact hn (Or.inr ⟨_, ⟨Or.inr ⟨mem_univ _, hM y hxyK.2 ⟨_, h, hk⟩⟩, hsrc⟩, hxy⟩)

/-- **Shrunk data.**  The open set of data may be cut down to any open set that holds the diagonal
and the tuples with a marked point. -/
theorem exists_data_subset {D : BasedDiagram} (A : AnalyticData D)
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Function.Injective p} ⊆ O)
    (hdiv : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ∃ k, p k ∈ A.marked} ⊆ O) :
    ∃ A' : AnalyticData D, A'.marked = A.marked ∧ A'.metric = A.metric ∧
      A'.nearDiagonal ⊆ O ∧ A'.nearDiagonal ⊆ A.nearDiagonal := by
  obtain ⟨hBf, hBoff, hVo, hVd, hVB, hVT, hg⟩ := A.isData
  exact ⟨{ marked := A.marked
           nearDiagonal := A.nearDiagonal ∩ O
           metric := A.metric
           isData := ⟨hBf, hBoff, hVo.inter hO, subset_inter hVd hdiag, subset_inter hVB hdiv,
             hVT.mono_left inter_subset_left, hg⟩
           meetsEveryRegion := A.meetsEveryRegion
           disjoint_closure := A.disjoint_closure.mono_left (closure_mono inter_subset_left)
           w_mem := A.w_mem }, rfl, rfl, inter_subset_right, inter_subset_left⟩

omit [Nonempty S] in
/-- The left tuples with a repeated point, a point of a finite set or a point outside an open set
form a closed set. -/
theorem isClosed_setOf_switch {n : ℕ} {M : Set S} (hM : IsClosed M) (O : Set S) (hO : IsOpen O) :
    IsClosed {x : SymmetricProductSpace S n |
      x ∈ SymmetricProductSpace.mk '' {p : Fin n → S | ¬ Function.Injective p} ∨
        ∃ p ∈ points x, p ∈ M ∨ p ∉ O} := by
  have hd : IsOpen (SymmetricProductSpace.mk '' {p : Fin n → S | Function.Injective p}) := by
    refine isOpenMap_mk _ ?_
    have he : {p : Fin n → S | Function.Injective p} =
        ⋂ i, ⋂ j, {p : Fin n → S | i ≠ j → p i ≠ p j} := by
      ext p
      simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h i j hij he => hij (h he), fun h i j he => by_contra fun hij => h i j hij he⟩
    rw [he]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have h : {x : SymmetricProductSpace S n |
      x ∈ SymmetricProductSpace.mk '' {p : Fin n → S | ¬ Function.Injective p} ∨
        ∃ p ∈ points x, p ∈ M ∨ p ∉ O}ᶜ =
      SymmetricProductSpace.mk '' {p : Fin n → S | Function.Injective p} ∩
        {x | ∀ p ∈ points x, p ∈ O ∩ Mᶜ} := by
    ext x
    obtain ⟨r, rfl⟩ := mk_surjective x
    simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_exists, not_and, mem_inter_iff]
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨r, by_contra fun hn => h1 ⟨r, hn, rfl⟩, rfl⟩,
      fun p hp => ⟨not_not.1 (h2 p hp).2, (h2 p hp).1⟩⟩, fun ⟨⟨q, hq, hqr⟩, h2⟩ => ⟨?_,
        fun p hp => ⟨(h2 p hp).2, not_not.2 (h2 p hp).1⟩⟩⟩
    rintro ⟨q', hq', hq'r⟩
    obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff q q').1 (hqr.trans hq'r.symm)
    exact hq' (hq.comp σ.injective)
  rw [← isOpen_compl_iff, h]
  exact hd.inter (isOpen_setOf_forall_mem (hO.inter hM.isOpen_compl))

/-- **Scaled split paths of data exist.**  For data `A`, cores in disjoint open sets and a nearly
symmetric path `J` of the right tuples of the core, every open set `N` of left tuples with the
tuples that have a repeated or marked point or a point outside the interior of `C` has a scaled
split path over `J` that is a path of data with the marked points and metric of `A`. -/
theorem exists_isScaledSplit_isPath {D : BasedDiagram} (e : D.d = dL + dR)
    (A : AnalyticData (D.recount e)) {U W C K : Set D.Surface} (hU : IsOpen U) (hW : IsOpen W)
    (hd : Disjoint U W) (hC : IsCompact C) (hCU : C ⊆ U) (hK : IsCompact K) (hKW : K ⊆ W)
    {V : Set (SymmetricProductSpace D.Surface dR)} (hVo : IsOpen V)
    (hV : SymmetricProductSpace.mk '' {p : Fin dR → D.Surface | ¬ Function.Injective p} ⊆ V)
    (hVm : ∀ y : SymmetricProductSpace D.Surface dR, (∀ p ∈ points y, p ∈ K) →
      (∃ p ∈ points y, p ∈ A.marked) → y ∈ V)
    {J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace D.Surface dR)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V A.metric J)
    (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace D.Surface dR,
      (∃ p ∈ points y, p ∉ K) → ∀ v : Fin dR → ℂ, J s y v = Complex.I • v)
    {N : Set (SymmetricProductSpace D.Surface dL)} (hN : IsOpen N)
    (hNd : SymmetricProductSpace.mk '' {p : Fin dL → D.Surface | ¬ Function.Injective p} ⊆ N)
    (hNm : ∀ x : SymmetricProductSpace D.Surface dL,
      (∃ p ∈ points x, p ∈ A.marked ∨ p ∉ interior C) → x ∈ N) :
    ∃ (A' : AnalyticData (D.recount e))
      (P : EndomorphismPath 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace D.Surface (dL + dR))),
      A'.marked = A.marked ∧ A'.metric = A.metric ∧ A'.nearDiagonal ⊆ A.nearDiagonal ∧
        A'.IsPath P ∧ IsScaledSplit C K J N P := by
  obtain ⟨hBf, -, -, -, -, -, hg⟩ := A.isData
  set Sig := {x : SymmetricProductSpace D.Surface dL |
    x ∈ SymmetricProductSpace.mk '' {p : Fin dL → D.Surface | ¬ Function.Injective p} ∨
      ∃ p ∈ points x, p ∈ A.marked ∨ p ∉ interior C}
  have hSN : Sig ⊆ N := fun x hx => hx.elim (fun h => hNd h) (hNm x)
  have : CompactSpace (SymmetricProductSpace D.Surface dL) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨χ, h0, h1, hI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (I := 𝓘(ℝ, Fin dL → ℂ)) (n := ⊤) (isClosed_setOf_switch hBf.isClosed _ isOpen_interior)
    hN.isClosed_compl (disjoint_compl_right.mono_left hSN)
  obtain ⟨V₁, hV₁o, hSV, hV₁0⟩ : ∃ V₁, IsOpen V₁ ∧ Sig ⊆ V₁ ∧ ∀ x ∈ V₁, χ x = 0 := by
    obtain ⟨V₁, hV₁o, hSV, h⟩ := mem_nhdsSet_iff_exists.1 h0
    exact ⟨V₁, hV₁o, hSV, fun x hx => h hx⟩
  have hχC : ∀ x, (∃ p ∈ points x, p ∉ C) → χ x = 0 := fun x ⟨p, hp, hpC⟩ =>
    hV₁0 x (hSV (Or.inr ⟨p, hp, Or.inr fun h => hpC (interior_subset h)⟩))
  have hV₁d : SymmetricProductSpace.mk '' {p : Fin dL → D.Surface | ¬ Function.Injective p} ⊆ V₁ :=
    fun x hx => hSV (Or.inl hx)
  obtain ⟨A', hm, hmet, hO, hA⟩ := exists_data_subset A
    (isOpen_blockNearDiagonal hU hW hd hC hCU hK hKW hV₁o hVo)
    (diagonal_subset_blockNearDiagonal hU hW hd hCU hKW hV hV₁d)
    (divisor_subset_blockNearDiagonal hU hW hd hCU hKW
      (fun x ⟨p, hp, hpm⟩ => hSV (Or.inr ⟨p, hp, Or.inl hpm⟩)) hVm)
  refine ⟨A', blockPath hU hW hd χ J, hm, hmet, hA, A'.toNearlySymmetricData.isPath_of_subset hO ?_,
    isScaledSplit_blockPath hU hW hd hCU hKW hJK χ.contMDiff hI hχC fun x hx =>
      h1.self_of_nhdsSet x hx⟩
  rw [hmet]
  exact isNearlySymmetricPathFor_blockPath hU hW hd hC hCU hK hKW hg hV hJ hJK χ.contMDiff hI hχC
    hV₁d hV₁0

end FloerTheory.BorderedUniqueness

end
