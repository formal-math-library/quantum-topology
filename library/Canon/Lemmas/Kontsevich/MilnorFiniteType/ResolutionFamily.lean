/-
The family of Morse string links near the resolutions of a singular string link, and the degree of
Milnor's invariants on the cube of resolutions.
-/
import Canon.Lemmas.FundamentalGroup.CocycleOfLoops
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.Kontsevich.MilnorFiniteType.IsotopyInvariance
import Canon.Lemmas.Kontsevich.MilnorFiniteType.LongitudeRecursion
import Canon.Lemmas.Kontsevich.MilnorFiniteType.Passage
import Canon.Lemmas.Kontsevich.MilnorFiniteType.Values
import Canon.Lemmas.Kontsevich.MilnorFiniteType.WordExists
import Canon.Lemmas.Tangle.MeridianWinding
import Canon.Lemmas.Tangle.Unfolding

/-!
# Milnor's invariants on a cube of resolutions

The pushes of a singular string link with all coordinates of the parameter of absolute value `τ`
are string links isotopic to its resolutions, and Morse string links near them have holonomy
homomorphisms.  These give values on the loops around the singular string link; as cocycles that
do not tell conjugate loops apart pass the double points, the coefficient of a word of length `d`
in the holonomy of the meridian of the bottom face has degree below `d` on the cube.  So the
Magnus coefficients of the longitude words have degree at most their length, and their
alternating sum over a cube of larger dimension vanishes.

## Main results

* `TangleB.SingularStringLink.sum_milnorValue_eq_zero`: the vanishing.
-/

open Set Filter GradedCompletion FreeAlgebra CubeFunction unitInterval
open scoped Topology

noncomputable section

namespace TangleB

variable {n : ℕ} {p : Fin n → ℝ}

/-- The front edge is off the open box. -/
theorem frontEdge_notMem_openBox (T : TangleB n 0) (s : I) :
    (T.frontEdge s : ℝ × ℝ × ℝ) ∉ openBox 1 T.height := by
  intro h
  have := h.2.2.1
  change -1 < (1 - (s : ℝ)) * (-1) + (s : ℝ) * (-1) at this
  linarith

namespace IsStringLink

variable {T : TangleB n 0}

/-- The meridian loop runs in the top face. -/
theorem meridianLoop_notMem_openBox (hT : T.IsStringLink p) (i : Fin n) (t : I) :
    (hT.meridianLoop i t : ℝ × ℝ × ℝ) ∉ openBox 1 T.height := by
  obtain ⟨_, _, _, _, _, e⟩ := hT.exists_meridianLoop_eq i
  rw [e]
  let P : T.complement → Prop := fun x => (x : ℝ × ℝ × ℝ) ∉ openBox 1 T.height
  refine Complex.forall_trans_apply (P := P) _ _ (fun s => ?_)
    (Complex.forall_trans_apply (P := P) _ _ (fun s => ?_)
      (Complex.forall_trans_apply (P := P) _ _ (fun s => ?_)
        (Complex.forall_trans_apply (P := P) _ _ (fun s => ?_) (fun s => ?_)))) t <;>
  · intro h
    have := h.2.2.2.2.2
    change (1 - (s : ℝ)) * T.height + (s : ℝ) * T.height < T.height at this
    linarith

/-- The meridian loop of the bottom face runs in the bottom face. -/
theorem meridianLoopBottom_notMem_openBox (hT : T.IsStringLink p) (j : Fin n) (t : I) :
    (hT.meridianLoopBottom j t : ℝ × ℝ × ℝ) ∉ openBox 1 T.height := by
  obtain ⟨_, _, _, _, _, e⟩ := hT.exists_meridianLoopBottom_eq j
  rw [e]
  let P : T.complement → Prop := fun x => (x : ℝ × ℝ × ℝ) ∉ openBox 1 T.height
  refine Complex.forall_trans_apply (P := P) _ _ (fun s => ?_)
    (Complex.forall_trans_apply (P := P) _ _ (fun s => ?_)
      (Complex.forall_trans_apply (P := P) _ _ (fun s => ?_)
        (Complex.forall_trans_apply (P := P) _ _ (fun s => ?_) (fun s => ?_)))) t <;>
  · intro h
    have := h.2.2.2.2.1
    change 0 < (1 - (s : ℝ)) * 0 + (s : ℝ) * 0 at this
    linarith

/-- The meridian loop of the bottom face, carried up along the front edge, runs on the boundary
of the box. -/
theorem bottomLoop_notMem_openBox (hT : T.IsStringLink p) (j : Fin n) (t : I) :
    ((T.frontEdge.trans ((hT.meridianLoopBottom j).trans T.frontEdge.symm)) t : ℝ × ℝ × ℝ) ∉
      openBox 1 T.height := by
  let P : T.complement → Prop := fun x => (x : ℝ × ℝ × ℝ) ∉ openBox 1 T.height
  exact Complex.forall_trans_apply (P := P) _ _ (frontEdge_notMem_openBox T)
    (Complex.forall_trans_apply (P := P) _ _ (hT.meridianLoopBottom_notMem_openBox j)
      fun s => frontEdge_notMem_openBox T (σ s)) t

/-- The cocycle of a homomorphism on the group of a string link with values in the series with
constant term `1`. -/
theorem exists_valueCocycle (hT : T.IsStringLink p) {o : ℝ × ℝ × ℝ}
    (ho : (T.basePoint : ℝ × ℝ × ℝ) = o)
    (φ : (FundamentalGroup ↥T.complement T.basePoint)ᵐᵒᵖ →*
      (GradedCompletion (gradedPart ℂ (Fin n)))ˣ)
    (h0 : ∀ g, component (gradedPart ℂ (Fin n)) 0
      (φ g : GradedCompletion (gradedPart ℂ (Fin n))) = 1) :
    ∃ Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → (GradedCompletion (gradedPart ℂ (Fin n)))ˣ,
      VanKampen.IsCocycleOn T.complement Φ ∧
      (∀ (a : ℝ × ℝ × ℝ) (q : Path a a), (∀ t, q t ∈ T.complement) →
        wordCoeffL ℂ 1 (Φ a a q : GradedCompletion (gradedPart ℂ (Fin n))) = 1) ∧
      ∀ (q : Path o o) (γ : Path T.basePoint T.basePoint), (∀ t, (γ t : ℝ × ℝ × ℝ) = q t) →
        Φ o o q = φ (MulOpposite.op (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk γ))) := by
  subst ho
  obtain ⟨K, -, -, hKX⟩ := hT.exists_space_eq_complement
  obtain ⟨Φ, hΦ, hval⟩ := hT.exists_isCocycleOn_of_hom φ
  refine ⟨Φ, hΦ, fun a q hq => ?_, hval⟩
  obtain ⟨c, hc⟩ : JoinedIn T.complement (T.basePoint : ℝ × ℝ × ℝ) a := by
    have h := K.joinedIn_space (x := (T.basePoint : ℝ × ℝ × ℝ)) (hKX.symm.subset T.basePoint.2)
      (hKX.symm.subset (show a ∈ T.complement by simpa using hq 0))
    rwa [hKX] at h
  have hcc : ∀ t, c.trans (q.trans c.symm) t ∈ T.complement :=
    Path.trans_mem hc (Path.trans_mem hq (Path.symm_mem hc))
  have h1 : component (gradedPart ℂ (Fin n)) 0
      (Φ _ _ (c.trans (q.trans c.symm)) : GradedCompletion (gradedPart ℂ (Fin n))) = 1 := by
    rw [hval _ ((c.trans (q.trans c.symm)).subtypeMk hcc) fun t => rfl]
    exact h0 _
  rw [hΦ.1 c _ hc (Path.trans_mem hq (Path.symm_mem hc)),
    hΦ.1 q c.symm hq (Path.symm_mem hc)] at h1
  have h2 : Φ _ _ c.symm = (Φ _ _ c)⁻¹ := hΦ.symm c hc
  rw [h2, Units.val_mul, Units.val_mul, component_zero_mul, component_zero_mul] at h1
  have h3 := congrArg (component (gradedPart ℂ (Fin n)) 0)
    (Units.mul_inv (Φ _ _ c) : (Φ _ _ c).1 *
      ((Φ _ _ c)⁻¹ : (GradedCompletion (gradedPart ℂ (Fin n)))ˣ).1 = 1)
  rw [component_zero_mul, component_zero_one] at h3
  have hcomm : ∀ x y : GradedCompletion (gradedPart ℂ (Fin n)),
      component (gradedPart ℂ (Fin n)) 0 x * component (gradedPart ℂ (Fin n)) 0 y =
        component (gradedPart ℂ (Fin n)) 0 y * component (gradedPart ℂ (Fin n)) 0 x :=
    fun x y => by rw [component_zero_eq_algebraMap, Algebra.commutes]
  rw [hcomm (Φ _ _ q : GradedCompletion (gradedPart ℂ (Fin n))), ← mul_assoc, h3, one_mul,
    component_zero_eq_algebraMap, ← map_one (algebraMap ℂ (FreeAlgebra ℂ (Fin n)))] at h1
  exact algebraMap_leftInverse.injective h1

end IsStringLink

namespace SingularStringLink

variable {k : ℕ} {K : SingularStringLink p k}

/-- A point of the boundary of the box that is off a string link of the same height over the same
points is in the space around a singular string link. -/
theorem mem_space_of_notMem_openBox (K : SingularStringLink p k) {T : TangleB n 0}
    (hT : T.IsStringLink p) (hh : T.height = K.height) {q : ℝ × ℝ × ℝ} (hq : q ∈ T.complement)
    (hb : q ∉ openBox 1 T.height) : q ∈ K.space := by
  refine ⟨by have := hq.1; rwa [hT.1, hh] at this, fun hg => hq.2 (Or.inl ?_)⟩
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hg
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · refine mem_iUnion.2 ⟨i, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [← h0, (hT.2 i).1, K.strand_zero, hh]
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · refine mem_iUnion.2 ⟨i, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [h1, (hT.2 i).2, K.strand_one]
  · exact absurd (by rw [hh]; exact K.strand_mem_openBox i t ⟨h0, h1⟩) hb

/-- The Milnor values of the members of a complete resolution of a singular string link with more
double points than the invariant has indices have alternating sum `0`. -/
theorem sum_milnorValue_eq_zero {T : (Fin k → Bool) → TangleB n 0} (hres : K.IsResolution T)
    (hT : ∀ ε, (T ε).IsStringLink p) {J : List (Fin n)} (hJ : J.length < k) {j : Fin n}
    {v : (Fin k → Bool) → ℤ} (hv : ∀ ε, (hT ε).IsMilnorInvariant J j (v ε)) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun l => ε l = false).card * v ε = 0 := by
  classical
  obtain ⟨ρ, c', ψ, hD⟩ := K.exists_isPushData
  have hF := hD.isUnfolding
  obtain ⟨T₁, hT₁, hT₁F⟩ := hF.exists_isResolution
  obtain ⟨F₁, -, hT₁p⟩ := id hT₁
  obtain ⟨top, htop, hhol⟩ := Kontsevich.Milnor.exists_holonomyHom_of_isMorse p
  choose φ h0 h1 h2 using fun z : {L : TangleB n 0 //
    L.IsStringLink p ∧ L.height = K.height ∧ L.IsMorse} => hhol z.1 z.2.1 z.2.2.2
  set R := T₁ fun _ => true with hR
  have hRs : R.IsStringLink p := (hT₁p _).1
  have hRh : R.height = K.height := (hT₁p _).2.1
  set o : ℝ × ℝ × ℝ := (R.basePoint : ℝ × ℝ × ℝ) with ho
  have hbp : ∀ z : {L : TangleB n 0 // L.IsStringLink p ∧ L.height = K.height ∧ L.IsMorse},
      (z.1.basePoint : ℝ × ℝ × ℝ) = o := fun z => by
    simp [ho, basePoint, z.2.1.1, hRs.1, z.2.2.1, hRh]
  choose Φ hΦc hΦ1 hΦv using fun z : {L : TangleB n 0 //
    L.IsStringLink p ∧ L.height = K.height ∧ L.IsMorse} =>
      z.2.1.exists_valueCocycle (hbp z) (φ z) (h0 z)
  let c : FreeGroup (Fin n) → ℤ := fun u =>
    (basisFreeMonoid ℤ (Fin n)).repr (component (gradedPart ℤ (Fin n)) J.length
      (FreeGroup.magnus ℤ (Fin n) u : GradedCompletion (gradedPart ℤ (Fin n))))
      (FreeMonoid.ofList J)
  -- the pushes and their approximations
  let size : ℝ → ℝ := fun τ => if 0 < τ then τ else 1
  have hsize : ∀ τ, 0 < size τ := fun τ => by
    simp only [size]
    split_ifs with h
    exacts [h, one_pos]
  choose L hL hLh hLF using fun (τ : ℝ) (ε : Fin k → Bool) =>
    hF.exists_stringLink (u := orthant (size τ) ε) fun l => by
      have := hsize τ
      simp only [orthant]
      split_ifs <;> linarith
  have hLC : ∀ τ ε, (L τ ε).complement = K.pushedSpace c' ψ (orthant (size τ) ε) := fun τ ε => by
    have h0 : (⋃ j, range ((L τ ε).circle j)) = (∅ : Set (ℝ × ℝ × ℝ)) := iUnion_of_empty _
    simp only [complement, carrier, h0, union_empty, pushedSpace, closedBox, (hL τ ε).1, hLh τ ε,
      hLF τ ε]
  choose M hM hMnear using fun (τ : ℝ) (ε : Fin k → Bool) => (hL τ ε).exists_seq_isMorse
  let A : ℝ → (Fin k → Bool) → ℕ →
      {L : TangleB n 0 // L.IsStringLink p ∧ L.height = K.height ∧ L.IsMorse} :=
    fun τ ε i => ⟨M τ ε i, (hM τ ε i).1, (hM τ ε i).2.1.trans (hLh τ ε), (hM τ ε i).2.2⟩
  have htend : ∀ τ ε, Tendsto (fun i => (A τ ε i).1.arcCurves) atTop
      (𝓝 (L τ ε).arcCurves) := fun τ ε => by
    rw [tendsto_pi_nhds]
    intro i
    refine Metric.tendsto_nhds.2 fun δ hδ => (hMnear τ ε δ hδ).mono fun l hl => ?_
    exact ContinuousMap.dist_lt_iff hδ |>.2 fun t => (hl i t t.2).1
  have hsub : ∀ τ ε C, IsCompact C → C ⊆ (L τ ε).complement →
      ∀ᶠ i in atTop, C ⊆ (A τ ε i).1.complement := fun τ ε C hC hCL => by
    obtain ⟨s, hs, hsU⟩ := Filter.mem_comap.1 ((hL τ ε).eventually_subset_complement hC hCL)
    filter_upwards [(htend τ ε).eventually_mem hs] with i hi
    exact hsU (a := (A τ ε i).1) hi (A τ ε i).2.1 ((A τ ε i).2.2.1.trans (hLh τ ε).symm)
  -- the words
  choose W hW using fun (τ : ℝ) (ε : Fin k → Bool) =>
    (hL τ ε).exists_isZeroFramedLongitudeWord J.length j
  have hWv : ∀ τ ε, c (W τ ε) = v ε := fun τ ε => by
    have hiso : (T₁ ε).FixedEndIsotopic (L τ ε) :=
      hF.fixedEndIsotopic (u := fun l => if ε l then 1 else -1) (u' := orthant (size τ) ε)
        (fun l => by
          have := hsize τ
          simp only [orthant]
          split_ifs <;> linarith)
        (hT₁p ε).1.1 (hT₁p ε).2.1 (fun i t _ => congrFun (hT₁F ε i) t) (hL τ ε).1 (hLh τ ε)
        (fun i t _ => congrFun (hLF τ ε i) t)
    exact ((hv ε).eq_of_fixedEndIsotopic ⟨(hv ε).1, _, W τ ε, le_rfl, hW τ ε, rfl⟩
      (fun T' hT' => hT'.exists_isZeroFramedLongitudeWord J.length j)
      ((hres.fixedEndIsotopic hT₁ ε).trans hiso)).symm
  have hcong : ∀ τ ε, ∀ᶠ i in atTop,
      IsCongruentWord top j J.length (A τ ε i).1 (A τ ε i).2.1 (φ (A τ ε i)) (W τ ε) :=
    fun τ ε => by
      have hev := (hW τ ε).eventually_congruent_near le_rfl (hL τ ε) (hLh τ ε) (hLh τ ε) rfl
        φ h0 h1
      obtain ⟨s, hs, hsU⟩ := Filter.mem_comap.1 hev
      filter_upwards [(htend τ ε).eventually_mem hs] with i hi
      exact hsU (a := A τ ε i) hi
  have hspace : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ ε C, IsCompact C →
      C ⊆ K.pushedSpace c' ψ (orthant τ ε) → ∀ᶠ i in atTop, C ⊆ (A τ ε i).1.complement := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ) ε C hC hCL
    refine hsub τ ε C hC ?_
    rw [hLC]
    simpa only [size, if_pos hτ] using hCL
  let S : K.ResolvedValues (ℝ × ℕ) :=
    { filter := (𝓝[>] (0 : ℝ)).curry atTop
      space := fun z ε => (A z.1 ε z.2).1.complement
      value := fun z ε => Φ (A z.1 ε z.2)
      isCocycleOn := fun z ε => hΦc (A z.1 ε z.2)
      constant_eq_one := fun z ε => hΦ1 (A z.1 ε z.2)
      eventually_subset := fun C hC hCK => Filter.eventually_curry_iff.2 (by
        filter_upwards [hspace, hD.eventually_subset_pushedSpace hC hCK] with τ hτ hτC
        exact Filter.eventually_all.2 fun ε => hτ ε C hC (hτC ε)) }
  have hoK : o ∈ K.space := K.mem_space_of_notMem_openBox hRs hRh R.basePoint.2 (fun h => by
    have := h.2.2.1
    simp [ho, basePoint] at this)
  let μ : Fin n → Path o o := fun i => (hRs.meridianLoop i).map continuous_subtype_val
  have hμ : ∀ i t, μ i t ∈ K.space := fun i t =>
    K.mem_space_of_notMem_openBox hRs hRh (hRs.meridianLoop i t).2
      (hRs.meridianLoop_notMem_openBox i t)
  have hμv : ∀ z ε i, S.value z ε o o (μ i) = top i := fun z ε i => by
    rw [← h1 (A z.1 ε z.2) i, IsStringLink.meridianHom_of]
    exact hΦv (A z.1 ε z.2) (μ i) _ fun t => hRs.meridianLoop_coe_eq (A z.1 ε z.2).2.1
      ((A z.1 ε z.2).2.2.1.trans hRh.symm) i t
  let β : Path o o :=
    (R.frontEdge.trans ((hRs.meridianLoopBottom j).trans R.frontEdge.symm)).map
      continuous_subtype_val
  have hβ : ∀ t, β t ∈ K.space := fun t =>
    K.mem_space_of_notMem_openBox hRs hRh
      ((R.frontEdge.trans ((hRs.meridianLoopBottom j).trans R.frontEdge.symm)) t).2
      (hRs.bottomLoop_notMem_openBox j t)
  have hgen : ∀ (G : Type) [CommGroup G] (Ψ : ∀ a b : ℝ × ℝ × ℝ, Path a b → G),
      VanKampen.IsCocycleOn K.space Ψ → (∀ i, Ψ _ _ (μ i) = 1) →
      (∀ j' (ea eb hp hm : Path o o), (∀ t, ea t ∈ K.space) → (∀ t, eb t ∈ K.space) →
        (∀ t, hp t ∈ K.space) → (∀ t, hm t ∈ K.space) → S.Conjugate j' ea eb hp hm →
        Ψ _ _ ea = Ψ _ _ eb) →
      ∀ q : Path o o, (∀ t, q t ∈ K.space) → Ψ _ _ q = 1 := by
    intro G _ Ψ hΨ hΨμ hΨc q hq
    refine K.eq_one_of_seeds hΨ (fun i τ₀ hτ => ?_) ?_ q hq
    · exact (((eventually_isTrivialNear_top hΨ hRs hRh (hΨμ i)).and
        (Ioo_mem_nhdsGT hτ)).exists).imp fun _ h => ⟨h.2, h.1⟩
    · exact S.isTrivialNear_passage hD rfl hspace hoK hΨ hΨc
  have hdeg := coeff_magnus_mem_of_congruence (l := S.filter) (φ := FreeGroup.lift top)
    (fun x => by rw [FreeGroup.lift_apply_of]; exact (htop x).1)
    (fun x => by rw [FreeGroup.lift_apply_of]; exact (htop x).2)
    (W := fun (z : ℝ × ℕ) ε => W z.1 ε) (j := j) (r := J.length) (B := S.loopValue β)
    (fun z ε => (hW z.1 ε).1)
    (Filter.eventually_curry_iff.2 (Eventually.of_forall fun τ => by
      filter_upwards [Filter.eventually_all.2 fun ε => hcong τ ε] with i hi ε
      have e : S.value (τ, i) ε o o β = φ (A τ ε i) (MulOpposite.op (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((A τ ε i).1.frontEdge.trans
            (((A τ ε i).2.1.meridianLoopBottom j).trans (A τ ε i).1.frontEdge.symm))))) :=
        hΦv (A τ ε i) β _ fun t => hRs.bottomLoop_coe_eq (A τ ε i).2.1
          ((A τ ε i).2.2.1.trans hRh.symm) j t
      simp only [ResolvedValues.loopValue, e]
      exact ⟨h0 _ _, h2 _ j, hi ε⟩))
    (fun u _ _ => S.coeff_mem hoK μ hμ (fun i u' => by
      refine evDegreeLE_congr (Eventually.of_forall fun z => ?_)
        (evDegreeLE_of_mem (const_mem_degreeLE
          (wordCoeffL ℂ u' (top i : GradedCompletion (gradedPart ℂ (Fin n)))) 0))
      funext ε
      simp only [CubeFunction.coeff, ResolvedValues.loopValue, hμv]) hgen β hβ u)
    (FreeMonoid.ofList J) le_rfl
  obtain ⟨f, hf, hfev⟩ := hdeg
  obtain ⟨τ, hτ⟩ := (Filter.eventually_curry_iff.1 hfev).exists
  obtain ⟨i, hi⟩ := hτ.exists
  have hfv : f = fun ε => (v ε : ℂ) := by
    rw [← hi]
    funext ε
    simp only [CubeFunction.coeff]
    rw [FreeGroup.wordCoeffL_magnus_intCast,
      FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList J) (d := J.length) rfl,
      ← hWv τ ε]
  have h := sum_alternating_eq_zero hJ (hfv ▸ hf)
  exact_mod_cast h

end SingularStringLink

end TangleB
