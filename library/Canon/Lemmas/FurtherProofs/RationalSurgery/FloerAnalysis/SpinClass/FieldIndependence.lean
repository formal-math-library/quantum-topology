/-
The compatible field does not matter for the class of a generator.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldFlows
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameMap
import Canon.Lemmas.FloerAnalysis.SpinClass.PushOff
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerLift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SideExtension

/-!
# One class for each generator

On a closed three-manifold with a frame, any two compatible fields of a diagram give a generator
the same class.  Both fields lift to spinors over either handlebody.  Off small discs of the
surface about the points of the generator the two transition factors differ by a product of
functions without zeros of the handlebodies and an exponential, and the exponential extends over
the discs.  So the lifts can be chosen with equal transition factors.

## Main results

* `FloerAnalysis.SpinClass.exists_log_glue`: logarithms glued over discs.
* `FloerAnalysis.SpinClass.mk_eq_mk_of_compatibleFields`: two compatible fields give one class.
* `FloerAnalysis.SpinClass.isGeneratorSpinClass_unique`: a generator has at most one class.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- A logarithm off disjoint discs, which have logarithms and connected rims, gives one on the
whole closed set. -/
theorem exists_log_glue {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X] {ι : Type*}
    [Finite ι] {S : Set X} (hS : IsClosed S) {O D : ι → Set X} (hOD : ∀ j, O j ⊆ D j)
    (hDS : ∀ j, D j ⊆ S) (hDc : ∀ j, IsCompact (D j))
    (hO : ∀ j, ∃ V, IsOpen V ∧ O j = V ∩ S)
    (hrim : ∀ j, IsPreconnected (D j \ O j)) (hne : ∀ j, (D j \ O j).Nonempty)
    (hd : Pairwise fun j k => Disjoint (D j) (D k))
    (hlog : ∀ j, ∀ f : X → ℂ, ContinuousOn f (D j) → (∀ q ∈ D j, f q ≠ 0) →
      ∃ l : X → ℂ, ContinuousOn l (D j) ∧ ∀ q ∈ D j, Complex.exp (l q) = f q)
    {ρ : X → ℂ} (hρ : ContinuousOn ρ S) (hρ0 : ∀ q ∈ S, ρ q ≠ 0) {h : X → ℂ}
    (hh : ContinuousOn h (S \ ⋃ j, O j)) (he : ∀ q ∈ S \ ⋃ j, O j, Complex.exp (h q) = ρ q) :
    ∃ Λ : X → ℂ, Continuous Λ ∧ ∀ q ∈ S, Complex.exp (Λ q) = ρ q := by
  classical
  choose l hl hle using fun j =>
    hlog j ρ (hρ.mono (hDS j)) fun q hq => hρ0 q (hDS j hq)
  have hrS : ∀ j, D j \ O j ⊆ S \ ⋃ k, O k := fun j q hq => ⟨hDS j hq.1, fun hk => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hk
    by_cases e : j = k
    exacts [hq.2 (e ▸ hk), disjoint_left.1 (hd e) hq.1 (hOD k hk)]⟩
  have hconst : ∀ j, ∀ q ∈ D j \ O j,
      l j q - h q = l j (hne j).some - h (hne j).some := fun j q hq => by
    have := isPreconnected_iff_preconnectedSpace.1 (hrim j)
    exact congrFun (Complex.eq_of_forall_exp_eq_exp (X := ↥(D j \ O j))
      (((hl j).mono sdiff_subset).domRestrict.sub (hh.mono (hrS j)).domRestrict)
      (continuous_const (y := l j (hne j).some - h (hne j).some)) (fun p => by
        simp only [Pi.sub_apply, domRestrict_apply, Complex.exp_sub]
        rw [hle j p p.2.1, he p (hrS j p.2), hle j _ (hne j).some_mem.1,
          he _ (hrS j (hne j).some_mem), div_self (hρ0 _ (hDS j p.2.1)),
          div_self (hρ0 _ (hDS j (hne j).some_mem.1))])
      (x₀ := (⟨_, (hne j).some_mem⟩ : ↥(D j \ O j))) rfl) ⟨q, hq⟩
  let Λ : X → ℂ := fun q => if h' : ∃ j, q ∈ D j then
    l h'.choose q - (l h'.choose (hne h'.choose).some - h (hne h'.choose).some) else h q
  have hΛD : ∀ j, ∀ q ∈ D j, Λ q = l j q - (l j (hne j).some - h (hne j).some) := fun j q hq => by
    have h' : ∃ k, q ∈ D k := ⟨j, hq⟩
    simp only [Λ, dif_pos h']
    rw [not_ne_iff.1 fun hne' => disjoint_left.1 (hd hne') h'.choose_spec hq]
  have hΛP : ∀ q ∈ S \ ⋃ j, O j, Λ q = h q := fun q hq => by
    by_cases h' : ∃ j, q ∈ D j
    · obtain ⟨j, hj⟩ := h'
      rw [hΛD j q hj, ← hconst j q ⟨hj, fun hO => hq.2 (mem_iUnion.2 ⟨j, hO⟩)⟩]
      ring
    · simp only [Λ, dif_neg h']
  have hcl : IsClosed (S \ ⋃ j, O j) := by
    choose V hV hVe using hO
    rw [show S \ ⋃ j, O j = S \ ⋃ j, V j from Set.ext fun q =>
      ⟨fun hq => ⟨hq.1, fun h => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact hq.2 (mem_iUnion.2 ⟨j, hVe j ▸ ⟨hj, hq.1⟩⟩)⟩,
      fun hq => ⟨hq.1, fun h => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact hq.2 (mem_iUnion.2 ⟨j, (hVe j ▸ hj : q ∈ V j ∩ S).1⟩)⟩⟩]
    exact hS.sdiff (isOpen_iUnion hV)
  have hcover : S ⊆ (S \ ⋃ j, O j) ∪ ⋃ j, D j := fun q hq =>
    (em (q ∈ ⋃ j, O j)).elim (fun h => Or.inr (iUnion_mono hOD h)) fun h => Or.inl ⟨hq, h⟩
  have hΛ : ContinuousOn Λ S := (ContinuousOn.union_of_isClosed (hh.congr hΛP)
    ((locallyFinite_of_finite D).continuousOn_iUnion (fun j => (hDc j).isClosed) fun j =>
      ((hl j).sub continuousOn_const).congr (hΛD j))
    hcl (isClosed_iUnion_of_finite fun j => (hDc j).isClosed)).mono hcover
  obtain ⟨Λ', hΛ', hΛe⟩ := exists_continuous_eqOn hS hΛ
  refine ⟨Λ', hΛ', fun q hq => ?_⟩
  rw [hΛe hq]
  rcases hcover hq with h' | h'
  · rw [hΛP q h', he q h']
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
    have hr := (hne j).some_mem
    rw [hΛD j q hj, Complex.exp_sub, Complex.exp_sub, hle j q hj, hle j _ hr.1, he _ (hrS j hr),
      div_self (hρ0 _ (hDS j hr.1)), div_one]

/-- A continuous field read in a continuous trivialisation is continuous. -/
theorem continuous_frame {M : Type*} [TopologicalSpace M]
    [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
    {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
    (hL : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {u : ∀ q : M, TangentSpace (𝓡 3) q}
    (hu : Continuous fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun q => L q (u q) :=
  hL.comp hu

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {z : M} {x : Fin g → M} {w w' v v' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **The field does not matter.**  Two compatible fields of a diagram give a tuple with a point on
each lower and each upper circle and a base point off the circles one class. -/
theorem mk_eq_mk_of_compatibleFields
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : H₁ ∪ H₂ = univ)
    (hαc : ∀ i, Continuous (α i)) (hβc : ∀ j, Continuous (β j))
    (hw : IsCompatibleField H₁ H₂ α β w) (hw' : IsCompatibleField H₁ H₂ α β w')
    (σ τ : Equiv.Perm (Fin g)) (hxα : ∀ k, x k ∈ range (α (σ k)))
    (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂) (hzα : ∀ i, z ∉ range (α i))
    (hzβ : ∀ j, z ∉ range (β j))
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    (h : SpinBalls.IsBallChange w z x v) (h' : SpinBalls.IsBallChange w' z x v') :
    Manifold.VectorFieldClass.mk v hv = Manifold.VectorFieldClass.mk v' hv' := by
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨F', hFb', hFl', hFc'⟩ := exists_lowerFlow hw' hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  obtain ⟨G', hGb', hGl', hGc'⟩ := exists_lowerFlow (isCompatibleField_neg hw')
    ((union_comm _ _).trans hH)
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  set L := frameMap he
  set L₂ : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ := fun q => -L q
  have hLi : ∀ q, Injective (L q) := injective_frameMap he
  have hLc := continuous_frameMap he
  set pl : Fin g → M := fun i => x (σ.symm i)
  set pu : Fin g → M := fun j => x (τ.symm j)
  -- the upper discs and, inside them, the lower ones
  obtain ⟨O₂, D₂, K₂, K₂', hD₂, hD₂d, ⟨hK₂c, hK₂⟩, ⟨hK₂'c, hK₂'⟩, hext₂⟩ :=
    G.exists_factor_extension G' L₂ (hGb.trans hGb'.symm) (hGl.trans hGl'.symm)
      (fun j => (hGc j).trans (hGc' j).symm) (fun j => hGc j ▸ isCompact_range (hβc j))
      hLc.neg (fun q => neg_injective.comp (hLi q)) (z := z) (p := pu)
      (hGl ▸ ⟨hz.2, hz.1⟩) (fun j => hGc j ▸ hzβ j)
      (fun j => hGc j ▸ by simpa using hxβ (τ.symm j)) (U := fun _ => univ)
      (fun _ => isOpen_univ) fun _ => mem_univ _
  choose hpO₂ hOD₂ hDU₂ hDc₂ hV₂ hrim₂ hne₂ hlog₂ using hD₂
  choose V₂ hV₂o hV₂e using hV₂
  set φe : Option (Fin g) → Option (Fin g) := Option.map fun i => τ (σ.symm i)
  have hpe : ∀ j, basePoints z pl j = basePoints z pu (φe j) := fun j =>
    j.rec rfl fun i => by simp [basePoints, φe, pl, pu]
  obtain ⟨O₁, D₁, K₁, K₁', hD₁, -, ⟨hK₁c, hK₁⟩, ⟨hK₁'c, hK₁'⟩, hext₁⟩ :=
    F.exists_factor_extension F' L (hFb.trans hFb'.symm) (hFl.trans hFl'.symm)
      (fun i => (hFc i).trans (hFc' i).symm) (fun i => hFc i ▸ isCompact_range (hαc i))
      hLc hLi (z := z) (p := pl) (hFl ▸ hz) (fun i => hFc i ▸ hzα i)
      (fun i => hFc i ▸ by simpa using hxα (σ.symm i)) (U := fun j => V₂ (φe j))
      (fun j => hV₂o _) fun j => by
        rw [hpe]
        exact (hV₂e _ ▸ hpO₂ (φe j) : basePoints z pu (φe j) ∈ V₂ (φe j) ∩ G.level).1
  choose hpO₁ hOD₁ hDU₁ hDc₁ hV₁ hrim₁ hne₁ hlog₁ using hD₁
  choose V₁ hV₁o hV₁e using hV₁
  set P₁ := F.level \ ⋃ j, O₁ j with hP₁
  set P₂ := G.level \ ⋃ j, O₂ j with hP₂
  have h21 : P₂ ⊆ P₁ := fun q hq => ⟨hlev ▸ hq.1, fun hO => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hO
    exact hq.2 (mem_iUnion.2 ⟨φe j, hV₂e _ ▸ ⟨(hDU₁ j (hOD₁ j hj)).2, hq.1⟩⟩)⟩
  have hP₁c : IsCompact P₁ := by
    rw [hP₁, show F.level \ ⋃ j, O₁ j = F.level \ ⋃ j, V₁ j from Set.ext fun q =>
      ⟨fun hq => ⟨hq.1, fun h => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact hq.2 (mem_iUnion.2 ⟨j, hV₁e j ▸ ⟨hj, hq.1⟩⟩)⟩,
      fun hq => ⟨hq.1, fun h => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact hq.2 (mem_iUnion.2 ⟨j, (hV₁e j ▸ hj : q ∈ V₁ j ∩ F.level).1⟩)⟩⟩]
    exact (F.isClosed_level.sdiff (isOpen_iUnion hV₁o)).isCompact
  -- the fields changed off the compact sets
  have hpts : ∀ {γ : ℝ → M}, (γ 0 = z ∨ ∃ k, γ 0 = x k) →
      ∃ j, γ 0 = basePoints z pl j := fun h0 =>
    h0.elim (fun h => ⟨none, h⟩) fun ⟨k, hk⟩ => ⟨some (σ k), by simpa [basePoints, pl] using hk⟩
  have hmem : ∀ j, basePoints z pl j ∈ F.level := fun j => (hDU₁ j (hOD₁ j (hpO₁ j))).1
  have hoff : ∀ {u : ∀ q : M, TangentSpace (𝓡 3) q} (F₀ : LowerFlow u g)
      (G₀ : LowerFlow (fun q => -u q) g), F₀.level = F.level → G₀.level = F.level →
      ∀ {A B : Set M},
      (∀ q ∈ A, u q ≠ 0 ∧ (q ∈ F₀.crossing → ∀ j, F₀.exit q ≠ basePoints z pl j)) →
      (∀ q ∈ B, -u q ≠ 0 ∧ (q ∈ G₀.crossing → ∀ j, G₀.exit q ≠ basePoints z pu j)) →
      ∀ γ : ℝ → M, IsMIntegralCurve γ u → (γ 0 = z ∨ ∃ k, γ 0 = x k) →
        Disjoint (P₁ ∪ A ∪ B) (closure (range γ)) := by
    intro u F₀ G₀ hF₀ hG₀ A B hA hB γ hγ h0
    obtain ⟨j, hj⟩ := hpts h0
    have hlv : γ 0 ∈ F.level := hj ▸ hmem j
    refine ((F₀.disjoint_trajectory hγ (hF₀.ge hlv) fun q hq => ?_).union_left
      (F₀.disjoint_trajectory hγ (hF₀.ge hlv) fun q hq =>
        ⟨(hA q hq).1, fun hc => hj ▸ (hA q hq).2 hc j⟩)).union_left ?_
    · have hqF : q ∈ F₀.level := hF₀.ge hq.1
      refine ⟨F₀.ne_zero_of_level hqF, fun _ e => hq.2 (mem_iUnion.2 ⟨j, ?_⟩)⟩
      rw [F₀.exit_level hqF] at e
      rw [e, hj]
      exact hpO₁ j
    · have hr : range (fun t => γ (-t)) = range γ := (neg_surjective (G := ℝ)).range_comp γ
      rw [← hr]
      refine G₀.disjoint_trajectory (isMIntegralCurve_comp_neg hγ) (by simpa using hG₀.ge hlv)
        fun q hq => ⟨(hB q hq).1, fun hc => ?_⟩
      simpa [hj, hpe] using (hB q hq).2 hc (φe j)
  obtain ⟨u, hu, hueq, huP⟩ := SpinBalls.exists_eqOn_compact hw σ τ hxα hxβ hz hv h
    ((hP₁c.union hK₁c).union hK₂c) (hoff F G rfl hlev hK₁ hK₂)
  obtain ⟨u', hu', hueq', huP'⟩ := SpinBalls.exists_eqOn_compact hw' σ τ hxα hxβ hz hv' h'
    ((hP₁c.union hK₁'c).union hK₂'c)
    (hoff F' G' (hFl'.trans hFl.symm) ((hGl'.trans hGl.symm).trans hlev) hK₁' hK₂')
  rw [← hueq, ← hueq']
  -- lifts over the two sides
  set n : M → ℝ × ℂ := fun q => frameCoord he q (u q)
  set n' : M → ℝ × ℂ := fun q => frameCoord he q (u' q)
  have hnc : Continuous n := continuous_frameCoord he hu.1
  have hnc' : Continuous n' := continuous_frameCoord he hu'.1
  have hn0 : ∀ q, n q ≠ 0 := fun q => frameCoord_ne_zero he (hu.2.1 q)
  have hn0' : ∀ q, n' q ≠ 0 := fun q => frameCoord_ne_zero he (hu'.2.1 q)
  obtain ⟨s₁, hs₁, hs₁p⟩ := F.exists_lift_below hnc hn0
  obtain ⟨s₂, hs₂, hs₂p⟩ := G.exists_lift_below hnc hn0
  obtain ⟨t₁, ht₁, ht₁p⟩ := F.exists_lift_below hnc' hn0'
  obtain ⟨t₂, ht₂, ht₂p⟩ := G.exists_lift_below hnc' hn0'
  have hFlb : F.level ⊆ F.below := fun q hq => F.mem_below_of_level hq
  have hFlb₂ : F.level ⊆ G.below := fun q hq => G.mem_below_of_level (hlev.ge hq)
  -- the path of lifts on the punctured surface
  have hnP : ∀ q ∈ P₁, n q = L q (w q) := fun q hq => by
    show frameCoord he q (u q) = _
    rw [huP q (Or.inl (Or.inl hq))]
    exact (frameMap_apply he q _).symm
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  obtain ⟨S, hS, hSp, hS0⟩ := exists_lift_path hP₁c
    (a := fun q => L q (w q)) (b := fun q => L q (w' q))
    (continuous_frame hLc hw.1.continuous).continuousOn
    (continuous_frame hLc hw'.1.continuous).continuousOn
    (fun τ hτ q hq => F.segmentAt_ne_zero F' L (hFb.trans hFb'.symm) (hFl.trans hFl'.symm) hLi hτ
      hq.1)
    (s := s₁) (hs₁.mono fun q hq => hFlb hq.1) fun q hq => hnP q hq ▸ hs₁p q (hFlb hq.1)
  set φ : M → ℂ := fun q => spinorFactor (s₁ q) (s₂ q)
  set φ' : M → ℂ := fun q => spinorFactor (t₁ q) (t₂ q)
  have hφe : ∀ q ∈ F.level, s₂ q = (φ q * (s₁ q).1, φ q * (s₁ q).2) := fun q hq =>
    eq_spinorFactor (hn0 q) (hs₁p q (hFlb hq)).1 (hs₁p q (hFlb hq)).2 (hs₂p q (hFlb₂ hq)).1
  have hφe' : ∀ q ∈ F.level, t₂ q = (φ' q * (t₁ q).1, φ' q * (t₁ q).2) := fun q hq =>
    eq_spinorFactor (hn0' q) (ht₁p q (hFlb hq)).1 (ht₁p q (hFlb hq)).2 (ht₂p q (hFlb₂ hq)).1
  have hφ0 : ∀ q ∈ F.level, φ q ≠ 0 := fun q hq e =>
    (hs₂p q (hFlb₂ hq)).2 (by rw [hφe q hq, e]; simp)
  have hφ0' : ∀ q ∈ F.level, φ' q ≠ 0 := fun q hq e =>
    (ht₂p q (hFlb₂ hq)).2 (by rw [hφe' q hq, e]; simp)
  have hφc : ContinuousOn φ F.level :=
    continuousOn_spinorFactor (hs₁.mono hFlb) (hs₂.mono hFlb₂) fun q hq => (hs₁p q (hFlb hq)).2
  have hφc' : ContinuousOn φ' F.level :=
    continuousOn_spinorFactor (ht₁.mono hFlb) (ht₂.mono hFlb₂) fun q hq => (ht₁p q (hFlb hq)).2
  -- the two sides
  obtain ⟨A₁, h₁, hA₁, hA₁0, hh₁, he₁⟩ := hext₁ n n' (fun q hq => by
      show frameCoord he q (u q) = _
      rw [huP q (hq.elim (fun h => Or.inl (Or.inr h)) fun h => Or.inl (Or.inl h))]
      exact (frameMap_apply he q _).symm) (fun q hq => by
      show frameCoord he q (u' q) = _
      rw [huP' q (hq.elim (fun h => Or.inl (Or.inr h)) fun h => Or.inl (Or.inl h))]
      exact (frameMap_apply he q _).symm)
    s₁ t₁ hs₁ hs₁p ht₁ ht₁p S hS hSp hS0
  set S₂ : ℝ × M → ℂ × ℂ := fun p => (φ p.2 * (S p).1, φ p.2 * (S p).2)
  have hsub : Icc (0 : ℝ) 1 ×ˢ P₂ ⊆ Icc 0 1 ×ˢ P₁ := Set.prod_mono le_rfl h21
  have hS₂ : ContinuousOn S₂ (Icc 0 1 ×ˢ P₂) :=
    ((hφc.comp continuous_snd.continuousOn fun p hp => (h21 hp.2).1).mul (hS.mono hsub).fst).prodMk
      ((hφc.comp continuous_snd.continuousOn fun p hp => (h21 hp.2).1).mul (hS.mono hsub).snd)
  have hL₂ : ∀ q (a : TangentSpace (𝓡 3) q), L₂ q (-a) = L q a := fun q a => by simp [L₂]
  obtain ⟨A₂, h₂, hA₂, hA₂0, hh₂, he₂⟩ := hext₂ n n' (fun q hq => by
      show frameCoord he q (u q) = _
      rw [huP q (hq.elim Or.inr fun h => Or.inl (Or.inl (h21 h))), hL₂]
      exact (frameMap_apply he q _).symm) (fun q hq => by
      show frameCoord he q (u' q) = _
      rw [huP' q (hq.elim Or.inr fun h => Or.inl (Or.inl (h21 h))), hL₂]
      exact (frameMap_apply he q _).symm)
    s₂ t₂ hs₂ hs₂p ht₂ ht₂p S₂ hS₂ (fun τ hτ q hq => by
      simp only [hL₂]
      obtain ⟨a, b⟩ := hSp τ hτ q (h21 hq)
      refine ⟨a.mul _, fun e => b ?_⟩
      exact Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left (hφ0 q (h21 hq).1))
        ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left (hφ0 q (h21 hq).1)))
    fun q hq => by
      show (φ q * (S (0, q)).1, φ q * (S (0, q)).2) = _
      rw [hS0 q (h21 hq), ← hφe q (h21 hq).1]
  -- the discrepancy has a logarithm
  set ρ : M → ℂ := fun q => φ' q / φ q * (A₂ q / A₁ q)
  have hρc : ContinuousOn ρ F.level := (hφc'.div hφc hφ0).mul
    ((hA₂.mono hFlb₂).div (hA₁.mono hFlb) fun q hq => hA₁0 q (hFlb hq))
  have hρ0 : ∀ q ∈ F.level, ρ q ≠ 0 := fun q hq => mul_ne_zero
    (div_ne_zero (hφ0' q hq) (hφ0 q hq)) (div_ne_zero (hA₂0 q (hFlb₂ hq)) (hA₁0 q (hFlb hq)))
  have hρP : ∀ q ∈ P₂, Complex.exp (h₁ q - h₂ q) = ρ q := fun q hq => by
    have hq₁ := h21 hq
    have hl := hq₁.1
    obtain ⟨a, b⟩ := hSp 1 (right_mem_Icc.2 zero_le_one) q hq₁
    have hw0 : L q (w' q) ≠ 0 := by
      simpa [segmentAt] using F.segmentAt_ne_zero F' L (hFb.trans hFb'.symm) (hFl.trans hFl'.symm)
        hLi (right_mem_Icc.2 zero_le_one) hl
    have hn' : n' q = L q (w' q) := by
      show frameCoord he q (u' q) = _
      rw [huP' q (Or.inl (Or.inl hq₁))]
      exact (frameMap_apply he q _).symm
    simp only [segmentAt, sub_self, zero_smul, zero_add, one_smul] at a
    have e₁ := eq_spinorFactor hw0 (hn' ▸ (ht₁p q (hFlb hl)).1) (ht₁p q (hFlb hl)).2 a
    have e₂ := eq_spinorFactor hw0 (hn' ▸ (ht₂p q (hFlb₂ hl)).1) (ht₂p q (hFlb₂ hl)).2
      (a.mul (φ q))
    have key : spinorFactor (t₂ q) (S₂ (1, q)) * φ' q = φ q * spinorFactor (t₁ q) (S (1, q)) := by
      have hmul : spinorFactor (t₁ q) (S₂ (1, q)) = φ q * spinorFactor (t₁ q) (S (1, q)) := by
        rw [show S₂ (1, q) = ((φ q * spinorFactor (t₁ q) (S (1, q))) * (t₁ q).1,
            (φ q * spinorFactor (t₁ q) (S (1, q))) * (t₁ q).2) by
          show (φ q * (S (1, q)).1, φ q * (S (1, q)).2) = _
          conv_lhs => rw [e₁]
          simp only [mul_assoc]]
        exact spinorFactor_mul (ht₁p q (hFlb hl)).2 _
      rw [← hmul]
      conv_rhs => rw [show S₂ (1, q) = ((spinorFactor (t₂ q) (S₂ (1, q)) * φ' q) * (t₁ q).1,
          (spinorFactor (t₂ q) (S₂ (1, q)) * φ' q) * (t₁ q).2) by
        refine e₂.trans ?_
        generalize spinorFactor (t₂ q) (φ q * (S (1, q)).1, φ q * (S (1, q)).2) = k
        rw [hφe' q hl]
        simp only [mul_assoc]]
      exact (spinorFactor_mul (ht₁p q (hFlb hl)).2 _).symm
    rw [he₁ q hq₁, he₂ q hq] at key
    have := hφ0 q hl; have := hA₁0 q (hFlb hl); have := Complex.exp_ne_zero (h₂ q)
    rw [Complex.exp_sub]
    show _ = φ' q / φ q * (A₂ q / A₁ q)
    field_simp
    linear_combination -key
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_log_glue F.isClosed_level hOD₂
    (fun j => hlev ▸ (hDU₂ j).trans inter_subset_left) hDc₂
    (fun j => ⟨V₂ j, hV₂o j, hlev ▸ hV₂e j⟩) hrim₂ hne₂ hD₂d hlog₂ hρc hρ0
    (h := fun q => h₁ q - h₂ q) (hlev ▸ ((hh₁.mono h21).sub hh₂)) (hlev ▸ hρP)
  -- lifts with equal transition factors
  set c₁ : M → ℂ := fun q => (A₁ q * Complex.exp (Λ q))⁻¹
  set c₂ : M → ℂ := fun q => (A₂ q)⁻¹
  have hc₁ : ContinuousOn c₁ F.below :=
    (hA₁.mul (Complex.continuous_exp.comp hΛ).continuousOn).inv₀ fun q hq =>
      mul_ne_zero (hA₁0 q hq) (Complex.exp_ne_zero _)
  have hc₂ : ContinuousOn c₂ G.below := hA₂.inv₀ hA₂0
  have hmul0 : ∀ {c : ℂ} {s : ℂ × ℂ}, c ≠ 0 → s ≠ 0 → ((c * s.1, c * s.2) : ℂ × ℂ) ≠ 0 :=
    fun hc hs e => hs (Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left hc)
      ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left hc))
  have hc₁0 : ∀ q ∈ F.below, c₁ q ≠ 0 := fun q hq =>
    inv_ne_zero (mul_ne_zero (hA₁0 q hq) (Complex.exp_ne_zero _))
  refine mk_eq_mk_of_lifts he hu hu' F.isClosed_below G.isClosed_below (hFb ▸ hGb ▸ hH)
    (s₁ := fun q => (c₁ q * (s₁ q).1, c₁ q * (s₁ q).2))
    (s₂ := fun q => (c₂ q * (s₂ q).1, c₂ q * (s₂ q).2)) (s₁' := t₁) (s₂' := t₂)
    ((hc₁.mul hs₁.fst).prodMk (hc₁.mul hs₁.snd)) ((hc₂.mul hs₂.fst).prodMk (hc₂.mul hs₂.snd))
    ht₁ ht₂ (fun q hq => ⟨(hs₁p q hq).1.mul _, hmul0 (hc₁0 q hq) (hs₁p q hq).2⟩)
    (fun q hq => ⟨(hs₂p q hq).1.mul _, hmul0 (inv_ne_zero (hA₂0 q hq)) (hs₂p q hq).2⟩)
    ht₁p ht₂p fun q hq => ?_
  have hl : q ∈ F.level := hFl ▸ ⟨hFb ▸ hq.1, hGb ▸ hq.2⟩
  show spinorFactor (c₁ q * (s₁ q).1, c₁ q * (s₁ q).2) (c₂ q * (s₂ q).1, c₂ q * (s₂ q).2) = φ' q
  have := hA₁0 q hq.1; have := hA₂0 q hq.2; have := hφ0 q hl; have := Complex.exp_ne_zero (Λ q)
  have hc := hc₁0 q hq.1
  have hval : c₂ q * φ q / c₁ q = φ' q := by
    simp only [c₁, c₂, hΛe q hl, ρ]
    field_simp
  rw [hφe q hl, show ((c₂ q * (φ q * (s₁ q).1), c₂ q * (φ q * (s₁ q).2)) : ℂ × ℂ) =
      ((c₂ q * φ q / c₁ q) * (c₁ q * (s₁ q).1), (c₂ q * φ q / c₁ q) * (c₁ q * (s₁ q).2)) by
    field_simp]
  rw [hval]
  exact spinorFactor_mul (hmul0 hc (hs₁p q hq.1).2) _

/-- **At most one class.**  A tuple with a point on each lower and each upper circle of a diagram
of a closed three-manifold with a frame has at most one class for a base point off the circles. -/
theorem isGeneratorSpinClass_unique
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : H₁ ∪ H₂ = univ)
    (hαc : ∀ i, Continuous (α i)) (hβc : ∀ j, Continuous (β j))
    (σ τ : Equiv.Perm (Fin g)) (hxα : ∀ k, x k ∈ range (α (σ k)))
    (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂) (hzα : ∀ i, z ∉ range (α i))
    (hzβ : ∀ j, z ∉ range (β j)) {c c' : Manifold.VectorFieldClass (𝓡 3) M}
    (hc : HeegaardFloer.IsGeneratorSpinClass H₁ H₂ α β z x c)
    (hc' : HeegaardFloer.IsGeneratorSpinClass H₁ H₂ α β z x c') : c = c' := by
  obtain ⟨w, hw, v, hv, h, rfl⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hc
  obtain ⟨w', hw', v', hv', h', rfl⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hc'
  exact mk_eq_mk_of_compatibleFields he hH hαc hβc hw hw' σ τ hxα hxβ hz hzα hzβ hv hv' h h'

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
