/-
The Sugawara operators on the vectors of words, as differential operators of order two.
-/
import Canon.Lemmas.QuantisationTheory.ThetaGluing.Rotation
import Canon.Lemmas.FurtherProofs.LaszloHitchin.ComplexVelocity
import Canon.Lemmas.FurtherProofs.LaszloHitchin.SugawaraVacuum
import Canon.Lemmas.FurtherProofs.LaszloHitchin.SugawaraWords
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordChart
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordLift
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordOperator
import Canon.Lemmas.FurtherProofs.LaszloVacuum.WordPaths

/-!
# The Sugawara operators in coordinates of words

The operator of a vector field, multiplied by `K + N`, inserts pairs of loops at the vacuum vector
and root loops in the words.  The words with these loops have coordinates in the chart.  So the
values of the vacua at the result are given by a differential operator of order two that does not
depend on the level.

## Main definition

* `LaszloHitchin.IsLoopVelocity`: the velocities of the classes of words that begin with a loop.

## Main result

* `LaszloHitchin.exists_hasOperatorNear_vectorFieldOperator`
-/

noncomputable section

open QuantisationTheory.ThetaGluing (loopMatrix_append)
open Filter Topology FurtherTheory.Faithful FlatConnection QuantumRep.SUn LaszloRoute LaszloVacuum
  LaszloLoops CFT LieAlgebra LieAlgebra.AffineLaurent FarTopology.ConformalBlocks
open scoped Manifold ContDiff MatrixGroups TensorProduct

namespace LaszloHitchin

variable {g N : ℕ} {hN : 2 ≤ N} {T E E' : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- Words with holomorphic coefficients, moved by a holomorphic map. -/
theorem differentiable_map {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}
    (hL : ∀ a ∈ L, Differentiable ℂ a.2.2) {f : E' → E} (hf : Differentiable ℂ f) :
    ∀ a ∈ L.map fun a => (a.1, a.2.1, fun x => a.2.2 (f x)), Differentiable ℂ a.2.2 := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact (hL b hb).comp hf

/-- The vector `Y` is the velocity of the classes of bundles that are glued, on the conjugate of the
curve of `h`, by words that begin at the loop of `w` with the velocity `s ^ n ⊗ x`. -/
def IsLoopVelocity (Q : QuantumModuli g N 0) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (w : List (RootFactor N)) (n : ℤ) (x : SpecialLinear.sl (Fin N) ℂ)
    (Y : EuclideanSpace ℝ (Fin (moduliDim g N))) : Prop :=
  ∃ (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ → ℂ))) (ρ : ℝ → IrreducibleRep g N 0)
    (r : ℝ) (A B : ℝ → ℂ → Matrix (Fin N) (Fin N) ℂ), IsWordFamilyAt (fun _ => h) 0 L ρ r A B ∧
    (∀ s, s ≠ 0 → loopMatrix (wordAt L 0) s = loopMatrix w s) ∧
    (∀ s, s ≠ 0 → ∀ i j, HasDerivAt (fun τ => loopMatrix (wordAt L τ) s i j)
      ((loopMatrix w s * s ^ n • x.1) i j) 0) ∧ letI := Q.charted
    Y = mfderiv 𝓘(ℝ) (𝓡 (moduliDim g N)) (fun τ => (ρ τ).toModuli) 0 (1 : ℝ)

section Lift

variable {Q : QuantumModuli g N 0} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : ∀ y, IsTeichmullerPoint (h y)} {W W' : Set T} {B : Set E} {B' : Set E'}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}
  {L' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E' → ℂ))}
  {m : T → E → irreducibleModuli g N 0} {m' : T → E' → irreducibleModuli g N 0}

/-- The classes of words with the same loops. -/
theorem IsWordMap.eq_of_loopMatrix_eq (hg : 2 ≤ g) (hC : IsWordMap Q h hh W B L m)
    (hC' : IsWordMap Q h hh W' B' L' m') {y : T} (hy : y ∈ W) (hy' : y ∈ W') {x : E} (hx : x ∈ B)
    {x' : E'} (hx' : x' ∈ B')
    (hw : ∀ s, s ≠ 0 → loopMatrix (wordAt L' x') s = loopMatrix (wordAt L x) s) :
    m y x = m' y x' := by
  obtain ⟨ρ, hρ, h1⟩ := hC.exists_glues y hy x hx
  obtain ⟨ρ', hρ', h2⟩ := hC'.exists_glues y hy' x' hx'
  rw [← h1, ← h2]
  exact (toModuli_eq_of_glues hg (hh y) hw hρ' hρ).symm

/-- Words that contain those of a chart have coordinates in it. -/
theorem IsWordChart.exists_isWordLift_of_eq [FiniteDimensional ℝ T] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ E'] (hg : 2 ≤ g)
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hC : IsWordChart Q h hh W B L m) {q₀ : T × E} (hy : q₀.1 ∈ W) (hx : q₀.2 ∈ B)
    (hL' : ∀ f ∈ L', Differentiable ℂ f.2.2) {ι : E →L[ℂ] E'}
    (hι : ∀ x s, s ≠ 0 → loopMatrix (wordAt L' (ι x)) s = loopMatrix (wordAt L x) s) :
    ∃ W' B' m' U σ, q₀.1 ∈ W' ∧ ι q₀.2 ∈ B' ∧ IsWordMap Q h hh W' B' L' m' ∧
      (q₀.1, ι q₀.2) ∈ U ∧ IsWordLift hN h B L m U L' m' σ ∧
        ∀ᶠ q in 𝓝 q₀, q.1 ∈ W' ∧ ι q.2 ∈ B' ∧ m q.1 q.2 = m' q.1 (ι q.2) := by
  obtain ⟨ρ, hρ, h1⟩ := hC.exists_glues _ hy _ hx
  obtain ⟨W', B', m', hW', hB', hm', h2⟩ := exists_isWordMap Q hN hh hs hL'
    (glues_congr (fun s h0 => hι _ s h0) hρ)
  obtain ⟨U, σ, hU, hσ⟩ := hC.exists_isWordLift hs hm' hy hW' hx hB' (by rw [h2, h1])
  have h3 : Continuous fun q : T × E => ι q.2 := by fun_prop
  refine ⟨W', B', m', U, σ, hW', hB', hm', hU, hσ, ?_⟩
  filter_upwards [continuousAt_fst.eventually (hC.isOpen_left.mem_nhds hy),
    continuousAt_fst.eventually (hm'.isOpen_left.mem_nhds hW'),
    continuousAt_snd.eventually (hC.isOpen_right.mem_nhds hx),
    h3.continuousAt.eventually (hm'.isOpen_right.mem_nhds hB')] with q h4 h5 h6 h7
  exact ⟨h5, h7, hC.eq_of_loopMatrix_eq hg hm' h4 h5 h6 h7 fun s h0 => hι _ s h0⟩

/-- **The derivative of the classes** in terms of the derivative of the coordinates. -/
theorem IsWordLift.mfderiv_eq {U : Set (T × E')} {σ : T × E' → ℂ × E}
    (hσ : IsWordLift hN h B L m U L' m' σ) (hC : IsWordChart Q h hh W B L m) {y : T} (hy : y ∈ W)
    {x : E} (hx : x ∈ B) {x' : E'} (hU : (y, x') ∈ U) (h1 : σ (y, x') = (1, x)) (e : E') :
    letI := Q.charted
    (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) x ((fderiv ℂ (fun x => σ (y, x)) x' e).2 -
        (fderiv ℂ (fun x => σ (y, x)) x' e).1 • x) : EuclideanSpace ℝ (Fin (moduliDim g N))) =
      mfderiv 𝓘(ℝ, E') (𝓡 (moduliDim g N)) (m' y) x' e := by
  let := Q.charted
  set A := fderiv ℂ (fun x => σ (y, x)) x'
  have hσd : HasFDerivAt (fun x => σ (y, x)) A x' := (hσ.differentiableAt _ hU).hasFDerivAt
  have hτ : HasFDerivAt (fun z => (σ (y, z)).1⁻¹ • (σ (y, z)).2) _ x' :=
    ((hasDerivAt_inv (x := (σ (y, x')).1) (by rw [h1]; exact one_ne_zero)).comp_hasFDerivAt x'
      hσd.fst).smul hσd.snd
  have h2 : MDifferentiableAt 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) x :=
    (hC.toIsWordMap.contMDiffAt hy hx).mdifferentiableAt (by simp)
  have h3 : (σ (y, x')).1⁻¹ • (σ (y, x')).2 = x := by rw [h1, inv_one, one_smul]
  have hc : ContinuousAt (fun x => (y, x)) x' := by fun_prop
  have h4 : m' y =ᶠ[𝓝 x'] fun z => m y ((σ (y, z)).1⁻¹ • (σ (y, z)).2) :=
    (hc.eventually (hσ.isOpen.mem_nhds hU)).mono fun z hz => (hσ.class_eq _ hz).symm
  have h5 := h2.hasMFDerivAt
  rw [← h3] at h5
  have h6 := (HasMFDerivAt.comp x' h5 (hτ.restrictScalars ℝ).hasMFDerivAt).congr_of_eventuallyEq h4
  have h7 : (σ (y, x')).1⁻¹ • (A e).2 + (-((σ (y, x')).1 ^ 2)⁻¹ * (A e).1) • (σ (y, x')).2 =
      (A e).2 - (A e).1 • x := by
    rw [h1]
    module
  rw [h6.mfderiv]
  refine Eq.trans ?_ (congrArg₂ (fun (z : E) (v : E) =>
    (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) z v : EuclideanSpace ℝ (Fin (moduliDim g N))))
      h3.symm h7.symm)
  rfl

/-- The derivatives of the classes of words are velocities. -/
theorem IsWordMap.isLoopVelocity [FiniteDimensional ℂ E'] (hg : 2 ≤ g) (hN : 2 ≤ N)
    (hC' : IsWordMap Q h hh W' B' L' m') {y : T} (hy : y ∈ W') {x' : E'} (hx' : x' ∈ B')
    {w : List (RootFactor N)} (hw : ∀ s, s ≠ 0 → loopMatrix (wordAt L' x') s = loopMatrix w s)
    {n : ℤ} {x : SpecialLinear.sl (Fin N) ℂ} {e : E'} (he : ∀ s, s ≠ 0 → ∀ i j, HasDerivAt
      (fun τ : ℝ => loopMatrix (wordAt L' (x' + τ • e)) s i j)
        ((loopMatrix w s * s ^ n • x.1) i j) 0) : letI := Q.charted
    IsLoopVelocity Q (h y) w n x (mfderiv 𝓘(ℝ, E') (𝓡 (moduliDim g N)) (m' y) x' e) := by
  let := Q.charted
  let γ : ℝ → E' := fun τ => x' + τ • e
  have hγ : ContDiff ℝ ∞ γ := by fun_prop
  have hγ0 : γ 0 = x' := by simp [γ]
  obtain ⟨ρ₀, hρ₀, h0⟩ := hC'.exists_glues y hy x' hx'
  obtain ⟨ρ, r, A, B, hρ, hF⟩ := exists_isWordFamilyAt (h := fun _ : ℝ => h y) (t₀ := 0)
    (L := L'.map fun a => (a.1, a.2.1, fun τ => a.2.2 (γ τ))) (ρ₀ := ρ₀) hg hN
    (.of_forall fun _ => hh y) (fun _ _ _ => contDiffAt_const) (fun f hf => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
      exact ((contDiff_of_differentiable (hC'.differentiable b hb)).comp hγ).contDiffAt)
    (by rwa [wordAt_map, hγ0])
  refine ⟨_, ρ, r, A, B, hF, fun s hs => by rw [wordAt_map, hγ0, hw s hs], fun s hs i j => ?_,
    ?_⟩
  · simp only [wordAt_map]
    exact he s hs i j
  · have h1 : (fun τ => (ρ τ).toModuli) =ᶠ[𝓝 0] fun τ => m' y (γ τ) := by
      have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), γ τ ∈ B' := hγ.continuous.continuousAt.eventually
        (by rw [hγ0]; exact hC'.isOpen_right.mem_nhds hx')
      filter_upwards [h2, hF.isGluingData] with τ hτ hτ'
      obtain ⟨ρ', hρ', h3⟩ := hC'.exists_glues y hy _ hτ
      rw [← h3]
      exact toModuli_eq_of_glues hg (hh y) (fun s _ => by rw [wordAt_map])
        (hτ'.isGluingOf hF.pos) hρ'
    have h3 : HasMFDerivAt 𝓘(ℝ, E') (𝓡 (moduliDim g N)) (m' y) (γ 0) _ :=
      ((hC'.contMDiffAt hy (hγ0.symm ▸ hx')).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : HasDerivAt γ ((1 : ℝ) • e) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x'
    have h5 := (HasMFDerivAt.comp (0 : ℝ) h3 h4.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h1
    rw [h5.mfderiv]
    exact congrArg₂ (fun (z : E') (v : E') => (mfderiv 𝓘(ℝ, E') (𝓡 (moduliDim g N)) (m' y) z v :
      EuclideanSpace ℝ (Fin (moduliDim g N)))) hγ0.symm
        ((one_smul ℝ ((1 : ℝ) • e)).trans (one_smul ℝ e)).symm

end Lift

/-- The second derivative of a holomorphic function along two vectors, one after the other. -/
theorem dHol_dHol_eq [FiniteDimensional ℂ E] {F : E → ℂ} (hF : Differentiable ℂ F) {x e e' : E}
    {G : ℂ → ℂ} {a : ℂ} (hG : ∀ ε : ℂ, HasDerivAt (fun ε' : ℂ => F (x + ε • e + ε' • e')) (G ε) 0)
    (ha : HasDerivAt G a 0) : dHol e (dHol e' F) x = a := by
  have h1 : dHol e' F = fun z => fderiv ℂ F z e' := funext fun z => dHol_eq_fderiv (hF z) e'
  have h2 : ContDiff ℂ 2 F := contDiff_iff_contDiffAt.2 fun z =>
    (StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn isOpen_univ
      hF.differentiableOn z trivial).contDiffAt
  have h3 : Differentiable ℂ fun z => fderiv ℂ F z e' :=
    ((h2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by simp)
  have h4 : ∀ ε : ℂ, fderiv ℂ F (x + ε • e) e' = G ε := fun ε => by
    have h5 : HasDerivAt (fun ε' : ℂ => x + ε • e + ε' • e') e' 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e').const_add (x + ε • e)
    exact ((hF _).hasFDerivAt.comp_hasDerivAt_of_eq 0 h5 (by simp)).unique (hG ε)
  have h5 : HasDerivAt (fun ε : ℂ => x + ε • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add x
  have h6 := (h3 x).hasFDerivAt.comp_hasDerivAt_of_eq 0 h5 (by simp)
  rw [h1, dHol_eq_fderiv (h3 x)]
  exact h6.unique (ha.congr_of_eventuallyEq (.of_forall h4))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The words of a concatenation. -/
theorem wordAt_append (L L' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))) (x : E) :
    wordAt (L ++ L') x = wordAt L x ++ wordAt L' x :=
  List.map_append

/-- The derivative at zero, in a real time, of the products of a matrix with a path. -/
theorem hasDerivAt_mul_apply (A : Matrix (Fin N) (Fin N) ℂ) {M : ℂ → Matrix (Fin N) (Fin N) ℂ}
    {M' : Matrix (Fin N) (Fin N) ℂ} (hM : ∀ i j, HasDerivAt (fun ε => M ε i j) (M' i j) 0)
    (i j : Fin N) : HasDerivAt (fun τ : ℝ => (A * M τ) i j) ((A * M') i j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _
    (HasDerivAt.comp_ofReal (z := 0) (by simpa using hM k j))

section Loops

variable [FiniteDimensional ℝ T] [FiniteDimensional ℂ E] {Q : QuantumModuli g N 0}
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : ∀ y, IsTeichmullerPoint (h y)} {W : Set T} {B : Set E}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}
  {m : T → E → irreducibleModuli g N 0} {q₀ : T × E}

/-- The action of a word on the vacuum module. -/
abbrev wordAction (hN : 2 ≤ N) (K : ℕ) (w : List (RootFactor N)) :
    Module.End ℂ (vacuumModule hN K) :=
  wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) w

/-- The action of the loop `t ^ n ⊗ x` on the vacuum module. -/
abbrev loopAction (hN : 2 ≤ N) (K : ℕ) (n : ℤ) (x : SpecialLinear.sl (Fin N) ℂ) :
    Module.End ℂ (vacuumModule hN K) :=
  (vacuumRep hN K).toLieHom (AffineLaurent.loop _ _ (HahnSeries.single n (1 : ℂ) ⊗ₜ x))

/-- **Two loops inserted at the vacuum vector** are an operator of order two. -/
theorem exists_hasOperatorNear_loop_loop (hg : 2 ≤ g)
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hC : IsWordChart Q h hh W B L m) (hy : q₀.1 ∈ W) (hx : q₀.2 ∈ B)
    (n n' : ℤ) (x x' : SpecialLinear.sl (Fin N) ℂ) : letI := Q.charted
    ∃ b b' : T × E → ℂ × E, HasOperatorNear hN h L q₀
      (fun K φ q => φ (wordAction hN K (wordAt L q.2)
        (loopAction hN K n x (loopAction hN K n' x' (slHighestVector hN (vacuumWeight hN K))))))
      (fun q β => β (b q) * β (b' q)) ∧ ∀ᶠ q in 𝓝 q₀,
        IsLoopVelocity Q (h q.1) (wordAt L q.2) n x
          (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m q.1) q.2 ((b q).2 - (b q).1 • q.2)) ∧
        IsLoopVelocity Q (h q.1) (wordAt L q.2) n' x'
          (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m q.1) q.2 ((b' q).2 - (b' q).1 • q.2)) := by
  obtain ⟨u, hu, hu0, hu1, hu2⟩ := exists_complexVelocity hN n x
  obtain ⟨u', hu', hu0', hu1', hu2'⟩ := exists_complexVelocity hN n' x'
  let L' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E × ℂ × ℂ → ℂ)) :=
    L.map (fun a => (a.1, a.2.1, fun x => a.2.2 x.1)) ++
      (u.map (fun a => (a.1, a.2.1, fun x => a.2.2 x.2.1)) ++
        u'.map fun a => (a.1, a.2.1, fun x => a.2.2 x.2.2))
  have hL' : ∀ f ∈ L', Differentiable ℂ f.2.2 := by
    simp only [L', List.mem_append]
    rintro f (hf | hf | hf)
    · exact differentiable_map hC.differentiable differentiable_fst f hf
    · exact differentiable_map hu (differentiable_fst.comp differentiable_snd) f hf
    · exact differentiable_map hu' (differentiable_snd.comp differentiable_snd) f hf
  have hL'x : ∀ z, wordAt L' z = wordAt L z.1 ++ (wordAt u z.2.1 ++ wordAt u' z.2.2) := fun z => by
    simp only [L', wordAt_append, wordAt_map]
  let ι : E →L[ℂ] E × ℂ × ℂ := ContinuousLinearMap.inl ℂ E (ℂ × ℂ)
  have hι : ∀ x, wordAt L' (ι x) = wordAt L x ++ (wordAt u 0 ++ wordAt u' 0) := fun x => hL'x _
  obtain ⟨W', B', m', U, σ, hW', hB', hm', hU, hσ, hev⟩ :=
    hC.exists_isWordLift_of_eq hg hs hy hx hL' (ι := ι) fun x s h0 => by
      rw [hι, loopMatrix_append,
        loopMatrix_append, hu0 s h0, hu0' s h0, mul_one, mul_one]
  have hv : ∀ K x, loopOrbitVector hN K (wordAt L' (ι x)) = loopOrbitVector hN K (wordAt L x) :=
    fun K x => by
      rw [hι, loopOrbitVector_eq_wordFlow, loopOrbitVector_eq_wordFlow, wordFlow_append,
        wordFlow_append, (hu2 K).1, (hu2' K).1, mul_one, mul_one]
  have hev' := hev.mono fun q hq => hq.2.2
  obtain ⟨V, hV, hqV, hVσ⟩ := exists_isOpen_lift hσ hC hy hx hU hev' hv
  refine ⟨liftVelocity σ ι (0, 1, 0), liftVelocity σ ι (0, 0, 1),
    (hasOperatorNear_dHol_dHol hσ hC hy hx hU hev' hv (0, 1, 0) (0, 0, 1)).congr
      (.of_forall fun q K φ _ _ => ?_) (.of_forall fun q β _ => rfl), ?_⟩
  · refine dHol_dHol_eq (fun z => differentiableAt_apply_loopOrbitVector hN
      (fun f hf => hL' f hf z) φ) (G := fun ε => φ (wordAction hN K (wordAt L q.2)
        (wordAction hN K (wordAt u ε) (loopAction hN K n' x'
          (slHighestVector hN (vacuumWeight hN K)))))) (fun ε => ?_) ?_
    · have h1 : ∀ ε', φ (loopOrbitVector hN K (wordAt L' (ι q.2 + ε • (0, 1, 0) +
          ε' • (0, 0, 1)))) = (φ ∘ₗ wordAction hN K (wordAt L q.2) ∘ₗ wordAction hN K (wordAt u ε))
            (wordAction hN K (wordAt u' ε') (slHighestVector hN (vacuumWeight hN K))) := by
        intro ε'
        have h2 : ι q.2 + ε • ((0 : E), (1 : ℂ), (0 : ℂ)) + ε' • ((0 : E), (0 : ℂ), (1 : ℂ)) =
            (q.2, ε, ε') := by simp [ι]
        rw [h2, hL'x, loopOrbitVector_eq_wordFlow, wordFlow_append, wordFlow_append]
        rfl
      exact ((hu2' K).2 _ _).congr_of_eventuallyEq (.of_forall h1)
    · exact (hu2 K).2 (φ ∘ₗ wordAction hN K (wordAt L q.2)) _
  · filter_upwards [hev, hV.mem_nhds hqV, continuousAt_fst.eventually (hC.isOpen_left.mem_nhds hy),
      continuousAt_snd.eventually (hC.isOpen_right.mem_nhds hx)] with q hq hqV hqW hqB
    have h1 : ∀ s, s ≠ 0 → loopMatrix (wordAt L' (ι q.2)) s = loopMatrix (wordAt L q.2) s :=
      fun s h0 => by rw [hι, loopMatrix_append, loopMatrix_append, hu0 s h0, hu0' s h0, mul_one,
        mul_one]
    have h2 : ∀ τ : ℝ, ι q.2 + τ • ((0 : E), (1 : ℂ), (0 : ℂ)) = (q.2, (τ : ℂ), 0) := fun τ => by
      simp [ι]
    have h3 : ∀ τ : ℝ, ι q.2 + τ • ((0 : E), (0 : ℂ), (1 : ℂ)) = (q.2, 0, (τ : ℂ)) := fun τ => by
      simp [ι]
    constructor
    · rw [liftVelocity, hσ.mfderiv_eq hC hqW hqB (hVσ q hqV).1 (hVσ q hqV).2]
      refine hm'.isLoopVelocity hg hN hq.1 hq.2.1 h1 fun s h0 i j => ?_
      have h4 := hasDerivAt_mul_apply (loopMatrix (wordAt L q.2) s) (M' := s ^ n • x.1)
        (hu1 s h0) i j
      refine h4.congr_of_eventuallyEq (.of_forall fun τ => ?_)
      beta_reduce
      rw [h2, hL'x, loopMatrix_append, loopMatrix_append, hu0' s h0, mul_one]
    · rw [liftVelocity, hσ.mfderiv_eq hC hqW hqB (hVσ q hqV).1 (hVσ q hqV).2]
      refine hm'.isLoopVelocity hg hN hq.1 hq.2.1 h1 fun s h0 i j => ?_
      have h4 := hasDerivAt_mul_apply (loopMatrix (wordAt L q.2) s) (M' := s ^ n' • x'.1)
        (hu1' s h0) i j
      refine h4.congr_of_eventuallyEq (.of_forall fun τ => ?_)
      beta_reduce
      rw [h3, hL'x, loopMatrix_append, loopMatrix_append, hu0 s h0, one_mul]

omit [FiniteDimensional ℂ E] in
/-- The first derivative of a holomorphic function along a vector. -/
theorem dHol_eq_of_hasDerivAt {F : E → ℂ} {x e : E} (hF : DifferentiableAt ℂ F x) {a : ℂ}
    (ha : HasDerivAt (fun ε : ℂ => F (x + ε • e)) a 0) : dHol e F x = a := by
  have h5 : HasDerivAt (fun ε : ℂ => x + ε • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add x
  rw [dHol_eq_fderiv hF]
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 h5 (by simp)).unique ha

/-- **A root loop inserted in the words**, multiplied by `K + N`, is an operator of order two with
symbol zero. -/
theorem hasOperatorNear_rootLoop (hg : 2 ≤ g)
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hC : IsWordChart Q h hh W B L m) (hy : q₀.1 ∈ W) (hx : q₀.2 ∈ B)
    (i : ℕ) (r : {p : Fin N × Fin N // p.1 ≠ p.2}) (n : ℤ) : HasOperatorNear hN h L q₀
      (fun K φ q => ((K : ℂ) + N) * φ (wordAction hN K ((wordAt L q.2).take i)
        ((vacuumRep hN K).toLieHom (rootLoop _ _ _ _ r.2 n)
          (loopOrbitVector hN K ((wordAt L q.2).drop i))))) fun _ _ => 0 := by
  let L' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E × ℂ → ℂ)) :=
    (L.take i).map (fun a => (a.1, a.2.1, fun x => a.2.2 x.1)) ++
      ((r, n, Prod.snd) :: (L.drop i).map fun a => (a.1, a.2.1, fun x => a.2.2 x.1))
  have hL' : ∀ f ∈ L', Differentiable ℂ f.2.2 := by
    simp only [L', List.mem_append, List.mem_cons]
    rintro f (hf | rfl | hf)
    · exact differentiable_map (fun f hf => hC.differentiable f (List.mem_of_mem_take hf))
        differentiable_fst f hf
    · exact differentiable_snd
    · exact differentiable_map (fun f hf => hC.differentiable f (List.mem_of_mem_drop hf))
        differentiable_fst f hf
  have hL'x : ∀ z, wordAt L' z = (wordAt L z.1).take i ++ ((r, n, z.2) :: (wordAt L z.1).drop i) :=
    fun z => by
      simp only [L', wordAt, List.map_append, List.map_cons, List.map_map, Function.comp_def,
        List.map_take, List.map_drop]
  let ι : E →L[ℂ] E × ℂ := ContinuousLinearMap.inl ℂ E ℂ
  have hι : ∀ x, wordAt L' (ι x) = (wordAt L x).take i ++ ((r, n, 0) :: (wordAt L x).drop i) :=
    fun x => hL'x _
  obtain ⟨W', B', m', U, σ, hW', hB', hm', hU, hσ, hev⟩ :=
    hC.exists_isWordLift_of_eq hg hs hy hx hL' (ι := ι) fun x s h0 => by
      have h1 : loopMatrix ((r, n, (0 : ℂ)) :: (wordAt L x).drop i) s =
          (1 + Matrix.single r.1.1 r.1.2 (0 * s ^ n)) * loopMatrix ((wordAt L x).drop i) s := rfl
      rw [hι, loopMatrix_append, h1, zero_mul, Matrix.single_zero, add_zero, one_mul,
        ← loopMatrix_append, List.take_append_drop]
  have hv : ∀ K x, loopOrbitVector hN K (wordAt L' (ι x)) = loopOrbitVector hN K (wordAt L x) :=
    fun K x => by
      rw [hι, loopOrbitVector_eq_wordFlow, wordFlow_append, wordFlow, flow_zero, one_mul,
        ← wordFlow_append, List.take_append_drop, loopOrbitVector_eq_wordFlow]
  refine (hasOperatorNear_dHol hσ hC hy hx hU (hev.mono fun q hq => hq.2.2) hv (0, 1)).congr
    (.of_forall fun q K φ _ _ => congrArg _ (dHol_eq_of_hasDerivAt
      (differentiableAt_apply_loopOrbitVector hN (fun f hf => hL' f hf _) φ) ?_))
        (.of_forall fun q β _ => rfl)
  have h1 : ∀ ε, φ (loopOrbitVector hN K (wordAt L' (ι q.2 + ε • (0, 1)))) =
      (φ ∘ₗ wordAction hN K ((wordAt L q.2).take i)) (flow
        (exists_vacuumRep_rootLoop_pow_eq_zero hN K _ _ r.2 n) ε
          (loopOrbitVector hN K ((wordAt L q.2).drop i))) := fun ε => by
    have h2 : ι q.2 + ε • ((0 : E), (1 : ℂ)) = (q.2, ε) := by simp [ι]
    rw [h2, hL'x, loopOrbitVector_eq_wordFlow, wordFlow_append, wordFlow,
      loopOrbitVector_eq_wordFlow]
    rfl
  have h3 := hasDerivAt_apply_flow (exists_vacuumRep_rootLoop_pow_eq_zero hN K _ _ r.2 n)
    (φ ∘ₗ wordAction hN K ((wordAt L q.2).take i)) (loopOrbitVector hN K ((wordAt L q.2).drop i)) 0
  rw [flow_zero] at h3
  exact h3.congr_of_eventuallyEq (.of_forall h1)

/-- **The operator of a vector field** on the vectors of the words is an operator of order two. -/
theorem exists_hasOperatorNear_vectorFieldOperator [NeZero N] (hg : 2 ≤ g)
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hC : IsWordChart Q h hh W B L m) (hy : q₀.1 ∈ W) (hx : q₀.2 ∈ B)
    {ℓ : T → LaurentSeries ℂ} {U : Set T} (hU : IsOpen U) (hyU : q₀.1 ∈ U)
    (hℓ : IsSeriesFamily ∞ U ℓ) (M : ℕ) (hM : ∀ y, ∀ k < -(M : ℤ), (ℓ y).coeff k = 0) :
    letI := Q.charted
    ∃ b b' : ℕ → ℕ → Fin (Module.finrank ℂ (SpecialLinear.sl (Fin N) ℂ)) → T × E → ℂ × E,
      HasOperatorNear hN h L q₀ (fun K φ q => ((K : ℂ) + N) *
        φ (vectorFieldOperator hN K (ℓ q.1) (loopOrbitVector hN K (wordAt L q.2))))
        (fun q β => -(2 : ℂ)⁻¹ * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          (ℓ q.1).coeff (-1 - i - j) * ∑ a, β (b i j a q) * β (b' i j a q)) ∧
      ∀ᶠ q in 𝓝 q₀, ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, ∀ a,
        IsLoopVelocity Q (h q.1) (wordAt L q.2) (-(i + 1)) (slBasis N a) (mfderiv 𝓘(ℝ, E)
          (𝓡 (moduliDim g N)) (m q.1) q.2 ((b i j a q).2 - (b i j a q).1 • q.2)) ∧
        IsLoopVelocity Q (h q.1) (wordAt L q.2) (-(j + 1)) ((slTraceForm N).dualBasis
          SpecialLinear.traceForm_nondegenerate (slBasis N) a) (mfderiv 𝓘(ℝ, E)
            (𝓡 (moduliDim g N)) (m q.1) q.2 ((b' i j a q).2 - (b' i j a q).1 • q.2)) := by
  let := Q.charted
  choose b b' hb hbv using fun i j : ℕ => fun a => exists_hasOperatorNear_loop_loop (hN := hN) hg hs
    hC hy hx (-(i + 1)) (-(j + 1)) (slBasis N a) ((slTraceForm N).dualBasis
      SpecialLinear.traceForm_nondegenerate (slBasis N) a)
  have hcoef : ∀ k, IsFibrewiseHolomorphic (Prod.fst ⁻¹' U : Set (T × E))
      fun q => (ℓ q.1).coeff k := fun k =>
    ⟨(hℓ.1 k).comp contDiffOn_fst fun _ h => h,
      fun q _ => differentiableAt_const ((ℓ q.1).coeff k)⟩
  have hU' : (Prod.fst ⁻¹' U : Set (T × E)) ∈ 𝓝 q₀ :=
    (hU.preimage continuous_fst).mem_nhds hyU
  obtain ⟨R, hR⟩ := exists_vectorFieldOperator_loopOrbitVector (hN := hN) M L
  have h1 := (HasOperatorNear.sum (Finset.range M) fun i _ => HasOperatorNear.sum (Finset.range M)
    fun j _ => (HasOperatorNear.sum Finset.univ fun a _ => hb i j a).mul hU'
      (hcoef (-1 - i - j)))
  have h2 := HasOperatorNear.sum (Finset.univ : Finset (Fin L.length)) fun i _ =>
    HasOperatorNear.sum (Finset.range R) fun r _ => (hasOperatorNear_rootLoop (hN := hN) hg hs hC hy
      hx i (L.get i).1 ((L.get i).2.1 - 1 - M + r)).mul hU'
        (f := fun q => (L.get i).2.1 * (L.get i).2.2 q.2 * (ℓ q.1).coeff (r - M))
        ⟨((contDiffOn_const.mul ((contDiff_of_differentiable (hC.differentiable _
          (L.get_mem i))).comp contDiff_snd).contDiffOn).mul (hcoef _).contDiffOn),
          fun q hq => ((differentiableAt_const _).mul (hC.differentiable _ (L.get_mem i) _)).mul
            ((hcoef _).differentiableAt q hq)⟩
  refine ⟨b, b', ((h1.mul hU' (f := fun _ => -(2 : ℂ)⁻¹) ⟨contDiffOn_const, fun _ _ =>
    differentiableAt_const _⟩).add h2).congr (.of_forall fun q K φ _ _ => ?_)
      (.of_forall fun q β _ => ?_), ?_⟩
  · have h3 := congrArg (φ ∘ₗ wordAction hN K (wordAt L q.2))
      (smul_vectorFieldOperator_slHighestVector hN K M (hM q.1))
    rw [hR K (ℓ q.1) (hM q.1) q.2, map_add, mul_add]
    simp only [map_smul, map_sum, smul_eq_mul, LinearMap.comp_apply] at h3 ⊢
    refine congrArg₂ (· + ·) h3.symm ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  · simp only [mul_zero, Finset.sum_const_zero, add_zero]
  · refine (Finset.eventually_all _).2 fun i _ => (Finset.eventually_all _).2 fun j _ =>
      Filter.eventually_all.2 fun a => ?_
    have h3 := hbv i j a
    exact h3

end Loops

end LaszloHitchin

end
