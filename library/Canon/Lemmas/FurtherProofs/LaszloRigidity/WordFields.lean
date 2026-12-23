/-
Holomorphic fields along families of glued bundles.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.InsertionVelocity
import Canon.Lemmas.FurtherProofs.LaszloRigidity.WordMaps

/-!
# Fields along families of glued bundles

The bundles of a holomorphic family are modifications of one flat bundle by words.  When `1 + ε X`
is inserted before the words, for a Laurent polynomial `X`, the bundles move with a velocity that
depends holomorphically on the parameter of the family.

## Main results

* `LaszloRigidity.isHolomorphicInto_toModuli`: the family is a holomorphic map to the moduli space.
* `LaszloRigidity.exists_isHolomorphicAlong`: the fields.
-/

open Complex Set Filter Topology FlatConnection QuantumRep.SUn LaszloRoute
open FurtherTheory.Faithful LaszloHitchin LieAlgebra.SpecialLinear
open QuantisationTheory.ThetaGluing (loopMatrix_append)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LaszloRigidity

variable {g N : ℕ} {d : ZMod N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {W : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ → ℂ))} {ρ₀ : IrreducibleRep g N d}
  {γ : ℂ → IrreducibleRep g N d}

/-- The words `u` and `W`, where the coefficients of `u` depend on a second parameter. -/
def insertWord (u W : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ → ℂ))) :
    List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ × ℂ → ℂ)) :=
  (u.map fun f => (f.1, f.2.1, fun q => f.2.2 q.2)) ++
    W.map fun f => (f.1, f.2.1, fun q => f.2.2 q.1)

theorem wordAt_insertWord (u : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ → ℂ))) (q : ℂ × ℂ) :
    wordAt (insertWord u W) q = wordAt u q.2 ++ wordAt W q.1 := by
  simp [insertWord, wordAt, Function.comp_def]

/-- A factor before another, as a logarithmic derivative. -/
theorem conj_insert {P V X : Matrix (Fin N) (Fin N) ℂ} (hV : IsUnit V.det) :
    P * V * (V⁻¹ * (X * V)) * (P * V)⁻¹ = P * X * P⁻¹ := by
  simp only [Matrix.mul_inv_rev, mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hV, Matrix.mul_nonsing_inv_cancel_left _ _ hV]

/-- A modification depends on the values of the loop off `0`. -/
theorem IsModification.congr {R R' : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    {M M' A : ℂ → Matrix (Fin N) (Fin N) ℂ} (hA : IsModification h R R' M A)
    (he : ∀ s, s ≠ 0 → M' s = M s) : IsModification h R R' M' A where
  isHolomorphicOffOrbit := hA.isHolomorphicOffOrbit
  det_eq_one := hA.det_eq_one
  map_generator := hA.map_generator
  isRegular := hA.isRegular.congr (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [he s hs])

section Insertion

variable {u : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ → ℂ))} {X : ℤ →₀ sl (Fin N) ℂ}
  (hu : ∀ f ∈ u, ContDiff ℂ ∞ f.2.2) (hW : ∀ f ∈ W, ContDiff ℂ ∞ f.2.2)

include hu hW

theorem contDiff_insertWord : ∀ f ∈ insertWord u W, ContDiff ℂ ∞ f.2.2 := by
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hf
    exact (hu f hf').comp contDiff_snd
  · obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hf
    exact (hW f hf').comp contDiff_fst

variable (hu0 : ∀ s, s ≠ 0 → loopMatrix (wordAt u 0) s = 1)
  (hud : ∀ s, s ≠ 0 → HasDerivAt (fun c => loopMatrix (wordAt u c) s) (laurentValue s X) 0)

include hud

/-- The derivative of the loops in the direction of the second parameter. -/
theorem fderiv_loopMatrix_insertWord (b : ℂ) {s : ℂ} (hs : s ≠ 0) :
    fderiv ℂ (fun q => loopMatrix (wordAt (insertWord u W) q) s) (b, 0) (0, 1) =
      laurentValue s X * loopMatrix (wordAt W b) s := by
  have h1 := ((loopMatrix_wordAt fun f hf => ((contDiff_insertWord hu hW f hf).differentiable
    (by simp)) (b, 0)).1 s).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      ((hasDerivAt_const (0 : ℂ) b).prodMk (hasDerivAt_id (0 : ℂ)))
  refine h1.unique (((hud s hs).mul_const _).congr_of_eventuallyEq (.of_forall fun t => ?_))
  simp [wordAt_insertWord, loopMatrix_append]

include hu0

/-- The velocity of a family of words at a parameter. -/
theorem isInsertionVelocity_mfderiv (Q : QuantumModuli g N d) (hh : IsTeichmullerPoint h)
    {ρ : ℂ × ℂ → IrreducibleRep g N d} {b : ℂ}
    (hρ : ∀ᶠ q in 𝓝 (b, 0), ∃ A, IsModification (mirrorMarking h) (values (tuple ρ₀))
      (values (tuple (ρ q))) (loopMatrix (wordAt (insertWord u W) q)) A) : letI := Q.charted
    IsInsertionVelocity h ρ₀ (wordAt W b) (ρ (b, 0)) X
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 (moduliDim g N)) (fun q => (ρ q).toModuli) (b, 0)
        ((0, 1) : ℂ × ℂ)) := by
  let := Q.charted
  intro r A B hr hAB
  have h0 : ∀ s, s ≠ 0 → loopMatrix (wordAt (insertWord u W) (b, 0)) s =
      loopMatrix (wordAt W b) s := fun s hs => by
    rw [wordAt_insertWord, loopMatrix_append, hu0 s hs, one_mul]
  have h1 := isPolarVelocity_mfderiv Q hh (contDiff_insertWord hu hW) hρ hr (A := A) (B := B)
    ⟨hAB.isHolomorphicOffOrbit, hAB.det_eq_one, hAB.map_generator, hAB.differentiableOn_disc,
      hAB.det_disc, fun s hs hs0 => by rw [h0 s hs0, hAB.eq_mul s hs hs0]⟩ (0, 1)
  refine h1.congr ((IsRegular.of_analyticAt (X := fun _ => 0) analyticAt_const).congr ?_)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin]
    with s hs hs0
  rw [sub_eq_zero, fderiv_loopMatrix_insertWord hu hW hud b hs0, h0 s hs0, hAB.eq_mul s hs hs0]
  exact (conj_insert (LaszloLoops.det_loopMatrix (wordAt W b) s ▸ isUnit_one)).symm

end Insertion

section Fields

variable (Q : QuantumModuli g N d) (hh : IsTeichmullerPoint h) (hW : ∀ f ∈ W, ContDiff ℂ ∞ f.2.2)
  (hγ : ∀ b, ∃ A, IsModification (mirrorMarking h) (values (tuple ρ₀)) (values (tuple (γ b)))
    (loopMatrix (wordAt W b)) A)

include hW hγ

/-- The classes of the bundles of a holomorphic family. -/
theorem isHolomorphicInto_toModuli : letI := Q.charted
    IsHolomorphicInto (𝓡 (moduliDim g N)) (fun m v => Q.complexStructure h hh m v)
      fun b => (γ b).toModuli := by
  let := Q.charted
  exact ⟨continuous_iff_continuousAt.2 fun b =>
    (contMDiffAt_toModuli Q hh hW (.of_forall hγ)).continuousAt,
      fun f a hf => differentiableAt_comp_toModuli Q hh hW (.of_forall hγ) hf.self_of_nhds⟩

/-- **The fields along a family of glued bundles.** -/
theorem exists_isHolomorphicAlong (hN : 2 ≤ N) (X : ℤ →₀ sl (Fin N) ℂ) : letI := Q.charted
    ∃ σ : ℂ → EuclideanSpace ℝ (Fin (moduliDim g N)), IsHolomorphicAlong (𝓡 (moduliDim g N))
      (fun m v => Q.complexStructure h hh m v) (fun b => (γ b).toModuli) σ ∧
        ∀ b, IsInsertionVelocity h ρ₀ (wordAt W b) (γ b) X (σ b) := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  obtain ⟨u, hu, hu0, hud⟩ := exists_hasDerivAt_loopMatrix_one hN X
  replace hu : ∀ f ∈ u, ContDiff ℂ ∞ f.2.2 := fun f hf => by
    obtain ⟨α, β, h1⟩ := hu f hf
    rw [funext h1]
    fun_prop
  have hL := contDiff_insertWord hu hW
  have h0 : ∀ b s, s ≠ 0 → loopMatrix (wordAt (insertWord u W) (b, 0)) s =
      loopMatrix (wordAt W b) s := fun b s hs => by
    rw [wordAt_insertWord, loopMatrix_append, hu0 s hs, one_mul]
  have hγ' : ∀ b, ∃ A, IsModification (mirrorMarking h) (values (tuple ρ₀)) (values (tuple (γ b)))
      (loopMatrix (wordAt (insertWord u W) (b, 0))) A := fun b =>
    (hγ b).imp fun A hA => hA.congr (h0 b)
  have hc : ∀ b : ℂ, Tendsto (fun b : ℂ => (b, (0 : ℂ))) (𝓝 b) (𝓝 (b, 0)) := fun b =>
    (by fun_prop : Continuous fun b : ℂ => (b, (0 : ℂ))).tendsto b
  have h1 : ∀ b, ∃ ρ : ℂ × ℂ → IrreducibleRep g N d, ∀ᶠ q in 𝓝 (b, 0),
      ∃ A, IsModification (mirrorMarking h) (values (tuple ρ₀)) (values (tuple (ρ q)))
        (loopMatrix (wordAt (insertWord u W) q)) A := fun b => by
    obtain ⟨A₀, hA₀⟩ := hγ' b
    obtain ⟨r₀, hr₀, B₀, hAB₀⟩ := hA₀.exists_isModificationData hg hh
    obtain ⟨ρ, r, A, B, -, hF⟩ := exists_isModificationFamilyAt (h := fun _ : ℂ × ℂ => h)
      (t₀ := (b, 0)) (L := insertWord u W) hg Q.rank_pos.ne' (.of_forall fun _ => hh)
      (fun _ _ _ => contDiffAt_const) (fun f hf => ((hL f hf).restrict_scalars ℝ).contDiffAt)
      (lift_tuple ρ₀) hr₀ hAB₀
    exact ⟨ρ, hF.isModificationData.mono fun q hq =>
      ⟨_, isModification_of_isModificationData hF.pos hq⟩⟩
  choose ρ hρ using h1
  have key : ∀ a, ∀ᶠ b in 𝓝 a, (ρ a (b, 0)).toModuli = (γ b).toModuli ∧
      IsInsertionVelocity h ρ₀ (wordAt W b) (γ b) X (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 (moduliDim g N))
        (fun q => (ρ a q).toModuli) (b, 0) ((0, 1) : ℂ × ℂ)) := fun a => by
    filter_upwards [(hc a).eventually (hρ a).eventually_nhds] with b hb
    have h2 : (ρ a (b, 0)).toModuli = (γ b).toModuli := by
      obtain ⟨A, hA⟩ := hb.self_of_nhds
      obtain ⟨r, hr, B, hAB⟩ := hA.exists_isModificationData hg hh
      obtain ⟨A', hA'⟩ := hγ' b
      obtain ⟨r', hr', B', hAB'⟩ := hA'.exists_isModificationData hg hh
      exact toModuli_eq_of_isModificationData hg hh hr hr' (fun _ _ => rfl) hAB hAB'
    refine ⟨h2, ?_⟩
    classical
    have h3 := isInsertionVelocity_mfderiv hu hW hu0 hud Q hh (b := b)
      (ρ := Function.update (ρ a) (b, 0) (γ b)) (by
        filter_upwards [hb] with q hq
        rcases eq_or_ne q (b, 0) with rfl | hne
        · rw [Function.update_self]
          exact hγ' b
        · rwa [Function.update_of_ne hne])
    rw [Function.update_self] at h3
    have h4 : (fun q => (Function.update (ρ a) (b, 0) (γ b) q).toModuli) =
        fun q => (ρ a q).toModuli := funext fun q => by
      rcases eq_or_ne q (b, 0) with rfl | hne
      · rw [Function.update_self, h2]
      · rw [Function.update_of_ne hne]
    rwa [h4] at h3
  refine ⟨_, fun f a hf => ?_, fun b => (key b).self_of_nhds.2⟩
  set F : ℂ × ℂ → irreducibleModuli g N d := fun q => (ρ a q).toModuli
  have ha : F (a, 0) = (γ a).toModuli := (key a).self_of_nhds.1
  have hs : ∀ᶠ q in 𝓝 (a, (0 : ℂ)), ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 (moduliDim g N)) ∞ F q :=
    (hρ a).eventually_nhds.mono fun q hq => contMDiffAt_toModuli Q hh hL hq
  have hf' : ∀ᶠ q in 𝓝 (a, (0 : ℂ)), IsHolomorphicFunctionAt (𝓡 (moduliDim g N))
      (fun m v => Q.complexStructure h hh m v) f (F q) :=
    hs.self_of_nhds.continuousAt.eventually (by rwa [ha])
  have hd : DifferentiableAt ℂ (fun b => deriv (fun τ : ℝ => f (F (b, τ))) 0) a := by
    refine differentiableAt_deriv_param (f := fun q : ℝ × ℂ => f (F (q.2, q.1))) ?_ ?_
    · have h2 : ContDiffAt ℝ ∞ (f ∘ F) (a, ((0 : ℝ) : ℂ)) :=
        (hf'.self_of_nhds.1.comp (a, (0 : ℂ)) hs.self_of_nhds).contDiffAt
      exact ContDiffAt.comp ((0 : ℝ), a) (f := fun q : ℝ × ℂ => (q.2, (q.1 : ℂ)))
        (h2.of_le ENat.LEInfty.out)
          (contDiff_snd.prodMk (ofRealCLM.contDiff.comp contDiff_fst)).contDiffAt
    · have h3 : Tendsto (fun τ : ℝ => (a, (τ : ℂ))) (𝓝 0) (𝓝 (a, 0)) :=
        (by fun_prop : Continuous fun τ : ℝ => (a, (τ : ℂ))).tendsto 0
      filter_upwards [h3.eventually ((hρ a).eventually_nhds.and hf')] with τ hτ
      exact (differentiableAt_comp_toModuli Q hh hL hτ.1 hτ.2).comp a
        (f := fun b => (b, (τ : ℂ))) (by fun_prop)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [key a, (hc a).eventually (hs.and hf')] with b hb hb'
  obtain ⟨A, hA⟩ := hγ b
  obtain ⟨r, hr, B, hAB⟩ := hA.exists_isModificationData hg hh
  have h4 := (key b).self_of_nhds.2.unique hg hh hr hAB hb.2
  obtain ⟨T, hT, hT'⟩ := exists_hasFDerivAt_comp (hb'.1.mdifferentiableAt (by simp)) hb'.2
  have h5 : HasDerivAt (fun τ : ℝ => (b, (τ : ℂ))) ((0 : ℂ), (1 : ℂ)) 0 :=
    (hasDerivAt_const (0 : ℝ) b).prodMk ((hasDerivAt_id (0 : ℂ)).comp_ofReal)
  refine Eq.trans ?_ ((hT' (0, 1)).symm.trans (hT.comp_hasDerivAt_of_eq (0 : ℝ) h5 rfl).deriv.symm)
  rw [← hb.1]
  exact congrArg (dComplex (𝓡 (moduliDim g N)) f (F (b, 0))) h4

end Fields

end LaszloRigidity
