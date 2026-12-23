/-
The loop group space of a compact quasi-Hamiltonian space.
-/
import Canon.Geometry.Manifold.LoopGroup
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LocallyFree
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeFibreForm
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeFibreManifold
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeRoundTrip
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The fibre product of a quasi-Hamiltonian space with the connections

For a compact quasi-Hamiltonian space the pairs of a point and a connection with the same value in
`G` form a Banach manifold, a Hamiltonian loop group space with proper moment map whose holonomy
manifold is the given space.

## Main results

* `LieGroup.loopPairing_eq_zero`: the pairing is nondegenerate.
* `LieGroup.IsQuasiHamiltonian.exists_loopSpace`: the theorem.
-/

open Set Filter Function Topology SobolevCircle
open scoped Manifold ContDiff Matrix.Norms.L2Operator

universe v

noncomputable section

namespace LieGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- The pairing of connections with the loop algebra is nondegenerate for a positive form. -/
theorem loopPairing_eq_zero {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {a : LoopConnection E s}
    (h : ∀ ξ, loopPairing m a ξ = 0) : a = 0 := by
  obtain ⟨n, ι, 𝔤, e, B, -, -, -, -, -, -, -, -, -, hB, -, -⟩ :=
    exists_loopRepresentation (s := s) m
  have h0 := LoopGauge.eq_zero_of_forall_connPairing (B := B) (𝔤 := 𝔤) (fun X hX hX0 => ?_) hs.out
    (Vec.map (e : E →L[ℝ] 𝔤) a) fun ξ => ?_
  · have := congrArg (Vec.map (e.symm : 𝔤 →L[ℝ] E)) h0
    rwa [Vec.map_map, map_zero, Vec.map_eq_self (fun v => e.symm_apply_apply v)] at this
  · have hX' := hB (e.symm ⟨X, hX⟩) (e.symm ⟨X, hX⟩)
    rw [e.apply_symm_apply] at hX'
    by_contra hne
    refine (hm (e.symm ⟨X, hX⟩) fun h' => hne ?_).ne' (hX'.symm.trans hX0)
    have h'' := congrArg e h'
    rw [e.apply_symm_apply] at h''
    exact congrArg Subtype.val (h''.trans (map_zero e))
  · have hξ := h (Vec.map (e.symm : 𝔤 →L[ℝ] E) ξ)
    rwa [loopPairing_eq_connPairing m hB, Vec.map_map,
      Vec.map_eq_self (fun v => e.apply_symm_apply v)] at hξ

variable [ConnectedSpace G] {m : OrthogonalStructure 𝓘(ℝ, E) G} {d : ℕ} {M : Type v}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [MulAction G M]
  {τ : (p : M) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}

omit [T2Space M] in
/-- **The loop group space.** -/
theorem IsQuasiHamiltonian.exists_loopSpace (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (h : IsQuasiHamiltonian (𝓡 d) m τ Φ) :
      ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F)
        (_ : ChartedSpace F {p : M × LoopConnection E s // Φ p.1 = loopHolonomy p.2 1})
        (_ : IsManifold 𝓘(ℝ, F) ∞ {p : M × LoopConnection E s // Φ p.1 = loopHolonomy p.2 1})
        (_ : MulAction (SobolevLoop E G s)
          {p : M × LoopConnection E s // Φ p.1 = loopHolonomy p.2 1}),
        let N := {p : M × LoopConnection E s // Φ p.1 = loopHolonomy p.2 1}
        let σ : (x : N) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ :=
          Manifold.pullback 𝓘(ℝ, F) (𝓡 d) (fun x : N => x.1.1) τ -
            Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) (fun x : N => x.1.2)
              (loopConnectionForm m)
        ContMDiff 𝓘(ℝ, F) ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s)) ∞ (Subtype.val : N → _) ∧
        (∀ x : N, Function.Injective
          (mfderiv 𝓘(ℝ, F) ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s)) Subtype.val x)) ∧
        (∀ (x : N) (v : EuclideanSpace ℝ (Fin d)) (α : LoopConnection E s),
          (∃ u, mfderiv 𝓘(ℝ, F) ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s)) Subtype.val x u = (v, α)) ↔
            mfderiv (𝓡 d) 𝓘(ℝ, E) Φ x.1.1 v = mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
              (fun A : LoopConnection E s => (loopHolonomy A 1 : G)) x.1.2 α) ∧
        (∀ (γ : SobolevLoop E G s) (x : N),
          (γ • x).1 = (γ (0 : AddCircle (1 : ℝ)) • x.1.1, γ.gaugeAction x.1.2)) ∧
        IsHamiltonianLoopSpace 𝓘(ℝ, F) m σ (fun x : N => x.1.2) ∧
        IsProperMap (fun x : N => x.1.2) ∧
        IsHolonomyManifold 𝓘(ℝ, F) (𝓡 d) m σ (fun x : N => x.1.2) Φ (fun x : N => x.1.1) ∧
        Manifold.pullback 𝓘(ℝ, F) (𝓡 d) (fun x : N => x.1.1) τ =
          σ + Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) (fun x : N => x.1.2)
            (loopConnectionForm m) := by
  -- facts on the loop group
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  let ev : SobolevLoop E G s →* G := SobolevLoop.evalHom (0 : AddCircle (1 : ℝ))
  let hol : LoopConnection E s → G := fun a => loopHolonomy a 1
  have hV : ContMDiff (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, LoopConnection E s))
      𝓘(ℝ, LoopConnection E s) ∞
      fun x : SobolevLoop E G s × LoopConnection E s => x.1 • x.2 :=
    SobolevLoop.contMDiff_uncurry_gaugeAction
  obtain ⟨U, sec, g, hcover⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  have hev : ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) ∞ ev := SobolevLoop.contMDiff_evalHom 0
  have hhol : ∀ (u : SobolevLoop E G s) a, hol (u • a) = ev u * hol a * (ev u)⁻¹ :=
    loopHolonomy_gaugeAction
  have hεi : ∀ u : SobolevLoop E G s, Manifold.pullback 𝓘(ℝ, LoopConnection E s)
      𝓘(ℝ, LoopConnection E s) (fun a : LoopConnection E s => u • a) (loopConnectionForm m) =
        loopConnectionForm m := pullback_gaugeAction_loopConnectionForm m
  have hcontr := fun (a : LoopConnection E s)
      (ξ : TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s)) (v : LoopConnection E s) =>
    loopConnectionForm_generatingVector m a v ξ
  have hvel := (SobolevLoop.bijective_velocity (E := E) (G := G) (s := s)).surjective
  -- the structure
  have hsmG := h.contMDiffSMul
  obtain ⟨F, iF, iFn, iFc, ⟨dd⟩⟩ : ∃ (F : Type) (_ : NormedAddCommGroup F)
      (_ : NormedSpace ℝ F) (_ : CompleteSpace F), Nonempty
        (∀ p : Manifold.fibreProduct Φ hol, Manifold.SliceAt ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s)) F
          (Manifold.fibreProduct Φ hol) (p : M × LoopConnection E s)) := by
    rcases isEmpty_or_nonempty (Manifold.fibreProduct Φ hol) with he | ⟨⟨p₀⟩⟩
    · exact ⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, inferInstance,
        ⟨fun p => he.elim p⟩⟩
    · have : CompleteSpace (LinearMap.ker (Manifold.fibreConstraint (𝓡 d) 𝓘(ℝ, E) Φ hol
          p₀.1).toLinearMap) := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
      exact ⟨_, inferInstance, inferInstance, this,
        hcover.nonempty_slices_fibreProduct hV h.contMDiff_momentMap p₀⟩
  let N := {p : M × LoopConnection E s // Φ p.1 = loopHolonomy p.2 1}
  let cs : ChartedSpace F N := Manifold.sliceChartedSpace dd
  have hNm : IsManifold 𝓘(ℝ, F) ∞ N := Manifold.isManifold_slice dd
  have hval : ContMDiff 𝓘(ℝ, F) ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s)) ∞
      (Subtype.val : N → M × LoopConnection E s) := Manifold.contMDiff_slice_val dd
  let act : MulAction (SobolevLoop E G s) N :=
    { smul := fun γ x => ⟨(ev γ • x.1.1, γ • x.1.2), by
        show Φ (ev γ • x.1.1) = hol (γ • x.1.2)
        rw [hhol, h.momentMap_smul]
        exact congrArg (fun k => ev γ * k * (ev γ)⁻¹) x.2⟩
      one_smul := fun x => Subtype.ext
        (Prod.ext ((congrArg (· • x.1.1) (map_one ev)).trans (one_smul G _)) (one_smul _ _))
      mul_smul := fun γ δ x => Subtype.ext
        (Prod.ext ((congrArg (· • x.1.1) (map_mul ev γ δ)).trans (mul_smul _ _ _))
          (mul_smul _ _ _)) }
  have hsmul : ContMDiff (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      fun p : SobolevLoop E G s × N => p.1 • p.2 := by
    refine Manifold.contMDiff_slice_of_comp_val dd ?_
    let IL := 𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, F)
    have hz : ContMDiff IL ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s)) ∞
        fun p : SobolevLoop E G s × N => (p.2 : M × LoopConnection E s) := hval.comp contMDiff_snd
    have ha : ContMDiff IL 𝓘(ℝ, E) ∞ fun p : SobolevLoop E G s × N => ev p.1 :=
      hev.comp contMDiff_fst
    have hb : ContMDiff IL (𝓡 d) ∞ fun p : SobolevLoop E G s × N => ev p.1 • p.2.1.1 :=
      (ContMDiffSMul.contMDiff_smul (I := 𝓘(ℝ, E)) (I' := 𝓡 d) (G := G) (M := M) (n := ∞)).comp
        (ha.prodMk (contMDiff_fst.comp hz))
    have hc : ContMDiff IL (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, LoopConnection E s)) ∞
        fun p : SobolevLoop E G s × N => (p.1, (p.2 : M × LoopConnection E s).2) :=
      contMDiff_fst.prodMk (contMDiff_snd.comp hz)
    exact (hb.prodMk (hV.comp hc)).congr fun p => rfl
  let : ChartedSpace F (Manifold.fibreProduct Φ hol) := cs
  let : MulAction (SobolevLoop E G s) (Manifold.fibreProduct Φ hol) := act
  let p₁ : N → M := fun x => x.1.1
  let p₂ : N → LoopConnection E s := fun x => x.1.2
  have hp₁ : ContMDiff 𝓘(ℝ, F) (𝓡 d) ∞ p₁ := contMDiff_fst.comp hval
  have hp₂ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) ∞ p₂ := contMDiff_snd.comp hval
  have hbased : ∀ u ∈ SobolevLoop.basedSubgroup E G s, ∀ x : N, (u • x).1.1 = x.1.1 :=
    fun u hu x => by
      show ev u • x.1.1 = x.1.1
      rw [show ev u = 1 from MonoidHom.mem_ker.1 hu, one_smul]
  have hQ : Manifold.IsGaugeQuotient 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F)
      (SobolevLoop.basedSubgroup E G s) hol p₂ p₁ Φ :=
    hcover.isGaugeQuotient_fibreProduct hV h.contMDiff_momentMap.continuous hsmul hval
      (fun u x => rfl) hbased
  have hd₁ : ∀ x, Surjective (mfderiv 𝓘(ℝ, F) (𝓡 d) p₁ x) :=
    hcover.surjective_mfderiv_fst hV h.contMDiff_momentMap hval
      fun hf => Manifold.contMDiffAt_slice_of_comp_val dd hf
  have hpd₁ : MDifferentiable 𝓘(ℝ, F) (𝓡 d) p₁ := hp₁.mdifferentiable (by simp)
  have hpd₂ : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) p₂ :=
    hp₂.mdifferentiable (by simp)
  have hΦd : MDifferentiable (𝓡 d) 𝓘(ℝ, E) Φ := h.contMDiff_momentMap.mdifferentiable (by simp)
  have hhd : MDifferentiable 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E) hol :=
    contMDiff_loopHolonomy.mdifferentiable (by simp)
  have hinj : ∀ x : N, Injective (mfderiv 𝓘(ℝ, F) ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s))
      (fun y : N => (p₁ y, p₂ y)) x) :=
    fun x => hQ.injective_mfderiv_prodMap hcover hp₁ hd₁ x
  have hrange := fun x : N => hQ.range_mfderiv_prodMap hcover hp₁ hd₁ hV x
  set σ : (x : N) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ :=
    Manifold.pullback 𝓘(ℝ, F) (𝓡 d) p₁ τ -
      Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) p₂ (loopConnectionForm m)
  obtain ⟨hσs, hσd⟩ := Manifold.extDeriv_fibreForm hp₁ hp₂ hΦd hhd (fun x => x.2) h.isSmoothForm
    (isSmoothForm_loopConnectionForm m) h.extDeriv_eq (extDeriv_loopConnectionForm m)
  have hrel : ∀ (x : N) u, mfderiv (𝓡 d) 𝓘(ℝ, E) Φ (p₁ x) (mfderiv 𝓘(ℝ, F) (𝓡 d) p₁ x u) =
      mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E) hol (p₂ x)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) p₂ x u) := fun x u => by
    have h1 := mfderiv_comp_apply x (hΦd (p₁ x)) (hpd₁ x) u
    have h2 := mfderiv_comp_apply x (hhd (p₂ x)) (hpd₂ x) u
    rw [show Φ ∘ p₁ = hol ∘ p₂ from funext fun y : N => y.2] at h1
    exact h1.symm.trans h2
  have hsplit : ∀ (x : N) (a b : TangentSpace 𝓘(ℝ, F) x), σ x ![a, b] =
      τ (p₁ x) ![mfderiv 𝓘(ℝ, F) (𝓡 d) p₁ x a, mfderiv 𝓘(ℝ, F) (𝓡 d) p₁ x b] -
        loopConnectionForm m (p₂ x) ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) p₂ x a,
          mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) p₂ x b] := fun x a b =>
    congrArg₂ (· - ·)
      ((Manifold.pullback_apply _ _ _ _).trans
        (congrArg (τ (p₁ x)) (funext fun i => by fin_cases i <;> rfl)))
      ((Manifold.pullback_apply _ _ _ _).trans
        (congrArg (loopConnectionForm m (p₂ x)) (funext fun i => by fin_cases i <;> rfl)))
  have hsm : ContMDiffSMul 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) ∞ (SobolevLoop E G s) N := ⟨hsmul⟩
  have hmom : ∀ (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s)) (x : N)
      (v : TangentSpace 𝓘(ℝ, F) x),
      σ x ![generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) ξ x, v] =
        loopPairing m (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) p₂ x v)
          (SobolevLoop.velocity ξ) := fun ξ x v => by
    have hev1 : MDifferentiableAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) ev 1 :=
      (hev.mdifferentiable (by simp)) 1
    have horb := mdifferentiableAt_orbitMap (I := 𝓘(ℝ, LoopAlgebra E s)) (J := 𝓘(ℝ, F)) x
      (1 : SobolevLoop E G s)
    have h1 : mfderiv 𝓘(ℝ, F) (𝓡 d) p₁ x
        (generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) ξ x) =
        generatingVectorField 𝓘(ℝ, E) (𝓡 d)
          (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) ev 1 ξ) (p₁ x) := by
      have e1 := mfderiv_comp_apply_of_eq (g := p₁) (f := fun u : SobolevLoop E G s => u • x) 1
        (hpd₁ x) horb (one_smul _ x) ξ
      have e2 := mfderiv_comp_apply_of_eq (g := fun k : G => k • p₁ x) (f := ev) 1
        (mdifferentiableAt_orbitMap (I := 𝓘(ℝ, E)) (J := 𝓡 d) (p₁ x) 1) hev1 (map_one ev) ξ
      rw [show p₁ ∘ (fun u : SobolevLoop E G s => u • x) = (fun k : G => k • p₁ x) ∘ ev from rfl]
        at e1
      exact e1.symm.trans e2
    have h2 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) p₂ x
        (generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) ξ x) =
        mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopConnection E s)
          (fun u : SobolevLoop E G s => u • p₂ x) 1 ξ :=
      (mfderiv_comp_apply_of_eq (g := p₂) (f := fun u : SobolevLoop E G s => u • x) 1
        (hpd₂ x) horb (one_smul _ x) ξ).symm
    have h3 := h.apply_generatingVectorField (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) ev 1 ξ)
      (p₁ x) (mfderiv 𝓘(ℝ, F) (𝓡 d) p₁ x v)
    have h4 := hcontr (p₂ x) ξ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) p₂ x v)
    have hθ : (show E from Manifold.pullback (𝓡 d) 𝓘(ℝ, E) Φ
        (leftMaurerCartan 𝓘(ℝ, E) + rightMaurerCartan 𝓘(ℝ, E)) (p₁ x)
          ![mfderiv 𝓘(ℝ, F) (𝓡 d) p₁ x v]) =
        Manifold.pullback 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E) hol
          (leftMaurerCartan 𝓘(ℝ, E) + rightMaurerCartan 𝓘(ℝ, E)) (p₂ x)
            ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) p₂ x v] := by
      let θ : (k : G) → TangentSpace 𝓘(ℝ, E) k [⋀^Fin 1]→L[ℝ] E :=
        leftMaurerCartan 𝓘(ℝ, E) + rightMaurerCartan 𝓘(ℝ, E)
      have key : ∀ k k' : G, k = k' → ∀ w : E,
          (show E from θ k ![w]) = θ k' ![w] := by
        rintro k _ rfl w
        rfl
      refine (Manifold.pullback_apply _ _ _ _).trans
        (Eq.trans ?_ (Manifold.pullback_apply _ _ _ _).symm)
      refine (congrArg _ (funext fun i => by fin_cases i; rfl)).trans
        ((key _ _ x.2 _).trans ?_)
      exact congrArg _ (funext fun i => by fin_cases i; exact hrel x v)
    rw [hsplit, h1, h2]
    refine (congrArg₂ (· - ·) h3 h4).trans ?_
    rw [hθ]
    ring
  have hham : IsHamiltonianLoopSpace 𝓘(ℝ, F) m σ p₂ :=
  { completeSpace := iFc
    boundarylessManifold := inferInstance
    contMDiffSMul := hsm
    isSmoothForm := hσs
    contMDiff_momentMap := hp₂
    momentMap_smul := fun γ x => rfl
    pullback_smul := fun γ => Manifold.pullback_fibreForm
      (f₁ := fun y : M => ev γ • y) (f₂ := fun a : LoopConnection E s => γ • a)
      ((hsmul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp))
      (fun y => mdifferentiableAt_const_smul 𝓘(ℝ, E) (ev γ) y)
      ((hV.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp))
      hpd₁ hpd₂ rfl rfl (h.pullback_smul _) (hεi γ)
    extDeriv_eq_zero := hσd
    apply_generatingVectorField := hmom
    eq_zero_of_forall := fun x u hu => by
      refine Manifold.eq_zero_of_fibreForm (p₁ := p₁) (p₂ := p₂) (Φ₀ := Φ) (hol := hol) (hd₁ x)
        (fun w h₁ h₂ => hinj x ?_) (hrel x) (fun y hy hy' => ?_) (fun w hw => ?_) hu
      · rw [(hpd₁ x).mfderiv_prod (hpd₂ x)]
        exact Prod.ext (h₁.trans (map_zero _).symm) (h₂.trans (map_zero _).symm)
      · refine h.disjoint (p₁ x) hy ?_
        show (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun k : G => (Φ (p₁ x))⁻¹ * k) (Φ (p₁ x)))
          (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ (p₁ x) y) = 0
        rw [hy', map_zero]
      · refine loopPairing_eq_zero hm fun η => ?_
        obtain ⟨ξ, rfl⟩ := hvel η
        rw [← hmom]
        have hsw : ∀ (β : TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ) a b,
            β ![a, b] = -β ![b, a] := fun β a b => by
          have := β.toAlternatingMap.map_swap ![b, a] (show (0 : Fin 2) ≠ 1 by decide)
          rwa [show ![b, a] ∘ Equiv.swap (0 : Fin 2) 1 = ![a, b] from
            funext fun i => by fin_cases i <;> rfl] at this
        rw [hsw, hw, neg_zero] }
  refine ⟨F, iF, iFn, iFc, cs, hNm, act, ?_⟩
  intro N' σ'
  refine ⟨hval, Manifold.injective_mfderiv_slice_val dd, fun x v α => ?_, fun γ x => rfl, hham,
    hQ.isProperMap,
    { isHamiltonian := hham
      surjective := hQ.isOpenQuotientMap.surjective
      contMDiff := hp₁
      surjective_mfderiv := hd₁
      eq_iff := hQ.apply_eq_iff
      map_smul := fun γ x => rfl
      momentMap_eq := hQ.map_apply },
    (sub_add_cancel _ _).symm⟩
  have hr := SetLike.ext_iff.1 (hrange x) ((v, α) : EuclideanSpace ℝ (Fin d) × LoopConnection E s)
  exact hr.trans sub_eq_zero

end LieGroup
