/-
The holonomy manifold of a Hamiltonian loop group space.
-/
import Canon.Geometry.Manifold.LoopGroup
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Restriction
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.GaugeQuotientSpace
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeQuotientPiece
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# The quotient of a Hamiltonian loop group space by the based loops

The based loops act freely and properly on a Hamiltonian loop group space with proper moment map,
the quotient is compact, and over each open piece of constant dimension it is, with exactly one
two-form, the holonomy manifold, a quasi-Hamiltonian space.

## Main results

* `LieGroup.IsHamiltonianLoopSpace.exists_holonomyManifold`: the theorem.
-/

open Set Filter Function Topology TopologicalSpace SobolevCircle
open scoped Manifold ContDiff

universe v

noncomputable section

namespace LieGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- An action that is proper on the values of an equivariant map is proper. -/
theorem isProperMap_smul_of_equivariant {L N V : Type*} [TopologicalSpace L] [TopologicalSpace N]
    [T2Space N] [TopologicalSpace V] (act : L → N → N) (actV : L → V → V) (Ψ : N → V)
    (hact : Continuous (uncurry act)) (hΨ : Continuous Ψ)
    (heq : ∀ u z, Ψ (act u z) = actV u (Ψ z))
    (hV : IsProperMap fun p : L × V => (actV p.1 p.2, p.2)) :
    IsProperMap fun p : L × N => (act p.1 p.2, p.2) := by
  refine isProperMap_iff_ultrafilter.2 ⟨hact.prodMk continuous_snd, fun 𝒰 y hy => ?_⟩
  have h2 : Tendsto (fun p : L × N => p.2) 𝒰 (𝓝 y.2) := (continuous_snd.tendsto y).comp hy
  have h1 : Tendsto (fun p : L × N => act p.1 p.2) 𝒰 (𝓝 y.1) := (continuous_fst.tendsto y).comp hy
  have hy' : Tendsto (fun p : L × V => (actV p.1 p.2, p.2))
      (𝒰.map fun p => (p.1, Ψ p.2)) (𝓝 (Ψ y.1, Ψ y.2)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    refine (((hΨ.tendsto _).comp h1).congr fun p => heq p.1 p.2).prodMk_nhds
      ((hΨ.tendsto _).comp h2)
  obtain ⟨⟨u, a⟩, -, hua⟩ := (isProperMap_iff_ultrafilter.1 hV).2 hy'
  rw [Ultrafilter.coe_map] at hua
  have hu : Tendsto (fun p : L × N => p.1) 𝒰 (𝓝 u) :=
    (continuous_fst.tendsto (u, a)).comp (f := fun p : L × N => (p.1, Ψ p.2)) hua
  have hp : Tendsto (fun p : L × N => (p.1, p.2)) 𝒰 (𝓝 (u, y.2)) := hu.prodMk_nhds h2
  refine ⟨(u, y.2), Prod.ext ?_ rfl, fun S hS => hp hS⟩
  exact tendsto_nhds_unique ((hact.tendsto _).comp hp) h1

variable [ConnectedSpace G]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {N : Type v}
  [TopologicalSpace N] [T2Space N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [MulAction (SobolevLoop E G s) N] {m : OrthogonalStructure 𝓘(ℝ, E) G}
  {σ : (x : N) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ : N → LoopConnection E s}

/-- **The holonomy manifold.** -/
theorem IsHamiltonianLoopSpace.exists_holonomyManifold (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (h : IsHamiltonianLoopSpace 𝓘(ℝ, F) m σ Ψ) (hproper : IsProperMap Ψ) :
      (∀ γ ∈ SobolevLoop.basedSubgroup E G s, ∀ x : N, γ • x = x → γ = 1) ∧
      ProperSMul (SobolevLoop.basedSubgroup E G s) N ∧
      CompactSpace (Quotient (MulAction.orbitRel (SobolevLoop.basedSubgroup E G s) N)) ∧
      T2Space (Quotient (MulAction.orbitRel (SobolevLoop.basedSubgroup E G s) N)) ∧
      ∃ (_ : MulAction G (Quotient (MulAction.orbitRel (SobolevLoop.basedSubgroup E G s) N)))
        (Φ : Quotient (MulAction.orbitRel (SobolevLoop.basedSubgroup E G s) N) → G)
        (U : ℕ → Set (Quotient (MulAction.orbitRel (SobolevLoop.basedSubgroup E G s) N))),
        (∀ (γ : SobolevLoop E G s) (x : N),
          (Quotient.mk _ (γ • x) :
            Quotient (MulAction.orbitRel (SobolevLoop.basedSubgroup E G s) N)) =
            γ (0 : AddCircle (1 : ℝ)) • Quotient.mk _ x) ∧
        (∀ x : N, Φ (Quotient.mk _ x) = loopHolonomy (Ψ x) 1) ∧
        (∀ d, IsOpen (U d)) ∧ Pairwise (Function.onFun Disjoint U) ∧ (⋃ d, U d) = Set.univ ∧
        ∀ d, ∃ (V : TopologicalSpace.Opens N) (_ : MulAction (SobolevLoop E G s) V)
          (_ : MulAction G (U d)) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (U d))
          (_ : IsManifold (𝓡 d) ∞ (U d)) (q : V → U d)
          (τ : (p : U d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x : N, x ∈ V ↔ Quotient.mk _ x ∈ U d) ∧
          (∀ (γ : SobolevLoop E G s) (x : V), ((γ • x : V) : N) = γ • (x : N)) ∧
          (∀ (g : G) (p : U d),
            ((g • p : U d) : Quotient (MulAction.orbitRel (SobolevLoop.basedSubgroup E G s) N)) =
              g • (p : Quotient (MulAction.orbitRel (SobolevLoop.basedSubgroup E G s) N))) ∧
          (∀ x : V, (q x : Quotient (MulAction.orbitRel (SobolevLoop.basedSubgroup E G s) N)) =
            Quotient.mk _ (x : N)) ∧
          IsHamiltonianLoopSpace 𝓘(ℝ, F) m
            (Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : V → N) σ) (fun x : V => Ψ x) ∧
          IsProperMap (fun x : V => Ψ x) ∧
          CompactSpace (U d) ∧
          IsQuasiHamiltonian (𝓡 d) m τ (fun p => Φ p) ∧
          IsHolonomyManifold 𝓘(ℝ, F) (𝓡 d) m
            (Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : V → N) σ) (fun x => Ψ x)
            (fun p : U d => Φ p) q ∧
          ∀ τ' : (p : U d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ,
            Manifold.pullback 𝓘(ℝ, F) (𝓡 d) q τ' =
                Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : V → N) σ +
                  Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) (fun x : V => Ψ x)
                    (loopConnectionForm m) ↔ τ' = τ := by
  -- facts on the loop group
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  let ev : SobolevLoop E G s →* G := SobolevLoop.evalHom (0 : AddCircle (1 : ℝ))
  let hol : LoopConnection E s → G := fun a => loopHolonomy a 1
  have hV : ContMDiff (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, LoopConnection E s))
      𝓘(ℝ, LoopConnection E s) ∞
      fun x : SobolevLoop E G s × LoopConnection E s => x.1 • x.2 :=
    SobolevLoop.contMDiff_uncurry_gaugeAction
  obtain ⟨U, sec, g, hcover⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  obtain ⟨c, hc, hcv⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
  have hevc : ∀ k, ev (c k) = k := fun k => hcv k 0
  have hc₁ : c 1 = 1 := map_one c
  have hev : MDifferentiableAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) ev 1 :=
    (SobolevLoop.contMDiff_evalHom 0).mdifferentiableAt (by simp)
  have hcurve := SobolevLoop.exists_basedCurve (E := E) (G := G) (s := s)
  have hhol : ∀ (u : SobolevLoop E G s) a, hol (u • a) = ev u * hol a * (ev u)⁻¹ :=
    loopHolonomy_gaugeAction
  have hεi : ∀ u : SobolevLoop E G s, Manifold.pullback 𝓘(ℝ, LoopConnection E s)
      𝓘(ℝ, LoopConnection E s) (fun a : LoopConnection E s => u • a) (loopConnectionForm m) =
        loopConnectionForm m := pullback_gaugeAction_loopConnectionForm m
  have hcontr := fun (a : LoopConnection E s)
      (ξ : TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s)) (v : LoopConnection E s) =>
    loopConnectionForm_generatingVector m a v ξ
  have hprop : IsProperMap fun p : SobolevLoop.basedSubgroup E G s × LoopConnection E s =>
      ((p.1 : SobolevLoop E G s) • p.2, p.2) := SobolevLoop.isProperMap_gaugeAction
  -- the quotient
  have hsmul := h.contMDiffSMul
  have hN : ContMDiff (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      fun x : SobolevLoop E G s × N => x.1 • x.2 := ContMDiffSMul.contMDiff_smul
  obtain ⟨Φ, hQ⟩ := Manifold.isGaugeQuotient_orbitRel hcover hN h.contMDiff_momentMap hproper
    fun u _ z => h.momentMap_smul u z
  let Ω := SobolevLoop.basedSubgroup E G s
  let M := Quotient (MulAction.orbitRel Ω N)
  let q : N → M := Quotient.mk _
  have hfree : ∀ γ ∈ Ω, ∀ x : N, γ • x = x → γ = 1 := fun γ hγ x hx =>
    hcover.eq_one_of_smul γ hγ (Ψ x) ((h.momentMap_smul γ x).symm.trans (congrArg Ψ hx))
  have hpr : ProperSMul Ω N := ⟨isProperMap_smul_of_equivariant
    (fun (u : Ω) z => (u : SobolevLoop E G s) • z) (fun (u : Ω) a => (u : SobolevLoop E G s) • a) Ψ
    (hN.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    h.contMDiff_momentMap.continuous (fun u z => h.momentMap_smul u z) hprop⟩
  have hcomp : CompactSpace M := hQ.compactSpace hcover
  refine ⟨hfree, hpr, hcomp, hQ.t2Space hcover, ?_⟩
  have hmem : ∀ u : SobolevLoop E G s, u ∈ Ω ↔ ev u = 1 := fun u => MonoidHom.mem_ker
  -- the residual action
  have hdesc : ∀ (u u' : SobolevLoop E G s) (z z' : N), ev u = ev u' → q z = q z' →
      q (u • z) = q (u' • z') := fun u u' z z' hu hz => by
    obtain ⟨w, hw, rfl⟩ := (hQ.apply_eq_iff z z').1 hz
    refine (hQ.apply_eq_iff _ _).2 ⟨u' * w * u⁻¹, (hmem _).2 ?_, ?_⟩
    · rw [map_mul, map_mul, (hmem w).1 hw, mul_one, map_inv, hu, mul_inv_cancel]
    · rw [mul_smul, inv_smul_smul, mul_smul]
  let smulM : G → M → M := fun k => Quotient.lift (fun z => q (c k • z)) fun z z' hzz' =>
    hdesc _ _ _ _ rfl (Quotient.sound hzz')
  have hsmulM : ∀ k z, smulM k (q z) = q (c k • z) := fun k z => rfl
  let : MulAction G M :=
    { smul := smulM
      one_smul := fun x => by
        obtain ⟨z, rfl⟩ := Quotient.exists_rep x
        show smulM 1 (q z) = q z
        rw [hsmulM, hc₁, one_smul]
      mul_smul := fun k l x => by
        obtain ⟨z, rfl⟩ := Quotient.exists_rep x
        show smulM (k * l) (q z) = smulM k (smulM l (q z))
        rw [hsmulM, hsmulM, hsmulM, ← mul_smul]
        exact hdesc _ _ _ _ (by rw [map_mul c]) rfl }
  have hqe : ∀ (u : SobolevLoop E G s) z, q (u • z) = ev u • q z := fun u z =>
    hdesc _ _ _ _ (hevc _).symm rfl
  obtain ⟨d, hd, hrank⟩ := hQ.exists_rank hcover
  have hdinv : ∀ (k : G) (x : M), d (k • x) = d x := fun k x => by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    have hcont : Continuous fun k : G => k • q z :=
      hQ.isOpenQuotientMap.continuous.comp
        (hN.continuous.comp (hc.continuous.prodMk continuous_const))
    refine ((hd.comp_continuous hcont).apply_eq_of_preconnectedSpace k 1).trans ?_
    exact congrArg d (one_smul G (q z))
  refine ⟨inferInstance, Φ, fun n => d ⁻¹' {n}, hqe, fun x => hQ.map_apply x,
    fun n => hd.isOpen_fiber n, fun n n' hne => disjoint_left.2 fun x hx hx' =>
      hne ((show d x = n from hx).symm.trans hx'),
    iUnion_eq_univ_iff.2 fun x => ⟨d x, rfl⟩, fun n => ?_⟩
  let O : Opens M := ⟨d ⁻¹' {n}, hd.isOpen_fiber n⟩
  let O' : Opens N := ⟨q ⁻¹' (d ⁻¹' {n}),
    (hd.isOpen_fiber n).preimage hQ.isOpenQuotientMap.continuous⟩
  let : MulAction (SobolevLoop E G s) O' :=
    { smul := fun u z => ⟨u • (z : N), by
        show d (q (u • (z : N))) = n
        rw [hqe, hdinv]
        exact z.2⟩
      one_smul := fun z => Subtype.ext (one_smul _ _)
      mul_smul := fun u w z => Subtype.ext (mul_smul _ _ _) }
  let : MulAction G (d ⁻¹' {n} : Set M) :=
    { smul := fun k x => ⟨k • (x : M), (hdinv k x).trans x.2⟩
      one_smul := fun x => Subtype.ext (one_smul _ _)
      mul_smul := fun k l x => Subtype.ext (mul_smul _ _ _) }
  have hOc : IsClosed (O : Set M) := hd.isClosed_fiber n
  have hQn := hQ.restrict (O := O) (O' := O') hOc (fun z => Iff.rfl) fun u z => rfl
  obtain ⟨cs, hM, hq, hdq⟩ := hQ.exists_manifold_piece (O := O) (O' := O') hOc (fun z => Iff.rfl)
    (fun u z => rfl) hcover (n := n) fun i p hp hpn hfix => by
      obtain ⟨h1, h2⟩ := hrank i p hp hfix
      exact ⟨h1, h2.trans hpn⟩
  let qn : O' → (d ⁻¹' {n} : Set M) := fun z => ⟨q z, z.2⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) (d ⁻¹' {n} : Set M) := cs
  have : IsManifold (𝓡 n) ∞ (d ⁻¹' {n} : Set M) := hM
  have hres : IsHamiltonianLoopSpace 𝓘(ℝ, F) m
      (Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : O' → N) σ) (fun x : O' => Ψ x) :=
    h.restrict O' fun u z => rfl
  have hqne : ∀ (u : SobolevLoop E G s) (z : O'), qn (u • z) = ev u • qn z := fun u z =>
    Subtype.ext (hqe u z)
  obtain ⟨τ, hτ, hτq, hτu⟩ := isQuasiHamiltonian_gaugeQuotient (M := (d ⁻¹' {n} : Set M))
    (J := 𝓡 n) (c := c) hQn hq hdq hc hevc hqne hcover hV hev (fun u hu => (hmem u).1 hu) hc₁
    hcurve hhol hres.momentMap_smul hm hres.isSmoothForm hres.extDeriv_eq_zero hres.pullback_smul
    hres.eq_zero_of_forall (isSmoothForm_loopConnectionForm m) (extDeriv_loopConnectionForm m)
    hεi (fun z ξ w => by
      have hΨd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) (fun x : O' => Ψ x) z :=
        (hres.contMDiff_momentMap.mdifferentiable (by simp)) z
      have hsmO := hres.contMDiffSMul
      have hgen := mfderiv_comp_apply_of_eq (g := fun x : O' => Ψ x)
        (f := fun u : SobolevLoop E G s => u • z) 1 hΨd (mdifferentiableAt_orbitMap z 1)
        (one_smul _ z) ξ
      rw [show (fun x : O' => Ψ x) ∘ (fun u : SobolevLoop E G s => u • z) =
          fun u => u • Ψ z from funext fun u => hres.momentMap_smul u z] at hgen
      have hmom := hres.apply_generatingVectorField ξ z w
      have hhd : MDifferentiableAt 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E) hol (Ψ z) :=
        (contMDiff_loopHolonomy.mdifferentiable (by simp)) _
      rw [Manifold.pullback_apply (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, LoopConnection E s))
        (fun x : O' => Ψ x) (loopConnectionForm m)]
      refine (congrArg₂ (· + ·) hmom ((congrArg (loopConnectionForm m (Ψ z))
        (funext fun i => ?_)).trans (hcontr (Ψ z) ξ
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) (fun x : O' => Ψ x) z w)))).trans ?_
      · fin_cases i
        · exact hgen.symm
        · rfl
      · rw [← add_assoc, add_neg_cancel, zero_add,
          Manifold.pullback_apply (I := 𝓘(ℝ, LoopConnection E s)) (I' := 𝓘(ℝ, E)) hol,
          Manifold.pullback_apply (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, E)) (hol ∘ fun x : O' => Ψ x),
          mfderiv_comp z hhd hΨd]
        congr 3)
  exact ⟨O', inferInstance, inferInstance, cs, hM, qn, τ, fun x => Iff.rfl, fun u z => rfl,
    fun k x => rfl, fun x => rfl, hres, hQn.isProperMap,
    isCompact_iff_compactSpace.1 hOc.isCompact, hτ,
    { isHamiltonian := hres
      surjective := hQn.isOpenQuotientMap.surjective
      contMDiff := hq
      surjective_mfderiv := hdq
      eq_iff := hQn.apply_eq_iff
      map_smul := hqne
      momentMap_eq := hQn.map_apply },
    fun τ' => ⟨fun h' => hτu τ' h', fun e => e ▸ hτq⟩⟩

end LieGroup
