/-
Borders over the ends of a cobordism of singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmallTransport
import Canon.Lemmas.FurtherProofs.SingularSigns.PairLineForms
import Canon.Lemmas.FurtherProofs.SingularSigns.PlacedFunctions
import Canon.Lemmas.FurtherProofs.SingularSigns.PlacedVectors
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedEvaluations

/-!
# Borders which are placed on the ends

A framing of slow paths of pairs over a slice is moved far out on an end of a cobordism with data of
singular instanton homology.  It keeps its sign.

## Main result

* `FarTopology.Excision.CobordismData.IsWeighted.hasPlacedSign`
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Set MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm Pieces WeakSpaces carried
  corner_carried isInvertible_carried)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.Excision.CobordismData

/-- **Borders which are placed on the second pieces** keep their signs. -/
private theorem hasPlacedSign {ι X U T W E W₁ E₁ W₂ E₂ G H : Type*} [AddCommGroup X]
    [Module ℝ X] [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W₁]
    [NormedSpace ℝ W₁] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup W₂]
    [NormedSpace ℝ W₂] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {U0 : Submodule ℝ U}
    {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E} {N : Seminorm ℝ U0}
    {N' : Seminorm ℝ T0} {l : Filter ι} {P : ι → Pieces W E (W₁ × W₂) (E₁ × E₂)}
    {V : Submodule ℝ X} {𝒲 : WeakSpaces V G H} {D : X → X} {L : G →L[ℝ] H} (hD : 𝒲.Realises D L)
    {a : W₂ ≃L[ℝ] G} {b : E₂ ≃L[ℝ] H} {L' : W₂ →L[ℝ] E₂}
    (hL : L = (b : E₂ →L[ℝ] H) ∘L L' ∘L (a.symm : G →L[ℝ] W₂)) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) {p : ι → X → T}
    (hp : ∀ v : V, ∃ hv : ∀ i, p i v ∈ T0,
      Tendsto (fun i => c i • R.tgt ⟨_, hv i⟩ - (P i).glueF (0, b.symm (𝒲.value v))) l (𝓝 0) ∧
        ∃ C, ∀ᶠ i in l, c i * N' ⟨_, hv i⟩ ≤ C)
    {Q₁ : Set (X → ℝ)} {q : ι → U → X}
    (hq : ∀ g ∈ Q₁, ∀ i, IsLinearMap ℝ fun u : U0 => g (q i u))
    (hqb : ∀ g ∈ Q₁, ∀ d > 0, ∃ C, ∀ᶠ i in l, ∀ u : U0,
      |g (q i u)| ≤ c i * (d * N u + C * ‖((P i).cut (R.emb u)).2‖))
    (hqv : ∀ (v : V) x, 𝒲.incl x = 𝒲.value v → ∃ u : ι → U0, (∃ C, ∀ᶠ i in l, N (u i) ≤ C) ∧
      Tendsto (fun i => R.emb (u i) - (P i).glue (0, a.symm x)) l (𝓝 0) ∧
        ∀ g ∈ Q₁, Tendsto (fun i => (c i)⁻¹ * g (q i (u i))) l (𝓝 (g v)))
    {σ : BorderFunction W₂ E₂} {f : Border X X} (hf : ∀ i, (fun u => f.Q u i) ∈ Q₁) {s : ℤ}
    (hs : 𝒲.HasSign L (σ.carried a b) f s) :
    R.HasPlacedSign N N' l (fun i => (P i).swap) L' σ (fun i j => p i (f.ψ j))
      (fun i u => f.Q (q i u)) f.M s := by
  obtain ⟨S, hS, rfl⟩ := hs
  obtain ⟨A, hA, hAQ⟩ := hS.exists_lastMap
  refine ⟨carried a.symm b.symm S, c, ?_, isInvertible_carried hS.isInvertible, rfl, ?_⟩
  · rw [corner_carried, hS.corner_eq, hL]
    ext x
    simp
  · exact
      { pos := hc
        mem := fun i j => (hp ⟨f.ψ j, hS.mem j⟩).choose i
        tendsto_vector := fun j => by
          have h1 : (S (a 0, Pi.single j 1)).1 = 𝒲.value ⟨f.ψ j, hS.mem j⟩ := by
            rw [map_zero, hS.fst_eq, map_zero, zero_add, Finset.sum_eq_single j]
            · rw [Pi.single_eq_same, one_smul]
            · exact fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_smul]
            · exact fun h => (h (Finset.mem_univ j)).elim
          have h2 : (carried a.symm b.symm S (0, Pi.single j 1)).1 =
              b.symm (𝒲.value ⟨f.ψ j, hS.mem j⟩) := congrArg b.symm h1
          rw [h2]
          exact (hp ⟨f.ψ j, hS.mem j⟩).choose_spec.1
        exists_vector_le := fun j => (hp ⟨f.ψ j, hS.mem j⟩).choose_spec.2
        isLinearMap := fun i => ⟨fun u v => funext fun k => (hq _ (hf k) i).map_add u v,
          fun r u => funext fun k => (hq _ (hf k) i).map_smul r u⟩
        exists_form_le := fun k {d} hd => hqb _ (hf k) d hd
        exists_lastMap := ⟨A, hA, fun y => by
          set z := (carried a.symm b.symm S).inverse (0, y)
          have h1 : carried a.symm b.symm S z = (0, y) :=
            (isInvertible_carried hS.isInvertible).self_apply_inverse (0, y)
          have h2 : S (a z.1, z.2) = (0, y) := Prod.ext
            (b.symm.map_eq_zero_iff.1 (congrArg Prod.fst h1 :)) (congrArg Prod.snd h1 :)
          obtain ⟨v, hv, -⟩ := hS.exists_good hD (x := a z.1) (p := z.2) (f := 0)
            ((congrArg Prod.fst h2).trans (map_zero _).symm)
          obtain ⟨u, hu, hu', hug⟩ := hqv v (a z.1) hv
          rw [a.symm_apply_apply] at hu'
          refine ⟨u, hu, hu', ?_⟩
          rw [← hAQ (a z.1, z.2) v y hv h2]
          exact (tendsto_pi_nhds.2 fun k => hug _ (hf k)).add_const _⟩ }

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (E.slices α β e).quaternions}
  {δ : ℝ} [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}
  {e : Fin 1 ⊕ Fin 1} {ξ : OrbifoldField (E.slices α β e).metric} {w : Set (E.slices α β e).Space}
  {π : InstantonWeb.Perturbation (E.slices α β e).atlas univ w}
  {L : SpinLift (E.slices α β e).bundle (univ \ ((E.slices α β e).singular ∪ w))}

/-- **Borders which are placed on an end** keep their signs. -/
theorem IsWeighted.hasPlacedSign (hR : IsWeighted m η R) (hη : 0 < η) (hδ : δ = 1)
    {k : Fin 1 ⊕ Fin 1 → ℝ} (hτ : m.ends.IsClock (time left right) k)
    (hS : IsTermOf (E.slices α β e).metric (E.slices α β e).isOriented
      (E.slices α β e).convex_domain π L (E.slices α β e).isConnection (S e))
    {D : PairPaths (E.slices α β e).atlas → PairPaths (E.slices α β e).atlas}
    {b : ℝ →ᵇ ((E.slices α β e).datum (S e)).ZeroTerm}
    (hD : ((BifoldSlice.slowOperators ξ hS).fasterSpaces hη).Realises D
      (((E.slices α β e).datum (S e)).pairLine b))
    {σ : BorderFunction (E.slices α β e).quaternions.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (E.slices α β e).frame.cylinder.volume)}
    {f : Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)}
    (hf : ∀ i, (fun u => f.Q u i) ∈ pointEvaluations (E.slices α β e).atlas) {s : ℤ}
    (hs : ((BifoldSlice.slowOperators ξ hS).fasterSpaces hη).HasSign
      (((E.slices α β e).datum (S e)).pairLine b)
        (σ.carried (E.slices α β e).quaternions.toPairJets (toPairs _)) f s) :
    R.HasPlacedSign hR.formSize hR.valueSize atTop (fun r : Ioi (0 : ℝ) => (m.ends.pieces e r).swap)
      (((E.slices α β e).datum (S e)).line b) σ
      (fun r j => E.placed α β c e (2 * r + 4 + δ) (f.ψ j))
      (fun r u => f.Q (E.readBack α β e (2 * r + 4 + δ) u)) f.M s := by
  exact CobordismData.hasPlacedSign hD (SliceDatum.pairLine_eq b) (fun r => Real.exp_pos _)
    (fun v => (hR.exists_placed hη hδ hτ.contMDiff hS v).imp fun hv h =>
      ⟨h.1, h.2.imp fun C hC => .of_forall hC⟩)
    (fun g hg r => ((isLinearMap_oneFormEvals (comp_readBack_mem hg _)).mk' _ ∘ₗ
      U.subtype).isLinear)
    (fun g hg d hd => hR.exists_abs_readBack_le hδ.ge hτ hg hd)
    (fun v x hx => hR.exists_readBack hδ.ge hτ hη hS v hx) hf hs

end FarTopology.Excision.CobordismData
