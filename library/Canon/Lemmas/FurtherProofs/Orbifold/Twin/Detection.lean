/-
Perturbations by twin traces which detect the obstructions along trajectories on several bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Direction
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.ObstructionPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.System
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Trajectories

/-!
# Detection on several bundles

A perturbation by twin traces acts on several bundles over a closed three-orbifold.  Let its
critical connections on all of them be non-degenerate and irreducible over the region where the
second loops lie.  Then each obstruction along a trajectory on one of the bundles is seen by a
cylinder function which vanishes near the critical connections on all bundles.

## Main result

* `FurtherProofs.Orbifold.TwinBundle.exists_isDirection`
-/

open scoped Manifold Quaternion RealInnerProductSpace
open Set MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (pathForm)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.TwinBundle

open RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {R : Set X}

/-- Connections on two bundles with the same twin traces correspond under a map which keeps critical
connections and gradient lines. -/
private theorem exists_map {Y Y' : TwinBundle T e R} (hU : IsFull U) (hR : IsOpen R)
    (hR' : IsPreconnected R) {x : U} (hx : x.1.1 ∈ R)
    {π : List (ℝ × TwinData {y : U | y.1.1 ∈ R})} {S : SliceTerm Y.bundle}
    {S' : SliceTerm Y'.bundle} (hS : Y.IsTerm π S) (hS' : Y'.IsTerm π S')
    {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : Y.bundle.IsConnection a)
    (hb : Y'.bundle.IsConnection b) (hspan : Submodule.span ℝ
      (loopTransports e (Y.trivialization.connection a) {y : U | y.1.1 ∈ R} x) = ⊤)
    (h : IsTwin e {y : U | y.1.1 ∈ R} x (Y.sign * Y'.sign) (Y.trivialization.connection a)
      (Y'.trivialization.connection b)) :
    ∃ G : (X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ], G a = b ∧
      (S'.IsCritical b → S.IsCritical a) ∧ ∀ a, S.IsFlowLine univ a →
        S'.IsFlowLine univ (fun t => G (a t)) ∧ ∀ t, Y'.bundle.sliceEnergy
          (pathForm fun t => G (a t)) t = Y.bundle.sliceEnergy (pathForm a) t := by
  obtain ⟨Φ, c, hΦ, h1, h2⟩ := Y.trivialization.exists_isBundleMap_eval_eq Y'.trivialization hU hR
    hR' hx Y.isSign Y'.isSign ha hb hspan h
  obtain ⟨G, hG, -, hGc, hGl⟩ := hΦ.exists_carry (S := S) (S' := S') fun a b ha hb hab => by
    rw [hS.function_eq ha, hS'.function_eq hb, eval, eval]
    exact congrArg List.sum (List.map_congr_left fun t _ =>
      congrArg (t.1 * ·) (h2 t.2 a b ha hb hab))
  obtain rfl := (hG a b).2 h1
  exact ⟨G, rfl, (hGc a).1, hGl univ⟩

variable [T2Space X] [SecondCountableTopology X]

/-- **Obstructions along trajectories** are detected by cylinder functions of twin traces which
vanish near the critical connections on all bundles. -/
theorem exists_isDirection (hU : IsFull U) (hR : IsOpen R) (hR' : IsPreconnected R)
    (hR0 : R.Nonempty) {ι : Type*} [Finite ι] {Y : ι → TwinBundle T e R}
    {π : List (ℝ × TwinData {y : U | y.1.1 ∈ R})} {S : ∀ i, SliceTerm (Y i).bundle}
    (hS : ∀ i, (Y i).IsTerm π (S i)) (hr : ∀ i, (S i).IsRegular)
    (hirr : ∀ i a, (S i).IsCritical a → (Y i).bundle.IsIrreducibleOver R a) {i : ι}
    {α β : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (S i).IsTrajectory α β a) {ψ : ℝ × X → FormSpace}
    (hψ : (S i).line.IsObstruction (pathForm a) ψ) (hψ0 : ψ ≠ 0) :
    ∃ D : TwinData {y : U | y.1.1 ∈ R},
      (∀ j Q, (Y j).IsTerm [(1, D)] Q → (S j).IsDirection Q) ∧
        ∀ Q, (Y i).IsTerm [(1, D)] Q →
          ∫ p, ⟪ψ p, Q.line.toFun (pathForm a) p⟫ ∂T.cylinder.volume ≠ 0 := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hac := ha.isFlowLine.isConnectionPath
  have hw := (SliceTerm.isConnection_of_isObstruction hψ).isConnectionPath_timeSlice
  have hd := ha.hasDerivAt_obstruction hE hψ
  have heval (j : ι) (D : TwinData {y : U | y.1.1 ∈ R}) {Q : SliceTerm (Y j).bundle}
      (hQ : (Y j).IsTerm [(1, D)] Q) {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (hb : (Y j).bundle.IsConnection b) :
      Q.function b = D.eval e (Y j).sign ((Y j).trivialization.connection b) := by
    simp [hQ.function_eq hb, eval]
  obtain ⟨-, hxR, x, rfl⟩ := hU.dense.inter_open_nonempty R hR hR0
  obtain ⟨hw0, hne, C, δ, hδ, hv, hb⟩ := ha.exists_velocity_obstruction_le hE (hr i) hψ hψ0
  obtain ⟨hα, -⟩ := ha.exists_orderSize_left_le hE
  obtain ⟨hβ, -⟩ := ha.exists_orderSize_right_le hE
  choose Γ hΓ hΓS hΓc using fun j => (hr j).exists_finite_isCritical
  have hsign : (Y i).sign * (Y i).sign = 1 := funext fun y => by
    rcases (Y i).isSign.eq_one_or y with h | h <;> simp [h]
  obtain ⟨D, hD, hDΓ⟩ := (Y i).trivialization.exists_integral_deriv_eval_ne_zero hU hR hR' hxR
    (Y i).isSign ha.isFlowLine hne hα hβ ha.tendsto_atBot ha.tendsto_atTop hδ hv (hirr i α hα)
    (fun b b' hb hb' hspan h => by
      obtain ⟨G, hG, -, hGl⟩ := exists_map hU hR hR' hxR (hS i) (hS i) hb hb' hspan
        (hsign.symm ▸ h)
      exact ⟨G, hG, hGl⟩) hw hb (fun t => (hd t).1) (fun t => (hd t).2) hw0
    (Γ := ⋃ j, (fun g => ((Y j).sign, (Y j).trivialization.connection g)) '' Γ j)
    (finite_iUnion fun j => (hΓ j).image _) (by
      simp only [mem_iUnion, mem_image]
      rintro _ ⟨j, g, hg, rfl⟩
      refine ⟨(Y j).isSign, (Y j).trivialization.isConnection_connection (hΓS j g hg).1,
        fun b hb hspan h => ?_⟩
      obtain ⟨-, -, h1, -⟩ := exists_map hU hR hR' hxR (hS i) (hS j) hb (hΓS j g hg).1 hspan h
      exact h1 (hΓS j g hg))
  refine ⟨D, fun j Q hQ => SliceTerm.isDirection_of_function_eq_zero (hΓ j) (hΓc j) hQ.isSmoothTerm
    fun γ hγ => ?_, fun Q hQ => ?_⟩
  · obtain ⟨ε, hε, h1⟩ := hDΓ _ (mem_iUnion.2 ⟨j, mem_image_of_mem _ hγ⟩)
    refine ⟨ε, hε, fun b hb hbγ => (heval j D hQ hb).trans
      (h1 _ ((Y j).trivialization.isConnection_connection hb) fun l y => ?_)⟩
    rw [QuaternionBundle.Trivialization.connection_sub]
    exact ((Y j).trivialization.norm_form_le l y).trans (hbγ y.1.1)
  · rw [ha.integral_inner_obstruction hE (hr i) hψ]
    refine ne_of_eq_of_ne (integral_congr_ae (.of_forall fun t =>
      congrArg (deriv · 0) (funext fun s => ?_))) hD
    exact heval i D hQ (((hac.isConnection t).line (hw.isConnection t)).isConnection s)

end FurtherProofs.Orbifold.TwinBundle
