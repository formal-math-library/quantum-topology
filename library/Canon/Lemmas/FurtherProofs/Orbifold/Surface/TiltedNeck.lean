/-
Necks along graphs in pieces of cylinders.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.GraphTurn

/-!
# Tilted necks

A four-orbifold may contain a piece of the cylinder over a three-orbifold.  A neck in it may run
along the graph of a function.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsTiltedNeck F B c`: such necks.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTiltedNeck.agreesAlong`: the bundle along the neck.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTiltedNeck.exists_isCovered`: isomorphisms of the
  quaternions of functions and self-dual forms along a map which carries a neck to a neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (polarTurn polarTurn_eq_refl polarTurn_mul)
open InstantonKnot.Join OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} {K : Type*}
  [TopologicalSpace K] [OrbifoldSpace J K] {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4}
  {S : MetricFrame J K 3} {B : QuaternionBundle S} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'}

/-- The neck `c` runs along the graph of a function in a piece of the orbifold on which the metric
and the bundle `F` are those of the cylinder over a three-orbifold with the bundle `B`.  The
connections may differ. -/
structure QuaternionBundle.IsTiltedNeck (F : QuaternionBundle T) (B : QuaternionBundle S)
    (c : OpenPartialHomeomorph (ℝ × K) X) : Prop where
  source_eq : c.source = Ioo (-1) 1 ×ˢ univ
  exists_graph : ∃ (φ : OpenPartialHomeomorph (ℝ × K) X) (h : C(K, ℝ)) (ε : ℝ) (hε : 0 < ε),
    S.cylinder.IsIdentification T φ ∧ B.cylinder.AgreesAlong F.toMetricBundle φ ∧
      IsSmoothFunction J h ∧
        ∀ p ∈ c.source, graphLine h hε p ∈ φ.source ∧ c p = φ (graphLine h hε p)

namespace QuaternionBundle.IsTiltedNeck

variable {c : OpenPartialHomeomorph (ℝ × K) X} {c' : OpenPartialHomeomorph (ℝ × K) X'}

/-- The bundle along the neck. -/
theorem agreesAlong (h : F.IsTiltedNeck B c) : B.cylinder.AgreesAlong F.toMetricBundle c := by
  obtain ⟨φ, g, ε, hε, -, hφ, hg, hc⟩ := h.exists_graph
  exact ((B.toMetricBundle.agreesAlong_graphLine hg hε).trans hφ).of_eqOn
    (fun p hp => ⟨mem_univ _, (hc p hp).1⟩) fun p hp => (hc p hp).2

/-- **Maps which carry a neck to a neck** turn the quaternions of functions and self-dual forms, or
they do not, and a function of the time leads from one to the other. -/
theorem exists_isCovered [J.Boundaryless] [I'.Boundaryless] (hc : F.IsTiltedNeck B c)
    (hc' : F'.IsTiltedNeck B c') {j : OpenPartialHomeomorph X' X} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h01 : ∀ t, ψ t ∈ Icc (0 : ℝ) 1) {p : ℝ × K} (hp : p ∈ c'.source)
    (hj : ∀ᶠ q in 𝓝 p, j (c' q) = c q) :
    ∃ (i : OpenPartialHomeomorph X' X) (U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ x p q, U x (p * q) = U x p * U x q) ∧
      T'.selfDualAlgebra.IsCovered T.selfDualAlgebra.toMetricBundle i U ∧ c' p ∈ i.source ∧
      i =ᶠ[𝓝 (c' p)] j ∧ ∀ᶠ q in 𝓝 p, (ψ q.1 = 0 → U (c' q) = .refl ℝ ℍ[ℝ]) ∧
        (lift (c' q) ∈ (regular : Set (Cover I' X')) → ∀ e, OrbifoldSpace.IsLift j (c' q) e →
          U (c' q) = polarTurn ((1 - ψ q.1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
            ψ q.1 • T'.cover.derivMatrix T.cover e (lift (c' q)))) := by
  obtain ⟨φ, h, ε, hε, hφ, -, hh, hcφ⟩ := hc.exists_graph
  obtain ⟨φ', h', ε', hε', hφ', -, hh', hcφ'⟩ := hc'.exists_graph
  have hδ : 0 < ε / ε' := div_pos hε hε'
  let k : C(K, ℝ) := h - (ε / ε') • h'
  have hk : IsSmoothFunction J k := by
    have h1 : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun y : Cover J K => h (proj y) - (ε / ε') * h' (proj y)) :=
      ContMDiff.sub hh (contMDiff_const.mul hh')
    exact h1
  have hg (q : ℝ × K) : graphLine k hδ (graphLine h' hε' q) = graphLine h hε q := by
    refine Prod.ext ?_ rfl
    show h q.2 - (ε / ε') * h' q.2 + ε / ε' * (h' q.2 + ε' * q.1) = h q.2 + ε * q.1
    field_simp
    ring
  let χ (q : ℝ × K) : ℝ := ψ ((graphLine h' hε').symm q).1
  have hχ : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) χ := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Cover J K => ψ ((q.1 - h' (proj q.2)) / ε')) :=
      hψ.contMDiff.comp ((contMDiff_fst.sub (ContMDiff.comp hh' contMDiff_snd)).div₀ contMDiff_const
        fun _ => hε'.ne')
    exact h1
  let V (y : ℝ × K) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    polarTurn ((1 - χ y) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + χ y • graphMatrix S k hδ y)
  have h1 := hφ'.symm.selfDualAlgebra.isCovered.trans
    ((S.isCovered_graphLine hk hδ hχ fun y => h01 _).trans hφ.selfDualAlgebra.isCovered)
  have hs {q : ℝ × K} (hq : q ∈ c'.source) : q ∈ c.source := hc.source_eq ▸ hc'.source_eq ▸ hq
  have hsymm {q : ℝ × K} (hq : q ∈ c'.source) : φ'.symm (c' q) = graphLine h' hε' q := by
    rw [(hcφ' q hq).2, φ'.left_inv (hcφ' q hq).1]
  have hmem {q : ℝ × K} (hq : q ∈ c'.source) : c' q ∈ (φ'.symm.trans
      ((graphLine k hδ).toOpenPartialHomeomorph.trans φ)).source := by
    refine ⟨(hcφ' q hq).2 ▸ φ'.map_source (hcφ' q hq).1, mem_univ _, ?_⟩
    show graphLine k hδ (φ'.symm (c' q)) ∈ φ.source
    rw [hsymm hq, hg]
    exact (hcφ q (hs hq)).1
  have happly {q : ℝ × K} (hq : q ∈ c'.source) : φ'.symm.trans
      ((graphLine k hδ).toOpenPartialHomeomorph.trans φ) (c' q) = c q := by
    show φ (graphLine k hδ (φ'.symm (c' q))) = _
    rw [hsymm hq, hg, (hcφ q (hs hq)).2]
  refine ⟨_, fun x => V (φ'.symm x), fun x => polarTurn_mul _, h1, hmem hp, ?_, ?_⟩
  · rw [← c'.map_nhds_eq hp]
    refine Filter.eventually_map.2 ?_
    filter_upwards [hj, c'.open_source.mem_nhds hp] with q hq hq'
    exact (happly hq').trans hq.symm
  · filter_upwards [hj.eventually_nhds, c'.open_source.mem_nhds hp] with q hjq hq
    have hχq : χ (φ'.symm (c' q)) = ψ q.1 := by
      rw [hsymm hq]
      exact congrArg (fun q : ℝ × K => ψ q.1) ((graphLine h' hε').symm_apply_apply q)
    refine ⟨fun h0 => ?_, fun hr e he => ?_⟩
    · refine polarTurn_eq_refl ?_
      rw [hχq, h0, sub_zero, one_smul, zero_smul, add_zero]
      exact .one
    · show polarTurn _ = _
      rw [hχq, hsymm hq]
      refine congrArg (fun A => polarTurn ((1 - ψ q.1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        ψ q.1 • A)) ?_
      rw [(hcφ' q hq).2] at hr he ⊢
      refine (hφ'.derivMatrix_eq hφ (isLift_coverGraph hk hδ _) he (hcφ' q hq).1 ?_ ?_
        ((MetricFrame.IsPositive.lift_mem_regular_iff hφ'.isPositive (hcφ' q hq).1).1 hr)).symm
      · exact (congrArg (· ∈ φ.source) (hg q)).mpr (hcφ q (hs hq)).1
      · show ∀ᶠ y in 𝓝 (graphLine h' hε' q), j (φ' y) = φ (graphLine k hδ y)
        rw [← (graphLine h' hε').map_nhds_eq q]
        refine Filter.eventually_map.2 ?_
        filter_upwards [hjq, c'.open_source.mem_nhds hq] with z hz hz'
        rw [hg, ← (hcφ' z hz').2, hz, (hcφ z (hs hz')).2]

end QuaternionBundle.IsTiltedNeck

end FurtherProofs.Orbifold
