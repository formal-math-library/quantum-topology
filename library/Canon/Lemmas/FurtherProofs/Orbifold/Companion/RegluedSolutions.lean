/-
Solutions on bundles over a four-orbifold which are changed in smaller and smaller holes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegluedConnections

/-!
# Solutions on bundles which are changed in small holes

The bundles of a sequence arise from one bundle over a four-orbifold with cylindrical ends: they are
changed in smaller and smaller holes.  Connections on these bundles which solve the equations of a
family up to later and later times are solutions on the given bundle: one off the holes, and one
near them.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_solutions_of_isReglued`
-/

open scoped Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {Z : Λ → (M → FormSpace) → Φ} {ι : Type*} {l : Filter ι} {T' : ι → MetricFrame I M 4}
  {F' : ∀ n, QuaternionBundle (T' n)} {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {C Q S S' : Set M}

/-- **Solutions on bundles which are changed in smaller and smaller holes** at the points of `S` are
solutions `A n` on the given bundle off the holes, and solutions `B n` near any finite set which
contains `S`. -/
theorem exists_solutions_of_isReglued (hPC : P.IsWithin C) (hC : IsClosed C) (hS' : S'.Finite)
    (hSS' : S ⊆ S') (hSC : Disjoint S C) (hQ : IsOpen Q) (hSQ : S ⊆ Q)
    (hF : ∀ n, (F' n).IsRelative F C) (hQF : ∀ B ∈ 𝓝ˢ S, ∀ᶠ n in l, (F' n).IsReglued F Q B)
    (ht : Tendsto t l atTop) (hz : ∀ n, (F' n).IsConnection (z n).2)
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x, W.time x < t n + r →
      (((hF n).carryFamily hC hPC).problem Z).equation (z n) x = 0) :
    ∃ (A B : ι → M → FormSpace) (w : ι → M → ℍ[ℝ]) (N : Set M), N ∈ 𝓝ˢ S' ∧
      (∀ n, F.IsConnection (A n)) ∧ (∀ n, F.IsConnection (B n)) ∧
      (∀ᶠ n in l, EqOn (z n).2 (A n) C) ∧
      (∀ r, ∀ᶠ n in l, ∀ x ∈ N, (F' n).HasSameCurvature F (z n).2 (B n) x ∧
        (W.time x < t n + r → (P.problem Z).equation ((z n).1, B n) x = 0)) ∧
      ∀ V ∈ 𝓝ˢ S, (∀ r, ∀ᶠ n in l, ∀ x ∉ V, (F' n).HasSameCurvature F (z n).2 (A n) x ∧
        (W.time x < t n + r → (P.problem Z).equation ((z n).1, A n) x = 0)) ∧
        ∀ᶠ n in l, ∀ x ∈ N \ V, (F.IsSmoothAt (w n) x ∧ ‖w n x‖ = 1) ∧
          B n x = F.gaugeTransform (w n) (A n) x := by
  obtain ⟨A, B, w, N, hN, hA, hB, hC', hBN, hV⟩ := exists_pair_of_isReglued ht hF hC hS' hSS' hSC
    hQ hSQ hQF hz
  have heq {n : ι} {B : M → FormSpace} (hB : F.IsConnection B) (hBC : EqOn (z n).2 B C) {x : M}
      (hx : (F' n).HasSameCurvature F (z n).2 B x)
      (hxC : x ∈ C → ∀ i j, (F' n).curvature (z n).2 i j x = F.curvature B i j x)
      (h0 : (((hF n).carryFamily hC hPC).problem Z).equation (z n) x = 0) :
      (P.problem Z).equation ((z n).1, B) x = 0 := by
    rw [← norm_eq_zero] at h0 ⊢
    refine Eq.trans (Eq.symm ?_) h0
    by_cases hC' : x ∈ C
    · exact (hF n).norm_equation_eq hC hPC (z n).1 (f := 1) isOpen_univ (subset_univ C)
        (fun y _ => ⟨isSmooth_one.isSmoothAt y, norm_one⟩) hB (hz n)
        (fun y hy => (hBC hy).trans (by rw [gaugeTransform_one])) (mem_univ x)
        (by rw [gaugeTransform_one]; exact hxC hC')
    · exact (hF n).norm_equation_eq_of_notMem hC hPC (z n).1 hC' (hB.1.isSmoothAt x)
        ((hz n).1.isSmoothAt x) hx
  have hCS : Cᶜ ∈ 𝓝ˢ S := hC.isOpen_compl.mem_nhdsSet.2 fun x hx => disjoint_left.1 hSC hx
  refine ⟨A, B, w, N, hN, hA, hB, hC'.mono fun n hn x hx => (hn x hx).1, fun r => ?_, fun V hVS =>
    ⟨fun r => ?_, (hV V hVS).mono fun n hn => hn.2⟩⟩
  · filter_upwards [hBN, hC', hV _ hCS, h0 r] with n h1 h2 h3 h4 x hx
    exact ⟨h1 x hx, fun hxt => heq (hB n)
      (fun y hy => (h2 y hy).1.trans (h2 y hy).2.eq_of_nhds.symm) (h1 x hx) (fun hxC i j =>
        (h3.1 x (not_not.2 hxC) i j).trans (curvature_congr (h2 x hxC).2.symm i j)) (h4 x hxt)⟩
  · filter_upwards [hC', hV V hVS, h0 r] with n h2 h3 h4 x hx
    have h5 : (F' n).HasSameCurvature F (z n).2 (A n) x := ⟨.refl ℝ ℍ[ℝ], h3.1 x hx⟩
    exact ⟨h5, fun hxt => heq (hA n) (fun y hy => (h2 y hy).1) h5 (fun _ => h3.1 x hx) (h4 x hxt)⟩

end FurtherProofs.Orbifold.QuaternionBundle
