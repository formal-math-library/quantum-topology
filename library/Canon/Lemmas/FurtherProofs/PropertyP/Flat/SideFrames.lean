/-
Frames of flat connections from two sides.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TwistedFrame

/-!
# Frames from two sides

A flat connection is pulled back along two maps `φ` and `ψ`.  The domain of `φ` has two sides, each
with a frame.  The domain of `ψ` is pushed to a part in which the two maps agree.  Then there are
frames on both domains, and they agree in this part.

## Main results

* `FurtherProofs.PropertyP.exists_isTwistedFrame_of_sides`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {Y Z : Type*} [TopologicalSpace Y]
  [MulAction G Y] [TopologicalSpace Z] [MulAction G Z] [LocallyPathConnectedSpace Z]
  [ContinuousConstSMul G Z] {he : IsLocalFrameOn I E ∞ e univ} {φ : Y → M} {ψ : Z → M}
  {O : ℤˣ → Set Y} {κ : Z → Y} {C : Set Z} {S : ℤˣ → Set Z} {P : ℝ × Z → Z} {a : Fin 2 → G}

/-- **Frames from two sides.** -/
theorem exists_isTwistedFrame_of_sides (ht : IsTwist e q) (hA : IsConnection I q A)
    (hflat : ∀ i j x, curvature he A i j x = 0) (ha : IsUnitPair fun k => q (a k))
    (hφ : Continuous φ) (hψ : Continuous ψ) (hψg : ∀ (g : G) z, ψ (g • z) = g • ψ z)
    (hO : ∀ y, y ∈ O 1 ∪ O (-1)) (hOo : ∀ ε, IsOpen (O ε))
    (hOg : ∀ ε (g : G), ∀ y ∈ O ε, g • y ∈ O ε)
    (hu : ∀ ε, ∃ u, IsTwistedFrame I e q A φ (O ε) u)
    (hC : IsOpen C) (hκ : ContinuousOn κ C) (hCg : ∀ (g : G), ∀ z ∈ C, g • z ∈ C)
    (hκg : ∀ (g : G), ∀ z ∈ C, κ (g • z) = g • κ z)
    (hκφ : ∀ z ∈ C, φ (κ z) = ψ z) (hSC : ∀ ε, S ε ⊆ C) (hSO : ∀ ε, MapsTo κ (S ε) (O ε))
    (hS : ∀ ε, IsPreconnected (S ε)) (hSg : ∀ ε (g : G), ∀ z ∈ S ε, g • z ∈ S ε)
    (hP : Continuous P) (hP0 : ∀ z, P (0, z) = z) (hPg : ∀ s (g : G) z, P (s, g • z) = g • P (s, z))
    (hP1 : ∀ z, P (1, z) ∈ S 1)
    (hj : ∀ y ∈ O 1 ∩ O (-1), ∃ z ∈ S 1 ∩ S (-1), JoinedIn (O 1 ∩ O (-1)) y (κ z)) :
    ∃ u v, IsTwistedFrame I e q A φ univ u ∧ IsTwistedFrame I e q A ψ univ v ∧
      ∀ ε, ∀ z ∈ S ε, u (κ z) = v z := by
  classical
  choose u hu using hu
  have hre : ∀ i x, (A i x).re = 0 := fun i => (hA i).2.1
  have hκc {z : Z} (hz : z ∈ C) : ContinuousAt κ z := hκ.continuousAt (hC.mem_nhds hz)
  obtain ⟨v, hv⟩ : ∃ v, IsTwistedFrame I e q A ψ univ v := by
    have h1 : IsTwistedFrame I e q A (φ ∘ fun z => κ (P (1, z))) univ
        (u 1 ∘ fun z => κ (P (1, z))) :=
      (hu 1).comp (fun z _ => (hκc (hSC 1 (hP1 z))).comp (f := fun z => P (1, z))
        (hP.comp (by fun_prop)).continuousAt) (fun z _ => hSO 1 (hP1 z)) fun g z _ => by
          rw [hPg, hκg g _ (hSC 1 (hP1 z))]
    obtain ⟨v, hv⟩ := (h1.congr isOpen_univ (fun _ _ _ => trivial) (f' := fun z => ψ (P (1, z)))
      (fun z _ => (hκφ _ (hSC 1 (hP1 z))).symm) fun _ _ => rfl).exists_of_homotopy (he := he)
        (F := fun p => ψ (P p)) ht hA isOpen_univ (fun _ _ _ => trivial) (hψ.comp hP).continuousOn
        (fun s _ g y _ => by rw [hPg, hψg]) fun s _ y _ => .of_forall fun x i j => hflat i j x
    exact ⟨v, by simpa only [hP0] using hv⟩
  have h1 (ε : ℤˣ) : ∃ u, IsTwistedFrame I e q A φ (O ε) u ∧ ∀ z ∈ S ε, u (κ z) = v z := by
    have h2 : IsTwistedFrame I e q A ψ (S ε) (u ε ∘ κ) := by
      have h3 : IsOpen (C ∩ κ ⁻¹' O ε) := hκ.isOpen_inter_preimage hC (hOo ε)
      refine (((hu ε).comp (R := C ∩ κ ⁻¹' O ε) (fun z hz => hκc hz.1) (fun z hz => hz.2)
        fun g z hz => hκg g z hz.1).congr h3 (fun g z hz => ⟨hCg g z hz.1, ?_⟩)
          (fun z hz => (hκφ z hz.1).symm) fun _ _ => rfl).mono fun z hz => ⟨hSC ε hz, hSO ε hz⟩
      rw [mem_preimage, hκg g z hz.1]
      exact hOg ε g _ hz.2
    rcases (hv.mono (subset_univ (S ε))).eq_or_eq_neg he hre ha h2 hψ.continuousOn (hS ε)
      (hSg ε) with h3 | h3
    · exact ⟨u ε, hu ε, h3⟩
    · exact ⟨_, (hu ε).neg, fun z hz => by
        rw [← neg_neg (v z)]
        exact congrArg _ (h3 hz)⟩
  choose w hw hwv using h1
  have h2 : ∀ y ∈ O 1 ∩ O (-1), w 1 y = w (-1) y := by
    intro y hy
    obtain ⟨z, hz, γ, hγ⟩ := hj y hy
    have h3 := ((hw 1).mono inter_subset_left).mono (range_subset_iff.2 hγ) |>.mul_inv_eq he hre
      (((hw (-1)).mono inter_subset_right).mono (range_subset_iff.2 hγ)) hφ.continuousOn
        (isPreconnected_range γ.continuous) ⟨1, γ.target⟩ ⟨0, γ.source⟩
    rw [hwv 1 z hz.1, hwv (-1) z hz.2, mul_inv_cancel, mul_inv_eq_one] at h3
    exact h3.symm
  have h3 : ∀ ε, ∀ y ∈ O ε, (if y ∈ O 1 then w 1 y else w (-1) y) = w ε y := by
    intro ε y hy
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact if_pos hy
    · split_ifs with h
      · exact h2 y ⟨h, hy⟩
      · rfl
  refine ⟨fun y => if y ∈ O 1 then w 1 y else w (-1) y, v, ?_, hv, fun ε z hz =>
    (h3 ε _ (hSO ε hz)).trans (hwv ε z hz)⟩
  exact (((hw 1).congr (hOo 1) (hOg 1) (fun _ _ => rfl) (h3 1)).union
    ((hw (-1)).congr (hOo (-1)) (hOg (-1)) (fun _ _ => rfl) (h3 (-1)))).mono fun y _ => hO y

end FurtherProofs.PropertyP
