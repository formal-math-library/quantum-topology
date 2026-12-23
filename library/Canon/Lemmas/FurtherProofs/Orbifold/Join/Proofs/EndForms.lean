/-
The two-forms of slices in cylinders over slices with collars.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CollaredForms
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Polar
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross

/-!
# Two-forms in cylinders with tubes

## Main results

* `FurtherProofs.Orbifold.Join.IsCollared.isFormNear_add`: the slices at moved times.
* `FurtherProofs.Orbifold.Join.IsCollared.isFormNear_tube`: slices in the tubes.
* `FurtherProofs.Orbifold.Join.IsCollared.isFormNear_polar`: the slices round the tubes.
-/

open scoped Manifold Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S Y : Type} [TopologicalSpace S]
  [OrbifoldSpace J S] [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3}
  {TS : MetricFrame J S 2} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {ι : Type} {N : ι → FloerSlice}
  {SN : ∀ j, (N j).Symmetry} {y : ∀ j, (N j).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {α : ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ} (h : IsCollared G F u SN y m α)
include h

/-- The slices of `Y` at moved times. -/
theorem IsCollared.isFormNear_add (j : ι) (c : ℝ) (p : ℝ × (N j).Space) :
    (SN j).IsFormNear T.cylinder (fun q => (q.1 + c, y j q.2)) α p :=
  (h.isFormNear j (p.1 + c, p.2)).translate

/-- Slices in the products of `S` and the plane along the collars. -/
theorem IsCollared.isFormNear_tube {K : FloerSlice} {SK : K.Symmetry} {p : ℝ × K.Space}
    {f : ℝ × K.Space → ℝ × ℝ × S}
    (hf : SK.IsFormNear TS.cylinder.cylinder f (fun _ => areaForm) p) (hfp : ContinuousAt f p)
    (o : Bool) : SK.IsFormNear T.cylinder (fun q => tube (u o) (f q)) α p :=
  hf.comp hfp ⟨mem_univ _, h.isPair.source_eq o ▸ mem_univ _⟩
    (agreesAlong_tube (h.agreesAlong o)).isPositive (h.isPulledBackAt o _)

/-- **The slices round the tubes** at changed times. -/
theorem IsCollared.isFormNear_polar {η : Type} [Fintype η] [DecidableEq η] {K : η → FloerSlice}
    {SK : ∀ j, (K j).Symmetry} {k : ∀ j, (K j).Space → S × Circle}
    {n : ∀ j, (K j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hK : IsRingSymmetry G SK k n)
    (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S))) {j : η} {p : ℝ × (K j).Space} {τ : ℝ → ℝ}
    (hτ : ContinuousAt τ p.1) (o o' : Bool) :
    (SK j).IsFormNear T.cylinder (fun q => tube (u o) (polar o' (k j) (τ q.1, q.2))) α p :=
  h.isFormNear_tube (hK.isFormNear_of_eq hS (.of_forall fun _ => rfl))
    ((hK.isRing.isCoveredAt_polar o' j (τ p.1, p.2)).continuousAt.comp
      (f := fun q : ℝ × (K j).Space => (τ q.1, q.2))
      ((hτ.comp continuousAt_fst).prodMk continuousAt_snd)) o

end FurtherProofs.Orbifold.Join
