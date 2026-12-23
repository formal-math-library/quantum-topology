/-
Two-forms along the ends of four-orbifolds over slices with collars.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Collared

/-!
# Two-forms along ends and necks

The two-form on the cylinder over a three-orbifold with collars gives the one-forms of its slices
along the ends of each four-orbifold which contains a part of the cylinder.  On products of the
plane and a two-orbifold `S` the area form of `S` does it along all coordinates of the punctured
plane.

## Main results

* `FurtherProofs.Orbifold.Join.isFormNear_areaForm`: maps which are the same in `S`.
* `FurtherProofs.Orbifold.Join.IsRingSymmetry.isFormNear_of_eq`: the punctured plane.
* `FurtherProofs.Orbifold.Join.IsCollared.isFormNear_comp`: parts of the cylinder.
-/

open scoped Manifold Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S]
  [OrbifoldSpace J S] {TS : MetricFrame J S 2}

/-- **The area form along maps** which are the same in the two-orbifold. -/
theorem isFormNear_areaForm (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S))) {N : FloerSlice}
    {SN : N.Symmetry} {f g : ℝ × N.Space → ℝ × ℝ × S} {p : ℝ × N.Space}
    (h : SN.IsFormNear TS.cylinder.cylinder f (fun _ => areaForm) p)
    {j₀ : OpenPartialHomeomorph (ℝ × N.Space) (ℝ × ℝ × S)} (hp : p ∈ j₀.source)
    (hj₀ : j₀ =ᶠ[𝓝 p] f) (hT : N.frame.cylinder.IsPositive TS.cylinder.cylinder j₀)
    (hfg : ∀ᶠ q in 𝓝 p, (g q).2.2 = (f q).2.2) :
    SN.IsFormNear TS.cylinder.cylinder g (fun _ => areaForm) p := by
  intro j hpj hj hjT
  have h1 : f p = j₀ p := hj₀.self_of_nhds.symm
  have h2 : j₀ p ∈ (j₀.symm.trans j).source :=
    ⟨j₀.map_source hp, (congrArg (· ∈ j.source) (j₀.left_inv hp)).mpr hpj⟩
  have h3 : ∀ᶠ q in 𝓝 p, j₀.symm (f q) = q := by
    filter_upwards [hj₀, j₀.open_source.mem_nhds hp] with q hq hq'
    rw [← hq]
    exact j₀.left_inv hq'
  refine ((h.comp (i := j₀.symm.trans j) ((j₀.continuousAt hp).congr hj₀) (h1 ▸ h2)
    (hT.symm.trans hjT) (isPulledBackAt_areaForm hS (hT.symm.trans hjT) (h1 ▸ h2) ?_)).congr
      (h3.mono fun q hq => congrArg j hq)) j hpj .rfl hjT
  have h4 := j₀.symm.continuousAt (j₀.map_source hp)
  rw [ContinuousAt, j₀.left_inv hp] at h4
  rw [h1]
  filter_upwards [h4.eventually (hj.and (hj₀.and hfg)), j₀.open_target.mem_nhds (j₀.map_source hp)]
    with q ⟨hq, hq', hq''⟩ hq1
  exact (congrArg (fun q => q.2.2) hq).trans (hq''.trans ((congrArg (fun q => q.2.2) hq').symm.trans
    (congrArg (fun q => q.2.2) (j₀.right_inv hq1))))

variable {G : QuaternionBundle TS}

/-- **The area form** gives the one-forms of the slices of the product with the circle, along all
coordinates of the punctured plane. -/
theorem IsRingSymmetry.isFormNear_of_eq {η : Type} [Fintype η] [DecidableEq η] {K : η → FloerSlice}
    {SK : ∀ j, (K j).Symmetry} {k : ∀ j, (K j).Space → S × Circle}
    {n : ∀ j, (K j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : IsRingSymmetry G SK k n)
    (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S))) {j : η} {f : ℝ × (K j).Space → ℝ × ℝ × S}
    {p : ℝ × (K j).Space} (hf : ∀ᶠ q in 𝓝 p, (f q).2.2 = (k j q.2).1) :
    (SK j).IsFormNear TS.cylinder.cylinder f (fun _ => areaForm) p :=
  have ⟨_, h1, h2, h3, _⟩ := h.isRing.isCoveredAt_ring j p
  isFormNear_areaForm hS (h.isFormNear j p) h1 h2 h3 hf

/-- **The two-form** on a four-orbifold which contains a part of the cylinder gives the one-forms of
the slices along this part. -/
theorem IsCollared.isFormNear_comp {Y : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
    {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T}
    {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {ι : Type} {N : ι → FloerSlice}
    {SN : ∀ j, (N j).Symmetry} {y : ∀ j, (N j).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {α : ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ} (h : IsCollared G F u SN y m α) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {Z : Type*} [TopologicalSpace Z]
    [OrbifoldSpace I Z] {T₀ : MetricFrame I Z 4} {i : OpenPartialHomeomorph (ℝ × Y) Z}
    (hi : T.cylinder.IsPositive T₀ i) {α₀ : Z → Matrix (Fin 4) (Fin 4) ℝ}
    (hα : ∀ p ∈ i.source, IsPulledBackAt T.cylinder T₀ i α₀ p (α p)) {j : ι}
    {p : ℝ × (N j).Space} {c : ℝ} (hp : (p.1 + c, y j p.2) ∈ i.source) :
    (SN j).IsFormNear T₀ (fun q => i (q.1 + c, y j q.2)) α₀ p :=
  ((h.isFormNear j (p.1 + c, p.2)).comp (continuousAt_id.prodMap
    (h.isDivision.isCoveredAt j p.2).continuousAt) hp hi (hα _ hp)).translate

end FurtherProofs.Orbifold.Join
