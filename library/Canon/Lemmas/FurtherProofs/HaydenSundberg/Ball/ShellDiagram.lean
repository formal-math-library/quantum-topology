/-
Diagrams of balls over cobordisms to the empty link.
-/
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.GlTwo.Reading.Shell
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.FramedShell
import Canon.Lemmas.Lasagna.Twist.Reduction.Framed
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.MirrorCobordism

/-!
# The diagram over a cobordism to the empty link

A cobordism from a link to the empty link, with a field that is nowhere tangent to it, is the
surface of a diagram with one ball, framed by the field.

## Main results

* `FurtherProofs.HaydenSundberg.exists_diagram_of_field`: the diagram.
* `FurtherProofs.HaydenSundberg.isShellOver_of_mirror`,
  `FurtherProofs.HaydenSundberg.isSkyImage_of_mirror`: the same diagram over the mirror image.
-/

open scoped Manifold ContDiff Topology
open Set Metric Lasagna Lasagna.GlTwo

noncomputable section

namespace FurtherProofs.HaydenSundberg

open LasagnaAlgebra (mirrorCobordism mem_mirrorCobordism mirrorMap_mirrorMap)

variable {n m : ℕ} {L : Knot.Link 𝓘(ℝ, R3) R3 n} {M : Knot.Link 𝓘(ℝ, R3) R3 m}

/-- Near and below the bottom the velocities of the link are tangent to a cobordism. -/
theorem deriv_mem_range_of_chart (S : Knot.LinkCobordism L M) {V : Set (ℝ × ℝ)}
    {χ : ℝ × ℝ → R3 × ℝ} (hχ : Knot.IsPositiveChart S.carrier S.coframe V χ) {q : ℝ × ℝ}
    (hq : q ∈ V) {i : Fin n} {t : ℝ} (h : χ q = (L i t, 0)) :
    (deriv (L i) t, (0 : ℝ)) ∈ LinearMap.range (fderiv ℝ χ q : ℝ × ℝ →ₗ[ℝ] R3 × ℝ) := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  have hL : HasDerivAt (L i) (deriv (L i) t) t :=
    ((L.contDiff i).differentiable (by simp) t).hasDerivAt
  have hΦ := (hL.hasFDerivAt.comp (t, (0 : ℝ))
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ))))).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ))))
  have hS : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), (L i p.1, p.2) ∈ S.carrier := by
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hε :
      ∀ᶠ u in 𝓝 ((t, (0 : ℝ)).2), u < ε)] with p hp
    exact ((hb _ hp).1 _).2 (L.mem_carrier.2 ⟨i, _, rfl⟩)
  have := hχ.fderiv_mem_range_of_eventually_mem hΦ.differentiableAt hS hq h.symm (1, 0)
  rw [hΦ.fderiv] at this
  simpa using this

/-- The velocity of a link of space, seen in the sphere. -/
theorem velocity_toSphere (L : Knot.Link 𝓘(ℝ, R3) R3 n) (i : Fin n) (t a : ℝ) :
    (⟨L.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩ :
      TangentBundle (𝓡 3) S3) = spaceVec (L i t) (a • deriv (L i) t) := by
  have h := mfderiv_comp t (Knot.contMDiff_stereoInv.mdifferentiable (by simp) (L i t))
    ((L.contMDiff i).mdifferentiable (by simp) t)
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.stereoInv ∘ L i) t (1 : ℝ) =
    mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L i t) (a • deriv (L i) t)
  rw [h, mfderiv_eq_fderiv, ← fderiv_apply_one_eq_deriv]
  exact (map_smul (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L i t)) a _).symm

/-- **The shell over a cobordism to the empty link** with a field that is nowhere tangent to it and
horizontal at the bottom. -/
theorem exists_diagram_of_field {M : Knot.Link 𝓘(ℝ, R3) R3 0} (S : Knot.LinkCobordism L M)
    {ν : R3 × ℝ → R3 × ℝ} (hν : ContDiff ℝ ∞ ν)
    (hνt : ∀ V χ, Knot.IsPositiveChart S.carrier S.coframe V χ → ∀ q ∈ V, χ q ∈ S.surface →
      ν (χ q) ∉ LinearMap.range (fderiv ℝ χ q : ℝ × ℝ →ₗ[ℝ] R3 × ℝ))
    (hν0 : ∀ x ∈ L.carrier, (ν (x, 0)).2 = 0) :
    ∃ (K : SphereLink) (D : Lasagna.Diagram (fun _ : Unit => K) SphereLink.empty),
      K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨L.toSphere i t,
        a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩} ∧ D.IsShellOver S := by
  have hbot : ∀ x ∈ L.carrier, (x, (0 : ℝ)) ∈ S.surface := fun x hx => by
    obtain ⟨ε, hε, hb⟩ := S.bottom'
    exact ⟨((hb 0 hε).1 x).2 hx, le_rfl, zero_le_one⟩
  have hV : IsFramingField L fun i t => (ν (L i t, 0)).1 := by
    refine ⟨fun i => ?_, fun i t => ?_, fun i t a h => ?_⟩
    · exact contDiff_fst.comp (hν.comp ((L.contDiff i).prodMk contDiff_const))
    · show (ν (L i (t + 2 * Real.pi), 0)).1 = _
      rw [L.periodic i t]
    · have hmem : L i t ∈ L.carrier := L.mem_carrier.2 ⟨i, t, rfl⟩
      obtain ⟨V, χ, hχ, q, hq, hqe⟩ := S.exists_chart' _ (hbot _ hmem).1
      refine hνt V χ hχ q hq (hqe ▸ hbot _ hmem) ?_
      have h1 := Submodule.smul_mem _ a (deriv_mem_range_of_chart S hχ hq hqe)
      rw [hqe]
      convert h1 using 1
      exact Prod.ext h.symm ((hν0 _ hmem).trans (by simp))
  obtain ⟨K, hK⟩ := exists_isFramedBy L hV
  have hKt : K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨L.toSphere i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩} := by
    rw [hK.tangents_eq]
    simp only [velocity_toSphere]
  obtain ⟨D, hD⟩ := exists_isShellOver_of_field S (K := K) (K' := SphereLink.empty) hKt
    (by
      ext v
      exact ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩)
    isOpen_univ (subset_univ _) hν.contDiffOn hνt
    (fun v hv => by
      rw [hK.framing_eq] at hv
      obtain ⟨i, t, rfl⟩ := hv
      have hmem : L i t ∈ L.carrier := L.mem_carrier.2 ⟨i, t, rfl⟩
      exact ⟨_, hmem, hν0 _ hmem, rfl⟩)
    fun v hv => hv.elim
  exact ⟨K, D, hKt, hD⟩

/-- A shell over the mirror of a cobordism is a shell over the cobordism, seen by `skyPoint`. -/
theorem isShellOver_of_mirror {L M : SpaceLink} {C : Knot.LinkCobordism L.2 M.2}
    {K T : SphereLink} {D : Lasagna.Diagram (fun _ : Unit => K) T}
    (hD : D.IsShellOver (mirrorCobordism C)) : IsShellOver D (1 / 2) C := by
  have e : ∀ (x : R3) (t : ℝ), ((1 - t) * (1 / 2) + t) •
      (skyPoint (Knot.mirrorMap x) : EuclideanSpace ℝ (Fin 4)) = radialPoint (x, t) := fun x t => by
    rw [radialPoint, skyPoint, mirrorMap_mirrorMap]
    congr 1
    ring
  refine ⟨by norm_num, by norm_num, hD.1, hD.2.trans ?_⟩
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact ⟨(Knot.mirrorMap x, t), ⟨hx, ht⟩, e x t⟩
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    refine ⟨(Knot.mirrorMap x, t), ⟨?_, ht⟩, ?_⟩
    · rw [mem_mirrorCobordism, mirrorMap_mirrorMap]
      exact hx
    · rw [← e, mirrorMap_mirrorMap]

/-- The link of a shell over the mirror of a cobordism runs along the link of the cobordism. -/
theorem isSkyImage_of_mirror {L : SpaceLink} {K : SphereLink}
    (hK : K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨L.2.mirror.toSphere i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.2.mirror.toSphere i) t (1 : ℝ)⟩}) : IsSkyImage K L := by
  intro i t
  have e : L.2.mirror.toSphere i = fun u => skyPoint (L.2 i u) := funext fun u => by
    rw [Knot.Link.toSphere_apply]
    rfl
  refine ⟨1, one_pos, ?_⟩
  rw [hK]
  refine ⟨i, t, 1, one_pos, ?_⟩
  rw [e]

end FurtherProofs.HaydenSundberg

end
