/-
The open part of a closed orbifold which several slices with a collar cover.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.RingParts
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree

/-!
# Several slices with a collar

A closed three-orbifold consists of slices, and a collar of a closed two-orbifold lies in some of
them.  These slices are a closed three-orbifold of its own, with the same collar.

## Main result

* `FurtherProofs.Orbifold.Join.exists_collaredPart`
-/

open scoped Manifold Quaternion
open Function Set TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold.Join

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S Y : Type} [TopologicalSpace S] [Nonempty S] [OrbifoldSpace J S] [TopologicalSpace Y]
  [OrbifoldSpace (𝓡 3) Y] {TS : MetricFrame J S 2} {G : QuaternionBundle TS}
  {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {ι ι' : Type} [Finite ι'] {N : ι → 𝒮}
  {y : ∀ i, (datum (N i)).Slice → Y} {m : ∀ i, (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {w : OpenPartialHomeomorph (ℝ × S) Y} {f : ι' → ι}

/-- **Several slices with a collar** in the open part which the slices cover. -/
theorem exists_collaredPart (hf : Injective f) (hy : IsDivision N F y m) (hs : w.source = univ)
    (hw : G.cylinder.AgreesAlong F.toMetricBundle w) (hwy : ∀ p, ∃ i x, y (f i) x = w p) :
    ∃ (O : Opens Y) (b : OpenPartialHomeomorph (ℝ × O) (ℝ × Y))
      (z : ∀ i, (datum (N (f i))).Slice → O) (v : OpenPartialHomeomorph (ℝ × S) O),
      CompactSpace O ∧ v.source = univ ∧ G.cylinder.AgreesAlong (F.onPart O).toMetricBundle v ∧
      IsDivision (fun i => N (f i)) (F.onPart O) z (fun i => m (f i)) ∧
      (F.onPart O).cylinder.AgreesAlong F.cylinder.toMetricBundle b ∧ b.source = univ ∧
      (∀ i s x, b (s, z i x) = (s, y (f i) x)) ∧ (∀ p, b (tube v p) = tube w p) ∧
      b '' {q | ∀ p, tube v p = q → 1 < ‖toPlane p‖} =
        {q | (∃ i x, y (f i) x = q.2) ∧ ∀ p, tube w p = q → 1 < ‖toPlane p‖} := by
  let O : Opens Y := ⟨⋃ i, range (y (f i)), isOpen_iUnion fun i => hy.isOpen_range (f i)⟩
  let z (i) (x : (datum (N (f i))).Slice) : O := ⟨y (f i) x, mem_iUnion.2 ⟨i, x, rfl⟩⟩
  obtain ⟨i₀, x₀, -⟩ := hwy (0, Classical.arbitrary S)
  let j := O.openPartialHomeomorphSubtypeCoe ⟨z i₀ x₀⟩
  have hj := (F.isIdentification_onPart (O := O) (j := j) fun _ _ => rfl).agreesAlong
  have hjO : j.target = ⋃ i, range (y (f i)) := O.openPartialHomeomorphSubtypeCoe_target _
  have hwj (p) : w p ∈ j.target := hjO ▸ mem_iUnion.2 (hwy p)
  have hc (i) : Continuous (y i) := continuous_iff_continuousAt.2 fun x =>
    (hy.isCoveredAt i x).continuousAt
  let b := (OpenPartialHomeomorph.refl ℝ).prod j
  have hbs : b.source = univ := univ_prod_univ
  have hbt (p) : b (tube (w.trans j.symm) p) = tube w p := Prod.ext rfl (j.right_inv (hwj p.2))
  refine ⟨O, b, z, w.trans j.symm,
    isCompact_iff_compactSpace.1 (isCompact_iUnion fun i => isCompact_range (hc _)),
    eq_univ_of_forall fun p => ⟨hs.ge trivial, hwj p⟩, hw.trans hj.symm,
    ⟨fun i x => ?_, fun i => hy.map_mul (f i), fun ⟨i, x⟩ ⟨i', x'⟩ h => ?_, fun ⟨_, h⟩ => ?_⟩,
    hj.prod contDiffOn_id contDiffOn_id fun t _ => by simp, hbs, fun _ _ _ => rfl, hbt,
    Set.ext fun q => ⟨?_, ?_⟩⟩
  · have h1 := hj.symm.agreesAt (x := y (f i) x) (j.map_source (mem_univ (z i x)))
    exact (h1.comp_isCoveredAt (hy.isCoveredAt (f i) x)).congr
      (.of_forall fun x => (j.left_inv (mem_univ (z i x))).symm)
  · have h1 := @hy.bijective.1 ⟨f i, x⟩ ⟨f i', x'⟩ (congrArg Subtype.val h)
    obtain rfl := hf (congrArg Sigma.fst h1)
    rw [sigma_mk_injective h1]
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 h
    exact ⟨⟨i, x⟩, rfl⟩
  · rintro ⟨q, h, rfl⟩
    exact ⟨mem_iUnion.1 q.2.2, fun p hp => h p
      (b.injOn (hbs.ge (mem_univ _)) (hbs.ge (mem_univ q)) ((hbt p).trans hp))⟩
  · rintro ⟨⟨i, x, hx⟩, h⟩
    have h1 : b (q.1, z i x) = q := Prod.ext rfl hx
    exact ⟨_, fun p hp => h p ((hbt p).symm.trans ((congrArg b hp).trans h1)), h1⟩

end FurtherProofs.Orbifold.Join
