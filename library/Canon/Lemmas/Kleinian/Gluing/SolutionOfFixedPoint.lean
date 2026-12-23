/-
The gluing isometries from matching boundary values.
-/
import Canon.Lemmas.Kleinian.Gluing.FrontierRigidity

/-!
# The solution of the gluing problem from matching boundary values

Let the groups of gluing data be deformed into discrete groups by homeomorphisms `ψ i` of the
sphere which conjugate them, reversing elements included, outside the translates of the discs and
carry translates of discs as the deformed groups do, and let the pairing maps extend continuously
to the closed discs.  If on the boundary of each disc the extended map, read through
the deformations, is a Möbius transformation which carries the deformed disc onto the exterior of
its deformed partner, then these transformations are gluing isometries: an isometry that fixes the
boundary of a disc pointwise and preserves the disc is the identity, so they are inverse in pairs
and conjugate the stabilisers as the pairing maps do.

## Main results

* `Kleinian.Gluing.GluingData.IsValid.exists_solution_of_boundary`: the solution.
-/

noncomputable section

open Function Hyperbolic Set Topology
open Kleinian.Deformation
open scoped MatrixGroups ComplexConjugate OnePoint

namespace Kleinian.Gluing

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- **The solution from matching boundary values.**  Homeomorphisms conjugating the groups into
discrete groups outside the translates of the discs and carrying translates of discs as these
groups do, continuous extensions of the pairing maps to the closed discs, and for each disc
a Möbius transformation with the boundary values of the extended map which carries the deformed
disc onto the exterior of the deformed partner give a solution. -/
theorem IsValid.exists_solution_of_boundary (hv : 𝒢.IsValid)
    (ψ : I → OnePoint ℂ ≃ₜ OnePoint ℂ)
    (ρ : ∀ i, 𝒢.G i →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hconj : ∀ i (g : 𝒢.G i), ∀ x ∈ (𝒢.domain i)ᶜ,
      ψ i (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) = sphereMap (ρ i g) (ψ i x))
    (himage : ∀ j (g : 𝒢.G (𝒢.piece j)),
      sphereMap (ρ (𝒢.piece j) g) '' (ψ (𝒢.piece j) '' 𝒢.U j) =
        ψ (𝒢.piece j) '' (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' 𝒢.U j))
    (hdisc : ∀ i, DiscreteTopology ((ρ i).range.comap moebius))
    (horient : ∀ i (g : 𝒢.G i), ρ i g ∈ orientationPreserving ↔
      (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving)
    (E : J → OnePoint ℂ → OnePoint ℂ) (hE : ∀ j, ContinuousOn (E j) (closure (𝒢.U j)))
    (hEf : ∀ j, EqOn (E j) (𝒢.f j) (𝒢.U j))
    (hmatch : ∀ j, ∃ A : SL(2, ℂ),
      (∀ x ∈ frontier (𝒢.U j),
        moebiusAtInfinity A (ψ (𝒢.piece j) x) = ψ (𝒢.piece (𝒢.τ j)) (E j x)) ∧
      moebiusAtInfinity A '' (ψ (𝒢.piece j) '' 𝒢.U j) =
        (closure (ψ (𝒢.piece (𝒢.τ j)) '' 𝒢.U (𝒢.τ j)))ᶜ) :
    ∃ sol : 𝒢.Solution, sol.ψ = ψ := by
  choose A hA himg using hmatch
  -- the deformed disc and its exterior
  have hne : ∀ j, (ψ (𝒢.piece j) '' 𝒢.U j).Nonempty := fun j =>
    (hv.isJordanDisc j).isConnected.nonempty.image _
  have hopen : ∀ j, IsOpen (ψ (𝒢.piece j) '' 𝒢.U j) := fun j =>
    (ψ _).isOpenMap _ (hv.isJordanDisc j).isOpen
  have hext : ∀ j, (closure (ψ (𝒢.piece j) '' 𝒢.U j))ᶜ.Nonempty := fun j => by
    rw [← (ψ _).image_closure, ← Set.image_compl_eq (ψ _).bijective]
    exact (hv.isJordanDisc j).exterior_nonempty.image _
  have h3 : ∀ j, ∃ a b c, a ∈ frontier (ψ (𝒢.piece j) '' 𝒢.U j) ∧
      b ∈ frontier (ψ (𝒢.piece j) '' 𝒢.U j) ∧ c ∈ frontier (ψ (𝒢.piece j) '' 𝒢.U j) ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := fun j => by
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (hv.isJordanDisc j).exists_three_mem_frontier
    rw [← (ψ _).image_frontier]
    exact ⟨_, _, _, mem_image_of_mem _ ha, mem_image_of_mem _ hb, mem_image_of_mem _ hc,
      (ψ _).injective.ne hab, (ψ _).injective.ne hac, (ψ _).injective.ne hbc⟩
  -- the extended maps send closed discs to closed discs and boundaries to boundaries
  have hmaps : ∀ j, MapsTo (E j) (closure (𝒢.U j)) (closure (𝒢.U (𝒢.τ j))) := fun j x hx =>
    closure_mono (image_subset_iff.2 fun y hy => by
      rw [mem_preimage, hEf j hy]; exact hv.mapsTo j hy)
      ((hE j).image_closure (mem_image_of_mem _ hx))
  have hfr : ∀ j, ∀ x ∈ frontier (𝒢.U j), E j x ∈ frontier (𝒢.U (𝒢.τ j)) := fun j x hx => by
    have h : ψ (𝒢.piece (𝒢.τ j)) (E j x) ∈
        frontier (ψ (𝒢.piece (𝒢.τ j)) '' 𝒢.U (𝒢.τ j)) := by
      refine frontier_closure_subset ?_
      rw [← frontier_compl, ← himg j, ← hA j x hx]
      change moebiusHomeomorph (A j) _ ∈ frontier (moebiusHomeomorph (A j) '' _)
      rw [← (moebiusHomeomorph (A j)).image_frontier, ← (ψ _).image_frontier]
      exact mem_image_of_mem _ (mem_image_of_mem _ hx)
    rwa [← (ψ _).image_frontier, (ψ _).injective.mem_set_image] at h
  have hinv : ∀ j, ∀ x ∈ closure (𝒢.U j), E (𝒢.τ j) (E j x) = x := fun j =>
    EqOn.of_subset_closure (f := fun x => E (𝒢.τ j) (E j x)) (g := id)
      (fun x hx => by
        show E (𝒢.τ j) (E j x) = x
        rw [hEf j hx, hEf _ (hv.mapsTo j hx), hv.leftInv j x hx])
      ((hE _).comp (hE j) (hmaps j)) continuousOn_id subset_closure Subset.rfl
  -- paired transformations are inverse
  have hτ : ∀ j, moebius (A (𝒢.τ j)) = (moebius (A j))⁻¹ := fun j => by
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := h3 j
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul]
    have key : ∀ y ∈ frontier (ψ (𝒢.piece j) '' 𝒢.U j),
        moebiusAtInfinity (A (𝒢.τ j) * A j) y = y := by
      rw [← (ψ _).image_frontier]
      rintro _ ⟨x, hx, rfl⟩
      rw [moebiusAtInfinity_mul, hA j x hx, hA _ _ (hfr j x hx), hv.τ_τ,
        hinv j x (frontier_subset_closure hx)]
    exact moebius_eq_one_of_fixes_three hab hac hbc (key a ha) (key b hb) (key c hc)
  refine ⟨⟨ρ, ψ, fun j => moebius (A j), hconj, himage, hdisc, horient, hτ, fun j => ⟨A j, rfl⟩,
    fun j => ?_, fun j h h' hh hh' hcar => ?_⟩, rfl⟩
  · simpa only [funext (sphereMap_moebius (A j))] using himg j
  -- the conjugacy of the stabilisers
  have hU : sphereHomeomorph (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' 𝒢.U j = 𝒢.U j :=
    mem_setStabiliser.1 hh.2
  have hU' : sphereHomeomorph (h' : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' 𝒢.U (𝒢.τ j) =
      𝒢.U (𝒢.τ j) :=
    mem_setStabiliser.1 hh'.2
  have hclo : ∀ x ∈ closure (𝒢.U j), sphereMap (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) x ∈
      closure (𝒢.U j) := fun x hx => by
    rw [← hU, ← (sphereHomeomorph _).image_closure]
    exact mem_image_of_mem _ hx
  have hcomm : ∀ x ∈ closure (𝒢.U j), E j (sphereMap (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) =
      sphereMap (h' : UpperHalfSpace ≃ᵢ UpperHalfSpace) (E j x) := by
    refine EqOn.of_subset_closure (fun x hx => ?_)
      ((hE j).comp (continuous_sphereMap _).continuousOn hclo)
      ((continuous_sphereMap _).comp_continuousOn (hE j)) subset_closure Subset.rfl
    have hx' : sphereMap (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) x ∈ 𝒢.U j :=
      hU ▸ mem_image_of_mem _ hx
    show E j _ = sphereMap _ (E j x)
    rw [hEf j hx', hEf j hx, hcar x hx]
  set u := moebius (A j) * ρ (𝒢.piece j) h * (moebius (A j))⁻¹
  set v := ρ (𝒢.piece (𝒢.τ j)) h'
  set W := ψ (𝒢.piece (𝒢.τ j)) '' 𝒢.U (𝒢.τ j)
  have hV : sphereMap v '' (closure W)ᶜ = (closure W)ᶜ := by
    have e : sphereHomeomorph v '' W = W := by
      show sphereMap (ρ _ h') '' (ψ _ '' 𝒢.U (𝒢.τ j)) = ψ _ '' 𝒢.U (𝒢.τ j)
      rw [himage, mem_setStabiliser.1 hh'.2]
    change sphereHomeomorph v '' _ = _
    rw [Set.image_compl_eq (sphereHomeomorph v).bijective, (sphereHomeomorph v).image_closure, e]
  -- `v⁻¹ u` fixes the boundary of the deformed partner and its exterior
  have hW : sphereMap (moebius (A j)) '' (ψ (𝒢.piece j) '' 𝒢.U j) =
      (closure W)ᶜ := by
    simpa only [funext (sphereMap_moebius (A j))] using himg j
  suffices e : v⁻¹ * u = 1 from (inv_mul_eq_one.1 e).symm
  refine eq_one_of_fixes_frontier (V := (closure W)ᶜ) isClosed_closure.isOpen_compl (hext _)
    ?_ ?_ (fun y hy => ?_) ?_
  · obtain ⟨x, hx⟩ := hne (𝒢.τ j)
    refine ⟨x, fun hc => ?_⟩
    rw [closure_compl] at hc
    exact hc (interior_maximal subset_closure (hopen (𝒢.τ j)) hx)
  · obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := h3 j
    rw [← hW]
    rw [show frontier (sphereMap (moebius (A j)) '' (ψ (𝒢.piece j) '' 𝒢.U j)) =
      sphereHomeomorph (moebius (A j)) '' frontier (ψ (𝒢.piece j) '' 𝒢.U j) from
      ((sphereHomeomorph (moebius (A j))).image_frontier _).symm]
    exact ⟨_, _, _, mem_image_of_mem _ ha, mem_image_of_mem _ hb, mem_image_of_mem _ hc,
      (sphereHomeomorph _).injective.ne hab, (sphereHomeomorph _).injective.ne hac,
      (sphereHomeomorph _).injective.ne hbc⟩
  · rw [← hW] at hy
    change y ∈ frontier (sphereHomeomorph (moebius (A j)) '' _) at hy
    rw [← (sphereHomeomorph _).image_frontier, ← (ψ _).image_frontier] at hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    show sphereMap (v⁻¹ * u) (sphereMap (moebius (A j)) _) = sphereMap (moebius (A j)) _
    have hx' : sphereMap (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) x ∈ frontier (𝒢.U j) := by
      rw [← hU, ← (sphereHomeomorph _).image_frontier]
      exact mem_image_of_mem _ hx
    rw [sphereMap_mul, show sphereMap u (sphereMap (moebius (A j)) (ψ (𝒢.piece j) x)) =
      sphereMap (moebius (A j)) (sphereMap (ρ (𝒢.piece j) h) (ψ (𝒢.piece j) x)) by
        rw [← sphereMap_mul, ← sphereMap_mul]; simp [u],
      ← hconj _ h x (hv.frontier_subset j hx), sphereMap_moebius, hA j _ hx',
      hcomm x (frontier_subset_closure hx),
      hconj _ h' _ (hv.frontier_subset _ (hfr j x hx)), sphereMap_inv_apply, sphereMap_moebius,
      hA j x hx]
  · have hu : sphereMap u '' (closure W)ᶜ = (closure W)ᶜ := by
      conv_lhs => rw [← hW]
      have hd : sphereMap (ρ (𝒢.piece j) h) '' (ψ (𝒢.piece j) '' 𝒢.U j) =
          ψ (𝒢.piece j) '' 𝒢.U j := by
        rw [himage, mem_setStabiliser.1 hh.2]
      simp only [image_image, u, sphereMap_mul, sphereMap_inv_apply]
      rw [← image_image (sphereMap (moebius (A j))) (fun x => sphereMap (ρ _ h) (ψ _ x)),
        ← image_image (sphereMap (ρ _ h)) (ψ _), hd, hW]
    rw [show sphereMap (v⁻¹ * u) = sphereMap v⁻¹ ∘ sphereMap u from funext (sphereMap_mul _ _),
      image_comp, hu]
    conv_lhs => rw [← hV, image_image]
    simp only [sphereMap_inv_apply, image_id']

end GluingData

end Kleinian.Gluing
