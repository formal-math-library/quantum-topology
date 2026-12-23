/-
The solution of a gluing problem from symmetric deformations.
-/
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Kleinian.Gluing.Deformed
import Canon.Lemmas.Kleinian.Gluing.DomainComplement
import Canon.Lemmas.Kleinian.Gluing.SolutionOfFixedPoint

/-!
# The solution from symmetric deformations

Let homeomorphisms `ψ i` of the sphere conjugate the orientation-preserving elements of the groups
of atoroidal gluing data into Möbius transformations everywhere and the orientation-reversing ones
outside the translates of the discs.  Then the deformed isometries are unique, so they form a
representation, and its image is discrete.  It carries translates of discs as `ψ` does: a translate
has a point of the rest of the sphere outside its closure, as otherwise the stabiliser of the disc
would preserve another translate, and a homeomorphism fixing a Jordan curve and a point outside a
disc bounded by it preserves the disc.  With matching boundary values this gives a solution.

## Main results

* `Kleinian.Gluing.GluingData.IsValid.exists_notMem_closure`: the point outside.
* `Kleinian.Gluing.GluingData.IsValid.exists_solution_of_symmetric`: the solution.
-/

noncomputable section

open Function Hyperbolic Set Topology
open Kleinian.Deformation
open scoped MatrixGroups ComplexConjugate OnePoint

namespace Kleinian.Gluing

/-- The exterior of a Jordan disc is connected. -/
theorem IsJordanDisc.isPreconnected_exterior {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) :
    IsPreconnected (closure U)ᶜ := by
  obtain ⟨e, rfl⟩ := hU
  have h : (closure ((↑) '' {z : ℂ | 0 < z.im}) : Set (OnePoint ℂ))ᶜ =
      (↑) '' {z : ℂ | z.im < 0} := by
    rw [Uniformisation.closure_coe_upper]
    ext x
    induction x using OnePoint.rec with
    | infty => simp [Uniformisation.infty_mem_closedUpper]
    | coe z => simp
  rw [← e.image_closure, ← e.image_compl, h]
  exact ((convex_halfSpace_im_lt 0).isPreconnected.image _
    OnePoint.continuous_coe.continuousOn).image _ e.continuous.continuousOn

/-- A homeomorphism which fixes the frontier of a Jordan disc and a point outside its closure
preserves the disc. -/
theorem IsJordanDisc.image_eq_of_fixes {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (F : OnePoint ℂ ≃ₜ OnePoint ℂ) (hfix : ∀ x ∈ frontier U, F x = x) {p : OnePoint ℂ}
    (hp : p ∉ closure U) (hFp : F p = p) : F '' U = U := by
  set V := (closure U)ᶜ
  have side : ∀ G : OnePoint ℂ ≃ₜ OnePoint ℂ, (∀ x ∈ frontier U, G x = x) → G p = p →
      G '' V ⊆ V := fun G hG hGp => by
    have hcov : G '' V ⊆ U ∪ V := by
      rintro _ ⟨x, hx, rfl⟩
      refine or_iff_not_imp_left.2 fun hxU hxc => ?_
      have hGx : G x ∈ frontier U := by
        rw [hU.isOpen.frontier_eq]
        exact ⟨hxc, hxU⟩
      have hfx : G (G x) = G x := hG _ hGx
      rw [G.injective hfx] at hGx
      exact hx (frontier_subset_closure hGx)
    exact (hU.isPreconnected_exterior.image _
      G.continuous.continuousOn).subset_right_of_subset_union hU.isOpen
      isClosed_closure.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)) hcov
      ⟨p, ⟨p, hp, hGp⟩, hp⟩
  have hsymm : ∀ x, F x = x → F.symm x = x := fun x hx => F.injective (by simp [hx])
  have hV : F '' V = V := Subset.antisymm (side F hfix hFp) fun x hx =>
    ⟨F.symm x, side F.symm (fun y hy => hsymm y (hfix y hy)) (hsymm p hFp) (mem_image_of_mem _ hx),
      F.apply_symm_apply x⟩
  rw [F.image_compl, F.image_closure, compl_inj_iff] at hV
  have h := congrArg interior hV
  rw [hU.interior_closure.1] at h
  exact (show F '' U = interior (closure (F '' U)) by
    rw [← F.image_closure, ← F.image_interior, hU.interior_closure.1]).trans h

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- An element of a group maps the rest of the sphere into itself. -/
theorem sphereMap_mem_compl_domain {i : I} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ 𝒢.G i) {x : OnePoint ℂ} (hx : x ∈ (𝒢.domain i)ᶜ) :
    sphereMap g x ∈ (𝒢.domain i)ᶜ := fun h => hx <| by
  simpa [sphereMap_inv_apply] using 𝒢.sphereMap_mem_domain (inv_mem hg) h

/-- The boundary of a translate of a disc lies in the rest of the sphere. -/
theorem IsValid.frontier_translate_subset (hv : 𝒢.IsValid) (j : J)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ 𝒢.G (𝒢.piece j)) :
    frontier (sphereMap g '' 𝒢.U j) ⊆ (𝒢.domain (𝒢.piece j))ᶜ := by
  rw [show sphereMap g '' 𝒢.U j = sphereHomeomorph g '' 𝒢.U j from rfl,
    ← (sphereHomeomorph g).image_frontier]
  rintro _ ⟨x, hx, rfl⟩
  exact sphereMap_mem_compl_domain hg (hv.frontier_subset j hx)

/-- **A point outside.**  The rest of the sphere is not only the boundary of one disc. -/
theorem IsValid.exists_notMem_closure (hv : 𝒢.IsValid) (hat : 𝒢.IsAtoroidal) (j : J) :
    ∃ x ∈ (𝒢.domain (𝒢.piece j))ᶜ, x ∉ closure (𝒢.U j) := by
  by_contra hcon
  push Not at hcon
  set V := (closure (𝒢.U j))ᶜ with hVdef
  have hU := hv.isJordanDisc j
  have hVdom : V ⊆ 𝒢.domain (𝒢.piece j) := fun x hx => by
    by_contra h
    exact hx (hcon x h)
  obtain ⟨x, hx⟩ := hU.exterior_nonempty
  have hxd := hVdom hx
  simp only [domain, mem_iUnion] at hxd
  obtain ⟨k, hk, g, hg, hxg⟩ := hxd
  set W := sphereMap g '' 𝒢.U k
  have hW : IsJordanDisc W := (hv.isJordanDisc k).sphereMap_image g
  have hWdom : W ⊆ 𝒢.domain (𝒢.piece j) := fun y hy => by
    simp only [domain, mem_iUnion]
    exact ⟨k, hk, g, hg, hy⟩
  have hWfr : frontier W ⊆ (𝒢.domain (𝒢.piece j))ᶜ := by
    have h := hv.frontier_translate_subset k (hk ▸ hg)
    rwa [hk] at h
  have hVW : V ⊆ W := by
    refine hU.isPreconnected_exterior.subset_left_of_subset_union hW.isOpen
      isClosed_closure.isOpen_compl (disjoint_left.2 fun y hy hy' => hy' (subset_closure hy))
      (fun y hy => or_iff_not_imp_left.2 fun hyW hyc => ?_) ⟨x, hx, hxg⟩
    exact hWfr (by rw [hW.isOpen.frontier_eq]; exact ⟨hyc, hyW⟩) (hVdom hy)
  have hWV : W ⊆ V := by
    refine hW.isConnected.isPreconnected.subset_right_of_subset_union hU.isOpen
      isClosed_closure.isOpen_compl (disjoint_left.2 fun y hy hy' => hy' (subset_closure hy))
      (fun y hy => or_iff_not_imp_left.2 fun hyU hyc => ?_) ⟨x, hxg, hx⟩
    exact hv.frontier_subset j (by rw [hU.isOpen.frontier_eq]; exact ⟨hyc, hyU⟩) (hWdom hy)
  have hWeq : W = V := Subset.antisymm hWV hVW
  have hne : W ≠ 𝒢.U j := fun e => hx (subset_closure (e ▸ hxg))
  have hle : 𝒢.stab j ≤ setStabiliser W := fun a ha => by
    rw [mem_setStabiliser, hWeq, hVdef,
      show sphereMap a '' (closure (𝒢.U j))ᶜ = sphereHomeomorph a '' (closure (𝒢.U j))ᶜ from rfl,
      Homeomorph.image_compl, Homeomorph.image_closure,
      show sphereHomeomorph a '' 𝒢.U j = 𝒢.U j from mem_setStabiliser.1 ha.2]
  have h := hat.relIndex_eq_zero j k hk g hg hne
  rw [Subgroup.relIndex_eq_one.2 hle] at h
  exact one_ne_zero h

/-- Three points of the rest of the sphere. -/
theorem IsValid.exists_three_mem_compl_domain (hv : 𝒢.IsValid) (i : I) :
    ∃ a b c, a ∈ (𝒢.domain i)ᶜ ∧ b ∈ (𝒢.domain i)ᶜ ∧ c ∈ (𝒢.domain i)ᶜ ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  by_cases hd : ∃ j, 𝒢.piece j = i
  · obtain ⟨j, rfl⟩ := hd
    obtain ⟨a, b, c, ha, hb, hc, h⟩ := (hv.isJordanDisc j).exists_three_mem_frontier
    exact ⟨a, b, c, hv.frontier_subset j ha, hv.frontier_subset j hb, hv.frontier_subset j hc, h⟩
  · have hall : ∀ x, x ∈ (𝒢.domain i)ᶜ := fun x => by
      simp only [domain, mem_compl_iff, mem_iUnion]
      rintro ⟨j, hj, -⟩
      exact hd ⟨j, hj⟩
    exact ⟨((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞, hall _, hall _, hall _,
      by simp, OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩

/-- Isometries of one parity that agree on three points at infinity are equal. -/
theorem eq_of_eqOn_three {h h' : UpperHalfSpace ≃ᵢ UpperHalfSpace} {a b c : OnePoint ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpar : h ∈ orientationPreserving ↔ h' ∈ orientationPreserving)
    (ha : sphereMap h a = sphereMap h' a) (hb : sphereMap h b = sphereMap h' b)
    (hc : sphereMap h c = sphereMap h' c) : h = h' := by
  obtain ⟨A, hA⟩ : h'⁻¹ * h ∈ orientationPreserving :=
    mul_mem_orientationPreserving_iff.2 (by rw [inv_mem_iff]; exact hpar.symm)
  have key : ∀ x, sphereMap h x = sphereMap h' x → moebiusAtInfinity A x = x := fun x hx => by
    rw [← sphereMap_moebius, hA, sphereMap_mul, hx, sphereMap_inv_apply]
  have h1 := moebius_eq_one_of_fixes_three hab hac hbc (key a ha) (key b hb) (key c hc)
  rw [hA, inv_mul_eq_one] at h1
  exact h1.symm

/-- **The solution from symmetric deformations.**  Homeomorphisms conjugating the
orientation-preserving elements into Möbius transformations, and the others outside the translates
of the discs into orientation-reversing ones, with extensions of the pairing maps to the closed
discs and Möbius transformations matching their boundary values, give a solution. -/
theorem IsValid.exists_solution_of_symmetric (hv : 𝒢.IsValid) (hat : 𝒢.IsAtoroidal)
    (ψ : I → OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hpos : ∀ i, ∀ g ∈ 𝒢.G i, g ∈ orientationPreserving →
      ∃ A : SL(2, ℂ), ∀ x, ψ i (sphereMap g x) = moebiusAtInfinity A (ψ i x))
    (hrev : ∀ i, ∀ g ∈ 𝒢.G i, g ∉ orientationPreserving →
      ∃ A : SL(2, ℂ), ∀ x ∈ (𝒢.domain i)ᶜ,
        ψ i (sphereMap g x) = moebiusAtInfinity A ((ψ i x).map conj))
    (E : J → OnePoint ℂ → OnePoint ℂ) (hE : ∀ j, ContinuousOn (E j) (closure (𝒢.U j)))
    (hEf : ∀ j, EqOn (E j) (𝒢.f j) (𝒢.U j))
    (hmatch : ∀ j, ∃ A : SL(2, ℂ),
      (∀ x ∈ frontier (𝒢.U j),
        moebiusAtInfinity A (ψ (𝒢.piece j) x) = ψ (𝒢.piece (𝒢.τ j)) (E j x)) ∧
      moebiusAtInfinity A '' (ψ (𝒢.piece j) '' 𝒢.U j) =
        (closure (ψ (𝒢.piece (𝒢.τ j)) '' 𝒢.U (𝒢.τ j)))ᶜ) :
    ∃ sol : 𝒢.Solution, sol.ψ = ψ := by
  classical
  have hex : ∀ i (g : 𝒢.G i), ∃ h : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (h ∈ orientationPreserving ↔ (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving)
      ∧ (∀ x ∈ (𝒢.domain i)ᶜ,
          ψ i (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) = sphereMap h (ψ i x))
      ∧ ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving → ∀ x,
          ψ i (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) = sphereMap h (ψ i x)) := by
    intro i g
    by_cases hg : (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving
    · obtain ⟨A, hA⟩ := hpos i g g.2 hg
      exact ⟨moebius A, iff_of_true ⟨A, rfl⟩ hg, fun x _ => by rw [sphereMap_moebius, hA],
        fun _ x => by rw [sphereMap_moebius, hA]⟩
    · obtain ⟨A, hA⟩ := hrev i g g.2 hg
      refine ⟨moebius A * reflection, iff_of_false (fun h => reflection_notMem_orientationPreserving
        ((Subgroup.mul_mem_cancel_left orientationPreserving ⟨A, rfl⟩).1 h)) hg,
        fun x hx => ?_, fun h => absurd h hg⟩
      rw [sphereMap_mul, sphereMap_moebius, sphereMap_reflection, hA x hx]
  choose ρ hρo hρ hρall using hex
  choose a b c ha hb hc hab hac hbc using hv.exists_three_mem_compl_domain
  have hmul : ∀ i (g g' : 𝒢.G i), ρ i (g * g') = ρ i g * ρ i g' := fun i g g' => by
    have key : ∀ x ∈ (𝒢.domain i)ᶜ,
        sphereMap (ρ i (g * g')) (ψ i x) = sphereMap (ρ i g * ρ i g') (ψ i x) := fun x hx => by
      rw [← hρ i _ x hx, Subgroup.coe_mul, sphereMap_mul,
        hρ i g _ (sphereMap_mem_compl_domain g'.2 hx), hρ i g' x hx, sphereMap_mul]
    exact eq_of_eqOn_three ((ψ i).injective.ne (hab i)) ((ψ i).injective.ne (hac i))
      ((ψ i).injective.ne (hbc i))
      (by simp only [hρo, mul_mem_orientationPreserving_iff, Subgroup.coe_mul])
      (key _ (ha i)) (key _ (hb i)) (key _ (hc i))
  let φ : ∀ i, 𝒢.G i →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) := fun i => MonoidHom.mk' (ρ i) (hmul i)
  have hdisc : ∀ i, DiscreteTopology ((φ i).range.comap moebius) := fun i => by
    set P := 𝒢.G i ⊓ orientationPreserving
    set φP := (φ i).comp (Subgroup.inclusion (inf_le_left : P ≤ 𝒢.G i))
    have hP : DiscreteTopology (P.comap moebius) := by
      rw [show P.comap moebius = (𝒢.G i).comap moebius from Subgroup.ext fun A =>
        ⟨fun h => h.1, fun h => ⟨h, A, rfl⟩⟩]
      exact hv.discrete i
    have hd := discreteTopology_range_comap_moebius (ψ i) φP
      (fun g x => hρall i ⟨g, g.2.1⟩ g.2.2 x) (fun g _ => g.2.2) hP
    rwa [show (φ i).range.comap moebius = φP.range.comap moebius from Subgroup.ext fun A => by
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨⟨g, g.2, (hρo i g).1 ⟨A, hg.symm⟩⟩, hg⟩
      · rintro ⟨g, hg⟩
        exact ⟨_, hg⟩]
  refine hv.exists_solution_of_boundary ψ φ hρ (fun j g => ?_) hdisc hρo E hE hEf hmatch
  obtain ⟨p, hp, hpU⟩ := hv.exists_notMem_closure hat j
  set γ := sphereHomeomorph (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) with hγ
  set η := sphereHomeomorph (ρ (𝒢.piece j) g) with hη
  set F := (ψ (𝒢.piece j)).trans (η.trans ((ψ (𝒢.piece j)).symm.trans γ.symm)) with hF
  have hfix : ∀ x ∈ (𝒢.domain (𝒢.piece j))ᶜ, F x = x := fun x hx => by
    simp only [hF, Homeomorph.trans_apply]
    rw [show η (ψ (𝒢.piece j) x) = ψ (𝒢.piece j) (γ x) from (hρ _ g x hx).symm,
      Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  have h := (hv.isJordanDisc j).image_eq_of_fixes F (fun x hx => hfix x (hv.frontier_subset j hx))
    hpU (hfix p hp)
  show η '' (ψ _ '' 𝒢.U j) = ψ _ '' (γ '' 𝒢.U j)
  conv_rhs => rw [← h]
  simp only [image_image, hF, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

end GluingData

end Kleinian.Gluing
