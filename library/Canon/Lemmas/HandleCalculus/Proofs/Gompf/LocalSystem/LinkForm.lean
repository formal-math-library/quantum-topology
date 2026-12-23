/-
The linking form of a cycle of triangles in a triangulated four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.CompactDuality
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.SimplicialCycle

/-!
# The linking form of a cycle of triangles

In a triangulated closed manifold of dimension four let the cap products of a late subdivision of
the fundamental chain modulo two with the cochains dual to the triangles be given.  By duality at
the body of a cycle `z` of triangles there is a form on the chains of degree two which vanishes on
boundaries and off the body, and whose values on the cap products are the coefficients of `z`.

## Main definitions

* `HandleCalculus.Gompf.cycleBody`: the union of the triangles of a cycle.

## Main results

* `HandleCalculus.Gompf.eventually_cap_mem`, `HandleCalculus.Gompf.eventually_boundary_cap_mem`:
  where late cap products and their boundaries lie.
* `HandleCalculus.Gompf.eventually_exists_isLinkForm`: the form.
-/

open SpineCalculus.Singular Finsupp Set Filter Topology
open EulerVect (carrier)
open Canon (SingularSimplex TwistedChains EdgeTwist chainBoundary twistedWithin twistedSmall)
open Canon.EdgeTwist (subdivisions)

noncomputable section

namespace HandleCalculus.Gompf

/-- A linear form on a space which vanishes where the image of a point lies in a subspace extends to
the target. -/
theorem exists_dual_comp {K V C : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup C]
    [Module K C] (S : Submodule K C) (D : V →ₗ[K] C) (f : V →ₗ[K] K) (h : ∀ v, D v ∈ S → f v = 0) :
    ∃ u : C →ₗ[K] K, (∀ x ∈ S, u x = 0) ∧ ∀ v, u (D v) = f v := by
  have hf : f ∈ (LinearMap.ker (S.mkQ ∘ₗ D)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    exact fun v hv => h v ((Submodule.Quotient.mk_eq_zero S).1 hv)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hf
  obtain ⟨u, rfl⟩ := hf
  refine ⟨u ∘ₗ S.mkQ, fun x hx => ?_, fun v => rfl⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hx, map_zero]

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- The union of the triangles at which a chain does not vanish. -/
def cycleBody (z : T.Simplex 2 → ZMod 2) : Set X :=
  {x | ∃ s, z s ≠ 0 ∧ carrier T x ⊆ s.1}

/-- The body of a chain is closed. -/
theorem isClosed_cycleBody (z : T.Simplex 2 → ZMod 2) : IsClosed (cycleBody z) :=
  EulerVect.isClosed_setOf_carrier_mem (P := {t | ∃ s : T.Simplex 2, z s ≠ 0 ∧ t ⊆ s.1})
    fun _ ⟨s, hs, ht⟩ _ h _ => ⟨s, hs, h.trans ht⟩

/-- The carriers of the points of the body have at most three vertices. -/
theorem card_carrier_le {z : T.Simplex 2 → ZMod 2} {x : X} (hx : x ∈ cycleBody z) :
    (carrier T x).card ≤ 3 := by
  obtain ⟨s, -, hs⟩ := hx
  exact (Finset.card_le_card hs).trans s.2.2.le

/-- A triangle whose vertices are in the carrier of a point of the body is that carrier. -/
theorem carrier_eq_of_subset {z : T.Simplex 2 → ZMod 2} {x : X} (hx : x ∈ cycleBody z)
    {s : T.Simplex 2} (hs : s.1 ⊆ carrier T x) : carrier T x = s.1 ∧ z s ≠ 0 := by
  obtain ⟨s', hs', hxs'⟩ := hx
  have h : s.1 = s'.1 := Finset.eq_of_subset_of_card_le (hs.trans hxs') (by rw [s.2.2, s'.2.2])
  exact ⟨(hxs'.trans h.ge).antisymm hs, by rwa [Subtype.ext h]⟩

/-- The singular chain of a chain of triangles lies in its body. -/
theorem ofSimplices_mem_twistedWithin (z : T.Simplex 2 →₀ ZMod 2) :
    ofSimplices T (ZMod 2) (ZMod 2) 2 z ∈ twistedWithin (ZMod 2) (cycleBody z) 2 := by
  classical
  intro σ hσ
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (mapDomain_support hσ)
  rintro _ ⟨t, rfl⟩
  exact ⟨s, Finsupp.mem_support_iff.1 hs,
    EulerVect.mem_simplex_iff_carrier_subset.1 (toSingular_mem_carrier T s t)⟩

/-- The cap product of a late subdivision of a chain with a cochain lies where the cochain is not
locally zero, apart from a chain that misses a given set. -/
theorem eventually_cap_mem {n k m : ℕ} (h : k + m = n + 1) {φ : SingularSimplex X k → ZMod 2}
    {P O : Set X} (hP : IsClosed P) (hO : IsOpen O) (hφ : ∀ x ∈ P, x ∉ O → ∃ U ∈ 𝓝 x,
      ∀ σ : SingularSimplex X k, range σ ⊆ U → φ σ = 0) (μ : TwistedChains X (ZMod 2) (n + 1)) :
    ∀ᶠ r in atTop, (EdgeTwist.trivial X (ZMod 2)).cap h φ (subdivisions μ r) ∈
      twistedWithin (ZMod 2) O m ⊔ twistedWithin (ZMod 2) Pᶜ m := by
  filter_upwards [EdgeTwist.eventually_subdivisions_small (μ := μ)
    (U := fun U : {U : Set X // IsOpen U ∧ (U ⊆ O ∨ U ⊆ Pᶜ ∨
      ∀ σ : SingularSimplex X k, range σ ⊆ U → φ σ = 0)} => U.1) (fun U => U.2.1) fun x => by
      by_cases hx : x ∈ P
      · by_cases hxO : x ∈ O
        · exact ⟨⟨O, hO, .inl subset_rfl⟩, hxO⟩
        · obtain ⟨U, hU, hU'⟩ := hφ x hx hxO
          exact ⟨⟨interior U, isOpen_interior, .inr (.inr fun σ hσ =>
            hU' σ (hσ.trans interior_subset))⟩, mem_interior_iff_mem_nhds.2 hU⟩
      · exact ⟨⟨Pᶜ, hP.isOpen_compl, .inr (.inl subset_rfl)⟩, hx⟩] with r hr
  rw [← sum_single (subdivisions μ r), Finsupp.sum, map_sum]
  refine sum_mem fun σ hσ => ?_
  obtain ⟨⟨U, _, hU⟩, hσU⟩ := hr.1 hσ
  rcases hU with hU | hU | hU
  · exact Submodule.mem_sup_left (EdgeTwist.cap_mem_within _ _ _
      (single_mem_supported _ _ (hσU.trans hU)))
  · exact Submodule.mem_sup_right (EdgeTwist.cap_mem_within _ _ _
      (single_mem_supported _ _ (hσU.trans hU)))
  · rw [EdgeTwist.cap_eq_zero _ _ hU (single_mem_supported _ _ hσU)]
    exact zero_mem _

/-- The boundary of the cap product of a late subdivision of a cycle with a cochain misses a closed
set near which the cochain is a cocycle. -/
theorem eventually_boundary_cap_mem {k m : ℕ} {φ : SingularSimplex X k → ZMod 2}
    {P : Set X} (hP : IsClosed P) (hφ : ∀ x ∈ P, ∃ U ∈ 𝓝 x, ∀ σ : SingularSimplex X (k + 1),
      range σ ⊆ U → (EdgeTwist.trivial X (ZMod 2)).coboundary k φ σ = 0)
    {μ : TwistedChains X (ZMod 2) (k + m + 1)}
    (hμ : (EdgeTwist.trivial X (ZMod 2)).boundary (k + m) μ ∈ twistedWithin (ZMod 2) ∅ (k + m)) :
    ∀ᶠ r in atTop, chainBoundary X (ZMod 2) m ((EdgeTwist.trivial X (ZMod 2)).cap
      (show k + (m + 1) = k + m + 1 by omega) φ (subdivisions μ r)) ∈
        twistedWithin (ZMod 2) Pᶜ m := by
  filter_upwards [eventually_cap_mem (show k + 1 + m = k + m + 1 by omega) hP isOpen_empty
    (fun x hx _ => hφ x hx) μ] with r hr
  rw [chainBoundary, EdgeTwist.boundary_cap, EdgeTwist.trivial_inv]
  have h0 := EdgeTwist.boundary_subdivisions_mem hμ r
  rw [Canon.twistedWithin_empty, Submodule.mem_bot] at h0
  rw [h0, map_zero, zero_sub]
  rw [Canon.twistedWithin_empty, bot_sup_eq] at hr
  exact Submodule.smul_mem _ _ (neg_mem hr)

variable [T2Space X] [CompactSpace X]

/-- Let the cap product of a late subdivision of the fundamental chain with a combination of dual
cochains be null modulo the chains off the body of a cycle.  Then the combination vanishes on the
cycle. -/
theorem eventually_sum_mul_eq_zero {μ : TwistedChains X (ZMod 2) 4}
    (hμ : (EdgeTwist.trivial X (ZMod 2)).boundary 3 μ ∈ twistedWithin (ZMod 2) ∅ 3)
    {z : T.Simplex 2 →₀ ZMod 2} (hz : (constantSystem X).simplexBdry T 1 z = 0)
    (hac : ((EdgeTwist.trivial (univ : Set X) (ZMod 2)).capTheory μ isOpen_univ hμ).IsAcyclicOn
      (cycleBody z)) (a : T.Simplex 2 → ZMod 2) :
    ∀ᶠ r in atTop, Canon.IsRelNull ∅ (cycleBody z) ((EdgeTwist.trivial X (ZMod 2)).cap
      (show 1 + 1 + 2 = 3 + 1 from rfl) (∑ s, a s • dualCochain s) (subdivisions μ r)) →
        ∑ s, a s * z s = 0 := by
  have := EdgeTwist.eventually_exists_eq_coboundary hμ (isClosed_cycleBody z) hac
    (show 1 + 1 + 2 = 3 + 1 from rfl) (φ := ∑ s, a s • dualCochain s) (fun x hx => by
      obtain ⟨U, hU, hU'⟩ := exists_mem_nhds_nearSets (T := T) x
      refine ⟨U, hU, fun σ hσ => ?_⟩
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [map_smul, Pi.smul_apply, coboundary_dualCochain hU' (mem_of_mem_nhds hU)
        (card_carrier_le hx) s hσ, smul_zero])
  filter_upwards [this] with r hr h0
  obtain ⟨ψ, hψ⟩ := hr h0
  have h1 := eventually_linearCombination_eq_zero (isClosed_cycleBody z) hψ
    (z := ofSimplices T (ZMod 2) (ZMod 2) 2 z)
    (by rw [← bdry_constantSystem, LocalSystem.bdry_ofSimplices, hz, map_zero])
    (ofSimplices_mem_twistedWithin z)
  obtain ⟨M, hM, hM'⟩ := (h1.and
    (eventually_all.2 fun s => eventually_linearCombination_dualCochain s z)).exists
  rw [← hM, linearCombination_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finsupp.sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hM' s, linearCombination_apply, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [smul_eq_mul]; ring

/-- **The linking form of a cycle of triangles.**  The cap products of the dual cochains of the
triangles with a late subdivision of the fundamental chain are independent modulo boundaries and the
chains off the cycle, as far as the cycle sees them. -/
theorem eventually_exists_isLinkForm {μ : TwistedChains X (ZMod 2) 4}
    (hμ : (EdgeTwist.trivial X (ZMod 2)).boundary 3 μ ∈ twistedWithin (ZMod 2) ∅ 3)
    {z : T.Simplex 2 →₀ ZMod 2} (hz : (constantSystem X).simplexBdry T 1 z = 0)
    (hac : ((EdgeTwist.trivial (univ : Set X) (ZMod 2)).capTheory μ isOpen_univ hμ).IsAcyclicOn
      (cycleBody z)) :
    ∀ᶠ r in atTop, ∃ u, IsLinkForm (cycleBody z) u ∧ ∀ s : T.Simplex 2,
      u ((EdgeTwist.trivial X (ZMod 2)).cap (show 1 + 1 + 2 = 3 + 1 from rfl) (dualCochain s)
        (subdivisions μ r)) = z s := by
  filter_upwards [eventually_all.2 fun a => eventually_sum_mul_eq_zero hμ hz hac a] with r hr
  obtain ⟨u, hu, hu'⟩ := exists_dual_comp (K := ZMod 2) (V := T.Simplex 2 → ZMod 2)
    (C := TwistedChains X (ZMod 2) 2)
    (LinearMap.range (chainBoundary X (ZMod 2) 2) ⊔ twistedWithin (ZMod 2) (cycleBody z)ᶜ 2)
    (((EdgeTwist.trivial X (ZMod 2)).cap (show 1 + 1 + 2 = 3 + 1 from rfl)).flip
      (subdivisions μ r) ∘ₗ Fintype.linearCombination (ZMod 2) dualCochain)
    (Fintype.linearCombination (ZMod 2) z) (fun a ha => by
      obtain ⟨_, ⟨w, rfl⟩, y, hy, h⟩ := Submodule.mem_sup.1 ha
      refine hr a ⟨w, ?_⟩
      rw [Canon.awayChains_empty_left]
      convert hy using 1
      rw [sub_eq_iff_eq_add', h]
      rfl)
  refine ⟨u, ⟨fun w => hu _ (Submodule.mem_sup_left ⟨w, rfl⟩),
    fun c hc => hu c (Submodule.mem_sup_right hc)⟩, fun s => ?_⟩
  have := hu' (Pi.single s 1)
  simpa [Fintype.linearCombination_apply_single] using this

end HandleCalculus.Gompf
