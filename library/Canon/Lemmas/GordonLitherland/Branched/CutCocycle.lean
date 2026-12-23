/-
A relative two-cocycle from a one-cochain on an open cut.
-/
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.SingularCohomology.IntegralExtension

/-!
# A relative cocycle from a cochain on a cut

Let a space be covered by open sets `U`, `O`, `V` such that the cycles of degree one and two of
`U ∩ (O ∪ V)` bound there and the cycles of degree two of `U` bound.  Then every relative cycle
of the space modulo `V` is homologous modulo `V` to a chain in `O`, and a one-cochain `u` which
is a cocycle on `O ∩ V` gives a relative cocycle whose value on such a chain is the value of `u`
on its boundary.

## Main result

* `AlgebraicTopology.exists_relativeCocycle_of_cut`
-/

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {U O V : Set X}

/-- Every relative cycle modulo `V` differs from a chain in `O` by a boundary and a chain in
`V`. -/
theorem exists_mem_singularChainsIn_sub_mem_of_cut (hU : IsOpen U) (hO : IsOpen O) (hV : IsOpen V)
    (hcov : U ∪ (O ∪ V) = Set.univ)
    (h₁ : ∀ z ∈ singularChainsIn X (U ∩ (O ∪ V)) 1, singularChainBoundary X 1 z = 0 →
      ∃ w ∈ singularChainsIn X (U ∩ (O ∪ V)) 2, singularChainBoundary X 2 w = z)
    (hU₂ : ∀ z ∈ singularChainsIn X U 2, singularChainBoundary X 2 z = 0 →
      ∃ w, singularChainBoundary X 3 w = z)
    {z : singularChain X 2} (hz : singularChainBoundary X 2 z ∈ singularChainsIn X V 1) :
    ∃ c ∈ singularChainsIn X O 2,
      z - c ∈ LinearMap.range (singularChainBoundary X 3) ⊔ singularChainsIn X V 2 := by
  set W := O ∪ V
  have hzW : singularChainBoundary X 2 z ∈ singularChainsIn X W 1 :=
    singularChainsIn_mono Set.subset_union_right 1 hz
  obtain ⟨e, -, zU, hzU, zW, hzWmem, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    hU (hO.union hV) (c := z) ((mem_singularChainsIn_iff z).2 fun σ _ t => by
      rw [hcov]; exact Set.mem_univ _) (Submodule.mem_sup_right hzW)
  have hd : singularChainBoundary X 2 zU =
      singularChainBoundary X 2 z - singularChainBoundary X 2 zW := by
    have h := congrArg (singularChainBoundary X 2) he
    rw [singularChainBoundary_singularChainBoundary_succ 2 e, map_sub, map_sub] at h
    rw [eq_comm, ← sub_eq_zero, h]
    abel
  have hdW : singularChainBoundary X 2 zU ∈ singularChainsIn X (U ∩ W) 1 := by
    refine mem_singularChainsIn_inter (singularChainBoundary_mem_singularChainsIn (n := 2) hzU) ?_
    rw [hd]
    exact Submodule.sub_mem _ hzW (singularChainBoundary_mem_singularChainsIn (n := 2) hzWmem)
  obtain ⟨m, hm, hdm⟩ := h₁ _ hdW (singularChainBoundary_singularChainBoundary_succ 1 zU)
  obtain ⟨n, hn⟩ := hU₂ (zU - m)
    (Submodule.sub_mem _ hzU (singularChainsIn_mono Set.inter_subset_left 2 hm))
    (by rw [map_sub, hdm, sub_self])
  have hz' : m + zW ∈ singularChainsIn X W 2 :=
    Submodule.add_mem _ (singularChainsIn_mono Set.inter_subset_right 2 hm) hzWmem
  have hdz' : singularChainBoundary X 2 (m + zW) ∈
      singularChainsIn X O 1 ⊔ singularChainsIn X V 1 := by
    rw [map_add, hdm, hd, sub_add_cancel]
    exact Submodule.mem_sup_right hz
  obtain ⟨e', -, cO, hcO, cV, hcV, he'⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hO hV hz' hdz'
  refine ⟨cO, hcO, Submodule.mem_sup.2 ⟨singularChainBoundary X 3 (e + n + e'),
    ⟨_, rfl⟩, cV, hcV, ?_⟩⟩
  rw [map_add, map_add]
  change (singularChainBoundary X 3 e : singularChain X 2) + singularChainBoundary X 3 n +
    singularChainBoundary X 3 e' + cV = z - cO
  rw [he, hn, he']
  abel

/-- A chain in `O` which is a boundary modulo `V` has boundary on which every cocycle of `O ∩ V`
vanishes. -/
theorem linearCombination_boundary_eq_zero_of_cut (hU : IsOpen U) (hO : IsOpen O) (hV : IsOpen V)
    (hcov : U ∪ (O ∪ V) = Set.univ)
    (h₂ : ∀ z ∈ singularChainsIn X (U ∩ (O ∪ V)) 2, singularChainBoundary X 2 z = 0 →
      ∃ w ∈ singularChainsIn X (U ∩ (O ∪ V)) 3, singularChainBoundary X 3 w = z)
    {u : singularCochain X ℤ 1}
    (hu : singularCoboundary ℤ X ℤ 1 u ∈ relativeCochains ℤ X ℤ (O ∩ V) 2)
    {c : singularChain X 2} (hc : c ∈ singularChainsIn X O 2)
    (hcB : c ∈ LinearMap.range (singularChainBoundary X 3) ⊔ singularChainsIn X V 2) :
    Finsupp.linearCombination ℤ u (singularChainBoundary X 2 c) = 0 := by
  set W := O ∪ V
  obtain ⟨b, ⟨e, rfl⟩, v, hv, hsum⟩ := Submodule.mem_sup.1 hcB
  have hde : singularChainBoundary X 3 e = c - v := eq_sub_of_add_eq hsum
  have hdeW : singularChainBoundary X 3 e ∈ singularChainsIn X W 2 := by
    rw [hde]
    exact Submodule.sub_mem _ (singularChainsIn_mono Set.subset_union_left 2 hc)
      (singularChainsIn_mono Set.subset_union_right 2 hv)
  obtain ⟨f, -, eU, heU, eW, heW, hf⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    hU (hO.union hV) (c := e) ((mem_singularChainsIn_iff e).2 fun σ _ t => by
      rw [hcov]; exact Set.mem_univ _) (Submodule.mem_sup_right hdeW)
  have hd : singularChainBoundary X 3 eU =
      singularChainBoundary X 3 e - singularChainBoundary X 3 eW := by
    have h := congrArg (singularChainBoundary X 3) hf
    rw [singularChainBoundary_singularChainBoundary_succ 3 f, map_sub, map_sub] at h
    rw [eq_comm, ← sub_eq_zero, h]
    abel
  have hdUW : singularChainBoundary X 3 eU ∈ singularChainsIn X (U ∩ W) 2 := by
    refine mem_singularChainsIn_inter (singularChainBoundary_mem_singularChainsIn (n := 3) heU) ?_
    rw [hd]
    exact Submodule.sub_mem _ hdeW (singularChainBoundary_mem_singularChainsIn (n := 3) heW)
  obtain ⟨g, hg, hdg⟩ := h₂ _ hdUW (singularChainBoundary_singularChainBoundary_succ 2 eU)
  have he' : g + eW ∈ singularChainsIn X W 3 :=
    Submodule.add_mem _ (singularChainsIn_mono Set.inter_subset_right 3 hg) heW
  have hde' : singularChainBoundary X 3 (g + eW) = c - v := by
    rw [map_add, hdg, hd, sub_add_cancel, hde]
  obtain ⟨f', -, eO, heO, eV, heV, hf'⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    hO hV he' (by
      rw [hde']
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hv))
  have hsplit : c - singularChainBoundary X 3 eO = v + singularChainBoundary X 3 eV := by
    have h := congrArg (singularChainBoundary X 3) hf'
    rw [singularChainBoundary_singularChainBoundary_succ 3 f', map_sub, map_sub, hde'] at h
    rw [← sub_eq_zero, h]
    abel
  have hOV : c - singularChainBoundary X 3 eO ∈ singularChainsIn X (O ∩ V) 2 :=
    mem_singularChainsIn_inter
      (Submodule.sub_mem _ hc (singularChainBoundary_mem_singularChainsIn (n := 3) heO))
      (hsplit ▸ Submodule.add_mem _ hv (singularChainBoundary_mem_singularChainsIn (n := 3) heV))
  have h := linearCombination_eq_zero_of_mem_relativeCochains hu hOV
  rw [linearCombination_singularCoboundary_eq, map_sub,
    singularChainBoundary_singularChainBoundary_succ 2 eO, sub_zero] at h
  exact h

/-- **A relative cocycle from a cochain on a cut.** -/
theorem exists_relativeCocycle_of_cut (hU : IsOpen U) (hO : IsOpen O) (hV : IsOpen V)
    (hcov : U ∪ (O ∪ V) = Set.univ)
    (h₁ : ∀ z ∈ singularChainsIn X (U ∩ (O ∪ V)) 1, singularChainBoundary X 1 z = 0 →
      ∃ w ∈ singularChainsIn X (U ∩ (O ∪ V)) 2, singularChainBoundary X 2 w = z)
    (h₂ : ∀ z ∈ singularChainsIn X (U ∩ (O ∪ V)) 2, singularChainBoundary X 2 z = 0 →
      ∃ w ∈ singularChainsIn X (U ∩ (O ∪ V)) 3, singularChainBoundary X 3 w = z)
    (hU₂ : ∀ z ∈ singularChainsIn X U 2, singularChainBoundary X 2 z = 0 →
      ∃ w, singularChainBoundary X 3 w = z)
    {u : singularCochain X ℤ 1}
    (hu : singularCoboundary ℤ X ℤ 1 u ∈ relativeCochains ℤ X ℤ (O ∩ V) 2) :
    ∃ α ∈ relativeCocycles ℤ X ℤ V 2, ∀ c ∈ singularChainsIn X O 2,
      singularChainBoundary X 2 c ∈ singularChainsIn X V 1 →
        Finsupp.linearCombination ℤ α c =
          Finsupp.linearCombination ℤ u (singularChainBoundary X 2 c) := by
  set B := LinearMap.range (singularChainBoundary X 3) ⊔ singularChainsIn X V 2
  choose g hg hgB using fun z : relativeCycles X V 2 =>
    exists_mem_singularChainsIn_sub_mem_of_cut hU hO hV hcov h₁ hU₂ (z := z.1) z.2
  let val : relativeCycles X V 2 → ℤ := fun z =>
    Finsupp.linearCombination ℤ u (singularChainBoundary X 2 (g z))
  have hval : ∀ (z : relativeCycles X V 2) (c : singularChain X 2),
      c ∈ singularChainsIn X O 2 → z.1 - c ∈ B →
        val z = Finsupp.linearCombination ℤ u (singularChainBoundary X 2 c) := by
    intro z c hc hzc
    have h := linearCombination_boundary_eq_zero_of_cut hU hO hV hcov h₂ hu
      (Submodule.sub_mem _ (hg z) hc)
      (by simpa only [sub_sub_sub_cancel_left] using Submodule.sub_mem B hzc (hgB z))
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h
  have hadd : ∀ z z', val (z + z') = val z + val z' := fun z z' => by
    rw [hval (z + z') (g z + g z') (Submodule.add_mem _ (hg z) (hg z')) (by
      rw [Submodule.coe_add, add_sub_add_comm]
      exact Submodule.add_mem _ (hgB z) (hgB z')), map_add, map_add]
  have hzero : ∀ z : relativeCycles X V 2, z.1 ∈ B → val z = 0 := fun z hz => by
    rw [hval z 0 (Submodule.zero_mem _) (by rwa [sub_zero]), map_zero, map_zero]
  obtain ⟨α, hα, hev⟩ := exists_mem_relativeCocycles_eq_int
    (AddMonoidHom.mk' val hadd).toIntLinearMap
    (fun z hz => hzero z (Submodule.mem_sup_right hz))
    (fun w z hz => hzero z (Submodule.mem_sup_left ⟨w, hz.symm⟩))
  refine ⟨α, hα, fun c hc hdc => (hev ⟨c, hdc⟩).trans (hval ⟨c, hdc⟩ c hc ?_)⟩
  rw [sub_self]
  exact Submodule.zero_mem _

end AlgebraicTopology
