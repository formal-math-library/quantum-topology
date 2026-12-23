/-
Two equivariant maps of the halves of a space with the same limits on the wall glue.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sequences

/-!
# Gluing two equivariant maps along a wall

A compact space `X` is cut by a closed wall `L` into two open halves `A` and `B`, exchanged by a
continuous reflection `σ` that fixes `L`; a group acts on both halves, with a compact piece of `A`
meeting every orbit.  A map `f` of the closure of `A` and a map `g` of `B` intertwine this action
with another one, under which a sequence of group elements leaving every finite set squeezes the
images of compact pieces of both halves to one point.  Then `g` has along `L` the limits of `f`, and
the two maps glue to a homeomorphism.

## Main results

* `Kleinian.Uniformisation.exists_homeomorph_of_piecewise`: gluing a map with its limit on the wall.
* `Kleinian.Uniformisation.tendsto_of_squeeze`: the limit of the other half on the wall.
* `Kleinian.Uniformisation.exists_homeomorph_of_squeeze`: the glued homeomorphism.
-/

open Set Filter Topology Function

namespace Kleinian.Uniformisation

variable {X : Type*} [TopologicalSpace X]

/-- A map of the closure of one half and a map of the other, with the same limits on the wall and
complementary images, glue to a homeomorphism of a compact Hausdorff space. -/
theorem exists_homeomorph_of_piecewise [CompactSpace X] [T2Space X] {B : Set X} (hB : IsOpen B)
    {f g : X → X} (hf : ContinuousOn f Bᶜ) (hfi : InjOn f Bᶜ) (hg : ContinuousOn g B)
    (hgi : InjOn g B) (himage : f '' Bᶜ = (g '' B)ᶜ)
    (hlim : ∀ x ∈ frontier B, Tendsto g (𝓝[B] x) (𝓝 (f x))) :
    ∃ F : X ≃ₜ X, EqOn F f Bᶜ ∧ EqOn F g B := by
  classical
  set F : X → X := B.piecewise g f
  have hFB : EqOn F g B := piecewise_eqOn _ _ _
  have hFA : EqOn F f Bᶜ := piecewise_eqOn_compl _ _ _
  have hinj : Injective F := by
    intro x y h
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · exact hgi hx hy (by rwa [← hFB hx, ← hFB hy])
    · refine absurd (mem_image_of_mem g hx) ?_
      rw [← hFB hx, h, hFA hy, ← mem_compl_iff, ← himage]
      exact mem_image_of_mem f hy
    · refine absurd (mem_image_of_mem g hy) ?_
      rw [← hFB hy, ← h, hFA hx, ← mem_compl_iff, ← himage]
      exact mem_image_of_mem f hx
    · exact hfi hx hy (by rwa [← hFA hx, ← hFA hy])
  have hsurj : Surjective F := fun y => by
    by_cases hy : y ∈ g '' B
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hFB hx⟩
    · rw [← mem_compl_iff, ← himage] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hFA hx⟩
  have hcont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ B
    · exact (hg.continuousAt (hB.mem_nhds hx)).congr
        (eventuallyEq_of_mem (hB.mem_nhds hx) hFB.symm)
    · rw [← continuousWithinAt_univ, ← compl_union_self B, continuousWithinAt_union]
      refine ⟨(hf x hx).congr hFA (hFA hx), ?_⟩
      by_cases hcl : x ∈ closure B
      · rw [ContinuousWithinAt, hFA hx]
        exact (hlim x ⟨hcl, fun h => hx (interior_subset h)⟩).congr'
          (eventuallyEq_of_mem self_mem_nhdsWithin hFB.symm)
      · exact continuousWithinAt_of_notMem_closure hcl
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩), hFA, hFB⟩

variable [T2Space X] [FirstCountableTopology X] {G : Type*}

/-- **The limit of the other half on the wall.**  A point of `B` near `x` is `a γ` of a point of a
compact piece `σ '' K`; its images under both maps are squeezed to one point as `γ` leaves the
finite sets, so `g` has the limit `f x`. -/
theorem tendsto_of_squeeze {A B W W' K : Set X} {σ : X → X} {f g : X → X} {a ρ : G → X → X}
    {x : X} (hσ : ContinuousAt σ x) (hσx : σ x = x) (hσB : MapsTo σ B A)
    (hinv : ∀ z ∈ B, σ (σ z) = z) (hxA : x ∉ A) (hf : ContinuousWithinAt f (closure A) x)
    (hK : IsCompact K) (hKA : K ⊆ A) (hcov : ∀ z ∈ A, ∃ γ, ∃ k ∈ K, a γ k = z)
    (ha : ∀ γ, ContinuousOn (a γ) A) (haA : ∀ γ, MapsTo (a γ) A A)
    (hσK : ContinuousOn σ K) (hσKB : MapsTo σ K B) (hcomm : ∀ γ, ∀ k ∈ K, σ (a γ k) = a γ (σ k))
    (hfa : ∀ γ, ∀ k ∈ K, f (a γ k) = ρ γ (f k))
    (hga : ∀ γ, ∀ k ∈ K, g (a γ (σ k)) = ρ γ (g (σ k)))
    (hfc : ContinuousOn f K) (hgc : ContinuousOn g B)
    (hfW : MapsTo f K W) (hgW : MapsTo g B W')
    (hsq : ∀ γ : ℕ → G, Tendsto γ atTop cofinite → ∀ L ⊆ W, IsCompact L → ∀ L' ⊆ W', IsCompact L' →
      ∀ u v : ℕ → X, (∀ n, u n ∈ L) → (∀ n, v n ∈ L') → ∃ φ : ℕ → ℕ, ∃ p, StrictMono φ ∧
        Tendsto (fun n => ρ (γ (φ n)) (u (φ n))) atTop (𝓝 p) ∧
        Tendsto (fun n => ρ (γ (φ n)) (v (φ n))) atTop (𝓝 p)) :
    Tendsto g (𝓝[B] x) (𝓝 (f x)) := by
  refine tendsto_of_subseq_tendsto fun z hz => ?_
  obtain ⟨hzx, hzB⟩ := tendsto_nhdsWithin_iff.1 hz
  obtain ⟨N, hN⟩ := eventually_atTop.1 hzB
  have hB' : ∀ n, z (n + N) ∈ B := fun n => hN _ (Nat.le_add_left _ _)
  choose γ k hk hγk using fun n => hcov _ (hσB (hB' n))
  have hlim : Tendsto (fun n => σ (z (n + N))) atTop (𝓝 x) :=
    hσx ▸ hσ.tendsto.comp (hzx.comp (tendsto_add_atTop_nat N))
  have hγ : Tendsto γ atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    refine Tendsto.cofinite_of_finite_preimage_singleton fun b => ?_
    by_contra hinf
    refine hxA ?_
    have hc : IsCompact (a b '' K) := hK.image_of_continuousOn ((ha b).mono hKA)
    have hmem : ∃ᶠ n in atTop, σ (z (n + N)) ∈ a b '' K := by
      refine (Nat.frequently_atTop_iff_infinite.2 hinf).mono fun n hn => ?_
      rw [← hγk n, show γ n = b from hn]
      exact mem_image_of_mem _ (hk n)
    exact image_subset_iff.2 ((haA b).mono_left hKA)
      (hc.isClosed.mem_of_frequently_of_tendsto hmem hlim)
  obtain ⟨φ, p, hφ, hpu, hpv⟩ := hsq γ hγ (f '' K) (image_subset_iff.2 hfW)
    (hK.image_of_continuousOn hfc) (g '' (σ '' K))
    (image_subset_iff.2 (hgW.mono_left (image_subset_iff.2 hσKB)))
    ((hK.image_of_continuousOn hσK).image_of_continuousOn
      (hgc.mono (image_subset_iff.2 hσKB)))
    (fun n => f (k n)) (fun n => g (σ (k n))) (fun n => mem_image_of_mem f (hk n))
    (fun n => mem_image_of_mem g (mem_image_of_mem σ (hk n)))
  have hzn : ∀ n, z (n + N) = a (γ n) (σ (k n)) := fun n => by
    rw [← hcomm _ _ (hk n), hγk n, hinv _ (hB' n)]
  have hfin : Tendsto (fun n => f (σ (z (φ n + N)))) atTop (𝓝 (f x)) :=
    (hf.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim.comp hφ.tendsto_atTop,
      Eventually.of_forall fun n => subset_closure (hσB (hB' _))⟩))
  have hp : p = f x := tendsto_nhds_unique hpu (hfin.congr fun n => by
    rw [← hγk (φ n), hfa _ _ (hk _)])
  refine ⟨fun n => φ n + N, hp ▸ hpv.congr fun n => ?_⟩
  rw [hzn, hga _ _ (hk _)]

/-- **The glued homeomorphism** of two equivariant maps squeezed along the wall. -/
theorem exists_homeomorph_of_squeeze [CompactSpace X] {A B W W' K : Set X} {σ : X → X}
    {f g : X → X} {a ρ : G → X → X} (hB : IsOpen B) (hσ : Continuous σ) (hinv : Involutive σ)
    (hσA : MapsTo σ A B) (hσB : MapsTo σ B A) (hσL : ∀ x, x ∉ A → x ∉ B → σ x = x)
    (hdisj : Disjoint A B) (hclos : closure A ⊆ Bᶜ) (hfront : frontier B ⊆ closure A \ A)
    (hf : ContinuousOn f Bᶜ) (hfi : InjOn f Bᶜ) (hg : ContinuousOn g B) (hgi : InjOn g B)
    (himage : f '' Bᶜ = (g '' B)ᶜ) (hK : IsCompact K) (hKA : K ⊆ A)
    (hcov : ∀ z ∈ A, ∃ γ, ∃ k ∈ K, a γ k = z) (ha : ∀ γ, ContinuousOn (a γ) A)
    (haA : ∀ γ, MapsTo (a γ) A A) (hcomm : ∀ γ z, σ (a γ z) = a γ (σ z))
    (hfa : ∀ γ, ∀ z ∈ A, f (a γ z) = ρ γ (f z)) (hga : ∀ γ, ∀ z ∈ B, g (a γ z) = ρ γ (g z))
    (hfW : MapsTo f A W) (hgW : MapsTo g B W')
    (hsq : ∀ γ : ℕ → G, Tendsto γ atTop cofinite → ∀ L ⊆ W, IsCompact L → ∀ L' ⊆ W', IsCompact L' →
      ∀ u v : ℕ → X, (∀ n, u n ∈ L) → (∀ n, v n ∈ L') → ∃ φ : ℕ → ℕ, ∃ p, StrictMono φ ∧
        Tendsto (fun n => ρ (γ (φ n)) (u (φ n))) atTop (𝓝 p) ∧
        Tendsto (fun n => ρ (γ (φ n)) (v (φ n))) atTop (𝓝 p)) :
    ∃ F : X ≃ₜ X, EqOn F f Bᶜ ∧ EqOn F g B := by
  have hAB : A ⊆ Bᶜ := fun z hz hzB => hdisj.le_bot ⟨hz, hzB⟩
  refine exists_homeomorph_of_piecewise hB hf hfi hg hgi himage fun x hx => ?_
  obtain ⟨hxcl, hxA⟩ := hfront hx
  exact tendsto_of_squeeze hσ.continuousAt (hσL x hxA (hclos hxcl)) hσB (fun z _ => hinv z) hxA
    ((hf x (hclos hxcl)).mono hclos) hK hKA hcov ha haA hσ.continuousOn
    (hσA.mono_left hKA) (fun γ k _ => hcomm γ k) (fun γ k hk => hfa γ k (hKA hk))
    (fun γ k hk => hga γ _ (hσA (hKA hk))) (hf.mono (hKA.trans hAB)) hg
    (hfW.mono_left hKA) hgW hsq

end Kleinian.Uniformisation
