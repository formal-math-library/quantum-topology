import Canon.Lemmas.GarsideBaxter.Polyhedron.Components
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Tactic.Group
import Mathlib.Topology.Homotopy.Lifting

/-!
# Cocycles with values in a group

A cocycle with values in a group on pairs of vertices in one face glues the stars of the vertices
to a covering of the polyhedron. In a finitely null complex this covering has sections over every
finite subcomplex, so the cocycle is the quotient of a function on vertices.

* `GarsideBaxter.Polyhedron.IsCocycle`: cocycles.
* `GarsideBaxter.Polyhedron.starCore`: the covering of a cocycle.
* `GarsideBaxter.Polyhedron.IsFinitelyNull.exists_groupPotential`: the potential.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

variable {V G : Type*} [Group G] {K L : PreAbstractSimplicialComplex V}

/-- A cocycle with values in a group on the pairs of vertices in one face. -/
def IsCocycle (K : PreAbstractSimplicialComplex V) (c : V → V → G) : Prop :=
  ∀ σ ∈ K.faces, ∀ u ∈ σ, ∀ v ∈ σ, ∀ w ∈ σ, c u v * c v w = c u w

/-- A cocycle restricts to subcomplexes. -/
theorem IsCocycle.mono {c : V → V → G} (hc : IsCocycle K c) (h : L ≤ K) : IsCocycle L c :=
  fun σ hσ => hc σ (h hσ)

/-- A cocycle is trivial on a pair of equal vertices. -/
theorem IsCocycle.self {c : V → V → G} (hc : IsCocycle K c) {σ : Finset V} (hσ : σ ∈ K.faces)
    {u : V} (hu : u ∈ σ) : c u u = 1 :=
  left_eq_mul.1 (hc σ hσ u hu u hu u hu).symm

/-- The stars of the vertices, glued by a cocycle to a covering with fibre the group. -/
noncomputable def starCore [TopologicalSpace G] [DiscreteTopology G] {c : V → V → G}
    (hc : IsCocycle K c) : FiberBundleCore V (carrier K) G where
  baseSet v := {z | 0 < (z : V → ℝ) v}
  isOpen_baseSet v :=
    isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
  indexAt z := (exists_pos z.2).choose
  mem_baseSet_at z := (exists_pos z.2).choose_spec
  coordChange u v _ g := g * c u v
  coordChange_self u z hz g := by
    obtain ⟨σ, hσ, hzσ⟩ := mem_carrier.1 z.2
    rw [hc.self hσ (mem_of_pos hzσ hz), mul_one]
  continuousOn_coordChange u v :=
    ((continuous_of_discreteTopology (f := fun g : G => g * c u v)).comp
      continuous_snd).continuousOn
  coordChange_comp u v w z hz g := by
    obtain ⟨σ, hσ, hzσ⟩ := mem_carrier.1 z.2
    rw [mul_assoc, hc σ hσ u (mem_of_pos hzσ hz.1.1) v (mem_of_pos hzσ hz.1.2) w
      (mem_of_pos hzσ hz.2)]

/-- The stars glued by a cocycle cover the polyhedron. -/
theorem isCoveringMap_starCore [TopologicalSpace G] [DiscreteTopology G] {c : V → V → G}
    (hc : IsCocycle K c) : IsCoveringMap (starCore hc).proj :=
  IsCoveringMap.mk _ (fun _ => G) (fun z => (starCore hc).localTrivAt z)
    fun z => (starCore hc).mem_localTrivAt_baseSet z

/-- On a finite subcomplex of a finitely null complex a cocycle with values in a group has a
potential. -/
theorem IsFinitelyNull.exists_groupPotential_of_finite (hK : IsFinitelyNull K)
    (hL : L.faces.Finite) (hLK : L ≤ K) {c : V → V → G} (hc : IsCocycle K c) :
    ∃ φ : V → G, ∀ σ ∈ L.faces, ∀ u ∈ σ, ∀ v ∈ σ, (φ u)⁻¹ * φ v = c u v := by
  classical
  obtain ⟨L', hle, -, hL'K, a, ⟨H⟩⟩ := hK.exists_nullhomotopic hL hLK
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let Z := starCore (hc.mono hL'K)
  let cov : IsCoveringMap Z.proj := isCoveringMap_starCore (hc.mono hL'K)
  -- lift the contraction, read from its constant end
  let F : C(unitInterval × carrier L, carrier L') :=
    ⟨fun p => H.symm p, map_continuous H.symm⟩
  let f₀ : C(carrier L, Z.TotalSpace) := ContinuousMap.const _ ⟨a, (1 : G)⟩
  have hF : ∀ z, F (0, z) = Z.proj (f₀ z) := fun z => H.symm.apply_zero z
  let g : carrier L → Z.TotalSpace := fun z => cov.liftHomotopy F f₀ hF (1, z)
  have hg : Continuous g := by fun_prop
  have hproj : ∀ z, Z.proj (g z) = inclusion hle z := fun z =>
    (congrFun (cov.liftHomotopy_lifts F f₀ hF) (1, z)).trans (H.symm.apply_one z)
  let ψ : V → carrier L → G := fun u z => (Z.localTriv u (g z)).2
  have hψ : ∀ u v (z : carrier L), 0 < (z : V → ℝ) u → 0 < (z : V → ℝ) v →
      ψ v z = ψ u z * c u v := by
    intro u v z hu hv
    let x : G := (g z).2
    change x * c _ v = x * c _ u * c u v
    obtain ⟨σ, hσ, hzσ⟩ := mem_carrier.1 (g z).1.2
    have hz : ∀ w, 0 < (z : V → ℝ) w → w ∈ σ := fun w hw =>
      mem_of_pos hzσ (show (0 : ℝ) < ((g z).1 : V → ℝ) w by
        rw [show (g z).1 = inclusion hle z from hproj z]; exact hw)
    rw [mul_assoc, (hc.mono hL'K) σ hσ _ (mem_of_pos hzσ (Z.mem_baseSet_at (g z).1)) u (hz u hu) v
      (hz v hv)]
  -- the coordinate of a vertex is constant on the part of a simplex in its star
  have hconst : ∀ σ ∈ L.faces, ∀ u, ∀ z z' : carrier L, (z : V → ℝ) ∈ simplex σ →
      (z' : V → ℝ) ∈ simplex σ → 0 < (z : V → ℝ) u → 0 < (z' : V → ℝ) u → ψ u z = ψ u z' := by
    intro σ hσ u z z' hz hz' hu hu'
    let T : Set (V → ℝ) := simplex σ ∩ {w | 0 < w u}
    have hT : Convex ℝ T := (convex_simplex σ).inter
      (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
    have hTL : T ⊆ range ((↑) : carrier L → V → ℝ) := fun w hw =>
      ⟨⟨w, mem_carrier.2 ⟨σ, hσ, hw.1⟩⟩, rfl⟩
    have hpre : IsPreconnected ((↑) ⁻¹' T : Set (carrier L)) :=
      IsInducing.subtypeVal.isPreconnected_image.1
        (by rw [image_preimage_eq_of_subset hTL]; exact hT.isPreconnected)
    refine hpre.constant (f := ψ u) ?_ ⟨hz, hu⟩ ⟨hz', hu'⟩
    exact continuous_snd.comp_continuousOn
      ((Z.localTriv u).continuousOn_toFun.comp hg.continuousOn fun w hw =>
        show (0 : ℝ) < ((g w).1 : V → ℝ) u by
          rw [show (g w).1 = inclusion hle w from hproj w]; exact hw.2)
  refine ⟨fun u => if h : Pi.single u 1 ∈ carrier L then ψ u ⟨_, h⟩ else 1,
    fun σ hσ u hu v hv => ?_⟩
  have hmem : ∀ {w}, w ∈ simplex σ → w ∈ carrier L := fun hw => mem_carrier.2 ⟨σ, hσ, hw⟩
  simp only [dif_pos (hmem (single_mem_simplex hu)), dif_pos (hmem (single_mem_simplex hv))]
  let m : V → ℝ := (1 / 2 : ℝ) • Pi.single u 1 + (1 / 2 : ℝ) • Pi.single v 1
  have hm : m ∈ simplex σ := convex_simplex σ (single_mem_simplex hu) (single_mem_simplex hv)
    (by norm_num) (by norm_num) (by norm_num)
  have hmu : 0 < m u := by
    rcases eq_or_ne u v with rfl | h
    · simp [m]
    · simp [m, h]
  have hmv : 0 < m v := by
    rcases eq_or_ne u v with rfl | h
    · simp [m]
    · simp [m, h.symm]
  rw [hconst σ hσ u _ ⟨m, hmem hm⟩ (single_mem_simplex hu) hm (by simp) hmu,
    hconst σ hσ v _ ⟨m, hmem hm⟩ (single_mem_simplex hv) hm (by simp) hmv,
    hψ u v _ hmu hmv, inv_mul_cancel_left]

/-- **Every cocycle with values in a group on a finitely null complex has a potential.** -/
theorem IsFinitelyNull.exists_groupPotential (hK : IsFinitelyNull K) {c : V → V → G}
    (hc : IsCocycle K c) :
    ∃ φ : V → G, ∀ σ ∈ K.faces, ∀ u ∈ σ, ∀ v ∈ σ, (φ u)⁻¹ * φ v = c u v := by
  classical
  obtain ⟨τ, hτ⟩ := hK.1
  obtain ⟨o, ho⟩ := (K.isRelLowerSet_faces hτ).1
  -- the potential of any finite subcomplex that reaches the vertex, normalised at `o`
  let Good : V → G → Prop := fun v k => ∀ L : PreAbstractSimplicialComplex V,
    L.faces.Finite → L ≤ K → Reach L o v → ∀ φ : V → G,
      (∀ σ ∈ L.faces, ∀ u ∈ σ, ∀ w ∈ σ, (φ u)⁻¹ * φ w = c u w) → (φ o)⁻¹ * φ v = k
  have hex : ∀ v, {v} ∈ K.faces → ∃ k, Good v k := by
    intro v hv
    obtain ⟨L₀, hL₀, hL₀K, hov⟩ := (hK.reach (singleton_mem hτ ho) hv).exists_finite
    obtain ⟨φ₀, hφ₀⟩ := hK.exists_groupPotential_of_finite hL₀ hL₀K hc
    refine ⟨(φ₀ o)⁻¹ * φ₀ v, fun L hL hLK hL' φ hφ => ?_⟩
    obtain ⟨ψ, hψ⟩ := hK.exists_groupPotential_of_finite (L := L₀ ⊔ L) (hL₀.union hL)
      (sup_le hL₀K hLK) hc
    have key : ∀ {M : PreAbstractSimplicialComplex V} {θ : V → G}, M ≤ L₀ ⊔ L →
        (∀ σ ∈ M.faces, ∀ u ∈ σ, ∀ w ∈ σ, (θ u)⁻¹ * θ w = c u w) → ∀ {w}, Reach M o w →
          (θ o)⁻¹ * θ w = (ψ o)⁻¹ * ψ w := by
      intro M θ hM hθ w hw
      induction hw with
      | refl => simp
      | @tail b d _ h ih =>
        obtain ⟨σ, hσ, hb, hd⟩ := h
        calc (θ o)⁻¹ * θ d = ((θ o)⁻¹ * θ b) * ((θ b)⁻¹ * θ d) := by group
          _ = ((ψ o)⁻¹ * ψ b) * ((ψ b)⁻¹ * ψ d) := by
            rw [ih, hθ σ hσ b hb d hd, hψ σ (hM hσ) b hb d hd]
          _ = (ψ o)⁻¹ * ψ d := by group
    rw [key le_sup_right hφ hL', key le_sup_left hφ₀ hov]
  refine ⟨fun v => if h : {v} ∈ K.faces then (hex v h).choose else 1, fun σ hσ u hu v hv => ?_⟩
  have huK := singleton_mem hσ hu
  have hvK := singleton_mem hσ hv
  simp only [dif_pos huK, dif_pos hvK]
  obtain ⟨L, hL, hLK, hou⟩ := (hK.reach (singleton_mem hτ ho) huK).exists_finite
  have hM : (L ⊔ generated {σ}).faces.Finite := hL.union (finite_generated (finite_singleton σ))
  have hMK : L ⊔ generated {σ} ≤ K := sup_le hLK (generated_le (singleton_subset_iff.2 hσ))
  obtain ⟨φ, hφ⟩ := hK.exists_groupPotential_of_finite hM hMK hc
  have hσM : σ ∈ (L ⊔ generated {σ}).faces := Or.inr (mem_generated (mem_singleton σ) ⟨u, hu⟩)
  rw [← (hex u huK).choose_spec _ hM hMK (hou.mono le_sup_left) φ hφ,
    ← (hex v hvK).choose_spec _ hM hMK
      ((hou.mono le_sup_left).trans (reach_of_mem hσM hu hv)) φ hφ, ← hφ σ hσM u hu v hv]
  group

end GarsideBaxter.Polyhedron
