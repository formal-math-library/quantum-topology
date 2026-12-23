/-
Cones of small singular simplices in a space that is locally a retract of an open set.
-/
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Cone
import Mathlib.Topology.ShrinkingLemma

/-!
# Small cones

In an open set that is a retract of an open set of a vector space, a singular simplex near a point
`b` has a cone with the vertex `b`, the retraction of the cone in the vector space.  The cone is
near `b` if the simplex is, and its faces are the simplex, cones and for a point also the vertex.  A
normal space that finitely many such open sets cover has cones with all vertices.

## Main definitions

* `FurtherNotions.WeightFiltration.IsRetractChart U`: the open set `U` is such a retract.
* `FurtherNotions.WeightFiltration.SmallCones U`: a choice of such cones with vertices in `U`.

## Main result

* `FurtherNotions.WeightFiltration.nonempty_smallCones`: they exist.
-/

open CategoryTheory Simplicial Metric SingularSimplex Topology

namespace FurtherNotions.WeightFiltration

variable {T : Type} [TopologicalSpace T]

/-- The set `U` is open and is embedded as a retract of an open set of a vector space. -/
def IsRetractChart (U : Set T) : Prop :=
  IsOpen U ∧ ∃ (n : ℕ) (e : T → Fin n → ℝ) (W : Set (Fin n → ℝ)) (r : (Fin n → ℝ) → T),
    ContinuousOn e U ∧ IsOpen W ∧ ContinuousOn r W ∧ ∀ x ∈ U, e x ∈ W ∧ r (e x) = x

/-- **Small cones** with vertices in `U`: for singular simplices near a point `b` of `U`, cones with
the vertex `b`. -/
structure SmallCones (U : Set T) where
  /-- The cone. -/
  cone : ∀ q, T → (TopCat.toSSet.obj (TopCat.of T)) _⦋q⦌ →
    (TopCat.toSSet.obj (TopCat.of T)) _⦋q + 1⦌
  /-- How near a simplex must be. -/
  near : Set (T × T)
  near_mem : ∀ b ∈ U, near ∈ 𝓝 (b, b)
  δ_zero : ∀ q b σ, (∀ s, (toMap σ s, b) ∈ near) →
    (TopCat.toSSet.obj (TopCat.of T)).δ 0 (cone q b σ) = σ
  δ_one : ∀ b σ, (∀ s, (toMap σ s, b) ∈ near) →
    (TopCat.toSSet.obj (TopCat.of T)).δ 1 (cone 0 b σ) = vertexAt b
  δ_succ : ∀ q b σ j, (∀ s, (toMap σ s, b) ∈ near) →
    (TopCat.toSSet.obj (TopCat.of T)).δ j.succ (cone (q + 1) b σ) =
      cone q b ((TopCat.toSSet.obj (TopCat.of T)).δ j σ)
  small : ∀ V : Set (T × T), (∀ b, V ∈ 𝓝 (b, b)) → ∃ W : Set (T × T), (∀ b ∈ U, W ∈ 𝓝 (b, b)) ∧
    ∀ q b σ, (∀ s, (toMap σ s, b) ∈ W) → ∀ t, (toMap (cone q b σ) t, b) ∈ V

/-- An open set that is a retract of an open set of a vector space has small cones. -/
theorem IsRetractChart.nonempty_smallCones {U : Set T} (hU : IsRetractChart U) :
    Nonempty (SmallCones U) := by
  classical
  obtain ⟨hU, n, e, W, r, he, hW, hr, heW⟩ := hU
  -- the points in a ball about `e b` on which the retraction is near `b`
  let N (V : Set (T × T)) : Set (T × T) := {x | x.1 ∈ U ∧ x.2 ∈ U ∧
    ∃ ε > 0, dist (e x.1) (e x.2) < ε ∧ ∀ z ∈ ball (e x.2) ε, z ∈ W ∧ (r z, x.2) ∈ V}
  have hN (V : Set (T × T)) (b : T) (hb : b ∈ U) (hV : V ∈ 𝓝 (b, b)) : N V ∈ 𝓝 (b, b) := by
    have h1 : ContinuousAt r (Prod.fst (e b, b)) := hr.continuousAt (hW.mem_nhds (heW b hb).1)
    have h2 : ∀ᶠ p in 𝓝 (e b, b), p.1 ∈ W ∧ (r p.1, p.2) ∈ V :=
      (continuousAt_fst.eventually (hW.mem_nhds (heW b hb).1)).and
        (((h1.comp continuousAt_fst).prodMk continuousAt_snd).eventually
          (by simpa [(heW b hb).2] using hV))
    rw [nhds_prod_eq] at h2 ⊢
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 h2
    obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
    have h3 : ∀ᶠ x in 𝓝 b, dist (e x) (e b) < ε / 4 :=
      (he.continuousAt (hU.mem_nhds hb)).eventually (ball_mem_nhds _ (by positivity))
    have h4 := (hU.eventually_mem hb).and h3
    filter_upwards [Filter.prod_mem_prod h4 (Filter.inter_mem hB h4)] with x ⟨h5, h6, h7⟩
    refine ⟨h5.1, h7.1, ε / 2, half_pos hε, ?_, fun z hz => hAB (a := (z, x.2)) ⟨hεA ?_, h6⟩⟩
    · linarith [dist_triangle_right (e x.1) (e x.2) (e b), h5.2, h7.2]
    · rw [mem_ball] at hz ⊢
      linarith [dist_triangle z (e x.2) (e b), h7.2]
  -- so the cones of such simplices are near `b`
  have hmem {q : ℕ} {b : T} {σ : (TopCat.toSSet.obj (TopCat.of T)) _⦋q⦌} {V : Set (T × T)}
      (h : ∀ s, (toMap σ s, b) ∈ N V) {f : C(stdSimplex ℝ (Fin (q + 1)), Fin n → ℝ)}
      (hf : ∀ s, f s = e (toMap σ s)) (t) :
      coneMap (e b) f t ∈ W ∧ (r (coneMap (e b) f t), b) ∈ V := by
    obtain ⟨-, -, ε, hε, h2, h3⟩ := h (opposite t)
    refine h3 _ (coneMap_apply (e b) f t ▸ (convex_ball _ _) (mem_ball_self hε) ?_
      (stdSimplex.zero_le t 0) (sub_nonneg.2 (stdSimplex.le_one t 0)) (by ring))
    rw [hf]
    exact h2
  have hmono {V : Set (T × T)} : N V ⊆ N Set.univ := fun x ⟨h1, h1', ε, hε, h2, h3⟩ =>
    ⟨h1, h1', ε, hε, h2, fun z hz => ⟨(h3 z hz).1, trivial⟩⟩
  let f {q : ℕ} (b : T) (σ : (TopCat.toSSet.obj (TopCat.of T)) _⦋q⦌)
      (h : ∀ s, (toMap σ s, b) ∈ N Set.univ) : C(stdSimplex ℝ (Fin (q + 1)), Fin n → ℝ) :=
    ⟨fun s => e (toMap σ s), he.comp_continuous (toMap σ).continuous fun s => (h s).1⟩
  let cone : ∀ q, T → (TopCat.toSSet.obj (TopCat.of T)) _⦋q⦌ →
      (TopCat.toSSet.obj (TopCat.of T)) _⦋q + 1⦌ := fun q b σ =>
    if h : ∀ s, (toMap σ s, b) ∈ N Set.univ then
      ofMap ⟨fun t => r (coneMap (e b) (f b σ h) t),
        hr.comp_continuous (coneMap _ _).continuous fun t => (hmem h (fun _ => rfl) t).1⟩
    else ofMap (ContinuousMap.const _ b)
  have htoMap {q : ℕ} {b : T} {σ : (TopCat.toSSet.obj (TopCat.of T)) _⦋q⦌}
      (h : ∀ s, (toMap σ s, b) ∈ N Set.univ) (t) :
      toMap (cone q b σ) t = r (coneMap (e b) (f b σ h) t) := by
    simp only [cone]
    rw [dif_pos h, toMap_ofMap]
    rfl
  refine ⟨⟨cone, N Set.univ, fun b hb => hN _ b hb Filter.univ_mem, fun q b σ h => ?_,
    fun b σ h => ?_, fun q b σ j h => ?_, fun V hV => ⟨N V, fun b hb => hN V b hb (hV b),
      fun q b σ h t => ?_⟩⟩⟩
  · refine ext_toMap fun s => ?_
    rw [toMap_δ_apply, htoMap h, coneMap_map_succAbove_zero]
    exact (heW _ (h s).1).2
  · refine ext_toMap fun s => ?_
    rw [toMap_δ_apply, htoMap h, coneMap_map_succAbove_one, (heW b (h s).2.1).2, vertexAt,
      toMap_ofMap]
    rfl
  · have h' : ∀ s, (toMap ((TopCat.toSSet.obj (TopCat.of T)).δ j σ) s, b) ∈ N Set.univ := by
      intro s
      rw [toMap_δ_apply]
      exact h _
    refine ext_toMap fun s => ?_
    rw [toMap_δ_apply, htoMap h, coneMap_map_succAbove_succ, htoMap h']
    congr 2
  · rw [htoMap fun s => hmono (h s)]
    exact (hmem h (fun _ => rfl) t).2

/-- **A normal space that finitely many such open sets cover has small cones.** -/
theorem nonempty_smallCones [NormalSpace T] {ι : Type} [Finite ι] {U : ι → Set T}
    (hU : ∀ i, IsRetractChart (U i)) (hcover : ⋃ i, U i = Set.univ) :
    Nonempty (SmallCones (Set.univ : Set T)) := by
  obtain ⟨K, hK, hKc, hKU⟩ := exists_iUnion_eq_closed_subset (fun i => (hU i).1)
    (fun _ => Set.toFinite _) hcover
  choose i hi using fun b => Set.mem_iUnion.1 (hK.ge (Set.mem_univ b))
  let C i := (hU i).nonempty_smallCones.some
  have hglue {N : ι → Set (T × T)} (hN : ∀ i, ∀ b ∈ U i, N i ∈ 𝓝 (b, b)) (b : T) :
      {x | ∀ i, x.2 ∈ K i → x ∈ N i} ∈ 𝓝 (b, b) := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hb : b ∈ K i
    · exact Filter.mem_of_superset (hN i b (hKU i hb)) fun _ h _ => h
    · exact Filter.mem_of_superset
        (((hKc i).isOpen_compl.preimage continuous_snd).mem_nhds (show (b, b).2 ∈ (K i)ᶜ from hb))
        fun _ h h' => absurd h' h
  refine ⟨⟨fun q b => (C (i b)).cone q b, {x | ∀ i, x.2 ∈ K i → x ∈ (C i).near},
    fun b _ => hglue (fun i => (C i).near_mem) b, fun q b σ h => ?_, fun b σ h => ?_,
    fun q b σ j h => ?_, fun V hV => ?_⟩⟩
  · exact (C (i b)).δ_zero q b σ fun s => h s _ (hi b)
  · exact (C (i b)).δ_one b σ fun s => h s _ (hi b)
  · exact (C (i b)).δ_succ q b σ j fun s => h s _ (hi b)
  · choose W hW h using fun i => (C i).small V hV
    exact ⟨{x | ∀ i, x.2 ∈ K i → x ∈ W i}, fun b _ => hglue hW b, fun q b σ hσ =>
      h (i b) q b σ fun s => hσ s _ (hi b)⟩

end FurtherNotions.WeightFiltration
