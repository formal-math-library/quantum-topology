/-
The boundary components of the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Contraction
import Canon.Manifold3.Heegaard

/-!
# The fibres over the vertices in the four-manifold of a Heegaard triple

The boundary of the four-manifold of a Heegaard triple consists of the three fibres over the
vertices of the triangle.  Each of them is the union of the handlebodies of the two sides which
contain the vertex, glued along the surface.

## Main definitions

* `FloerAnalysis.TripleManifold.Fibre h m`: the fibre over the vertex with the number `m`.
* `FloerAnalysis.TripleManifold.fibreSlice h hi`: a handlebody in a fibre.
* `FloerAnalysis.TripleManifold.fibreLevel h m`: the surface in a fibre.

## Main results

* `FloerAnalysis.TripleManifold.isHeegaardSplitting`: the splittings of the three fibres.
* `FloerAnalysis.IsTripleManifold.mem_boundary_iff_shadow`: the fibres make up the boundary.
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] (h : Space ι ≃ₜ X)

/-- The fibre over a vertex of the triangle. -/
abbrev Fibre (m : Fin 3) : Type := {x : X // shadow h x = vertex m}

/-- The inclusion of a fibre. -/
def fibreIncl (m : Fin 3) : C(Fibre h m, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The handlebody of a side in the fibre over a vertex of the side. -/
def fibreSlice {i m : Fin 3} (hi : i ≠ m) : C(Manifold3.handlebody d, Fibre h m) :=
  ⟨fun u => ⟨slice h (vertexSide hi) u, shadow_handle h i _⟩, by fun_prop⟩

/-- The surface in the fibre over a vertex. -/
def fibreLevel (m : Fin 3) : C(S, Fibre h m) :=
  ⟨fun p => ⟨level h ⟨vertex m, vertex_mem m⟩ p, shadow_base h _⟩, by fun_prop⟩

/-- The surface is the boundary of the handlebodies. -/
theorem fibreSlice_apply {i m : Fin 3} (hi : i ≠ m) (p : S) :
    fibreSlice h hi (ι i p) = fibreLevel h m p :=
  Subtype.ext (slice_apply h (vertexSide hi) p)

variable {h}

/-- The handlebodies in a fibre meet in the surface only. -/
theorem fibreSlice_mem_range_iff {i j m : Fin 3} (hij : i ≠ j) (hi : i ≠ m) (hj : j ≠ m)
    {u : Manifold3.handlebody d} :
    fibreSlice h hi u ∈ range (fibreSlice h hj) ↔ u ∈ range (ι i) := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨F, -, hF⟩ := exists_lift h (fun _ => True) (fun k q => k = i → q.2 ∈ range (ι i))
      fun k t p => (eq_true fun hk => by subst hk; exact ⟨p, rfl⟩).symm
    have h1 := (hF j (vertexSide hj, v)).symm.trans
      ((congrArg F (congrArg Subtype.val hv)).trans (hF i (vertexSide hi, u)))
    exact h1.mp (fun h2 => (hij h2.symm).elim) rfl
  · rintro ⟨p, rfl⟩
    exact ⟨ι j p, (fibreSlice_apply h hj p).trans (fibreSlice_apply h hi p).symm⟩

/-- The two handlebodies cover the fibre. -/
theorem range_fibreSlice_union {i j m : Fin 3} (hij : i ≠ j) (hi : i ≠ m) (hj : j ≠ m) :
    range (fibreSlice h hi) ∪ range (fibreSlice h hj) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨x, hx⟩ := x
  rcases (part_univ h).symm ▸ mem_univ x with ⟨⟨t, p⟩, rfl⟩ | h1
  · rw [shadow_base] at hx
    exact Or.inl ⟨ι i p, (fibreSlice_apply h hi p).trans
      (Subtype.ext (congrArg (fun t => base h (t, p)) (Subtype.ext hx.symm)))⟩
  · obtain ⟨k, -, ⟨t, u⟩, rfl⟩ := mem_iUnion₂.1 h1
    rw [shadow_handle] at hx
    have hk : k ≠ m := fun hk => by
      have h2 := t.2.2
      rw [hx, coord_vertex, if_pos hk] at h2
      exact one_ne_zero h2
    have h3 : ∀ {l : Fin 3} (hl : l ≠ m), k = l →
        (⟨handle h k (t, u), (shadow_handle h k _).trans hx⟩ : Fibre h m) ∈
          range (fibreSlice h hl) := by
      rintro l hl rfl
      exact ⟨u, Subtype.ext (congrArg (fun t => handle h k (t, u)) (Subtype.ext hx.symm))⟩
    rcases (by omega : k = i ∨ k = j) with hk | hk
    · exact Or.inl (h3 hi hk)
    · exact Or.inr (h3 hj hk)

/-- The surface is the intersection of the handlebodies. -/
theorem range_fibreLevel {i j m : Fin 3} (hij : i ≠ j) (hi : i ≠ m) (hj : j ≠ m) :
    range (fibreLevel h m) = range (fibreSlice h hi) ∩ range (fibreSlice h hj) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨⟨_, fibreSlice_apply h hi p⟩, _, fibreSlice_apply h hj p⟩
  · rintro _ ⟨⟨u, rfl⟩, hu⟩
    obtain ⟨p, rfl⟩ := (fibreSlice_mem_range_iff hij hi hj).1 hu
    exact ⟨p, (fibreSlice_apply h hi p).symm⟩

variable [CompactSpace S] [Nonempty S] [T2Space X]

/-- The handlebodies are embedded in the fibre. -/
theorem isEmbedding_fibreSlice (hι : ∀ i, IsEmbedding (ι i)) {i m : Fin 3} (hi : i ≠ m) :
    IsEmbedding (fibreSlice h hi) := by
  have : CompactSpace (Manifold3.handlebody d) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody d)
  obtain ⟨F, -, -, hF⟩ := exists_retraction h hι i
  exact ((fibreSlice h hi).continuous.isClosedEmbedding fun u v huv =>
    (hF (vertexSide hi, u)).symm.trans ((congrArg F (congrArg Subtype.val huv)).trans
      (hF (vertexSide hi, v)))).isEmbedding

/-- The surface is embedded in the fibre. -/
theorem isEmbedding_fibreLevel (hι : ∀ i, IsEmbedding (ι i)) (m : Fin 3) :
    IsEmbedding (fibreLevel h m) := by
  have hm : m + 1 ≠ m := by omega
  rw [show ⇑(fibreLevel h m) = fibreSlice h hm ∘ ι (m + 1) from
    funext fun p => (fibreSlice_apply h hm p).symm]
  exact (isEmbedding_fibreSlice hι hm).comp (hι _)

/-- **The boundary component over a vertex** has a Heegaard splitting. -/
theorem isHeegaardSplitting (hι : ∀ i, IsEmbedding (ι i)) (hf : ∀ i u, u ∈ range (ι i) ↔
    (u : ℂ × ℝ) ∈ frontier (Manifold3.handlebody d)) {i j m : Fin 3} (hij : i ≠ j) (hi : i ≠ m)
    (hj : j ≠ m) : Manifold3.IsHeegaardSplitting d (range (fibreSlice h hi))
      (range (fibreSlice h hj)) := by
  have key : ∀ {i j : Fin 3} (_ : i ≠ j) (hi : i ≠ m) (hj : j ≠ m),
      ∃ e : range (fibreSlice h hi) ≃ₜ Manifold3.handlebody d,
        ∀ x : range (fibreSlice h hi), (x : Fibre h m) ∈ range (fibreSlice h hj) ↔
          (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody d) := fun {i j} hij hi hj => by
    refine ⟨(isEmbedding_fibreSlice hι hi).toHomeomorph.symm, fun x => ?_⟩
    obtain ⟨u, rfl⟩ := (isEmbedding_fibreSlice (h := h) hι hi).toHomeomorph.surjective x
    rw [Homeomorph.symm_apply_apply, ← hf i]
    exact fibreSlice_mem_range_iff hij hi hj
  exact ⟨range_fibreSlice_union hij hi hj, key hij hi hj, key hij.symm hj hi⟩

end FloerAnalysis.TripleManifold

/-- **The boundary of the four-manifold** consists of the fibres over the vertices. -/
theorem FloerAnalysis.IsTripleManifold.mem_boundary_iff_shadow {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} {a b c : Fin d → Circle → S}
    {ι : Fin 3 → S → Manifold3.handlebody d} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
    {o : Manifold.Orientation (𝓡∂ 4) X} {h : TripleManifold.Space ι ≃ₜ X}
    (hX : IsTripleManifold a b c o h) (x : X) : x ∈ (𝓡∂ 4).boundary X ↔
      ∃ m, TripleManifold.shadow h x = TripleManifold.vertex m := by
  rw [← TripleManifold.mem_vertices_iff_exists, ← h.apply_symm_apply x, hX.mem_boundary_iff,
    TripleManifold.shadow, h.symm_apply_apply]
