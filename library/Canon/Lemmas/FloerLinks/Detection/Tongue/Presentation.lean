/-
Layers of squares with all vertices on a curve of the link give a layered presentation.
-/
import Canon.Lemmas.FloerLinks.Detection.Layers.Presentation
import Canon.Lemmas.FloerLinks.Detection.NearClass.Lattice
import Canon.Lemmas.FloerLinks.Detection.Tongue.Cover

/-!
# Presentations from covered chains

When the tongues have brought all vertices onto the curve, the squares are layers with all
vertices on it.  If they are exact on both sides and every diagram recording the curve presents
the link, this is a layered presentation of the link
(`FloerLinks.Detection.exists_layeredPresentation`), whose double grading is the number of
components less the count of the first level that tongues keep
(`FloerLinks.Detection.firstLevelCount_eq`).
-/

open scoped Manifold
open Grid Grid.Cubical Metric

namespace FloerLinks.Detection

/-- The vertices of a square inside a box lie in the box. -/
theorem mem_box_of_mem_squareVertices {lo hi : Vertex} {s : Square} (hs : s.IsInner lo hi)
    {v : Vertex} (h : v ∈ squareVertices s) : v ∈ box lo hi := by
  have h₀ := hs true
  have h₁ := hs false
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  simp only [squareVertices, Finset.mem_insert, Finset.mem_singleton] at h
  rw [mem_box]
  cases p <;> simp only [IsBoxCube, Square.cubeOn, Plane.normal, Bool.false_eq_true, ↓reduceIte]
      at h₀ h₁ <;>
    rcases h with rfl | rfl | rfl | rfl <;>
    simp only [Square.middle₁, Square.middle₂, Square.top] <;> omega

variable {ι : Type*} [Fintype ι] {S : Finset Vertex} {next : Equiv.Perm Vertex}
  {sq : ι → Square} {τ : ι → ℤˣ} {a : ι → ℤ} {lev : ι → ℕ}

/-- Every vertex of the curve is a vertex of a square of level `0`. -/
theorem exists_mem_squareVertices_of_isLayers (hcv : IsCurve S next)
    (hc : IsLayers S next sq τ a lev) {v : Vertex} (hv : v ∈ S) :
    ∃ t, lev t = 0 ∧ v ∈ squareVertices (sq t) := by
  classical
  have h1 : curveChain S next v (next v) ≠ 0 := by
    unfold curveChain
    rw [if_pos ⟨hv, rfl⟩, if_neg fun h => hcv.not_back v hv h.2]
    norm_num
  rw [← hc.boundary] at h1
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨t, (Finset.mem_filter.1 ht).2,
    mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul hne)⟩

open Classical in
/-- **When all vertices are on the curve** the count of the first level is half their number less
the number of its squares. -/
theorem firstLevelCount_eq (hcv : IsCurve S next) (hc : IsLayeredChain S next sq τ a lev) :
    firstLevelCount S sq lev =
      (S.card : ℚ) / 2 - (Finset.univ.filter fun t => lev t = 0).card := by
  have e : ((Finset.univ.filter fun t => lev t = 0).biUnion fun t => squareVertices (sq t)) =
      S := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨t, _, h⟩ => ?_, fun h => exists_mem_squareVertices_of_isLayers hcv hc.toIsLayers h⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hc.mem t
    simp only [squareVertices, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption
  rw [firstLevelCount, e]
  ring

open Classical in
/-- **A covered chain presents the link by layers.**  Layers of distinct squares inside a box with
all vertices on a nonempty curve, exact on both sides, give a layered presentation of a link that
every diagram recording the curve presents; twice its double grading is twice the squares of
level `0`, less the vertices of the curve, plus twice the components. -/
theorem exists_layeredPresentation {l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {lo hi : Vertex}
    (hcv : IsCurve S next) (hS : S.Nonempty) (hc : IsLayeredChain S next sq τ a lev)
    (hsq : Function.Injective sq) (hinner : ∀ t, (sq t).IsInner lo hi)
    (hneg : IsExactSide lo hi sq τ) (hpos : IsExactSide lo hi sq fun t => -τ t)
    (hpres : ∀ (n : ℕ) (G : Grid.Diagram n) (cols rows : Fin n → Vertex),
      Records G cols rows S next → G.Presents L) :
    ∃ P : LayeredPresentation L, 2 * P.doubleGrading =
      2 * ((Finset.univ.filter fun t => lev t = 0).card : ℤ) - S.card + 2 * l := by
  obtain ⟨n, cols, rows, G, hrec⟩ := hcv.exists_diagram
  set e := (Fintype.equivFin ι).symm
  have hrange : Set.range (fun k => sq (e k)) = Set.range sq := e.surjective.range_comp sq
  have hsum : ∀ (j : ℕ) (f : ι → ℤ),
      ∑ k ∈ Finset.univ.filter (fun k => lev (e k) = j), f (e k) =
        ∑ t ∈ Finset.univ.filter (fun t => lev t = j), f t :=
    fun j f => by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact e.sum_comp fun t => if lev t = j then f t else 0
  have hside : ∀ τ' : ι → ℤˣ, IsExactSide lo hi sq τ' →
      IsExactSide lo hi (fun k => sq (e k)) fun k => τ' (e k) := fun τ' h neg hn => by
    obtain ⟨h₁, h₂⟩ := h neg fun t => by simpa using hn (e.symm t)
    rw [hrange]
    refine ⟨fun k v c hk hb hcv => ?_, h₂⟩
    obtain ⟨t, ht, hr⟩ := h₁ (e k) v c hk hb hcv
    exact ⟨e.symm t, by simpa using ⟨ht, hr⟩⟩
  obtain ⟨v₀, hv₀⟩ := hS
  obtain ⟨t₀, -, ht₀⟩ := exists_mem_squareVertices_of_isLayers hcv hc.toIsLayers hv₀
  have hsolid : lo.x < hi.x ∧ lo.y < hi.y ∧ lo.z < hi.z := by
    have := hinner t₀ true
    unfold IsBoxCube at this
    omega
  refine ⟨⟨n, G, hpres n G cols rows hrec, cols, rows, S, next, hcv, hrec, Fintype.card ι,
    fun k => sq (e k), fun k => τ (e k), fun k => a (e k), fun k => lev (e k),
    ⟨⟨fun u v => ?_, fun j u v hu hl => ?_, fun j u v hev hu hl hex => ?_⟩, fun k => hc.mem (e k)⟩,
    hsq.comp e.injective, lo, hi, hsolid, fun v hv => ?_, fun k => hinner (e k),
    fun v hv hodd => ?_, hside τ hneg, hside _ hpos⟩, ?_⟩
  · rw [hsum 0 fun t => (τ t : ℤ) * (sq t).boundary u v]
    exact hc.boundary u v
  · rw [hsum j fun t => (τ t : ℤ) * (sq t).boundary u v]
    exact hc.balanced j u v hu fun t ht => by simpa using hl (e.symm t) (by simpa using ht)
  · rw [hsum j fun t => a t * (sq t).boundary u v]
    exact hc.weights j u v hev hu (fun t ht => by simpa using hl (e.symm t) (by simpa using ht))
      (let ⟨k, hk⟩ := hex; ⟨e k, hk⟩)
  · obtain ⟨t, -, ht⟩ := exists_mem_squareVertices_of_isLayers hcv hc.toIsLayers hv
    exact mem_box_of_mem_squareVertices (hinner t) ht
  · obtain ⟨t, -, ht⟩ := exists_mem_squareVertices_of_isLayers hcv hc.toIsLayers hv
    exact ⟨e.symm t, by simpa using Square.isRowEnd_of_vertex _ hodd (mem_squareVertices.1 ht)⟩
  · have hcard : (Finset.univ.filter fun k => lev (e k) = 0).card =
        (Finset.univ.filter fun t => lev t = 0).card :=
      Finset.card_equiv e fun k => by simp
    simp only [LayeredPresentation.doubleGrading, hrec.card_eq]
    push_cast [hcard]
    ring

end FloerLinks.Detection
