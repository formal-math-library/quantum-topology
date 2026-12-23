/-
Lemmas only: covered squares without one-sign sectors are a layered chain exact on both sides.
-/
import Canon.Lemmas.FloerLinks.Detection.LayerWeights
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sampled
import Canon.Lemmas.FloerLinks.Detection.Tongue.FlipExact
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sector

/-!
# Covered squares

Where tongues end all vertices of the squares are on the curve, no sector at an odd vertex sees
one sign only and the dual arrows have no cycle.  With the boundary, the balance and the exactness
on the cubes, which pushes keep, the squares are then a layered chain that is exact on both sides
(`FloerLinks.Detection.exists_isLayeredChain_of_covered`).
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace IsExposed SameSector)

variable {ι : Type*} {lo hi : Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}
  {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ}

/-- A cube at an odd vertex where every sector sees both signs reaches a negative side. -/
theorem exists_joined_negative_of_not_seesOneSign (hinner : ∀ t, (sq t).IsInner lo hi)
    (hbox : ∀ t, ∀ v ∈ squareVertices (sq t), ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (hsectors : ∀ v o p, v.level % 2 = 1 → IsExposed (Set.range sq) v o p →
      ¬ SeesOneSign sq τ v o)
    {neg : Square → Bool} {ε : ℤˣ} (hneg : ∀ t, neg (sq t) = (sq t).negSide (ε * τ t))
    (t : ι) (v c : Vertex) (ht : (sq t).IsRowEnd v) (hc : IsBoxCube lo hi c)
    (hcv : HasCorner c v) :
    ∃ t', (sq t').IsRowEnd v ∧
      ReflTransGen (Joined lo hi (Set.range sq) v) c ((sq t').cubeOn (neg (sq t'))) := by
  obtain ⟨-, -, l₁, l₂⟩ := (sq t).level_ends
  have hv : v.level % 2 = 1 := by rcases ht with rfl | rfl <;> assumption
  have hbox' := hbox t v (mem_squareVertices.2 (eq_vertex_of_isRowEnd ht))
  have key : ∀ s ∈ Set.range sq, s.IsRowEnd v → ∃ s' ∈ Set.range sq, s'.IsRowEnd v ∧
      ReflTransGen (Joined lo hi (Set.range sq) v) (s.cubeOn (!neg s)) (s'.cubeOn (neg s')) := by
    rintro s ⟨r, rfl⟩ hr
    obtain ⟨o, hface, -, hcube⟩ := exists_octantFace_eq (eq_vertex_of_isRowEnd hr) (!neg (sq r))
    have hsees := hsectors v o _ hv
      (show octantFace v o (sq r).plane ∈ Set.range sq by rw [hface]; exact Set.mem_range_self r)
    simp only [SeesOneSign, not_exists, not_forall] at hsees
    obtain ⟨o', p, t', hs, ht', hb⟩ := hsees (decide (ε ≠ 1))
    refine ⟨sq t', Set.mem_range_self t', ht' ▸ isRowEnd_octantFace hv o' p, ?_⟩
    have hside : neg (sq t') = o'.side p := by
      rw [hneg t']
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [one_mul]
        revert hb
        cases o'.side p <;> cases (sq t').negSide (τ t') <;> simp
      · rw [neg_one_mul, negSide_neg]
        revert hb
        cases o'.side p <;> cases (sq t').negSide (τ t') <;> simp
    rw [← hcube, hside, ht', Lattice.cubeOn_octantFace]
    exact reflTransGen_joined_of_sameSector hv hbox' hs
  obtain ⟨s', ⟨t', rfl⟩, he, hj⟩ := exists_joined_negative hv (Set.forall_mem_range.2 hinner) key
    (Set.mem_range_self t) ht hc hcv
  exact ⟨t', he, hj⟩

variable [Fintype ι]

/-- **Covered squares are layered chains exact on both sides.** -/
theorem exists_isLayeredChain_of_covered (hinner : ∀ t, (sq t).IsInner lo hi)
    (hbox : ∀ t, ∀ v ∈ squareVertices (sq t), ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (hboundary : ∀ u v, ∑ t ∈ Finset.univ.filter (fun t => lev t = 0), edgeSign sq τ t u v =
      curveChain S next u v)
    (hbalanced : ∀ j u v, curveChain S next u v = 0 →
      (∀ t, lev t < j → (sq t).boundary u v = 0) →
        ∑ t ∈ Finset.univ.filter (fun t => lev t = j), edgeSign sq τ t u v = 0)
    (hcurve : IsCurve S next)
    (hexact : ∀ ε : ℤˣ, ∀ neg : Square → Bool,
      (∀ t, neg (sq t) = (sq t).negSide (ε * τ t)) → ∀ A : Square → ℚ,
      (∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
        IsCubeCoboundary lo hi (Set.range sq) neg A u fun s => s.IsRowEnd b) →
      ∃ G, IsCubeCoboundary lo hi (Set.range sq) neg A G fun _ => True)
    (hcovered : ∀ t, squareVertices (sq t) ⊆ S)
    (hacyclic : ∀ t, ¬ TransGen (IsDualArrow S next sq τ lev) t t)
    (hsectors : ∀ v o p, v.level % 2 = 1 → IsExposed (Set.range sq) v o p →
      ¬ SeesOneSign sq τ v o) :
    ∃ w : ι → ℤ, IsLayeredChain S next sq τ w lev ∧ IsExactSide lo hi sq τ ∧
      IsExactSide lo hi sq (fun t => -τ t) ∧
      (∀ v ∈ S, v.level % 2 = 1 → ∃ t, (sq t).IsRowEnd v) ∧ ∀ v ∈ S, v ∈ box lo hi := by
  obtain ⟨w, hw⟩ := exists_isLayers hboundary hbalanced hacyclic
  have hmem : ∀ v ∈ S, ∃ t, v ∈ squareVertices (sq t) := fun v hv => by
    have hne : curveChain S next v (next v) ≠ 0 := by simp [curveChain, hv, hcurve.not_back v hv]
    rw [← hboundary] at hne
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨t, mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul ht)⟩
  refine ⟨w, ⟨hw, fun t => ?_⟩, fun neg hneg => ?_, fun neg hneg => ?_, fun v hv hodd => ?_,
    fun v hv => ?_⟩
  · exact ⟨hcovered t (mem_squareVertices.2 (.inl rfl)),
      hcovered t (mem_squareVertices.2 (.inr (.inr (.inl rfl)))),
      hcovered t (mem_squareVertices.2 (.inr (.inr (.inr rfl)))),
      hcovered t (mem_squareVertices.2 (.inr (.inl rfl)))⟩
  · exact ⟨exists_joined_negative_of_not_seesOneSign hinner hbox hsectors (ε := 1)
      (by simpa using hneg), hexact 1 neg (by simpa using hneg)⟩
  · exact ⟨exists_joined_negative_of_not_seesOneSign hinner hbox hsectors (ε := -1)
      (by simpa using hneg), hexact (-1) neg (by simpa using hneg)⟩
  · obtain ⟨t, ht⟩ := hmem v hv
    exact ⟨t, Square.isRowEnd_of_vertex _ hodd (mem_squareVertices.1 ht)⟩
  · obtain ⟨t, ht⟩ := hmem v hv
    obtain ⟨h₁, -, h₃, -, h₅, -⟩ := hbox t v ht (false, false, false)
    obtain ⟨-, g₂, -, g₄, -, g₆⟩ := hbox t v ht (true, true, true)
    simp only [Lattice.octantCube, Bool.false_eq_true, if_false, if_true, sub_zero] at *
    rw [mem_box]
    omega

end FloerLinks.Detection
