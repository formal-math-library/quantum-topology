import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.EulerFormula
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar

/-!
# A code with a kink is planar when it is planar without the kink

A potential of the code without the kink extends to the faces round the kink.

## Main results

* `Published3.Links.KinkPlanar.isPlanar_of_isKink`
-/

open Function Canon Canon.UnorientedDiagram

namespace Published3.Links.KinkPlanar

variable {D D' : UnorientedDiagram} {c : Fin D.numCrossings} {s : Fin 4}
  {e : Fin D'.numCrossings → Fin D.numCrossings}

/-- The four slots of a crossing from `s` on, and how they differ. -/
theorem slot_cases : ∀ s : Fin 4, (∀ r, r = s ∨ r = s + 1 ∨ r = s + 2 ∨ r = s + 3) ∧ s ≠ s + 1 ∧
    s + 2 ≠ s ∧ s + 2 ≠ s + 1 ∧ s + 3 ≠ s ∧ s + 3 ≠ s + 1 ∧ s + 3 ≠ s + 2 ∧ s + 1 + 1 = s + 2 ∧
    s + 2 + 1 = s + 3 ∧ s + 3 + 1 = s := by
  decide

/-- A slot belongs to the erased crossing or to the code that is left. -/
theorem exists_slot (he : D.IsErasure {c} D' e) (x : Fin D.numCrossings × Fin 4) :
    (∃ r, x = (c, r)) ∨ ∃ y, x = Prod.map e id y := by
  by_cases hx : x.1 = c
  · exact .inl ⟨x.2, Prod.ext hx rfl⟩
  · exact .inr (((he.mem_range_map x).2 (by simpa using hx)).imp fun _ => Eq.symm)

/-- No slot of the code that is left belongs to the erased crossing. -/
theorem map_ne (he : D.IsErasure {c} D' e) (y : Fin D'.numCrossings × Fin 4) (r : Fin 4) :
    Prod.map e id y ≠ (c, r) :=
  fun h => he.apply_not_mem y.1 (Finset.mem_singleton.2 (congrArg Prod.fst h))

/-- The outer ends of a kink are joined, or they lie on one edge of the code without the kink. -/
theorem outer_cases (hk : D.IsKink c s) (he : D.IsErasure {c} D' e) :
    D.edge (c, s + 2) = (c, s + 3) ∨
      ∃ y, D.edge (c, s + 2) = Prod.map e id y ∧ D.edge (c, s + 3) = Prod.map e id (D'.edge y) := by
  obtain ⟨hs, -, h₂, h₂', h₃, h₃', -⟩ := slot_cases s
  have hflip {x y} (h : D.edge x = y) : D.edge y = x := by rw [← h, D.edge_edge]
  have hin {r q} (h : D.edge (c, r) = (c, q)) (h0 : r ≠ s) (h1 : r ≠ s + 1) :
      q = s + 2 ∨ q = s + 3 := by
    rcases hs q with rfl | rfl | h | h
    · exact absurd (congrArg Prod.snd ((hflip h).symm.trans hk)) h1
    · exact absurd (congrArg Prod.snd ((hflip h).symm.trans (hflip hk))) h0
    · exact .inl h
    · exact .inr h
  rcases exists_slot he (D.edge (c, s + 2)) with ⟨r, h⟩ | ⟨y, h⟩
  · rcases hin h h₂ h₂' with rfl | rfl
    · exact absurd h (D.edge_ne _)
    · exact .inl h
  · rcases exists_slot he (D.edge (c, s + 3)) with ⟨r, h'⟩ | ⟨y', h'⟩
    · rcases hin h' h₃ h₃' with rfl | rfl
      · exact absurd (h.symm.trans (hflip h')) (map_ne he _ _)
      · exact absurd h' (D.edge_ne _)
    · exact .inr ⟨y, h, by rw [hk.edge_eq he h h', h']⟩

/-- An edge of the code without the kink is an edge of the code with the kink, or it runs through
the kink. -/
theorem edge_cases (hk : D.IsKink c s) (he : D.IsErasure {c} D' e)
    (y : Fin D'.numCrossings × Fin 4) :
    D.edge (Prod.map e id y) = Prod.map e id (D'.edge y) ∨
      D.edge (Prod.map e id y) = (c, s + 2) ∧ D.edge (Prod.map e id (D'.edge y)) = (c, s + 3) ∨
      D.edge (Prod.map e id y) = (c, s + 3) ∧ D.edge (Prod.map e id (D'.edge y)) = (c, s + 2) := by
  have hflip {x y} (h : D.edge x = y) : D.edge y = x := by rw [← h, D.edge_edge]
  rcases exists_slot he (D.edge (Prod.map e id y)) with ⟨r, h⟩ | ⟨y', h⟩
  · rcases (slot_cases s).1 r with rfl | rfl | rfl | rfl
    · exact absurd ((hflip h).symm.trans hk) (map_ne he _ _)
    · exact absurd ((hflip h).symm.trans (hflip hk)) (map_ne he _ _)
    · rcases outer_cases hk he with h' | ⟨y', h', h''⟩
      · exact absurd ((hflip h).symm.trans h') (map_ne he _ _)
      · obtain rfl := he.map_injective ((hflip h).symm.trans h')
        exact .inr (.inl ⟨h, hflip h''⟩)
    · rcases outer_cases hk he with h' | ⟨y', h', h''⟩
      · exact absurd ((hflip h).symm.trans (hflip h')) (map_ne he _ _)
      · obtain rfl := he.map_injective ((hflip h).symm.trans h'')
        exact .inr (.inr ⟨h, by rw [D'.edge_edge, hflip h']⟩)
  · exact .inl (h.trans (congrArg _ (he.edge_eq_of_edge h).symm))

/-- If the code with a kink erased is planar, then so is the code with the kink. -/
theorem isPlanar_of_isKink (hk : D.IsKink c s) (he : D.IsErasure {c} D' e) (h : D'.IsPlanar) :
    D.IsPlanar := by
  obtain ⟨hs, h₁, h₂, h₂', h₃, h₃', h₃'', t₁, t₂, t₃⟩ := slot_cases s
  have hflip {x y} (h : D.edge x = y) : D.edge y = x := by rw [← h, D.edge_edge]
  refine isPlanar_of_exists_potential fun z hz hz' => ?_
  have z₁ : z (c, s + 1) = -z (c, s) := by rw [← hk, hz]
  have z₃ : z (c, s + 3) = -z (c, s + 2) := by
    have := hz' c
    rw [← Equiv.sum_comp (Equiv.addLeft s), Fin.sum_univ_four] at this
    simp only [Equiv.coe_addLeft, add_zero] at this
    linarith
  obtain ⟨ψ, hψ, hψ'⟩ := h.exists_potential (z := fun y => z (Prod.map e id y)) (fun y => by
    have hy := hz (Prod.map e id y)
    have hy' := hz (Prod.map e id (D'.edge y))
    rcases edge_cases hk he y with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [← h, hy]
    · rw [h] at hy; rw [h'] at hy'; linarith
    · rw [h] at hy; rw [h'] at hy'; linarith) fun a => hz' (e a)
  -- the value on one side of the strand that carries the kink
  obtain ⟨α, hα⟩ : ∃ α, ∀ y, D.edge (c, s + 3) = Prod.map e id y → ψ y = α := by
    rcases outer_cases hk he with h | ⟨y, -, h⟩
    · exact ⟨0, fun y h' => absurd (h'.symm.trans (hflip h)) (map_ne he _ _)⟩
    · exact ⟨_, fun y' h' => congrArg ψ (he.map_injective (h'.symm.trans h))⟩
  let φ (x : Fin D.numCrossings × Fin 4) : ℝ := if x.1 = c then
    if x.2 = s + 1 then α + z (c, s) else if x.2 = s + 3 then α + z (c, s + 2) else α
    else extend (Prod.map e id) ψ 0 x
  have hφ (y) : φ (Prod.map e id y) = ψ y := by
    rw [← he.map_injective.extend_apply ψ 0 y]
    exact if_neg fun h => he.apply_not_mem _ (Finset.mem_singleton.2 h)
  have φ₀ : φ (c, s) = α := by simp [φ, h₁, h₃.symm]
  have φ₁ : φ (c, s + 1) = α + z (c, s) := by simp [φ]
  have φ₂ : φ (c, s + 2) = α := by simp [φ, h₂', h₃''.symm]
  have φ₃ : φ (c, s + 3) = α + z (c, s + 2) := by simp [φ, h₃']
  have ht (r) : D.turn (c, r) = (c, r + 1) := rfl
  have ht' (y) : D.turn (Prod.map e id y) = Prod.map e id (D'.turn y) := rfl
  have key (x) : φ (D.turn (D.edge x)) = φ x ∧ φ (D.edge x) - φ x = z x := by
    rcases exists_slot he x with ⟨r, rfl⟩ | ⟨y, rfl⟩
    · rcases hs r with rfl | rfl | rfl | rfl
      · rw [hk, ht, t₁, φ₀, φ₁, φ₂]
        exact ⟨rfl, by ring⟩
      · rw [hflip hk, ht, φ₀, φ₁, z₁]
        exact ⟨rfl, by ring⟩
      · rcases outer_cases hk he with h | ⟨y, h, h'⟩
        · rw [h, ht, t₃, φ₀, φ₂, φ₃]
          exact ⟨rfl, by ring⟩
        · have := hψ (D'.edge y)
          rw [D'.edge_edge] at this
          rw [h, ht', hφ, hφ, φ₂, this, hα _ h']
          have := hψ' y
          rw [hα _ h', ← h, hz] at this
          exact ⟨rfl, by linarith⟩
      · rcases outer_cases hk he with h | ⟨y, h, h'⟩
        · rw [hflip h, ht, t₂, φ₂, φ₃, z₃]
          exact ⟨rfl, by ring⟩
        · have := hψ' y
          rw [hα _ h', ← h, hz] at this
          rw [h', ht', hφ, hφ, φ₃, hψ, hα _ h', z₃]
          exact ⟨by linarith, by ring⟩
    · rcases edge_cases hk he y with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h, ht', hφ, hφ, hφ]
        exact ⟨hψ y, hψ' y⟩
      · have := hψ' y
        rw [hα _ (hflip h')] at this
        have hy := hz (Prod.map e id y)
        rw [h] at hy
        rw [h, ht, t₂, hφ, φ₂, φ₃]
        exact ⟨by linarith, this⟩
      · have hy := hz (Prod.map e id y)
        rw [h] at hy
        rw [h, ht, t₃, hφ, φ₀, φ₃, hα _ (hflip h)]
        exact ⟨rfl, by linarith⟩
  exact ⟨φ, fun x => (key x).1, fun x => (key x).2⟩

end Published3.Links.KinkPlanar
