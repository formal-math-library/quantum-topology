/-
Link diagrams in grid position and the link diagrams of grids.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareGridEnd
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareNormalise
import Canon.Lemmas.Links2.Proofs.LinkFloer.GridDiagram

/-!
# Link diagrams in grid position

The proofs bring a Heegaard diagram of a link on a torus to grid position
`FloerAnalysis.Link.IsGridPosition`: its basepoints lie at the centres of the squares of a grid, and
they are joined by arcs off the circles of the diagram that run in the rows and the columns.  These
are the diagrams with the basepoints of the official diagram `Published2.LinkFloer.gridDiagram G` of
a grid diagram `G`, and the official diagrams are themselves in grid position.

## Main results

* `Published2.Links.LinkFloerDiagram.isGridPosition_iff`: grid position, by official diagrams.
* `Published2.Links.LinkFloerDiagram.exists_isGridPosition`: official diagrams are in grid position.
-/

open Set Function HeegaardFloer FloerAnalysis.Link
open FloerAnalysis.Grid (squareCentre)

namespace Published2.Links.LinkFloerDiagram

variable {k : ℕ}

/-- The centre of a part of the interval lies inside the interval. -/
theorem half_div_mem_Ioo (j : Fin k) : ((j : ℝ) + 1 / 2) / k ∈ Ioo (0 : ℝ) 1 := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 j.pos
  have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast j.2
  exact ⟨by positivity, (div_lt_one hk).2 (by linarith)⟩

/-- Every angle other than that of the first circle is the angle of a point inside the interval. -/
theorem exists_gridAngle_mem_Ioo {u : Circle} (hu : u ≠ 1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, FloerAnalysis.Grid.gridAngle 1 x = u := by
  obtain ⟨x, hx, hxu⟩ := FloerAnalysis.Grid.exists_gridAngle_eq one_ne_zero u
  rw [Nat.cast_one] at hx
  refine ⟨x, ⟨hx.1.lt_of_ne' fun h => hu ?_, hx.2⟩, hxu⟩
  rw [← hxu, h]
  simp [FloerAnalysis.Grid.gridAngle]

/-- The row of a square of the grid, off the first vertical circle. -/
theorem image_squareChart_row (i j : Fin k) :
    squareChart '' {z | z ∈ unitSquare ∧ z.im * k = (j : ℝ) + 1 / 2} =
      {p | p.2 = (squareCentre k i j).2 ∧ p.1 ≠ 1} := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  ext p
  constructor
  · rintro ⟨z, ⟨hz, hzj⟩, rfl⟩
    refine ⟨?_, fun h => squareChart_notMem_vertical hz
      (FloerAnalysis.Grid.mem_range_vertical.2 (by rw [h]; simp [FloerAnalysis.Grid.gridAngle]))⟩
    rw [squareChart_eq_gridPoint i.pos.ne', hzj]
    rfl
  · rintro ⟨h2, h1⟩
    obtain ⟨x, hx, hxp⟩ := exists_gridAngle_mem_Ioo h1
    refine ⟨⟨x, ((j : ℝ) + 1 / 2) / k⟩, ⟨⟨hx, half_div_mem_Ioo j⟩, div_mul_cancel₀ _ hk⟩,
      Prod.ext ?_ ?_⟩
    · rw [squareChart_eq_gridPoint one_ne_zero, Nat.cast_one, mul_one]
      exact hxp
    · rw [squareChart_eq_gridPoint i.pos.ne', div_mul_cancel₀ _ hk]
      exact h2.symm

/-- The column of a square of the grid, off the first horizontal circle. -/
theorem image_squareChart_column (i j : Fin k) :
    squareChart '' {z | z ∈ unitSquare ∧ z.re * k = (i : ℝ) + 1 / 2} =
      {p | p.1 = (squareCentre k i j).1 ∧ p.2 ≠ 1} := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  ext p
  constructor
  · rintro ⟨z, ⟨hz, hzi⟩, rfl⟩
    refine ⟨?_, fun h => squareChart_notMem_horizontal hz
      (FloerAnalysis.Grid.mem_range_horizontal.2 (by rw [h]; simp [FloerAnalysis.Grid.gridAngle]))⟩
    rw [squareChart_eq_gridPoint i.pos.ne', hzi]
    rfl
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy, hyp⟩ := exists_gridAngle_mem_Ioo h2
    refine ⟨⟨((i : ℝ) + 1 / 2) / k, y⟩, ⟨⟨half_div_mem_Ioo i, hy⟩, div_mul_cancel₀ _ hk⟩,
      Prod.ext ?_ ?_⟩
    · rw [squareChart_eq_gridPoint i.pos.ne', div_mul_cancel₀ _ hk]
      exact h1.symm
    · simp only [squareChart_eq_gridPoint one_ne_zero, Nat.cast_one, mul_one]
      exact hyp

/-- Disjoint segments of the plane are axes. -/
theorem exists_straightAxes {p q : Fin k → ℂ} (hpq : ∀ i, p i ≠ q i)
    (hd : Pairwise fun i j => Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j))) :
    ∃ α : Fin k → ℂ → ℂ, IsAxes p q ∅ α ∧ ∀ i, α i '' axisSeg ⊆ segment ℝ (p i) (q i) := by
  have hseg : ∀ i, (fun z : ℂ => (p i + q i) / 2 + z * ((q i - p i) / 2)) '' axisSeg ⊆
      segment ℝ (p i) (q i) := by
    rintro i _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨(1 - t) / 2, (1 + t) / 2, by linarith [ht.2], by linarith [ht.1], by ring, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring
  refine ⟨_, ⟨fun i => ⟨univ, isDisc_affine (div_ne_zero (sub_ne_zero.2 (hpq i).symm) two_ne_zero),
    subset_univ _⟩, fun i => ?_, fun i => ?_, fun i j hij => (hd hij).mono (hseg i) (hseg j),
    fun i => disjoint_empty _⟩, hseg⟩
  · ring
  · ring

/-- A coordinate that has one value at the ends of a segment has it on the segment. -/
theorem apply_eq_of_mem_segment (f : ℂ →ₗ[ℝ] ℝ) {p q z : ℂ} {c : ℝ} (hp : f p = c) (hq : f q = c)
    (hz : z ∈ segment ℝ p q) : f z = c := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hz
  rw [map_add, map_smul, map_smul, hp, hq, ← add_smul, hab, one_smul]

variable {M : Canon.ClosedOrientedManifold 3} [NeZero k] {P : LinkPointed k}
  {e : P.D.Surface → M.carrier} {ι : AngleTorus → M.carrier} {π χ ρ : Equiv.Perm (Fin k)}
  {ξ η : Fin k → ℂ → P.D.Surface}

/-- **Grid position.** Let the surface of a numbered diagram of a link be identified with the torus
by `φ`.  The diagram is in grid position exactly when its genus is one, the arcs `ξ` and `η` join
its basepoints off its lower and its upper circles, and there is a grid diagram `G` for which the
basepoints are those of the official diagram, with the arcs `ξ` in the rows and the arcs `η` in the
columns. The permutations `χ` and `ρ` number the columns and the rows of the basepoints. -/
theorem isGridPosition_iff (hι : Injective ι) {φ : P.D.Surface → AngleTorus} (hφ : Injective φ)
    (he : ∀ x, ι (φ x) = e x) :
    IsGridPosition P e ι π χ ρ ξ η ↔ P.D.genus = 1 ∧
      IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ ∧
      IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η ∧
      ∃ G : Grid.Diagram k, (∀ i, G.O (χ i) = ρ i ∧ G.X (χ i) = ρ (π i)) ∧
        (∀ i, φ (P.w i) = (LinkFloer.gridDiagram G).w (χ i) ∧
          φ (P.z (π i)) = (LinkFloer.gridDiagram G).z (χ i)) ∧
        ∀ i, φ '' (ξ i '' axisSeg) ⊆
            {p | p.2 = ((LinkFloer.gridDiagram G).w (χ i)).2 ∧ p.1 ≠ 1} ∧
          φ '' (η i '' axisSeg) ⊆
            {p | p.1 = ((LinkFloer.gridDiagram G).w (χ i)).1 ∧ p.2 ≠ 1} := by
  have himg : ∀ (A : Set P.D.Surface) (B : Set AngleTorus), e '' A ⊆ ι '' B ↔ φ '' A ⊆ B := by
    intro A B
    rw [← funext he, ← image_image ι φ A, image_subset_image_iff hι]
  have hpt : ∀ (x : P.D.Surface) (y : AngleTorus), e x = ι y ↔ φ x = y := fun x y =>
    (he x).symm ▸ hι.eq_iff
  constructor
  · intro h
    have hπ : ∀ i, π i ≠ i := fun i hi => by
      obtain ⟨O, hO, hs⟩ := h.lower.isDisc i
      have hwz : P.w i = P.z i := hφ <| hι <| by
        rw [he, he, h.apply_w i]
        have h' := h.apply_z i
        rw [hi] at h'
        exact h'.symm
      have h1 := hO.injOn (hs mem_axisSeg_ends.1) (hs mem_axisSeg_ends.2)
        ((h.lower.left i).trans (hwz.symm.trans (h.lower.right i).symm))
      norm_num at h1
    have hw : ∀ i, φ (P.w i) = squareCentre k (χ i) (ρ (χ.symm (χ i))) := fun i => by
      rw [(hpt _ _).1 (h.apply_w i), Equiv.symm_apply_apply]
    have hz : ∀ i, φ (P.z (π i)) = squareCentre k (χ i) (ρ (π (χ.symm (χ i)))) := fun i => by
      rw [(hpt _ _).1 (h.apply_z i), Equiv.symm_apply_apply]
    refine ⟨h.genus, h.lower, h.upper, ⟨χ.symm.trans ρ, χ.symm.trans (π.trans ρ), fun c hc =>
      hπ _ (ρ.injective hc).symm⟩, fun i => ⟨by simp, by simp⟩, fun i => ⟨hw i, hz i⟩,
      fun i => ⟨?_, ?_⟩⟩
    · show _ ⊆ {p : AngleTorus | p.2 = (squareCentre k (χ i) (ρ (χ.symm (χ i)))).2 ∧ p.1 ≠ 1}
      rw [Equiv.symm_apply_apply, ← image_squareChart_row]
      exact (himg _ _).1 (h.row i)
    · have h1 := (himg _ _).1 (h.col i)
      rwa [image_squareChart_column (χ i) (ρ i)] at h1
  · rintro ⟨hg, hξ, hη, G, hG, hp, hax⟩
    refine ⟨hg, hξ, hη, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [hpt, (hp i).1, ← (hG i).1]
      rfl
    · rw [hpt, (hp i).2, ← (hG i).2]
      rfl
    · rw [himg, image_squareChart_row (χ i), ← (hG i).1]
      exact (hax i).1
    · rw [himg, image_squareChart_column _ (ρ i), ← (hG i).1]
      exact (hax i).2

/-- **Official diagrams are in grid position.** For every grid diagram `G`, the official diagram of
its link is in grid position, when its white dots are numbered by their columns and a black dot has
the number of the white dot in its row. -/
theorem exists_isGridPosition (G : Grid.Diagram k) (ι : AngleTorus → M.carrier) :
    ∃ ξ η : Fin k → ℂ → AngleTorus, IsGridPosition
      { ofLinkDiagram (LinkFloer.gridDiagram G) (Equiv.refl (Fin k)) with
        z := (LinkFloer.gridDiagram G).z ∘ G.O.trans G.X.symm }
      ι ι (G.X.trans G.O.symm) (Equiv.refl (Fin k)) G.O ξ η := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  let c (i j : Fin k) : ℂ := ⟨((i : ℝ) + 1 / 2) / k, ((j : ℝ) + 1 / 2) / k⟩
  have hc : ∀ i j, c i j ∈ unitSquare := fun i j => ⟨half_div_mem_Ioo i, half_div_mem_Ioo j⟩
  have hcc : ∀ i j, squareChart (c i j) = squareCentre k i j := fun i j => squareChart_centre i j
  have hinj : ∀ i j i' j', c i j = c i' j' → i = i' ∧ j = j' := fun i j i' j' h =>
    FloerAnalysis.Grid.squareCentre_inj (by rw [← hcc, ← hcc, h])
  have him : ∀ i i' j, ∀ z ∈ segment ℝ (c i j) (c i' j), z ∈ unitSquare ∧
      z.im * k = (j : ℝ) + 1 / 2 := fun i i' j z hz =>
    ⟨convex_unitSquare.segment_subset (hc i j) (hc i' j) hz, by
      rw [show z.im = ((j : ℝ) + 1 / 2) / k from apply_eq_of_mem_segment Complex.imLm rfl rfl hz,
        div_mul_cancel₀ _ hk]⟩
  have hre : ∀ i j j', ∀ z ∈ segment ℝ (c i j) (c i j'), z ∈ unitSquare ∧
      z.re * k = (i : ℝ) + 1 / 2 := fun i j j' z hz =>
    ⟨convex_unitSquare.segment_subset (hc i j) (hc i j') hz, by
      rw [show z.re = ((i : ℝ) + 1 / 2) / k from apply_eq_of_mem_segment Complex.reLm rfl rfl hz,
        div_mul_cancel₀ _ hk]⟩
  obtain ⟨α, hα, hαs⟩ := exists_straightAxes (p := fun i => c (G.X.symm (G.O i)) (G.O i))
    (q := fun i => c i (G.O i))
    (fun i h => G.O_ne_X i ((Equiv.symm_apply_eq _).1 (hinj _ _ _ _ h).1))
    fun i j hij => disjoint_left.2 fun z hz hz' => hij (G.O.injective (Fin.ext (by
      have h1 := (him _ _ _ z hz).2.symm.trans (him _ _ _ z hz').2
      exact_mod_cast add_right_cancel h1)))
  obtain ⟨β, hβ, hβs⟩ := exists_straightAxes (p := fun i => c i (G.O i))
    (q := fun i => c i (G.X i)) (fun i h => G.O_ne_X i (hinj _ _ _ _ h).2)
    fun i j hij => disjoint_left.2 fun z hz hz' => hij (Fin.ext (by
      have h1 := (hre _ _ _ z hz).2.symm.trans (hre _ _ _ z hz').2
      exact_mod_cast add_right_cancel h1))
  have hα' := fun i z hz => him _ _ _ z (hαs i hz)
  have hβ' := fun i z hz => hre _ _ _ z (hβs i hz)
  have hz : (LinkFloer.gridDiagram G).z ∘ G.O.trans G.X.symm =
      squareChart ∘ fun i => c (G.X.symm (G.O i)) (G.O i) := funext fun i => by
    show squareCentre k (G.X.symm (G.O i)) (G.X (G.X.symm (G.O i))) = squareChart _
    rw [hcc, Equiv.apply_symm_apply]
  have hz' : (LinkFloer.gridDiagram G).z ∘ G.O.trans G.X.symm ∘ G.X.trans G.O.symm =
      squareChart ∘ fun i => c i (G.X i) := funext fun i => by
    show (LinkFloer.gridDiagram G).z (G.X.symm (G.O (G.O.symm (G.X i)))) = squareChart _
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, hcc]
    rfl
  have hw : (LinkFloer.gridDiagram G).w = squareChart ∘ fun i => c i (G.O i) :=
    funext fun i => (hcc i (G.O i)).symm
  refine ⟨fun i => squareChart ∘ α i, fun i => squareChart ∘ β i, rfl, ?_, ?_, fun i => rfl,
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h := isAxes_comp isDisc_squareChart hα (fun i z hz => (hα' i z hz).1)
      (A := ⋃ j, range (FloerAnalysis.Grid.horizontal k j)) fun i => disjoint_left.2 (by
        rintro _ ⟨z, hz, rfl⟩ hm
        obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact natCast_add_half_ne _ _ ((hα' i z hz).2.symm.trans
          ((squareChart_mem_horizontal_iff (hα' i z hz).1).1 hj)))
    rw [← hz, ← hw] at h
    exact h
  · have h := isAxes_comp isDisc_squareChart hβ (fun i z hz => (hβ' i z hz).1)
      (A := ⋃ j, range (FloerAnalysis.Grid.vertical k j)) fun i => disjoint_left.2 (by
        rintro _ ⟨z, hz, rfl⟩ hm
        obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact natCast_add_half_ne _ _ ((hβ' i z hz).2.symm.trans
          ((squareChart_mem_vertical_iff (hβ' i z hz).1).1 hj)))
    rw [← hz', ← hw] at h
    exact h
  · show ι (((LinkFloer.gridDiagram G).z ∘ G.O.trans G.X.symm ∘ G.X.trans G.O.symm) i) =
      ι (squareCentre k i (G.O (G.O.symm (G.X i))))
    rw [hz', Equiv.apply_symm_apply]
    exact congrArg ι (hcc i (G.X i))
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨α i z, hα' i _ ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨β i z, hβ' i _ ⟨z, hz, rfl⟩, rfl⟩, rfl⟩

end Published2.Links.LinkFloerDiagram
