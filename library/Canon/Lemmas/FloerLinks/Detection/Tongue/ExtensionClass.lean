/-
Lemmas only: extensions of layouts keep the class of the curve of their first level.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.RefineClass
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineBalanced

/-!
# Extensions keep the class of the curve

An extension of a layout has at level `0` the subdivided squares of level `0` only, so the curve
bounded by its first level is the subdivided curve, and it is in the same class
(`FloerLinks.Detection.HasCurveClass.of_isExtension`).
-/

open scoped Manifold
open Grid.Cubical PolyLink
open FloerLinks.Lattice

namespace FloerLinks.Detection

variable {l M : ℕ} {S S' : Finset Vertex} {next next' : Equiv.Perm Vertex}
  {K K' : Layout} {c₀ : Vertex}

open Classical in
/-- At the axes the chain of the first level of an extension is the subdivided one. -/
theorem sum_level_zero_of_isExtension (hext : K.IsExtension K' M c₀) (hne : K.squares.Nonempty)
    (P : Plane) (x : Vertex) :
    ∑ s ∈ K'.squares.filter (fun s => K'.level s = 0),
        (K'.orientation s : ℤ) * s.boundary x (P.normal.translate x) =
      if OnCoarse M x (sidePlane P true) ∧ OnCoarse M x (sidePlane P false) then
        ∑ s ∈ K.squares.filter (fun s => K.level s = 0), (K.orientation s : ℤ) *
          s.boundary (coarseCube M x) (P.normal.translate (coarseCube M x))
      else 0 := by
  let z : Square → ℤ := fun s =>
    if s ∈ K.squares ∧ K.level s = 0 then (K.orientation s : ℤ) else 0
  have hz : ∀ s', refinedWeight M z s' =
      if s' ∈ K'.squares ∧ K'.level s' = 0 then (K'.orientation s' : ℤ) else 0 := fun s' => by
    by_cases hold : ∃ s ∈ K.squares, IsSubsquare M s s'
    · obtain ⟨s, hs, hsub⟩ := hold
      obtain ⟨hs', hn, hl⟩ := hext.keep s hs s' hsub
      have ho : K'.orientation s' = K.orientation s := by
        have e : s'.negSide 1 = s.negSide 1 := by simp [Square.negSide, hsub.1]
        simp [Layout.orientation, hn, e]
      rw [refinedWeight_eq hext.pos z hsub]
      simp only [z, hs, hs', true_and, hl, ho]
    · have hlev : ¬(s' ∈ K'.squares ∧ K'.level s' = 0) := fun ⟨hs', h0⟩ => by
        obtain ⟨t, ht⟩ := hne
        have := (hext.new s' hs' fun s hs hsub => hold ⟨s, hs, hsub⟩).2 t ht
        omega
      rw [if_neg hlev]
      by_cases hex : ∃ s, IsSubsquare M s s'
      · obtain ⟨s, hsub⟩ := hex
        rw [refinedWeight_eq hext.pos z hsub]
        exact if_neg fun h => hold ⟨s, h.1, hsub⟩
      · exact dif_neg hex
  rw [Finset.sum_congr rfl fun s hs => by
      rw [show (K'.orientation s : ℤ) = refinedWeight M z s from by
        rw [hz, if_pos (Finset.mem_filter.1 hs)]],
    sum_boundary_axis (refinedWeight M z) P x fun s hs => by
      rw [hz] at hs
      exact Finset.mem_filter.2 (by_contra fun hn => hs (by simp [hn])),
    sum_refine_boundary hext.pos]
  refine if_congr Iff.rfl ?_ rfl
  rw [← sum_boundary_axis (F := K.squares.filter fun s => K.level s = 0) z P (coarseCube M x)
    fun s hs => Finset.mem_filter.2 (by_contra fun hn => hs (by simp [z, hn]))]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [z, if_pos (Finset.mem_filter.1 hs)]

/-- The values of the chain of a curve. -/
theorem curveChain_cases (hcv : IsCurve S next) (u v : Vertex) :
    (curveChain S next u v = 1 ↔ u ∈ S ∧ next u = v) ∧
      (curveChain S next u v = -1 ↔ v ∈ S ∧ next v = u) := by
  classical
  have hback : ¬((u ∈ S ∧ next u = v) ∧ (v ∈ S ∧ next v = u)) := by
    rintro ⟨⟨hu, rfl⟩, -, h⟩
    exact hcv.not_back u hu h
  unfold curveChain
  by_cases h₁ : u ∈ S ∧ next u = v <;> by_cases h₂ : v ∈ S ∧ next v = u
  · exact absurd ⟨h₁, h₂⟩ hback
  all_goals simp [h₁, h₂]

/-- **Extensions keep the class of the curve of the first level.** -/
theorem HasCurveClass.of_isExtension {L : Knot.Link 𝓘(ℝ, R3) R3 l}
    (hext : K.IsExtension K' M c₀) (hne : K.squares.Nonempty) (hcv : IsCurve S next)
    (hb : ∀ u v, ∑ s ∈ K.squares.filter (fun s => K.level s = 0),
      (K.orientation s : ℤ) * s.boundary u v = curveChain S next u v)
    (hcv' : IsCurve S' next')
    (hb' : ∀ u v, ∑ s ∈ K'.squares.filter (fun s => K'.level s = 0),
      (K'.orientation s : ℤ) * s.boundary u v = curveChain S' next' u v)
    (h : HasCurveClass S next L) : HasCurveClass S' next' L := by
  classical
  have hM := hext.pos
  have hkey : ∀ P x, curveChain S' next' x (P.normal.translate x) =
      if OnCoarse M x (sidePlane P true) ∧ OnCoarse M x (sidePlane P false) then
        curveChain S next (coarseCube M x) (P.normal.translate (coarseCube M x)) else 0 :=
    fun P x => by
      rw [← hb', sum_level_zero_of_isExtension hext hne, hb]
  -- the fine steps along a coarse axis edge
  have haxis : ∀ (P : Plane) (a : Vertex) (i : ℕ), i < M →
      edgePoint M a (P.normal.translate a) (i + 1) =
          P.normal.translate (edgePoint M a (P.normal.translate a) i) ∧
        curveChain S' next' (edgePoint M a (P.normal.translate a) i)
            (P.normal.translate (edgePoint M a (P.normal.translate a) i)) =
          curveChain S next a (P.normal.translate a) := by
    intro P a i hi
    refine ⟨?_, ?_⟩
    · cases P <;> simp [edgePoint, Plane.normal, Vertex.translate] <;> ring
    have hco : coarseCube M (edgePoint M a (P.normal.translate a) i) = a := by
      obtain ⟨x, y, z⟩ := a
      have h0 := fun c : ℤ => Int.mul_ediv_cancel_left c (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
      have h1 : ∀ c : ℤ, ((M : ℤ) * c + i) / M = c := fun c =>
        ((Int.ediv_emod_unique (show (0 : ℤ) < M by exact_mod_cast hM)).2
          ⟨by ring, Int.natCast_nonneg i, by exact_mod_cast hi⟩).1
      cases P <;> simp [edgePoint, Plane.normal, Vertex.translate, coarseCube, h0, h1]
    have hon : OnCoarse M (edgePoint M a (P.normal.translate a) i) (sidePlane P true) ∧
        OnCoarse M (edgePoint M a (P.normal.translate a) i) (sidePlane P false) := by
      cases P <;>
        simp [edgePoint, Plane.normal, Vertex.translate, OnCoarse, coordinate, sidePlane]
    rw [hkey, if_pos hon, hco]
  have hfwd : ∀ a ∈ S, ∀ j < M, edgePoint M a (next a) j ∈ S' ∧
      next' (edgePoint M a (next a) j) = edgePoint M a (next a) (j + 1) := by
    intro a ha j hj
    obtain ⟨P, hP | hP⟩ := exists_axis_of_adjacent (hcv.adjacent a ha)
    · obtain ⟨e, hc⟩ := haxis P a j hj
      rw [hP, e]
      refine (curveChain_cases hcv' _ _).1.1 ?_
      rw [hc, (curveChain_cases hcv _ _).1]
      exact ⟨ha, hP⟩
    · obtain ⟨e, hc⟩ := haxis P (next a) (M - (j + 1)) (by omega)
      have hrev : ∀ i ≤ M, edgePoint M a (next a) i =
          edgePoint M (next a) (P.normal.translate (next a)) (M - i) := fun i hi => by
        rw [← hP]
        simp only [edgePoint, Nat.cast_sub hi, Vertex.mk.injEq]
        refine ⟨?_, ?_, ?_⟩ <;> ring
      rw [hrev j hj.le, hrev (j + 1) hj, show M - j = M - (j + 1) + 1 by omega, e]
      refine (curveChain_cases hcv' _ _).2.1 ?_
      rw [hc, (curveChain_cases hcv _ _).2]
      exact ⟨hP ▸ ha, hP ▸ rfl⟩
  refine h.refine hM (fun v => ⟨fun hv => ?_, ?_⟩) fun a ha j hj => (hfwd a ha j hj).2
  swap
  · rintro ⟨a, ha, j, hj, rfl⟩
    exact (hfwd a ha j hj).1
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  have hfine : ∀ (P : Plane) (x : Vertex), curveChain S' next' x (P.normal.translate x) ≠ 0 →
      ∃ i < M, x = edgePoint M (coarseCube M x) (P.normal.translate (coarseCube M x)) i ∧
        curveChain S next (coarseCube M x) (P.normal.translate (coarseCube M x)) =
          curveChain S' next' x (P.normal.translate x) := by
    intro P x hx
    rw [hkey] at hx
    split_ifs at hx with hon
    swap
    · exact absurd rfl hx
    rw [hkey, if_pos hon]
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le
      (Int.emod_nonneg (coordinate x P) hM0.ne')
    have hiM : i < M := by
      have := Int.emod_lt_of_pos (coordinate x P) hM0
      omega
    refine ⟨i, hiM, ?_, rfl⟩
    have hd : ∀ c : ℤ, (M : ℤ) ∣ c → (M : ℤ) * (c / M) = c := fun c hc => Int.mul_ediv_cancel' hc
    obtain ⟨x, y, z⟩ := x
    cases P <;> simp [OnCoarse, coordinate, sidePlane] at hon hi <;>
      simp [edgePoint, Plane.normal, Vertex.translate, coarseCube, hd _ hon.1, hd _ hon.2, ← hi,
        Int.mul_ediv_add_emod]
  obtain ⟨P, hP | hP⟩ := exists_axis_of_adjacent (hcv'.adjacent v hv)
  · have h1 := (curveChain_cases hcv' v (P.normal.translate v)).1.2 ⟨hv, hP⟩
    obtain ⟨i, hi, e, hc⟩ := hfine P v (by rw [h1]; decide)
    rw [h1, (curveChain_cases hcv _ _).1] at hc
    exact ⟨_, hc.1, i, hi, hc.2 ▸ e⟩
  · have h1 := (curveChain_cases hcv' (next' v) (P.normal.translate (next' v))).2.2
      ⟨hP ▸ hv, hP ▸ rfl⟩
    obtain ⟨i, hi, e, hc⟩ := hfine P (next' v) (by rw [h1]; decide)
    rw [h1, (curveChain_cases hcv _ _).2] at hc
    refine ⟨_, hc.1, M - (i + 1), by omega, ?_⟩
    rw [hc.2]
    calc v = P.normal.translate (next' v) := hP
      _ = edgePoint M (coarseCube M (next' v))
          (P.normal.translate (coarseCube M (next' v))) (i + 1) := by
        rw [(haxis P _ i hi).1, ← e]
      _ = _ := by
        simp only [edgePoint, Nat.cast_sub (show i + 1 ≤ M by omega), Vertex.mk.injEq]
        refine ⟨?_, ?_, ?_⟩ <;> ring

end FloerLinks.Detection
