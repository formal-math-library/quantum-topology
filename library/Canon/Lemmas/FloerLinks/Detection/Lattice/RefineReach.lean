/-
Lemmas only: tongues pass at subedges when the lattice is refined.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.MiddleReach
import Canon.Lemmas.FloerLinks.Detection.Lattice.Sampled

/-!
# Passes after refinement

Tongues pass both ways between neighbouring subsquares of one square, and between two squares at
every subedge where they pass at the edge, if the refined curve has the values of the coarse one
on subedges and none elsewhere.  The subsquares at a subedge are the ends of two columns.

## Main results

* `FloerLinks.Lattice.Layout.passes_of_isNextSubsquare`
* `FloerLinks.Lattice.Layout.exists_subedge_passes`
-/

open Grid.Cubical Relation
open FloerLinks.Detection (edgeSign TonguePasses edgeSquare sidePlane boundary_swap
  exists_edgeSquare exists_axis_of_adjacent adjacent_of_boundary_ne_zero edgeSquare_injective)

namespace FloerLinks.Lattice

variable {M : ℕ}

/-- The first end of a subedge of the edge from a vertex along the normal of a plane. -/
def subedgePoint (M : ℕ) (P : Plane) (u : Vertex) (k : ℕ) : Vertex :=
  ⟨M * u.x + k * P.normal.x, M * u.y + k * P.normal.y, M * u.z + k * P.normal.z⟩

/-- A subedge lies on both coarse planes through its edge. -/
theorem onCoarse_subedgePoint (P : Plane) (u : Vertex) (k : ℕ) (q : Bool) :
    OnCoarse M (subedgePoint M P u k) (sidePlane P q) := by
  cases P <;> cases q <;>
    simp [OnCoarse, coordinate, subedgePoint, sidePlane, Plane.normal]

/-- The coarse vertex under a subedge. -/
theorem coarseCube_subedgePoint (P : Plane) (u : Vertex) {k : ℕ} (hk : k < M) :
    coarseCube M (subedgePoint M P u k) = u := by
  have h : ∀ a : ℤ, ((M : ℤ) * a + k) / M = a := fun a =>
    ((Int.ediv_emod_unique (by omega) (r := (k : ℤ))).2 ⟨add_comm _ _, by omega, by omega⟩).1
  have h₀ : ∀ a : ℤ, (M : ℤ) * a / M = a := fun a =>
    Int.mul_ediv_cancel_left a (by omega : (M : ℤ) ≠ 0)
  cases P <;> simp [coarseCube, subedgePoint, Plane.normal, h, h₀]

/-- The squares at a subedge are column ends of those at the edge. -/
theorem exists_columnAt_edgeSquare (P : Plane) (u : Vertex) (q b : Bool) :
    ∃ σ, ∀ k < M,
      edgeSquare P (subedgePoint M P u k) q b = columnAt M (edgeSquare P u q b) σ k 0 := by
  refine ⟨(decide (P = .yz ∨ (P = .xz ∧ q = false)), b), fun k hk => ?_⟩
  have hM : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
  cases P <;> cases q <;> cases b <;>
    simp [edgeSquare, columnAt, subsquareAt, subedgePoint, sidePlane, Detection.backStep,
      Plane.normal, hM] <;> ring

/-- Neighbours in a square are two squares at one edge in one plane. -/
theorem exists_edgeSquare_of_isNextSubsquare {s f g : Square} (h : IsNextSubsquare M s f g) :
    ∃ P a q b, f = edgeSquare P a q b ∧ g = edgeSquare P a q !b := by
  obtain ⟨i, j, i', j', -, -, -, -, rfl, rfl, hij⟩ := h
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases hij with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · refine ⟨(match p with | .xy => Plane.yz | .xz => Plane.yz | .yz => Plane.xz),
      (subsquareAt M ⟨⟨x, y, z⟩, p⟩ i (j + 1)).base,
      (match p with | .xy => false | .xz => true | .yz => false), true, ?_, ?_⟩ <;>
      cases p <;> simp [edgeSquare, subsquareAt, sidePlane, Detection.backStep, Plane.normal] <;>
      ring
  · refine ⟨(match p with | .xy => Plane.yz | .xz => Plane.yz | .yz => Plane.xz),
      (subsquareAt M ⟨⟨x, y, z⟩, p⟩ i (j' + 1)).base,
      (match p with | .xy => false | .xz => true | .yz => false), false, ?_, ?_⟩ <;>
      cases p <;> simp [edgeSquare, subsquareAt, sidePlane, Detection.backStep, Plane.normal] <;>
      ring
  · refine ⟨(match p with | .xy => Plane.xz | .xz => Plane.xy | .yz => Plane.xy),
      (subsquareAt M ⟨⟨x, y, z⟩, p⟩ (i + 1) j).base,
      (match p with | .xy => true | .xz => false | .yz => true), true, ?_, ?_⟩ <;>
      cases p <;> simp [edgeSquare, subsquareAt, sidePlane, Detection.backStep, Plane.normal] <;>
      ring
  · refine ⟨(match p with | .xy => Plane.xz | .xz => Plane.xy | .yz => Plane.xy),
      (subsquareAt M ⟨⟨x, y, z⟩, p⟩ (i' + 1) j).base,
      (match p with | .xy => true | .xz => false | .yz => true), false, ?_, ?_⟩ <;>
      cases p <;> simp [edgeSquare, subsquareAt, sidePlane, Detection.backStep, Plane.normal] <;>
      ring

namespace Layout

variable {L L' : Layout} {S S' : Finset Vertex} {next next' : Equiv.Perm Vertex}

/-- A subsquare with the side of its square has its sign. -/
theorem orientation_subsquare {s s' : Square} (hneg : L'.neg s' = L.neg s)
    (h : IsSubsquare M s s') : L'.orientation s' = L.orientation s := by
  simp [orientation, hneg, Square.negSide, h.1]

/-- **Tongues pass both ways between neighbouring subsquares of a square.** -/
theorem passes_of_isNextSubsquare (hM : 0 < M)
    (hS : ∀ s', s' ∈ L'.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s')
    (hneg : ∀ s ∈ L.sheets, ∀ s', IsSubsquare M s s' → L'.neg s' = L.neg s)
    (hoff : ∀ P a, ¬(OnCoarse M a (sidePlane P true) ∧ OnCoarse M a (sidePlane P false)) →
      curveChain S' next' a (P.normal.translate a) = 0)
    {s f g : Square} (hs : s ∈ L.sheets) (h : IsNextSubsquare M s f g) :
    ∃ hf : f ∈ L'.squares, ∃ hg : g ∈ L'.squares, L'.Passes S' next' ⟨f, hf⟩ ⟨g, hg⟩ := by
  have hfs : IsSubsquare M s f ∧ IsSubsquare M s g := by
    obtain ⟨i, j, i', j', hi, hj, hi', hj', rfl, rfl, -⟩ := h
    exact ⟨(isSubsquare_iff_exists_subsquareAt hM).2 ⟨i, j, hi, hj, rfl⟩,
      (isSubsquare_iff_exists_subsquareAt hM).2 ⟨i', j', hi', hj', rfl⟩⟩
  obtain ⟨P, a, q, b, rfl, rfl⟩ := exists_edgeSquare_of_isNextSubsquare h
  have hnot : ¬OnCoarse M a (sidePlane P !q) := fun hon => by
    have h₁ := ((isSubsquare_edgeSquare_iff hM s q b).1 hfs.1).2
    have h₂ := ((isSubsquare_edgeSquare_iff hM s q (!b)).1 hfs.2).2
    simp only [hon, decide_true, Bool.and_true] at h₁ h₂
    have := edgeSquare_injective (a₁ := (q, b)) (a₂ := (q, !b)) (h₁.symm.trans h₂)
    simp at this
  refine ⟨(hS _).2 ⟨s, hs, hfs.1⟩, (hS _).2 ⟨s, hs, hfs.2⟩, a, P.normal.translate a,
    hoff P a (fun hon => hnot (by cases q; exacts [hon.1, hon.2])), ?_, ?_, ?_⟩
  · simp only [edgeSign, boundary_edgeSquare, ne_eq, mul_eq_zero, Units.ne_zero, false_or]
    cases P <;> cases q <;> cases b <;> simp [Plane.orientation, sidePlane]
  · simp only [edgeSign, boundary_edgeSquare, orientation_subsquare (hneg s hs _ hfs.1) hfs.1,
      orientation_subsquare (hneg s hs _ hfs.2) hfs.2]
    cases q <;> cases b <;> simp
  · intro r hr
    obtain ⟨r, hrL⟩ := r
    simp only [edgeSign] at hr
    have hne : r.boundary a (P.normal.translate a) ≠ 0 := fun e => by
      rw [e, mul_zero] at hr
      simp only [boundary_edgeSquare, zero_eq_mul, Units.ne_zero, false_or] at hr
      cases P <;> cases q <;> cases b <;> simp [Plane.orientation, sidePlane] at hr
    obtain ⟨q', b', rfl⟩ := exists_edgeSquare hne
    obtain ⟨s₁, hs₁, hsub⟩ := (hS _).1 hrL
    have hq : q' = q := by
      by_contra hq
      rw [Bool.eq_not_of_ne hq] at hsub
      exact hnot ((isSubsquare_edgeSquare_iff hM s₁ _ b').1 hsub).1
    subst hq
    by_cases hb : b' = b
    · subst hb; rfl
    · rw [Bool.eq_not_of_ne hb] at hsub hr
      obtain rfl := hsub.eq hM hfs.2
      simp only [boundary_edgeSquare, orientation_subsquare (hneg s₁ hs _ hfs.2) hfs.2,
        orientation_subsquare (hneg s₁ hs _ hfs.1) hfs.1] at hr
      rcases Int.units_eq_one_or (L.orientation s₁) with e | e <;> rw [e] at hr <;>
        cases P <;> cases q' <;> cases b <;> simp [Plane.orientation, sidePlane] at hr

/-- The edge values of subdivided squares at a subedge are those at the edge. -/
theorem edgeSign_subedge {P : Plane} {u : Vertex} {k : ℕ} (hk : k < M) {q b : Bool}
    (hneg : L'.neg (edgeSquare P (subedgePoint M P u k) q b) = L.neg (edgeSquare P u q b)) :
    (L'.orientation (edgeSquare P (subedgePoint M P u k) q b) : ℤ) *
        (edgeSquare P (subedgePoint M P u k) q b).boundary (subedgePoint M P u k)
          (P.normal.translate (subedgePoint M P u k)) =
      (L.orientation (edgeSquare P u q b) : ℤ) *
        (edgeSquare P u q b).boundary u (P.normal.translate u) := by
  have hsub : IsSubsquare M (edgeSquare P u q b) (edgeSquare P (subedgePoint M P u k) q b) :=
    (isSubsquare_edgeSquare_iff (by omega) _ q b).2 ⟨onCoarse_subedgePoint P u k q, by
      simp [coarseCube_subedgePoint P u hk, onCoarse_subedgePoint]⟩
  rw [orientation_subsquare hneg hsub, boundary_edgeSquare, boundary_edgeSquare]

/-- **Where tongues pass at an edge they pass at every subedge.** -/
theorem exists_subedge_passes
    (hS : ∀ s', s' ∈ L'.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s')
    (hneg : ∀ s ∈ L.sheets, ∀ s', IsSubsquare M s s' → L'.neg s' = L.neg s)
    (hsub : ∀ P u k, k < M → curveChain S' next' (subedgePoint M P u k)
      (P.normal.translate (subedgePoint M P u k)) = curveChain S next u (P.normal.translate u))
    {s t : L.squares} (h : L.Passes S next s t) {k : ℕ} (hk : k < M) :
    ∃ σ τ, ∃ f g : L'.squares, (f : Square) = columnAt M s σ k 0 ∧
      (g : Square) = columnAt M t τ k 0 ∧ L'.Passes S' next' f g := by
  obtain ⟨u, v, hc, hsv, htv, honly⟩ := h
  have key : ∀ (P : Plane) (a : Vertex), curveChain S next a (P.normal.translate a) = 0 →
      L.edgeValue s a (P.normal.translate a) ≠ 0 →
      L.edgeValue t a (P.normal.translate a) = -L.edgeValue s a (P.normal.translate a) →
      (∀ r, L.edgeValue r a (P.normal.translate a) = L.edgeValue s a (P.normal.translate a) →
        r = s) →
      ∃ σ τ, ∃ f g : L'.squares, (f : Square) = columnAt M s σ k 0 ∧
        (g : Square) = columnAt M t τ k 0 ∧ L'.Passes S' next' f g := by
    intro P a hc hs ht honly
    simp only [edgeValue, edgeSign] at hs ht
    obtain ⟨q₁, b₁, he₁⟩ := exists_edgeSquare (right_ne_zero_of_mul hs)
    have hne : (t : Square).boundary a (P.normal.translate a) ≠ 0 := fun e => by
      rw [e, mul_zero, zero_eq_neg] at ht
      exact hs ht
    obtain ⟨q₂, b₂, he₂⟩ := exists_edgeSquare hne
    set a' := subedgePoint M P a k with ha'
    have mem : ∀ (x : L.squares) q b, edgeSquare P a q b = x →
        edgeSquare P a' q b ∈ L'.squares ∧ (∃ σ, edgeSquare P a' q b = columnAt M x σ k 0) ∧
          (L'.orientation (edgeSquare P a' q b) : ℤ) *
            (edgeSquare P a' q b).boundary a' (P.normal.translate a') =
              (L.orientation x : ℤ) * (x : Square).boundary a (P.normal.translate a) := by
      intro x q b hx
      obtain ⟨σ, hσ'⟩ := exists_columnAt_edgeSquare (M := M) P a q b
      have hσ := hσ' k hk
      rw [hx] at hσ
      have hx' : IsSubsquare M x (edgeSquare P a' q b) :=
        hσ ▸ isSubsquare_columnAt σ hk (by omega)
      refine ⟨(hS _).2 ⟨x, x.2, hx'⟩, ⟨σ, hσ⟩, ?_⟩
      rw [edgeSign_subedge hk (by rw [hneg _ x.2 _ hx', hx]), hx]
    obtain ⟨hf, ⟨σ, hσ⟩, hfv⟩ := mem s q₁ b₁ he₁
    obtain ⟨hg, ⟨τ, hτ⟩, hgv⟩ := mem t q₂ b₂ he₂
    refine ⟨σ, τ, ⟨_, hf⟩, ⟨_, hg⟩, hσ, hτ, a', P.normal.translate a', (hsub P a k hk).trans hc, ?_,
      ?_, fun r hr => ?_⟩
    · simpa only [edgeSign, hfv] using hs
    · simpa only [edgeSign, hfv, hgv] using ht
    · simp only [edgeSign, hfv] at hr
      have hrne : (r : Square).boundary a' (P.normal.translate a') ≠ 0 := fun e => by
        rw [e, mul_zero] at hr
        exact hs hr.symm
      obtain ⟨q, b, her⟩ := exists_edgeSquare hrne
      obtain ⟨x, hx, hxr⟩ := (hS r).1 r.2
      have hxe : edgeSquare P a q b = x := by
        rw [← her] at hxr
        have := ((isSubsquare_edgeSquare_iff (by omega) x q b).1 hxr).2
        rw [this, coarseCube_subedgePoint P a hk]
        simp [ha', onCoarse_subedgePoint]
      have hv := (mem ⟨x, hx⟩ q b hxe).2.2
      rw [her, hr] at hv
      have hxs := honly ⟨x, hx⟩ (by simpa only [edgeValue, edgeSign] using hv.symm)
      have hqb := edgeSquare_injective (a₁ := (q, b)) (a₂ := (q₁, b₁))
        (show edgeSquare P a q b = edgeSquare P a q₁ b₁ by rw [hxe, he₁, ← hxs])
      simp only [Prod.mk.injEq] at hqb
      exact Subtype.ext (by rw [← her, hqb.1, hqb.2])
  have hadj : Adjacent u v := adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hsv)
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent hadj
  · exact key P u hc hsv htv honly
  · have hswap : ∀ x : L.squares, L.edgeValue x (P.normal.translate v) v =
        -L.edgeValue x v (P.normal.translate v) := fun x => by
      simp [edgeValue, edgeSign, boundary_swap _ v (P.normal.translate v)]
    refine key P v ?_ ?_ ?_ fun r hr => honly r ?_
    · rw [show curveChain S next v (P.normal.translate v) =
        -curveChain S next (P.normal.translate v) v by simp [curveChain], hc, neg_zero]
    · intro e
      apply hsv
      change L.edgeValue s _ _ = 0
      rw [hswap, e, neg_zero]
    · have h' : L.edgeValue t (P.normal.translate v) v = -L.edgeValue s (P.normal.translate v) v :=
        htv
      rw [hswap, hswap] at h'
      omega
    · change L.edgeValue r _ _ = L.edgeValue s _ _
      rw [hswap, hswap, hr]

/-- A square at the curve has a column end at every subedge there, on the refined curve. -/
theorem exists_subedge_start
    (hS : ∀ s', s' ∈ L'.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s')
    (hneg : ∀ s ∈ L.sheets, ∀ s', IsSubsquare M s s' → L'.neg s' = L.neg s)
    (hsub : ∀ P u k, k < M → curveChain S' next' (subedgePoint M P u k)
      (P.normal.translate (subedgePoint M P u k)) = curveChain S next u (P.normal.translate u))
    {s : Square} (hs : s ∈ L.squares)
    (h : ∃ u v, curveChain S next u v ≠ 0 ∧ L.edgeValue ⟨s, hs⟩ u v ≠ 0) :
    ∃ σ, ∀ k < M, ∃ hf : columnAt M s σ k 0 ∈ L'.squares, ∃ u v,
      curveChain S' next' u v ≠ 0 ∧ L'.edgeValue ⟨columnAt M s σ k 0, hf⟩ u v ≠ 0 := by
  obtain ⟨u, v, hc, hv⟩ := h
  have key : ∀ (P : Plane) (a : Vertex), curveChain S next a (P.normal.translate a) ≠ 0 →
      s.boundary a (P.normal.translate a) ≠ 0 →
      ∃ σ, ∀ k < M, ∃ hf : columnAt M s σ k 0 ∈ L'.squares, ∃ u v,
        curveChain S' next' u v ≠ 0 ∧ L'.edgeValue ⟨columnAt M s σ k 0, hf⟩ u v ≠ 0 := by
    intro P a hc hb
    obtain ⟨q, b, rfl⟩ := exists_edgeSquare hb
    obtain ⟨σ, hσ'⟩ := exists_columnAt_edgeSquare (M := M) P a q b
    refine ⟨σ, fun k hk => ?_⟩
    have hσ := hσ' k hk
    have hsq : IsSubsquare M (edgeSquare P a q b) (edgeSquare P (subedgePoint M P a k) q b) :=
      hσ ▸ isSubsquare_columnAt σ hk (by omega)
    refine ⟨(hS _).2 ⟨_, hs, hσ ▸ hsq⟩, subedgePoint M P a k,
      P.normal.translate (subedgePoint M P a k), by rwa [hsub P a k hk], ?_⟩
    simp only [edgeValue, edgeSign, ← hσ]
    rw [edgeSign_subedge (L := L) hk (hneg _ hs _ hsq)]
    exact mul_ne_zero (Units.ne_zero _) hb
  simp only [edgeValue, edgeSign] at hv
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent
    (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hv))
  · exact key P u hc (right_ne_zero_of_mul hv)
  · refine key P v (fun e => hc ?_) fun e => right_ne_zero_of_mul hv ?_
    · rw [show curveChain S next (P.normal.translate v) v =
        -curveChain S next v (P.normal.translate v) by simp [curveChain], e, neg_zero]
    · rw [boundary_swap s v (P.normal.translate v), e, neg_zero]

end Layout

end FloerLinks.Lattice
