/-
Lemmas only: sampled layouts after refinement.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.LayoutFamily
import Canon.Lemmas.FloerLinks.Detection.Refinement.Fields

/-!
# Sampled layouts after refinement

When the lattice is refined and every square of a layout is replaced by its subsquares, with its
negative side and level, the refined family of the squares lists the fine layout.  Closed cubes
pulled back along `coarseCube` fill regions and meet every fine square, and the fields of sampled
chains pass to the refined family, so the fine layout is sampled with the refined curve.

## Main results

* `FloerLinks.Lattice.Layout.range_refinedSquare`: the refined family lists the fine layout.
* `FloerLinks.Lattice.Layout.refine_regions`, `FloerLinks.Lattice.Layout.refine_side`.
* `FloerLinks.Lattice.Layout.IsSampledAt.refine`: refining keeps a layout sampled.
-/

open Grid.Cubical
open FloerLinks.Detection (refinedSquare refinedCurve refinedNext)

namespace FloerLinks.Detection

variable {ι : Type*} {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ} {k : ℕ}
  {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- Three subsquares meet on pieces of edges only, so they stay flat. -/
theorem flat_refined (hsq : Function.Injective sq) (hS : IsCurve S next)
    (h : ∀ u v r r' e, curveChain S next u v = 0 → edgeSign sq τ r u v ≠ 0 →
      edgeSign sq τ r' u v = -edgeSign sq τ r u v → lev r = lev r' →
        edgeSign sq τ e u v ≠ 0 → e ≠ r → e ≠ r' → (sq r).plane = (sq r').plane)
    (u v : Vertex) (r r' e : ι × Fin k × Fin k)
    (hc : curveChain (refinedCurve k S next) (refinedNext k hS) u v = 0)
    (hr : edgeSign (refinedSquare k sq) (fun x => τ x.1) r u v ≠ 0)
    (hr' : edgeSign (refinedSquare k sq) (fun x => τ x.1) r' u v =
      -edgeSign (refinedSquare k sq) (fun x => τ x.1) r u v)
    (hl : lev r.1 = lev r'.1) (he : edgeSign (refinedSquare k sq) (fun x => τ x.1) e u v ≠ 0)
    (hne : e ≠ r) (hne' : e ≠ r') :
    (refinedSquare k sq r).plane = (refinedSquare k sq r').plane := by
  have hr₀ := hr'.trans_ne (neg_ne_zero.2 hr)
  by_cases hp : ∃ a b, IsPiece k a b u v
  · obtain ⟨a, b, hp⟩ := hp
    obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := τ) hp
    rw [curveChain_refined_of_piece hS hp] at hc
    have er := hg₃ r hr
    have er' := hg₃ r' hr₀
    have ee := hg₃ e he
    rw [er', er, hg₂, hg₂] at hr'
    rw [er, hg₂] at hr
    rw [ee, hg₂] at he
    have hplane := h a b r.1 r'.1 e.1 hc hr hr' hl he (fun q => hne (by rw [ee, er, q]))
      fun q => hne' (by rw [ee, er', q])
    exact hplane
  · push Not at hp
    obtain ⟨x, hx, -, -, hall⟩ := exists_opposite_of_not_piece hsq hp hr
    exfalso
    rcases hall e he with q | q
    · exact hne q
    rcases hall r' hr₀ with q' | q'
    · rw [q'] at hr'; omega
    · exact hne' (q.trans q'.symm)

end FloerLinks.Detection

namespace FloerLinks.Lattice.Layout

variable {L L' : Layout} {M : ℕ} {K : Set Vertex}

/-- The refined family of the squares lists the squares of the refined layout. -/
theorem range_refinedSquare (hM : 0 < M)
    (hS : ∀ s', s' ∈ L'.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s') :
    Set.range (refinedSquare M fun t : L.squares => (t : Square)) = L'.sheets := by
  rw [Detection.range_refinedSquare hM, show Set.range (fun t : L.squares => (t : Square)) =
    L.sheets from Subtype.range_coe]
  exact Set.ext fun s' => (hS s').symm

/-- A subsquare of a square with its negative side has its orientation. -/
theorem orientation_eq_of_isSubsquare {s s' : Square} (h : IsSubsquare M s s')
    (hn : L'.neg s' = L.neg s) : L'.orientation s' = L.orientation s := by
  have hs : s'.negSide 1 = s.negSide 1 := by simp [Square.negSide, h.1]
  simp [orientation, hn, hs]

/-- The refined signs are those of the refined layout. -/
theorem orientation_refinedSquare
    (hkeep : ∀ s ∈ L.sheets, ∀ s', IsSubsquare M s s' →
      L'.neg s' = L.neg s ∧ L'.level s' = L.level s)
    (x : L.squares × Fin M × Fin M) :
    L'.orientation (refinedSquare M (fun t : L.squares => (t : Square)) x) =
      L.orientation x.1 :=
  orientation_eq_of_isSubsquare (Detection.isSubsquare_refinedSquare _ x)
    (hkeep _ x.1.2 _ (Detection.isSubsquare_refinedSquare _ x)).1

/-- Closed cubes pulled back fill regions of the refined layout. -/
theorem refine_regions (hM : 0 < M)
    (hS : ∀ s', s' ∈ L'.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s')
    (h : ∀ c c', SameRegion L.sheets c c' → c ∈ K → c' ∈ K) :
    ∀ c c', SameRegion L'.sheets c c' → c ∈ coarseCube M ⁻¹' K → c' ∈ coarseCube M ⁻¹' K :=
  fun _ _ hcc' hc => h _ _ (sameRegion_coarse hM (fun s' hs' => (hS s').2 hs') hcc') hc

/-- Every refined square has a closed side. -/
theorem refine_side (hM : 0 < M)
    (hS : ∀ s', s' ∈ L'.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s')
    (h : ∀ s : L.squares, ∃ up, (s : Square).cubeOn up ∈ K) (s' : L'.squares) :
    ∃ up, (s' : Square).cubeOn up ∈ coarseCube M ⁻¹' K := by
  obtain ⟨s, hs, hsub⟩ := (hS s').1 s'.2
  exact (h ⟨s, hs⟩).imp fun up hup => by
    rw [Set.mem_preimage, hsub.coarseCube_cubeOn hM up]
    exact hup

variable {S : Finset Vertex} {next : Equiv.Perm Vertex}

open Classical in
/-- **Refining keeps a layout sampled**, with the refined curve and the closed cubes pulled back. -/
theorem IsSampledAt.refine (h : L.IsSampledAt K S next) (hreg : L.IsRegular) (hM : 0 < M)
    (hS : ∀ s', s' ∈ L'.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s')
    (hkeep : ∀ s ∈ L.sheets, ∀ s', IsSubsquare M s s' →
      L'.neg s' = L.neg s ∧ L'.level s' = L.level s) :
    L'.IsSampledAt (coarseCube M ⁻¹' K) (refinedCurve M S next) (refinedNext M h.curve) := by
  have hac : ∀ v, IsAcuteAt (Set.range fun t : L.squares => (t : Square)) v := fun v => by
    rw [show Set.range (fun t : L.squares => (t : Square)) = L.sheets from Subtype.range_coe]
    exact hreg.acute v
  have hbd : ∀ u v, ∑ t ∈ Finset.univ.filter (fun t : L.squares => L.level t = 0),
      Detection.edgeSign (fun t : L.squares => (t : Square)) (fun t => L.orientation t) t u v =
        curveChain S next u v := fun u v => by
    rw [← h.boundary u v, Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_coe_sort L.squares fun s =>
      if L.level s = 0 then (L.orientation s : ℤ) * s.boundary u v else 0
  exact IsSampledAt.of_family (refinedSquare M fun t : L.squares => (t : Square))
    (fun x => L.orientation x.1) (fun x => L.level x.1)
    (Detection.refinedSquare_injective hM Subtype.val_injective)
    (range_refinedSquare hM hS) (funext fun x => (orientation_refinedSquare hkeep x).symm)
    (funext fun x => (hkeep _ x.1.2 _ (Detection.isSubsquare_refinedSquare _ x)).2.symm)
    (refine_regions hM hS h.regions) (refine_side hM hS h.side)
    (Detection.isCurve_refined h.curve)
    (Detection.boundary_refined (lev := fun t : L.squares => L.level t) Subtype.val_injective
      h.curve hbd)
    (Detection.knot_refined h.curve h.knot)
    (Detection.edges_refined Subtype.val_injective h.curve h.edges)
    (Detection.flat_refined Subtype.val_injective h.curve h.flat)
    (Detection.free_refined Subtype.val_injective hac h.curve h.edges h.free)
    (Detection.onCurve_refined hac h.curve h.knot fun v hv o p hp => h.onCurve v hv o p (by
      rwa [show Set.range (fun t : L.squares => (t : Square)) = L.sheets from Subtype.range_coe]
        at hp))
    (Detection.reach_refined Subtype.val_injective h.curve h.reach)

end FloerLinks.Lattice.Layout
