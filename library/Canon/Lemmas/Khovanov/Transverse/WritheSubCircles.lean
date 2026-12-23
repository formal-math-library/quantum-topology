/-
The writhe less the number of Seifert circles along transverse moves.
-/
import Canon.Khovanov.TransverseInvariance
import Canon.Lemmas.Diagram.ConjPlanar
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.TriangleOriented
import Canon.Lemmas.Diagram.TriangleSmoothings
import Canon.Lemmas.Khovanov.Transverse.MoveSigns
import Canon.Lemmas.Khovanov.Transverse.SignTransport

/-!
# The writhe less the number of Seifert circles along transverse moves

Each of the moves of `KhovanovB.IsTransverseStepMap` keeps the writhe less the number of Seifert
circles, so two closure diagrams joined by an invariance map of transverse moves have the same
writhe less number of strands.

## Main results

* `KhovanovB.writhe_sub_numCircles_of_stepMap`: one move keeps the number.
* `KhovanovB.writhe_sub_eq_of_invarianceMap`: the number along composites.
-/

open Diagram

namespace KhovanovB

variable {A B : Σ D : PD, D.Orientation}

/-- A relabelling keeps the writhe less the number of Seifert circles. -/
theorem writhe_sub_numCircles_of_relabellingMap {e : HomologyIso A B} (h : IsRelabellingMap e) :
    B.1.writhe B.2 - (B.1.numCircles (B.1.seifertResolution B.2) : ℤ) =
      A.1.writhe A.2 - A.1.numCircles (A.1.seifertResolution A.2) := by
  obtain ⟨f, r, σ, hedge, hover, hout, -⟩ := h
  have hvia : A.1.IsIsoVia B.1 f r := ⟨Fin.equiv_iff_eq.1 ⟨σ⟩, hedge, hover⟩
  refine writhe_sub_numCircles_of_isIsoVia hvia A.2 B.2 fun d => ?_
  obtain ⟨⟨c, k⟩, rfl⟩ := hvia.dartEquiv.surjective d
  rw [hvia.mapOrientation_out, PD.IsIsoVia.dartEquiv_apply]
  exact hout c k

/-- A circle added to a diagram adds a circle to each state. -/
theorem numCircles_eq_add_one_of_eq_addLoop {E F : PD} (h : F = E.addLoop) (s : E.State)
    (t : F.State) (ht : ∀ (k : F.Crossing) (k' : E.Crossing), (k : ℕ) = k' → t k = s k') :
    F.numCircles t = E.numCircles s + 1 := by
  subst h
  obtain rfl : t = s := funext fun k => ht k k rfl
  exact Nat.add_assoc _ _ _ |>.symm

/-- A positive curl adds one to the writhe and one Seifert circle. -/
theorem writhe_sub_numCircles_of_curlPosition {D' : PD} {o' : D'.Orientation} {a : D'.Crossing}
    {o : (D'.resolve a true).Orientation} (hpos : IsCurlPosition D' o' a o)
    (h : D'.resolve a false = (D'.resolve a true).addLoop) :
    D'.writhe o' - (D'.numCircles (D'.seifertResolution o') : ℤ) =
      (D'.resolve a true).writhe o -
        (D'.resolve a true).numCircles ((D'.resolve a true).seifertResolution o) := by
  obtain ⟨-, -, -, ho⟩ := hpos
  have hsa : D'.sign o' a = 1 := PD.sign_eq_one_of_resolve_eq_addLoop h o'
  have hsign : ∀ k : (D'.resolve a true).Crossing,
      (D'.resolve a true).sign o k = D'.sign o' (PD.skip a k) := by
    intro k
    unfold PD.sign
    rw [ho k 0, ho k 1]
    rfl
  have hc : D'.numCircles (D'.seifertResolution o') =
      (D'.resolve a true).numCircles ((D'.resolve a true).seifertResolution o) + 1 := by
    rw [← D'.numCircles_resolve_of_eq (c := a) (b := false) (D'.seifertResolution o')
      (by simp [PD.seifertResolution, hsa])]
    exact numCircles_eq_add_one_of_eq_addLoop h _ _ fun k k' hk => by
      obtain rfl : k = k' := Fin.ext hk
      exact congrArg (fun z : ℤ => decide (z = -1)) (hsign k).symm
  have hw : D'.writhe o' = (D'.resolve a true).writhe o + 1 := by
    rw [PD.writhe_eq_add_sum_of_erased o o' [a] (PD.skip a) (fun _ => 0) (PD.skip_injective a)
      (fun b => by
        rw [List.mem_singleton]
        refine ⟨fun hb x => hb ▸ PD.skip_ne a x, fun hb => ?_⟩
        by_contra hne
        exact hb (PD.unskip a b hne) (PD.skip_unskip a b hne))
      (fun x i => by rw [add_zero]; rfl) (fun x i => by rw [add_zero]; exact (ho x i).symm)]
    simp [hsa]
  rw [hw, hc]
  push_cast
  ring

/-- A bigon between parallel strands keeps the writhe and the number of Seifert circles. -/
theorem writhe_sub_numCircles_of_bigonPosition {D' : PD} {o' : D'.Orientation} {a b : D'.Dart}
    {a' : (D'.resolve b.1 true).Crossing} {o : ((D'.resolve b.1 true).resolve a' false).Orientation}
    (hpos : IsParallelBigonPosition D' o' a b a' o) :
    D'.writhe o' - (D'.numCircles (D'.seifertResolution o') : ℤ) =
      ((D'.resolve b.1 true).resolve a' false).writhe o -
        ((D'.resolve b.1 true).resolve a' false).numCircles
          (((D'.resolve b.1 true).resolve a' false).seifertResolution o) := by
  obtain ⟨hab, hba, hoa, hob, hb, ha, ha', ho, hpar⟩ := hpos
  obtain ⟨hsb, hsa⟩ := PD.sign_of_parallel_bigon o' hab hba hoa hob hpar
  have hskipa : PD.skip b.1 a' = a.1 :=
    Fin.ext (((PD.skip_val b.1 a').trans (if_neg (by omega))).trans (by omega))
  have hk : ∀ k : ((D'.resolve b.1 true).resolve a' false).Crossing,
      ((PD.skip b.1 (PD.skip a' k) : D'.Crossing) : ℕ) = k + 2 := fun k => by
    have hk₁ : ((PD.skip a' k : (D'.resolve b.1 true).Crossing) : ℕ) = k + 1 :=
      (PD.skip_val a' k).trans (if_neg (by omega))
    exact ((PD.skip_val b.1 (PD.skip a' k)).trans (if_neg (by omega))).trans
      (congrArg (· + 1) hk₁)
  have hsign : ∀ k, ((D'.resolve b.1 true).resolve a' false).sign o k =
      D'.sign o' (PD.skip b.1 (PD.skip a' k)) := fun k => by
    have hover : ((D'.resolve b.1 true).resolve a' false).oddOver k =
        D'.oddOver (PD.skip b.1 (PD.skip a' k)) := rfl
    unfold PD.sign
    rw [hover, ho k _ 0 (hk k), ho k _ 1 (hk k)]
  have hc : D'.numCircles (D'.seifertResolution o') =
      ((D'.resolve b.1 true).resolve a' false).numCircles
        (((D'.resolve b.1 true).resolve a' false).seifertResolution o) := by
    rw [← D'.numCircles_resolve_of_eq (c := b.1) (b := true) (D'.seifertResolution o')
      (by simp [PD.seifertResolution, hsb]),
      ← (D'.resolve b.1 true).numCircles_resolve_of_eq (c := a') (b := false)
        (fun x => D'.seifertResolution o' (PD.skip b.1 x))
        (by simp [hskipa, PD.seifertResolution, hsa])]
    exact congrArg _ (funext fun k =>
      congrArg (fun z : ℤ => decide (z = -1)) (hsign k).symm)
  have hw : D'.writhe o' = ((D'.resolve b.1 true).resolve a' false).writhe o := by
    rw [PD.writhe_eq_add_sum_of_erased o o' [b.1, a.1]
      (fun k => PD.skip b.1 (PD.skip a' k)) (fun _ => 0)
      ((PD.skip_injective b.1).comp (PD.skip_injective a'))
      (fun c => by
        rw [List.mem_pair]
        refine ⟨?_, fun hc => ?_⟩
        · rintro (rfl | rfl) x h <;> have := congrArg Fin.val h <;> have := hk x <;> omega
        · by_contra hne
          push Not at hne
          have hne' : PD.unskip b.1 c hne.1 ≠ a' := fun h =>
            hne.2 (by rw [← hskipa, ← h, PD.skip_unskip])
          exact hc (PD.unskip a' _ hne') ((congrArg (PD.skip b.1)
            (PD.skip_unskip a' _ hne')).trans (PD.skip_unskip b.1 c hne.1)))
      (fun x i => by rw [add_zero]; rfl)
      (fun x i => by rw [add_zero]; exact (ho x _ i (hk x)).symm)]
    have hne : b.1 ≠ a.1 := fun h => by have := congrArg Fin.val h; omega
    simp [hne, hsa, hsb]
  rw [hw, hc]

/-- A third move in position keeps the writhe and the number of Seifert circles. -/
theorem writhe_sub_numCircles_of_trianglePosition {D D' : PD} {o : D.Orientation}
    {o' : D'.Orientation} {a b c : D.Crossing} {x y z : D.Dart} {f : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart} (hpos : IsTrianglePosition D o a b c x y z)
    (hΨ : D.IsOmega3At D' x y z f r Ψ)
    (hout : ∀ k i, o'.out (f k, i + r k) = o.out (k, i)) :
    D'.writhe o' - (D'.numCircles (D'.seifertResolution o') : ℤ) =
      D.writhe o - D.numCircles (D.seifertResolution o) := by
  obtain ⟨-, -, -, hx, hyz, hox, hoy, hoz, hc⟩ := hpos
  obtain ⟨hxy, hyz', hxz, e1, e2, e3, -, hover, hΨu, hedge, hl⟩ := hΨ
  have hs : ∀ k, D'.sign o' (f k) = D.sign o k := fun k =>
    PD.sign_eq_of_rotate o o' k (f k) (r k) (fun t => hover (k, t)) fun t => hout k t
  have hp : D.ConjPlanar (D.trianglePerm x y z) :=
    PD.conjPlanar_trianglePerm hxy hyz' hxz e1 e2 e3
  have hvia : (D.conjEdge (D.trianglePerm x y z)).IsIsoVia D' f r := by
    refine ⟨hl.symm, fun k i => ?_, fun k i => hover (k, i)⟩
    have h1 := hedge ((D.trianglePerm x y z).symm (k, i))
    rw [hΨu, hΨu, Equiv.apply_symm_apply] at h1
    rw [D.conjEdge_edge hp]
    exact h1
  have hab : D.sign o a = D.sign o b :=
    PD.sign_eq_sign_of_triangle o e1 e2 e3 hx hyz hox hoy hoz hc
  obtain ⟨t, ht⟩ : ∃ t : D.State, t = D.seifertResolution o := ⟨_, rfl⟩
  have htc : t c = true := by simp [ht, PD.seifertResolution, hc]
  have htab : t a = t b := by simp [ht, PD.seifertResolution, hab]
  have hcirc : (D.conjEdge (D.trianglePerm x y z)).numCircles t = D.numCircles t := by
    cases hb : t b
    · rw [hb] at htab
      rcases hyz with ⟨hy, hz⟩ | ⟨hy, hz⟩
      · have hrot : D.trianglePerm x y z = D.trianglePerm y z x :=
          (D.trianglePerm_rotate hxy hyz' hxz).symm
        exact PD.numCircles_conj_trianglePerm (a := y) (b := z) (c := x) hyz' hxz.symm hxy.symm
          e2 e3 e1 (D.conjEdge (D.trianglePerm x y z)).edge
          (D.conjEdge (D.trianglePerm x y z)).edge_edge
          (D.conjEdge (D.trianglePerm x y z)).edge_ne
          (D.conjEdge (D.trianglePerm x y z)).planar
          (fun d => (D.conjEdge_edge hp d).trans (by rw [hrot])) t
          (by rw [hy, hoy, htab]) (by rw [hz, hoz, htc]; rfl) (by rw [hx, hox, hb]; rfl)
      · have hrot : D.trianglePerm x y z = D.trianglePerm z x y :=
          D.trianglePerm_rotate hxz.symm hxy hyz'.symm
        exact PD.numCircles_conj_trianglePerm (a := z) (b := x) (c := y) hxz.symm hxy hyz'.symm
          e3 e1 e2 (D.conjEdge (D.trianglePerm x y z)).edge
          (D.conjEdge (D.trianglePerm x y z)).edge_edge
          (D.conjEdge (D.trianglePerm x y z)).edge_ne
          (D.conjEdge (D.trianglePerm x y z)).planar
          (fun d => (D.conjEdge_edge hp d).trans (by rw [hrot])) t
          (by rw [hz, hoz, htab]) (by rw [hx, hox, hb]; rfl) (by rw [hy, hoy, htc]; rfl)
    · rw [hb] at htab
      exact PD.numCircles_conj_trianglePerm (a := x) (b := y) (c := z) hxy hyz' hxz e1 e2 e3
        (D.conjEdge (D.trianglePerm x y z)).edge
        (D.conjEdge (D.trianglePerm x y z)).edge_edge
        (D.conjEdge (D.trianglePerm x y z)).edge_ne
        (D.conjEdge (D.trianglePerm x y z)).planar
        (fun d => D.conjEdge_edge hp d) t
        (by rw [hx, hox, hb])
        (by rcases hyz with ⟨hy, -⟩ | ⟨hy, -⟩
            · rw [hy, hoy, htab]; rfl
            · rw [hy, hoy, htc]; rfl)
        (by rcases hyz with ⟨-, hz⟩ | ⟨-, hz⟩
            · rw [hz, hoz, htc]; rfl
            · rw [hz, hoz, htab]; rfl)
  have hnum : D'.numCircles (D'.seifertResolution o') = D.numCircles (D.seifertResolution o) := by
    rw [← ht, ← hcirc, ← hvia.numCircles_eq (D'.seifertResolution o')]
    refine congrArg _ (funext fun k => ?_)
    simp only [ht, PD.seifertResolution, hs]
  rw [hnum]
  refine congrArg (· - _) ?_
  unfold PD.writhe
  rw [← f.sum_comp]
  exact Finset.sum_congr rfl fun k _ => hs k

/-- One transverse move keeps the writhe less the number of Seifert circles. -/
theorem writhe_sub_numCircles_of_stepMap {Φ : HomologyIso A B}
    (h : IsTransverseStepMap Φ) :
    B.1.writhe B.2 - (B.1.numCircles (B.1.seifertResolution B.2) : ℤ) =
      A.1.writhe A.2 - A.1.numCircles (A.1.seifertResolution A.2) := by
  rcases h with h | h | h | h
  · exact writhe_sub_numCircles_of_relabellingMap h
  · obtain ⟨D', o', a, o, hl, μ, -, hpos, -, ρ, ρ', hρ, hρ', -⟩ := h
    have h1 := (writhe_sub_numCircles_of_relabellingMap hρ)
    have h2 := (writhe_sub_numCircles_of_relabellingMap hρ')
    have h3 := writhe_sub_numCircles_of_curlPosition hpos hl
    exact h2.trans (h3.trans h1)
  · obtain ⟨D', o', a, b, a', o, μ, -, hpos, -, ρ, ρ', hρ, hρ', -⟩ := h
    exact (writhe_sub_numCircles_of_relabellingMap hρ').trans
      ((writhe_sub_numCircles_of_bigonPosition hpos).trans (writhe_sub_numCircles_of_relabellingMap hρ))
  · obtain ⟨D, D', o, o', a, b, c, x, y, z, f, r, Ψ, b₁, a₂, μ, -, hpos, hf, hr, hΨ, hout, hb₁, ha₂,
      -, ρ, ρ', hρ, hρ', -⟩ := h
    exact (writhe_sub_numCircles_of_relabellingMap hρ').trans
      ((writhe_sub_numCircles_of_trianglePosition hpos hΨ hout).trans
        (writhe_sub_numCircles_of_relabellingMap hρ))

/-- Closure diagrams joined by an invariance map of transverse moves have equal writhe less
number of strands. -/
theorem writhe_sub_eq_of_invarianceMap {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (m - 1) × Bool)}
    {Φ : ∀ i j : ℤ, homology ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) i j ≃ₗ[ℤ]
      homology ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') i j}
    (h : IsTransverseInvarianceMap w w' Φ) :
    (Braid.closureDiagram w').writhe (Braid.closureOrientation w') - m =
      (Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n := by
  induction h with
  | refl => rfl
  | step _ hg ih =>
    rw [← ih]
    rcases hg with hg | hg
    · have h1 := writhe_sub_numCircles_of_stepMap hg
      simp only [numCircles_seifertResolution_closureDiagram] at h1
      exact h1
    · have h1 := writhe_sub_numCircles_of_stepMap hg
      simp only [numCircles_seifertResolution_closureDiagram] at h1
      exact h1.symm

end KhovanovB
