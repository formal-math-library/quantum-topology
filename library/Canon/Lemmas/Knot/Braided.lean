/-
Every smooth link is isotopic to a link that winds around the vertical axis.
-/
import Canon.Lemmas.Knot.Polygon.Move
import Canon.Lemmas.PLAlexander.Move

/-!
# Braiding a smooth link

`Knot.Link.exists_isotopic_braided`: every smooth link in `ℝ³` is isotopic to a smooth link all of
whose components have positive angular velocity `x y' - y x'` about the vertical axis.

The link is replaced by an inscribed polygonal link in general position, which is braided by
triangle moves (Alexander's argument, `PolyLink.exists_braided`).  The moves are followed by
piecewise linear paths around the polygonal link; the smooth links near these paths stay in the
isotopy class of the given link, and those near the braided polygonal link wind around the axis.

## Inscribed polygonal links

* `Knot.listCycle l`: the periodic sequence of the members of a list.
* `Knot.realises_polyPath`: the closed polygons through the vertices of a polygonal link, with
  equally spaced break points, realise the polygonal link if they form an injective family; the
  polygonal link is then embedded (`Knot.embedded_of_polyPath`).
* `Knot.Link.exists_realises`: every smooth link in `ℝ³` has a realised embedded polygonal link in
  general position with respect to the vertical axis such that the smooth links near the
  realisation are isotopic to the given link.
-/

open scoped Manifold

open PolyLink

namespace Knot

section Vertices

variable {N : ℕ}

/-- The parameters `2πk/N`, `k : ℤ`, form a periodic set of break points. -/
theorem isBreakSet_vertices (hN : 0 < N) :
    IsBreakSet {x : ℝ | ∃ k : ℤ, x = 2 * Real.pi * k / N} (2 * Real.pi / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨div_pos Real.two_pi_pos hN', ⟨0, 0, by simp⟩, ?_, ?_,
    (isPLPath_polyPath hN fun _ => (0 : ℝ)).1⟩
  · rintro x ⟨k, rfl⟩
    exact ⟨k + N, by push_cast; field_simp⟩
  · rintro x ⟨k, rfl⟩
    exact ⟨k - N, by push_cast; field_simp⟩

/-- The parameters `2πk/N` and `2π(k+1)/N` are consecutive break points. -/
theorem isGap_vertices (hN : 0 < N) (k : ℤ) :
    IsGap {x : ℝ | ∃ k : ℤ, x = 2 * Real.pi * k / N} (2 * Real.pi * k / N)
      (2 * Real.pi * (k + 1) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hπ := Real.two_pi_pos
  refine ⟨⟨k, rfl⟩, ⟨k + 1, by push_cast; ring⟩, ?_, ?_⟩
  · rw [div_lt_div_iff_of_pos_right hN']
    nlinarith
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_exists]
    rintro ⟨h1, h2⟩ m rfl
    rw [div_lt_div_iff_of_pos_right hN'] at h1 h2
    have h3 : (k : ℝ) < m := by nlinarith
    have h4 : (m : ℝ) < k + 1 := by nlinarith
    have h5 : k < m := by exact_mod_cast h3
    have h6 : m < k + 1 := by exact_mod_cast h4
    omega

/-- Two consecutive break points `2πk/N` have consecutive indices. -/
theorem exists_of_isGap_vertices (hN : 0 < N) {a b : ℝ}
    (h : IsGap {x : ℝ | ∃ k : ℤ, x = 2 * Real.pi * k / N} a b) :
    ∃ k : ℤ, a = 2 * Real.pi * k / N ∧ b = 2 * Real.pi * (k + 1) / N := by
  obtain ⟨k, rfl⟩ := h.1
  exact ⟨k, rfl, h.eq_of_left (isGap_vertices hN k)⟩

end Vertices

section Cycle

variable {E : Type*} [Zero E]

/-- The periodic sequence of the members of a list, indexed by the integers (constant `0` for the
empty list). -/
def listCycle (l : List E) (k : ℤ) : E := l.getD (k % l.length).toNat 0

/-- The sequence of the members of a list has the length of the list as a period. -/
theorem listCycle_add_length (l : List E) (k : ℤ) :
    listCycle l (k + l.length) = listCycle l k := by
  unfold listCycle
  rw [Int.add_emod_right]

/-- The first terms of the sequence of a list are its members. -/
theorem listCycle_natCast (l : List E) (m : ℕ) (hm : m < l.length) : listCycle l m = l[m] := by
  unfold listCycle
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hm), Int.toNat_natCast,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]

/-- The term of the sequence of a list after the member of index `m`. -/
theorem listCycle_natCast_add_one (l : List E) (m : ℕ) (hm : m < l.length) :
    listCycle l ((m : ℤ) + 1) = l[(m + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  unfold listCycle
  have h1 : (((m : ℤ) + 1) % (l.length : ℤ)).toNat = (m + 1) % l.length := by
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, ← Int.natCast_mod,
      Int.toNat_natCast]
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)),
    Option.getD_some]

/-- Every term of the sequence of a nonempty list is a member of the list, the next term is the
cyclically next member, and the index differs from the index in the list by a multiple of the
length. -/
theorem exists_listCycle_eq (l : List E) (hl : 0 < l.length) (k : ℤ) :
    ∃ r : ℕ, ∃ hr : r < l.length, listCycle l k = l[r] ∧
      listCycle l (k + 1) = l[(r + 1) % l.length]'(Nat.mod_lt _ hl) ∧
      ∃ m : ℤ, k = r + m * l.length := by
  have hl' : (0 : ℤ) < l.length := by exact_mod_cast hl
  have h0 := Int.emod_nonneg k hl'.ne'
  have h1 := Int.emod_lt_of_pos k hl'
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
  have hrl : r < l.length := by
    rw [hr] at h1
    exact_mod_cast h1
  have hrr : (r : ℤ) % (l.length : ℤ) = r := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hrl)
  refine ⟨r, hrl, ?_, ?_, k / l.length, ?_⟩
  · rw [← listCycle_natCast l r hrl]
    unfold listCycle
    rw [hr, hrr]
  · rw [← listCycle_natCast_add_one l r hrl]
    unfold listCycle
    rw [← Int.emod_add_emod k, hr]
  · have h2 := Int.emod_add_mul_ediv k l.length
    rw [hr] at h2
    linarith

end Cycle

variable {n : ℕ}

/-- **The polygons through the vertices of a polygonal link realise it**, with equally spaced
break points, if all components have the same number `N ≥ 3` of vertices and the polygons form an
injective family. -/
theorem realises_polyPath {N : ℕ} (hN : 3 ≤ N) (P : PolyLink n) (hlen : ∀ i, (P i).length = N)
    (hinj : ∀ i j s t, polyPath N (listCycle (P i)) s = polyPath N (listCycle (P j)) t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Realises P (fun _ => {x : ℝ | ∃ k : ℤ, x = 2 * Real.pi * k / N}) (2 * Real.pi / N)
      fun i => polyPath N (listCycle (P i)) := by
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hπ := Real.pi_pos
  refine ⟨?_, fun i => isBreakSet_vertices hN0, fun i => isPLPath_polyPath hN0 _,
    fun i => periodic_polyPath _ fun k => ?_, fun i e he => ?_, fun i a b hg => ?_,
    fun i a b ha hb hab => (hinj i i a b hab).2⟩
  · rw [div_lt_iff₀ hN']
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  · have h1 := listCycle_add_length (P i) k
    rwa [hlen i] at h1
  · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 he
    have hr' : r < (P i).length := by rwa [length_edgeList] at hr
    refine ⟨_, _, isGap_vertices hN0 r, ?_, ?_⟩
    · show polyPath N (listCycle (P i)) (2 * Real.pi * ((r : ℤ) : ℝ) / N) = _
      rw [polyPath_vertex hN0]
      simp only [edgeList, List.getElem_zip]
      exact listCycle_natCast (P i) r hr'
    · show polyPath N (listCycle (P i)) (2 * Real.pi * (((r : ℤ) : ℝ) + 1) / N) = _
      have h1 : (2 * Real.pi * (((r : ℤ) : ℝ) + 1) / N) =
          2 * Real.pi * (((r : ℤ) + 1 : ℤ) : ℝ) / N := by
        push_cast
        ring
      rw [h1, polyPath_vertex hN0]
      simp only [edgeList, List.getElem_zip, List.getElem_rotate]
      exact listCycle_natCast_add_one (P i) r hr'
  · obtain ⟨k, rfl, rfl⟩ := exists_of_isGap_vertices hN0 hg
    show (polyPath N (listCycle (P i)) (2 * Real.pi * (k : ℝ) / N),
      polyPath N (listCycle (P i)) (2 * Real.pi * ((k : ℝ) + 1) / N)) ∈ _
    have h1 : (2 * Real.pi * ((k : ℝ) + 1) / N) = 2 * Real.pi * ((k + 1 : ℤ) : ℝ) / N := by
      push_cast
      ring
    rw [h1, polyPath_vertex hN0, polyPath_vertex hN0]
    obtain ⟨r, hr, h2, h3, -⟩ := exists_listCycle_eq (P i) (by rw [hlen i]; exact hN0) k
    rw [h2, h3, List.mem_iff_getElem]
    refine ⟨r, by rwa [length_edgeList], ?_⟩
    simp only [edgeList, List.getElem_zip, List.getElem_rotate]

/-- A polygonal link whose polygons form an injective family is embedded. -/
theorem embedded_of_polyPath {N : ℕ} (hN : 3 ≤ N) (P : PolyLink n)
    (hlen : ∀ i, (P i).length = N)
    (hinj : ∀ i j s t, polyPath N (listCycle (P i)) s = polyPath N (listCycle (P j)) t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) : P.Embedded := by
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hπ := Real.pi_pos
  refine (realises_polyPath hN P hlen hinj).embedded hinj (fun i => by rw [hlen i]; exact hN)
    fun i => ?_
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨r, hr⟩ ⟨r', hr'⟩ heq
  simp only at heq
  have h1 : polyPath N (listCycle (P i)) (2 * Real.pi * ((r : ℤ) : ℝ) / N) =
      polyPath N (listCycle (P i)) (2 * Real.pi * ((r' : ℤ) : ℝ) / N) := by
    rw [polyPath_vertex hN0, polyPath_vertex hN0, listCycle_natCast _ r hr,
      listCycle_natCast _ r' hr']
    exact heq
  obtain ⟨-, k, hk⟩ := hinj i i _ _ h1
  have h2 : ((r : ℤ) : ℝ) - ((r' : ℤ) : ℝ) = k * N := by
    field_simp at hk
    nlinarith
  have h3 : (r : ℤ) - (r' : ℤ) = k * N := by exact_mod_cast h2
  rw [hlen i] at hr hr'
  have hk0 : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with h | h
    · have h4 : k ≤ -1 := by omega
      nlinarith
    · have h4 : 1 ≤ k := by omega
      nlinarith
  rw [hk0, zero_mul] at h3
  ext
  simp only
  omega

/-- **Every smooth link has an inscribed polygonal link in general position.**  For a link `L`
in `ℝ³` there is an embedded polygonal link `P`, in general position with respect to the
vertical axis, with a realisation `q` such that every smooth link near `q` is isotopic to `L`. -/
theorem Link.exists_realises (L : Link 𝓘(ℝ, R3) R3 n) :
    ∃ (P : PolyLink n) (B : Fin n → Set ℝ) (γ : ℝ) (q : Fin n → ℝ → R3),
      Realises P B γ q ∧ P.Embedded ∧ P.Generic ∧ NearIso q L := by
  obtain ⟨N₀, ε₁, hε₁, H⟩ := L.exists_nearIso_polyPath
  have hN3 : 3 ≤ max N₀ 3 := le_max_right _ _
  have H' := H (max N₀ 3) (le_max_left _ _)
  generalize max N₀ 3 = N at hN3 H'
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hlen₀ : ∀ i : Fin n,
      (List.ofFn fun k : Fin N => L i (2 * Real.pi * ((k : ℕ) : ℝ) / N)).length = N :=
    fun i => List.length_ofFn
  obtain ⟨P, hPP₀, hgen⟩ := exists_generic_near
    (fun i => List.ofFn fun k : Fin N => L i (2 * Real.pi * ((k : ℕ) : ℝ) / N))
    (fun i => by rw [hlen₀ i]; exact hN3) (div_pos hε₁ hN')
  have hlen : ∀ i, (P i).length = N := fun i => (hPP₀ i).length_eq.trans (hlen₀ i)
  have hclose : ∀ i (k : ℤ), ‖listCycle (P i) k - L i (2 * Real.pi * k / N)‖ ≤ ε₁ / N := by
    intro i k
    obtain ⟨r, hr, h1, -, m, hm⟩ := exists_listCycle_eq (P i) (by rw [hlen i]; exact hN0) k
    have hr₀ : r < (List.ofFn fun k : Fin N => L i (2 * Real.pi * ((k : ℕ) : ℝ) / N)).length := by
      rw [hlen₀ i, ← hlen i]
      exact hr
    have h2 := (hPP₀ i).get hr hr₀
    have h3 : (List.ofFn fun k : Fin N => L i (2 * Real.pi * ((k : ℕ) : ℝ) / N)).get ⟨r, hr₀⟩ =
        L i (2 * Real.pi * k / N) := by
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      have hk : 2 * Real.pi * (k : ℝ) / N = 2 * Real.pi * (r : ℝ) / N + m * (2 * Real.pi) := by
        rw [hm, hlen i]
        push_cast
        field_simp
      rw [hk, (L.periodic i).int_mul m]
    rw [h1, ← h3, ← dist_eq_norm]
    exact h2.1.le
  obtain ⟨hnear, hinj⟩ := H' (fun i => listCycle (P i))
    (fun i k => by
      have h1 := listCycle_add_length (P i) k
      rwa [hlen i] at h1) hclose
  exact ⟨P, _, _, _, realises_polyPath hN3 P hlen hinj, embedded_of_polyPath hN3 P hlen hinj,
    hgen, hnear⟩

/-- **Every smooth link is isotopic to a link winding around the vertical axis.**  For a link `L`
in `ℝ³` there is an isotopic link all of whose components have positive angular velocity
`x y' - y x'` about the vertical axis. -/
theorem Link.exists_isotopic_braided (L : Link 𝓘(ℝ, R3) R3 n) :
    ∃ L' : Link 𝓘(ℝ, R3) R3 n, L.IsotopicB L' ∧
      ∀ i t, 0 < (L' i t) 0 * (deriv (L' i) t) 1 - (L' i t) 1 * (deriv (L' i) t) 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨L, Link.IsotopicB.refl L, fun i => i.elim0⟩
  obtain ⟨P, B, γ, q, hR, hE, hG, hN⟩ := L.exists_realises
  obtain ⟨P', hmoves, -, hpos⟩ := exists_braided P hE hG
  -- the triangle moves are followed by realisations
  have key : ∀ Q : PolyLink n, Relation.ReflTransGen Move P Q →
      Q.Embedded ∧ ∃ B' γ' q', Realises Q B' γ' q' ∧ NearIso q' L := by
    intro Q hQ
    induction hQ with
    | refl => exact ⟨hE, B, γ, q, hR, hN⟩
    | tail _ hm ih =>
      obtain ⟨hEb, Bb, γb, qb, hRb, hNb⟩ := ih
      exact ⟨hm.embedded hEb, hRb.move hEb hm hNb⟩
  obtain ⟨hE', B', γ', q', hR', ρ₁, hρ₁, ε₁, hε₁, hiso⟩ := key P' hmoves
  obtain ⟨ρ₂, hρ₂, ε₂, hε₂, hang⟩ := hR'.exists_pos_angular hpos
  -- a smooth link near the braided polygonal link
  have hinj := hR'.injective hE'
  have hγ' : 0 < γ' := hR'.pos ⟨0, hn⟩
  obtain ⟨L', hL'⟩ := Link.exists_isNear (fun i => hR'.continuous i) hR'.periodic (half_pos hγ')
    hinj (fun i => (hR'.pl i).locDir hγ' hR'.lt_pi fun s t hst => (hinj i i s t hst).2)
    (lt_min hρ₁ hρ₂) (lt_min hε₁ hε₂)
  exact ⟨L', (hiso L' (hL'.mono (min_le_left _ _) (min_le_left _ _))).symm,
    hang L' (hL'.mono (min_le_right _ _) (min_le_right _ _))⟩

end Knot
