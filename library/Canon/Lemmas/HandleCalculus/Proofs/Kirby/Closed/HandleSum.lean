/-
Connected sums of copies of the product of a circle and a sphere, and cancellation of one copy.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.CircleSphere
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.SmoothSum
import Canon.Lemmas.TopManifold.PrimeCircleSphere
import Canon.TopManifold.PrimeDecomposition.Proofs.Existence
import Canon.TopManifold.PrimeDecomposition.Proofs.Uniqueness

/-!
# Sums of copies of `S¹ × S²`

By the theorems of Kneser and Milnor a connected sum of `k` copies of `S¹ × S²` is determined by
`k` up to homeomorphism, and a closed manifold with one such copy as a summand is such a sum
exactly when the other summand is one with one copy fewer.

## Main definitions

* `HandleCalculus.IsHandleSum k N`: the manifold `N` is a sum of `k` copies of `S¹ × S²`.

## Main results

* `HandleCalculus.IsHandleSum.nonempty_homeomorph`
* `HandleCalculus.isHandleSum_succ_iff`
-/

noncomputable section

open Set Metric Filter Function Topology TopManifold
open scoped Manifold ContDiff

universe u

namespace HandleCalculus

/-- The product of a circle and a sphere. -/
private abbrev C12 := Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The closed manifold `N` is, as a space, an iterated connected sum of `k` manifolds
homeomorphic to `S¹ × S²`. -/
def IsHandleSum (k : ℕ) (N : Canon.ClosedOrientedManifold 3) : Prop :=
  ∃ (P : OrientedManifold.{0} 3) (L : List (OrientedManifold.{0} 3)), L.length = k ∧
    (∀ A ∈ L, Nonempty (A.carrier ≃ₜ C12)) ∧ IsIteratedConnectedSum L P ∧
    Nonempty (P.carrier ≃ₜ N.carrier)

/-- Sums are carried along homeomorphisms. -/
theorem IsHandleSum.of_homeomorph {k : ℕ} {N N' : Canon.ClosedOrientedManifold 3}
    (h : IsHandleSum k N) (e : N.carrier ≃ₜ N'.carrier) : IsHandleSum k N' := by
  obtain ⟨P, L, hk, hL, hP, ⟨f⟩⟩ := h
  exact ⟨P, L, hk, hL, hP, ⟨f.trans e⟩⟩

/-- The product of a circle and a sphere is not the three-sphere. -/
theorem isEmpty_homeomorph_sphere : IsEmpty (C12 ≃ₜ S3) := by
  refine ⟨fun e => Circle.not_simplyConnectedSpace ?_⟩
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace C12 := e.toHomotopyEquiv.simplyConnectedSpace
  let v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let fst : C(C12, Circle) := ⟨Prod.fst, continuous_fst⟩
  let ι : C(Circle, C12) := ⟨fun u => (u, v), by fun_prop⟩
  refine simply_connected_iff_paths_homotopic.2 ⟨?_, fun x y => ⟨fun p q => ?_⟩⟩
  · exact (show Surjective fst from fun u => ⟨(u, v), rfl⟩).pathConnectedSpace continuous_fst
  · induction p using Quotient.inductionOn with
    | h p =>
      induction q using Quotient.inductionOn with
      | h q =>
        have h : (p.map ι.continuous).Homotopic (q.map ι.continuous) := Quotient.exact
          (Subsingleton.elim (α := Path.Homotopic.Quotient (ι x) (ι y)) ⟦_⟧ ⟦_⟧)
        have h' := h.map fst
        exact Quotient.sound h'

/-- Two sums of lists of products of the same positive length are homeomorphic preserving
orientations. -/
theorem homeomorphic_of_circle_sums : ∀ (L L' : List (OrientedManifold.{u} 3))
    (P P' : OrientedManifold.{u} 3), CompactSpace P.carrier → ConnectedSpace P.carrier →
      CompactSpace P'.carrier → ConnectedSpace P'.carrier → L.length = L'.length → L ≠ [] →
      (∀ A ∈ L ++ L', Nonempty (A.carrier ≃ₜ C12)) → IsIteratedConnectedSum L P →
      IsIteratedConnectedSum L' P' → P.Homeomorphic P'
  | [], _, _, _, _, _, _, _, _, h, _, _, _ => absurd rfl h
  | _ :: _, [], _, _, _, _, _, _, h, _, _, _, _ => nomatch h
  | [A], [A'], P, P', _, _, _, _, _, _, hA, hP, hP' => by
    obtain ⟨Φ⟩ := hA A (by simp)
    obtain ⟨Φ'⟩ := hA A' (by simp)
    exact KneserMilnor.Homeomorphic.trans (KneserMilnor.Homeomorphic.symm hP)
      (KneserMilnor.Homeomorphic.trans (KneserMilnor.homeomorphic_of_circle_prod_sphere Φ Φ') hP')
  | [_], _ :: _ :: _, _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _ :: _, [_], _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | A :: B :: L, A' :: B' :: L', P, P', hc, hconn, hc', hconn', hlen, _, hA, hP, hP' => by
    obtain ⟨K, hK, hsum⟩ := hP
    obtain ⟨K', hK', hsum'⟩ := hP'
    obtain ⟨⟨hAc, hAcc⟩, hKc, hKcc⟩ := KneserMilnor.compactSpace_connectedSpace_summands hsum
    obtain ⟨-, hKc', hKcc'⟩ := KneserMilnor.compactSpace_connectedSpace_summands hsum'
    obtain ⟨Φ⟩ := hA A (by simp)
    obtain ⟨Φ'⟩ := hA A' (by simp)
    have hKK := homeomorphic_of_circle_sums (B :: L) (B' :: L') K K' hKc hKcc hKc' hKcc'
      (by simpa using hlen) (by simp) (fun C hC => hA C (by
        simp only [List.mem_append, List.mem_cons] at hC ⊢
        tauto)) hK hK'
    exact KneserMilnor.homeomorphic_of_isConnectedSum hsum
      (KneserMilnor.isConnectedSum_congr_right (KneserMilnor.isConnectedSum_congr_left hsum'
        (KneserMilnor.homeomorphic_of_circle_prod_sphere Φ' Φ))
        (KneserMilnor.Homeomorphic.symm hKK))

variable {N N' : Canon.ClosedOrientedManifold 3} {k : ℕ}

/-- **Sums of as many copies are homeomorphic.** -/
theorem IsHandleSum.nonempty_homeomorph [ConnectedSpace N.carrier] [ConnectedSpace N'.carrier]
    (h : IsHandleSum k N) (h' : IsHandleSum k N') : Nonempty (N.carrier ≃ₜ N'.carrier) := by
  obtain ⟨P, L, hk, hL, hP, ⟨e⟩⟩ := h
  obtain ⟨P', L', hk', hL', hP', ⟨e'⟩⟩ := h'
  rcases eq_or_ne L [] with rfl | hne
  · obtain rfl : L' = [] := List.length_eq_zero_iff.1 (hk'.trans hk.symm)
    obtain ⟨f⟩ := hP
    obtain ⟨f'⟩ := hP'
    exact ⟨e.symm.trans (f.trans (f'.symm.trans e'))⟩
  · obtain ⟨g, -⟩ := homeomorphic_of_circle_sums L L' P P' e.symm.compactSpace
      (e.symm.surjective.connectedSpace e.symm.continuous) e'.symm.compactSpace
      (e'.symm.surjective.connectedSpace e'.symm.continuous) (hk.trans hk'.symm) hne
      (fun A hA => (List.mem_append.1 hA).elim (hL A) (hL' A)) hP hP'
    exact ⟨e.symm.trans (g.trans e')⟩

/-- An iterated sum with all orientations reversed. -/
theorem isIteratedConnectedSum_reversed : ∀ (L : List (OrientedManifold.{u} 3))
    (P : OrientedManifold.{u} 3), IsIteratedConnectedSum L P →
      IsIteratedConnectedSum (L.map reversed) (reversed P)
  | [], _, h => h
  | [_], _, h => homeomorphic_reversed h
  | _ :: B :: L, _, ⟨K, hK, hsum⟩ =>
    ⟨reversed K, isIteratedConnectedSum_reversed (B :: L) K hK, isConnectedSum_reversed hsum⟩

/-- An iterated sum followed by an oriented homeomorphism. -/
theorem isIteratedConnectedSum_congr : ∀ (L : List (OrientedManifold.{u} 3))
    (P P' : OrientedManifold.{u} 3), IsIteratedConnectedSum L P → P.Homeomorphic P' →
      IsIteratedConnectedSum L P'
  | [], _, _, ⟨e⟩, ⟨g, _⟩ => ⟨g.symm.trans e⟩
  | [_], _, _, h, g => KneserMilnor.Homeomorphic.trans h g
  | _ :: _ :: _, _, _, ⟨K, hK, hsum⟩, g => ⟨K, hK, KneserMilnor.isConnectedSum_congr_target hsum g⟩

/-- A space of a closed manifold is its interior. -/
theorem manifoldInterior_of_homeomorph (P : OrientedManifold.{0} 3)
    (φ : P.carrier ≃ₜ N.carrier) : manifoldInterior 3 P.carrier = univ :=
  eq_univ_of_forall fun z => fun {_} hz => notMem_boundary_of_mem_source
    (φ.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 3)) (φ z))) (by simp) hz

/-- A sum is one for any oriented manifold on a homeomorphic space. -/
theorem IsHandleSum.exists_iterated [ConnectedSpace N.carrier] (h : IsHandleSum k N)
    (Q : OrientedManifold.{0} 3) (φ : Q.carrier ≃ₜ N.carrier) :
    ∃ L : List (OrientedManifold.{0} 3), L.length = k ∧
      (∀ A ∈ L, Nonempty (A.carrier ≃ₜ C12)) ∧ IsIteratedConnectedSum L Q := by
  obtain ⟨P, L, hk, hL, hP, ⟨e⟩⟩ := h
  have : ConnectedSpace P.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  rcases homeomorphic_or_homeomorphic_reversed (A := P) (B := Q) (e.trans φ.symm)
    (manifoldInterior_of_homeomorph P e) (manifoldInterior_of_homeomorph Q φ) with hPQ | hPQ
  · exact ⟨L, hk, hL, isIteratedConnectedSum_congr L P Q hP hPQ⟩
  · exact ⟨L.map reversed, by rw [List.length_map, hk], fun A hA => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hA
      exact hL a ha,
      isIteratedConnectedSum_congr _ _ Q (isIteratedConnectedSum_reversed L P hP) hPQ⟩

/-- Products of a circle and a sphere are among the summands that Milnor's theorem compares. -/
private theorem prime_data {A : OrientedManifold.{0} 3} (e : A.carrier ≃ₜ C12) :
    CompactSpace A.carrier ∧ ConnectedSpace A.carrier ∧ ¬ Nonempty (A.carrier ≃ₜ S3) ∧
      IsPrime A := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  exact ⟨e.symm.compactSpace, e.symm.surjective.connectedSpace e.symm.continuous,
    fun ⟨f⟩ => isEmpty_homeomorph_sphere.false (e.symm.trans f),
    isPrime_of_homeomorph_circle_prod_sphere e⟩

/-- A member of a sum of a manifold without boundary has no boundary. -/
private theorem boundary_eq_empty_of_mem : ∀ (L : List (OrientedManifold.{0} 3))
    (P : OrientedManifold.{0} 3), IsIteratedConnectedSum L P → boundary 3 P.carrier = ∅ →
      ∀ A ∈ L, boundary 3 A.carrier = ∅
  | [], _, _, _, _, h => nomatch h
  | [B], P, ⟨e, _⟩, hP, A, h => by
    rw [List.mem_singleton] at h
    subst h
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have := (mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding x).2 hx
    rw [hP] at this
    exact this
  | B :: C :: L, P, ⟨K, hK, hsum⟩, hP, A, h => by
    obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := KneserMilnor.exists_isSumBy hsum
    have piece : ∀ {D : OrientedManifold.{0} 3} {i : EuclideanSpace ℝ (Fin 3) → D.carrier}
        {j : D.carrier → P.carrier}, IsOpenEmbedding i →
        IsOpenEmbedding (({i 0}ᶜ : Set D.carrier).domRestrict j) → boundary 3 D.carrier = ∅ := by
      intro D i j hi hj
      have := D.isTopologicalManifold.t2Space
      refine eq_empty_of_forall_notMem fun x hx => ?_
      by_cases hx0 : x = i 0
      · exact KneserMilnor.mem_manifoldInterior_of_chart hi 0 (hx0 ▸ hx)
      · have h := (KneserMilnor.mem_manifoldInterior_iff_of_embedding (n := 3)
          isOpen_compl_singleton hj hx0).1 fun {_} hb => by rw [hP] at hb; exact hb
        exact h hx
    rcases List.mem_cons.1 h with rfl | h
    · exact piece hd.chart₁ hd.piece₁
    · exact boundary_eq_empty_of_mem (C :: L) K hK (piece hd.chart₂ hd.piece₂) A h

/-- **One copy of `S¹ × S²` more.**  If `X` is a connected sum of `M` and a manifold homeomorphic
to `S¹ × S²`, and is such a manifold when `M` is a sphere, then `X` is a sum of `k + 1` copies
exactly when `M` is a sum of `k`. -/
theorem isHandleSum_succ_iff {M Q X : Canon.ClosedOrientedManifold 3}
    (hX : Canon.IsOrientedConnectedSum M.orientation Q.orientation X.orientation)
    [ConnectedSpace X.carrier] (hQ : Nonempty (Q.carrier ≃ₜ C12))
    (hsphere : Nonempty (M.carrier ≃ₜ S3) → Nonempty (X.carrier ≃ₜ C12)) (k : ℕ) :
    IsHandleSum (k + 1) X ↔ IsHandleSum k M := by
  obtain ⟨hXt, ⟨oX⟩⟩ := exists_topological X
  let Z : OrientedManifold.{0} 3 := ⟨X.carrier, hXt, oX⟩
  let φ : Z.carrier ≃ₜ X.carrier := Homeomorph.refl _
  obtain ⟨A, B, ⟨eA⟩, ⟨eB⟩, hAB⟩ := exists_isConnectedSum_of_smooth hX Z φ
  obtain ⟨q⟩ := hQ
  have hBC : Nonempty (B.carrier ≃ₜ C12) := ⟨eB.trans q⟩
  have : ConnectedSpace M.carrier := hX.1
  have hAcc : ConnectedSpace A.carrier := eA.symm.surjective.connectedSpace eA.symm.continuous
  have hAc : CompactSpace A.carrier := eA.symm.compactSpace
  by_cases hS : Nonempty (M.carrier ≃ₜ S3)
  · obtain ⟨g⟩ := hsphere hS
    obtain ⟨s⟩ := hS
    have h1 : IsHandleSum 1 X := ⟨Z, [Z], rfl, by simpa using ⟨φ.trans g⟩,
      KneserMilnor.homeomorphic_refl Z, ⟨φ⟩⟩
    have h0 : IsHandleSum 0 M := ⟨A, [], rfl, by simp, ⟨eA.trans s⟩, ⟨eA⟩⟩
    have hone : ∀ l, IsHandleSum l X → l = 1 := fun l hl => by
      obtain ⟨L, hlen, hL, hit⟩ := hl.exists_iterated Z φ
      have hZ := prime_data (A := Z) (φ.trans g)
      rcases eq_or_ne L [] with rfl | hne
      · exact absurd hit hZ.2.2.1
      have : ConnectedSpace Z.carrier := ‹ConnectedSpace X.carrier›
      obtain ⟨σ, -⟩ := isIteratedConnectedSum_unique_proved.2 Z hZ.2.2.1 (fun x hx => by
          rw [show boundary 3 Z.carrier = ∅ from boundary_eq_empty_of_chartedSpace] at hx
          exact hx.elim) L [Z] hne (by simp) (fun P hP => by
          obtain ⟨e⟩ : Nonempty (P.carrier ≃ₜ C12) := by
            rcases List.mem_append.1 hP with h | h
            · exact hL P h
            · rw [List.mem_singleton.1 h]; exact ⟨φ.trans g⟩
          refine ⟨(prime_data e).1, (prime_data e).2.1, (prime_data e).2.2.1, (prime_data e).2.2.2,
            fun x hx => ?_⟩
          have hb : boundary 3 P.carrier = ∅ := by
            rcases List.mem_append.1 hP with h | h
            · exact boundary_eq_empty_of_mem L Z hit boundary_eq_empty_of_chartedSpace P h
            · rw [List.mem_singleton.1 h]; exact boundary_eq_empty_of_chartedSpace
          rw [hb] at hx
          exact hx.elim) hit (KneserMilnor.homeomorphic_refl Z)
      simpa [hlen] using Fintype.card_congr σ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl : k = 0 := by simpa using hone _ h
      exact h0
    · obtain rfl : k = 0 := by
        obtain ⟨L, hlen, hL, hit⟩ := h.exists_iterated A eA
        rcases eq_or_ne L [] with rfl | hne
        · exact hlen.symm
        exfalso
        match L, hne, hL, hit with
        | [C], _, hL, hit =>
          obtain ⟨e⟩ := hL C (by simp)
          obtain ⟨f, -⟩ := hit
          exact (prime_data e).2.2.1 ⟨f.trans (eA.trans s)⟩
        | C :: D :: L, _, hL, ⟨K, _, hsum⟩ =>
          obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := KneserMilnor.exists_isSumBy hsum
          obtain ⟨e⟩ := hL C (by simp)
          have := (prime_data e).2.1
          have := C.isTopologicalManifold.t2Space
          have := K.isTopologicalManifold.t2Space
          obtain ⟨-, hKcc⟩ := KneserMilnor.connectedSpace_summands_of_isConnectedSum hsum
          exact (prime_data e).2.2.1 (KneserMilnor.nonempty_homeomorph_sphere_summands
            (eA.trans s) hd.chart₁ hd.chart₂ hd.piece₁ hd.piece₂ hd.cover hd.meet hd.glue).1
      exact h1
  -- otherwise the decompositions are compared
  have hBA : TopManifold.IsConnectedSum B A Z := KneserMilnor.isConnectedSum_symm hAB
  have hnS : ¬ Nonempty (A.carrier ≃ₜ S3) := fun ⟨f⟩ => hS ⟨eA.symm.trans f⟩
  have hZbd : boundary 3 Z.carrier = ∅ := boundary_eq_empty_of_chartedSpace
  have : ConnectedSpace Z.carrier := ‹ConnectedSpace X.carrier›
  have hnZ : ¬ Nonempty (Z.carrier ≃ₜ S3) := fun ⟨f⟩ => by
    obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := KneserMilnor.exists_isSumBy hAB
    have := A.isTopologicalManifold.t2Space
    have := B.isTopologicalManifold.t2Space
    obtain ⟨eBC⟩ := hBC
    have := (prime_data eBC).2.1
    exact hnS (KneserMilnor.nonempty_homeomorph_sphere_summands f hd.chart₁ hd.chart₂ hd.piece₁
      hd.piece₂ hd.cover hd.meet hd.glue).1
  constructor
  · intro h
    obtain ⟨L, hlen, hL, hit⟩ := h.exists_iterated Z φ
    obtain ⟨LA, hne, hLA, hitA⟩ := exists_isIteratedConnectedSum_isPrime_proved A hnS
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hitB : IsIteratedConnectedSum (B :: a :: l) Z := ⟨A, hitA, hBA⟩
    obtain ⟨σ, hσ⟩ := isIteratedConnectedSum_unique_proved.2 Z hnZ
      (fun x hx => by rw [hZbd] at hx; exact hx.elim) (B :: a :: l) L (by simp)
      (fun e => by rw [e] at hlen; simp at hlen) (fun P hP => by
        have hb : boundary 3 P.carrier = ∅ := by
          rcases List.mem_append.1 hP with h' | h'
          · exact boundary_eq_empty_of_mem _ Z hitB hZbd P h'
          · exact boundary_eq_empty_of_mem _ Z hit hZbd P h'
        have hd : CompactSpace P.carrier ∧ ConnectedSpace P.carrier ∧
            ¬ Nonempty (P.carrier ≃ₜ S3) ∧ IsPrime P := by
          rcases List.mem_append.1 hP with h' | h'
          · rcases List.mem_cons.1 h' with rfl | h'
            · exact hBC.elim prime_data
            · exact hLA P h'
          · exact (hL P h').elim prime_data
        exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, fun x hx => by rw [hb] at hx; exact hx.elim⟩)
      hitB hit
    refine ⟨A, a :: l, ?_, fun P hP => ?_, hitA, ⟨eA⟩⟩
    · have := Fintype.card_congr σ
      simp [hlen] at this
      simp [this]
    · obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_cons_of_mem B hP)
      obtain ⟨f, -⟩ := hσ i
      obtain ⟨g⟩ := hL _ (List.get_mem L (σ i))
      exact ⟨f.trans g⟩
  · intro h
    obtain ⟨L, hlen, hL, hit⟩ := h.exists_iterated A eA
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (fun e : L = [] => hnS (by subst e; exact hit))
    refine ⟨Z, B :: a :: l, by simp [← hlen], fun P hP => ?_, ⟨A, hit, hBA⟩, ⟨φ⟩⟩
    rcases List.mem_cons.1 hP with rfl | hP
    · exact hBC
    · exact hL P hP

end HandleCalculus

end
