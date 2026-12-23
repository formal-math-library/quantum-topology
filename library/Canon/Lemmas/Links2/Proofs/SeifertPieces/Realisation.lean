/-
The strand of each piece in the realisation of the model of a Seifert manifold.
-/
import Canon.Lemmas.Links2.Proofs.SeifertPieces.Framing
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.Realisation

/-!
# The strands of the pieces in the model link

The model link of a Seifert decomposition is realised by the cores of the pieces over discs about
points of a circle. Here the piece `x` is shown to be the component of the strand `strand cs h x`.

## Main result

* `Published2.Links.SeifertPieces.exists_isSeifertModel_strand`
-/

open Canon Function Set

namespace Published2.Links.SeifertPieces

theorem sum_length_getD (cs : List (List ℤ)) :
    ∑ i ∈ Finset.range cs.length, (cs.getD i []).length = cs.flatten.length := by
  rw [← sum_length_get, ← Fin.sum_univ_eq_sum_range fun i => (cs.getD i []).length]
  simp

theorem getD_memberSets {y : ℕ → ℂ} {ρ : ℝ} {len : ℕ → ℕ} {i k : ℕ} (hk : k < len i) :
    ∀ m, i < m → (memberSets y ρ len m).getD ((∑ j ∈ Finset.range i, len j) + k) ∅ =
      memberCore (y i) ρ k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    rw [memberSets_succ]
    rcases (Nat.le_of_lt_succ h).lt_or_eq with hlt | rfl
    · have hle := Finset.sum_le_sum_of_subset (f := len) (Finset.range_subset_range.2 hlt)
      rw [Finset.sum_range_succ] at hle
      rw [List.getD_append _ _ _ _ (by rw [length_memberSets]; omega), getD_memberSets hk m hlt]
    · rw [List.getD_append_right _ _ _ _ (by rw [length_memberSets]; omega), length_memberSets,
        Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map,
        List.getElem_range]

/-- The cores of the pieces realise the model, each at its strand. -/
theorem exists_isSeifertModel_strand (cs : List (List ℤ)) (h : ℕ) :
    ∃ (y : Fin (cs.length + 1 + h) → ℂ) (ρ : ℝ), IsBlockPlacing y ρ ∧
      ∃ (L : SpatialFramedLink) (e : Fin (seifertStrands cs h) ≃ Fin L.numComponents),
        L.IsSeifertModel cs h e ∧ ∀ x, range (L.curve (e (strand cs h x))) = pieceCore y ρ x := by
  set N := cs.length + 1 + h + 1
  obtain ⟨ρ, hy, hray⟩ := exists_radius_blockCentre N
  refine ⟨fun i => blockCentre N i, ρ,
    ⟨hy.pos, fun i j hij => hy.disjoint (i := i.castSucc) (j := j.castSucc)
      (fun e => hij (Fin.castSucc_injective _ e)), fun i => hy.ne_zero i.castSucc,
      fun i => hy.subset_ball i.castSucc⟩, ?_⟩
  set B : List (Set (EuclideanSpace ℝ (Fin 3))) := List.ofFn fun q : Fin (2 * h) =>
    handlePattern (blockCentre N (cs.length + 1 + (q : ℕ) / 2)) ρ
      ⟨(q : ℕ) % 2, Nat.mod_lt _ two_pos⟩
  have hB : ∀ X ∈ B, ∀ v ∈ X, ∃ j : Fin N, cs.length ≤ (j : ℕ) ∧
      SphereThree.firstCoord (toSphereThree v) ∈
        Metric.closedBall (blockCentre N j) (2 * ρ) := by
    intro X hX v hv
    obtain ⟨q, rfl⟩ := List.mem_ofFn.1 hX
    obtain ⟨z, rfl⟩ := hv
    refine ⟨⟨cs.length + 1 + (q : ℕ) / 2, by have := q.isLt; omega⟩,
      by simp only; omega, hy.firstCoord_mem_closedBall ⟨_, _⟩ ?_⟩
    rw [SeifertHandle.placing_apply, norm_mul, norm_inv, Complex.norm_ofNat]
    have hz := SeifertHandle.norm_tube_fst_le ⟨(q : ℕ) % 2, Nat.mod_lt _ two_pos⟩ (z, (0 : ℂ))
    rw [norm_zero, mul_zero, add_zero] at hz
    have hz' : ‖(SeifertHandle.curve ⟨(q : ℕ) % 2, Nat.mod_lt _ two_pos⟩ z).1‖ ≤ 1 := hz
    linarith
  set len : ℕ → ℕ := fun i => (cs.getD i []).length
  have base : (BraidGroup.handlesBraid (2 * h + 1) h 0).IsClosureOn
      fun q => (range roundCircle :: B).getD q ∅ := by
    refine (isClosureOn_handlesBraid (N := N) (s := cs.length + 1) (by omega) hy).congr fun q => ?_
    cases q using Fin.cases with
    | zero => simp
    | succ q => simp [B, List.getD_eq_getElem?_getD]
  have hl : (memberSets (blockCentre N) ρ len cs.length).length = cs.flatten.length := by
    rw [length_memberSets, sum_length_getD]
  have hclos := IsBlockPlacing.isClosureOn_chains (len := len) hy hray (by omega) hB base
    cs.length le_rfl (seifertStrands cs h) (by rw [hl]; rfl)
  rw [hl, ← chainsBraid_eq_claspProd] at hclos
  obtain ⟨F, f, hF, hf, hS⟩ := hclos
  set e : Fin (seifertStrands cs h) ≃ Fin F.numComponents := Equiv.ofBijective f hf
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply F.toLink
    fun i => seifertFraming cs (e.symm i)
  refine ⟨⟨F.toLink, v, hv⟩, e, ⟨⟨F.framing, F.isFraming, hF⟩,
    fun p => (hn _).trans (by rw [e.symm_apply_apply])⟩, fun x => (hS (strand cs h x)).trans ?_⟩
  show (range roundCircle :: (memberSets (blockCentre N) ρ len cs.length ++ B)).getD
    (strand cs h x : Fin (1 + cs.flatten.length + 2 * h)) ∅ = _
  rcases x with u | x | ⟨j, a⟩
  · exact range_roundCircle
  · have hx : (x.2 : ℕ) < (cs.getD x.1 []).length := by simp
    have hlt := Finset.sum_le_sum_of_subset (f := fun i => (cs.getD i []).length)
      (Finset.range_subset_range.2 (show (x.1 : ℕ) + 1 ≤ cs.length from x.1.isLt))
    rw [Finset.sum_range_succ, sum_length_getD] at hlt
    rw [strand_chain, List.getD_cons_succ, List.getD_append _ _ _ _ (by rw [hl]; omega),
      getD_memberSets (len := len) hx _ x.1.isLt]
    simp [pieceCore, memberCore]
  · have hlt : 2 * (j : ℕ) + a < 2 * h := by omega
    have hd : (2 * (j : ℕ) + a) / 2 = j := by omega
    have hm : (⟨(2 * (j : ℕ) + a) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = a :=
      Fin.ext (by simp only; omega)
    rw [strand_handle, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega), hl,
      show cs.flatten.length + 2 * (j : ℕ) + a - cs.flatten.length = 2 * j + a by omega,
      List.getD_eq_getElem _ _ (by simpa [B] using hlt)]
    simp only [B, List.getElem_ofFn, hd, hm, handlePattern]
    simp [pieceCore]

end Published2.Links.SeifertPieces
