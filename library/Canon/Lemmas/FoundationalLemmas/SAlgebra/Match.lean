import Canon.Lemmas.FoundationalLemmas.Hopkins.PowerEquiv
import Canon.AlgebraicTopology.Spectrum.LSpectrum.OperadicSmash

/-!
# Matching the two bracketings of a threefold product

Over a universe every composite `g ∘ (h ⊕ 1)` of elements of `ℒ(2)` is some `g' ∘ (1 ⊕ h')` and
conversely, on the same levels. So the associativity isomorphism of the operadic smash product,
read on points, relates every pair `(g, h)` to some pair `(g', h')` (EKMM, Lemma I.5.4,
Theorem I.5.5).

## Main results

* `FoundationalLemmas.SAlgebra.exists_match_right`, `FoundationalLemmas.SAlgebra.exists_match_left`
* `FoundationalLemmas.SAlgebra.imageLevel_eq_of_match`
-/

universe u

open CategoryTheory CoordinateFree WithLp

noncomputable section

namespace FoundationalLemmas.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

omit [InnerProductSpace ℝ U] in
/-- The norm squared of a pair in `U ⊕ U`. -/
theorem norm_sq_pair (x : PiLp 2 fun _ : Fin 2 => U) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

/-- Over a universe, for every `g` and `h` there are `g'` and `h'` with
`g ∘ (h ⊕ 1) = g' ∘ (1 ⊕ h')` on `U ⊕ U ⊕ U`, and `h'` can be taken to be surjective. -/
theorem exists_match_right [IsUniverse U]
    (g h : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) :
    ∃ g' h' : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U,
      Function.Surjective h'.toLinearIsometry ∧ ∀ a b c : U,
      g (toLp 2 ![h (toLp 2 ![a, b]), c]) = g' (toLp 2 ![a, h' (toLp 2 ![b, c])]) := by
  obtain ⟨e⟩ := Hopkins.nonempty_isometryEquiv_pi (U := U) 2 two_pos
  refine ⟨⟨{
    toFun := fun y => g (toLp 2 ![h (toLp 2 ![y 0, e.symm (y 1) 0]), e.symm (y 1) 1])
    map_add' := fun y z => ?_
    map_smul' := fun r y => ?_
    norm_map' := fun y => ?_ }⟩, ⟨e.toLinearIsometry⟩, e.surjective, fun a b c => ?_⟩
  · rw [← map_add g.toLinearIsometry]
    congr 1
    refine PiLp.ext fun k => ?_
    fin_cases k
    · change h (toLp 2 ![(y + z) 0, e.symm ((y + z) 1) 0]) =
        h (toLp 2 ![y 0, e.symm (y 1) 0]) + h (toLp 2 ![z 0, e.symm (z 1) 0])
      rw [← map_add h.toLinearIsometry]
      congr 1
      refine PiLp.ext fun l => ?_
      fin_cases l
      · rfl
      · change e.symm (y 1 + z 1) 0 = _
        rw [map_add]
        rfl
    · change e.symm (y 1 + z 1) 1 = _
      rw [map_add]
      rfl
  · rw [RingHom.id_apply, ← map_smul g.toLinearIsometry]
    congr 1
    refine PiLp.ext fun k => ?_
    fin_cases k
    · change h (toLp 2 ![(r • y) 0, e.symm ((r • y) 1) 0]) =
        r • h (toLp 2 ![y 0, e.symm (y 1) 0])
      rw [← map_smul h.toLinearIsometry]
      congr 1
      refine PiLp.ext fun l => ?_
      fin_cases l
      · rfl
      · change e.symm (r • y 1) 0 = _
        rw [map_smul]
        rfl
    · change e.symm (r • y 1) 1 = _
      rw [map_smul]
      rfl
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖g.toLinearIsometry (toLp 2 ![h (toLp 2 ![y 0, e.symm (y 1) 0]), e.symm (y 1) 1])‖ ^ 2 =
      ‖y‖ ^ 2
    rw [g.toLinearIsometry.norm_map, norm_sq_pair, norm_sq_pair y]
    change ‖h.toLinearIsometry (toLp 2 ![y 0, e.symm (y 1) 0])‖ ^ 2 + ‖e.symm (y 1) 1‖ ^ 2 = _
    rw [h.toLinearIsometry.norm_map, norm_sq_pair,
      show ‖y 1‖ = ‖e.symm (y 1)‖ from (e.symm.norm_map _).symm, norm_sq_pair (e.symm (y 1))]
    exact add_assoc _ _ _
  · change g _ = g (toLp 2 ![h (toLp 2 ![a, e.symm (e (toLp 2 ![b, c])) 0]),
      e.symm (e (toLp 2 ![b, c])) 1])
    rw [e.symm_apply_apply]
    rfl

/-- Over a universe, for every `g'` and `h'` there are `g` and `h` with
`g ∘ (h ⊕ 1) = g' ∘ (1 ⊕ h')` on `U ⊕ U ⊕ U`, and `h` can be taken to be surjective. -/
theorem exists_match_left [IsUniverse U]
    (g' h' : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) :
    ∃ g h : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U,
      Function.Surjective h.toLinearIsometry ∧ ∀ a b c : U,
      g (toLp 2 ![h (toLp 2 ![a, b]), c]) = g' (toLp 2 ![a, h' (toLp 2 ![b, c])]) := by
  let t := Equiv.swap (0 : Fin 2) 1
  have ht : ∀ (f : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) (x y : U),
      f.permRight t (toLp 2 ![x, y]) = f (toLp 2 ![y, x]) :=
    fun f x y => by
      change f.toLinearIsometry _ = f.toLinearIsometry _
      congr 1
      refine PiLp.ext fun k => ?_
      fin_cases k <;> rfl
  obtain ⟨G, H, hH, hGH⟩ := exists_match_right (g'.permRight t) (h'.permRight t)
  refine ⟨G.permRight t, H.permRight t, fun z => ?_, fun a b c => ?_⟩
  · obtain ⟨y, rfl⟩ := hH z
    refine ⟨toLp 2 ![y 1, y 0], (ht H (y 1) (y 0)).trans (congrArg H.toLinearIsometry ?_)⟩
    refine PiLp.ext fun k => ?_
    fin_cases k <;> rfl
  · rw [ht, ht, ← hGH c b a, ht, ht]

/-- Matching pairs send the same levels to the same level: if `A = h(V₀ ⊕ V₁)` and
`B = h'(V₁ ⊕ V₂)` then `g(A ⊕ V₂) = g'(V₀ ⊕ B)`. -/
theorem imageLevel_eq_of_match {g h g' h' : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U}
    (H : ∀ a b c : U, g (toLp 2 ![h (toLp 2 ![a, b]), c]) = g' (toLp 2 ![a, h' (toLp 2 ![b, c])]))
    {V₀ V₁ V₂ A B : (IndexingSet.univ : IndexingSet U)}
    (hA : A.1 = (IndexingSet.imageLevel h ![V₀, V₁]).1)
    (hB : B.1 = (IndexingSet.imageLevel h' ![V₁, V₂]).1) :
    (IndexingSet.imageLevel g ![A, V₂]).1 = (IndexingSet.imageLevel g' ![V₀, B]).1 := by
  have mem : ∀ (f : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U)
      (X Y : (IndexingSet.univ : IndexingSet U)) (z : U),
      z ∈ (IndexingSet.imageLevel f ![X, Y]).1 ↔
        ∃ x ∈ X.1, ∃ y ∈ Y.1, f (toLp 2 ![x, y]) = z := by
    intro f X Y z
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨_, (w 0).2, _, (w 1).2, ?_⟩
      refine congrArg f.toLinearIsometry (PiLp.ext fun k => ?_)
      fin_cases k <;> rfl
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨toLp 2 ![x, y], ⟨Fin.cons ⟨x, hx⟩ (Fin.cons ⟨y, hy⟩ finZeroElim), ?_⟩, rfl⟩
      refine PiLp.ext fun k => ?_
      fin_cases k <;> rfl
  ext z
  rw [mem, mem]
  constructor
  · rintro ⟨x, hx, c, hc, rfl⟩
    rw [hA, mem] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨a, ha, _, hB.symm ▸ (mem h' V₁ V₂ _).2 ⟨b, hb, c, hc, rfl⟩, (H a b c).symm⟩
  · rintro ⟨a, ha, y, hy, rfl⟩
    rw [hB, mem] at hy
    obtain ⟨b, hb, c, hc, rfl⟩ := hy
    exact ⟨_, hA.symm ▸ (mem h V₀ V₁ _).2 ⟨a, ha, b, hb, rfl⟩, c, hc, H a b c⟩

end FoundationalLemmas.SAlgebra
