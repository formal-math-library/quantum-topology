import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.SphereLinkingNumber

/-!
# The linking matrix of a plumbing link

Two components of a chained link of unknots are linked once if their vertices are joined by an
edge, and not at all otherwise.  As the graph is a tree, the signs of the linking numbers come from
an orientation of the components, so the linking matrix of a plumbing link is that of its weighted
tree up to the signs of rows and columns.

## Main results

* `FurtherTheory.exists_signs_of_isChainedLink`: the linking numbers of a chained link.
* `FurtherTheory.exists_signs_of_isPlumbingLink`: the linking matrix of a plumbing link.
-/

open Metric Knot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {n : ℕ}

/-- The image of a knot is the range of its parametrisation. -/
theorem carrier_knot {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (K : Link (𝓡 3) M 1) : K.carrier = Set.range (K 0) := by
  ext x
  simp [Link.carrier]

/-- Two links with two components and one image have linking numbers that agree up to sign. -/
theorem natAbs_sphereLinkingNumber_congr
    {P Q : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h0 : Set.range (P 0) = Set.range (Q 0)) (h1 : Set.range (P 1) = Set.range (Q 1)) :
    (P.sphereLinkingNumber 0 1).natAbs = (Q.sphereLinkingNumber 0 1).natAbs := by
  have hc : ∀ R : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      R.carrier = Set.range (R 0) ∪ Set.range (R 1) := fun R => by
    ext x
    simp [Link.carrier, Fin.exists_fin_two]
  obtain ⟨σ, ε, hiso⟩ := Link.unorientedEquivalent_of_carrier_eq_sphere P Q
    (by rw [hc, hc, h0, h1])
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hs : P.sphereLinkingNumber (σ 0) (σ 1) = P.sphereLinkingNumber 0 1 := by
    obtain ⟨e, e'⟩ | ⟨e, e'⟩ : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 := by omega
    · rw [e, e']
    · rw [e, e', P.sphereLinkingNumber_symm 1 0]
  rw [← hiso.sphereLinkingNumber_eq, Link.sphereLinkingNumber_reorient,
    Link.sphereLinkingNumber_reindex, hs, Int.natAbs_mul, Int.natAbs_mul]
  cases ε 0 <;> cases ε 1 <;> simp

/-- The meridian circle of the component `j` links that component once and no other component. -/
theorem natAbs_sphereLinkingNumber_of_range_eq_meridian {m : ℕ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Tube K) (a j : Fin m)
    {P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h0 : Set.range (P 0) = Set.range (K a))
    (h1 : Set.range (P 1) = Set.range ((T.meridian j) 0)) :
    (P.sphereLinkingNumber 0 1).natAbs = if a = j then 1 else 0 := by
  rcases eq_or_ne a j with rfl | h
  · rw [if_pos rfl, natAbs_sphereLinkingNumber_congr (Q := T.meridianPair a) h0 h1]
    rcases lt_or_gt_of_ne (T.frameDet_ne_zero a (0, 0)) with h | h
    · rw [T.sphereLinkingNumber_meridianPair_of_frameDet_neg a h]; rfl
    · rw [T.sphereLinkingNumber_meridianPair_of_frameDet_pos a h]; rfl
  rw [if_neg h]
  have key : ∀ s t, K a s ≠ T.meridian j 0 t := fun s t e => by
    change K a s = T j (0, Complex.exp (t * Complex.I)) at e
    rw [← T.core] at e
    exact Complex.exp_ne_zero _ (T.injective e).2.1.symm
  let Q : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
    { toFun := ![K a, T.meridian j 0]
      contMDiff' := Fin.forall_fin_two.2 ⟨K.contMDiff a, (T.meridian j).contMDiff 0⟩
      periodic' := Fin.forall_fin_two.2 ⟨K.periodic a, (T.meridian j).periodic 0⟩
      mfderiv_ne_zero' := Fin.forall_fin_two.2
        ⟨K.mfderiv_ne_zero a, (T.meridian j).mfderiv_ne_zero 0⟩
      injective' := fun i i' s t e => by
        fin_cases i <;> fin_cases i'
        · exact ⟨rfl, (K.injective e).2⟩
        · exact absurd e (key s t)
        · exact absurd e.symm (key t s)
        · exact ⟨rfl, ((T.meridian j).injective e).2⟩ }
  rw [natAbs_sphereLinkingNumber_congr (Q := Q) h0 h1, Int.natAbs_eq_zero]
  refine Link.sphereLinkingNumber_eq_zero_of_disc Q 0 1 (d := fun w => T j (0, w)) ?_
    (fun t => rfl) fun w _ ⟨s, hs⟩ => ?_
  · exact (T.contMDiff j).comp (contMDiff_const.prodMk contMDiff_id)
  · change K a s = T j (0, w) at hs
    rw [← T.core] at hs
    exact h (T.injective hs).1

/-- **The linking numbers of a chained link.**  For a suitable orientation `ε` of its components
the linking number of two of them is `1` or `0` as their vertices are joined or not. -/
theorem exists_signs_of_isChainedLink {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : Plumbing.IsChainedLink G L) :
    ∃ ε : Fin n → ℤ, (∀ i, ε i * ε i = 1) ∧ ∀ i k, i ≠ k →
      L.sphereLinkingNumber i k = ε i * ε k * if G.Adj i k then 1 else 0 := by
  obtain ⟨hG, L', σ, hiso, hstep⟩ := hL
  choose T j hadj hcar using fun b : {b : Fin n // b.val ≠ 0} => (hstep b.1).2 b.2
  let p : {b : Fin n // b.val ≠ 0} → Fin n := fun b => Fin.castLE b.1.isLt.le (j b)
  have hp : ∀ b, (p b).val < b.1.val := fun b => (j b).isLt
  -- a later component links its parent only
  have hkey : ∀ (a : Fin n) (b : {b : Fin n // b.val ≠ 0}), a.val < b.1.val →
      (L'.sphereLinkingNumber (σ a) (σ b.1)).natAbs = if a = p b then 1 else 0 := by
    intro a b hab
    have hne : σ a ≠ σ b.1 := σ.injective.ne (Fin.ne_of_val_ne hab.ne)
    let f : Fin 2 ↪ Fin n := ⟨![σ a, σ b.1], by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all⟩
    have hc : Set.range (L' (σ b.1)) = Set.range ((T b).meridian (j b) 0) := by
      exact (carrier_knot _).symm.trans ((hcar b).trans (carrier_knot _))
    rw [show L'.sphereLinkingNumber (σ a) (σ b.1) = (L'.sublink f).sphereLinkingNumber 0 1 from
      (L'.sphereLinkingNumber_sublink f 0 1).symm,
      natAbs_sphereLinkingNumber_of_range_eq_meridian (T b) ⟨a.val, hab⟩ (j b) rfl hc]
    exact if_congr ⟨fun h => Fin.ext (congrArg Fin.val h :), fun h => Fin.ext (congrArg Fin.val h :)⟩
      rfl rfl
  -- the edges of the tree join the vertices to their parents
  let f : {b : Fin n // b.val ≠ 0} → G.edgeSet := fun b => ⟨s(σ (p b), σ b.1), hadj b⟩
  have hfinj : Function.Injective f := by
    intro b b' h
    rcases Sym2.eq_iff.1 (Subtype.ext_iff.1 h) with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (σ.injective h2)
    · have h1' := congrArg Fin.val (σ.injective h1)
      have h2' := congrArg Fin.val (σ.injective h2)
      have := hp b
      have := hp b'
      omega
  have hadj_iff : ∀ (a : Fin n) (b : {b : Fin n // b.val ≠ 0}), a.val < b.1.val →
      (G.Adj (σ a) (σ b.1) ↔ a = p b) := by
    intro a b hab
    refine ⟨fun h => ?_, fun h => h ▸ hadj b⟩
    have hfsurj : Function.Surjective f := by
      refine ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, ?_⟩).2
      have h1 : G.edgeFinset.card + 1 = Fintype.card (Fin n) := hG.card_edgeFinset
      have hn : 0 < n := Fin.pos a
      have h2 : Fintype.card {b : Fin n // b.val ≠ 0} = n - 1 := by
        rw [Fintype.card_subtype, Finset.filter_congr (q := fun b => b ≠ (⟨0, hn⟩ : Fin n))
          fun b _ => by simp [Fin.ext_iff], Finset.filter_ne', Finset.card_erase_of_mem
          (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [h2, ← SimpleGraph.edgeFinset_card, ← Nat.add_right_cancel_iff (n := 1), h1,
        Fintype.card_fin]
      omega
    obtain ⟨b', hb'⟩ := hfsurj ⟨s(σ a, σ b.1), h⟩
    rcases Sym2.eq_iff.1 (Subtype.ext_iff.1 hb') with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : b' = b := Subtype.ext (σ.injective h2)
      exact (σ.injective h1).symm
    · have h1' := congrArg Fin.val (σ.injective h1)
      have h2' := congrArg Fin.val (σ.injective h2)
      have := hp b'
      omega
  -- the signs, one component after the other
  have hsign : ∀ m ≤ n, ∃ ε : Fin n → ℤ, (∀ i, ε i * ε i = 1) ∧
      ∀ a b : Fin n, a.val < b.val → b.val < m →
        L'.sphereLinkingNumber (σ a) (σ b) =
          ε a * ε b * if G.Adj (σ a) (σ b) then 1 else 0 := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨fun _ => 1, fun _ => rfl, fun a b _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨ε, hε, hεL⟩ := ih (by omega)
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact ⟨ε, hε, fun a b hab hb => by omega⟩
      let b₀ : {b : Fin n // b.val ≠ 0} := ⟨⟨m, hm⟩, hpos.ne'⟩
      set l := L'.sphereLinkingNumber (σ (p b₀)) (σ b₀.1)
      have hl : l * l = 1 := by
        have := hkey (p b₀) b₀ (hp b₀)
        rw [if_pos rfl] at this
        rcases Int.natAbs_eq l with e | e <;> rw [e, this] <;> rfl
      have hpb : p b₀ ≠ b₀.1 := Fin.ne_of_val_ne (hp b₀).ne
      refine ⟨Function.update ε b₀.1 (ε (p b₀) * l), fun i => ?_, fun a b hab hb => ?_⟩
      · rcases eq_or_ne i b₀.1 with rfl | hi
        · rw [Function.update_self]
          linear_combination (l * l) * hε (p b₀) + hl
        · rw [Function.update_of_ne hi]
          exact hε i
      · have ha : a ≠ b₀.1 := Fin.ne_of_val_ne (show a.val ≠ m by omega)
        rw [Function.update_of_ne ha]
        rcases eq_or_ne b b₀.1 with rfl | hb'
        · rw [Function.update_self]
          by_cases h : a = p b₀
          · rw [if_pos ((hadj_iff a b₀ hab).2 h), h]
            linear_combination -l * hε (p b₀)
          · rw [if_neg (fun e => h ((hadj_iff a b₀ hab).1 e)), mul_zero]
            have := hkey a b₀ hab
            rwa [if_neg h, Int.natAbs_eq_zero] at this
        · rw [Function.update_of_ne hb']
          have : b.val ≠ m := fun e => hb' (Fin.ext e)
          exact hεL a b hab (by omega)
  obtain ⟨ε, hε, hεL⟩ := hsign n le_rfl
  refine ⟨fun i => ε (σ.symm i), fun i => hε _, fun i k hik => ?_⟩
  rw [hiso.sphereLinkingNumber_eq]
  obtain ⟨a, rfl⟩ := σ.surjective i
  obtain ⟨b, rfl⟩ := σ.surjective k
  simp only [Equiv.symm_apply_apply]
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_iff.2 fun e => hik (congrArg σ e)) with h | h
  · exact hεL a b h b.isLt
  · rw [Link.sphereLinkingNumber_symm, hεL b a h a.isLt, mul_comm (ε b)]
    exact congrArg _ (if_congr (SimpleGraph.adj_comm _ _ _) rfl rfl)

/-- **The linking matrix of a plumbing link** is that of its weighted tree, up to the signs of an
orientation of the components. -/
theorem exists_signs_of_isPlumbingLink {Γ : Plumbing.Graph n}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
    (h : Plumbing.IsPlumbingLink Γ T) :
    ∃ ε : Fin n → ℤ, (∀ i, ε i * ε i = 1) ∧ ∀ i k,
      L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) i k =
        ε i * ε k * Γ.linkingMatrix i k := by
  classical
  obtain ⟨ε, hε, hL⟩ := exists_signs_of_isChainedLink h.1
  refine ⟨ε, hε, fun i k => ?_⟩
  simp only [Link.linkingMatrix, Plumbing.Graph.linkingMatrix, Matrix.of_apply]
  rcases eq_or_ne i k with rfl | hik
  · rw [if_pos rfl, if_pos rfl, hε, one_mul]
    exact h.2 i
  · rw [if_neg hik, if_neg hik, hL i k hik]

end FurtherTheory

end
