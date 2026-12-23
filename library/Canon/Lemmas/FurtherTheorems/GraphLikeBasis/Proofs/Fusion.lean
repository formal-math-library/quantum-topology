/-
Two neighbouring colours fuse over the ground ring of the integral theory.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CombConcat
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.VertexBox
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ColourPassages
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StableReading
import Canon.Lemmas.WRT.IntegralRing

/-!
# Fusion of two colours

Let `p` be an odd prime and `A` a primitive `2p`-th root of unity.  Modulo negligible morphisms the
idempotents on two neighbouring bundles of `a` and `b` strands are the sum, over the colours `c`
admissible with them, of the passages through the vertex of `a`, `b` and `c`.  Both halves of the
passages are combinations of planar matchings with coefficients in `O_p`.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsVertexDiagram`: the diagrams of vertices of three bundles.
* `FurtherTheorems.GraphLikeBasis.vertexHom`: a morphism with the idempotents of the three bundles.

## Main results

* `FurtherTheorems.GraphLikeBasis.isNegligible_sub_sum`: morphisms with left inverses split two
  neighbouring colours.
* `FurtherTheorems.GraphLikeBasis.exists_vertexMatching`: admissible bundles meet without turnbacks.
* `FurtherTheorems.GraphLikeBasis.exists_leftInverse`: the vertex has an integral left inverse.
* `FurtherTheorems.GraphLikeBasis.exists_fusion`
-/

noncomputable section

open CategoryTheory Finset Canon
open TuraevViro (Admissible)

namespace FurtherTheorems.GraphLikeBasis

/-- Morphisms from the admissible colours to two neighbouring colours with left inverses split the
idempotents of the two colours, up to a negligible morphism. -/
theorem isNegligible_sub_sum {K : Type} [Field K] {δ : K} {k a b : ℕ}
    (hu : ∀ j : ℕ, j < k + 1 → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
    (h0 : (Polynomial.Chebyshev.S K (k + 1 : ℕ)).eval δ = 0) (hk : 1 ≤ k) (ha : a ≤ k)
    (hb : b ≤ k) {w : TLCat.of δ (a + b) ⟶ TLCat.of δ (a + b)}
    (hw : w = TL.tensorHom δ (TL.jonesWenzl δ a).asHom (TL.jonesWenzl δ b).asHom)
    {F : ∀ c, TLCat.of δ c ⟶ TLCat.of δ (a + b)} {M : ∀ c, TLCat.of δ (a + b) ⟶ TLCat.of δ c}
    (hF : ∀ c, Admissible (k + 2) a b c → (TL.jonesWenzl δ c).asHom ≫ F c ≫ w = F c)
    (hM : ∀ c, Admissible (k + 2) a b c → w ≫ M c ≫ (TL.jonesWenzl δ c).asHom = M c)
    (hFM : ∀ c, Admissible (k + 2) a b c → F c ≫ M c = (TL.jonesWenzl δ c).asHom) :
    TL.IsNegligible (w - ∑ c ∈ range (k + 2) with Admissible (k + 2) a b c, M c ≫ F c) := by
  obtain ⟨J, hJ⟩ : ∃ J : ∀ c, TemperleyLiebB.TLCat.obj K δ c ⟶ TemperleyLiebB.TLCat.obj K δ c,
      ∀ c, J c = TemperleyLiebB.jonesWenzl K δ c := ⟨_, fun _ => rfl⟩
  have hJ' : ∀ {c}, c ≤ k → (TL.jonesWenzl δ c).asHom = reading δ c c (J c) := fun hc =>
    (reading_jonesWenzl (fun j hj => (hu j (by omega)).isUnit) (hJ _)).symm
  have hle : ∀ {c}, Admissible (k + 2) a b c → c ≤ k := fun h => by
    have := h.2.2.1
    omega
  obtain ⟨F, rfl⟩ : ∃ F', F = fun c => reading δ c (a + b) (F' c) :=
    ⟨fun c => (reading δ _ _).symm (F c), funext fun c => ((reading δ _ _).apply_symm_apply _).symm⟩
  obtain ⟨M, rfl⟩ : ∃ M', M = fun c => reading δ (a + b) c (M' c) :=
    ⟨fun c => (reading δ _ _).symm (M c), funext fun c => ((reading δ _ _).apply_symm_apply _).symm⟩
  rw [hJ' ha, hJ' hb, ← reading_tensorHom] at hw
  subst hw
  simp only [← reading_comp, ← map_sum, ← map_sub]
  refine isNegligible_reading (isNegligible_sub_passages hu h0 hk ha hb hJ (fun c hc => ?_)
    (fun c hc => ?_) fun c hc => ?_) <;> refine (reading δ _ _).injective ?_
  · have := hF c hc
    rwa [hJ' (hle hc), ← reading_comp, ← reading_comp] at this
  · have := hM c hc
    rwa [hJ' (hle hc), ← reading_comp, ← reading_comp] at this
  · have := hFM c hc
    rwa [hJ' (hle hc), ← reading_comp] at this

/-- Three bundles of admissible colours can be joined at a vertex without turnbacks. -/
theorem exists_vertexMatching {p a b c : ℕ} (h : Admissible p a b c) :
    ∃ D : PlanarMatching c (a + b), (∀ i i', D.partner (.inl i) ≠ .inl i') ∧
      ∀ t t', D.partner (.inr t) = .inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a) := by
  classical
  let grp : Fin c ⊕ Fin (a + b) → Fin 3 :=
    Sum.elim (fun _ => 0) fun t => if (t : ℕ) < a then 1 else 2
  obtain ⟨-, -, -, h1, h2, h3, h4, -⟩ := h
  have hcard : ∀ r, (univ.filter fun x => grp x = r).card =
      (if r = 0 then c else 0) + ((if r = 1 then a else 0) + if r = 2 then b else 0) := by
    intro r
    rw [card_filter, Fintype.sum_sum_type, Fin.sum_univ_add]
    fin_cases r <;> simp [grp]
  have hpos (u : Fin c ⊕ Fin (a + b)) :
      PlanarMatching.boundaryPosition u = TemperleyLiebB.boundaryPos u := by
    rcases u with u | u <;> rfl
  obtain ⟨f, hf, hfc⟩ := Skein.exists_noncrossing_matching (grp := grp)
    (key := fun u : Fin c ⊕ Fin (a + b) => (PlanarMatching.boundaryPosition u : ℝ))
    (fun u w h => TemperleyLiebB.boundaryPos_injective
      ((hpos u).symm.trans ((Nat.cast_injective h).trans (hpos w)))) univ
    (by simpa [add_comm] using h4) fun r => by
      rw [hcard]
      simp only [card_univ, Fintype.card_sum, Fintype.card_fin]
      fin_cases r <;> simp <;> omega
  refine ⟨⟨f, fun u => (hf u (mem_univ u)).2.1, fun u h => (hf u (mem_univ u)).2.2 (by rw [h]),
    fun u w ⟨l1, l2, l3⟩ => ?_⟩, fun i i' h => (hf _ (mem_univ _)).2.2 ((congrArg grp h).trans ?_),
    fun t t' h h' => (hf _ (mem_univ _)).2.2 ((congrArg grp h).trans ?_)⟩
  · have := hfc u (mem_univ _) w (mem_univ _) (fun e => by rw [e] at l1; exact lt_irrefl _ l1)
      (fun e => by rw [e] at l2; exact lt_irrefl _ l2)
    rify at l1 l2 l3
    exact absurd this (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))))
  · rfl
  · simp [grp, h']

/-- The morphism `x` is the **diagram of a vertex**: it joins `c` strands to bundles of `a` and `b`
without turnbacks. -/
def IsVertexDiagram {δ : ℂ} (a b : ℕ) {c : ℕ} (x : TLCat.of δ c ⟶ TLCat.of δ (a + b)) : Prop :=
  ∃ D : PlanarMatching c (a + b), x = TL.diagram δ D ∧ (∀ i i', D.partner (.inl i) ≠ .inl i') ∧
    ∀ t t', D.partner (.inr t) = .inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a)

/-- The morphism `x` from `c` strands to bundles of `a` and `b`, with the Jones–Wenzl idempotents
on the three bundles. -/
def vertexHom {δ : ℂ} (a b : ℕ) {c : ℕ} (x : TLCat.of δ c ⟶ TLCat.of δ (a + b)) :
    TLCat.of δ c ⟶ TLCat.of δ (a + b) :=
  (TL.jonesWenzl δ c).asHom ≫ x ≫
    TL.tensorHom δ (TL.jonesWenzl δ a).asHom (TL.jonesWenzl δ b).asHom

variable {δ : ℂ} {a b : ℕ}

/-- The vertex of three admissible colours has a left inverse with coefficients in `R`, if `R`
contains the loop value and the quantum integers below `k + 2` with their inverses. -/
theorem exists_leftInverse {R : Subring ℂ} {q : ℂˣ} {k c : ℕ} (hδR : δ ∈ R) (hδ : δ = -qInt q 2)
    (hR : ∀ d : ℕ, d < k + 2 → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R)
    (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0) (hδ0 : δ ≠ 0)
    (hu : ∀ j : ℕ, j < k + 1 → (Polynomial.Chebyshev.S ℂ j).eval δ ≠ 0)
    (h : Admissible (k + 2) a b c) {V : TLCat.of δ c ⟶ TLCat.of δ (a + b)}
    (hV : IsVertexDiagram a b V) :
    ∃ M : TLCat.of δ (a + b) ⟶ TLCat.of δ c, M ∈ TL.integralHoms R δ (a + b) c ∧
      TL.tensorHom δ (TL.jonesWenzl δ a).asHom (TL.jonesWenzl δ b).asHom ≫ M = M ∧
      M ≫ (TL.jonesWenzl δ c).asHom = M ∧
      vertexHom a b V ≫ M = (TL.jonesWenzl δ c).asHom := by
  obtain ⟨D, rfl, hD⟩ := hV
  set S := TL.stableStrands δ
  set w := TL.tensorHom δ (TL.jonesWenzl δ a).asHom (TL.jonesWenzl δ b).asHom with hw
  have hcg : TL.truncatedCG k a b c = 1 := if_pos (by
    rw [Admissible, Nat.even_iff] at h
    omega)
  obtain ⟨ha, hb, hc, h1, h2, h3, h4, h5⟩ := h
  -- the numbers of strands between two of the three bundles
  obtain ⟨x, hx⟩ : ∃ x, (a + c - b) / 2 = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, (a + b - c) / 2 = y := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, (b + c - a) / 2 = z := ⟨_, rfl⟩
  rw [Nat.even_iff] at h4
  have hxa : x + y = a := by omega
  have hyb : y + z = b := by omega
  have hzc : x + z = c := by omega
  -- the stable tangles of the idempotents
  have hJ : ∀ {n}, n < k + 2 → TL.stableOf (TL.jonesWenzl δ n).asHom = S.projection q n :=
    fun hn => (projection_eq_stableOf hδ fun j hj => hu j (by omega)).symm
  have hJJ : ∀ {n}, n < k + 2 → S.projection q n * S.projection q n = S.projection q n :=
    fun hn => by
      rw [← hJ hn, ← stableOf_comp, jonesWenzl_comp_self fun j hj => hu j (by omega)]
  have hW : TL.stableOf w = S.projection q a * S.sh a (S.projection q b) := by
    rw [hw, ← stableOf_mul_sh, hJ (by omega), hJ (by omega)]
  have hWW : TL.stableOf w * TL.stableOf w = TL.stableOf w := by
    rw [← stableOf_comp, hw, tensorHom_comp_tensorHom,
      jonesWenzl_comp_self fun j hj => hu j (by omega),
      jonesWenzl_comp_self fun j hj => hu j (by omega)]
  -- the merge is the left inverse of the fork, up to a unit `u` of `R`
  obtain ⟨u, hu1, -, hu2⟩ := TL.exists_mergeOf_mul_forkOf hR hδ hq le_rfl hcg hcg
  obtain ⟨hu3, hu4, hu5⟩ := hu2 rfl
  obtain ⟨M, hM, hMs⟩ := TL.merge_mem_stableIntegralHoms (q := q) hδR hR hxa hyb hzc (by omega)
    (by omega) (by omega)
  replace hMs : TL.stableOf M = S.projection q c * S.sh x (S.arcCap y) * TL.stableOf w := by
    rw [hW]
    refine Eq.trans hMs ?_
    rw [StrandShift.merge, hxa, hyb, hzc]
  have hF : TL.stableOf (vertexHom a b (TL.diagram δ D)) =
      TL.stableOf w * S.sh x (S.arcCup y) * S.projection q c := by
    rw [vertexHom, stableOf_comp, stableOf_comp, hJ (by omega),
      EdgeTree.stableOf_diagram_eq_forkState D hD.1 hD.2, EdgeTree.forkState, hx, hy]
  refine ⟨u⁻¹ • M, Submodule.smul_mem _ (⟨_, hu5⟩ : R) hM, ?_, ?_, ?_⟩
  · rw [Linear.comp_smul]
    refine congrArg _ (TL.stableOf_injective hδ0 ?_)
    rw [stableOf_comp, hMs, mul_assoc, hWW]
  · rw [Linear.smul_comp]
    refine congrArg _ (TL.stableOf_injective hδ0 ?_)
    rw [stableOf_comp, hMs, hJ (by omega), ← mul_assoc, ← mul_assoc, hJJ (by omega)]
  · refine TL.stableOf_injective hδ0 ?_
    rw [Linear.comp_smul, map_smul, stableOf_comp, hF, hMs, hJ (by omega)]
    rw [StrandShift.mergeOf, StrandShift.forkOf, StrandShift.merge, StrandShift.fork, hx, hy, hz,
      hxa, hyb, hzc, ← hW] at hu1
    rw [hu1, smul_smul, inv_mul_cancel₀ hu3, one_smul]

variable {p : ℕ} {A : ℂˣ} {V : ∀ c, TLCat.of δ c ⟶ TLCat.of δ (a + b)}

/-- **Fusion of two colours.**  For colours `a, b ≤ p - 2` let `V c` be the diagram of a vertex from
`c` strands to bundles of `a` and `b`, for each admissible colour `c`.  These have left inverses
`M c` with coefficients in `O_p`, which vanish on the vertices of the other colours, and up to a
negligible morphism the idempotents on the two bundles are the sum of the passages `M c` to `c`
strands and back through the vertex. -/
theorem exists_fusion (hp : p.Prime) (hodd : Odd p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (ha : a + 2 ≤ p) (hb : b + 2 ≤ p)
    (hV : ∀ c, Admissible p a b c → IsVertexDiagram a b (V c)) :
    ∃ M : ∀ c, TLCat.of δ (a + b) ⟶ TLCat.of δ c,
      (∀ c, Admissible p a b c → M c ∈ TL.integralHoms (WRT.integralRing p A) δ (a + b) c ∧
        TL.tensorHom δ (TL.jonesWenzl δ a).asHom (TL.jonesWenzl δ b).asHom ≫ M c = M c ∧
        M c ≫ (TL.jonesWenzl δ c).asHom = M c ∧
        vertexHom a b (V c) ≫ M c = (TL.jonesWenzl δ c).asHom) ∧
      (∀ c c', Admissible p a b c → Admissible p a b c' → c ≠ c' →
        vertexHom a b (V c) ≫ M c' = 0) ∧
      TL.IsNegligible (TL.tensorHom δ (TL.jonesWenzl δ a).asHom (TL.jonesWenzl δ b).asHom -
        ∑ c ∈ range p with Admissible p a b c, M c ≫ vertexHom a b (V c)) := by
  obtain ⟨m, rfl⟩ := hodd
  have : Fact (2 * m + 1).Prime := ⟨hp⟩
  have hm : 1 ≤ m := by have := hp.two_le; omega
  obtain ⟨hq2, hq, -⟩ := BHMVPlanar.qInt_chebyshevS_gramMatrix_ne_zero hm hA (hδ.trans (by ring))
  have hR := fun (d : ℕ) (hd : d < 2 * m + 1) =>
    BHMVPlanar.qInt_mem_of_mem hm hA (WRT.coe_mem_integralRing (by omega) hA) hd
  have hδR : δ ∈ WRT.integralRing (2 * m + 1) A := hq2 ▸ neg_mem (hR 2 (by omega)).1
  -- the Chebyshev values at the loop value
  have hA4 : IsPrimitiveRoot ((-(A : ℂ) ^ 2) ^ 2) (2 * m + 1) := by
    rw [neg_sq]
    exact (hA.pow (by omega) rfl : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1)).pow_of_coprime 2
      (Nat.coprime_two_left.2 ⟨m, rfl⟩)
  have hinv : -(A : ℂ) ^ 2 * -((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [neg_mul_neg, ← mul_pow, Units.mul_inv, one_pow]
  have h0 := TemperleyLiebB.eval_S_natPred_eq_zero hinv hA4 (by omega)
  have hu := TemperleyLiebB.eval_S_ne_zero_of_lt_pred hinv hA4 (by omega)
  rw [← sub_eq_add_neg, ← hδ] at h0 hu
  obtain ⟨k, hk⟩ : ∃ k, 2 * m + 1 = k + 2 := ⟨2 * m - 1, by omega⟩
  have hq' : ∀ d : ℕ, 0 < d → d < k + 2 → qInt (A ^ 2) d ≠ 0 := fun d h1 h2 => hq d h1 (by omega)
  rw [hk] at hR hδR h0 hu hV ⊢
  have hδ0 : δ ≠ 0 := by simpa using hu 1 (by omega)
  choose! M hM using fun c (hc : Admissible (k + 2) a b c) =>
    exists_leftInverse hδR hq2 hR hq' hδ0 hu hc (hV c hc)
  have hle : ∀ {c}, Admissible (k + 2) a b c → c < k + 1 := fun h => by
    have := h.2.2.1
    omega
  have hJ : ∀ {c}, c < k + 1 → (TL.jonesWenzl δ c).asHom ≫ (TL.jonesWenzl δ c).asHom =
      (TL.jonesWenzl δ c).asHom := fun hc => jonesWenzl_comp_self fun j hj => hu j (by omega)
  refine ⟨M, hM, fun c c' hc hc' hne => ?_, isNegligible_sub_sum hu h0 (by omega) (by omega)
    (by omega) rfl (fun c hc => ?_) (fun c hc => ?_) fun c hc => (hM c hc).2.2.2⟩
  · rw [← (hM c' hc').2.2.1, vertexHom, Category.assoc, ← Category.assoc _ (M c')]
    exact jonesWenzl_comp_comp_eq_zero hu (hle hc) (hle hc') hne _
  · rw [vertexHom, Category.assoc, Category.assoc, tensorHom_comp_tensorHom, hJ (by omega),
      hJ (by omega), ← Category.assoc, hJ (hle hc)]
  · rw [(hM c hc).2.2.1, (hM c hc).2.1]

end FurtherTheorems.GraphLikeBasis
