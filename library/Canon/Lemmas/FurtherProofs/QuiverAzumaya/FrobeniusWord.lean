import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CabledLoop
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.ManyPaths
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.WordEntry
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding

/-!
# The Frobenius images of paths

The Frobenius image of a path between two vertices of dimension one is, up to a constant, an entry
of the word in which `ℓ` strands do this path. Hence it lies in every right ideal that contains the
entries of all paths.

* `FurtherProofs.QuiverAzumaya.isExchangeFamily`: the arrows as letters on two strands.
* `FurtherProofs.QuiverAzumaya.exists_frobenius_eq_smul`: the Frobenius matrix of an arrow.
* `FurtherProofs.QuiverAzumaya.frobenius_word_mem`: the right ideal.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
open scoped Kronecker

section Family

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]
  {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [Fintype Q.I₀] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {G : Q.MatrixFamily d B}

omit [Fintype Q.I₀] in
/-- The arrows with a constant term in their exchange are opposite. -/
theorem eq_of_contractionSign_ne_zero {a b : Q.I₁ ⊕ Q.I₁}
    (h : contractionSign a b ≠ 0) :
    Q.doubledSource a = Q.doubledTarget b ∧ Q.doubledSource a ≠ Q.doubledSource b := by
  rcases a with e | e <;> rcases b with f | f
  · exact absurd rfl h
  · obtain ⟨rfl, he⟩ := of_not_not fun h' => h (if_neg h')
    exact ⟨rfl, he⟩
  · obtain ⟨rfl, he⟩ := of_not_not fun h' => h (if_neg h')
    exact ⟨rfl, he.symm⟩
  · exact absurd rfl h

/-- The arrows of the doubled quiver with a property are exchanged on one of two strands. -/
theorem isExchangeFamily (h : IsQuiverFamily q G) (p : Q.I₁ ⊕ Q.I₁ → Prop) :
    IsExchangeFamily q (fun a : {a // p a} => block (G a)) (fun a => Q.doubledSource a)
      (fun a => Q.doubledTarget a) (fun a => outPoint a.1) (fun a => inPoint a.1)
      (fun a b => contractionSign a.1 b.1) where
  eq_zero a x y hxy := dif_neg hxy
  exchange a b := by
    simpa only [strand_eq, crossing] using letter_exchange h a.1 b.1
  ne_of_ne_zero a b hab := (eq_of_contractionSign_ne_zero hab).2
  inn_injective a b hab := by
    have hab : inPoint a.1 = inPoint b.1 := hab
    refine Subtype.ext ?_
    rcases a with ⟨e | e, he⟩ <;> rcases b with ⟨f | f, hf⟩ <;>
      obtain rfl : e = f := congrArg (fun z => (ofLex z).1) hab
    · rfl
    · by_cases h : Q.s e = Q.t e <;> simp [inPoint, h] at hab
    · by_cases h : Q.s e = Q.t e <;> simp [inPoint, h] at hab
    · rfl

/-- The matrices of the arrows are exchanged with themselves. -/
theorem isSelfExchange_block (h : IsQuiverFamily q G) (a : Q.I₁ ⊕ Q.I₁) :
    IsSelfExchange q (block (G a)) := by
  rw [IsSelfExchange]
  simp only [← strand_eq]
  rcases a with e | e <;> by_cases he : Q.s e = Q.t e
  · exact (strand_exchange_of_eq he (h.loop e he)).1
  · exact strand_exchange_edge_self he (h.edge e he).xx true true
  · exact (strand_exchange_of_eq he (h.loop e he)).2.1
  · exact strand_exchange_edge_self (Ne.symm he) (h.edge e he).dd true true

end Family

section Frobenius

/-- A matrix between two vertices that are equal to a third. -/
theorem block_cast {V : Type*} [DecidableEq V] {d : V → ℕ} {B : Type*} [Ring B] {r c v : V}
    (hr : v = r) (hc : v = c) {X : Matrix (Fin (d r)) (Fin (d c)) B}
    {Y : Matrix (Fin (d v)) (Fin (d v)) B}
    (h : ∀ i j, X (Fin.cast (congrArg d hr) i) (Fin.cast (congrArg d hc) j) = Y i j) :
    block X = block Y := by
  subst hr hc
  exact congrArg block (Matrix.ext h)

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {n : ℕ} {q : ℂˣ}

/-- The Frobenius matrix of an arrow is a multiple of the letter that all strands do. -/
theorem exists_frobenius_eq_smul (hℓ : Odd (n + 1)) (hℓ1 : 1 < n + 1)
    (hq : IsPrimitiveRoot (q : ℂ) (n + 1)) (a : Q.I₁ ⊕ Q.I₁) : ∃ s : ℂ, ∀ x y,
    block ((FramedCoordinateRing.gen ℂ Q d a).map (frobeniusEmbedding Q d hℓ hℓ1 hq)) x y =
      s • cabled q n (block (DetLocalizedQuantumQuiverAlgebra.gen q Q d a)) (fun _ => x)
        (fun _ => y) := by
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  rcases a with e | e <;> by_cases he : Q.s e = Q.t e
  · let f := L.toAlgHom.comp (loopHomLeft q Q d e he)
    have h₁ : block ((FramedCoordinateRing.gen ℂ Q d (.inl e)).map
        (frobeniusEmbedding Q d hℓ hℓ1 hq)) = block ((reflectionCoeff q _ (n + 1)).map f) :=
      block_cast (v := Q.s e) rfl he fun i j =>
        (frobeniusEmbedding_gen hℓ hℓ1 hq (.inl e) _ _).trans <| by
          rw [powerMatrices, frobMatrix, dif_pos he]
          rfl
    have h₂ : block (DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)) =
        block ((reflGen q _).map f) :=
      block_cast (v := Q.s e) rfl he fun i j =>
        ((congrArg L (reflectionLift_gen _ _ _ _ _)).trans
          (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d _ _ _)).symm
    refine ⟨1, fun x y => ?_⟩
    rw [one_smul, h₁, h₂, cabled_loop q hq hℓ (Nat.succ_lt_succ_iff.1 hℓ1) f x y]
  · refine ⟨((q : ℂ) - ↑q⁻¹) ^ (n + 1), fun x y => ?_⟩
    rw [cabled_edge (r := Q.doubledSource (.inl e)) (c := Q.doubledTarget (.inl e)) q he]
    by_cases h : x.1 = Q.s e ∧ y.1 = Q.t e
    · refine (dif_pos h).trans (Eq.trans ?_ (congrArg _ (dif_pos h)).symm)
      refine (frobeniusEmbedding_gen hℓ hℓ1 hq (.inl e) _ _).trans ?_
      rw [powerMatrices, frobMatrix, dif_neg he]
      exact (map_smul L _ _).trans (congrArg _ ((map_pow L _ _).trans (congrArg (· ^ (n + 1))
        (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d _ _ _))))
    · exact (dif_neg h).trans ((congrArg _ (dif_neg h)).trans (smul_zero _)).symm
  · let f := L.toAlgHom.comp (loopHomRight q Q d e he)
    have h₁ : block ((FramedCoordinateRing.gen ℂ Q d (.inr e)).map
        (frobeniusEmbedding Q d hℓ hℓ1 hq)) = block ((reflectionCoeff q _ (n + 1)).map f) :=
      block_cast (v := Q.s e) he rfl fun i j =>
        (frobeniusEmbedding_gen hℓ hℓ1 hq (.inr e) _ _).trans <| by
          rw [powerMatrices, frobMatrix, dif_pos he]
          rfl
    have h₂ : block (DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)) =
        block ((reflGen q _).map f) :=
      block_cast (v := Q.s e) he rfl fun i j =>
        ((congrArg L (reflectionLift_gen _ _ _ _ _)).trans
          (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d _ _ _)).symm
    refine ⟨1, fun x y => ?_⟩
    rw [one_smul, h₁, h₂, cabled_loop q hq hℓ (Nat.succ_lt_succ_iff.1 hℓ1) f x y]
  · refine ⟨1, fun x y => ?_⟩
    rw [cabled_edge (r := Q.doubledSource (.inr e)) (c := Q.doubledTarget (.inr e)) q (Ne.symm he)]
    by_cases h : x.1 = Q.t e ∧ y.1 = Q.s e
    · refine (dif_pos h).trans (Eq.trans ?_ (congrArg _ (dif_pos h)).symm)
      refine (frobeniusEmbedding_gen hℓ hℓ1 hq (.inr e) _ _).trans ?_
      rw [powerMatrices, frobMatrix, dif_neg he, one_smul]
      exact (map_pow L _ _).trans (congrArg (· ^ (n + 1))
        (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d _ _ _))
    · exact (dif_neg h).trans ((congrArg _ (dif_neg h)).trans (smul_zero _)).symm

/-- An entry of a product at a basis vector that is alone in the support of a row or column. -/
theorem mul_apply_of_unique {ι B : Type*} [Fintype ι] [Ring B] {M N : Matrix ι ι B} {x y z : ι}
    (h : ∀ w, w ≠ z → M x w = 0 ∨ N w y = 0) : (M * N) x y = M x z * N z y := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single z (fun w _ hw => ?_) (by simp)
  rcases h w hw with h | h <;> simp [h]

/-- **Finite generation.** The Frobenius images of the paths between two vertices of dimension one
are in every right ideal that contains the paths. -/
theorem frobenius_word_mem {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    {x y : Σ v, Fin (d v)} (hx : d x.1 = 1) (hy : d y.1 = 1)
    (K : AddSubgroup (DetLocalizedQuantumQuiverAlgebra q Q d)) (hK : ∀ a ∈ K, ∀ b, a * b ∈ K)
    (h : ∀ p, wordEntry q x y p ∈ K) (p : List (Q.I₁ ⊕ Q.I₁)) :
    (p.map fun a => block ((FramedCoordinateRing.gen ℂ Q d a).map
      (frobeniusEmbedding Q d hℓ hℓ1 hq))).prod x y ∈ K := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  have unique : ∀ {x z : Σ v, Fin (d v)}, d x.1 = 1 → z.1 = x.1 → z = x := by
    rintro ⟨v, i⟩ ⟨w, j⟩ hv rfl
    have : Subsingleton (Fin (d w)) := Fin.subsingleton_iff_le_one.2 hv.le
    exact congrArg _ (Subsingleton.elim j i)
  set F : Q.I₁ ⊕ Q.I₁ → Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) _ := fun a =>
    block ((FramedCoordinateRing.gen ℂ Q d a).map (frobeniusEmbedding Q d hℓ hℓ1 hq)) with hF
  have hF₀ : ∀ a z w, ¬(z.1 = Q.doubledSource a ∧ w.1 = Q.doubledTarget a) → F a z w = 0 :=
    fun a z w hzw => dif_neg hzw
  have hcen : ∀ (p : List (Q.I₁ ⊕ Q.I₁)) z w b, Commute ((p.map F).prod z w) b := by
    intro p
    induction p with
    | nil =>
      intro z w b
      rw [List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs
      exacts [.one_left b, .zero_left b]
    | cons a p ih =>
      intro z w b
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      refine Commute.sum_left _ _ _ fun i _ => Commute.mul_left ?_ (ih i w b)
      by_cases h : z.1 = Q.doubledSource a ∧ i.1 = Q.doubledTarget a
      · have e : F a z i = _ := dif_pos h
        rw [e]
        exact (Subalgebra.mem_center_iff.1
          (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq _) b).symm
      · exact hF₀ a z i h ▸ .zero_left b
  have last : ∀ p c z w, w.1 ≠ Q.doubledTarget c → ((p ++ [c]).map F).prod z w = 0 := by
    intro p c z w h
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hF₀ c i w fun e => h e.2, mul_zero]
  by_cases hxy : x = y
  · subst hxy
    have := hK _ (h []) ((p.map F).prod x x)
    simpa [wordEntry] using this
  induction hp : p.length using Nat.strong_induction_on generalizing p with | _ N ih
  by_cases h₁ : ∃ a ∈ p, Q.doubledSource a = y.1
  · obtain ⟨a, ha, hay⟩ := h₁
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    rw [List.map_append, List.prod_append, mul_apply_of_unique (z := y) fun w hw => .inr ?_]
    · exact hK _ (ih s.length (by simp at hp; omega) s rfl) _
    · rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun i _ => by
        rw [hF₀ a w i fun e => hw (unique hy (e.1.trans hay)), zero_mul]
  by_cases h₂ : ∃ a ∈ p, Q.doubledTarget a = x.1
  · obtain ⟨a, ha, hax⟩ := h₂
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    rw [List.append_cons, List.map_append, List.prod_append, mul_apply_of_unique (z := x)
      fun w hw => .inl (last _ _ _ _ fun e => hw (unique hx (e.trans hax))), (hcen _ x x _).eq]
    exact hK _ (ih t.length (by simp at hp; omega) t rfl) _
  rcases List.eq_nil_or_concat' p with rfl | ⟨p, c, rfl⟩
  · simp [hxy]
  by_cases hc : Q.doubledTarget c = y.1
  swap
  · exact last p c x y (Ne.symm hc) ▸ K.zero_mem
  let P : {a // Q.doubledTarget a ≠ x.1 ∧ Q.doubledSource a ≠ y.1} → _ := fun a =>
    block (DetLocalizedQuantumQuiverAlgebra.gen q Q d a.1)
  have hG := (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q)
    (d := d)).toIsQuiverFamily
  have hP : IsExchangeFamily q P _ _ _ _ _ := isExchangeFamily hG _
  have hL : ∀ a ∈ p ++ [c], Q.doubledTarget a ≠ x.1 ∧ Q.doubledSource a ≠ y.1 := fun a ha =>
    ⟨fun e => h₂ ⟨a, ha, e⟩, fun e => h₁ ⟨a, ha, e⟩⟩
  lift c to {a // Q.doubledTarget a ≠ x.1 ∧ Q.doubledSource a ≠ y.1} using hL c (by simp)
  lift p to List {a // Q.doubledTarget a ≠ x.1 ∧ Q.doubledSource a ≠ y.1} using
    fun a ha => hL a (by simp [ha])
  have hκ : ∀ a : {a // Q.doubledTarget a ≠ x.1 ∧ Q.doubledSource a ≠ y.1},
      contractionSign a.1 c.1 = 0 := fun a => by
    by_contra h
    exact a.2.2 ((eq_of_contractionSign_ne_zero h).1.trans hc)
  have key := hP.prod_cabled_mem x (fun a => a.2.1) (c := c) hκ n p fun _ => y
  let K' : Submodule (DetLocalizedQuantumQuiverAlgebra q Q d)ᵐᵒᵖ _ :=
    { K with smul_mem' := fun b a ha => hK a ha b.unop }
  have hK' : lastIdeal P x c ≤ K' := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, z, rfl⟩
    by_cases hz : z = y
    · subst hz
      have := h ((w ++ [c]).map Subtype.val)
      rwa [wordEntry, List.map_map] at this
    · rw [pathRow_append, Matrix.vecMul_apply_eq_sum]
      refine sum_mem fun i _ => ?_
      rw [hP.eq_zero c i z fun e => hz (unique hy (e.2.trans hc)), mul_zero]
      exact K.zero_mem
  choose s hs using exists_frobenius_eq_smul (d := d) hℓ hℓ1 hq
  let F' : Q.I₁ ⊕ Q.I₁ → Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) _ := fun a => Matrix.of fun x y =>
    cabled q n (block (DetLocalizedQuantumQuiverAlgebra.gen q Q d a)) (fun _ => x) (fun _ => y)
  have e : ∀ p : List (Q.I₁ ⊕ Q.I₁), (p.map F).prod = (p.map s).prod • (p.map F').prod := by
    intro p
    induction p with
    | nil => simp
    | cons a p ih =>
      have ha : F a = s a • F' a := Matrix.ext (hs a)
      simp only [List.map_cons, List.prod_cons, ih, ha, smul_mul_smul_comm]
  rw [e, Matrix.smul_apply, Algebra.smul_def, Algebra.commutes,
    ← prod_cabled (F := F') q hq hℓ (isSelfExchange_block hG)
      fun _ _ _ => rfl]
  refine hK _ (hK' ?_) _
  simpa [P, Function.comp_def] using key

end Frobenius

end FurtherProofs.QuiverAzumaya
