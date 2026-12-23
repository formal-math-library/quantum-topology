/-
The mates of the crossings of all the strands of two blocks.
-/
import Canon.Lemmas.FoamCategories.Rickard.CapAbsorb

/-!
# The mates of the crossings of blocks

The mate of the crossing of all the strands of a block is, up to sign, the crossing of all the
strands of the opposite block, when the mates of the crossings of two neighbouring strands are
crossings of neighbouring strands, in the opposite order
(`FoamCat.conjugateEquiv_toEnd_signedLong`).  The same holds for two blocks
(`FoamCat.conjugateEquiv_cell_seqOf`).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody
open KLRAlgebra (nilLong_congr)

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [hcore : HasCoreRel α Q R]
  {p q : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R}

/-- The mate of the crossing of all the strands of a block is, up to sign, that of the opposite
block, when the mates of the single crossings are those of the opposite block. -/
theorem conjugateEquiv_toEnd_signedLong {l : p ⟶ q} {r : q ⟶ p} (adj : l ⊣ r) {ε : ℤˣ} {i : I}
    (hQ0 : Q i i = 0) {u v u' v' : List (Letter I)} {m : ℕ}
    (hl : l.1 = u ++ List.replicate m (ε, i) ++ v)
    (hr : r.1 = v' ++ List.replicate m (-ε, i) ++ u')
    (hx : ∀ s, s + 1 < m → conjugateEquiv adj adj (blockCross l ε i u v m s) =
      blockCross r (-ε) i v' u' m (m - 2 - s)) :
    conjugateEquiv adj adj (toEnd l (signedLong k α p.as ε i m u v)) =
      ((-1) ^ m.choose 2 : k) • (toEnd r (signedLong k α q.as (-ε) i m v' u') : r ⟶ r) := by
  let M : End l →+ End r := AddMonoidHom.mk' (fun x => conjugateEquiv adj adj x)
    (conjugateEquiv_add adj adj)
  have hM : ∀ x y, M (x * y) = M y * M x := fun x y =>
    (conjugateEquiv_comp adj adj adj x y).symm
  have hM1 : M 1 = 1 := conjugateEquiv_id _
  have hN := isNilHecke_block Q hcore.sub l ε i u v m hQ0 hl
  have hN' := isNilHecke_block Q hcore.sub r (-ε) i v' u' m hQ0 hr
  have h1 : ∀ s, s + 1 < m → M (blockNilCross l ε i u v m s) =
      -blockNilCross r (-ε) i v' u' m (m - 2 - s) := by
    intro s hs
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [blockNilCross, if_pos rfl, blockNilCross, if_neg (by decide), neg_neg]
      exact hx s hs
    · rw [blockNilCross, if_neg (by decide), blockNilCross, if_pos (by decide), map_neg]
      exact congrArg Neg.neg (hx s hs)
  rw [toEnd_signedLong l ε i u v hl, toEnd_signedLong r (-ε) i v' u' hr]
  refine (hN.map_nilLong_of_antiHom M hM hM1).trans ((nilLong_congr h1).trans ?_)
  rw [nilLong_neg, hN'.nilLong_rev, neg_one_pow_smul]

/-- The crossings of two blocks are those of the first block and then those of the second. -/
theorem cell_seqOf_twoBlock (f : p ⟶ q) {ε : ℤˣ} {i : I} {a b : ℕ}
    (hf : f.1 = List.replicate a (ε, i) ++ List.replicate b (-ε, i))
    (hm : seqOf (KacMoody.signedLong k α) p.as (twoBlock ε i a b) [] ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) p.as f.1 f.1) :
    cell f f _ hm = (toEnd f (signedLong k α p.as ε i a [] (List.replicate b (-ε, i))) : f ⟶ f) ≫
      toEnd f (signedLong k α p.as (-ε) i b (List.replicate a (ε, i)) []) := by
  have hL := isBlockFamily_signedLong (I := I) (k := k) (α := α)
  refine Eq.trans ?_ (toEnd_two_blocks (ε := ε) (i := i) (p := a) (q := b) hL hL f hf)
  rw [← toEnd_of_mem f hm, ← signedLong_eq]
  simp [seqOf, twoBlock, plainWord]

/-- The mate of the crossings of two blocks is, up to sign, the crossings of the two opposite
blocks. -/
theorem conjugateEquiv_cell_seqOf {l : p ⟶ q} {r : q ⟶ p} (adj : l ⊣ r) {ε : ℤˣ} {i : I}
    (hQ0 : Q i i = 0) {a b : ℕ}
    (hl : l.1 = List.replicate b (ε, i) ++ List.replicate a (-ε, i))
    (hr : r.1 = List.replicate a (ε, i) ++ List.replicate b (-ε, i))
    (hx : ∀ s, s + 1 < b →
      conjugateEquiv adj adj (blockCross l ε i [] (List.replicate a (-ε, i)) b s) =
        blockCross r (-ε) i (List.replicate a (ε, i)) [] b (b - 2 - s))
    (hy : ∀ s, s + 1 < a →
      conjugateEquiv adj adj (blockCross l (-ε) i (List.replicate b (ε, i)) [] a s) =
        blockCross r ε i [] (List.replicate b (-ε, i)) a (a - 2 - s))
    (hml : seqOf (KacMoody.signedLong k α) p.as (twoBlock ε i b a) [] ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) p.as l.1 l.1)
    (hmr : seqOf (KacMoody.signedLong k α) q.as (twoBlock ε i a b) [] ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) q.as r.1 r.1) :
    conjugateEquiv adj adj (cell l l _ hml) =
      ((-1) ^ (a.choose 2 + b.choose 2) : k) • cell r r _ hmr := by
  have h1 := conjugateEquiv_toEnd_signedLong adj (ε := ε) hQ0 (u := []) (v' :=
    List.replicate a (ε, i)) (u' := []) hl (by rw [hr, List.append_nil]) hx
  have h2 := conjugateEquiv_toEnd_signedLong adj (ε := -ε) hQ0 (u := List.replicate b (ε, i))
    (v := []) (u' := List.replicate b (-ε, i)) (v' := []) (by rw [hl, List.append_nil])
    (by rw [hr, neg_neg]; rfl) (by rw [neg_neg]; exact hy)
  rw [neg_neg] at h2
  rw [cell_seqOf_twoBlock l hl, cell_seqOf_twoBlock r hr, ← conjugateEquiv_comp adj adj adj, h1, h2,
    Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add]

end FoamCat

end
