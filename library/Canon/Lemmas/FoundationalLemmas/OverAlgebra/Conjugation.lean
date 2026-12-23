import Canon.Lemmas.FoundationalLemmas.OverAlgebra.EndomorphismWords

/-!
# Twisting a monoid as a bimodule over itself by units

For units `s 0` and `s 1` of a monoid `G`, sending the value `x` at a letter with ends `p ≤ r` to
`s p * x * (s r)⁻¹` is natural in the word: along a chain the inner factors cancel.  On the
colours `a₋`, `m`, `a₊` it is conjugation by `s 0`, `x ↦ s 0 * x * (s 1)⁻¹` and conjugation by
`s 1`.

* `FoundationalLemmas.OverAlgebra.twistMap_naturality`: the twist by units is natural.
-/

open CategoryTheory

noncomputable section

namespace FoundationalLemmas.OverAlgebra

variable {G : Type} [Monoid G] (s : Fin 2 → Gˣ)

/-- Along a chain from `p` to `r` the twisted product is the product twisted at `p` and `r`. -/
theorem prod_map_twist {I : Type} (lo hi : I → Fin 2) (v : I → G) :
    ∀ (L : List I) (p r : Fin 2), BM.chain p (L.map fun i => (lo i, hi i)) = some r →
      (L.map fun i => ↑(s (lo i)) * v i * ↑(s (hi i))⁻¹).prod =
        ↑(s p) * (L.map v).prod * ↑(s r)⁻¹ := by
  intro L
  induction L with
  | nil =>
    intro p r h
    simp only [BM.chain, List.map_nil, List.foldlM_nil] at h
    obtain rfl : p = r := Option.some_injective _ h
    simp
  | cons i L ih =>
    intro p r h
    simp only [BM.chain, List.map_cons, List.foldlM_cons] at h
    split_ifs at h with hp
    · have h' := ih (hi i) r h
      subst hp
      simp only [List.map_cons, List.prod_cons, h']
      simp [mul_assoc]
    · simp at h

/-- The twist by units at each letter of a word. -/
def twistMap (x : BM) : (EndWord.multiplication G).obj x ⟶ (EndWord.multiplication G).obj x :=
  ⟨𝟙 x, fun j v => ↑(s (x.lo j)) * v j rfl * ↑(s (x.hi j))⁻¹⟩

/-- The product on a fibre, twisted at the ends of its letters, is twisted at the ends of the
letter over it. -/
theorem fibreProd_twist {x y : BM} (f : x ⟶ y) (k : Fin y.n)
    (v : ∀ i, f.toAss.toFun i = some k → G) :
    ↑(s (y.lo k)) * EndWord.fibreProd G f k v * ↑(s (y.hi k))⁻¹ =
      EndWord.fibreProd G f k fun i hi => ↑(s (x.lo i)) * v i hi * ↑(s (x.hi i))⁻¹ := by
  rw [EndWord.fibreProd, EndWord.fibreProd, ← prod_map_twist s x.lo x.hi
    (fun i => if h : f.toAss.toFun i = some k then v i h else 1) _ _ _ (f.chain k)]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  simp only [dif_pos ((f.toAss.mem_fibre i k).1 hi)]

/-- The twist by units is natural in the word. -/
theorem twistMap_naturality {x y : BM} (f : x ⟶ y) :
    (EndWord.multiplication G).map f ≫ twistMap s y =
      twistMap s x ≫ (EndWord.multiplication G).map f :=
  EndWord.Hom.ext_of_eq ((Category.comp_id f).trans (Category.id_comp f).symm)
    fun k _ => fibreProd_twist s f k _

end FoundationalLemmas.OverAlgebra

end
