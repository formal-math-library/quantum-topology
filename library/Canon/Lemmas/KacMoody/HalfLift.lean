/-
Lifting the diagrams of Rouquier's category `B` to the 2-categories with weights.
-/
import Canon.KacMoody.Half
import Canon.KacMoody.TwoCategory
import Canon.KacMoody.Grading
import Canon.KacMoody.HalfDecategorification
import Canon.Lemmas.KacMoody.Half
import Canon.Lemmas.KacMoody.HalfHomogeneous
import Canon.Lemmas.KLR.Basic

/-!
# Diagrams of quiver Hecke algebras as diagrams of upward strands

A diagram of Rouquier's monoidal category `B` of quiver Hecke algebras (`KacMoody.B`) is made
of dots and crossings on strands coloured by `I`. In a 2-category presented with the generators
`KacMoody.Gen` (Rouquier's `KacMoody.A`, Khovanov and Lauda's `KacMoody.U`) the same diagram can
be drawn on upward strands, once a weight is chosen for the region on its right: the strand of
colour `s` becomes the letter `E_s = (1, s)`, and every dot and crossing is labelled with the
weight of the region on its right.

* `KacMoody.upWord`: the word of the letters `E_s` of a word of colours.
* `KacMoody.halfUp`: the algebra map on spans of diagrams.
* `KacMoody.halfUp_mem_cells`: it maps spans of diagrams between two words of colours to spans
  of diagrams between their words of letters.
* `KacMoody.halfUp_mem_ideal`: when the diagonal of `Q` is zero and the relations of the
  2-category with weights contain the common relations `KacMoody.coreRel`, it maps the quiver
  Hecke relations between two words to relations.
* `KacMoody.halfUp_mem_homogeneousPart`: it preserves the degrees of a Cartan datum.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} {Ex : Type w'}

/-- The word of upward strands of a word of colours: the colour `s` becomes the letter
`E_s = (1, s)`. -/
def upWord (x : List I) : List (Letter I) := x.map fun s => ((1 : ℤˣ), s)

/-- The word of upward strands of the empty word is empty. -/
@[simp]
theorem upWord_nil : upWord ([] : List I) = [] := rfl

/-- The word of upward strands of a word with a first colour. -/
@[simp]
theorem upWord_cons (s : I) (x : List I) : upWord (s :: x) = (1, s) :: upWord x := rfl

/-- The word of upward strands of a concatenation. -/
@[simp]
theorem upWord_append (x y : List I) : upWord (x ++ y) = upWord x ++ upWord y :=
  List.map_append

/-- The word of upward strands of `n` strands of the same colour. -/
@[simp]
theorem upWord_replicate (n : ℕ) (s : I) :
    upWord (List.replicate n s) = List.replicate n ((1 : ℤˣ), s) :=
  List.map_replicate

/-- The generator of the 2-categories with weights given by a generator of `B` and the weight
`mu` of the region on its right: a dot on `E_s` or a crossing of `E_s` and `E_t`. -/
def HalfGen.up (g : HalfGen I) (mu : X) : Gen I X Ex :=
  match g with
  | (s, none) => Gen.dot s mu
  | (s, some t) => Gen.cross s t mu

variable {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}

/-- The region on the right of `HalfGen.up g mu` has the weight `mu`. -/
theorem HalfGen.reg_up (g : HalfGen I) (mu : X) :
    Gen.reg regEx (HalfGen.up g mu : Gen I X Ex) = mu := by
  rcases g with ⟨s, _ | t⟩ <;> rfl

/-- `HalfGen.up g mu` starts at the word of upward strands of the word at which `g` starts. -/
theorem HalfGen.dom_up (g : HalfGen I) (mu : X) :
    Gen.dom domEx (HalfGen.up g mu : Gen I X Ex) = upWord (HalfGen.dom g) := by
  rcases g with ⟨s, _ | t⟩ <;> rfl

/-- `HalfGen.up g mu` ends at the word of upward strands of the word at which `g` ends. -/
theorem HalfGen.cod_up (g : HalfGen I) (mu : X) :
    Gen.cod codEx (HalfGen.up g mu : Gen I X Ex) = upWord (HalfGen.cod g) := by
  rcases g with ⟨s, _ | t⟩ <;> rfl

variable [AddCommGroup X]

/-- The two words of a generator of `B`, as words of upward strands, carry every weight to the
same weight. -/
theorem HalfGen.wordAct_upWord_dom (α : I → X) (g : HalfGen I) (mu : X) :
    wordAct (act α) (upWord (HalfGen.dom g)) mu = wordAct (act α) (upWord (HalfGen.cod g)) mu := by
  rcases g with ⟨s, _ | t⟩
  · rfl
  · simp only [HalfGen.dom, HalfGen.cod, upWord_cons, upWord_nil, wordAct_cons, wordAct_nil, act,
      Units.val_one, one_smul]
    abel

variable (k : Type w) [CommRing k] (α : I → X)

/-- The algebra map that draws a span of diagrams of Rouquier's category `B` on upward strands
over the base weight `lam`: the layer `(u, g, v)` becomes the layer with the words of upward
strands of `u` and `v` around the dot or crossing `g` labelled with the weight
`v · lam` of the region on its right. -/
def halfUp (lam : X) : PreCell k I (HalfGen I) →ₐ[k] PreCell k (Letter I) (Gen I X Ex) :=
  FreeAlgebra.lift k fun l : Layer I (HalfGen I) =>
    FreeAlgebra.ι k (upWord l.1, HalfGen.up l.2.1 (wordAct (act α) (upWord l.2.2) lam),
      upWord l.2.2)

/-- The lift of a layer. -/
theorem halfUp_ι (lam : X) (l : Layer I (HalfGen I)) :
    halfUp (Ex := Ex) k α lam (FreeAlgebra.ι k l) =
      FreeAlgebra.ι k (upWord l.1, HalfGen.up l.2.1 (wordAct (act α) (upWord l.2.2) lam),
        upWord l.2.2) := by
  simp [halfUp]

/-- The lift of a dot of `B` is the dot on the upward strand at the same place. -/
@[simp]
theorem halfUp_halfDot (lam : X) (u : List I) (s : I) (v : List I) :
    halfUp (Ex := Ex) k α lam (halfDot k u s v) =
      gen k α lam (upWord u) (Gen.dot s) (upWord v) := by
  rw [halfDot, halfUp_ι]
  rfl

/-- The lift of a crossing of `B` is the crossing of the upward strands at the same place. -/
@[simp]
theorem halfUp_halfCross (lam : X) (u : List I) (s t : I) (v : List I) :
    halfUp (Ex := Ex) k α lam (halfCross k u s t v) =
      gen k α lam (upWord u) (Gen.cross s t) (upWord v) := by
  rw [halfCross, halfUp_ι]
  rfl

/-- Lifting commutes with writing words on both sides: the lift over `lam` of a span of
diagrams between the words `u` and `v` is its lift over the weight that `v` reaches. -/
theorem halfUp_whisk (lam : X) (u v : List I) (m : PreCell k I (HalfGen I)) :
    halfUp (Ex := Ex) k α lam (whisk k u v m) =
      whisk k (upWord u) (upWord v) (halfUp k α (wordAct (act α) (upWord v) lam) m) := by
  have h : (halfUp (Ex := Ex) k α lam).comp (whisk k u v) =
      (whisk k (upWord u) (upWord v)).comp (halfUp k α (wordAct (act α) (upWord v) lam)) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp [halfUp_ι, wordAct_append]
  exact DFunLike.congr_fun h m

variable {k α}

/-- A diagram of `B` lifts to a diagram on upward strands, seen from any base weight. -/
theorem isDiag_halfUp (lam : X) {x y : List I} {d : List (Layer I (HalfGen I))}
    (hd : IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      () x y d) :
    IsDiag (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam (upWord x) (upWord y)
      (d.map fun l => (upWord l.1, (HalfGen.up l.2.1 (wordAct (act α) (upWord l.2.2) lam) :
        Gen I X Ex), upWord l.2.2)) := by
  induction d generalizing x with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    exact isDiag_nil _ _
  | cons l d ih =>
    obtain ⟨-, -, h3, h4⟩ := hd
    refine ⟨HalfGen.reg_up _ _, ?_, ?_, ?_⟩
    · rw [HalfGen.reg_up, HalfGen.dom_up, HalfGen.cod_up]
      exact HalfGen.wordAct_upWord_dom α _ _
    · rw [HalfGen.dom_up, h3]
      simp only [upWord_append]
    · have h5 := ih h4
      rw [HalfGen.cod_up]
      simpa only [upWord_append] using h5

/-- The lift of a span of diagrams of `B` between two words is a span of diagrams between their
words of upward strands, seen from any base weight. -/
theorem halfUp_mem_cells (lam : X) {x y : List I} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) :
    halfUp (Ex := Ex) k α lam m ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam (upWord x)
        (upWord y) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    have h := prod_mem_cells (k := k) (isDiag_halfUp (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam hd)
    have e : halfUp (Ex := Ex) k α lam ((d.map (FreeAlgebra.ι k)).prod) =
        ((d.map fun l => (upWord l.1, (HalfGen.up l.2.1 (wordAct (act α) (upWord l.2.2) lam) :
          Gen I X Ex), upWord l.2.2)).map (FreeAlgebra.ι k)).prod := by
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun l _ => halfUp_ι k α lam l
    rw [e]
    exact h
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- The lift of an interchange element of `B` is an interchange element. -/
theorem halfUp_mem_exch (lam : X) {x y : List I} {ρ : PreCell k I (HalfGen I)}
    (hρ : ρ ∈ exch k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) :
    halfUp (Ex := Ex) k α lam ρ ∈
      exch k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam (upWord x)
        (upWord y) := by
  obtain ⟨p, g, q, g', r, h1, h2, rfl⟩ := hρ
  have h1' := isDiag_halfUp (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) lam h1
  have h2' := isDiag_halfUp (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx) lam h2
  have e : wordAct (act α) (upWord q ++ (upWord (HalfGen.cod g') ++ upWord r)) lam =
      wordAct (act α) (upWord q ++ (upWord (HalfGen.dom g') ++ upWord r)) lam := by
    rw [wordAct_append, wordAct_append, wordAct_append, wordAct_append,
      HalfGen.wordAct_upWord_dom]
  refine ⟨upWord p, HalfGen.up g (wordAct (act α) (upWord (q ++ HalfGen.dom g' ++ r)) lam),
    upWord q, HalfGen.up g' (wordAct (act α) (upWord r) lam), upWord r, ?_, ?_, ?_⟩
  · simpa only [List.map_cons, List.map_nil, HalfGen.dom_up, HalfGen.cod_up, upWord_append,
      List.append_assoc] using h1'
  · simpa only [List.map_cons, List.map_nil, HalfGen.dom_up, HalfGen.cod_up, upWord_append,
      List.append_assoc, e] using h2'
  · simp only [map_sub, map_mul, halfUp_ι, HalfGen.dom_up, HalfGen.cod_up, upWord_append,
      List.append_assoc, e]

section Swap

variable {L : Type*} {G : Type*} {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}

omit [AddCommGroup X] in
/-- Powers of two spans of diagrams from a word to itself that commute up to the relations
commute up to the relations. -/
theorem pow_mul_pow_sub_mem_ideal {a : X} {w : List L} {x y : PreCell k L G}
    (hx : x ∈ cells k act reg dom cod a w w) (hy : y ∈ cells k act reg dom cod a w w)
    (hxy : x * y - y * x ∈ ideal k act reg dom cod R a w w) (i j : ℕ) :
    y ^ j * x ^ i - x ^ i * y ^ j ∈ ideal k act reg dom cod R a w w := by
  have h1 : ∀ i : ℕ, y * x ^ i - x ^ i * y ∈ ideal k act reg dom cod R a w w := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have e : y * x ^ (i + 1) - x ^ (i + 1) * y =
          (y * x ^ i - x ^ i * y) * x - x ^ i * (x * y - y * x) := by
        rw [pow_succ]
        noncomm_ring
      rw [e]
      exact sub_mem (mul_mem_ideal_of_mem_cells ih hx)
        (mul_mem_ideal_of_mem_cells' (pow_mem_cells hx i) hxy)
  induction j with
  | zero => simp
  | succ j ih =>
    have e : y ^ (j + 1) * x ^ i - x ^ i * y ^ (j + 1) =
        y ^ j * (y * x ^ i - x ^ i * y) + (y ^ j * x ^ i - x ^ i * y ^ j) * y := by
      rw [pow_succ]
      noncomm_ring
    rw [e]
    exact add_mem (mul_mem_ideal_of_mem_cells' (pow_mem_cells hy j) (h1 i))
      (mul_mem_ideal_of_mem_cells ih hy)

omit [AddCommGroup X] in
/-- For two spans of diagrams `x`, `y` from a word to itself that commute up to the relations,
the value at `(y, x)` of a polynomial in two variables with its variables exchanged is the
value of the polynomial at `(x, y)`, up to the relations. -/
theorem evalTwo_rename_swap_sub_mem_ideal {a : X} {w : List L} (p : MvPolynomial (Fin 2) k)
    {x y : PreCell k L G} (hx : x ∈ cells k act reg dom cod a w w)
    (hy : y ∈ cells k act reg dom cod a w w)
    (hxy : x * y - y * x ∈ ideal k act reg dom cod R a w w) :
    KLRAlgebra.evalTwo (MvPolynomial.rename (Equiv.swap 0 1) p) 1 y x -
        KLRAlgebra.evalTwo p 1 x y ∈ ideal k act reg dom cod R a w w := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have h0 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 0 = m 1 := by
      have := Finsupp.mapDomain_apply (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) m 1
      rwa [Equiv.swap_apply_right] at this
    have h1 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 1 = m 0 := by
      have := Finsupp.mapDomain_apply (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) m 0
      rwa [Equiv.swap_apply_left] at this
    rw [MvPolynomial.rename_monomial, KLRAlgebra.evalTwo_monomial, KLRAlgebra.evalTwo_monomial,
      h0, h1, one_mul, one_mul, ← smul_sub]
    exact Submodule.smul_mem _ _ (pow_mul_pow_sub_mem_ideal hx hy hxy _ _)
  | add p q hp hq =>
    rw [map_add, KLRAlgebra.evalTwo_add, KLRAlgebra.evalTwo_add, add_sub_add_comm]
    exact add_mem hp hq

end Swap

section Relations

variable {Q : I → I → MvPolynomial (Fin 2) k}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The dots on two neighbouring upward strands commute up to the relations. -/
theorem gen_dot_mul_gen_dot_sub_mem_ideal (lam : X) (s t : I) :
    gen k α lam [] (Gen.dot s) [(1, t)] * gen k α lam [(1, s)] (Gen.dot t) [] -
        gen k α lam [(1, s)] (Gen.dot t) [] * gen k α lam [] (Gen.dot s) [(1, t)] ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam [(1, s), (1, t)]
        [(1, s), (1, t)] := by
  have h := exchange_mem_ideal (R := R) (a := lam) (x := [((1 : ℤˣ), t)]) (y := [(1, t)])
    (p := [((1 : ℤˣ), s)]) (q := [(1, s)])
    (gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx)
      lam [] t [])
    (gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx)
      (wordAct (act α) [(1, t)] lam) [] s [])
  simpa [gen, wordAct_cons] using h

/-- When the diagonal of `Q` is zero and `Q_st(u, v) = Q_ts(v, u)`, the lift of a quiver Hecke
relation of `B` is a relation of any 2-category with weights whose relations contain the common
relations `KacMoody.coreRel`: the relations `τ_ss ; τ_ss = 0` and the braid relation of three
strands of one colour are those of `KacMoody.coreRel` for `Q s s = 0`, and
`τ_st ; τ_ts = Q_st(x₁, x₂)` is the relation `τ_st ; τ_ts = Q_ts(x₂, x₁)` of
`KacMoody.coreRel`, the two dots commuting. -/
theorem halfUp_halfRel_mem_ideal (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (lam : X) {x y : List I}
    {ρ : PreCell k I (HalfGen I)} (hρ : ρ ∈ halfRel k Q x y) :
    halfUp (Ex := Ex) k α lam ρ ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam (upWord x)
        (upWord y) := by
  have hc : ∀ {x' y' : List (Letter I)} {ρ' : PreCell k (Letter I) (Gen I X Ex)},
      ρ' ∈ coreRel k α Q lam x' y' →
      ρ' ∈ ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam x' y' :=
    fun h => mem_ideal_of_mem (hR _ _ _ h) (coreRel_subset_cells Q lam _ _ h)
  rcases hρ with ⟨s, t, -, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl, rfl⟩ |
    ⟨s, t, hst, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl⟩ |
    ⟨s, t, u, hsu, rfl, rfl, rfl⟩ | ⟨s, t, -, rfl, rfl, rfl⟩
  · have h1 : gen k α lam [] (Gen.cross s t) [] * gen k α lam [] (Gen.cross t s) [] -
          KLRAlgebra.evalTwo (Q t s) 1 (gen k α lam [(1, s)] (Gen.dot t) [])
            (gen k α lam [] (Gen.dot s) [(1, t)]) ∈
        ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
          [(1, s), (1, t)] [(1, s), (1, t)] := hc (Or.inl ⟨s, t, rfl, rfl, rfl⟩)
    have h2 := evalTwo_rename_swap_sub_mem_ideal (R := R) (Q s t)
      (gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx)
        lam [] s [(1, t)])
      (gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx)
        lam [(1, s)] t [])
      (gen_dot_mul_gen_dot_sub_mem_ideal lam s t)
    rw [← hQs s t] at h2
    have e : halfUp (Ex := Ex) k α lam (halfCross k [] s t [] * halfCross k [] t s [] -
          KLRAlgebra.evalTwo (Q s t) 1 (halfDot k [] s [t]) (halfDot k [s] t [])) =
        gen k α lam [] (Gen.cross s t) [] * gen k α lam [] (Gen.cross t s) [] -
            KLRAlgebra.evalTwo (Q t s) 1 (gen k α lam [(1, s)] (Gen.dot t) [])
              (gen k α lam [] (Gen.dot s) [(1, t)]) +
          (KLRAlgebra.evalTwo (Q t s) 1 (gen k α lam [(1, s)] (Gen.dot t) [])
              (gen k α lam [] (Gen.dot s) [(1, t)]) -
            KLRAlgebra.evalTwo (Q s t) 1 (gen k α lam [] (Gen.dot s) [(1, t)])
              (gen k α lam [(1, s)] (Gen.dot t) [])) := by
      simp [KLRAlgebra.map_evalTwo]
    rw [e]
    exact add_mem h1 h2
  · exact hc (Or.inl ⟨s, s, rfl, rfl, by simp [hQ0]⟩)
  · exact hc (Or.inr (Or.inl ⟨s, t, hst, rfl, rfl, by simp⟩))
  · exact hc (Or.inr (Or.inr (Or.inl ⟨s, t, hst, rfl, rfl, by simp⟩)))
  · exact hc (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl, rfl, by simp⟩))))
  · exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl, rfl, by simp⟩)))))
  · rcases hsu with hsu | ⟨rfl, rfl⟩
    · exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨s, t, u, hsu, rfl, rfl, by simp⟩))))))
    · exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨s, s, rfl, rfl, by simp [hQ0, KLRAlgebra.divDiff]⟩)))))))
  · exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨s, t, rfl, rfl, by simp [KLRAlgebra.map_divDiff]⟩)))))))

/-- When the diagonal of `Q` is zero and `Q_st(u, v) = Q_ts(v, u)`, the lift of a relation of
Rouquier's category `B` between two words is a relation, between their words of upward
strands, of any 2-category with weights whose relations contain the common relations
`KacMoody.coreRel`. -/
theorem halfUp_mem_ideal (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (lam : X) {x y : List I}
    {m : PreCell k I (HalfGen I)}
    (hm : m ∈ ideal k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod (fun _ x y => halfRel k Q x y) () x y) :
    halfUp (Ex := Ex) k α lam m ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam (upWord x)
        (upWord y) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, a, b, hρR, hρ, ha, hb, rfl⟩ := hm
    rw [map_mul, map_mul, halfUp_whisk]
    have hρ' : halfUp (Ex := Ex) k α (wordAct (act α) (upWord v) lam) ρ ∈
        ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R
          (wordAct (act α) (upWord v) lam) (upWord x') (upWord y') := by
      rcases hρR with hρR | hρR
      · exact halfUp_halfRel_mem_ideal hQ0 hQs hR _ hρR
      · exact mem_ideal_of_mem_exch (halfUp_mem_exch _ hρR)
    have ha' := halfUp_mem_cells (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx)
      lam ha
    have hb' := halfUp_mem_cells (α := α) (regEx := regEx) (domEx := domEx) (codEx := codEx)
      lam hb
    simp only [upWord_append] at ha' hb'
    exact mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' ha' (whisk_mem_ideal (upWord u) (upWord v) hρ')) hb'
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

end Relations

section Degrees

variable (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ) (exDeg : Ex → ℤ)

/-- A dot or crossing on upward strands has the degree of the dot or crossing of `B`. -/
theorem HalfGen.deg_up (g : HalfGen I) (mu : X) :
    Gen.deg C h exDeg (HalfGen.up g mu) = halfDeg C.pairing g := by
  rcases g with ⟨s, _ | t⟩
  · change 2 * (C.d s : ℤ) = (C.d s : ℤ) * C.cartan s s
    rw [C.cartan_diag, mul_comm]
  · rfl

/-- Lifting to upward strands preserves the degree, for the degrees of the dots and crossings
given by a Cartan datum. -/
theorem halfUp_mem_homogeneousPart (lam : X) {m : PreCell k I (HalfGen I)} {n : ℤ}
    (hm : m ∈ PreCell.homogeneousPart k (halfDeg C.pairing) n) :
    halfUp (Ex := Ex) k α lam m ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    have e : halfUp (Ex := Ex) k α lam ((d.map (FreeAlgebra.ι k)).prod) =
        ((d.map fun l => (upWord l.1, (HalfGen.up l.2.1 (wordAct (act α) (upWord l.2.2) lam) :
          Gen I X Ex), upWord l.2.2)).map (FreeAlgebra.ι k)).prod := by
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun l _ => halfUp_ι k α lam l
    rw [e]
    refine mem_homogeneousPart_of_eq (prod_mem_homogeneousPart _) ?_
    simp only [layersDeg, List.map_map]
    congr 1
    exact List.map_congr_left fun l _ => HalfGen.deg_up C h exDeg _ _
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

end Degrees

section Cells

open CategoryTheory

variable {Q : I → I → MvPolynomial (Fin 2) k}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The `k`-linear map from the 2-morphisms of Rouquier's category `B` between two words of
colours to the 2-morphisms, over the base weight `lam`, between their words of upward strands
in a 2-category with weights whose relations contain the common relations, for a matrix `Q`
with zero diagonal: the class of a span of diagrams goes to the class of its lift. -/
def upHom₂ (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (lam : X) (x y : List I) :
    Hom₂ k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
        (fun _ x y => halfRel k Q x y) () x y →ₗ[k]
      Hom₂ k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam (upWord x)
        (upWord y) :=
  Submodule.mapQ _ _
    ((halfUp (Ex := Ex) k α lam).toLinearMap.restrict fun _ hm => halfUp_mem_cells lam hm)
    fun _ hm => halfUp_mem_ideal hQ0 hQs hR lam hm

/-- The lift of the class of a span of diagrams is the class of its lift. -/
theorem upHom₂_mk (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
    (lam : X) {x y : List I} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) :
    upHom₂ (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam x y (Hom₂.mk _ m hm) =
      Hom₂.mk R (halfUp k α lam m) (halfUp_mem_cells lam hm) :=
  rfl

/-- The lift of the identity of a word is the identity. -/
theorem upHom₂_one (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
    (lam : X) (x : List I) :
    upHom₂ (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam x x
        (Hom₂.one _ () x) = Hom₂.one R lam (upWord x) :=
  (upHom₂_mk hQ0 hQs hR lam (one_mem_cells () x)).trans (Hom₂.mk_congr (map_one (halfUp k α lam)))

/-- The lift of a vertical composite is the composite of the lifts. -/
theorem upHom₂_comp (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
    (lam : X) {x y z : List I}
    (f : Hom₂ k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      (fun _ x y => halfRel k Q x y) () x y)
    (g : Hom₂ k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      (fun _ x y => halfRel k Q x y) () y z) :
    upHom₂ (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam x z (Hom₂.comp f g) =
      Hom₂.comp (upHom₂ hQ0 hQs hR lam x y f) (upHom₂ hQ0 hQs hR lam y z g) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
  rw [Hom₂.comp_mk, upHom₂_mk, upHom₂_mk, upHom₂_mk, Hom₂.comp_mk]
  exact Hom₂.mk_congr (map_mul (halfUp k α lam) m n)

/-- The lift of a homogeneous 2-morphism of `B`, for the degrees of the dots and crossings
given by a Cartan datum, is homogeneous of the same degree. -/
theorem upHom₂_mem_degree (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (C : QuantumGroup.CartanDatum I)
    (h : I → X →+ ℤ) (exDeg : Ex → ℤ) (lam : X) {x y : List I}
    {f : Hom₂ k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      (fun _ x y => halfRel k Q x y) () x y} {n : ℤ}
    (hf : f ∈ Hom₂.degree (halfDeg C.pairing) (fun _ x y => halfRel k Q x y) () x y n) :
    upHom₂ (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam x y f ∈
      Hom₂.degree (Gen.deg C h exDeg) R lam (upWord x) (upWord y) n := by
  obtain ⟨m, hm, hmn, rfl⟩ := Hom₂.mem_degree_iff.1 hf
  rw [upHom₂_mk]
  exact Hom₂.mk_mem_degree _ (halfUp_mem_homogeneousPart C h exDeg lam hmn)

end Cells

namespace B

open CategoryTheory

variable {Q : I → I → MvPolynomial (Fin 2) k}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

variable (R) in
/-- The 1-morphism of upward strands, from the weight `lam` to the weight `mu`, given by an
object of Rouquier's category `B`: the word `E_{s₁} ⋯ E_{sₙ} 1_λ` of the object
`E_{s₁} ⋯ E_{sₙ}`, in a 2-category presented with the generators `KacMoody.Gen`. -/
def upHom (f : obj k Q ⟶ obj k Q) (lam mu : X)
    (hf : wordAct (act α) (upWord f.1) lam = mu) :
    (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
  homMk (upWord f.1) hf

variable (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

/-- The `k`-linear map that draws the arrows of Rouquier's category `B` between two objects on
upward strands, as 2-morphisms between the 1-morphisms from `lam` to `mu` of a 2-category with
weights whose relations contain the common relations, for a matrix `Q` with zero diagonal. -/
def up {f g : obj k Q ⟶ obj k Q} (lam mu : X) (hf : wordAct (act α) (upWord f.1) lam = mu)
    (hg : wordAct (act α) (upWord g.1) lam = mu) :
    (f ⟶ g) →ₗ[k] (upHom (regEx := regEx) (domEx := domEx) (codEx := codEx) R f lam mu hf ⟶
      upHom R g lam mu hg) :=
  upHom₂ hQ0 hQs hR lam f.1 g.1

/-- The lift of the class of a span of diagrams is the class of its lift. -/
theorem up_cell {f g : obj k Q ⟶ obj k Q} (lam mu : X)
    (hf : wordAct (act α) (upWord f.1) lam = mu) (hg : wordAct (act α) (upWord g.1) lam = mu)
    {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () f.1 g.1) :
    up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hg (cell f g m hm) =
      cell (upHom R f lam mu hf) (upHom R g lam mu hg) (halfUp k α lam m)
        (halfUp_mem_cells lam hm) :=
  rfl

/-- The lift of an identity is the identity. -/
theorem up_id (f : obj k Q ⟶ obj k Q) (lam mu : X)
    (hf : wordAct (act α) (upWord f.1) lam = mu) :
    up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf (𝟙 f) =
      𝟙 (upHom R f lam mu hf) :=
  upHom₂_one hQ0 hQs hR lam f.1

/-- The lift of a composite is the composite of the lifts. -/
theorem up_comp {f g h : obj k Q ⟶ obj k Q} (η : f ⟶ g) (θ : g ⟶ h) (lam mu : X)
    (hf : wordAct (act α) (upWord f.1) lam = mu) (hg : wordAct (act α) (upWord g.1) lam = mu)
    (hh : wordAct (act α) (upWord h.1) lam = mu) :
    up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hh (η ≫ θ) =
      up hQ0 hQs hR lam mu hf hg η ≫ up hQ0 hQs hR lam mu hg hh θ :=
  upHom₂_comp hQ0 hQs hR lam η θ

/-- The lift of an idempotent is an idempotent. -/
theorem up_comp_self {f : obj k Q ⟶ obj k Q} {e : f ⟶ f} (he : e ≫ e = e) (lam mu : X)
    (hf : wordAct (act α) (upWord f.1) lam = mu) :
    up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf e ≫
        up hQ0 hQs hR lam mu hf hf e =
      up hQ0 hQs hR lam mu hf hf e := by
  rw [← up_comp, he]

/-- The lift of a homogeneous arrow of `B`, for the grading of a Cartan datum, is homogeneous
of the same degree for the grading by the degrees of the generators. -/
theorem up_mem_deg (C : QuantumGroup.CartanDatum I)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (h : I → X →+ ℤ) (exDeg : Ex → ℤ)
    (hRh : ∀ a x y ρ, ρ ∈ R a x y →
      ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)
    {f g : obj k Q ⟶ obj k Q} (lam mu : X) (hf : wordAct (act α) (upWord f.1) lam = mu)
    (hg : wordAct (act α) (upWord g.1) lam = mu) {η : f ⟶ g} {n : ℤ}
    (hη : η ∈ (grading k Q C hQ).deg f g n) :
    up hQ0 hQs hR lam mu hf hg η ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg (upHom R f lam mu hf)
        (upHom R g lam mu hg) n :=
  upHom₂_mem_degree hQ0 hQs hR C h exDeg lam hη

end B

end KacMoody
