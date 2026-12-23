/-
Alternating extensions of simplicial cochains: those of the proofs are the official ones.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormOrder
import Canon.Published2.SimplicialCup.Alternating

/-!
# Alternating extensions of simplicial cochains

In the proofs a real cochain of an ordered simplicial complex is a function on the simplices, each
listed in the order of the complex, and `Canon.CupOrder.altExt` extends it to all lists of vertices
by a sum over the permutations.  Officially the vertices are totally ordered, a cochain is a linear
map on the simplicial chain complex, and `Published2.SimplicialCup.alternate` is its value on an
oriented simplex.  For every total order of the vertices the two kinds of cochains correspond to
each other, and corresponding cochains have the same alternating extension.

## Main definitions and results

* `Published2.Links.SimplicialCup.cochainEquiv`: the official cochain of a cochain of the proofs.
* `Published2.Links.SimplicialCup.alternate_cochainEquiv`: the alternating extensions agree.
* `Published2.Links.SimplicialCup.alternated_eq`: the same for oriented combinatorial 4-manifolds,
  where the two cochains have the same values on all simplices.
-/

open Canon.CupOrder Equiv

noncomputable section

namespace Published2.Links.SimplicialCup

open Published2.SimplicialCup

variable {V : Type*} [DecidableEq V] [LinearOrder V] {n : ℕ}

section Official

variable {K : AbstractSimplicialComplex V}

/-- The official cochains are the functions on the simplices. -/
def valueEquiv (K : AbstractSimplicialComplex V) (n : ℕ) :
    ((K.simplicialChainComplex ℝ).X n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (K.Simplex n → ℝ) :=
  (Finsupp.llift ℝ ℝ ℝ (K.Simplex n)).symm

/-- The official alternating extension at a list of the vertices of a simplex. -/
theorem alternate_of_image_eq (φ : (K.simplicialChainComplex ℝ).X n →ₗ[ℝ] ℝ) {s : K.Simplex n}
    {v : Fin (n + 1) → V} (hv : Function.Injective v) (hs : Finset.univ.image v = s.vertices) :
    alternate φ v = Perm.sign (Tuple.sort v) • valueEquiv K n φ s := by
  have hs' : @Finset.image _ _ (fun a b => LinearOrder.toDecidableEq a b) v Finset.univ =
      s.vertices := by
    rw [← hs]
    congr!
  rw [alternate, dif_pos ⟨hv, hs' ▸ s.mem⟩]
  exact congrArg (fun s => _ • valueEquiv K n φ s) (AbstractSimplicialComplex.Simplex.ext hs')

/-- A list of the vertices of a simplex, sorted, is the increasing list. -/
theorem comp_sort_eq_vertex {s : K.Simplex n} {v : Fin (n + 1) → V} (hv : Function.Injective v)
    (hs : Finset.univ.image v = s.vertices) : v ∘ Tuple.sort v = s.vertex :=
  funext fun i => (Finset.orderEmbOfFin_eq_of_strictMono _
    (fun _ => hs ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
    ((Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)) i).symm

end Official

variable (K : Canon.OrderedSimplicialComplex V)

/-- The alternating extension of the proofs at a list of the vertices of a simplex. -/
theorem altExt_of_image_eq (z : K.Simplex n → ℝ) {s : K.toAbstractSimplicialComplex.Simplex n}
    {v : Fin (n + 1) → V} (hv : Function.Injective v) (hs : Finset.univ.image v = s.vertices) :
    altExt K z v = Perm.sign (Tuple.sort v) • altExt K z s.vertex := by
  rw [← comp_sort_eq_vertex hv hs, altExt_comp, Units.smul_def, zsmul_eq_mul, ← mul_assoc,
    ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- **Cochains.**  The cochains of the proofs on an ordered complex are the official cochains for a
total order of the vertices: the value of the official cochain on a simplex is that of the
alternating extension on the increasing list of the vertices. -/
def cochainEquiv (n : ℕ) : (K.Simplex n → ℝ) ≃ₗ[ℝ] ((K.simplicialChainComplex ℝ).X n →ₗ[ℝ] ℝ) :=
  LinearEquiv.trans
    { toFun := fun z s => altExt K z s.vertex
      map_add' := fun z z' => funext fun s => altExt_add K z z' _
      map_smul' := fun c z => funext fun s => altExt_smul K c z _
      invFun := fun w t => Perm.sign (Tuple.sort t.1) • w ⟨t.vertices, t.2.2, t.card_vertices⟩
      left_inv := fun z => funext fun t =>
        (altExt_of_image_eq K z t.injective rfl).symm.trans (altExt_simplex K z t)
      right_inv := fun w => funext fun s => by
        obtain ⟨t, ht⟩ := Canon.OrderedSimplicialComplex.exists_simplex (K := K) s.mem s.card_eq
        have h := altExt_of_image_eq K (fun t : K.Simplex n =>
          Perm.sign (Tuple.sort t.1) • w ⟨t.vertices, t.2.2, t.card_vertices⟩) t.injective ht
        rw [altExt_simplex] at h
        exact (smul_left_cancel _ h).symm.trans
          (congrArg w (AbstractSimplicialComplex.Simplex.ext ht)) }
    (valueEquiv K.toAbstractSimplicialComplex n).symm

/-- The value of the official cochain on a simplex. -/
theorem valueEquiv_cochainEquiv (z : K.Simplex n → ℝ)
    (s : K.toAbstractSimplicialComplex.Simplex n) :
    valueEquiv _ n (cochainEquiv K n z) s = altExt K z s.vertex :=
  congrFun ((valueEquiv K.toAbstractSimplicialComplex n).apply_symm_apply _) s

/-- **Alternating extensions.**  For every ordered complex, every total order of its vertices and
every cochain, the alternating extension `Canon.CupOrder.altExt` of the proofs is the official one
of the official cochain. -/
theorem alternate_cochainEquiv (z : K.Simplex n → ℝ) :
    alternate (cochainEquiv K n z) = altExt K z := funext fun v => by
  by_cases h : Function.Injective v ∧ Finset.univ.image v ∈ K.faces
  · let s : K.toAbstractSimplicialComplex.Simplex n := ⟨Finset.univ.image v, h.2, by
      rw [Finset.card_image_of_injective _ h.1, Finset.card_fin]⟩
    rw [alternate_of_image_eq (s := s) _ h.1 rfl, altExt_of_image_eq (s := s) K z h.1 rfl,
      valueEquiv_cochainEquiv]
  · rw [altExt_eq_zero K z v h]
    exact dif_neg fun h' => h ⟨h'.1,
      show Finset.univ.image v ∈ K.toAbstractSimplicialComplex by convert h'.2⟩

/-- If the order of every simplex is the one induced from the order of all vertices, the official
cochain has the same values on the simplices. -/
theorem valueEquiv_cochainEquiv_of_lt (hK : ∀ v w, K.rel v w → v < w) (z : K.Simplex n → ℝ)
    (t : K.Simplex n) :
    valueEquiv _ n (cochainEquiv K n z) ⟨t.vertices, t.2.2, t.card_vertices⟩ = z t := by
  have h : StrictMono t.1 := fun i j hij => hK _ _ (t.2.1 i j hij)
  rw [valueEquiv_cochainEquiv, ← comp_sort_eq_vertex t.injective rfl,
    Tuple.sort_eq_refl_iff_monotone.2 h.monotone]
  exact altExt_simplex K z t

omit [LinearOrder V] in
/-- **Alternating cochains of 4-manifolds.**  The alternating function `M.alternated z` of a cochain
`z` of degree two on an oriented combinatorial 4-manifold is the official alternating extension, for
the order of the vertices of `M`, of the cochain with the same values on the simplices. -/
theorem alternated_eq [Fintype V] (M : Canon.OrientedCombinatorialFourManifold V)
    (z : M.Simplex 2 → ℝ) :
    let := M.order
    let φ := cochainEquiv M.toOrderedSimplicialComplex 2 z
    M.alternated z = alternate φ ∧ ∀ t : M.Simplex 2,
      valueEquiv M.toAbstractSimplicialComplex 2 φ ⟨t.vertices, t.2.2, t.card_vertices⟩ = z t :=
  let := M.order
  ⟨(alternate_cochainEquiv M.toOrderedSimplicialComplex z).symm,
    valueEquiv_cochainEquiv_of_lt _ (fun v w h => ((M.rel_iff v w).1 h).1) z⟩

end Published2.Links.SimplicialCup
