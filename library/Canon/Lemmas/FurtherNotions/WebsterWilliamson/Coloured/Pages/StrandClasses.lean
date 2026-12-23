import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.EdgeFlags
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.PivotImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebMaps

/-!
# The classes of a strand

Let the strands of an edge of a web be split into strands of colour one. The classes of the indices
of one strand are the roots of a polynomial. Its coefficients come from the web before the strands
are split: they are the Chern classes of the vector bundle of the strand.

To prove this, another vertex and another edge are attached to the web. This does not change the
quotient stack. If an index is split off the new edge, then its class is a root of the polynomial,
and the powers of its class are a basis.

## Main definitions

* `WebsterWilliamson.Web.attach`: a web with another vertex and another edge.
* `WebsterWilliamson.Web.strandPolynomial`: the polynomial with the variables of a strand as roots.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.mul_left_eq_mul_right`: the classes of an index on
  both sides of a vertex.
* `WebsterWilliamson.QuotientStack.FlagTheory.PivotImage.exists_pull_eq`: the coefficients come from
  the web.
-/

open MvPolynomial

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

/-! ### The classes on both sides of a vertex -/

namespace Web

variable (W : Web N) (b : Fin N → Fin N)

/-- The web with another edge, which has no ends. -/
def withEdge : Web N where
  Vertex := W.Vertex
  Edge := Option W.Edge
  left a := some (W.left a)
  right a := some (W.right a)
  vertex := W.vertex
  edge x := x.elim b W.edge
  vertex_eq_of_left := W.vertex_eq_of_left
  vertex_eq_of_right := W.vertex_eq_of_right

/-- The map that forgets the new edge. -/
def fromWithEdge : (W.withEdge b).Hom W where
  vertex := id
  edge := some
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq _ _ _ := id

variable {W b}

/-- The new edge comes from one of the others. -/
def toWithEdge (x : W.Edge) (hx : ∀ i j, W.edge x i = W.edge x j → b i = b j) :
    W.Hom (W.withEdge b) where
  vertex := id
  edge y := y.getD x
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq
    | none => hx
    | some _ => fun _ _ ↦ id

/-- The matrix of a vertex relates the two edges at this vertex. -/
def edgeTranslation (k : Type) [CommRing k] (a : W.Vertex) :
    ((toWithEdge (W.right a) (W.vertex_eq_of_right a)).map k).Translation
      ((toWithEdge (W.left a) (W.vertex_eq_of_left a)).map k) where
  elem {A} _ _ x := ((W.withEdge (W.vertex a)).group A).symm
    fun | none => W.points A x a | some _ => 1
  elem_mapPoint {_ B} _ _ _ _ f _ := ((W.withEdge (W.vertex a)).group B).injective
    (funext fun | none => rfl | some y => (map_one (blockSubgroup.map (W.edge y) f.toRingHom)).symm)
  elem_smul_onPoints {A} _ _ x := (W.points A).injective (funext fun b ↦
    (congrArg (1 * W.points A x b * ·) inv_one).trans ((mul_one _).trans (one_mul _)))
  elem_smul {A} _ _ _ _ := ((W.withEdge (W.vertex a)).group A).injective (funext fun
    | none => Subtype.ext (inv_mul_cancel_right _ _)
    | some _ => (one_mul _).trans (mul_one _).symm)

end Web

namespace QuotientStack.FlagTheory

/-- If an index is a strand of colour one at a vertex, then its classes on both sides agree. -/
theorem mul_left_eq_mul_right {k R : Type} [CommRing k] [CommRing R] (T : FlagTheory.{w} k R)
    {W : Web N} (a : W.Vertex) {q : Fin N} (hq : ∀ j, W.vertex a j = W.vertex a q → j = q)
    (hl : ∀ j, W.edge (W.left a) j = W.edge (W.left a) q → j = q)
    (hr : ∀ j, W.edge (W.right a) j = W.edge (W.right a) q → j = q) :
    T.mul (W.strandCharacter k (W.left a) q hl) = T.mul (W.strandCharacter k (W.right a) q hr) := by
  refine LinearMap.ext fun y ↦ ?_
  let π := W.fromWithEdge (W.vertex a)
  let f := Web.toWithEdge _ (W.vertex_eq_of_left a)
  let g := Web.toWithEdge _ (W.vertex_eq_of_right a)
  have hπ : (π.map k).IsSmooth := π.isSmooth_map k Function.injective_id fun _ _ _ ↦ id
  have hf : (f.map k).IsSmooth := f.isSmooth_map k Function.injective_id fun _ _ _ ↦ id
  have hg : (g.map k).IsSmooth := g.isSmooth_map k Function.injective_id fun _ _ _ ↦ id
  have hθ : ((π.comp f).map k).IsEquivalence := (π.comp f).isEquivalence_map_of_bijective k
    Function.bijective_id Function.bijective_id (fun _ _ _ ↦ id) fun _ _ _ ↦ id
  obtain ⟨y, rfl⟩ := (T.bijective_pull hθ.isAffineBundle).2 y
  let χ := (W.withEdge (W.vertex a)).strandCharacter k none q hq
  have h := T.pull_pull_of_eq hπ hf hθ.isAffineBundle.isSmooth (Web.Hom.map_comp ..) y
  refine (congrArg _ h.symm).trans ((T.pull_mul hf (χ' := χ) (fun _ _ _ _ ↦ rfl) _).symm.trans
    (.trans ?_ (congrArg _ h)))
  rw [← T.pull_eq (Web.edgeTranslation k a) hg hf]
  exact T.pull_mul hg (χ' := χ) (fun _ _ _ _ ↦ rfl) _

/-- The class of a pivot on the right is a root of the polynomial whose roots are the classes of its
block on the left. -/
theorem PivotImage.eval_eq_zero {k R : Type} [Field k] [CommRing R] {T : FlagTheory.{w} k R}
    (I : T.PivotImage (N := N)) {V : Web N} (p : V.Pivot)
    (hp : Function.Injective (V.edge (V.left p.vertex))) (z : T.H (V.stack k)) :
    T.eval (Web.Pivot.coordinate hp k) ((X (some p.index) - X none) *
      ∏ i : p.Rest, (X (some i.1) - X none)) z = 0 := by
  obtain ⟨y, hy⟩ := (T.bijective_pull (p.isAffineBundle_elimination k)).2
    (T.pull (p.entry k).openPart.isSmooth_inclusion z)
  have hq (j) (hj : p.web.vertex p.vertex j = p.web.vertex p.vertex p.index) : j = p.index :=
    (p.blocks_vertex_eq_iff.1 hj).resolve_right fun h ↦ h.2.1 rfl
  have h₁ := I.push_mul p hp (χ := Web.Pivot.coordinate hp k (some p.index))
    (χ' := p.web.strandCharacter k _ p.index p.eq_of_left) (fun _ _ _ _ ↦ rfl) y
  have h₂ := I.push_mul p hp (χ := Web.Pivot.coordinate hp k none)
    (χ' := p.web.strandCharacter k _ p.index p.eq_of_right) (fun _ _ _ _ ↦ rfl) y
  rw [map_mul, Module.End.mul_apply, ← I.push_eq p hp hy, map_sub, T.eval_X, T.eval_X,
    LinearMap.sub_apply, ← h₁, ← h₂, sub_eq_zero]
  exact congrArg _ (LinearMap.congr_fun (T.mul_left_eq_mul_right (W := p.web) p.vertex hq _ _) y)

end QuotientStack.FlagTheory

/-! ### A web with another vertex and another edge -/

namespace Web

/-- Another vertex is attached on the right of an edge, and another edge on the right of this
vertex. -/
def attach (W : Web N) (x : W.Edge) {c b : Fin N → Fin N}
    (hc : ∀ i j, W.edge x i = W.edge x j → c i = c j) (hb : ∀ i j, b i = b j → c i = c j) :
    Web N where
  Vertex := Option W.Vertex
  Edge := Option W.Edge
  left a := some (a.elim x W.left)
  right := Option.map W.right
  vertex a := a.elim c W.vertex
  edge y := y.elim b W.edge
  vertex_eq_of_left
    | none => hc
    | some a => W.vertex_eq_of_left a
  vertex_eq_of_right
    | none => hb
    | some a => W.vertex_eq_of_right a

variable {W : Web N} {x : W.Edge} {c b : Fin N → Fin N}
  (hc : ∀ i j, W.edge x i = W.edge x j → c i = c j) (hb : ∀ i j, b i = b j → c i = c j) (q : Fin N)

instance [Finite W.Vertex] : Finite (W.attach x hc hb).Vertex :=
  inferInstanceAs (Finite (Option W.Vertex))

instance [Finite W.Edge] : Finite (W.attach x hc hb).Edge :=
  inferInstanceAs (Finite (Option W.Edge))

/-- The map that forgets the new vertex and the new edge. -/
def fromAttach : (W.attach x hc hb).Hom W where
  vertex := some
  edge := some
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq _ _ _ := id

theorem isSmooth_fromAttach (k : Type) [CommRing k] : ((fromAttach hc hb).map k).IsSmooth :=
  (fromAttach hc hb).isSmooth_map k (Option.some_injective _) fun _ _ _ ↦ id

theorem isEquivalence_fromAttach (k : Type) [CommRing k] :
    ((fromAttach hc fun _ _ ↦ id).map k).IsEquivalence :=
  Hom.isEquivalence_map (a₀ := none) (fun _ _ _ ↦ id) (Option.some_injective _)
    (Set.isCompl_range_some_none _).eq_compl (Option.some_injective _)
    (Set.isCompl_range_some_none _).eq_compl (fun _ _ _ ↦ id) (Option.some_ne_none x)
    fun _ _ ↦ id

theorem eq_of_splitBlocks (i j : Fin N) (h : splitBlocks c q i = splitBlocks c q j) : c i = c j :=
  ((splitBlocks_eq_iff c q).1 h).elim (congrArg c) fun h ↦ h.2.2

/-- An index is split off the new edge. -/
abbrev attachSplit : Web N :=
  W.attach x hc (eq_of_splitBlocks q)

/-- The index merges with its strand. -/
def fromAttachSplit : (attachSplit hc q).Hom (W.attach x hc fun _ _ ↦ id) where
  vertex := id
  edge := id
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq
    | none => eq_of_splitBlocks q
    | some _ => fun _ _ ↦ id

theorem isSplit_fromAttachSplit : (fromAttachSplit hc q).IsSplit none q where
  bijective_vertex := Function.bijective_id
  bijective_edge := Function.bijective_id
  vertex_eq _ _ _ := id
  edge_eq {y} hy := by
    cases y
    exacts [(hy rfl).elim, fun _ _ ↦ id]
  edge_eq_iff _ _ := splitBlocks_eq_iff c q

end Web

namespace QuotientStack.FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] (T : FlagTheory.{w} k R)

/-- The powers of a class remain a basis over the target of a map that does not change the
cohomology. -/
theorem bijective_powerSum_of_bijective_pull {S S' U : QuotientStack k} {φ : Map S S'}
    {hφ : φ.IsSmooth} {ψ : Map S' U} {hψ : ψ.IsSmooth} {θ : Map S U} (hθ : θ.IsSmooth)
    (h : ψ.comp φ = θ) {χ : Character S} {n : ℕ} (h₁ : Function.Bijective (T.powerSum hφ χ n))
    (h₂ : Function.Bijective (T.pull hψ)) : Function.Bijective (T.powerSum hθ χ n) := by
  convert h₁.comp (Function.Bijective.comp_left h₂)
  funext y
  rw [Function.comp_apply, powerSum_apply, powerSum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (T.pull_pull_of_eq hψ hφ hθ h _).symm

/-- The powers of the class of the index that is split off the new edge are a basis. -/
theorem bijective_powerSum_fromAttach {W : Web N} [Finite W.Vertex] [Finite W.Edge] {x : W.Edge}
    {c : Fin N → Fin N} (hc : ∀ i j, W.edge x i = W.edge x j → c i = c j) (q : Fin N) :
    Function.Bijective (T.powerSum (Web.isSmooth_fromAttach hc (Web.eq_of_splitBlocks q) k)
      (Web.isSplit_fromAttachSplit hc q).character
        (Finset.univ.filter fun i ↦ c i = c q).card) := by
  have h : ((Web.fromAttach hc fun _ _ ↦ id).map k).comp ((Web.fromAttachSplit hc q).map k) =
      (Web.fromAttach hc (Web.eq_of_splitBlocks q)).map k := Web.Hom.map_comp ..
  exact T.bijective_powerSum_of_bijective_pull _ h
    ((funext (T.powerSum_apply _ _)) ▸ T.bijective_split (Web.isSplit_fromAttachSplit hc q))
    (T.bijective_pull (Web.isEquivalence_fromAttach hc k).isAffineBundle)

end QuotientStack.FlagTheory

/-! ### The polynomial of a strand -/

namespace Web

variable (W : Web N) (x : W.Edge) (q : Fin N)

theorem edge_eq_of_flagsAt (i j : Fin N)
    (h : (W.flagsAt {x}).edge x i = (W.flagsAt {x}).edge x j) : W.edge x i = W.edge x j :=
  (W.fromFlagsAt {x}).edge_eq x i j h

/-- The strands of an edge are split, and an index is split off the new edge. -/
abbrev attachFlags : Web N :=
  attachSplit (W := W.flagsAt {x}) (W.edge_eq_of_flagsAt x) q

/-- The strands merge again. -/
def fromAttachFlags : (W.attachFlags x q).Hom (attachSplit (x := x) (fun _ _ ↦ id) q) where
  vertex := id
  edge := id
  left_vertex
    | none => rfl
    | some _ => rfl
  right_vertex
    | none => rfl
    | some _ => rfl
  vertex_eq
    | none => fun _ _ ↦ id
    | some _ => fun _ _ ↦ id
  edge_eq
    | none => fun _ _ ↦ id
    | some y => (W.fromFlagsAt {x}).edge_eq y

theorem isSmooth_fromAttachFlags (k : Type) [CommRing k] :
    ((W.fromAttachFlags x q).map k).IsSmooth :=
  (W.fromAttachFlags x q).isSmooth_map k Function.injective_id fun
    | none => fun _ _ ↦ id
    | some _ => fun _ _ ↦ id

theorem injective_edge_attachFlags : Function.Injective ((W.attachFlags x q).edge (some x)) := by
  have h : (W.flagsAt {x}).edge x = id := flagsAt_edge_of_mem (Set.mem_singleton x)
  exact fun _ _ h' ↦ (congrFun h _).symm.trans (h'.trans (congrFun h _))

/-- The index as a pivot. -/
def attachPivot : (W.attachFlags x q).Pivot where
  vertex := none
  index := q
  eq_of_left _ h := W.injective_edge_attachFlags x q h
  eq_of_right _ h := ((splitBlocks_eq_iff (W.edge x) q).1 h).resolve_right fun h ↦ h.2.1 rfl

/-- The polynomial with the variables of the strand of an index as roots. -/
def strandPolynomial (R : Type) [CommRing R] : Polynomial (MvPolynomial (Fin N) R) :=
  ∏ i ∈ Finset.univ.filter fun i ↦ W.edge x i = W.edge x q, (Polynomial.X - Polynomial.C (X i))

theorem natDegree_strandPolynomial (R : Type) [CommRing R] [Nontrivial R] :
    (W.strandPolynomial x q R).natDegree = W.strandSize x q :=
  Polynomial.natDegree_finsetProd_X_sub_C_eq_card ..

theorem coeff_strandPolynomial (R : Type) [CommRing R] [Nontrivial R] :
    (W.strandPolynomial x q R).coeff (W.strandSize x q) = 1 :=
  W.natDegree_strandPolynomial x q R ▸ (Polynomial.monic_prod_X_sub_C _ _).coeff_natDegree

/-- The polynomial whose roots are the other variables of the strand. -/
theorem coeff_prod_eq_sum (R : Type) [CommRing R] [Nontrivial R] {S : Finset (Fin N)}
    (hS : ∀ i, i ∈ S ↔ i ≠ q ∧ W.edge x i = W.edge x q) (a : ℕ) :
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin N) R))).coeff a =
      ∑ b ∈ Finset.Icc (a + 1) (W.strandSize x q),
        X q ^ (b - (a + 1)) * (W.strandPolynomial x q R).coeff b := by
  obtain rfl : S = (Finset.univ.filter fun i ↦ W.edge x i = W.edge x q).erase q := by
    ext i
    simp [hS]
  have h : W.strandPolynomial x q R = (Polynomial.X - Polynomial.C (X q)) * _ :=
    (Finset.mul_prod_erase _ _ (by simp)).symm
  rw [← W.natDegree_strandPolynomial x q R, ← Polynomial.coeff_divByMonic_X_sub_C, h,
    Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)]

end Web

namespace QuotientStack.FlagTheory.PivotImage

variable {k R : Type} [Field k] [CommRing R] {T : FlagTheory.{w} k R} (I : T.PivotImage (N := N))
  (W : Web N) (x : W.Edge) (q : Fin N)

include I

/-- The class of the index that is split off the new edge is a root. -/
theorem eval_strandPolynomial (z : T.H ((W.attachFlags x q).stack k)) :
    T.eval (Web.Pivot.coordinate (p := W.attachPivot x q) (W.injective_edge_attachFlags x q) k)
      ((W.strandPolynomial x q R).eval₂ (rename some).toRingHom (X none)) z = 0 := by
  let S := Finset.univ.filter fun i ↦ W.edge x i = W.edge x q
  have hS : (∏ i ∈ S, (X (some i) - X none) : MvPolynomial (Option (Fin N)) R) =
      (X (some q) - X none) * ∏ i : (W.attachPivot x q).Rest, (X (some i.1) - X none) := by
    rw [← Finset.mul_prod_erase S _ (a := q) (by simp [S])]
    exact congrArg _ (Finset.prod_subtype (S.erase q)
      (fun i ↦ by simp [S] : ∀ i, i ∈ S.erase q ↔ i ≠ q ∧ W.edge x i = W.edge x q) _)
  have h : (W.strandPolynomial x q R).eval₂ (rename some).toRingHom (X none) =
      (-1) ^ S.card * ((X (some q) - X none) * ∏ i : (W.attachPivot x q).Rest,
        (X (some i.1) - X none)) := by
    rw [← hS, ← Finset.prod_neg, Web.strandPolynomial, Polynomial.eval₂_finsetProd]
    simp [S]
  rw [h, map_mul, Module.End.mul_apply]
  exact (congrArg _ (I.eval_eq_zero (W.attachPivot x q) _ z)).trans (map_zero _)

/-- **The coefficients of the polynomial of a strand** come from the web before the strands are
split. -/
theorem exists_pull_eq [Finite W.Vertex] [Finite W.Edge] (w : T.H (W.stack k)) (a : ℕ) :
    ∃ u, T.pull (W.isSmooth_fromFlagsAt {x} k) u = T.eval (W.edgeCharacter k x)
      ((W.strandPolynomial x q R).coeff a) (T.pull (W.isSmooth_fromFlagsAt {x} k) w) := by
  obtain hR | hR := subsingleton_or_nontrivial R
  · have := Module.subsingleton R (T.H ((W.flagsAt {x}).stack k))
    exact ⟨0, Subsingleton.elim _ _⟩
  let P := W.strandPolynomial x q R
  let n := (Finset.univ.filter fun i ↦ W.edge x i = W.edge x q).card
  have hn : P.natDegree = n := W.natDegree_strandPolynomial x q R
  let χ := Web.Pivot.coordinate (p := W.attachPivot x q) (W.injective_edge_attachFlags x q) k
  let η := (Web.isSplit_fromAttachSplit (W := W) (x := x) (fun _ _ ↦ id) q).character (k := k)
  have hV : ((Web.fromAttach (W := W.flagsAt {x}) (W.edge_eq_of_flagsAt x)
    (Web.eq_of_splitBlocks q)).map k).IsSmooth := Web.isSmooth_fromAttach _ _ k
  have hW : ((Web.fromAttach (W := W) (x := x) (fun _ _ ↦ id)
    (Web.eq_of_splitBlocks q)).map k).IsSmooth := Web.isSmooth_fromAttach _ _ k
  have hψ : ((W.fromAttachFlags x q).map k).IsSmooth := W.isSmooth_fromAttachFlags x q k
  let z := T.pull (W.isSmooth_fromFlagsAt {x} k) w
  let v (a : ℕ) := T.eval (W.edgeCharacter k x) (P.coeff a) z
  have hv : v n = z := by
    have h : P.coeff n = 1 := W.coeff_strandPolynomial x q R
    simp [v, h]
  have h₁ (a : ℕ) : T.eval χ ((rename some).toRingHom (P.coeff a) * X none ^ a) (T.pull hV z) =
      (T.mul (χ none) ^ a) (T.pull hV (v a)) := by
    rw [mul_comm, map_mul, Module.End.mul_apply, map_pow, T.eval_X]
    exact congrArg _ (T.pull_eval hV (χ := χ) (χ' := W.edgeCharacter k x) (σ := some)
      (fun _ _ _ _ _ ↦ rfl) _ _).symm
  have h₂ (j : ℕ) (u : T.H (W.stack k)) : T.pull hψ ((T.mul η ^ j) (T.pull hW u)) =
      (T.mul (χ none) ^ j) (T.pull hV (T.pull (W.isSmooth_fromFlagsAt {x} k) u)) := by
    rw [T.pull_mul_pow hψ (χ := χ none) fun _ _ _ _ ↦ rfl, T.pull_pull, T.pull_pull]
    rfl
  obtain ⟨y, hy⟩ := (T.bijective_powerSum_fromAttach (x := x) (fun _ _ ↦ id) q).2
    ((T.mul η ^ n) (T.pull hW w))
  replace hy := congrArg (T.pull hψ) hy
  rw [h₂, powerSum_apply, map_sum] at hy
  have h₃ := I.eval_strandPolynomial W x q (T.pull hV z)
  rw [Polynomial.eval₂_eq_sum_range, map_sum, LinearMap.sum_apply,
    Finset.sum_congr rfl fun a _ ↦ h₁ a, hn, Finset.sum_range_succ, Finset.sum_range, hv] at h₃
  have h₄ : T.powerSum hV (χ none) n
      (fun a ↦ v a + T.pull (W.isSmooth_fromFlagsAt {x} k) (y a)) = 0 := by
    rw [powerSum_apply, ← h₃, ← hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [h₂, map_add, map_add]
  have h₅ := (T.bijective_powerSum_fromAttach (W.edge_eq_of_flagsAt x) q).1
    (h₄.trans (map_zero _).symm)
  obtain ha | rfl | ha := lt_trichotomy a n
  · exact ⟨-y ⟨a, ha⟩, (map_neg _ _).trans (eq_neg_of_add_eq_zero_left (congrFun h₅ ⟨a, ha⟩)).symm⟩
  · exact ⟨w, hv.symm⟩
  · refine ⟨0, (map_zero _).trans ?_⟩
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hn.trans_lt ha), map_zero, LinearMap.zero_apply]

end QuotientStack.FlagTheory.PivotImage

end WebsterWilliamson
