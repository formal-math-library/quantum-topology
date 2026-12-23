/-
The large algebra of a connection: the corner of a matrix algebra and the large string algebra.
-/
import Canon.Lemmas.Links2.Paragroup.EmbeddingTrace
import Canon.Lemmas.Links2.Proofs.Subfactor.StringTrace
import Canon.Lemmas.Links2.Proofs.Subfactor.TransferMatrix
import Canon.Lemmas.Subfactor.Connection.Big

/-!
# The large algebra of a connection

For a connection `γ` the library has two constructions of the algebra into which it maps the string
algebra of the upper graph: `Subfactor.Connection.Big` is the corner, cut out by the sector
projection, of the matrices over the string algebra of the lower graph whose rows and columns are
the vertical edges; `BiunitaryConnection.large` is a graph, whose paths are a vertical edge followed
by a path of the lower graph, and the algebra is the string algebra of that graph. They agree for
every connection, together with what belongs to them:

* `bigEquiv`: the two algebras are isomorphic as star algebras, a matrix going to the large strings
  among its entries;
* `bigEquiv_ι`: the isomorphism takes the inclusion `ι` to the embedding
  `BiunitaryConnection.embedding`;
* `tr_bigEquiv`: it takes the trace `bigTr` to the trace of the string algebra;
* `mem_bigLevel_iff`: it takes `bigLevel n` to the strings of length `n`.
-/

open Matrix hiding row col
open Published2.Links.Amplitudes
open Published2.Paragroup (BiunitaryConnection)

namespace Published2.Links.LargeAlgebra

variable {K L : Subfactor.StringGraph} [Nonempty K.V] {γ : Subfactor.Connection K L} {n : ℕ}

/-- The path in the lower graph starts at the lower end of the vertical edge. -/
theorem lower_zero : ∀ {n : ℕ} {d : L.V} (p : (official γ).large.Path n d),
    γ.t (first p) = (lower p).1.1 0
  | _, _, .start s => s.2.2.2.2
  | _, _, .snoc e p => (lower_zero p).trans
      (congrArg (fun q => q.1 0) (Subfactor.StringGraph.Path.init_snoc _ _ (adj_lower e p))).symm

/-- A vertical edge and a path of the lower graph from its lower end to `d` are a path of the large
graph to `d`. -/
theorem exists_path {e : γ.E} {q : L.Path n} (h : γ.t e = q.1 0) {d : L.V} (hd : q.last = d) :
    ∃ p : (official γ).large.Path n d, first p = e ∧ (lower p).1 = q := by
  subst hd
  obtain ⟨p, hp⟩ := exists_row q h
  exact ⟨p, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

variable (γ n) in
/-- The paths of the large graph are the pairs of a vertical edge and a path of the lower graph from
its lower end. -/
noncomputable def pathEquiv :
    (Σ d, (official γ).large.Path n d) ≃ {x : γ.E × L.Path n // γ.t x.1 = x.2.1 0} :=
  .ofBijective (fun p => ⟨row p.2, lower_zero p.2⟩) ⟨by
    rintro ⟨d, p⟩ ⟨d', p'⟩ h
    have h' : row p = row p' := congrArg Subtype.val h
    obtain rfl : d = d' :=
      (lower p).2.symm.trans ((congrArg (fun x => x.2.last) h').trans (lower p').2)
    rw [row_injective h'], fun x => by
    obtain ⟨p, hp⟩ := exists_row x.1.2 x.2
    exact ⟨⟨_, p⟩, Subtype.ext hp⟩⟩

/-- The path that belongs to a vertical edge and a path of the lower graph ends where that does. -/
theorem fst_pathEquiv_symm (x : {x : γ.E × L.Path n // γ.t x.1 = x.2.1 0}) :
    ((pathEquiv γ n).symm x).1 = x.1.2.last := by
  obtain ⟨p, rfl⟩ := (pathEquiv γ n).surjective x
  rw [Equiv.symm_apply_apply]
  exact (lower p.2).2.symm

/-- A sum over the paths to a vertex of the large graph is a sum over the vertical edges and the
paths of the lower graph. -/
theorem sum_path {M : Type*} [AddCommMonoid M] (d : L.V) (f : γ.E → L.Path n → M)
    (h0 : ∀ e q, γ.t e ≠ q.1 0 → f e q = 0) (hd : ∀ e q, q.last ≠ d → f e q = 0) :
    ∑ p : (official γ).large.Path n d, f (first p) (lower p).1 = ∑ e, ∑ q, f e q := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective row row_injective _ _ (fun x hx => ?_) fun p => rfl
  by_contra hne
  obtain ⟨p, hp, hp'⟩ := exists_path (by_contra fun h => hne (h0 _ _ h))
    (by_contra fun h => hne (hd _ _ h))
  exact hx ⟨p, Prod.ext hp hp'⟩

variable (γ n) in
/-- The large strings in a matrix of strings in the lower graph. -/
def compress : Matrix γ.E γ.E (L.Level n) →ₗ[ℂ] (official γ).large.Level n where
  toFun a := fun _ => Matrix.of fun p p' =>
    (a (first p) (first p')).1 (lower p).1 (lower p').1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Longer strings of a matrix give the longer large strings. -/
theorem compress_map_inclSucc (a : Matrix γ.E γ.E (L.Level n)) :
    compress γ (n + 1) (a.map (L.inclSucc n)) = (official γ).large.incl n (compress γ n a) := by
  ext w p q
  cases p with | snoc e p
  cases q with | snoc f q
  change (L.inclSucc n (a (first p) (first q))).1 (lower (.snoc e p)).1
    (lower (.snoc f q)).1 = _
  have hp : (lower (.snoc e p)).1.init = (lower p).1 :=
    Subfactor.StringGraph.Path.init_snoc _ _ ((lower p).2.symm ▸ StringAlgebra.adj_of_edgeTo e)
  have hq : (lower (.snoc f q)).1.init = (lower q).1 :=
    Subfactor.StringGraph.Path.init_snoc _ _ ((lower q).2.symm ▸ StringAlgebra.adj_of_edgeTo f)
  rw [Subfactor.StringGraph.inclSucc_apply,
    if_pos ((lower (.snoc e p)).2.trans (lower (.snoc f q)).2.symm), hp, hq]
  obtain rfl | h := eq_or_ne e f
  · exact ((official γ).large.incl_apply n (compress γ n a) e p q).symm
  · rw [Paragroup.StringGraph.incl_apply_of_ne _ h]
    exact (a _ _).2 _ _ fun h' => h (StringAlgebra.edgeTo_ext
      ((lower p).2.symm.trans (h'.trans (lower q).2)))

variable (γ) in
/-- The large strings in a matrix over the string algebra of the lower graph. -/
noncomputable def compressAlg : Matrix γ.E γ.E L.Alg →ₗ[ℂ] (official γ).large.Alg :=
  ∑ e, ∑ e', (StarTower.liftLinear (A := fun n => L.Level n) (f := L.inclSucc)
    (fun n => ((official γ).large.ofLevel n).toAlgHom.toLinearMap ∘ₗ compress γ n ∘ₗ
      Matrix.singleLinearMap ℂ e e') fun n a => by
        refine (congrArg ((official γ).large.ofLevel (n + 1)) ?_).trans
          ((official γ).large.ofLevel_incl n _)
        refine Eq.trans ?_ (compress_map_inclSucc (Matrix.single e e' a))
        exact congrArg (compress γ (n + 1)) (Matrix.map_single _ _ _ (L.inclSucc n)).symm) ∘ₗ
    Matrix.entryLinearMap ℂ L.Alg e e'

/-- On strings of one length `compressAlg` is `compress`. -/
theorem compressAlg_map (a : Matrix γ.E γ.E (L.Level n)) :
    compressAlg γ (a.map (L.ofLevel n)) = (official γ).large.ofLevel n (compress γ n a) := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single a]
  simp only [map_sum]
  simp only [compressAlg, LinearMap.sum_apply]
  rfl

omit [Nonempty K.V] in
/-- Two matrices over the string algebra of the lower graph come from strings of one length. -/
theorem exists_map (y z : Matrix γ.E γ.E L.Alg) :
    ∃ n, ∃ a b : Matrix γ.E γ.E (L.Level n), a.map (L.ofLevel n) = y ∧ b.map (L.ofLevel n) = z := by
  have h : ∀ x : γ.E × γ.E, ∃ n, y x.1 x.2 ∈ L.level n ∧ z x.1 x.2 ∈ L.level n := fun x => by
    obtain ⟨n, a, b, ha, hb⟩ := L.exists_ofLevel₂ (y x.1 x.2) (z x.1 x.2)
    exact ⟨n, ⟨a, ha⟩, b, hb⟩
  choose f hf using h
  have hy : ∀ e e', ∃ a, L.ofLevel (Finset.univ.sup f) a = y e e' := fun e e' =>
    L.level_mono (Finset.le_sup (f := f) (Finset.mem_univ (e, e'))) (hf (e, e')).1
  have hz : ∀ e e', ∃ a, L.ofLevel (Finset.univ.sup f) a = z e e' := fun e e' =>
    L.level_mono (Finset.le_sup (f := f) (Finset.mem_univ (e, e'))) (hf (e, e')).2
  choose a ha using hy
  choose b hb using hz
  exact ⟨_, .of a, .of b, Matrix.ext ha, Matrix.ext hb⟩

section Corner

variable {y z : γ.Big} {a b : Matrix γ.E γ.E (L.Level n)} (ha : a.map (L.ofLevel n) = y.1)

include ha

omit [Nonempty K.V] in
/-- In the large algebra the left path starts at the lower end of the left vertical edge. -/
theorem apply_eq_zero_left {e e' : γ.E} {p q : L.Path n} (h : γ.t e ≠ p.1 0) :
    (a e e').1 p q = 0 := by
  have h1 := congrFun₂ y.sector_one_mul e e'
  rw [← ha, γ.sector_one, Matrix.diagonal_mul, ← L.ofLevel_startProj n, Matrix.map_apply,
    ← map_mul] at h1
  have h2 := congrArg (fun x => x.1 p q) (L.ofLevel_injective n h1)
  rw [← h2]
  exact (L.startProj_mul_apply n _ _ p q).trans (if_neg fun h' => h h'.symm)

omit [Nonempty K.V] in
/-- In the large algebra the right path starts at the lower end of the right vertical edge. -/
theorem apply_eq_zero_right {e e' : γ.E} {p q : L.Path n} (h : γ.t e' ≠ q.1 0) :
    (a e e').1 p q = 0 := by
  have h1 := congrFun₂ y.mul_sector_one e e'
  rw [← ha, γ.sector_one, Matrix.mul_diagonal, ← L.ofLevel_startProj n, Matrix.map_apply,
    ← map_mul] at h1
  have h2 := congrArg (fun x => x.1 p q) (L.ofLevel_injective n h1)
  rw [← h2]
  exact (L.mul_startProj_apply n _ _ p q).trans (if_neg fun h' => h h'.symm)

/-- The large strings in a product in the large algebra. -/
theorem compress_mul : compress γ n (a * b) = compress γ n a * compress γ n b := by
  ext d p q
  have h1 : (compress γ n a * compress γ n b) d p q = ∑ e, ∑ s,
      (a (first p) e).1 (lower p).1 s * (b e (first q)).1 s (lower q).1 :=
    (Matrix.mul_apply ..).trans (sum_path d (fun e s => (a (first p) e).1 (lower p).1 s *
      (b e (first q)).1 s (lower q).1)
      (fun e s h => mul_eq_zero_of_left (apply_eq_zero_right ha h) _)
      fun e s h => mul_eq_zero_of_left ((a _ _).2 _ _ fun h' => h
        (h'.symm.trans (lower p).2)) _)
  refine Eq.trans ?_ h1.symm
  change (∑ e, a (first p) e * b e (first q)).1 (lower p).1 (lower q).1 = _
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun e _ => Matrix.mul_apply ..

/-- An element of the large algebra is determined by its large strings. -/
theorem eq_of_compress_eq (hb : b.map (L.ofLevel n) = z.1)
    (h : compress γ n a = compress γ n b) : a = b := by
  refine Matrix.ext fun e e' => Subtype.ext (Matrix.ext fun q q' => ?_)
  by_cases h1 : γ.t e = q.1 0
  swap
  · rw [apply_eq_zero_left ha h1, apply_eq_zero_left hb h1]
  by_cases h2 : γ.t e' = q'.1 0
  swap
  · rw [apply_eq_zero_right ha h2, apply_eq_zero_right hb h2]
  by_cases h3 : q'.last = q.last
  swap
  · rw [(a e e').2 _ _ (Ne.symm h3), (b e e').2 _ _ (Ne.symm h3)]
  obtain ⟨p, hp, hp'⟩ := exists_path h1 rfl
  obtain ⟨r, hr, hr'⟩ := exists_path h2 h3
  have := congrFun₂ (congrFun h q.last) p r
  change (a (first p) (first r)).1 (lower p).1 (lower r).1 =
    (b (first p) (first r)).1 (lower p).1 (lower r).1 at this
  rwa [hp, hp', hr, hr'] at this

end Corner

/-- Large strings as a matrix of strings in the lower graph. -/
noncomputable def expand (x : (official γ).large.Level n) : Matrix γ.E γ.E (L.Level n) :=
  .of fun e e' => ⟨.of fun q q' => if h : γ.t e = q.1 0 ∧ γ.t e' = q'.1 0 then
    blockDiagonal' x ((pathEquiv γ n).symm ⟨(e, q), h.1⟩) ((pathEquiv γ n).symm ⟨(e', q'), h.2⟩)
    else 0, fun q q' h => by
      rw [of_apply]
      split_ifs with h'
      · exact blockDiagonal'_apply_ne _ _ _ fun h'' => h
          ((fst_pathEquiv_symm _).symm.trans (h''.trans (fst_pathEquiv_symm _)))
      · rfl⟩

/-- The large strings of the matrix of large strings are these strings. -/
theorem compress_expand (x : (official γ).large.Level n) : compress γ n (expand x) = x := by
  ext d p q
  refine (dif_pos ⟨lower_zero p, lower_zero q⟩).trans ?_
  have h : ∀ p : (official γ).large.Path n d,
      (pathEquiv γ n).symm ⟨(first p, (lower p).1), lower_zero p⟩ = ⟨d, p⟩ := fun p =>
    (pathEquiv γ n).symm_apply_apply ⟨d, p⟩
  rw [h, h, blockDiagonal'_apply_eq]

/-- The matrix of large strings vanishes at the pairs that are no paths of the large graph. -/
theorem expand_eq_zero (x : (official γ).large.Level n) {e e' : γ.E} {q q' : L.Path n}
    (h : ¬(γ.t e = q.1 0 ∧ γ.t e' = q'.1 0)) : (expand x e e').1 q q' = 0 :=
  dif_neg h

/-- The matrix of large strings is in the large algebra. -/
theorem sector_one_mul_expand (x : (official γ).large.Level n) :
    γ.sector 1 * (expand x).map (L.ofLevel n) * γ.sector 1 = (expand x).map (L.ofLevel n) := by
  ext e e'
  rw [γ.sector_one, Matrix.mul_diagonal, Matrix.diagonal_mul, ← L.ofLevel_startProj n,
    ← L.ofLevel_startProj n, Matrix.map_apply, ← map_mul, ← map_mul]
  refine congrArg (L.ofLevel n) (Subtype.ext (Matrix.ext fun q q' => ?_))
  rw [L.mul_startProj_apply, L.startProj_mul_apply]
  split_ifs with h1 h2
  · rfl
  · exact (expand_eq_zero x fun h => h2 h.1.symm).symm
  · exact (expand_eq_zero x fun h => h1 h.2.symm).symm

/-- The unit of the large algebra goes to the unit. -/
theorem compressAlg_one : compressAlg γ (γ.sector 1) = 1 := by
  have h : (Matrix.diagonal fun e => L.startProj 0 (γ.t e)).map (L.ofLevel 0) = γ.sector 1 := by
    rw [γ.sector_one, Matrix.diagonal_map (map_zero _)]
    exact congrArg _ (funext fun e => L.ofLevel_startProj 0 _)
  rw [← h, compressAlg_map, ← map_one ((official γ).large.ofLevel 0)]
  refine congrArg _ ?_
  ext d p q
  change (Matrix.diagonal (fun e => L.startProj 0 (γ.t e)) (first p) (first q)).1
    (lower p).1 (lower q).1 = (1 : Matrix _ _ ℂ) p q
  rw [Matrix.one_apply]
  by_cases h : first p = first q
  · rw [h, Matrix.diagonal_apply_eq, L.startProj_apply]
    exact if_congr ⟨fun h' => row_injective (Prod.ext h h'.1), fun h' => by
      subst h'
      exact ⟨rfl, (lower_zero p).symm⟩⟩ rfl rfl
  · rw [Matrix.diagonal_apply_ne _ h, if_neg fun h' => h (congrArg first h')]
    rfl

variable (γ) in
/-- The large strings in an element of the large algebra. -/
noncomputable def bigHom : γ.Big →⋆ₐ[ℂ] (official γ).large.Alg where
  toFun y := compressAlg γ y.1
  map_one' := compressAlg_one
  map_mul' y z := by
    obtain ⟨n, a, b, ha, hb⟩ := exists_map y.1 z.1
    have h : (a * b).map (L.ofLevel n) = (y * z).1 := by
      rw [Subfactor.Connection.Big.coe_mul, ← ha, ← hb]
      exact Matrix.map_mul
    rw [← h, ← ha, ← hb, compressAlg_map, compressAlg_map, compressAlg_map, compress_mul ha,
      map_mul]
  map_zero' := map_zero (compressAlg γ)
  map_add' y z := map_add (compressAlg γ) y.1 z.1
  commutes' c := by
    rw [Subfactor.Connection.Big.coe_algebraMap, map_smul, compressAlg_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' y := by
    obtain ⟨n, a, -, ha, -⟩ := exists_map y.1 y.1
    have h : (star a).map (L.ofLevel n) = (star y).1 := by
      rw [Subfactor.Connection.Big.coe_star, ← ha]
      exact Matrix.ext fun e e' => map_star (L.ofLevel n) (a e' e)
    rw [← h, ← ha, compressAlg_map, compressAlg_map, ← map_star]
    rfl

/-- The large strings in an element that comes from strings of one length. -/
theorem bigHom_eq {y : γ.Big} {a : Matrix γ.E γ.E (L.Level n)} (ha : a.map (L.ofLevel n) = y.1) :
    bigHom γ y = (official γ).large.ofLevel n (compress γ n a) :=
  (congrArg (compressAlg γ) ha.symm).trans (compressAlg_map a)

/-- Large strings are the same as elements of the large algebra. -/
theorem bigHom_bijective : Function.Bijective (bigHom γ) := by
  constructor
  · intro y z h
    obtain ⟨n, a, b, ha, hb⟩ := exists_map y.1 z.1
    rw [bigHom_eq ha, bigHom_eq hb] at h
    refine Subfactor.Connection.Big.ext ?_
    rw [← ha, ← hb, eq_of_compress_eq ha hb ((official γ).large.injective_ofLevel n h)]
  · intro x
    obtain ⟨n, x, rfl⟩ := (official γ).large.exists_ofLevel x
    exact ⟨.mk _ (sector_one_mul_expand x), (bigHom_eq rfl).trans
      (congrArg _ (compress_expand x))⟩

variable (γ) in
/-- **The large algebras agree**: the large algebra of a connection, as a corner of the matrices
over the string algebra of the lower graph, is isomorphic to the string algebra of the large graph.
A matrix goes to its entries at the large strings (`bigHom_eq`). -/
noncomputable def bigEquiv : γ.Big ≃⋆ₐ[ℂ] (official γ).large.Alg :=
  .ofBijective (bigHom γ) bigHom_bijective

/-- **The inclusions agree**: under the isomorphism of the large algebras the inclusion of the
string algebra of the upper graph is the embedding of the official connection. Here `e` is the
isomorphism of the two string algebras of the upper graph, the only one with the property `he`
(`StringAlgebra.existsUnique_algEquiv`). -/
theorem bigEquiv_ι {e : K.Alg ≃⋆ₐ[ℂ] (StringAlgebra.official K).Alg}
    (he : ∀ n x, e (K.ofLevel n x) =
      (StringAlgebra.official K).ofLevel n (StringAlgebra.levelEquiv K n x)) (x : K.Alg) :
    bigEquiv γ (γ.ι x) =
      BiunitaryConnection.embedding (K := StringAlgebra.official K) (SubfactorConnection.official γ)
        (e x) := by
  obtain ⟨n, a, rfl⟩ := K.exists_ofLevel x
  rw [he]
  refine (bigHom_eq (n := n) (y := γ.ι (K.ofLevel n a))
    (a := .of fun e e' => ⟨γ.transport n a.1 e e', γ.transport_mem n a.1 e e'⟩) rfl).trans ?_
  refine congrArg ((official γ).large.ofLevel n) ?_
  ext d p q
  have h := congrFun₂ (TransferMatrix.submatrix_transportMat (γ := γ) a) ⟨d, p⟩ ⟨d, q⟩
  rwa [blockDiagonal'_apply_eq] at h

/-- The diagonal entries of the large strings, with the weights of the ends of the paths, have the
sum of the diagonal entries of the matrix with those weights. -/
theorem finsum_weight_mul {y : γ.Big} {a : Matrix γ.E γ.E (L.Level n)}
    (ha : a.map (L.ofLevel n) = y.1) :
    ∑ᶠ p : Σ d, (official γ).large.Path n d,
        ((official γ).large.weight p.1 * compress γ n a p.1 p.2 p.2 : ℂ) =
      ∑ e, ∑ q, (L.μ q.last : ℂ) * (a e e).1 q q := by
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective (fun p : Σ d, (official γ).large.Path n d =>
    (first p.2, (lower p.2).1)) (fun p p' h => (pathEquiv γ n).injective (Subtype.ext h))
    _ _ (fun x hx => mul_eq_zero_of_right _ ?_) fun p => ?_
  · refine apply_eq_zero_left ha fun h => ?_
    obtain ⟨p, hp, hp'⟩ := exists_path h rfl
    exact hx ⟨⟨_, p⟩, Prod.ext hp hp'⟩
  · exact congrArg (fun d => (L.μ d * _ : ℂ)) (lower p.2).2.symm

/-- **The traces agree**: the isomorphism of the large algebras takes the trace `bigTr` to the trace
of the string algebra of the large graph. -/
theorem tr_bigEquiv (y : γ.Big) : (official γ).large.tr (bigEquiv γ y) = γ.bigTr y := by
  obtain ⟨n, a, -, ha, -⟩ := exists_map y.1 y.1
  have : Nonempty {v // K.start v} :=
    (StringAlgebra.official K).nonempty_start.map fun s => ⟨s.1, s.2.down⟩
  have hK : (K.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 K.mass_pos.ne'
  have hL : (L.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 γ.mass_pos.ne'
  have hd : (γ.dim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 γ.dim_pos.ne'
  have hβ : (L.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.β_pos.ne'
  have hm : ∑ᶠ s : Σ c, (official γ).large.Start c, (official γ).large.weight s.1 =
      γ.dim * K.mass :=
    (BiunitaryConnection.sum_start_large (K := StringAlgebra.official K)
      (SubfactorConnection.official γ)).trans (congrArg _ (StringAlgebra.finsum_weight_start K))
  refine (congrArg (official γ).large.tr (bigHom_eq ha)).trans ?_
  change (∑ᶠ p : Σ d, (official γ).large.Path n d,
    ((official γ).large.weight p.1 * compress γ n a p.1 p.2 p.2 : ℂ)) /
    ((L.β ^ n * ∑ᶠ s : Σ c, (official γ).large.Start c, (official γ).large.weight s.1 : ℝ) : ℂ) = _
  rw [γ.bigTr_apply, ← ha, finsum_weight_mul ha, hm]
  simp only [Matrix.map_apply, L.tr_ofLevel, ← Finset.mul_sum]
  push_cast
  field_simp

/-- **The levels agree**: an element is in the level `n` of the large algebra when the isomorphism
takes it to a combination of strings of length `n` in the large graph. -/
theorem mem_bigLevel_iff (y : γ.Big) :
    y ∈ γ.bigLevel n ↔ bigEquiv γ y ∈ ((official γ).large.ofLevel n).range := by
  constructor
  · intro h
    choose a ha using h
    exact ⟨compress γ n (.of a), (bigHom_eq (Matrix.ext ha)).symm⟩
  · rintro ⟨x, hx⟩ e e'
    have h : bigHom γ (.mk _ (sector_one_mul_expand x)) = bigHom γ y :=
      (bigHom_eq rfl).trans ((congrArg _ (compress_expand x)).trans hx)
    rw [← bigHom_bijective.1 h]
    exact ⟨_, rfl⟩

end Published2.Links.LargeAlgebra
