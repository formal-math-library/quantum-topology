import Canon.Lemmas.Links2.Paragroup.ConnectionSector
import Canon.Lemmas.Links2.Proofs.Sector.AmplifiedEnd
import Canon.Lemmas.Links2.Proofs.Subfactor.TransferMatrix
import Canon.Lemmas.Subfactor.Connection.Sector
import Canon.Published2.Sector.Monoidal

/-!
# The sector of a connection

A connection between two graphs turns the strings of the upper graph into matrices of strings of the
lower graph, whose rows and columns are vertical edges.  In the proofs these are all vertical edges,
in the official sector only those from the vertices at which the strings of the upper graph start.
The entries at these edges are the same, and the other entries of the proofs are zero.

The strings of the proofs are matrices on the paths of the graph, the official ones are matrices on
the paths from a vertex `⋆` outside it.  The function `level` changes the former into the latter,
and `existsUnique_algEquiv` is the isomorphism of the string algebras that it gives.

## Main results

* `Published2.Links.ConnectionSector.existsUnique_algEquiv`: the string algebras.
* `Published2.Links.ConnectionSector.range_edge`: the vertical edges of the official sector.
* `Published2.Links.ConnectionSector.sector_official`: the entries at these edges.
* `Published2.Links.ConnectionSector.mem_range_of_sector_ne_zero`: the other entries are zero.
* `Published2.Links.ConnectionSector.nonempty_iso_amplifiedEnd`: for a connection from a graph to
  itself, the two amplified endomorphisms of the string algebra are isomorphic.
-/

open CategoryTheory Matrix
open Published2.Paragroup
open Published2.Links.SubfactorConnection (weightedGraph)
open Subfactor.StringGraph.Path (init_snoc last_snoc eq_iff_init_last)

namespace Published2.Links.ConnectionSector

variable {K L : Subfactor.StringGraph}

/-! ### Strings from the initial vertices -/

/-- The graph, with the vertex `⋆` joined to it by the given edges. -/
abbrev withStart (K : Subfactor.StringGraph) (S : K.V → Type) (h : Finite (Σ v, S v))
    (h' : Nonempty (Σ v, S v)) : StringGraph K.V where
  toWeightedGraph := weightedGraph K
  Start := S
  finite_start := h
  nonempty_start := h'

/-- The vertices on the side `V₀` of the official graph are the initial vertices. -/
theorem side_eq_false_iff {v : K.V} : (weightedGraph K).graph.side v = false ↔ K.start v := by
  simp [weightedGraph, StringAlgebra.graph]

/-- Official strings start at initial vertices. -/
theorem start_of_side (v : K.V) (s : PLift ((weightedGraph K).graph.side v = false)) : K.start v :=
  side_eq_false_iff.1 s.down

variable (K) in
/-- Official strings start at all initial vertices. -/
theorem start_eq : (fun v => PLift ((weightedGraph K).graph.side v = false)) =
    fun v => PLift (K.start v) :=
  funext fun _ => congrArg PLift (propext side_eq_false_iff)

/-- The official graph of the strings from the initial vertices. -/
abbrev strings (K : Subfactor.StringGraph) [Nonempty K.V] : StringGraph K.V :=
  (weightedGraph K).strings (weightedGraph K).even

section

variable {S : K.V → Type} {h : Finite (Σ v, S v)} {h' : Nonempty (Σ v, S v)}
  (hS : ∀ v, S v → K.start v) {n : ℕ}

/-- The path of the graph that an official path runs through. -/
def path : ∀ {n : ℕ} {v : K.V}, (withStart K S h h').Path n v → {p : K.Path n // p.last = v}
  | _, v, .start s => ⟨⟨fun _ => v, hS v s, fun i => i.elim0⟩, rfl⟩
  | _, w, .snoc e p =>
    ⟨(path p).1.snoc w ((path p).2.symm ▸ StringAlgebra.adj_of_edgeTo e), last_snoc _ _ _⟩

/-- A path prolonged by an edge runs through the path before that edge. -/
theorem init_path_snoc {w : K.V} (e : EdgeTo (weightedGraph K).graph w)
    (p : (withStart K S h h').Path n e.source) : (path hS (.snoc e p)).1.init = (path hS p).1 :=
  init_snoc _ _ ((path hS p).2.symm ▸ StringAlgebra.adj_of_edgeTo e)

/-- A path is determined by the path of the graph that it runs through, if `⋆` has at most one edge
to every vertex. -/
theorem path_injective (hS' : ∀ v, Subsingleton (S v)) : ∀ {n : ℕ} {v : K.V}
    {p q : (withStart K S h h').Path n v}, (path hS p).1 = (path hS q).1 → p = q
  | _, _, .start _, .start _, _ => congrArg _ (Subsingleton.elim _ _)
  | _, _, .snoc e p, .snoc f q, hpq => by
    have h1 : (path hS p).1 = (path hS q).1 :=
      (init_path_snoc hS e p).symm.trans
        ((congrArg (fun r => r.init) hpq).trans (init_path_snoc hS f q))
    obtain rfl : e = f :=
      StringAlgebra.edgeTo_ext ((path hS p).2.symm.trans ((congrArg _ h1).trans (path hS q).2))
    rw [path_injective hS' h1]

/-- An element of the algebra of the strings of one length, as an official one. -/
def level (x : K.Level n) : (withStart K S h h').Level n :=
  fun _ => of fun p q => x.1 (path hS p).1 (path hS q).1

/-- Two descriptions of the path that an official path runs through. -/
theorem path_eq [Nonempty K.V] : ∀ {n : ℕ} {v : K.V} (p : (StringAlgebra.official K).Path n v),
    path (S := fun v => PLift (K.start v)) (fun _ s => s.down) p = StringAlgebra.ofPath p
  | _, _, .start _ => rfl
  | _, _, .snoc e p => Subtype.ext <| eq_iff_init_last.2
      ⟨(init_path_snoc _ e p).trans ((congrArg Subtype.val (path_eq p)).trans
        (init_snoc _ _ (StringAlgebra.adj_ofPath e p)).symm),
      (path _ (.snoc e p)).2.trans (StringAlgebra.ofPath (.snoc e p)).2.symm⟩

/-- Two descriptions of the strings of one length. -/
theorem level_eq [Nonempty K.V] (x : K.Level n) :
    level (S := fun v => PLift (K.start v)) (h := (StringAlgebra.official K).finite_start)
      (h' := (StringAlgebra.official K).nonempty_start) (fun _ s => s.down) x =
        StringAlgebra.levelEquiv K n x := by
  ext v p q
  exact congrArg₂ x.1 (congrArg Subtype.val (path_eq p)) (congrArg Subtype.val (path_eq q))

end

/-- **The string algebras agree.**  There is exactly one isomorphism of star algebras from the
string algebra of a graph to the official string algebra of the strings from the initial vertices
that agrees with `level` on the strings of each length. -/
theorem existsUnique_algEquiv (K : Subfactor.StringGraph) [Nonempty K.V] :
    ∃! e : K.Alg ≃⋆ₐ[ℂ] (strings K).Alg, ∀ n (x : K.Level n),
      e (K.ofLevel n x) = (strings K).ofLevel n (level start_of_side x) := by
  suffices key : ∀ (S : K.V → Type) (h h') (hS : ∀ v, S v → K.start v),
      S = (fun v => PLift (K.start v)) → ∃! e : K.Alg ≃⋆ₐ[ℂ] (withStart K S h h').Alg,
        ∀ n (x : K.Level n), e (K.ofLevel n x) = (withStart K S h h').ofLevel n (level hS x) from
    key _ _ _ start_of_side (start_eq K)
  rintro _ h h' hS rfl
  obtain ⟨e, he, hu⟩ := StringAlgebra.existsUnique_algEquiv K
  exact ⟨e, fun n x => (he n x).trans (congrArg _ (level_eq x).symm), fun e' he' =>
    hu e' fun n x => (he' n x).trans (congrArg _ (level_eq x))⟩

/-! ### Large strings -/

section

variable (γ : Subfactor.Connection K L)

/-- The graph of the large strings, which run from `⋆` down a vertical edge and then in the lower
graph. -/
abbrev largeGraph (S : K.V → Type) (h : Finite (Σ v, S v)) (h' : Nonempty (Σ v, S v)) :
    StringGraph L.V :=
  (SubfactorConnection.official γ).large (K := withStart K S h h')

variable [Nonempty L.V] {γ} {S : K.V → Type} {h : Finite (Σ v, S v)} {h' : Nonempty (Σ v, S v)}
  (hS : ∀ v, S v → K.start v) {n : ℕ} {d : L.V}

include hS in
omit [Nonempty L.V] in
/-- The large strings run in the lower graph from an initial vertex. -/
theorem side_of_start (c : L.V) (s : (largeGraph γ S h h').Start c) :
    c ∈ (weightedGraph L).even := by
  obtain ⟨a, s, m, rfl, rfl⟩ := s
  exact side_eq_false_iff.2 ((γ.start_iff m).1 (hS _ s))

/-- The vertical edge of a large path and the path of the lower graph after it. -/
def row (p : (largeGraph γ S h h').Path n d) : γ.E × L.Path n :=
  ((p.split (side_of_start hS)).1.2.2.2.1,
    (path start_of_side (p.split (side_of_start hS)).2).1)

/-- The path of the lower graph ends where the large path does. -/
theorem last_row (p : (largeGraph γ S h h').Path n d) : (row hS p).2.last = d :=
  (path start_of_side (p.split (side_of_start hS)).2).2

/-- Two descriptions of the vertical edge and the path of the lower graph. -/
theorem row_eq [Nonempty K.V] : ∀ {n : ℕ} {d : L.V} (p : (Amplitudes.official γ).large.Path n d),
    row (S := fun v => PLift (K.start v)) (fun _ s => s.down) p = Amplitudes.row p
  | _, _, .start _ => rfl
  | _, _, .snoc e p => Prod.ext (congrArg Prod.fst (row_eq p) :) <| eq_iff_init_last.2
      ⟨(init_path_snoc _ e _).trans ((congrArg Prod.snd (row_eq p)).trans
        (init_snoc _ _ (Amplitudes.adj_lower e p)).symm),
      (last_row _ (.snoc e p)).trans (Amplitudes.lower (.snoc e p)).2.symm⟩

/-- The official transport of strings of one length has the entries of the transported matrix of the
proofs. -/
theorem transport_apply [Nonempty K.V] (hS' : S = fun v => PLift (K.start v)) (x : K.Level n)
    (p q : (largeGraph γ S h h').Path n d) :
    (SubfactorConnection.official γ).transport (K := withStart K S h h') n (level hS x) d p q =
      γ.transportMat n x.1 (row hS p) (row hS q) := by
  subst hS'
  have h1 (p q : (Amplitudes.official γ).large.Path n d) :
      (Amplitudes.official γ).transport n (StringAlgebra.levelEquiv K n x) d p q =
        γ.transportMat n x.1 (Amplitudes.row p) (Amplitudes.row q) := by
    have h := congrFun₂ (TransferMatrix.submatrix_transportMat (γ := γ) x) ⟨d, p⟩ ⟨d, q⟩
    rw [blockDiagonal'_apply_eq] at h
    exact h.symm
  rw [level_eq x]
  exact (h1 p q).trans (congrArg₂ (γ.transportMat n x.1) (row_eq p).symm (row_eq q).symm)

/-- The other entries of the transported matrix of the proofs are zero. -/
theorem exists_row [Nonempty K.V] (hS' : S = fun v => PLift (K.start v))
    {x : Matrix (K.Path n) (K.Path n) ℂ} {r r' : γ.E × L.Path n}
    (hr : γ.transportMat n x r r' ≠ 0) :
    (∃ (d : L.V) (p : (largeGraph γ S h h').Path n d), row hS p = r) ∧
      ∃ (d : L.V) (p : (largeGraph γ S h h').Path n d), row hS p = r' := by
  subst hS'
  obtain ⟨⟨⟨d, p⟩, hp⟩, ⟨d', p'⟩, hp'⟩ := TransferMatrix.exists_of_transportMat_ne_zero hr
  exact ⟨⟨d, p, (row_eq p).trans hp⟩, d', p', (row_eq p').trans hp'⟩

end

section

variable {V : Type} {Γ : StringGraph V} {S : Set V} [Finite S] [Nonempty S]
  (hΓ : ∀ v, Γ.Start v → v ∈ S) {n : ℕ} {y : Γ.Level n} {v : V}

/-- Strings of one length as a matrix indexed by their first edges: the entry at two paths. -/
theorem levelMatrix_split_apply (p q : Γ.Path n v) :
    StringGraph.levelMatrix hΓ n y (p.split hΓ).1 (q.split hΓ).1 v (p.split hΓ).2 (q.split hΓ).2 =
      y v p q := by
  change (StringGraph.removeStart hΓ (p.split hΓ).1 n v * y v *
    (StringGraph.removeStart hΓ (q.split hΓ).1 n v)ᴴ) (p.split hΓ).2 (q.split hΓ).2 = _
  rw [mul_apply, Finset.sum_eq_single q, mul_apply, Finset.sum_eq_single p]
  · simp [StringGraph.removeStart]
  · intro p' _ hp
    simp [StringGraph.removeStart, (StringGraph.Path.injective_split hΓ).eq_iff, hp]
  · exact fun hp => absurd (Finset.mem_univ _) hp
  · intro q' _ hq
    simp [StringGraph.removeStart, (StringGraph.Path.injective_split hΓ).eq_iff, hq]
  · exact fun hq => absurd (Finset.mem_univ _) hq

/-- The other entries are zero. -/
theorem exists_split_of_ne_zero {s t : Σ v, Γ.Start v} {p q : (Γ.strings S).Path n v}
    (h : StringGraph.levelMatrix hΓ n y s t v p q ≠ 0) :
    (∃ p' : Γ.Path n v, p'.split hΓ = (s, p)) ∧ ∃ q' : Γ.Path n v, q'.split hΓ = (t, q) := by
  obtain ⟨q', -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨p', -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hq)
  exact ⟨⟨p', by_contra fun h => left_ne_zero_of_mul hp (if_neg h)⟩,
    q', by_contra fun h => right_ne_zero_of_mul hq ((congrArg star (if_neg h)).trans (star_zero _))⟩

end

/-! ### The sector -/

variable [Nonempty K.V] (γ : Subfactor.Connection K L)

/-- The vertical edge that is an index of the official sector. -/
def edge (s : (SubfactorConnection.official γ).SectorIndex) : γ.E :=
  s.2.2.2.1

/-- Different indices of the official sector are different vertical edges. -/
theorem edge_injective : Function.Injective (edge γ) := by
  rintro ⟨_, _, ⟨_⟩, m, rfl, rfl⟩ ⟨_, _, ⟨_⟩, m', rfl, rfl⟩ (rfl : m = m')
  rfl

/-- The indices of the official sector are the vertical edges from the initial vertices. -/
theorem range_edge : Set.range (edge γ) = {e | K.start (γ.s e)} := by
  refine Set.ext fun e => ⟨?_, fun h => ?_⟩
  · rintro ⟨⟨_, _, h, m, rfl, rfl⟩, rfl⟩
    exact start_of_side _ h
  · exact ⟨⟨γ.t e, γ.s e, ⟨side_eq_false_iff.2 h⟩, e, rfl, rfl⟩, rfl⟩

variable [Nonempty L.V] {γ}

/-- A large path is determined by its first edges and the path of the lower graph after them. -/
theorem row_eq_iff {n : ℕ} {d : L.V} {s : (SubfactorConnection.official γ).SectorIndex}
    {p : (strings L).Path n d}
    {p' : ((SubfactorConnection.official γ).large (K := strings K)).Path n d} :
    row start_of_side p' = (edge γ s, (path start_of_side p).1) ↔
      p'.split (SubfactorConnection.official γ).side_of_start = (s, p) := by
  refine ⟨fun h => Prod.ext (edge_injective γ (congrArg Prod.fst h)) ?_, fun h =>
    congrArg (fun z => (edge γ z.1, (path start_of_side z.2).1)) h⟩
  exact path_injective start_of_side (fun _ => inferInstance) (congrArg Prod.snd h)

/-- **The sectors agree.**  Let `γ` be a connection between two graphs that are not empty.  Under
the isomorphisms of the string algebras (`existsUnique_algEquiv`), every entry of the official
sector of `γ` is the entry of the sector of the proofs at the same vertical edges. -/
theorem sector_official {eK : K.Alg ≃⋆ₐ[ℂ] (strings K).Alg}
    (hK : ∀ n (x : K.Level n),
      eK (K.ofLevel n x) = (strings K).ofLevel n (level start_of_side x))
    {eL : L.Alg ≃⋆ₐ[ℂ] (strings L).Alg}
    (hL : ∀ n (x : L.Level n),
      eL (L.ofLevel n x) = (strings L).ofLevel n (level start_of_side x))
    (x : K.Alg) (s t : (SubfactorConnection.official γ).SectorIndex) :
    (SubfactorConnection.official γ).sector (eK x) s t = eL (γ.sector x (edge γ s) (edge γ t)) := by
  obtain ⟨n, x, rfl⟩ := K.exists_ofLevel x
  rw [hK, BiunitaryConnection.sector_ofLevel, γ.sector_ofLevel, hL]
  refine congrArg _ ?_
  ext v p q
  change _ = γ.transportMat n x.1 (edge γ s, (path start_of_side p).1)
    (edge γ t, (path start_of_side q).1)
  by_contra hne
  obtain ⟨⟨p', hp⟩, q', hq⟩ : (∃ p' : ((SubfactorConnection.official γ).large
        (K := strings K)).Path n v,
      p'.split (SubfactorConnection.official γ).side_of_start = (s, p)) ∧
      ∃ q' : ((SubfactorConnection.official γ).large (K := strings K)).Path n v,
        q'.split (SubfactorConnection.official γ).side_of_start = (t, q) := by
    by_cases h : γ.transportMat n x.1 (edge γ s, (path start_of_side p).1)
        (edge γ t, (path start_of_side q).1) = 0
    · exact exists_split_of_ne_zero _ fun h' => hne (h'.trans h.symm)
    · obtain ⟨⟨d, p', hp⟩, d', q', hq⟩ := exists_row start_of_side (start_eq K) h
      obtain rfl : d = v :=
        (last_row _ p').symm.trans ((congrArg (·.2.last) hp).trans (path start_of_side p).2)
      obtain rfl : d' = d :=
        (last_row _ q').symm.trans ((congrArg (·.2.last) hq).trans (path start_of_side q).2)
      exact ⟨⟨p', row_eq_iff.1 hp⟩, q', row_eq_iff.1 hq⟩
  have h1 := levelMatrix_split_apply (SubfactorConnection.official γ).side_of_start
    (y := (SubfactorConnection.official γ).transport (K := strings K) n
      (level start_of_side x)) p' q'
  rw [hp, hq] at h1
  refine hne (h1.trans ((transport_apply start_of_side (start_eq K) x p' q').trans ?_))
  rw [row_eq_iff.2 hp, row_eq_iff.2 hq]

/-- The other entries of the sector of the proofs are zero. -/
theorem mem_range_of_sector_ne_zero {x : K.Alg} {e e' : γ.E} (h : γ.sector x e e' ≠ 0) :
    e ∈ Set.range (edge γ) ∧ e' ∈ Set.range (edge γ) := by
  obtain ⟨n, x, rfl⟩ := K.exists_ofLevel x
  obtain ⟨η, η', hη⟩ : ∃ η η', γ.transportMat n x.1 (e, η) (e', η') ≠ 0 := by
    by_contra! h'
    refine h ?_
    rw [γ.sector_ofLevel, ← map_zero (L.ofLevel n)]
    exact congrArg _ (Subtype.ext (Matrix.ext h'))
  obtain ⟨⟨d, p, hp⟩, d', q, hq⟩ := exists_row start_of_side (start_eq K) hη
  exact ⟨⟨_, congrArg Prod.fst hp⟩, ⟨_, congrArg Prod.fst hq⟩⟩

/-! ### Amplified endomorphisms -/

section

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- Two amplified endomorphisms are isomorphic if the first arises from the second by leaving out
rows and columns that are zero. -/
theorem nonempty_iso {ρ σ : AmplifiedEnd k A} {f : ρ.index → σ.index} (hf : f.Injective)
    (h : ∀ a i j, ρ a i j = σ a (f i) (f j))
    (h0 : ∀ a i j, σ a i j ≠ 0 → i ∈ Set.range f ∧ j ∈ Set.range f) : Nonempty (ρ ≅ σ) := by
  have key {l m : Type} (r : l → σ.index) (c : m → σ.index) (a b : A) :
      (σ a).submatrix r f * (σ b).submatrix f c = (σ (a * b)).submatrix r c := by
    rw [map_mul]
    exact Matrix.ext fun i j => Fintype.sum_of_injective f hf _ _ (fun x hx =>
      mul_eq_zero_of_left (by_contra fun h => hx (h0 a (r i) x h).2) _) fun _ => rfl
  have key' {l m : Type} (r : l → σ.index) (c : m → σ.index) (a b : A) :
      (σ a).submatrix r id * (σ b).submatrix id c = (σ (a * b)).submatrix r c := by
    rw [map_mul]
    rfl
  have hρ (a : A) : ρ a = (σ a).submatrix f f := Matrix.ext (h a)
  refine ⟨⟨⟨(σ 1).submatrix id f, fun a => ?_, ?_⟩, ⟨(σ 1).submatrix f id, fun a => ?_, ?_⟩,
    Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · rw [hρ, key, one_mul]
    exact ((key' id f a 1).trans (by rw [mul_one])).symm
  · exact (key' id f 1 1).trans (by rw [mul_one])
  · rw [hρ, key, mul_one]
    exact (key' f id 1 a).trans (by rw [one_mul])
  · rw [hρ, key, mul_one]
  · exact (key' f f 1 1).trans (by rw [mul_one, ← hρ]; rfl)
  · exact (key id id 1 1).trans (by rw [mul_one]; rfl)

/-- An amplified endomorphism, carried to an isomorphic algebra. -/
def carry (e : A ≃ₐ[k] B) (ρ : AmplifiedEnd k A) : AmplifiedEnd k B where
  index := ρ.index
  toHom :=
    { toFun := fun b => (ρ (e.symm b)).map e
      map_smul' := fun c b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun b b' => by ext; simp
      map_mul' := fun b b' => by rw [map_mul, map_mul, Matrix.map_mul] }

end

/-- **The amplified endomorphisms agree.**  For a connection `γ` from a graph, not empty, to itself,
the official amplified endomorphism of the string algebra is isomorphic to the sector `γ.toSect` of
the proofs, carried to the official string algebra. -/
theorem nonempty_iso_amplifiedEnd (γ : Subfactor.Connection K K)
    {e : K.Alg ≃⋆ₐ[ℂ] (strings K).Alg}
    (he : ∀ n (x : K.Level n),
      e (K.ofLevel n x) = (strings K).ofLevel n (level start_of_side x)) :
    Nonempty ((SubfactorConnection.official γ).amplifiedEnd ≅
      carry e.toAlgEquiv (Sector.toAmplifiedEnd γ.toSect)) := by
  refine nonempty_iso (edge_injective γ) (fun a s t => ?_) fun a e₁ e₂ h => ?_
  · have := sector_official he he (e.symm a) s t
    rw [StarAlgEquiv.apply_symm_apply] at this
    exact this
  · exact mem_range_of_sector_ne_zero (x := e.symm a) fun h' =>
      h ((congrArg e h').trans (map_zero e))

end Published2.Links.ConnectionSector
