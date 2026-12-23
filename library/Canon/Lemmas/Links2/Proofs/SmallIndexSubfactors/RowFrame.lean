import Canon.Lemmas.Links2.Paragroup.MatrixUnits
import Canon.Lemmas.Links2.Paragroup.PathModel
import Canon.Lemmas.Links2.Paragroup.RowTrace
import Canon.Lemmas.Links2.Proofs.SmallIndexSubfactors.VertFrame
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.RowFrameExists

/-!
# Frames and path models of the rows of a λ-lattice

The proofs compare λ-lattices by frames of their rows, `SmallIndexSubfactors.RowFrame`: minimal
projections for the vertices of a graph and partial isometries for its edges. The official notion is
that of a path model, an isomorphism of the row with the string algebra of the graph. The products
of the partial isometries along the paths from the base give the matrix units of a path model, and a
row has a frame along a graph exactly when it has a path model on this graph.

## Main definitions and results

* `Published2.Links.RowFrame.pathModel`: the path model of a frame.
* `Published2.Links.RowFrame.pathModel_string`: its strings are products along paths.
* `Published2.Links.RowFrame.nonempty_rowFrame_iff`: a row has a frame along a graph exactly when it
  has a path model on it.
-/

open SmallIndexSubfactors LambdaLattice Published2.Paragroup Published2.Paragroup.StringGraph

namespace Published2.Links.RowFrame

variable {G : GradedShape} {d : ℝ}

/-- The strings of the graph of a row, which start at the base. -/
def strings (h : (VertFrame.graph G 0).IsPerronFrobenius d G.weight) : StringGraph G.V :=
  ofPerronFrobenius _ h G.base

section Edges

variable {h : (VertFrame.graph G 0).IsPerronFrobenius d G.weight} {n : ℕ} {v w : G.V}

/-- The vertices of an edge are adjacent. -/
theorem adj_source (e : EdgeTo (strings h).graph w) : G.adj e.source w := by
  by_contra h'
  exact e.index.pos.ne' (if_neg h')

/-- There is at most one edge between two vertices. -/
theorem edgeTo_ext {e f : EdgeTo (strings h).graph w} (hs : e.source = f.source) : e = f := by
  obtain ⟨v, i⟩ := e
  obtain ⟨v', j⟩ := f
  obtain rfl : v = v' := hs
  have : (strings h).graph.adj v w ≤ 1 := by
    show (if G.adj v w then 1 else 0) ≤ 1
    split_ifs <;> simp
  rw [Fin.ext (show i.1 = j.1 by omega)]

/-- The edges at a vertex are its neighbours. -/
def edgeEquiv (h : (VertFrame.graph G 0).IsPerronFrobenius d G.weight) (w : G.V) :
    EdgeTo (strings h).graph w ≃ {v // G.adj w v} where
  toFun e := ⟨e.source, G.adj_symm (adj_source e)⟩
  invFun v := ⟨v, ⟨0, lt_of_lt_of_eq one_pos (if_pos (G.adj_symm v.2)).symm⟩⟩
  left_inv _ := edgeTo_ext rfl
  right_inv _ := rfl

/-- A sum over the edges at a vertex is a sum over its neighbours. -/
theorem sum_edgeTo {M : Type*} [AddCommMonoid M] (w : G.V) (g : G.V → M) :
    ∑ e : EdgeTo (strings h).graph w, g e.source = ∑ b, if G.adj w b then g b else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := G.adj w) _ (by simp) g]
  exact Fintype.sum_equiv (edgeEquiv h w) _ _ fun e => rfl

/-- A path ends at a vertex that occurs at its length. -/
theorem at_path : ∀ {n : ℕ} {v : G.V}, (strings h).Path n v → G.At v n
  | _, _, .start s => s.down ▸ GradedShape.at_base
  | _, _, .snoc e p => (at_path p).succ (adj_source e)

/-- Paths with a last edge agree when the shorter paths and the ends do. -/
theorem snoc_eq_snoc_iff {e : EdgeTo (strings h).graph v} {f : EdgeTo (strings h).graph w}
    {p : (strings h).Path n e.source} {q : (strings h).Path n f.source} :
    (⟨v, .snoc e p⟩ : Σ v, (strings h).Path (n + 1) v) = ⟨w, .snoc f q⟩ ↔
      v = w ∧ (⟨_, p⟩ : Σ v, (strings h).Path n v) = ⟨_, q⟩ := by
  constructor
  · intro H
    obtain rfl : v = w := congrArg Sigma.fst H
    obtain ⟨rfl, H⟩ := Path.snoc.inj (sigma_mk_injective H)
    rw [eq_of_heq H]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, H⟩
    obtain rfl : e = f := edgeTo_ext (congrArg Sigma.fst H)
    rw [sigma_mk_injective H]

/-- There is one path of length zero. -/
theorem eq_start (p : Σ v, (strings h).Path 0 v) : p = ⟨G.base, .start ⟨rfl⟩⟩ := by
  obtain ⟨v, p⟩ := p
  cases p with
  | start s =>
    obtain rfl : v = G.base := s.down
    rfl

end Edges

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {i : ℕ}

/-- The weights of a shape with a frame are an eigenvector of its graph. -/
theorem isPerronFrobenius (F : RowFrame L i G) :
    (VertFrame.graph G 0).IsPerronFrobenius L.modulus G.weight := by
  refine ⟨L.modulus_pos, G.weight_pos, fun a => ?_⟩
  have ha := GradedShape.at_depth a
  have h := congrArg L.tr (F.sum_hop a _ ha)
  rw [map_sum, F.tr_proj a _ ha, Finset.sum_congr rfl fun b _ => show L.tr (if G.adj a b then
    F.hop a b (G.depth a) * star (F.hop a b (G.depth a)) else 0) = (((VertFrame.graph G 0).adj a b *
      G.weight b / L.modulus ^ (G.depth a + 1) : ℝ) : ℂ) by
    simp only [VertFrame.graph]
    split_ifs with hab
    · rw [L.tr_mul_comm, F.star_hop_mul_hop a b _ hab ha, F.tr_proj b _ (ha.succ hab), Nat.cast_one,
        one_mul]
    · simp, ← Complex.ofReal_sum, Complex.ofReal_inj, ← Finset.sum_div, pow_succ', ← div_div,
    div_left_inj' (pow_ne_zero _ L.modulus_pos.ne'), div_eq_iff L.modulus_pos.ne'] at h
  rw [h, mul_comm]

variable {h : (VertFrame.graph G 0).IsPerronFrobenius d G.weight}

/-- The product of the partial isometries of a frame along a path from the base. -/
def word (F : RowFrame L i G) : ∀ {n : ℕ} {v : G.V}, (strings h).Path n v → 𝔄
  | _, _, .start _ => 1
  | _, w, .snoc (n := n) e p => word F p * F.hop e.source w n

variable (F : RowFrame L i G)

/-- The products lie in the levels. -/
theorem word_mem : ∀ {n : ℕ} {v : G.V} (p : (strings h).Path n v), word F p ∈ L.alg i (i + n)
  | _, _, .start _ => one_mem _
  | _, _, .snoc e p => mul_mem (mem_row_of_le (Nat.le_succ _) (word_mem p))
      (F.hop_mem _ _ _ (adj_source e) (at_path p))

/-- The products absorb the projections at their ends. -/
theorem word_mul_proj : ∀ {n : ℕ} {v : G.V} (p : (strings h).Path n v),
    word F p * F.proj v n = word F p
  | _, _, .start s => by rw [word, one_mul, show _ = G.base from s.down, F.proj_base]
  | _, _, .snoc e p => by
    rw [word, mul_assoc, F.hop_mul_proj (adj_source e) (at_path p)]

open Classical in
/-- The products along paths of one length are partial isometries with orthogonal ranges. -/
theorem star_word_mul_word : ∀ {n : ℕ} {v w : G.V} (p : (strings h).Path n v)
    (q : (strings h).Path n w), star (word F p) * word F q =
      if (⟨v, p⟩ : Σ v, (strings h).Path n v) = ⟨w, q⟩ then F.proj v n else 0
  | _, v, w, .start s, .start t => by
    rw [if_pos ((eq_start _).trans (eq_start _).symm), word, word, star_one, one_mul,
      show v = G.base from s.down, F.proj_base]
  | _, v, w, .snoc (n := n) e p, .snoc f q => by
    have he := adj_source e
    have hf := adj_source f
    rw [word, word, star_mul, mul_assoc, ← mul_assoc (star (word F p)), star_word_mul_word p q]
    refine Eq.trans ?_ (if_congr snoc_eq_snoc_iff rfl rfl).symm
    by_cases hpq : (⟨_, p⟩ : Σ v, (strings h).Path n v) = ⟨_, q⟩
    · have hs : e.source = f.source := congrArg Sigma.fst hpq
      rw [if_pos hpq]
      simp only [hpq, and_true]
      rw [hs] at he ⊢
      rw [F.proj_mul_hop _ _ _ hf (at_path q)]
      obtain rfl | hvw := eq_or_ne v w
      · rw [if_pos rfl, F.star_hop_mul_hop _ _ _ hf (at_path q)]
      · rw [if_neg hvw, F.star_hop_mul_hop_ne he hf hvw (at_path q)]
    · rw [if_neg hpq, if_neg fun H => hpq H.2, zero_mul, mul_zero]

/-- The prolongations of a path by one edge exhaust it. -/
theorem sum_word_snoc {n : ℕ} {v : G.V} (p q : (strings h).Path n v) :
    ∑ e : EdgeTo (strings h).graph v, word F (.snoc e.rev p) * star (word F (.snoc e.rev q)) =
      word F p * star (word F q) := by
  have key := sum_edgeTo (h := h) v fun b => word F p * (F.hop v b n * star (F.hop v b n)) *
    star (word F q)
  conv_rhs => rw [← word_mul_proj F p, ← F.sum_hop v n (at_path p), Finset.mul_sum, Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_)
    (key.trans (Finset.sum_congr rfl fun b _ => ?_))
  · rw [word, word, star_mul]
    simp only [mul_assoc]
  · split_ifs <;> simp

/-- The ranges of the products along the paths of one length exhaust the algebra. -/
theorem sum_word_mul_star (h : (VertFrame.graph G 0).IsPerronFrobenius d G.weight) (n : ℕ) :
    ∑ p : Σ v, (strings h).Path n v, word F p.2 * star (word F p.2) = 1 := by
  induction n with
  | zero =>
    refine (Finset.sum_eq_single ⟨G.base, .start ⟨rfl⟩⟩ (fun p _ hp => absurd (eq_start p) hp)
      (by simp)).trans ?_
    show (1 : 𝔄) * star 1 = 1
    rw [star_one, one_mul]
  | succ n ih =>
    rw [← Equiv.sum_comp ((strings h).pathEdgeEquiv n).symm, Fintype.sum_sigma, ← ih]
    exact Finset.sum_congr rfl fun p _ => sum_word_snoc F p.2 p.2

/-- The matrix units of a row that a frame gives. -/
theorem isUnits_word (h : (VertFrame.graph G 0).IsPerronFrobenius d G.weight) (n : ℕ) :
    IsUnits (Γ := strings h) (n := n) fun _ p q => word F p * star (word F q) where
  star_eq v p q := by rw [star_mul, star_star]
  mul_eq v p q r := by
    rw [mul_assoc, ← mul_assoc (star _), star_word_mul_word, if_pos rfl, ← mul_assoc,
      word_mul_proj]
  mul_eq_zero v w p q p' q' hne := by
    rw [mul_assoc, ← mul_assoc (star _), star_word_mul_word, if_neg hne, zero_mul, mul_zero]
  sum_eq := sum_word_mul_star F h n

/-- The strings of length `n` in the row. -/
noncomputable def hom (h : (VertFrame.graph G 0).IsPerronFrobenius d G.weight) (n : ℕ) :
    (strings h).Level n →⋆ₐ[ℂ] 𝔄 :=
  ofUnits _ (isUnits_word F h n)

/-- A string goes to the product along its first path times the adjoint of that along its second. -/
theorem hom_string {n : ℕ} {v : G.V} (p q : (strings h).Path n v) :
    hom F h n (string p q) = word F p * star (word F q) :=
  ofUnits_string _ (isUnits_word F h n) p q

/-- The homomorphisms extend one another. -/
theorem hom_incl (n : ℕ) (x : (strings h).Level n) :
    hom F h (n + 1) ((strings h).incl n x) = hom F h n x := by
  refine DFunLike.congr_fun (f := (hom F h (n + 1)).comp ((strings h).incl n)) (g := hom F h n)
    (hom_ext fun v p q => ?_) x
  rw [StarAlgHom.comp_apply, incl_string, map_sum, hom_string, ← sum_word_snoc F p q]
  exact Finset.sum_congr rfl fun e _ => hom_string F _ _

/-- Every element of a level is a combination of strings. -/
theorem range_hom (h : (VertFrame.graph G 0).IsPerronFrobenius d G.weight) (n : ℕ) :
    (hom F h n).range = L.alg i (i + n) := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    show hom F h n x ∈ L.alg i (i + n)
    rw [← sum_sigma_smul_string x]
    simp only [map_sum, map_smul, hom_string]
    exact sum_mem fun p _ => sum_mem fun q _ =>
      StarSubalgebra.smul_mem _ (mul_mem (word_mem F _) (star_mem (word_mem F _))) _
  · rw [← one_mul x, ← mul_one (1 * x), ← sum_word_mul_star F h n, Finset.sum_mul, Finset.sum_mul]
    refine sum_mem fun p _ => ?_
    rw [Finset.mul_sum]
    refine sum_mem fun q _ => ?_
    obtain ⟨v, p⟩ := p
    obtain ⟨w, q⟩ := q
    have hm : star (word F p) * x * word F q ∈ L.alg i (i + n) :=
      mul_mem (mul_mem (star_mem (word_mem F p)) hx) (word_mem F q)
    have hl : F.proj v n * (star (word F p) * x * word F q) = star (word F p) * x * word F q := by
      rw [← mul_assoc, ← mul_assoc, ← F.star_proj (at_path p), ← star_mul, word_mul_proj]
    have hr : star (word F p) * x * word F q * F.proj w n = star (word F p) * x * word F q := by
      rw [mul_assoc, word_mul_proj]
    have hpq : word F p * star (word F p) * x * (word F q * star (word F q)) =
        word F p * (star (word F p) * x * word F q) * star (word F q) := by
      simp only [mul_assoc]
    show word F p * star (word F p) * x * (word F q * star (word F q)) ∈ _
    rw [hpq]
    obtain rfl | hvw := eq_or_ne v w
    · rw [F.eq_smul_proj (at_path p) hm hl hr, mul_smul_comm, smul_mul_assoc, word_mul_proj,
        ← hom_string]
      exact (hom F h n).range.smul_mem ⟨_, rfl⟩ _
    · rw [F.eq_zero_of_ne hvw (at_path p) (at_path q) hm hl hr, mul_zero, zero_mul]
      exact zero_mem _

/-- The combination of the detours of a path that a Jones projection keeps. -/
theorem sum_word_detour {h : (VertFrame.graph G 0).IsPerronFrobenius L.modulus G.weight} {n : ℕ}
    {v : G.V} (p : (strings h).Path n v) :
    ∑ e : EdgeTo (strings h).graph v, ((√(G.weight e.source / (L.modulus * G.weight v)) : ℝ) : ℂ) •
      word F (p.detour e) = word F p * L.e (i + n + 1) := by
  have key := sum_edgeTo (h := h) v fun b => word F p * (F.hop v b n * star (F.hop v b n)) *
    L.e (i + n + 1)
  conv_rhs => rw [← word_mul_proj F p, ← F.sum_hop v n (at_path p), Finset.mul_sum, Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_)
    (key.trans (Finset.sum_congr rfl fun b _ => ?_))
  · have hd : word F (p.detour e) = word F p * F.hop v e.source n * F.hop e.source v (n + 1) := rfl
    rw [hd, F.hop_down v e.source n (G.adj_symm (adj_source e)) (at_path p), mul_smul_comm,
      smul_smul, GradedShape.foldRatio, ← Complex.ofReal_mul, ← Real.sqrt_mul]
    · have hv := mul_pos L.modulus_pos (G.weight_pos v)
      rw [div_mul_div_cancel₀ hv.ne', div_self (G.weight_pos _).ne', Real.sqrt_one,
        Complex.ofReal_one, one_smul]
      simp only [mul_assoc]
    · exact (div_pos (G.weight_pos _) (mul_pos L.modulus_pos (G.weight_pos v))).le
  · split_ifs <;> simp

/-- Jones projections go to Jones projections. -/
theorem hom_jonesProj (h : (VertFrame.graph G 0).IsPerronFrobenius L.modulus G.weight) (n : ℕ) :
    hom F h (n + 2) ((strings h).jonesProj n) = L.e (i + (n + 1)) := by
  have he := L.e_isStarProjection (i + n + 1) (by omega)
  rw [jonesProj_eq_sum_string]
  simp only [map_sum, map_smul, hom_string]
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) ((Finset.mul_sum _ _ _).symm.trans
    ((congrArg (L.e (i + n + 1) * ·) (sum_word_mul_star F h n)).trans (mul_one _)))
  have key : word F p.2 * L.e (i + n + 1) * star (word F p.2 * L.e (i + n + 1)) =
      L.e (i + n + 1) * (word F p.2 * star (word F p.2)) := by
    rw [star_mul, he.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (L.e _), he.isIdempotentElem.eq,
      ← mul_assoc, ← e_mul_comm_row n (word_mem F p.2), mul_assoc]
  rw [← key, ← sum_word_detour, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Real.sqrt_mul]
  · rw [div_mul_div_comm, Real.sqrt_div (mul_pos (G.weight_pos _) (G.weight_pos _)).le,
      Real.sqrt_mul_self (mul_pos L.modulus_pos (G.weight_pos _)).le]
    rfl
  · exact (div_pos (G.weight_pos _) (mul_pos L.modulus_pos (G.weight_pos _))).le

/-- The range of the product along a path is not zero. -/
theorem word_mul_star_ne_zero {n : ℕ} {v : G.V} (p : (strings h).Path n v) :
    word F p * star (word F p) ≠ 0 := fun h0 => F.tr_proj_ne_zero (at_path p) <| by
  have h1 := star_word_mul_word F p p
  rw [if_pos rfl] at h1
  rw [← h1, L.tr_mul_comm, h0, map_zero]

/-- **The path model of a frame.** A frame of the row `i` along a graph gives a path model of the
tower `A i i ⊆ A i (i + 1) ⊆ ⋯` on this graph. -/
noncomputable def pathModel : PathModel (strings (isPerronFrobenius F)) (fun n => L.alg i (i + n))
    L.tr fun n => L.e (i + n) :=
  have h := isPerronFrobenius F
  .ofHom (hom F h) (range_hom F h) (hom_incl F)
    (tr_eq_levelTrace (hom F h) (injective_of_string_ne_zero _ fun v p => by
      rw [hom_string]
      exact word_mul_star_ne_zero F p) (fun n => (range_hom F h n).le) (hom_incl F)
      (hom_jonesProj F h)) (hom_jonesProj F h)

/-- The strings of the path model are the products of the partial isometries along paths. -/
theorem pathModel_string {n : ℕ} {v : G.V} (p q : (strings (isPerronFrobenius F)).Path n v) :
    ((pathModel F).equiv n (string p q) : 𝔄) = word F p * star (word F q) :=
  hom_string F p q

include F in
/-- A shape with a frame has a path to every vertex whose length is the depth of the vertex. -/
theorem nonempty_path (h : (VertFrame.graph G 0).IsPerronFrobenius d G.weight) (a : G.V) :
    Nonempty ((strings h).Path (G.depth a) a) := by
  by_contra h0
  have ha := GradedShape.at_depth a
  refine F.tr_proj_ne_zero ha ?_
  rw [← one_mul (F.proj a _), ← sum_word_mul_star F h (G.depth a), Finset.sum_mul,
    Finset.sum_eq_zero, map_zero]
  rintro ⟨v, p⟩ -
  have hva : v ≠ a := by
    rintro rfl
    exact h0 ⟨p⟩
  have h1 := F.ortho v a _ hva (at_path p) ha (star (word F p)) (star_mem (word_mem F p))
  rw [← F.star_proj (at_path p), ← star_mul, word_mul_proj] at h1
  rw [mul_assoc, h1, mul_zero]

section Converse

variable {h : (VertFrame.graph G 0).IsPerronFrobenius L.modulus G.weight}
  (P : PathModel (strings h) (fun n => L.alg i (i + n)) L.tr fun n => L.e (i + n))

/-- Elements of a level are images of combinations of strings. -/
theorem exists_hom_eq {n : ℕ} {x : 𝔄} (hx : x ∈ L.alg i (i + n)) : ∃ y, P.hom n y = x :=
  ⟨(P.equiv n).symm ⟨x, hx⟩, congrArg Subtype.val ((P.equiv n).apply_symm_apply _)⟩

/-- The length of a path may be given in another way. -/
theorem exists_string_eq {m n : ℕ} {a : G.V} (hmn : m = n) (q : (strings h).Path m a) :
    ∃ q' : (strings h).Path n a, P.hom m (string q q) = P.hom n (string q' q') := by
  subst hmn
  exact ⟨q, rfl⟩

/-- The minimal projections of a path model at chosen paths describe the row. -/
theorem isRowShape (hb : G.weight G.base = 1) (q : ∀ a, (strings h).Path (G.depth a) a) :
    IsRowShape L i G fun a => P.hom (G.depth a) (string (q a) (q a)) where
  sum_weight a := by
    rw [← h.2.2 a]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [VertFrame.graph]
    split_ifs <;> simp
  proj_base := by
    obtain ⟨q', hq'⟩ := exists_string_eq P G.depth_base (q G.base)
    refine hq'.trans ((congrArg (P.hom 0) ?_).trans (map_one _))
    ext w x y
    have hx := (eq_start ⟨_, q'⟩).trans (eq_start ⟨w, x⟩).symm
    have hy := (eq_start ⟨_, q'⟩).trans (eq_start ⟨w, y⟩).symm
    rw [string_apply, if_pos ⟨hx, hy⟩, sigma_mk_injective (hx.symm.trans hy), Pi.one_apply,
      Matrix.one_apply_eq]
  proj_mem a := (P.equiv _ _).2
  isStarProjection_proj a :=
    ⟨by rw [IsIdempotentElem, ← map_mul, string_mul_string, if_pos rfl],
      by rw [IsSelfAdjoint, ← map_star, star_string]⟩
  sandwich a x hx := by
    obtain ⟨y, rfl⟩ := exists_hom_eq P hx
    exact ⟨y a (q a) (q a), by rw [← map_mul, ← map_mul, string_mul_mul_string, map_smul]⟩
  tr_proj a := by
    have hs : ∑ᶠ s : Σ v, (strings h).Start v, (strings h).weight s.1 = 1 := by
      refine (finsum_eq_single _ (⟨G.base, ⟨rfl⟩⟩ : Σ v, (strings h).Start v) ?_).trans hb
      rintro ⟨v, ⟨rfl⟩⟩ hv
      exact absurd rfl hv
    refine (P.trace_equiv _ _).trans ?_
    rw [levelTrace_string, if_pos rfl, hs, mul_one]
    rfl
  ortho a b hab hd x hx := by
    obtain ⟨q', hq'⟩ := exists_string_eq P hd.symm (q b)
    obtain ⟨y, rfl⟩ := exists_hom_eq P hx
    rw [hq', ← map_mul, ← map_mul, string_mul_mul_string_of_ne hab, map_zero]
  ortho_e a k hd x hx := by
    obtain ⟨q', hq'⟩ := exists_string_eq P hd (q a)
    obtain ⟨y, rfl⟩ := exists_hom_eq P hx
    have he : P.hom (k + 2) ((strings h).jonesProj k) = L.e (i + k + 1) := P.equiv_jonesProj k
    rw [hq', ← he, ← map_mul, ← map_mul]
    refine (congrArg (P.hom (k + 2)) ?_).trans (map_zero _)
    have : IsEmpty ((strings h).Path k a) := ⟨fun p => by have := (at_path p).1; omega⟩
    ext w : 1
    obtain rfl | hw := eq_or_ne w a
    · rw [Pi.mul_apply, jonesProj, Fintype.sum_empty, mul_zero, Pi.zero_apply]
    · rw [Pi.mul_apply, Pi.mul_apply, string_apply_ne hw, zero_mul, zero_mul, Pi.zero_apply]
  corner a b hab hd := by
    obtain ⟨q', hq'⟩ := exists_string_eq P hd (q b)
    let e : EdgeTo (strings h).graph a := (edgeEquiv h a).symm ⟨b, hab⟩
    let r : (strings h).Path (G.depth a + 1) b := .snoc e.rev (q a)
    refine ⟨P.hom _ (string r q'), by rw [hd]; exact (P.equiv _ _).2, ?_⟩
    have hr : (strings h).incl _ (string (q a) (q a)) * string r q' = string r q' := by
      rw [incl_string, Finset.sum_mul, Finset.sum_eq_single e]
      · exact (string_mul_string r r r q').trans (if_pos rfl)
      · exact fun f _ hf => string_mul_string_of_ne (fun hfb => hf (edgeTo_ext hfb)) _ _ _ _
      · exact fun h' => absurd (Finset.mem_univ _) h'
    have hi : P.hom (G.depth a) (string (q a) (q a)) =
        P.hom (G.depth a + 1) ((strings h).incl _ (string (q a) (q a))) :=
      (P.equiv_incl _ _).symm
    rw [hq', hi, ← map_mul, ← map_mul, hr, string_mul_string, if_pos rfl]
    intro h0
    have h1 := congrFun₂ (congrFun (P.injective_hom _ (h0.trans (map_zero _).symm)) b) r q'
    rw [string_apply_self, Matrix.single_apply_same] at h1
    exact one_ne_zero h1

end Converse

/-- **Frames and path models.** The row `i` of a λ-lattice has a frame along a graph exactly when
the weights of the graph are an eigenvector with value one at the base, every vertex is the end of a
path from the base whose length is its depth, and the row has a path model on the graph. -/
theorem nonempty_rowFrame_iff : Nonempty (RowFrame L i G) ↔
    ∃ h : (VertFrame.graph G 0).IsPerronFrobenius L.modulus G.weight, G.weight G.base = 1 ∧
      (∀ a, Nonempty ((strings h).Path (G.depth a) a)) ∧
        Nonempty (PathModel (strings h) (fun n => L.alg i (i + n)) L.tr fun n => L.e (i + n)) := by
  refine ⟨fun ⟨F⟩ => ⟨isPerronFrobenius F, ?_, nonempty_path F _, ⟨pathModel F⟩⟩,
    fun ⟨_, hb, hp, ⟨P⟩⟩ => (exists_rowFrame (isRowShape P hb fun a => (hp a).some)).nonempty⟩
  have h := F.tr_proj _ _ GradedShape.at_base
  rw [F.proj_base, L.tr_one, pow_zero, div_one] at h
  exact_mod_cast h.symm

end Published2.Links.RowFrame
