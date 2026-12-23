import Canon.Lemmas.Links2.Paragroup.BlockDiagonal
import Canon.Lemmas.Links2.Paragroup.RectUnitary
import Canon.Published2.Paragroup.BiunitaryConnection

/-!
# The identity connection and the product of two connections are biunitary

The blocks of a product of two connections are products of block diagonal matrices that are made of
the blocks of the factors.

## Main results

* `Published2.Paragroup.BiunitaryConnection.isBiunitary_one`
* `Published2.Paragroup.BiunitaryConnection.isBiunitary_product`
-/

open scoped ComplexConjugate Matrix

namespace Published2.Paragroup

open Matrix

theorem FourGraphs.Connection.IsBiunitary.isRectUnitary {V W : Type} {Γ : FourGraphs V W}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {α : Γ.Connection} (h : α.IsBiunitary)
    (a : V) (d : W) : IsRectUnitary (α.block a d) :=
  ⟨h.block_mul_conjTranspose a d, h.conjTranspose_mul_block a d⟩

namespace BiunitaryConnection

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V]
  [DecidableEq W]

/-! ### The identity connection -/

/-- The edge of the lower graph that is the upper edge of a cell with trivial vertical edges. -/
def sameEdge (G : BipartiteMultigraph V) {a b c d : V} (k : Fin (G.adj a b)) (m : PLift (a = c))
    (n : PLift (b = d)) : Fin (G.adj c d) :=
  k.cast (congrArg₂ G.adj m.down n.down)

theorem isBiunitary_one (K : WeightedGraph V) :
    FourGraphs.Connection.IsBiunitary
      (Γ := fourGraphs K K (fun v w => PLift (v = w)) fun _ _ e => congrArg K.graph.side e.down)
      fun _ _ _ _ k m n l => if sameEdge K.graph k m n = l then 1 else 0 := by
  let f (a d : V) : (Σ c, PLift (a = c) × Fin (K.graph.adj c d)) ≃ Fin (K.graph.adj a d) :=
    ⟨fun | ⟨_, ⟨rfl⟩, l⟩ => l, fun l => ⟨a, ⟨rfl⟩, l⟩, fun | ⟨_, ⟨rfl⟩, _⟩ => rfl, fun _ => rfl⟩
  let g (a d : V) : (Σ b, Fin (K.graph.adj a b) × PLift (b = d)) ≃ Fin (K.graph.adj a d) :=
    ⟨fun | ⟨_, k, ⟨rfl⟩⟩ => k, fun k => ⟨d, k, ⟨rfl⟩⟩, fun | ⟨_, _, ⟨rfl⟩⟩ => rfl, fun _ => rfl⟩
  have hblock (a d : V) : IsRectUnitary (FourGraphs.Connection.block
      (Γ := fourGraphs K K (fun v w => PLift (v = w)) fun _ _ e => congrArg K.graph.side e.down)
      (fun _ _ _ _ k m n l => if sameEdge K.graph k m n = l then 1 else 0) a d) := by
    convert (IsRectUnitary.one (m := Fin (K.graph.adj a d))).submatrix (f a d) (g a d) using 1
    ext ⟨_, ⟨rfl⟩, l⟩ ⟨_, k, ⟨rfl⟩⟩
    exact if_congr eq_comm rfl rfl
  refine ⟨fun a d => (hblock a d).mul_conjTranspose, fun a d => (hblock a d).conjTranspose_mul, ?_⟩
  rintro a b _ _ k ⟨rfl⟩ ⟨rfl⟩ l
  have h : K.weight a * K.weight b / (K.weight b * K.weight a) = 1 := by
    rw [mul_comm, div_self (mul_pos (K.weight_pos b) (K.weight_pos a)).ne']
  have hc : sameEdge K.graph (k.cast (K.graph.adj_comm a b)) ⟨rfl⟩ ⟨rfl⟩ =
      l.cast (K.graph.adj_comm a b) ↔ sameEdge K.graph k ⟨rfl⟩ ⟨rfl⟩ = l := by
    simp only [Fin.ext_iff]
    rfl
  simp only [hc, h, Real.sqrt_one, Complex.ofReal_one, one_mul, apply_ite conj, map_one, map_zero]

omit [Fintype V] in
theorem card_plift_eq (v w : V) : Fintype.card (PLift (v = w)) = if v = w then 1 else 0 := by
  split_ifs with h
  · have : Unique (PLift (v = w)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
    exact Fintype.card_unique
  · have : IsEmpty (PLift (v = w)) := ⟨fun e => h e.down⟩
    exact Fintype.card_eq_zero

/-! ### Products -/

variable {K : WeightedGraph U} {L : WeightedGraph V} {M : WeightedGraph W}
  (α : BiunitaryConnection K L) (β : BiunitaryConnection L M)

/-- The vertical edges of the product of two connections. -/
abbrev ProductEdge (u : U) (w : W) : Type := Σ v, α.Edge u v × β.Edge v w

/-- The paths down two edges and right, sorted by their first edge. -/
def rowEquiv (a : U) (f : W) : (Σ e, ProductEdge α β a e × Fin (M.graph.adj e f)) ≃
    Σ x : (Σ c, α.Edge a c), Σ e, β.Edge x.1 e × Fin (M.graph.adj e f) where
  toFun x := ⟨⟨x.2.1.1, x.2.1.2.1⟩, x.1, x.2.1.2.2, x.2.2⟩
  invFun x := ⟨x.2.1, ⟨x.1.1, x.1.2, x.2.2.1⟩, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The paths down, right and down, sorted by their first edge or by their last edge. -/
def midEquiv (a : U) (f : W) :
    (Σ x : (Σ c, α.Edge a c), Σ d, Fin (L.graph.adj x.1 d) × β.Edge d f) ≃
      Σ y : (Σ d, β.Edge d f), Σ c, α.Edge a c × Fin (L.graph.adj c y.1) where
  toFun x := ⟨⟨x.2.1, x.2.2.2⟩, x.1.1, x.1.2, x.2.2.1⟩
  invFun y := ⟨⟨y.2.1, y.2.2.1⟩, y.1.1, y.2.2.2, y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The paths right and down two edges, sorted by their last edge. -/
def colEquiv (a : U) (f : W) : (Σ b, Fin (K.graph.adj a b) × ProductEdge α β b f) ≃
    Σ y : (Σ d, β.Edge d f), Σ b, Fin (K.graph.adj a b) × α.Edge b y.1 where
  toFun x := ⟨⟨x.2.2.1, x.2.2.2.2⟩, x.1, x.2.1, x.2.2.2.1⟩
  invFun y := ⟨y.2.1, y.2.2.1, y.1.1, y.2.2.2, y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The four graphs of the product of two connections. -/
abbrev productGraphs : FourGraphs U W :=
  fourGraphs K M (ProductEdge α β) fun _ _ e => (α.side_eq _ _ e.2.1).trans (β.side_eq _ _ e.2.2)

/-- The values of the product of two connections. -/
abbrev productValue : (productGraphs α β).Connection := fun _ _ _ _ k m n l =>
  ∑ i : Fin (L.graph.adj m.1 n.1), α.value k m.2.1 n.2.1 i * β.value i m.2.2 n.2.2 l

theorem block_productValue (a : U) (f : W) : (productValue α β).block a f =
    (blockDiagonal' fun x : (Σ c, α.Edge a c) => β.value.block x.1 f).submatrix
        (rowEquiv α β a f) (Equiv.refl _) *
      (blockDiagonal' fun y : (Σ d, β.Edge d f) => α.value.block a y.1).submatrix
        (midEquiv α β a f) (colEquiv α β a f) := by
  ext ⟨e, ⟨c, m, m'⟩, l⟩ ⟨b, k, ⟨d, n, n'⟩⟩
  refine Eq.trans ?_ (blockDiagonal'_mul_apply (fun x : (Σ c, α.Edge a c) => β.value.block x.1 f)
    ((blockDiagonal' fun y : (Σ d, β.Edge d f) => α.value.block a y.1).submatrix
      (midEquiv α β a f) (colEquiv α β a f)) ⟨c, m⟩ ⟨e, m', l⟩ ⟨b, k, ⟨d, n, n'⟩⟩).symm
  change ∑ i : Fin (L.graph.adj c d), α.value k m n i * β.value i m' n' l = _
  rw [Fintype.sum_sigma, Finset.sum_eq_single d, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single n']
    · exact (mul_comm _ _).trans (congrArg (_ * ·) (blockDiagonal'_apply_eq
        (fun y : (Σ d, β.Edge d f) => α.value.block a y.1) ⟨d, n'⟩ ⟨c, m, i⟩ ⟨b, k, n⟩).symm)
    · exact fun x _ hx => mul_eq_zero_of_right _ (blockDiagonal'_apply_ne
        (fun y : (Σ d, β.Edge d f) => α.value.block a y.1) (k := ⟨d, x⟩) (k' := ⟨d, n'⟩) ⟨c, m, i⟩
        ⟨b, k, n⟩ fun h => hx (eq_of_heq (Sigma.mk.inj h).2))
    · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun d' _ hd => Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _
      (blockDiagonal'_apply_ne (fun y : (Σ d, β.Edge d f) => α.value.block a y.1) (k := ⟨d', z.2⟩)
        (k' := ⟨d, n'⟩) ⟨c, m, z.1⟩ ⟨b, k, n⟩ fun h => hd (congrArg Sigma.fst h))
  · exact fun h => absurd (Finset.mem_univ _) h

theorem isBiunitary_product : (productValue α β).IsBiunitary := by
  have hblock (a : U) (f : W) : IsRectUnitary ((productValue α β).block a f) := by
    rw [block_productValue]
    exact ((IsRectUnitary.blockDiagonal' fun x => β.isBiunitary.isRectUnitary _ _).submatrix _ _).mul
      ((IsRectUnitary.blockDiagonal' fun y => α.isBiunitary.isRectUnitary _ _).submatrix _ _)
  refine ⟨fun a f => (hblock a f).mul_conjTranspose, fun a f => (hblock a f).conjTranspose_mul, ?_⟩
  rintro a b e f k ⟨c, m, m'⟩ ⟨d, n, n'⟩ l
  change ∑ i : Fin (L.graph.adj d c), α.value (k.cast _) n m i * β.value i n' m' (l.cast _) =
    _ * conj (∑ i : Fin (L.graph.adj c d), α.value k m n i * β.value i m' n' l)
  have ha := K.weight_pos a
  have hb := K.weight_pos b
  have hc := L.weight_pos c
  have hd := L.weight_pos d
  have he := M.weight_pos e
  have hf := M.weight_pos f
  have h : K.weight a * M.weight f / (K.weight b * M.weight e) =
      K.weight a * L.weight d / (K.weight b * L.weight c) *
        (L.weight c * M.weight f / (L.weight d * M.weight e)) := by
    field_simp
  rw [← Equiv.sum_comp (finCongr (L.graph.adj_comm c d)), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := α.isBiunitary.renormalization k m n i
  have h2 := β.isBiunitary.renormalization i m' n' l
  rw [finCongr_apply, h1, h2, h, Real.sqrt_mul (by positivity), map_mul, Complex.ofReal_mul]
  ring

theorem sum_productEdge_lower (u : U) :
    ∑ w, Fintype.card (ProductEdge α β u w) * M.weight w = α.dim * β.dim * K.weight u := by
  calc _ = ∑ v, Fintype.card (α.Edge u v) * ∑ w, Fintype.card (β.Edge v w) * M.weight w := by
        simp only [Fintype.card_sigma, Fintype.card_prod, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul,
          Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = β.dim * ∑ v, Fintype.card (α.Edge u v) * L.weight v := by
        simp only [β.sum_lower, Finset.mul_sum, mul_left_comm]
    _ = _ := by rw [α.sum_lower]; ring

theorem sum_productEdge_upper (w : W) :
    ∑ u, Fintype.card (ProductEdge α β u w) * K.weight u = α.dim * β.dim * M.weight w := by
  calc _ = ∑ v, Fintype.card (β.Edge v w) * ∑ u, Fintype.card (α.Edge u v) * K.weight u := by
        simp only [Fintype.card_sigma, Fintype.card_prod, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul,
          Finset.mul_sum, mul_assoc, mul_left_comm]
        exact Finset.sum_comm
    _ = α.dim * ∑ v, Fintype.card (β.Edge v w) * L.weight v := by
        simp only [α.sum_upper, Finset.mul_sum, mul_left_comm]
    _ = _ := by rw [β.sum_upper]; ring

end BiunitaryConnection

end Published2.Paragroup
