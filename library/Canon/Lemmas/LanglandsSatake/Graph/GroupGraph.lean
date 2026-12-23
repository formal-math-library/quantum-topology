/-
Graphs of loops of a group in the representations of a matrix realisation.
-/
import Canon.LanglandsSatake.GraphAmbient
import Canon.Lemmas.LanglandsSatake.Graph.LoopGraph
import Canon.Lemmas.LanglandsStatement.Satake.ArcWindow

/-!
# Graphs of loops of a group in a matrix realisation

Two loops of level `N` of a group with a faithful matrix realisation have the same graphs between
the windows of radius `a` and `a + N` in all the representations exactly when they differ on the
right by a loop congruent to the unit modulo `t ^ (2 a)`.  For `0 < a` the stable subspaces of the
two windows that map onto the first and meet it in zero are the graphs of loops of level `N` of
the general linear group.

## Main results

* `LanglandsSatake.graphWindow_eq_slotGraph`: the graph of a loop is cut out by the inverse.
* `LanglandsSatake.forall_loopGraph_eq_iff`: equality of the graphs of two loops.
* `LanglandsSatake.span_slotColumn_eq`, `LanglandsSatake.exists_slotGraph_eq`: the same in the
  slots of a realisation.
-/

noncomputable section

universe u

open Matrix LaurentSeries LanglandsStatement AlgebraicGeometry

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {K : Type u} [Field K] [Algebra k K]

theorem matrix_mul_inv (x : LoopGroup k H K) (j : Fin ρ.count) :
    ρ.matrix x j * ρ.matrix x⁻¹ j = 1 ∧ ρ.matrix x⁻¹ j * ρ.matrix x j = 1 := by
  have h1 : ρ.matrix (1 : LoopGroup k H K) j = 1 :=
    HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)
  constructor <;> rw [← ρ.matrix_mul] <;> simp [h1]

/-- The matrix of the inverse of a loop evaluates the antipodes. -/
theorem matrix_inv_apply (x : LoopGroup k H K) (j : Fin ρ.count) (a b : Fin (ρ.size j)) :
    ρ.matrix x⁻¹ j a b = x.val.ofConv (HopfAlgebra.antipode k (ρ.coeff j a b)) := by
  have e : x = HopfAlgebra.pointsMap k H x.val.ofConv (HopfAlgebra.universalPoint k H) :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
  conv_lhs => rw [e, ← map_inv]
  rfl

/-- A bounded loop and its inverse have matrices with bounded poles. -/
theorem matrix_mem_degreeGE {N : ℕ} {x : LoopGroup k H K} (hx : ρ.IsBounded N x)
    (j : Fin ρ.count) :
    (∀ a b, ρ.matrix x j a b ∈ degreeGE (-N : ℤ)) ∧
      ∀ a b, ρ.matrix x⁻¹ j a b ∈ degreeGE (-N : ℤ) :=
  ⟨fun a b => ((ρ.isBounded_iff N).1 hx j).1 a b, fun a b => ((ρ.isBounded_iff N).1 hx j).2 a b⟩

theorem algebraMap_mem_degreeGE_zero (c : k) :
    algebraMap k (LaurentSeries K) c ∈ degreeGE (0 : ℤ) := fun l hl => by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hl.ne]

/-- A loop is congruent to the unit modulo `t ^ m` as soon as its matrices and those of its
inverse are. -/
theorem apply_sub_counit_mem_degreeGE {m : ℕ} {x : LoopGroup k H K}
    (h : ∀ j a b, (ρ.matrix x j - 1) a b ∈ degreeGE (m : ℤ))
    (h' : ∀ j a b, (ρ.matrix x⁻¹ j - 1) a b ∈ degreeGE (m : ℤ)) (f : H) :
    x.val.ofConv f - algebraMap k (LaurentSeries K) (Coalgebra.counit f) ∈
      degreeGE (m : ℤ) := by
  have hmem : f ∈ Algebra.adjoin k (⋃ j, ⋃ a, ⋃ b,
      ({ρ.coeff j a b, HopfAlgebra.antipode k (ρ.coeff j a b)} : Set H)) :=
    ρ.generates ▸ Algebra.mem_top
  induction hmem using Algebra.adjoin_induction with
  | mem f hf =>
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    obtain ⟨j, a, b, rfl | rfl⟩ := hf
    · convert h j a b using 1
      rw [(ρ.isComatrix j).2, Matrix.sub_apply, Matrix.one_apply, apply_ite (algebraMap k _),
        map_one, map_zero]
      rfl
    · convert h' j a b using 1
      rw [HopfAlgebra.counit_antipode, (ρ.isComatrix j).2, Matrix.sub_apply, Matrix.one_apply,
        apply_ite (algebraMap k _), map_one, map_zero]
      rw [matrix_inv_apply]
  | algebraMap c =>
    rw [Bialgebra.counit_algebraMap, AlgHom.commutes, sub_self]
    exact zero_mem _
  | add f g _ _ hf hg => simpa [add_sub_add_comm] using add_mem hf hg
  | mul f g _ _ hf hg =>
    rw [map_mul, Bialgebra.counit_mul, map_mul]
    have hc := algebraMap_mem_degreeGE_zero (k := k) (K := K)
    have hg0 : x.val.ofConv g ∈ degreeGE (0 : ℤ) := by
      simpa using add_mem (degreeGE_anti (Int.natCast_nonneg m) hg) (hc (Coalgebra.counit g))
    have h1 := add_mem (degreeGE_anti (by omega) (mul_mem_degreeGE hf hg0))
      (degreeGE_anti (n := (0 : ℤ) + m) (m := (m : ℤ)) (by omega)
        (mul_mem_degreeGE (hc (Coalgebra.counit f)) hg))
    convert h1 using 1
    ring

/-- The matrix of a loop congruent to the unit is congruent to the identity. -/
theorem matrix_sub_one_mem_degreeGE {m : ℕ} {x : LoopGroup k H K}
    (h : ∀ f, x.val.ofConv f - algebraMap k (LaurentSeries K) (Coalgebra.counit f) ∈
      degreeGE (m : ℤ)) (j : Fin ρ.count) (a b : Fin (ρ.size j)) :
    (ρ.matrix x j - 1) a b ∈ degreeGE (m : ℤ) := by
  convert h (ρ.coeff j a b) using 1
  rw [(ρ.isComatrix j).2, Matrix.sub_apply, Matrix.one_apply, apply_ite (algebraMap k _),
    map_one, map_zero]
  rfl

/-- **Equality of the graphs of two loops.** -/
theorem forall_loopGraph_eq_iff {a N : ℕ} {x y : LoopGroup k H K} (hx : ρ.IsBounded N x)
    (hy : ρ.IsBounded N y) :
    (∀ j, loopGraph a (a + N) (ρ.matrix x⁻¹ j) = loopGraph a (a + N) (ρ.matrix y⁻¹ j)) ↔
      ∀ f, (x⁻¹ * y).val.ofConv f - algebraMap k (LaurentSeries K) (Coalgebra.counit f) ∈
        degreeGE ((2 * a : ℕ) : ℤ) := by
  have key : ∀ j, loopGraph a (a + N) (ρ.matrix x⁻¹ j) = loopGraph a (a + N) (ρ.matrix y⁻¹ j) ↔
      (∀ p q, (ρ.matrix (x⁻¹ * y) j - 1) p q ∈ degreeGE ((2 * a : ℕ) : ℤ)) ∧
        ∀ p q, (ρ.matrix (x⁻¹ * y)⁻¹ j - 1) p q ∈ degreeGE ((2 * a : ℕ) : ℤ) := fun j => by
    rw [loopGraph_eq_iff rfl (matrix_mul_inv ρ x j).1 (matrix_mul_inv ρ x j).2
      (matrix_mul_inv ρ y j).1 (matrix_mul_inv ρ y j).2 (matrix_mem_degreeGE ρ hx j).1
      (matrix_mem_degreeGE ρ hx j).2 (matrix_mem_degreeGE ρ hy j).1
      (matrix_mem_degreeGE ρ hy j).2, _root_.mul_inv_rev, inv_inv, ρ.matrix_mul, ρ.matrix_mul]
  refine ⟨fun h => apply_sub_counit_mem_degreeGE ρ (fun j => ((key j).1 (h j)).1)
    fun j => ((key j).1 (h j)).2, fun h j => (key j).2 ⟨matrix_sub_one_mem_degreeGE ρ h j, ?_⟩⟩
  intro p q
  have h2 := h (HopfAlgebra.antipode k (ρ.coeff j p q))
  rw [HopfAlgebra.counit_antipode, (ρ.isComatrix j).2] at h2
  convert h2 using 1
  rw [Matrix.sub_apply, Matrix.one_apply, apply_ite (algebraMap k _), map_one, map_zero]
  rw [matrix_inv_apply]

/-- The coordinates of the slots of two windows. -/
abbrev slotsEquiv (a b : ℕ) (j : Fin ρ.count) :
    ρ.Slots j a ⊕ ρ.Slots j b ≃ Fin (ρ.size j) × Fin (2 * a) ⊕ Fin (ρ.size j) × Fin (2 * b) :=
  Equiv.ulift.sumCongr Equiv.ulift

/-- The graph of a loop of the general linear group in the slots of a representation. -/
def slotGraph (a b : ℕ) (j : Fin ρ.count)
    (A' : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries K)) :
    Submodule K (ρ.Slots j a ⊕ ρ.Slots j b → K) :=
  (loopGraph a b A').comap (LinearMap.funLeft K K (slotsEquiv ρ a b j).symm)

/-- The truncated column `t ^ (i - a) e_c` and its image, in the slots. -/
def slotColumn (a b : ℕ) (j : Fin ρ.count)
    (A : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries K)) (ci : Fin (ρ.size j) × ℕ) :
    ρ.Slots j a ⊕ ρ.Slots j b → K :=
  Sum.elim (fun p => if p.down.1 = ci.1 ∧ (p.down.2 : ℕ) = ci.2 then 1 else 0)
    fun p => (A p.down.1 ci.1).coeff ((p.down.2 : ℤ) - b - ((ci.2 : ℤ) - a))

omit [Algebra k K] in
/-- The graph in the slots is spanned by the columns. -/
theorem span_slotColumn_eq {a b N : ℕ} (hb : b = a + N) {j : Fin ρ.count}
    {A A' : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries K)} (h : A * A' = 1)
    (h' : A' * A = 1) (hA : ∀ p q, A p q ∈ degreeGE (-N : ℤ))
    (hA' : ∀ p q, A' p q ∈ degreeGE (-N : ℤ)) :
    Submodule.span K (Set.range (slotColumn ρ a b j A)) = slotGraph ρ a b j A' := by
  have he : ∀ ci, slotColumn ρ a b j A ci = graphColumn a b A ci ∘ slotsEquiv ρ a b j := by
    intro ci
    funext p
    rcases p with p | p
    · exact (graphColumn_inl a b A ci p.down).symm
    · exact (graphColumn_inr a b A ci p.down).symm
  rw [slotGraph, ← span_graphColumn_eq hb h h' hA hA']
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨ci, rfl⟩
    refine Submodule.subset_span ⟨ci, ?_⟩
    funext p
    rcases p with p | p <;> simp [he, LinearMap.funLeft_apply]
  · rw [Submodule.mem_comap] at hx
    have hle : Submodule.span K (Set.range (graphColumn a b A)) ≤
        (Submodule.span K (Set.range (slotColumn ρ a b j A))).comap
          (LinearMap.funLeft K K (slotsEquiv ρ a b j)) :=
      Submodule.span_le.2 (by
        rintro _ ⟨ci, rfl⟩
        exact Submodule.subset_span ⟨ci, he ci⟩)
    have h1 := hle hx
    rw [Submodule.mem_comap] at h1
    convert h1 using 1
    funext p
    rcases p with p | p <;> simp [LinearMap.funLeft_apply]

/-- The graph of a loop of level `N` is the subspace cut out by its inverse. -/
theorem graphWindow_eq_slotGraph {M N : ℕ} {g : LoopGroup k H K} (hg : ρ.IsBounded N g)
    (j : Fin ρ.count) :
    graphWindow ρ M (M + N) g j = slotGraph ρ M (M + N) j (ρ.matrix g⁻¹ j) := by
  obtain ⟨hA, hA'⟩ := matrix_mem_degreeGE ρ hg j
  have hmap : ∀ P, graphMap ρ M (M + N) g j P =
      truncatePair M (M + N) (ρ.matrix g j) P ∘ slotsEquiv ρ M (M + N) j := fun P => by
    funext p
    rcases p with p | p <;> rfl
  ext x
  rw [slotGraph, Submodule.mem_comap, graphWindow, Submodule.mem_map]
  constructor
  · rintro ⟨P, hP, rfl⟩
    convert truncatePair_mem_loopGraph rfl (matrix_mul_inv ρ g j).2 hA hA' hP using 1
    funext p
    rcases p with p | p <;> simp [hmap, LinearMap.funLeft_apply]
  · intro hx
    obtain ⟨u, hu, -, he⟩ :=
      exists_truncatePair_of_mem_loopGraph (matrix_mul_inv ρ g j).1 hx
    refine ⟨u, hu, ?_⟩
    rw [hmap, ← he]
    funext p
    rcases p with p | p <;> simp [LinearMap.funLeft_apply]

/-- **Two loops of level `N` have the same graphs exactly when they differ on the right by a loop
congruent to the unit modulo `t ^ (2 M)`.** -/
theorem forall_graphWindow_eq_iff {M N : ℕ} {x y : LoopGroup k H K} (hx : ρ.IsBounded N x)
    (hy : ρ.IsBounded N y) :
    (∀ j, graphWindow ρ M (M + N) x j = graphWindow ρ M (M + N) y j) ↔
      ∀ f, (x⁻¹ * y).val.ofConv f - algebraMap k (LaurentSeries K) (Coalgebra.counit f) ∈
        degreeGE ((2 * M : ℕ) : ℤ) := by
  rw [← forall_loopGraph_eq_iff ρ hx hy]
  refine forall_congr' fun j => ?_
  rw [graphWindow_eq_slotGraph ρ hx, graphWindow_eq_slotGraph ρ hy, slotGraph, slotGraph]
  exact (Submodule.comap_injective_of_surjective
    (LinearMap.funLeft_surjective_of_injective K K _ (Equiv.injective _))).eq_iff

/-- The shift of a slot vector: multiplication by `t` on a window. -/
def slotShift (j : Fin ρ.count) (a : ℕ) (v : ρ.Slots j a → K) : ρ.Slots j a → K :=
  fun p => windowShift (ρ.size j) a (fun q => v ⟨q⟩) p.down

omit [Algebra k K] in
/-- **Stable subspaces transversal to the first window, in the slots.** -/
theorem exists_slotGraph_eq {a b N : ℕ} (hb : b = a + N) (ha : 0 < a) {j : Fin ρ.count}
    {W : Submodule K (ρ.Slots j a ⊕ ρ.Slots j b → K)}
    (hstab : ∀ x ∈ W,
      Sum.elim (slotShift ρ j a (x ∘ Sum.inl)) (slotShift ρ j b (x ∘ Sum.inr)) ∈ W)
    (honto : ∀ v, ∃ w, Sum.elim v w ∈ W)
    (hinj : ∀ v, Sum.elim v (0 : ρ.Slots j b → K) ∈ W → v = 0) :
    ∃ A A' : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries K), A * A' = 1 ∧
      A' * A = 1 ∧ (∀ p q, A p q ∈ degreeGE (-N : ℤ)) ∧ (∀ p q, A' p q ∈ degreeGE (-N : ℤ)) ∧
      W = slotGraph ρ a b j A' := by
  obtain ⟨A, A', h, h', hA, hA', hW⟩ := exists_loopGraph_eq hb ha
    (W := W.comap (LinearMap.funLeft K K (slotsEquiv ρ a b j)))
    (fun x hx => by
      rw [Submodule.mem_comap] at hx ⊢
      convert hstab _ hx using 1
      funext p
      rcases p with p | p <;> rfl)
    (fun v => by
      obtain ⟨w, hw⟩ := honto fun p => v p.down
      refine ⟨fun p => w ⟨p⟩, ?_⟩
      rw [Submodule.mem_comap]
      convert hw using 1
      funext p
      rcases p with p | p <;> rfl)
    (fun v hv => by
      rw [Submodule.mem_comap] at hv
      have h0 := hinj (fun p => v p.down) (by
        convert hv using 1
        funext p
        rcases p with p | p <;> rfl)
      funext p
      exact congr_fun h0 ⟨p⟩)
  refine ⟨A, A', h, h', hA, hA', ?_⟩
  ext x
  rw [slotGraph, ← hW, Submodule.mem_comap, Submodule.mem_comap]
  exact Iff.of_eq (congrArg (· ∈ W) (funext fun p => by
    rcases p with p | p <;> simp [LinearMap.funLeft_apply]))

end LanglandsSatake

end
