import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Bases
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebCohomology

/-!
# The classes of the flags in a strand of a web

Some indices are split off their strand on an edge of a web, one by one. The monomials in the Chern
classes of these indices, with bounded exponents, are a basis of the classes of all sheaves.

## Main definitions

* `WebsterWilliamson.Web.Hom.SplitsOff`: maps of webs that split off several indices.

## Main results

* `WebsterWilliamson.Web.Hom.SplitsOff.bijective_sum_eval`: the basis.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts

/-- Bases of the two steps of a tower of modules give a basis. -/
theorem bijective_sum_prod {R M₀ M₁ M₂ ι κ : Type*} [CommRing R] [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [Fintype ι] [Fintype κ]
    {p : M₀ →ₗ[R] M₁} {q : M₁ →ₗ[R] M₂} {a : ι → Module.End R M₁} {a' : ι → Module.End R M₂}
    {b : κ → Module.End R M₂} (ha : ∀ i m, q (a i m) = a' i (q m))
    (h₁ : Function.Bijective fun y : ι → M₀ ↦ ∑ i, a i (p (y i)))
    (h₂ : Function.Bijective fun y : κ → M₁ ↦ ∑ j, b j (q (y j))) :
    Function.Bijective fun y : ι × κ → M₀ ↦ ∑ i, b i.2 (a' i.1 (q (p (y i)))) := by
  let e : (ι × κ → M₀) ≃ (κ → ι → M₀) :=
    (Equiv.curry ι κ M₀).trans (Equiv.piComm fun _ _ ↦ M₀)
  refine (congrArg Function.Bijective (funext fun y ↦ ?_)).mpr
    ((h₂.comp (Function.Bijective.piMap fun _ : κ ↦ h₁)).comp e.bijective)
  simp [Fintype.sum_prod_type_right, ha, e, Pi.map]

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

namespace QuotientStack.ChernClasses

variable {S : QuotientStack k} {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}

theorem mul_pow_eq_product (χ : Character S) (i : ℕ) (x : Classes P) :
    (c.mul χ ^ i) x = Classes.product (fun _ _ h ↦ c.pow χ i h) x := by
  induction i generalizing x with
  | zero =>
    refine Classes.eq_product (fun b n hn ↦ (Nat.not_lt_zero n hn).elim) fun b b' hb n ↦ ?_
    obtain rfl : b = b' := (add_zero b).symm.trans hb
    exact (c.comp_pow_zero χ (x b n)).symm
  | succ i ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    refine Classes.eq_product (fun b n hn ↦ ?_) fun b b' hb n ↦ ?_
    · obtain hn' | hn' := lt_or_ge n (2 * i)
      · exact Classes.product_apply_of_lt _ hn' _
      · refine Classes.product_apply_eq_zero _ (sub_add_cancel b i) (Nat.sub_add_cancel hn') ?_
        exact c.mul_apply_of_lt χ (by omega) x
    · have hb' : b + 1 + i = b' := by rw [← hb]; push_cast; ring
      rw [Classes.product_apply _ hb' (n := n + 2) (by ring), c.mul_apply χ rfl rfl]
      exact (c.comp_pow_succ χ hb rfl rfl hb' rfl (by ring) (x b n)).symm

theorem eval_prod_succ [IsAlgClosed F] {n : ℕ} (χ : Fin (n + 1) → Character S)
    (a : Fin (n + 1) → ℕ) (x : Classes P) : c.eval χ (∏ j, X j ^ a j) x =
      c.eval (χ ∘ Fin.succ) (∏ j, X j ^ a j.succ) ((c.mul (χ 0) ^ a 0) x) := by
  have h : (∏ j, X j ^ a j : MvPolynomial (Fin (n + 1)) ℤ_[ℓ]) =
      MvPolynomial.rename Fin.succ (∏ j, X j ^ a j.succ) * X 0 ^ a 0 := by
    simp [Fin.prod_univ_succ, mul_comm]
  rw [h, map_mul, map_pow, Module.End.mul_apply, c.eval_rename, c.eval_X]

theorem comap_mul_pow {Q : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ Q)
    (χ : Character S) (i : ℕ) (x : Classes Q) :
    Classes.comap f ((c.mul χ ^ i) x) = (c.mul χ ^ i) (Classes.comap f x) := by
  rw [mul_pow_eq_product, mul_pow_eq_product, Classes.comap_product]

theorem pull_mul_pow {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {χ : Character S}
    {χ' : Character T} (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      χ'.value A (φ.onGroup A g) = χ.value A g)
    (Y : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (i : ℕ) (x : Classes Y) :
    Classes.pull @hφ Y ((c.mul χ' ^ i) x) = (c.mul χ ^ i) (Classes.pull @hφ Y x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih,
      c.pull_mul @hφ h]

end QuotientStack.ChernClasses

namespace Web.Hom

variable {W W' : Web N} {f : W'.Hom W} {x : W.Edge}

/-- If one index is split off, then the powers of its Chern class are a basis. -/
theorem IsSplit.bijective_sum_pow [IsAlgClosed F] {p : Fin N} (h : f.IsSplit x p)
    (hf : (f.map k).IsSmooth) {r : ℕ} (hr : Fintype.card {q // W.edge x q = W.edge x p} = r)
    (X : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Bijective fun y : Fin r → Classes X ↦
      ∑ i : Fin r, (c.mul h.character ^ (i : ℕ)) (Classes.pull @hf X (y i)) := by
  subst hr
  have := bijective_of_forall_isExtBasis @hf
    (z := fun (i : Fin (Fintype.card {q // W.edge x q = W.edge x p})) _ _ hb ↦
      c.pow h.character i hb) (X := X) fun b n ↦
        h.isSplitting.isExtBasis c (W.surjective_value_blockBundle k x _) @hf
          ((W.blockBundle k x _).isExtBasis_projection c b n X)
  simpa only [c.mul_pow_eq_product] using this

/-- A map of webs splits the indices in a set off their strand on the edge `x`, if the webs have the
same vertices and the same edges, and the same partitions otherwise. -/
structure SplitsOff (f : W'.Hom W) (x : W.Edge) (D : Set (Fin N)) : Prop where
  bijective_vertex : Function.Bijective f.vertex
  bijective_edge : Function.Bijective f.edge
  vertex_eq (a : W.Vertex) (i j : Fin N) :
    W.vertex a i = W.vertex a j → W'.vertex (f.vertex a) i = W'.vertex (f.vertex a) j
  edge_eq {y : W.Edge} (hy : y ≠ x) (i j : Fin N) :
    W.edge y i = W.edge y j → W'.edge (f.edge y) i = W'.edge (f.edge y) j
  edge_eq_iff (i j : Fin N) : W'.edge (f.edge x) i = W'.edge (f.edge x) j ↔
    i = j ∨ i ∉ D ∧ j ∉ D ∧ W.edge x i = W.edge x j

namespace SplitsOff

variable {D : Set (Fin N)} (h : f.SplitsOff x D)

include h

omit [Fintype k] in
theorem isSmooth : (f.map k).IsSmooth :=
  f.isSmooth_map k h.bijective_vertex.1 h.vertex_eq

theorem eq_of_edge_eq {i j : Fin N} (hj : j ∈ D)
    (hij : W'.edge (f.edge x) i = W'.edge (f.edge x) j) : i = j :=
  ((h.edge_eq_iff i j).1 hij).resolve_right fun h' ↦ h'.2.1 hj

/-- The character of an index that is split off. -/
def character (k : Type) [CommRing k] {i : Fin N} (hi : i ∈ D) : Character (W'.stack k) :=
  W'.strandCharacter k (f.edge x) i fun _ ↦ h.eq_of_edge_eq hi

/-- The map to the web in which one of the indices is split off. -/
def toSplitOff {i : Fin N} (hi : i ∈ D) : W'.Hom (W.splitOff x i) where
  vertex := f.vertex
  edge := f.edge
  left_vertex := f.left_vertex
  right_vertex := f.right_vertex
  vertex_eq := f.vertex_eq
  edge_eq y p q hpq := by
    obtain rfl | hy := eq_or_ne x y
    · refine (W.splitEdge_self_eq_iff x i).2 (((h.edge_eq_iff p q).1 hpq).imp_right ?_)
      exact fun h' ↦ ⟨fun h ↦ h'.1 (h ▸ hi), fun h ↦ h'.2.1 (h ▸ hi), h'.2.2⟩
    · exact congr($(W.splitEdge_of_ne x i hy.symm) p).trans
        ((f.edge_eq y p q hpq).trans congr($(W.splitEdge_of_ne x i hy.symm) q).symm)

/-- The other indices are split off afterwards. -/
theorem splitsOff_toSplitOff {i : Fin N} (hi : i ∈ D) {D' : Set (Fin N)} (hD : D = insert i D') :
    (h.toSplitOff hi).SplitsOff x D' where
  bijective_vertex := h.bijective_vertex
  bijective_edge := h.bijective_edge
  vertex_eq := h.vertex_eq
  edge_eq hy p q hpq := h.edge_eq hy p q
    (congr($(W.splitEdge_of_ne x i hy) p).symm.trans
      (hpq.trans congr($(W.splitEdge_of_ne x i hy) q)))
  edge_eq_iff p q := by
    refine (h.edge_eq_iff p q).trans ?_
    have := W.splitEdge_self_eq_iff x i (i := p) (j := q)
    subst hD
    change _ ↔ p = q ∨ p ∉ D' ∧ q ∉ D' ∧ W.splitEdge x i x p = W.splitEdge x i x q
    rw [this]
    simp only [Set.mem_insert_iff, not_or]
    tauto

end SplitsOff

/-- **The flags in a strand.** If some indices are split off, then the monomials in their Chern
classes, with exponents below the colour of what is left of the strand, are a basis. -/
theorem SplitsOff.bijective_sum_eval [IsAlgClosed F] {n : ℕ} {e : Fin n → Fin N}
    (he : Function.Injective e) (h : f.SplitsOff x (Set.range e)) (hf : (f.map k).IsSmooth)
    (hx : ∀ i j, W.edge x (e i) = W.edge x (e j)) {r : Fin n → ℕ}
    (hr : ∀ j, Fintype.card {q // W.edge x q = W.edge x (e j)} = r j + j)
    (Y : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Bijective fun y : (∀ j, Fin (r j)) → Classes Y ↦
      ∑ a, c.eval (fun j ↦ h.character k (Set.mem_range_self j)) (∏ j, X j ^ (a j : ℕ))
        (Classes.pull @hf Y (y a)) := by
  induction n generalizing W with
  | zero =>
    have hE := (f.isEquivalence_map_of_bijective k h.bijective_vertex h.bijective_edge h.vertex_eq
      fun y i j hij ↦ by
        obtain rfl | hy := eq_or_ne y x
        · exact (h.edge_eq_iff i j).2 (.inr ⟨by simp, by simp, hij⟩)
        · exact h.edge_eq hy i j hij).isAffineBundle
    refine (congrArg Function.Bijective (funext fun y ↦ ?_)).mpr
      ((Classes.bijective_pull hE Y).comp (Equiv.funUnique (∀ j, Fin (r j)) (Classes Y)).bijective)
    rw [Fintype.sum_unique, Fin.prod_univ_zero, map_one]
    rfl
  | succ n ih =>
    have h0 : e 0 ∈ Set.range e := Set.mem_range_self 0
    have h₀ := W.isSplit_fromSplitOff x (e 0)
    have hf₀ : ((W.fromSplitOff x (e 0)).map k).IsSmooth := h₀.isSmooth
    have hg := h.splitsOff_toSplitOff h0 (D' := Set.range (e ∘ Fin.succ))
      (by rw [Fin.range_fin_succ, Fin.tail_def]; rfl)
    have hgs : ((h.toSplitOff h0).map k).IsSmooth := hg.isSmooth
    have h₁ := h₀.bijective_sum_pow c @hf₀ (r := r 0) (hr 0) Y
    have hne (j : Fin n) : e j.succ ≠ e 0 := fun hj ↦ Fin.succ_ne_zero j (he hj)
    have hedge (q : Fin N) (j : Fin n) :
        W.splitEdge x (e 0) x q = W.splitEdge x (e 0) x (e j.succ) ↔
          q ≠ e 0 ∧ W.edge x q = W.edge x (e j.succ) := by
      refine (W.splitEdge_self_eq_iff x (e 0)).trans ⟨?_, fun h ↦ .inr ⟨h.1, hne j, h.2⟩⟩
      rintro (rfl | h)
      exacts [⟨hne j, rfl⟩, ⟨h.1, h.2.2⟩]
    have h₂ := ih (he.comp (Fin.succ_injective n)) hg @hgs
      (fun i j ↦ (hedge _ j).2 ⟨hne i, hx _ _⟩) (r := fun j ↦ r j.succ) (fun j ↦ by
        have h₃ : (Finset.univ.filter fun q ↦ W.edge x q = W.edge x (e j.succ)).erase (e 0) =
            Finset.univ.filter fun q ↦
              W.splitEdge x (e 0) x q = W.splitEdge x (e 0) x (e j.succ) := by
          ext q
          simp [hedge]
        have h₄ := congrArg Finset.card h₃
        have h₅ : e 0 ∈ Finset.univ.filter fun q ↦ W.edge x q = W.edge x (e j.succ) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hx _ _⟩
        rw [Finset.card_erase_of_mem h₅, ← Fintype.card_subtype, hr, Fin.val_succ] at h₄
        exact (Fintype.card_subtype _).trans h₄.symm)
      ((inverseImage hf₀ ℤ_[ℓ]).obj Y)
    have h₃ := bijective_sum_prod (fun (i : Fin (r 0)) m ↦ c.pull_mul_pow @hgs
      (χ := h.character k h0) (χ' := h₀.character) (fun _ _ _ _ ↦ rfl) _ i m) h₁ h₂
    obtain ⟨α, hα⟩ := Classes.exists_pull_pull @hgs @hf₀ @hf rfl Y
    let E := Fin.consEquiv fun j ↦ Fin (r j)
    refine (Function.Bijective.of_comp_iff' (Classes.bijective_comap α.hom) _).1
      ((Function.Bijective.of_comp_iff _ (E.arrowCongr (.refl (Classes Y))).bijective).1
        ((congrArg Function.Bijective (funext fun y ↦ ?_)).mpr h₃))
    dsimp only [Function.comp_apply]
    rw [map_sum, ← E.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (congrArg (Classes.comap α.hom) ((c.eval_prod_succ _ _ _).trans (congrArg _ (congrArg _
      (congrArg _ (congrArg y (E.symm_apply_apply i))))))).trans ?_
    rw [hα, c.comap_eval, c.comap_mul_pow]
    rfl

end Web.Hom

end WebsterWilliamson
