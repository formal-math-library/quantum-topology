/-
The graph algebra of an edge in that of a path of two edges.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.HandleLift
import Canon.Lemmas.FurtherTheory.FockRosly.PathEntries
import Canon.Lemmas.FurtherTheory.FockRosly.TensorPower
import Canon.Lemmas.FockRosly.GraphMod

/-!
# The subdivision of an edge

Let an edge `f` leave the vertex at which an edge `e` arrives, before `e` in the order of this
vertex, and let the path of the two edges run through three different vertices. Then the entries of
the product of the holonomies of `f` and `e` satisfy the relations of the holonomy of one edge
between two vertices, and no others.

## Main definitions

* `FurtherTheory.FockRosly.coendCounit`: the evaluation of the entries at the identity.

## Main results

* `FurtherTheory.FockRosly.exists_algHom_path`: the graph algebra of one edge maps to that of the
  path, with an injective map of completions.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FockRoslyModel

noncomputable section

namespace FurtherTheory.FockRosly

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H}

/-- On an edge between two vertices only the target legs cross. -/
theorem crossingList_self_of_ne {e : H} (h : Γ.vert (Γ.flip e) ≠ Γ.vert e) :
    Γ.crossingList e e = [(true, true)] := by
  have n (x : H) : ¬Γ.Before x x := fun i => before_asymm Γ i i
  have h₁ : ¬Γ.Before e (Γ.flip e) := fun i => h i.1.symm
  have h₂ : ¬Γ.Before (Γ.flip e) e := fun i => h i.1
  simp [crossingList, edgeEnd, h₁, h₂, n, Γ.flip_ne e]

/-- On a path through three vertices, where the second edge leaves before the first one arrives, the
source leg of the second edge crosses the target leg of the first. -/
theorem crossingList_path {e f : H} (h : Γ.Before f (Γ.flip e)) (he : Γ.vert e ≠ Γ.vert f)
    (hf : Γ.vert (Γ.flip f) ≠ Γ.vert f) (hef : Γ.vert (Γ.flip f) ≠ Γ.vert e) :
    Γ.crossingList e f = [(true, false)] ∧ Γ.crossingList f e = [] := by
  have hv : Γ.vert (Γ.flip e) = Γ.vert f := h.1.symm
  have n {a b : H} (i : Γ.vert a ≠ Γ.vert b) : ¬Γ.Before a b := fun j => i j.1
  have h₁ : ¬Γ.Before (Γ.flip e) f := before_asymm Γ h
  have h₂ : ¬Γ.Before e (Γ.flip e) := n fun i => he (i.trans hv)
  have h₃ : ¬Γ.Before f (Γ.flip f) := n hf.symm
  have h₄ : ¬Γ.Before f e := n he.symm
  have h₅ : ¬Γ.Before (Γ.flip f) e := n hef
  have h₆ : ¬Γ.Before (Γ.flip f) (Γ.flip e) := n fun i => hf (i.trans hv)
  have h₇ : ¬Γ.Before e f := n he
  have h₈ : ¬Γ.Before e (Γ.flip f) := n hef.symm
  have h₉ : ¬Γ.Before (Γ.flip e) (Γ.flip f) := n fun i => hf (i.symm.trans hv)
  have e₁ : Γ.flip f ≠ e := fun i => hef (congrArg Γ.vert i)
  have e₂ : Γ.flip f ≠ Γ.flip e := fun i => hf ((congrArg Γ.vert i).trans hv)
  have e₃ : Γ.flip e ≠ f := (before_ne Γ h).symm
  constructor <;> simp [crossingList, edgeEnd, h, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, e₁, e₂, e₃,
    e₂.symm]

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The evaluation of the entries at the identity. -/
def coendCounit : EntryCoend Λ B α →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ :=
  EntryCoend.desc fun W => contractLeft ℂ⟦X⟧ W.M

theorem coendCounit_incl {W : HadicWeightRep Λ B α} (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    coendCounit (EntryCoend.incl W (φ ⊗ₜ v)) = φ v :=
  EntryCoend.desc_incl (Φ := fun W : HadicWeightRep Λ B α => contractLeft ℂ⟦X⟧ W.M)
    (fun _ _ _ _ _ => rfl) _

variable [BraidedCategory (HadicWeightRep Λ B α)] {S : Set H} {e f : S}

theorem hasSegmentProduct_gaEntry (h : Γ.vert (Γ.flip e.1) ≠ Γ.vert e.1) :
    HasSegmentProduct (gaEntry (Λ := Λ) (B := B) (α := α) Γ S e) := by
  intro W W' φ v ψ w
  have k := gaMul_self Γ S e W W' φ v ψ w
  simp only [reorder, crossingList_self_of_ne h, List.map_singleton, List.reverse_singleton,
    List.prod_singleton] at k
  exact (mul'_map_eq (gaMul_tmul Γ S e e W W') _).trans k

theorem hasPathExchange_gaEntry (h : Γ.Before f.1 (Γ.flip e.1)) (he : Γ.vert e.1 ≠ Γ.vert f.1)
    (hf : Γ.vert (Γ.flip f.1) ≠ Γ.vert f.1) (hef : Γ.vert (Γ.flip f.1) ≠ Γ.vert e.1) :
    HasPathExchange (gaEntry (Λ := Λ) (B := B) (α := α) Γ S e) (gaEntry Γ S f) := by
  intro W W' z z'
  have hl := crossingList_path h he hf hef
  have k := gaMul_exchange Γ S (fun i => he (congrArg (fun x : S => Γ.vert x.1) i)) W W' z z'
  simp only [reorder, hl.1, hl.2, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    List.map_nil, List.reverse_nil, List.prod_nil, Module.End.one_apply] at k
  exact (mul'_map_eq (gaMul_tmul Γ S e f W W') _).trans (k.trans (gaMul_tmul Γ S f e W' W z' z))

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- The edges may be numbered from two given ones. -/
theorem exists_numbering (hef : e ≠ f) :
    ∃ (n : ℕ) (σ : Fin (n + 2) ≃ S), σ 0 = f ∧ σ 1 = e := by
  let _ := Fintype.ofFinite S
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Fintype.one_lt_card_iff.2 ⟨e, f, hef⟩)
  let σ₀ := (Fintype.equivFinOfCardEq hn).symm
  let σ₁ := (Equiv.swap 0 (σ₀.symm f)).trans σ₀
  have h₁ : σ₁ 0 = f := by simp [σ₁]
  have h₂ : σ₁.symm e ≠ 0 := fun i => hef ((σ₁.symm_apply_eq.1 i).trans h₁)
  refine ⟨n, (Equiv.swap 1 (σ₁.symm e)).trans σ₁, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by simp) h₂.symm, h₁]
  · simp

section Embedding

variable (hS : Γ.IsOrientation S)
  (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
include hS hβ

/-- The entries of the product of the matrices of two edges embed in the graph algebra, also modulo
the powers of the variable. -/
theorem exists_smul_of_desc_pathEntry (hef : e ≠ f) (n : ℕ) {x : EntryCoend Λ B α}
    {y : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S}
    (h : EntryCoend.desc (pathEntry (gaEntry Γ S e) (gaEntry Γ S f)) x = (X ^ n : ℂ⟦X⟧) • y) :
    ∃ z, x = (X ^ n : ℂ⟦X⟧) • z := by
  classical
  obtain ⟨N, σ, rfl, rfl⟩ := exists_numbering hef
  obtain ⟨Ψ, hΨ⟩ := exists_linearEquiv_coend (Λ := Λ) (B := B) (α := α) Γ hS hβ σ
  obtain ⟨J, a, -⟩ := exists_basis_incl (Λ := Λ) (B := B) (α := α)
  let t (x y : EntryCoend Λ B α) : Fin (N + 2) → EntryCoend Λ B α :=
    Fin.cons x (Fin.cons y fun _ => coendOne)
  have ht (x y : EntryCoend Λ B α) : coendEntry Γ S (σ 0) x * coendEntry Γ S (σ 1) y =
      Ψ (⨂ₜ[ℂ⟦X⟧] i, t x y i) := by
    rw [hΨ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have h : (List.ofFn fun i : Fin N => coendEntry (Λ := Λ) (B := B) (α := α) Γ S
        (σ i.succ.succ) (t x y i.succ.succ)).prod = 1 := by
      refine List.prod_eq_one fun z hz => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
      exact coendEntry_one Γ S _
    rw [h, mul_one]
    rfl
  -- the evaluation of the first factor at the identity recovers the second
  let θ (j : J) : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ :=
    PiTensorProduct.dualDistrib (⨂ₜ[ℂ⟦X⟧] i, (Fin.cons coendCounit (Fin.cons (a.coord j)
      fun _ => coendCounit) : Fin (N + 2) → Module.Dual ℂ⟦X⟧ (EntryCoend Λ B α)) i) ∘ₗ
        Ψ.symm.toLinearMap
  have hθ (j : J) (x y : EntryCoend Λ B α) :
      θ j (coendEntry Γ S (σ 0) x * coendEntry Γ S (σ 1) y) = coendCounit x * a.coord j y := by
    rw [ht, LinearMap.comp_apply, LinearEquiv.coe_coe, Ψ.symm_apply_apply,
      PiTensorProduct.dualDistrib_apply, Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact congrArg (coendCounit x * ·) ((congrArg (a.coord j y * ·)
      (Finset.prod_eq_one fun _ _ => coendCounit_incl _ _)).trans (mul_one _))
  have hj (j : J) : θ j ∘ₗ EntryCoend.desc
      (pathEntry (gaEntry (Λ := Λ) (B := B) (α := α) Γ S (σ 1)) (gaEntry Γ S (σ 0))) =
        a.coord j := by
    refine EntryCoend.hom_ext fun W φ v => ?_
    let b := Module.Free.chooseBasis ℂ⟦X⟧ W.M
    rw [LinearMap.comp_apply, EntryCoend.desc_incl (isEntryNatural_pathEntry
      (fun _ _ => gaEntry_natural Γ S _) (fun _ _ => gaEntry_natural Γ S _))]
    have hk (k : Module.Free.ChooseBasisIndex ℂ⟦X⟧ W.M) :
        θ j (gaEntry Γ S (σ 0) W (φ ⊗ₜ b k) * gaEntry Γ S (σ 1) W (b.coord k ⊗ₜ v)) =
          a.coord j (EntryCoend.incl W ((φ (b k) • b.coord k) ⊗ₜ v)) := by
      refine (congrArg (θ j) (congrArg₂ (· * ·) (coendEntry_incl Γ S (σ 0) (φ ⊗ₜ b k)).symm
        (coendEntry_incl Γ S (σ 1) (b.coord k ⊗ₜ v)).symm)).trans ((hθ j _ _).trans ?_)
      rw [coendCounit_incl, ← smul_tmul', map_smul, map_smul, smul_eq_mul]
    refine (congrArg (θ j) (pathEntry_tmul b φ v)).trans ((map_sum (θ j) _ _).trans
      ((Finset.sum_congr rfl fun k _ => hk k).trans ?_))
    rw [← map_sum, ← map_sum, ← sum_tmul, b.sum_dual_apply_smul_coord]
  have hx (j : J) : a.repr x j = X ^ n * θ j y :=
    (LinearMap.congr_fun (hj j) x).symm.trans ((congrArg (θ j) h).trans (map_smul (θ j) _ _))
  refine ⟨a.repr.symm (Finsupp.onFinset (a.repr x).support (fun j => θ j y) fun j i => ?_), ?_⟩
  · rw [Finsupp.mem_support_iff, hx]
    exact mul_ne_zero (pow_ne_zero n X_ne_zero) i
  · rw [← map_smul, LinearEquiv.eq_symm_apply]
    exact Finsupp.ext hx

/-- The graph algebra of a graph with one edge consists of entries. -/
theorem coendEntry_surjective (h : ∀ a b : S, a = b) (c : S) :
    Function.Surjective (coendEntry (Λ := Λ) (B := B) (α := α) Γ S c) := by
  let σ : Fin 1 ≃ S := ⟨fun _ => c, fun _ => 0, fun _ => Subsingleton.elim _ _, h c⟩
  obtain ⟨Ψ, hΨ⟩ := exists_linearEquiv_coend (Λ := Λ) (B := B) (α := α) Γ hS hβ σ
  refine fun x => ?_
  obtain ⟨t, rfl⟩ := Ψ.surjective x
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r u => exact ⟨r • u 0, by rw [map_smul, map_smul, hΨ]; simp [σ]⟩
  | add t t' h h' =>
    obtain ⟨u, hu⟩ := h
    obtain ⟨u', hu'⟩ := h'
    exact ⟨u + u', by rw [map_add, map_add, hu, hu']⟩

/-- **The subdivision of an edge**: let the edge `f` leave the vertex at which `e` arrives, before
`e` in the order of this vertex, and let the path of the two edges run through three vertices. The
entries of the product of the two holonomies generate a copy of the graph algebra of one edge
between two vertices. -/
theorem exists_algHom_path (h : Γ.Before f.1 (Γ.flip e.1)) (he : Γ.vert e.1 ≠ Γ.vert f.1)
    (hf : Γ.vert (Γ.flip f.1) ≠ Γ.vert f.1) (hef : Γ.vert (Γ.flip f.1) ≠ Γ.vert e.1)
    {V' H' : Type} [Finite V'] [Finite H'] {Γ' : CiliatedGraph V' H'} {S' : Set H'}
    (hS' : Γ'.IsOrientation S') (h' : ∀ a b : S', a = b) (c : S')
    (hc : Γ'.vert (Γ'.flip c.1) ≠ Γ'.vert c.1) :
    ∃ Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ' S' →ₐ[ℂ⟦X⟧]
        RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S,
      Function.Injective (Hadic.completionMap ℂ Φ) ∧
        ∀ (W : HadicWeightRep Λ B α) (z : EntrySpace W),
          Φ (gaEntry Γ' S' c W z) = pathEntry (gaEntry Γ S e) (gaEntry Γ S f) W z := by
  have hv : Γ.vert (Γ.flip e.1) ≠ Γ.vert e.1 := fun i => he (i.symm.trans h.1.symm)
  have hp := hasSegmentProduct_pathEntry
    (hasPathExchange_gaEntry (Λ := Λ) (B := B) (α := α) h he hf hef) (hasSegmentProduct_gaEntry hv)
      (hasSegmentProduct_gaEntry hf)
  have hn := isEntryNatural_pathEntry (fun _ _ => gaEntry_natural (Λ := Λ) (B := B) (α := α) Γ S e)
    (fun _ _ => gaEntry_natural Γ S f)
  let m : S' → ∀ W : HadicWeightRep Λ B α, EntrySpace W →ₗ[ℂ⟦X⟧]
    RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
      fun _ => pathEntry (gaEntry Γ S e) (gaEntry Γ S f)
  have hrel : ∀ ⦃x y⦄, GraphRel (Λ := Λ) (B := B) (α := α) Γ' S' x y →
      freeLift m x = freeLift m y := by
    rintro _ _ (⟨a, W, W', g, φ, v, rfl, rfl⟩ | ⟨a, φ, v, rfl, rfl⟩ |
      ⟨a, W, W', φ, v, ψ, w, rfl, rfl⟩ | ⟨a, b, hab, -⟩)
    · rw [freeLift_freeEntry, freeLift_freeEntry]
      exact hn W W' g φ v
    · rw [freeLift_freeEntry, AlgHom.commutes]
      exact pathEntry_trivial (gaEntry_trivial Γ S e) (gaEntry_trivial Γ S f) φ v
    · obtain rfl := h' a c
      have k := hp W W' φ v ψ w
      rw [freeLift_freeProduct, freeLift_freeEntry]
      simp only [reorder, crossingList_self_of_ne hc, List.map_singleton, List.reverse_singleton,
        List.prod_singleton]
      exact k
    · exact absurd (h' a b) hab
  let Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ' S' →ₐ[ℂ⟦X⟧]
    RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S := RingQuot.liftAlgHom ℂ⟦X⟧ ⟨freeLift m, hrel⟩
  have hΦ (W : HadicWeightRep Λ B α) (z : EntrySpace W) :
      Φ (gaEntry Γ' S' c W z) = pathEntry (gaEntry Γ S e) (gaEntry Γ S f) W z :=
    (RingQuot.liftAlgHom_mkAlgHom_apply ℂ⟦X⟧ _ _ _).trans (freeLift_freeEntry m c z)
  have hT : Φ.toLinearMap ∘ₗ coendEntry Γ' S' c =
      EntryCoend.desc (pathEntry (gaEntry Γ S e) (gaEntry Γ S f)) :=
    EntryCoend.hom_ext fun W φ v => (congrArg Φ (coendEntry_incl Γ' S' c (φ ⊗ₜ v))).trans
      ((hΦ W _).trans (EntryCoend.desc_incl hn _).symm)
  refine ⟨Φ, (injective_iff_map_eq_zero _).2 fun x hx => Hadic.completion_ext ℂ _ fun n => ?_, hΦ⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.1 n)
  obtain ⟨u, rfl⟩ := coendEntry_surjective hS' hβ h' c s
  have k : Φ (coendEntry Γ' S' c u) ∈ Hadic.powIdeal ℂ _ n := Ideal.Quotient.eq_zero_iff_mem.1
    ((Hadic.completionMap_apply_mk ℂ Φ x n _ hs.symm).symm.trans (congrArg (fun y => y.1 n) hx))
  obtain ⟨y, hy⟩ := (Hadic.mem_powIdeal ℂ _).1 k
  obtain ⟨z, rfl⟩ := exists_smul_of_desc_pathEntry hS hβ
    (fun i => he (congrArg (fun x : S => Γ.vert x.1) i)) n
      ((LinearMap.congr_fun hT u).symm.trans hy.symm)
  exact hs.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2
    ((Hadic.mem_powIdeal ℂ _).2 ⟨coendEntry Γ' S' c z, (map_smul _ _ _).symm⟩))

end Embedding

end FurtherTheory.FockRosly
