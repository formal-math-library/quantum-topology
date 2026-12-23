import Canon.Lemmas.InfinityCat.Filtered.Eventual
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Lifting problems over simplices from lifting problems over vertices

For a left fibration `q : X ⟶ B ⊗ K`, a lifting problem on `(N, A) ⊗ (Δ[p], ∂Δ[p])` lying over a
simplex of `B` is solvable once the problems over vertices of `B` are. The induction on `p` first
extends from the horn `Λ[p, 0]`; the discrepancy on the face opposite to the vertex `0` is a
problem one dimension lower for `(N, A) ⊗ (Δ[1], ∂Δ[1])`.

So the problems on all finite pairs are solvable when those over vertices of `B` are.

## Main results

* `SSet.Eventual.FibrewiseSolvable`: problems over vertices of `B` are solvable.
* `SSet.Eventual.FibrewiseSolvable.solvable`: then all problems on finite pairs are.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet.Eventual

variable {K B X : SSet.{u}}

/-- The lifting problems on finite pairs lying over vertices of `B` are solvable. -/
def FibrewiseSolvable (q : X ⟶ B ⊗ K) : Prop :=
  ∀ (b : B _⦋0⦌) (M N : SSet.{u}) [N.Finite] (i : M ⟶ N) [Mono i] (k : K _⦋0⦌) (u : M ⟶ X),
    u ≫ q = lift (const b) (const k) → Solvable q i (const b) k u

namespace Prism

variable {p : ℕ} {m : SimplexCategoryᵒᵖ}

/-- The simplex `s` is constant at the vertex `ε`. -/
def IsConstAt {n : ℕ} (s : (Δ[n] : SSet.{u}).obj m) (ε : Fin (n + 1)) : Prop :=
  ∀ i, stdSimplex.asOrderHom s i = ε

/-- Faces opposite to `0` lie in the boundary. -/
lemma δ_zero_mem_boundary (x : (Δ[p] : SSet.{u}).obj m) :
    (stdSimplex.δ (0 : Fin (p + 2))).app m x ∈ (∂Δ[p + 1] : (Δ[p + 1] : SSet.{u}).Subcomplex).obj m :=
  fun h ↦ by
    obtain ⟨i, hi⟩ := h 0
    exact absurd hi (Fin.succ_ne_zero _)

/-- A face opposite to `0` lies in the horn at `0` exactly when it lies in the boundary. -/
lemma δ_zero_mem_horn_iff (x : (Δ[p] : SSet.{u}).obj m) :
    (stdSimplex.δ (0 : Fin (p + 2))).app m x ∈
        (Λ[p + 1, 0] : (Δ[p + 1] : SSet.{u}).Subcomplex).obj m ↔
      x ∈ (∂Δ[p] : (Δ[p] : SSet.{u}).Subcomplex).obj m := by
  rw [mem_horn_iff, ne_eq, Set.eq_univ_iff_forall]
  refine not_congr ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨i, hi⟩ | hj := h j.succ
    · exact ⟨i, Fin.succ_injective _ hi⟩
    · exact absurd hj (Fin.succ_ne_zero _)
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · exact Or.inr rfl
    · obtain ⟨i, hi⟩ := h j
      exact Or.inl ⟨i, congrArg Fin.succ hi⟩

/-- The horn at `0` lies in the boundary. -/
lemma horn_le_boundary :
    (Λ[p + 1, 0] : (Δ[p + 1] : SSet.{u}).Subcomplex) ≤ ∂Δ[p + 1] := by
  intro m s hs h
  rw [mem_horn_iff] at hs
  exact hs (by rw [h.range_eq, Set.univ_union])

/-- A simplex of the boundary outside the horn at `0` is in the face opposite to `0`. -/
lemma exists_δ_zero (s : (Δ[p + 1] : SSet.{u}).obj m)
    (hs : s ∈ (∂Δ[p + 1] : (Δ[p + 1] : SSet.{u}).Subcomplex).obj m)
    (hs' : s ∉ (Λ[p + 1, 0] : (Δ[p + 1] : SSet.{u}).Subcomplex).obj m) :
    ∃ x, (stdSimplex.δ (0 : Fin (p + 2))).app m x = s := by
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | _ d
  rw [mem_horn_iff, ne_eq, not_not, Set.eq_univ_iff_forall] at hs'
  have h0 : ∀ i, stdSimplex.asOrderHom s i ≠ 0 := by
    intro i hi
    refine hs fun j ↦ ?_
    obtain h | h := hs' j
    · exact h
    · exact ⟨i, hi.trans h.symm⟩
  refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ (stdSimplex.asOrderHom s i).pred (h0 i),
      fun i j hij ↦ Fin.pred_le_pred_iff.2 ((stdSimplex.asOrderHom s).monotone hij)⟩), ?_⟩
  apply stdSimplex.objEquiv.injective
  ext i : 3
  exact Fin.succ_pred _ (h0 i)

/-- A simplex of `∂Δ[1]` is constant. -/
lemma mem_boundary_one_iff (s : (Δ[1] : SSet.{u}).obj m) :
    s ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m ↔ IsConstAt s 0 ∨ IsConstAt s 1 := by
  constructor
  · intro hs
    have := boundary_one_const ⟨s, hs⟩
    by_cases h : stdSimplex.asOrderHom s 0 = 0
    · exact Or.inl fun i ↦ (this i).trans h
    · exact Or.inr fun i ↦ (this i).trans (Fin.eq_one_of_ne_zero _ h)
  · rintro (h | h) hs
    · obtain ⟨i, hi⟩ := hs 1
      rw [h] at hi
      exact absurd hi (by decide)
    · obtain ⟨i, hi⟩ := hs 0
      rw [h] at hi
      exact absurd hi (by decide)

/-- Membership in a union of products, on components. -/
lemma mem_union {Y Z : SSet.{u}} {S : Y.Subcomplex} {T : Z.Subcomplex} {y : Y.obj m}
    {z : Z.obj m} :
    ((y, z) : (Y ⊗ Z).obj m) ∈ (S.unionProd T).obj m ↔ z ∈ T.obj m ∨ y ∈ S.obj m :=
  Subcomplex.mem_unionProd_iff S T _

/-- The horn part of a union of products lies in the boundary part. -/
lemma union_horn_le {Y : SSet.{u}} {S : Y.Subcomplex} {z : (Y ⊗ Δ[p + 1]).obj m}
    (h : z ∈ (S.unionProd Λ[p + 1, 0]).obj m) : z ∈ (S.unionProd ∂Δ[p + 1]).obj m :=
  mem_union.2 ((mem_union.1 h).imp_left fun h ↦ horn_le_boundary _ h)

variable (p) {N : SSet.{u}}

/-- The inclusion of `(N ⊗ Δ[1]) ⊗ Δ[p]` in the cylinder of `N ⊗ Δ[p + 1]`, over the face
opposite to `0`. -/
noncomputable def faceMap (N : SSet.{u}) :
    (N ⊗ Δ[1]) ⊗ Δ[p] ⟶ (N ⊗ Δ[p + 1]) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ stdSimplex.δ (0 : Fin (p + 2))))
    (fst _ _ ≫ snd _ _)

/-- The subcomplex from which the cylinder is built: the bottom, the top over the boundary, and
the sides over the horn. -/
def start (A : N.Subcomplex) : ((N ⊗ Δ[p + 1]) ⊗ Δ[1]).Subcomplex where
  obj m := {z | IsConstAt z.2 0 ∨ (IsConstAt z.2 1 ∧ z.1 ∈ (A.unionProd ∂Δ[p + 1]).obj m) ∨
    z.1 ∈ (A.unionProd Λ[p + 1, 0]).obj m}
  map {m n} f := by
    rintro z (h | ⟨h, h'⟩ | h')
    · exact Or.inl fun i ↦ h _
    · exact Or.inr (Or.inl ⟨fun i ↦ h _, Subfunctor.map _ f h'⟩)
    · exact Or.inr (Or.inr (Subfunctor.map _ f h'))

variable {p}

/-- The preimage of `start` in the face is the pair one dimension lower. -/
lemma preimage_start (A : N.Subcomplex) :
    (start p A).preimage (faceMap p N) = (A.unionProd ∂Δ[1]).unionProd ∂Δ[p] := by
  ext m ⟨⟨n, s⟩, x⟩
  have hd := δ_zero_mem_boundary (p := p) (m := m) x
  refine Iff.trans (b := IsConstAt s 0 ∨ (IsConstAt s 1 ∧
      ((n, (stdSimplex.δ (0 : Fin (p + 2))).app m x) : (N ⊗ Δ[p + 1]).obj m) ∈
        (A.unionProd ∂Δ[p + 1]).obj m) ∨
      ((n, (stdSimplex.δ (0 : Fin (p + 2))).app m x) : (N ⊗ Δ[p + 1]).obj m) ∈
        (A.unionProd Λ[p + 1, 0]).obj m) Iff.rfl ?_
  refine ((or_congr Iff.rfl (or_congr (and_congr Iff.rfl mem_union) mem_union)).trans ?_).trans
    (mem_union.trans (or_congr Iff.rfl mem_union)).symm
  rw [δ_zero_mem_horn_iff, mem_boundary_one_iff]
  tauto

/-- The face is injective. -/
lemma faceMap_injective (y y' : ((N ⊗ Δ[1]) ⊗ Δ[p]).obj m)
    (h : (faceMap p N).app m y = (faceMap p N).app m y') : y = y' := by
  obtain ⟨⟨n, s⟩, x⟩ := y
  obtain ⟨⟨n', s'⟩, x'⟩ := y'
  have hn : n = n' := congrArg (fun z ↦ z.1.1) h
  have hs : s = s' := congrArg (fun z ↦ z.2) h
  have hx : (stdSimplex.δ (0 : Fin (p + 2))).app m x =
      (stdSimplex.δ (0 : Fin (p + 2))).app m x' := congrArg (fun z ↦ z.1.2) h
  have := injective_of_mono ((stdSimplex.δ.{u} (0 : Fin (p + 2))).app m) hx
  rw [hn, hs, this]

/-- After attaching the face, the subcomplex consists of the bottom and the sides over the
boundary. -/
lemma mem_start_sup_range_iff (A : N.Subcomplex) (z : ((N ⊗ Δ[p + 1]) ⊗ Δ[1]).obj m) :
    z ∈ (start p A ⊔ Subcomplex.range (faceMap p N)).obj m ↔
      IsConstAt z.2 0 ∨ z.1 ∈ (A.unionProd ∂Δ[p + 1]).obj m := by
  obtain ⟨⟨n, y⟩, s⟩ := z
  constructor
  · rintro ((h | ⟨-, h⟩ | h) | ⟨⟨⟨n', s'⟩, x⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (union_horn_le h)
    · refine Or.inr (mem_union.2 (Or.inl ?_))
      have hx : (stdSimplex.δ (0 : Fin (p + 2))).app m x = y := congrArg (fun z ↦ z.1.2) h
      exact hx ▸ δ_zero_mem_boundary x
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    obtain h | h := mem_union.1 h
    · by_cases h' : y ∈ (Λ[p + 1, 0] : (Δ[p + 1] : SSet.{u}).Subcomplex).obj m
      · exact Or.inl (Or.inr (Or.inr (mem_union.2 (Or.inl h'))))
      · obtain ⟨x, rfl⟩ := exists_δ_zero y h h'
        exact Or.inr ⟨((n, s), x), rfl⟩
    · exact Or.inl (Or.inr (Or.inr (mem_union.2 (Or.inr h))))

/-- The map on `start` given by `w` at the bottom and by `u` elsewhere. -/
theorem exists_startMap {A : N.Subcomplex} (w : N ⊗ Δ[p + 1] ⟶ X)
    (u : (A.unionProd ∂Δ[p + 1] : SSet.{u}) ⟶ X)
    (h : ∀ m z (hz : z ∈ (A.unionProd Λ[p + 1, 0]).obj m)
      (hz' : z ∈ (A.unionProd ∂Δ[p + 1]).obj m), w.app m z = u.app m ⟨z, hz'⟩) :
    ∃ f : (start p A : SSet.{u}) ⟶ X,
      (∀ m z hz, IsConstAt z.2 0 → f.app m ⟨z, hz⟩ = w.app m z.1) ∧
      ∀ m z hz hz', ¬ IsConstAt z.2 0 → f.app m ⟨z, hz⟩ = u.app m ⟨z.1, hz'⟩ := by
  classical
  have hle : ∀ m (z : ((N ⊗ Δ[p + 1]) ⊗ Δ[1]).obj m), z ∈ (start p A).obj m →
      ¬ IsConstAt z.2 0 → z.1 ∈ (A.unionProd ∂Δ[p + 1]).obj m := by
    rintro m z (hz | ⟨-, hz⟩ | hz) h'
    · exact absurd hz h'
    · exact hz
    · exact union_horn_le hz
  refine ⟨{ app m := ↾fun z ↦ if hz : IsConstAt z.1.2 0 then w.app m z.1.1
      else u.app m ⟨z.1.1, hle m z.1 z.2 hz⟩, naturality := ?_ },
    fun m z hz hc ↦ dif_pos hc, fun m z hz hz' hc ↦ dif_neg hc⟩
  intro m n f
  ext ⟨z, hz⟩
  change dite (IsConstAt (((N ⊗ Δ[p + 1]) ⊗ Δ[1]).map f z).2 0) _ _ =
    X.map f (dite (IsConstAt z.2 0) _ _)
  by_cases hc : IsConstAt z.2 0
  · refine (dif_pos (fun i ↦ hc _)).trans (Eq.trans ?_ (congrArg (X.map f) (dif_pos hc).symm))
    exact NatTrans.naturality_apply w f z.1
  · refine Eq.trans ?_ (congrArg (X.map f) (dif_neg hc).symm)
    by_cases hc' : IsConstAt (((N ⊗ Δ[p + 1]) ⊗ Δ[1]).map f z).2 0
    · refine (dif_pos hc').trans ?_
      obtain hz | ⟨h1, -⟩ | hz := hz
      · exact absurd hz hc
      · exact absurd (((h1 _).symm.trans (hc' 0))) (by decide)
      · exact (NatTrans.naturality_apply w f z.1).trans (congrArg _ (h m z.1 hz _))
    · refine (dif_neg hc').trans ?_
      exact NatTrans.naturality_apply u f ⟨z.1, _⟩

end Prism

open Prism

variable {q : X ⟶ B ⊗ K}

/-- Problems on `(N, A) ⊗ (Δ[p], ∂Δ[p])` over a simplex of `B` are solvable. -/
theorem FibrewiseSolvable.solvable_prism (hq : leftFibrations q) (hf : FibrewiseSolvable q) :
    ∀ (p : ℕ) (N : SSet.{u}) [N.Finite] (A : N.Subcomplex) (σ : Δ[p] ⟶ B) (k : K _⦋0⦌)
      (u : (A.unionProd ∂Δ[p] : SSet.{u}) ⟶ X),
      u ≫ q = lift ((A.unionProd ∂Δ[p]).ι ≫ snd _ _ ≫ σ) (const k) →
        Solvable q (A.unionProd ∂Δ[p]).ι (snd N Δ[p] ≫ σ) k u := by
  intro p
  induction p with
  | zero =>
    intro N _ A σ k u hu
    have hσ : σ = const (yonedaEquiv σ) :=
      yonedaEquiv.injective (yonedaEquiv_const _).symm
    rw [hσ, comp_const] at hu ⊢
    rw [comp_const] at hu
    exact hf _ _ _ _ k u hu
  | succ p ih =>
    intro N _ A σ k u hu
    let v : N ⊗ Δ[p + 1] ⟶ B := snd _ _ ≫ σ
    have hAD : ((A : SSet.{u}) ◁ Λ[p + 1, (0 : Fin (p + 2))].ι) ≫ Subcomplex.unionProd.ι₂ A ∂Δ[p + 1] =
        (A.ι ▷ _) ≫ ((N ◁ Subcomplex.homOfLE horn_le_boundary) ≫
          Subcomplex.unionProd.ι₁ A ∂Δ[p + 1]) := by
      rw [← cancel_mono (A.unionProd ∂Δ[p + 1]).ι]
      rfl
    obtain ⟨w, hw, hwA, hwΛ⟩ := hq.exists_lift_unionProd A.ι p (lift v (const k))
      (Subcomplex.unionProd.ι₂ A ∂Δ[p + 1] ≫ u)
      (((N ◁ Subcomplex.homOfLE horn_le_boundary) ≫
        Subcomplex.unionProd.ι₁ A ∂Δ[p + 1]) ≫ u)
      (by rw [Category.assoc, hu, comp_lift, comp_lift, comp_const, comp_const]; rfl)
      (by rw [Category.assoc, hu, comp_lift, comp_lift, comp_const, comp_const]; rfl)
      (by rw [← Category.assoc, ← hAD, Category.assoc])
    have hwu : ∀ m z (hz : z ∈ (A.unionProd Λ[p + 1, 0]).obj m)
        (hz' : z ∈ (A.unionProd ∂Δ[p + 1]).obj m), w.app m z = u.app m ⟨z, hz'⟩ := by
      rintro m ⟨n, y⟩ hz hz'
      obtain hz | hz := mem_union.1 hz
      · exact congrArg (fun φ : N ⊗ (Λ[p + 1, (0 : Fin (p + 2))] : SSet.{u}) ⟶ X ↦
          φ.app m (n, ⟨y, hz⟩)) hwΛ
      · exact congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[p + 1] ⟶ X ↦ φ.app m (⟨n, hz⟩, y)) hwA
    obtain ⟨f, hf₀, hf₁⟩ := exists_startMap w u hwu
    let vW : (N ⊗ Δ[p + 1]) ⊗ Δ[1] ⟶ B := fst _ _ ≫ v
    have hfq : f ≫ q = lift ((start p A).ι ≫ vW) (const k) := by
      refine hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ ↦ ?_
      change q.app m (f.app m ⟨z, hz⟩) = _
      by_cases hc : IsConstAt z.2 0
      · rw [hf₀ m z hz hc]
        exact congrArg (fun φ : N ⊗ Δ[p + 1] ⟶ B ⊗ K ↦ φ.app m z.1) hw
      · have hz' : z.1 ∈ (A.unionProd ∂Δ[p + 1]).obj m := by
          obtain hz | ⟨-, hz⟩ | hz := hz
          · exact absurd hz hc
          · exact hz
          · exact union_horn_le hz
        rw [hf₁ m z hz hz' hc]
        exact congrArg (fun φ : (A.unionProd ∂Δ[p + 1] : SSet.{u}) ⟶ B ⊗ K ↦
          φ.app m ⟨z.1, hz'⟩) hu
    have hface : faceMap p N ≫ vW = snd (N ⊗ Δ[1]) Δ[p] ≫ stdSimplex.δ 0 ≫ σ := rfl
    have hcell : Solvable q ((start p A).preimage (faceMap p N)).ι (faceMap p N ≫ vW) k
        (Subcomplex.fromPreimage' (start p A) (faceMap p N) ≫ f) := by
      have hb : (Subcomplex.fromPreimage' (start p A) (faceMap p N) ≫ f) ≫ q =
          lift (((start p A).preimage (faceMap p N)).ι ≫ faceMap p N ≫ vW) (const k) := by
        rw [Category.assoc, hfq, comp_lift, comp_const]
        rfl
      revert hb
      generalize (Subcomplex.fromPreimage' (start p A) (faceMap p N) ≫ f) = y
      revert y
      rw [preimage_start, hface]
      exact fun y hy ↦ ih (N ⊗ Δ[1]) (A.unionProd ∂Δ[1]) _ k y hy
    let S' := start p A ⊔ Subcomplex.range (faceMap p N)
    have h₁ : Solvable q (Subcomplex.homOfLE (le_sup_left : start p A ≤ S')) (S'.ι ≫ vW) k f :=
      Solvable.of_isPushout hq (Subcomplex.isPushout_preimage_sup_range (start p A) (faceMap p N)
        (fun m y y' _ h ↦ faceMap_injective y y' h)) rfl
        (by rw [hfq]; rfl) hcell
    have h₂ : Solvable q (start p A).ι vW k f := by
      have h := Solvable.comp (j := S'.ι) (w := vW) rfl h₁ fun k' z hz ↦ by
        let t : (A.unionProd ∂Δ[p + 1] : SSet.{u}) ⊗ Δ[1] ⟶ S' :=
          Subcomplex.lift ((A.unionProd ∂Δ[p + 1]).ι ▷ _) (by
            rintro m _ ⟨⟨⟨y, hy⟩, s⟩, rfl⟩
            exact (mem_start_sup_range_iff A _).2 (Or.inr hy))
        let b : N ⊗ Δ[p + 1] ⟶ S' := Subcomplex.lift ι₀ (by
          rintro m _ ⟨y, rfl⟩
          exact (mem_start_sup_range_iff A _).2 (Or.inl fun _ ↦ rfl))
        obtain ⟨L, hL, hLt, hLb⟩ := hq.exists_homotopy_lift (A.unionProd ∂Δ[p + 1]).ι
          (lift vW (const k')) (t ≫ z) (b ≫ z)
          (by rw [Category.assoc, hz, comp_lift, comp_lift, comp_const, comp_const]; rfl)
          (by rw [Category.assoc, hz, comp_lift, comp_lift, comp_const, comp_const]; rfl)
          (by
            rw [← Category.assoc, ← Category.assoc]
            exact congrArg (· ≫ z) ((cancel_mono S'.ι).1 rfl))
        have hz' : S'.ι ≫ L = z := by
          refine hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨y, s⟩, hy⟩ ↦ ?_
          obtain h | h := (mem_start_sup_range_iff A _).1 hy
          · have hs : s = ((const (stdSimplex.obj₀Equiv.symm 0) : N ⊗ Δ[p + 1] ⟶ Δ[1]).app m y) :=
              stdSimplex.objEquiv.injective (by ext i : 3; exact h i)
            subst hs
            exact congrArg (fun φ : N ⊗ Δ[p + 1] ⟶ X ↦ φ.app m y) hLb
          · exact congrArg (fun φ : (A.unionProd ∂Δ[p + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X ↦
              φ.app m (⟨y, h⟩, s)) hLt
        rw [← hz']
        exact .base L hL
      rwa [Subcomplex.homOfLE_ι] at h
    let a : (A.unionProd ∂Δ[p + 1] : SSet.{u}) ⟶ (start p A : SSet.{u}) :=
      Subcomplex.lift ((A.unionProd ∂Δ[p + 1]).ι ≫ ι₁) (by
        rintro m _ ⟨⟨y, hy⟩, rfl⟩
        exact Or.inr (Or.inl ⟨fun _ ↦ rfl, hy⟩))
    have h₃ := h₂.precomp (i' := (A.unionProd ∂Δ[p + 1]).ι) a ι₁ rfl
    have ha : a ≫ f = u := by
      refine hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨y, hy⟩ ↦ ?_
      exact hf₁ m _ _ hy (fun h ↦ absurd (h 0) (show (1 : Fin 2) ≠ 0 by decide))
    rw [ha, show (ι₁ : N ⊗ Δ[p + 1] ⟶ _) ≫ vW = v from ι₁_fst_assoc _ _] at h₃
    exact h₃

/-- If the problems over vertices of `B` are solvable, so are the problems on all finite
pairs. -/
theorem FibrewiseSolvable.solvable (hq : leftFibrations q) (hf : FibrewiseSolvable q)
    {M N : SSet.{u}} [N.Finite] {i : M ⟶ N} [Mono i] {v : N ⟶ B} {k : K _⦋0⦌} {u : M ⟶ X}
    (hu : u ≫ q = lift (i ≫ v) (const k)) : Solvable q i v k u := by
  refine solvable_of_cells hq (fun d σ k y hy ↦ ?_) hu
  let A : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  let a : (∂Δ[d] : SSet.{u}) ⟶ (A.unionProd ∂Δ[d] : SSet.{u}) :=
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ Subcomplex.unionProd.ι₁ A ∂Δ[d]
  let a' : (A.unionProd ∂Δ[d] : SSet.{u}) ⟶ (∂Δ[d] : SSet.{u}) :=
    Subcomplex.lift ((A.unionProd ∂Δ[d]).ι ≫ snd _ _) (by
      rintro m _ ⟨⟨z, hz⟩, rfl⟩
      obtain hz | hz := mem_union.1 hz
      · exact hz
      · exact hz.elim)
  have h := (hf.solvable_prism hq d Δ[0] A σ k (a' ≫ y) (by
    rw [Category.assoc, hy, comp_lift, comp_const]; rfl)).precomp (i' := ∂Δ[d].ι) a
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) rfl
  rw [← Category.assoc a a', show a ≫ a' = 𝟙 _ from (cancel_mono ∂Δ[d].ι).1 rfl,
    Category.id_comp, lift_snd_assoc, Category.id_comp] at h
  exact h

end SSet.Eventual
