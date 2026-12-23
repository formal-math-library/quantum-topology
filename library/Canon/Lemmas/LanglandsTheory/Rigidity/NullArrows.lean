import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.EdgeSubcomplexQuasicategory
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.ArrowFillersInduction
import Canon.Lemmas.Quasicategory.ArrowEval

/-!
# Spheres of null arrows

Let `v` be an object of a quasicategory `C` with additive homotopy category.  In `C × Δ[1]` the
endomorphisms of `(v, 0)`, the null arrows from `(v, 0)` to `(t, 1)` and all arrows over `1` cut
out a quasicategory in which any two arrows from `(v, 0)` to `(t, 1)` are homotopic.  So the
filling lemma for orthogonal objects applies there: spheres of null arrows from `v` to `y` fill
as soon as those of arrows to a loop of `y` do.

## Main results

* `LanglandsTheory.exists_null_filler`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {C K L : SSet.{u}} [Preadditive (hoFunctor.obj C)] {v w : C _⦋0⦌}

/-- An edge is null when its class is zero, if it starts at `v`. -/
def IsNullEdge (v : C _⦋0⦌) (e : C _⦋1⦌) : Prop :=
  ∀ (t : C _⦋0⦌) (p : SSet.Edge v t), p.edge = e →
    @Eq (hoObj v ⟶ hoObj t) (HomotopyCategory.homMk p.toTruncated) 0

/-- An edge into an object to which all maps from `v` agree is null. -/
theorem isNullEdge_of_subsingleton {e : C _⦋1⦌}
    (h : Subsingleton (hoObj v ⟶ hoObj (C.δ 0 e))) : IsNullEdge v e := by
  rintro t p rfl
  rw [p.tgt_eq] at h
  exact Subsingleton.elim _ _

/-- The long edge of a triangle is null if a short edge out of `v` is. -/
theorem isNullEdge_δ_one (σ : C _⦋2⦌) (hv : C.δ 1 (C.δ 2 σ) = v)
    (h : IsNullEdge v (C.δ 2 σ) ∨ C.δ 1 (C.δ 0 σ) = v ∧ IsNullEdge v (C.δ 0 σ)) :
    IsNullEdge v (C.δ 1 σ) := by
  intro t p hp
  have hm : C.δ 1 (C.δ 0 σ) = C.δ 0 (C.δ 2 σ) :=
    (ConcreteCategory.congr_hom (C.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)) σ).symm
  let a : SSet.Edge v (C.δ 0 (C.δ 2 σ)) := SSet.Edge.mk (C.δ 2 σ) hv rfl
  have ht : C.δ 0 (C.δ 0 σ) = t := by
    rw [← p.tgt_eq, hp]
    exact (ConcreteCategory.congr_hom (C.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl) σ).symm
  let b : SSet.Edge (C.δ 0 (C.δ 2 σ)) t := SSet.Edge.mk (C.δ 0 σ) hm ht
  have e : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk p.toTruncated :=
    Truncated.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.mk (e₀₁ := a) (e₁₂ := b) σ rfl rfl hp.symm).toTruncated
  refine e.symm.trans ?_
  obtain h | ⟨hv', h⟩ := h
  · exact (congrArg (fun g : hoObj v ⟶ hoObj _ => g ≫ (HomotopyCategory.homMk b.toTruncated :
      hoObj _ ⟶ hoObj t)) (h _ a rfl)).trans zero_comp
  · have key : ∀ {m : C _⦋0⦌} (_ : m = v) (a : SSet.Edge v m) (b : SSet.Edge m t),
        IsNullEdge v b.edge → @Eq (hoObj v ⟶ hoObj t)
          ((HomotopyCategory.homMk a.toTruncated : hoObj v ⟶ hoObj m) ≫
            (HomotopyCategory.homMk b.toTruncated : hoObj m ⟶ hoObj t)) 0 := by
      intro m hmv a b h
      subst hmv
      exact (congrArg (fun g : hoObj m ⟶ hoObj t =>
        (HomotopyCategory.homMk a.toTruncated : hoObj m ⟶ hoObj m) ≫ g) (h _ b rfl)).trans
          (comp_zero (C := hoFunctor.obj C))
    exact key (hm.symm.trans hv') a b h

/-- The edges that, over `0`, start at `v` and, from `0` to `1`, are null. -/
def nullLevelEdges (v : C _⦋0⦌) : Set ((C ⊗ Δ[1] : SSet.{u}) _⦋1⦌) :=
  {e | stdSimplex.asOrderHom e.2 0 = 1 ∨
    C.δ 1 e.1 = v ∧ (stdSimplex.asOrderHom e.2 1 = 1 → IsNullEdge v e.1)}

/-- The subcategory of `C × Δ[1]` on the null arrows from `(v, 0)`. -/
abbrev nullArrows (v : C _⦋0⦌) : (C ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  InfinityCat.edgeSubcomplex (C ⊗ Δ[1]) (nullLevelEdges v)

/-- A map lands among the null arrows from `v` when its vertices over `0` go to `v` and its edges
from `0` to `1` are null. -/
theorem range_le_nullArrows (f : K ⟶ C ⊗ Δ[1])
    (hv : ∀ k : K _⦋0⦌, stdSimplex.asOrderHom (f.app _ k).2 0 = 0 → (f.app _ k).1 = v)
    (he : ∀ e : K _⦋1⦌, stdSimplex.asOrderHom (f.app _ e).2 0 = 0 →
      stdSimplex.asOrderHom (f.app _ e).2 1 = 1 → IsNullEdge v (f.app _ e).1) :
    Subcomplex.range f ≤ nullArrows v := by
  refine range_le_edgeSubcomplex f _ fun e => ?_
  obtain h | h : stdSimplex.asOrderHom (f.app _ e).2 0 = 1 ∨
      stdSimplex.asOrderHom (f.app _ e).2 0 = 0 :=
    (by decide : ∀ a : Fin 2, a = 1 ∨ a = 0) _
  · exact Or.inl h
  · refine Or.inr ⟨?_, he e h⟩
    have hk := hv (K.δ 1 e)
    rw [δ_naturality_apply] at hk
    exact hk h

/-- A vertex of the null arrows over `0` is `v`. -/
theorem fst_eq_of_mem_nullArrows (x : (nullArrows v : SSet.{u}) _⦋0⦌)
    (h : stdSimplex.asOrderHom x.1.2 0 = 0) : x.1.1 = v := by
  have hm := edge_mem_of_mem_edgeSubcomplex ((nullArrows v : SSet.{u}).σ 0 x).2
  rcases hm with h1 | ⟨h1, -⟩
  · exact absurd (h.symm.trans h1) (by decide : ¬ ((0 : Fin 2) = 1))
  · exact (SSet.δ_comp_σ_succ_apply (S := C) (i := 0) x.1.1).symm.trans h1

/-- An edge of the null arrows from `0` to `1` is null. -/
theorem isNullEdge_of_mem_nullArrows (e : (nullArrows v : SSet.{u}) _⦋1⦌)
    (h₀ : stdSimplex.asOrderHom e.1.2 0 = 0) (h₁ : stdSimplex.asOrderHom e.1.2 1 = 1) :
    IsNullEdge v e.1.1 := by
  rcases edge_mem_of_mem_edgeSubcomplex e.2 with h | ⟨-, h⟩
  · exact absurd (h₀.symm.trans h) (by decide : ¬ ((0 : Fin 2) = 1))
  · exact h h₁

variable [Quasicategory C]

/-- The null arrows from `v` form a quasicategory. -/
theorem quasicategory_nullArrows (v : C _⦋0⦌) : Quasicategory (nullArrows v : SSet.{u}) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  have : Quasicategory (C ⊗ Δ[1] : SSet.{u}) := quasicategory_tensorObj _ _
  refine quasicategory_edgeSubcomplex _ fun t h₂ h₀ => ?_
  rcases h₂ with h | ⟨hv, h₂⟩
  · exact Or.inl h
  have e : C.δ 1 (C.δ 1 t.1) = v :=
    (ConcreteCategory.congr_hom (C.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl) t.1).symm.trans hv
  refine Or.inr ⟨e, fun ht => isNullEdge_δ_one t.1 hv ?_⟩
  obtain h1 | h1 : stdSimplex.asOrderHom t.2 1 = 1 ∨ stdSimplex.asOrderHom t.2 1 = 0 :=
    (by decide : ∀ a : Fin 2, a = 1 ∨ a = 0) _
  · exact Or.inl (h₂ h1)
  · rcases h₀ with h | ⟨hv', h₀⟩
    · exact absurd (h1.symm.trans h) (by decide : ¬ ((0 : Fin 2) = 1))
    · exact Or.inr ⟨hv', h₀ ht⟩

omit [Quasicategory C] [Preadditive (hoFunctor.obj C)] in
/-- A triangle lies in a subset cut out by edges when its sides and its degenerate vertices do. -/
theorem mem_edgeSubcomplex_two {X : SSet.{u}} {P : Set (X _⦋1⦌)} (t : X _⦋2⦌)
    (h : ∀ i, X.δ i t ∈ P) (hd : ∀ i j, X.σ 0 (X.δ j (X.δ i t)) ∈ P) :
    t ∈ (InfinityCat.edgeSubcomplex X P).obj (op ⦋2⦌) := by
  intro e
  have hm : e.toOrderHom 0 ≤ e.toOrderHom 1 := e.toOrderHom.monotone (Fin.zero_le _)
  have ext : ∀ g : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌, g.toOrderHom 0 = e.toOrderHom 0 →
      g.toOrderHom 1 = e.toOrderHom 1 → e = g := fun g h₀ h₁ =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by
      fin_cases l
      · exact h₀.symm
      · exact h₁.symm))
  by_cases heq : e.toOrderHom 0 = e.toOrderHom 1
  · obtain ⟨i, j, hij⟩ : ∃ (i : Fin 3) (j : Fin 2), i.succAbove (j.succAbove 0) =
        e.toOrderHom 0 := by
      generalize e.toOrderHom 0 = a
      revert a
      decide
    rw [ext (SimplexCategory.σ 0 ≫ SimplexCategory.δ j ≫ SimplexCategory.δ i) hij
      (hij.trans heq)]
    rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact hd i j
  · obtain ⟨i, hi₀, hi₁⟩ : ∃ i : Fin 3, i.succAbove 0 = e.toOrderHom 0 ∧
        i.succAbove 1 = e.toOrderHom 1 := by
      generalize e.toOrderHom 0 = a, e.toOrderHom 1 = b at hm heq
      revert a b
      decide
    rw [ext (SimplexCategory.δ i) hi₀ hi₁]
    exact h i

/-- Any two arrows among the null arrows from `0` to `1` are homotopic. -/
theorem homMk_eq_of_nullArrows [Quasicategory (nullArrows v : SSet.{u})]
    {x y : (nullArrows v : SSet.{u}) _⦋0⦌} (hx : stdSimplex.asOrderHom x.1.2 0 = 0)
    (hy : stdSimplex.asOrderHom y.1.2 0 = 1) (a b : SSet.Edge x y) :
    HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated := by
  have hlev : ∀ c : SSet.Edge x y, stdSimplex.asOrderHom c.edge.1.2 0 = 0 ∧
      stdSimplex.asOrderHom c.edge.1.2 1 = 1 := fun c =>
    ⟨(congrArg (fun k : (nullArrows v : SSet.{u}) _⦋0⦌ => stdSimplex.asOrderHom k.1.2 0)
      c.src_eq).trans hx, (congrArg (fun k : (nullArrows v : SSet.{u}) _⦋0⦌ =>
        stdSimplex.asOrderHom k.1.2 0) c.tgt_eq).trans hy⟩
  let img (c : SSet.Edge x y) : SSet.Edge x.1.1 y.1.1 :=
    c.map ((nullArrows v).ι ≫ fst C Δ[1])
  have hnull : ∀ c, @Eq (hoObj x.1.1 ⟶ hoObj y.1.1)
      (HomotopyCategory.homMk (img c).toTruncated) 0 := fun c => by
    have h := isNullEdge_of_mem_nullArrows c.edge (hlev c).1 (hlev c).2
    have key : ∀ {z : C _⦋0⦌} (_ : z = v) (p : SSet.Edge z y.1.1), p.edge = c.edge.1.1 →
        @Eq (hoObj z ⟶ hoObj y.1.1) (HomotopyCategory.homMk p.toTruncated) 0 := by
      rintro _ rfl p hp
      exact h _ p hp
    exact key (fst_eq_of_mem_nullArrows x hx) (img c) rfl
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (SSet.Edge.id x.1.1) (img a) (img b)).2
    ((congrArg (fun g : hoObj x.1.1 ⟶ hoObj x.1.1 => g ≫ _) (HomotopyCategory.homMk_id _)).trans
      ((Category.id_comp _).trans ((hnull a).trans (hnull b).symm)))
  let τ : (C ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
    (s.simplex, stdSimplex.triangle 0 0 1 le_rfl (Fin.zero_le _))
  have h₂ : (C ⊗ Δ[1] : SSet.{u}).δ 2 τ = ((nullArrows v : SSet.{u}).σ 0 x).1 :=
    Prod.ext s.d₂ (SSet.stdSimplex.ext _ _ fun l => by
      fin_cases l <;> exact hx.symm.trans rfl)
  have h₀ : (C ⊗ Δ[1] : SSet.{u}).δ 0 τ = a.edge.1 :=
    Prod.ext s.d₀ (SSet.stdSimplex.ext _ _ fun l => by
      fin_cases l
      · exact (hlev a).1.symm
      · exact (hlev a).2.symm)
  have h₁ : (C ⊗ Δ[1] : SSet.{u}).δ 1 τ = b.edge.1 :=
    Prod.ext s.d₁ (SSet.stdSimplex.ext _ _ fun l => by
      fin_cases l
      · exact (hlev b).1.symm
      · exact (hlev b).2.symm)
  have hface : ∀ i, ∃ c : (nullArrows v : SSet.{u}) _⦋1⦌,
      c.1 = (C ⊗ Δ[1] : SSet.{u}).δ i τ := by
    intro i
    fin_cases i
    exacts [⟨_, h₀.symm⟩, ⟨_, h₁.symm⟩, ⟨_, h₂.symm⟩]
  have hτ : τ ∈ (nullArrows v).obj (op ⦋2⦌) := mem_edgeSubcomplex_two τ
    (fun i => by
      obtain ⟨c, hc⟩ := hface i
      exact hc ▸ edge_mem_of_mem_edgeSubcomplex c.2)
    (fun i j => by
      obtain ⟨c, hc⟩ := hface i
      rw [← hc]
      exact edge_mem_of_mem_edgeSubcomplex
        ((nullArrows v : SSet.{u}).σ 0 ((nullArrows v : SSet.{u}).δ j c)).2)
  have e := Truncated.HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk
    (e₀₁ := SSet.Edge.id x) (e₁₂ := a) (e₀₂ := b) (⟨τ, hτ⟩ : (nullArrows v : SSet.{u}) _⦋2⦌)
    (Subtype.ext h₂) (Subtype.ext h₀) (Subtype.ext h₁)).toTruncated
  exact ((congrArg (fun g : hoObj x ⟶ hoObj x => g ≫
    (HomotopyCategory.homMk a.toTruncated : hoObj x ⟶ hoObj y))
      (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)).symm.trans e

omit [Quasicategory C] [Preadditive (hoFunctor.obj C)] in
/-- A simplex of the interval, from a map on the boundary sending the last vertex to `1`. -/
theorem exists_interval_extension {n : ℕ} (e : (∂Δ[n + 1] : SSet.{u}) ⟶ Δ[1])
    (he : e.app _ (boundaryVertex n (Fin.last (n + 1))) = stdSimplex.obj₀Equiv.symm 1) :
    ∃ a : Δ[n + 1] ⟶ Δ[1], ∂Δ[n + 1].ι ≫ a = e := by
  let f : Fin (n + 2) → Fin 2 := fun i => stdSimplex.asOrderHom (e.app _ (boundaryVertex n i)) 0
  have hf : Monotone f := fun i j hij => by
    by_cases hm : stdSimplex.edge (n + 1) i j hij ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋1⦌)
    · let z : (∂Δ[n + 1] : SSet.{u}) _⦋1⦌ := ⟨_, hm⟩
      have hz : ∀ l : Fin 2, boundaryVertex.{u} n (![i, j] l) =
          (∂Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op z := fun l =>
        Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => by fin_cases l <;> rfl)
      have := (stdSimplex.asOrderHom (e.app _ z)).monotone (Fin.zero_le (1 : Fin 2))
      change stdSimplex.asOrderHom (e.app _ (boundaryVertex n (![i, j] 0))) 0 ≤
        stdSimplex.asOrderHom (e.app _ (boundaryVertex n (![i, j] 1))) 0
      rw [hz, hz, NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact this
    · have hs : Function.Surjective (stdSimplex.asOrderHom (stdSimplex.edge.{u} (n + 1) i j hij)) :=
        not_not.1 hm
      obtain ⟨l, hl⟩ := hs (Fin.last (n + 1))
      have hj : j = Fin.last (n + 1) := by
        refine le_antisymm (Fin.le_last _) ?_
        fin_cases l
        · exact hl.symm.le.trans hij
        · exact hl.symm.le
      have : f j = 1 := by rw [hj]; exact congrArg (fun t => stdSimplex.asOrderHom t 0) he
      rw [this]
      exact Fin.le_last (f i)
  refine ⟨SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨f, hf⟩),
    stdSimplex.hom_ext_of_vertices fun k => ?_⟩
  obtain ⟨k, hk⟩ := k
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  exact SSet.stdSimplex.ext _ _ fun l => by obtain rfl := Subsingleton.elim (α := Fin 1) l 0; rfl

omit [Quasicategory C] [Preadditive (hoFunctor.obj C)] in
/-- An edge of a simplex outside the boundary ends at the last vertex. -/
theorem δ_zero_eq_last {n : ℕ} {e : (Δ[n + 1] : SSet.{u}) _⦋1⦌}
    (he : e ∉ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋1⦌)) :
    (Δ[n + 1] : SSet.{u}).δ 0 e = (boundaryVertex n (Fin.last (n + 1))).1 := by
  obtain ⟨l, hl⟩ := (not_not.1 he : Function.Surjective (stdSimplex.asOrderHom e))
    (Fin.last (n + 1))
  refine SSet.stdSimplex.ext _ _ fun i => le_antisymm (Fin.le_last _) ?_
  exact hl.symm.le.trans ((stdSimplex.asOrderHom e).monotone ((Fin.le_last l).trans
    (congrArg (0 : Fin 2).succAbove (Subsingleton.elim (α := Fin 1) 0 i)).le))

omit [Quasicategory C] in
/-- A simplex extending a boundary of null arrows consists of null arrows, if all maps from `v`
to its last vertex agree. -/
theorem range_le_nullArrows_simplex {n : ℕ} (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ nullArrows v)
    (τ : Δ[n + 1] ⟶ C) (a : Δ[n + 1] ⟶ Δ[1])
    (hσ : ∂Δ[n + 1].ι ≫ lift τ a = σ ≫ (nullArrows v).ι)
    (hlast : Subsingleton (hoObj v ⟶ hoObj (τ.app _ (boundaryVertex n (Fin.last (n + 1))).1))) :
    Subcomplex.range (lift τ a) ≤ nullArrows v := by
  refine range_le_nullArrows _ (fun k hk => ?_) (fun e h₀ h₁ => ?_)
  · have hm : k ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
      exact Set.mem_univ _
    have h := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C ⊗ Δ[1] => φ.app _ ⟨k, hm⟩) hσ
    exact (congrArg Prod.fst h).trans (fst_eq_of_mem_nullArrows _
      ((congrArg (fun t => stdSimplex.asOrderHom t.2 0) h).symm.trans hk))
  · by_cases hm : e ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋1⦌)
    · have h := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C ⊗ Δ[1] => φ.app _ ⟨e, hm⟩) hσ
      refine (congrArg (IsNullEdge v) (congrArg Prod.fst h)).mpr (isNullEdge_of_mem_nullArrows _
        ((congrArg (fun t => stdSimplex.asOrderHom t.2 0) h).symm.trans h₀)
        ((congrArg (fun t => stdSimplex.asOrderHom t.2 1) h).symm.trans h₁))
    · refine isNullEdge_of_subsingleton ?_
      change Subsingleton (hoObj v ⟶ hoObj (C.δ 0 (τ.app _ e)))
      rw [← δ_naturality_apply, δ_zero_eq_last hm]
      exact hlast

omit [Quasicategory C] in
/-- A final vertex over `1` to which all maps from `v` agree is final among the null arrows. -/
theorem isStronglyFinal_nullArrows (x : (nullArrows v : SSet.{u}) _⦋0⦌)
    (hx : x.1.2 = stdSimplex.obj₀Equiv.symm 1) (hf : IsStronglyFinal x.1.1)
    (hv : Subsingleton (hoObj v ⟶ hoObj x.1.1)) :
    IsStronglyFinal x := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hf n (σ ≫ (nullArrows v).ι ≫ fst _ _) (congrArg (fun y => y.1.1) hσ)
  obtain ⟨a, ha⟩ := exists_interval_extension (σ ≫ (nullArrows v).ι ≫ snd _ _)
    ((congrArg (fun y => y.1.2) hσ).trans hx)
  have hl : ∂Δ[n + 1].ι ≫ lift τ a = σ ≫ (nullArrows v).ι := by
    rw [comp_lift, hτ, ha, ← Category.assoc, ← Category.assoc, ← comp_lift, lift_fst_snd,
      Category.comp_id]
  have hlast : τ.app _ (boundaryVertex n (Fin.last (n + 1))).1 = x.1.1 :=
    (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C => φ.app _ (boundaryVertex n _)) hτ).trans
      (congrArg (fun y => y.1.1) hσ)
  refine ⟨Subcomplex.lift _ (range_le_nullArrows_simplex σ τ a hl (by rw [hlast]; exact hv)), ?_⟩
  rw [← cancel_mono (nullArrows v).ι, Category.assoc, Subcomplex.lift_ι, hl]

omit [Quasicategory C] in
/-- A final cone over `1` with apex to which all maps from `v` agree is final among the null
arrows. -/
theorem isFinalCone_nullArrows (h : L ⊗ Δ[1] ⟶ C)
    (hh : IsFinalCone h w) (hv : Subsingleton (hoObj v ⟶ hoObj w))
    (h' : L ⊗ Δ[1] ⟶ nullArrows v)
    (hι : h' ≫ (nullArrows v).ι = lift h (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
    (x : (nullArrows v : SSet.{u}) _⦋0⦌) (hx : x.1 = (w, stdSimplex.obj₀Equiv.symm 1)) :
    IsFinalCone h' x := by
  intro n G e hG₀ hG₁ hG he
  let p := (nullArrows v).ι ≫ fst C Δ[1]
  have hp : h' ≫ p = h := by rw [← Category.assoc, hι, lift_fst]
  obtain ⟨F, w₀, hF, hw, hF₀, hF₁⟩ := hh n (G ≫ p) (e ≫ p)
    (by rw [← Category.assoc, hG₀, Category.assoc])
    (by rw [← Category.assoc, hG₁, Category.assoc, Category.assoc, hp])
    (by rw [← Category.assoc, hG, hp])
    ((congrArg (fun y => y.1.1) he).trans (congrArg Prod.fst hx))
  obtain ⟨a, ha⟩ := exists_interval_extension (e ≫ (nullArrows v).ι ≫ snd _ _)
    ((congrArg (fun y => y.1.2) he).trans (congrArg Prod.snd hx))
  have hlast : w₀.app _ (boundaryVertex n (Fin.last (n + 1))).1 = w :=
    (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C => φ.app _ (boundaryVertex n _)) hw).trans
      ((congrArg (fun y => y.1.1) he).trans (congrArg Prod.fst hx))
  have hwl : ∂Δ[n + 1].ι ≫ lift w₀ a = e ≫ (nullArrows v).ι := by
    rw [comp_lift, hw, ha, ← Category.assoc, ← Category.assoc, ← comp_lift, lift_fst_snd,
      Category.comp_id]
  let M : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] := mapOfPair ⟨fun x => max x.1 x.2,
    fun _ _ hab => max_le_max hab.1 hab.2⟩
  let b : (L ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ Δ[1] := lift (fst _ _ ≫ snd _ _ ≫ a) (snd _ _) ≫ M
  have hM₀ : ∀ z : (Δ[1] : SSet.{u}) _⦋0⦌, M.app _ (z, stdSimplex.obj₀Equiv.symm 0) = z :=
    fun z => SSet.stdSimplex.ext _ _ fun l => by
      obtain rfl := Subsingleton.elim (α := Fin 1) l 0
      exact max_eq_left (Fin.zero_le _)
  have hM₁ : ∀ z : (Δ[1] : SSet.{u}) _⦋0⦌,
      M.app _ (z, stdSimplex.obj₀Equiv.symm 1) = stdSimplex.obj₀Equiv.symm 1 :=
    fun z => SSet.stdSimplex.ext _ _ fun l => by
      obtain rfl := Subsingleton.elim (α := Fin 1) l 0
      exact max_eq_right (Fin.le_last _)
  have hG₀' : ∀ l q, G.app (op ⦋0⦌) ((l, q), stdSimplex.obj₀Equiv.symm 0) = e.app _ q :=
    fun l q => (congrArg (fun t => G.app (op ⦋0⦌) ((l, q), t))
      (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
      (congrArg (fun φ : L ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app _ (l, q)) hG₀)
  have hG₁' : ∀ l q, (G.app (op ⦋0⦌) ((l, q), stdSimplex.obj₀Equiv.symm 1)).1.2 =
      stdSimplex.obj₀Equiv.symm 1 := fun l q => by
    refine (congrArg (fun t => (G.app (op ⦋0⦌) ((l, q), t)).1.2)
      (SSet.stdSimplex.ext (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) (endSimplex (op ⦋0⦌) 1)
        fun _ => rfl)).trans ?_
    refine (congrArg (fun φ : L ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ (nullArrows v : SSet.{u}) =>
      (φ.app _ (l, q)).1.2) hG₁).trans ?_
    exact (congrArg (fun φ : L ⊗ Δ[1] ⟶ C ⊗ Δ[1] => (φ.app _ (l, endSimplex _ 1)).2) hι).trans
      (SSet.const_app_vertex (Z := (L ⊗ Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) _)
  have hb : (L ◁ ∂Δ[n + 1].ι) ▷ Δ[1] ≫ lift F b = G ≫ (nullArrows v).ι := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.hom_ext_of_vertices ?_)
    · rw [Category.assoc, lift_fst, hF, Category.assoc]
    · rintro ⟨⟨l, q⟩, t⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      change M.app _ (a.app _ q.1, stdSimplex.obj₀Equiv.symm i) = _
      fin_cases i
      · refine (hM₀ _).trans ((congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ Δ[1] => φ.app _ q)
          ha).trans ?_)
        exact (congrArg (fun y => y.1.2) (hG₀' l q)).symm
      · exact (hM₁ _).trans (hG₁' l q).symm
  have hr : Subcomplex.range (lift F b) ≤ nullArrows v := by
    refine range_le_nullArrows _ ?_ ?_
    · rintro ⟨⟨l, q⟩, t⟩ hk
      have hm : q ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
        exact Set.mem_univ _
      have h := congrArg (fun φ : (L ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ C ⊗ Δ[1] =>
        φ.app _ ((l, ⟨q, hm⟩), t)) hb
      exact (congrArg Prod.fst h).trans (fst_eq_of_mem_nullArrows _
        ((congrArg (fun t => stdSimplex.asOrderHom t.2 0) h).symm.trans hk))
    · rintro ⟨⟨l, q⟩, t⟩ hk₀ hk₁
      by_cases hm : q ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋1⦌)
      · have h := congrArg (fun φ : (L ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ C ⊗ Δ[1] =>
          φ.app _ ((l, ⟨q, hm⟩), t)) hb
        exact (congrArg (IsNullEdge v) (congrArg Prod.fst h)).mpr
          (isNullEdge_of_mem_nullArrows _
            ((congrArg (fun t => stdSimplex.asOrderHom t.2 0) h).symm.trans hk₀)
            ((congrArg (fun t => stdSimplex.asOrderHom t.2 1) h).symm.trans hk₁))
      · have ht : max (stdSimplex.asOrderHom (a.app _ q) 0) (stdSimplex.asOrderHom t 0) = 0 :=
          hk₀
        let B : SSet.{u} := (L ⊗ Δ[n + 1]) ⊗ Δ[1]
        let S : B _⦋2⦌ := ((L.σ 0 l, (Δ[n + 1] : SSet.{u}).σ 1 q), (Δ[1] : SSet.{u}).σ 0 t)
        have hS₁ : B.δ 1 S = ((l, q), t) :=
          Prod.ext (Prod.ext (SSet.δ_comp_σ_succ_apply (S := L) (i := 0) l)
            (SSet.δ_comp_σ_self_apply (S := (Δ[n + 1] : SSet.{u})) (i := 1) q))
            (SSet.δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (i := 0) t)
        have hS₂ : F.app _ (B.δ 2 S) = w₀.app _ q := by
          refine Eq.trans ?_ (congrArg (fun φ : L ⊗ Δ[n + 1] ⟶ C =>
            φ.app _ ((B.δ 2 S).1.1, q)) hF₀)
          refine congrArg (F.app _) (Prod.ext (Prod.ext rfl ?_) ?_)
          · exact SSet.δ_comp_σ_succ_apply (S := (Δ[n + 1] : SSet.{u})) (i := 1) q
          · refine SSet.stdSimplex.ext _ _ fun j => ?_
            have h0 : stdSimplex.asOrderHom t 0 = 0 :=
              le_antisymm ((le_max_right _ _).trans ht.le) (Fin.zero_le _)
            fin_cases j <;> exact h0
        have hsrc : C.δ 1 (w₀.app _ q) = v := by
          rw [← δ_naturality_apply]
          have hm : (Δ[n + 1] : SSet.{u}).δ 1 q ∈
              (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by
            rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
            exact Set.mem_univ _
          refine (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C => φ.app _ ⟨_, hm⟩) hw).trans ?_
          refine fst_eq_of_mem_nullArrows _ ((congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ Δ[1] =>
            stdSimplex.asOrderHom (φ.app _ ⟨_, hm⟩) 0) ha).symm.trans ?_)
          change stdSimplex.asOrderHom (a.app _ ((Δ[n + 1] : SSet.{u}).δ 1 q)) 0 = 0
          rw [δ_naturality_apply]
          exact le_antisymm ((le_max_left _ _).trans ht.le) (Fin.zero_le _)
        refine (congrArg (IsNullEdge v)
          ((congrArg (F.app _) hS₁).symm.trans (δ_naturality_apply F 1 S))).mpr ?_
        refine isNullEdge_δ_one _ (by rw [← δ_naturality_apply, hS₂]; exact hsrc) (Or.inl ?_)
        rw [← δ_naturality_apply, hS₂]
        refine isNullEdge_of_subsingleton ?_
        rw [← δ_naturality_apply, δ_zero_eq_last hm, hlast]
        exact hv
  refine ⟨Subcomplex.lift _ hr, Subcomplex.lift _ (range_le_nullArrows_simplex e w₀ a hwl
    (by rw [hlast]; exact hv)), ?_, ?_, ?_, ?_⟩
  · rw [← cancel_mono (nullArrows v).ι, Category.assoc, Subcomplex.lift_ι, hb]
  · rw [← cancel_mono (nullArrows v).ι, Category.assoc, Subcomplex.lift_ι, hwl]
  · rw [← cancel_mono (nullArrows v).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.hom_ext_of_vertices ?_)
    · rw [Category.assoc, lift_fst, hF₀, Category.assoc, lift_fst]
    · rintro ⟨l, q⟩
      exact (congrArg (fun t => M.app _ (a.app _ q, t))
        (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
        (hM₀ _)
  · rw [← cancel_mono (nullArrows v).ι, Category.assoc, Category.assoc, Category.assoc,
      Subcomplex.lift_ι, hι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.hom_ext_of_vertices ?_)
    · rw [Category.assoc, lift_fst, hF₁, Category.assoc, Category.assoc, lift_fst]
    · rintro ⟨l, q⟩
      refine ((congrArg (fun t => M.app _ (a.app _ q, t))
        (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
        (hM₁ _)).trans (SSet.const_app_vertex _ _).symm

omit [Preadditive (hoFunctor.obj C)] [Quasicategory C] in
/-- A pair of constant maps is constant. -/
theorem lift_const_const (a : C _⦋0⦌) (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (SSet.const a) (SSet.const t) = (SSet.const (a, t) : K ⟶ C ⊗ Δ[1]) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst]
    exact Eq.symm ((const_comp (show (C ⊗ Δ[1] : SSet.{u}) _⦋0⦌ from (a, t))
      (fst C Δ[1])).trans rfl)
  · rw [lift_snd]
    exact Eq.symm ((const_comp (show (C ⊗ Δ[1] : SSet.{u}) _⦋0⦌ from (a, t))
      (snd C Δ[1])).trans rfl)

/-- **Spheres of null arrows fill** when those of arrows to the apex of a final cone over a
cospan of zero objects do. -/
theorem exists_null_filler {y : C _⦋0⦌} (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ h = SSet.const w) (hh : IsFinalCone h w)
    (hy : (cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1) = y)
    (hz : IsZeroVertex C ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hz' : IsZeroVertex C ((cospanSecond h).app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hfill : ∀ n, ArrowsFill v w n) (hvw : Subsingleton (hoObj v ⟶ hoObj w)) {n : ℕ}
    (R : (∂Δ[n + 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (R₀ : ι₀ ≫ R = SSet.const v)
    (R₁ : ι₁ ≫ R = SSet.const y)
    (hR : ∀ k, IsNullEdge v (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ R))) :
    ∃ F : Δ[n + 2] ⊗ Δ[1] ⟶ C, ι₀ ≫ F = SSet.const v ∧ ι₁ ≫ F = SSet.const y ∧
      ∂Δ[n + 2].ι ▷ Δ[1] ≫ F = R := by
  subst hy
  let D : SSet.{u} := nullArrows v
  have : Quasicategory D := quasicategory_nullArrows v
  let one : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hlift : ∀ (a : C _⦋0⦌) (i : Fin 2), (i = 0 → a = v) →
      ∃ a' : D _⦋0⦌, a'.1 = (a, stdSimplex.obj₀Equiv.symm i) := fun a i hi => by
    refine ⟨⟨(a, stdSimplex.obj₀Equiv.symm i), fun e => ?_⟩, rfl⟩
    obtain rfl | rfl := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i
    · refine Or.inr ⟨?_, fun h => absurd h (by decide : ¬ ((0 : Fin 2) = 1))⟩
      obtain rfl := Subsingleton.elim e (SimplexCategory.σ 0)
      exact (SSet.δ_comp_σ_succ_apply (S := C) (i := 0) a).trans (hi rfl)
    · exact Or.inl rfl
  obtain ⟨v', hv'⟩ := hlift v 0 fun _ => rfl
  obtain ⟨w', hw'⟩ := hlift w 1 fun h => absurd h (by decide)
  have hcone : Subcomplex.range (lift h (SSet.const one)) ≤ nullArrows v :=
    range_le_nullArrows _
      (fun k hk => absurd ((congrArg (fun t => stdSimplex.asOrderHom t 0)
        (SSet.const_app_vertex one k)).symm.trans hk) (by decide : ¬ ((1 : Fin 2) = 0)))
      (fun e h₀ _ => absurd h₀ (by decide : ¬ ((1 : Fin 2) = 0)))
  let h' : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ D := Subcomplex.lift _ hcone
  have h'ι : h' ≫ (nullArrows v).ι = lift h (SSet.const one) := Subcomplex.lift_ι _ _
  have h₀' : ι₀ ≫ h' = SSet.const w' := by
    rw [← cancel_mono (nullArrows v).ι, Category.assoc, h'ι, const_comp, comp_lift, h₀,
      comp_const]
    refine Eq.trans ?_ (congrArg SSet.const hw').symm
    exact lift_const_const _ _
  have h1F : ∀ z, ((cospanFirst h').app (op ⦋0⦌) z).1.2 = one := fun z =>
    (congrArg (fun ψ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C ⊗ Δ[1] =>
      (ψ.app _ ((horn₂₂.ι₀₂ ≫ ι₁).app _ z)).2) h'ι).trans
      (SSet.const_app_vertex (Z := (Λ[2, 2] : SSet.{u}) ⊗ Δ[1]) one _)
  have h1S : ∀ z, ((cospanSecond h').app (op ⦋0⦌) z).1.2 = one := fun z =>
    (congrArg (fun ψ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C ⊗ Δ[1] =>
      (ψ.app _ ((horn₂₂.ι₁₂ ≫ ι₁).app _ z)).2) h'ι).trans
      (SSet.const_app_vertex (Z := (Λ[2, 2] : SSet.{u}) ⊗ Δ[1]) one _)
  have hzF : IsStronglyFinal ((cospanFirst h').app _ (stdSimplex.obj₀Equiv.symm 0)) :=
    isStronglyFinal_nullArrows _ (h1F _)
      ((isStronglyFinal_iff_isHomTerminal _).2 hz.2)
      ⟨fun _ _ => (isZero_hoObj hz).eq_of_tgt _ _⟩
  have hzS : IsStronglyFinal ((cospanSecond h').app _ (stdSimplex.obj₀Equiv.symm 0)) :=
    isStronglyFinal_nullArrows _ (h1S _)
      ((isStronglyFinal_iff_isHomTerminal _).2 hz'.2)
      ⟨fun _ _ => (isZero_hoObj hz').eq_of_tgt _ _⟩
  have hh' : IsFinalCone h' w' := isFinalCone_nullArrows h hh hvw h' h'ι w' hw'
  have hsub : ∀ a b : SSet.Edge v' ((cospanFirst h').app _ (stdSimplex.obj₀Equiv.symm 1)),
      HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated :=
    homMk_eq_of_nullArrows ((congrArg (fun t => stdSimplex.asOrderHom t.2 0) hv').trans rfl)
      ((congrArg (fun t => stdSimplex.asOrderHom t 0) (h1F (stdSimplex.obj₀Equiv.symm 1))).trans
        rfl)
  have toD : ∀ {B : SSet.{u}} (S : B ⊗ Δ[1] ⟶ C) (t : C _⦋0⦌) (t' : D _⦋0⦌),
      t'.1 = (t, one) → ι₀ ≫ S = SSet.const v → ι₁ ≫ S = SSet.const t →
      (∀ e : (B ⊗ Δ[1]) _⦋1⦌, stdSimplex.asOrderHom e.2 0 = 0 → stdSimplex.asOrderHom e.2 1 = 1 →
        IsNullEdge v (S.app _ e)) →
      ∃ S' : B ⊗ Δ[1] ⟶ D, S' ≫ (nullArrows v).ι = lift S (snd _ _) ∧
        ι₀ ≫ S' = SSet.const v' ∧ ι₁ ≫ S' = SSet.const t' := by
    intro B S t t' ht' S₀ S₁ hS
    have hr : Subcomplex.range (lift S (snd _ _)) ≤ nullArrows v := by
      refine range_le_nullArrows _ ?_ hS
      rintro ⟨k, r⟩ hr
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective r
      obtain rfl : i = 0 := hr
      exact ((congrArg (fun r => S.app _ (k, r)) (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
        (congrArg (fun φ : B ⟶ C => φ.app _ k) S₀)).trans (SSet.const_app_vertex _ _)
    refine ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ _, ?_, ?_⟩
    · rw [← cancel_mono (nullArrows v).ι, Category.assoc, Subcomplex.lift_ι, const_comp, comp_lift,
        S₀, ι₀_snd]
      refine Eq.trans ?_ (congrArg SSet.const hv').symm
      exact lift_const_const _ _
    · rw [← cancel_mono (nullArrows v).ι, Category.assoc, Subcomplex.lift_ι, const_comp, comp_lift,
        S₁, ι₁_snd]
      refine Eq.trans ?_ (congrArg SSet.const ht').symm
      exact lift_const_const _ _
  have hfill' : ∀ m, ArrowsFill v' w' m := by
    intro m S S₀ S₁
    obtain ⟨F, F₀, F₁, hF⟩ := hfill m (S ≫ (nullArrows v).ι ≫ fst _ _)
      (by rw [← Category.assoc, S₀, const_comp]; exact congrArg (fun t => SSet.const t.1) hv')
      (by rw [← Category.assoc, S₁, const_comp]; exact congrArg (fun t => SSet.const t.1) hw')
    obtain ⟨F', hF', F'₀, F'₁⟩ := toD F w w' hw' F₀ F₁ (fun e _ he => by
      refine isNullEdge_of_subsingleton ?_
      have hk : C.δ 0 (F.app _ e) = w := by
        rw [← δ_naturality_apply]
        refine ((congrArg (fun r => F.app _ ((Δ[m] : SSet.{u}).δ 0 e.1, r))
          (SSet.stdSimplex.ext
            ((Δ[1] : SSet.{u}).δ 0 e.2) (endSimplex (op ⦋0⦌) 1) fun l => ?_)).trans
            (congrArg (fun φ : Δ[m] ⟶ C => φ.app _ ((Δ[m] : SSet.{u}).δ 0 e.1)) F₁)).trans
            (SSet.const_app_vertex _ _)
        obtain rfl := Subsingleton.elim (α := Fin 1) l 0
        exact he
      rw [hk]
      exact hvw)
    refine ⟨F', F'₀, F'₁, ?_⟩
    rw [← cancel_mono (nullArrows v).ι, Category.assoc, hF', comp_lift, hF, whiskerRight_snd]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.hom_ext_of_vertices ?_)
    · rw [lift_fst, Category.assoc]
    · rintro ⟨k, r⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective r
      refine Eq.symm ?_
      fin_cases i
      · exact ((congrArg (fun r => (S.app _ (k, r)).1.2)
        (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
          ((congrArg (fun φ : (∂Δ[m] : SSet.{u}) ⟶ D => (φ.app _ k).1.2) S₀).trans
            (congrArg (fun t => t.1.2) (SSet.const_app_vertex v' k)))).trans
              (((congrArg Prod.snd hv').trans rfl))
      · exact ((congrArg (fun r => (S.app _ (k, r)).1.2)
        (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
          ((congrArg (fun φ : (∂Δ[m] : SSet.{u}) ⟶ D => (φ.app _ k).1.2) S₁).trans
            (congrArg (fun t => t.1.2) (SSet.const_app_vertex w' k)))).trans
              (((congrArg Prod.snd hw').trans rfl))
  obtain ⟨R', hR', R'₀, R'₁⟩ := toD R _ ((cospanFirst h').app _ (stdSimplex.obj₀Equiv.symm 1))
    (Prod.ext rfl (h1F _)) R₀ R₁ (by
      rintro ⟨k, r⟩ hr₀ hr₁
      let B : SSet.{u} := (∂Δ[n + 2] : SSet.{u}) ⊗ Δ[1]
      let S : B _⦋2⦌ := ((∂Δ[n + 2] : SSet.{u}).σ 0 k, (Δ[1] : SSet.{u}).σ 1 r)
      let k₀ := (∂Δ[n + 2] : SSet.{u}).δ 1 k
      have hS₁ : B.δ 1 S = (k, r) :=
        Prod.ext (SSet.δ_comp_σ_succ_apply (S := (∂Δ[n + 2] : SSet.{u})) (i := 0) k)
          (SSet.δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (i := 1) r)
      have hS₂ : R.app _ (B.δ 2 S) =
          SSet.yonedaEquiv (lift (SSet.const k₀) (𝟙 Δ[1]) ≫ R) := by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_lift_const_id]
        refine congrArg (R.app _) (Prod.ext ?_ ?_)
        · exact Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
        · refine SSet.stdSimplex.ext _ _ fun j => ?_
          fin_cases j
          · exact hr₀
          · exact hr₁
      have hk : IsNullEdge v (R.app _ (B.δ 2 S)) := hS₂ ▸ hR k₀
      refine (congrArg (IsNullEdge v)
        ((congrArg (R.app _) hS₁).symm.trans (δ_naturality_apply R 1 S))).mpr ?_
      refine isNullEdge_δ_one _ ?_ (Or.inl (by rw [← δ_naturality_apply]; exact hk))
      rw [← δ_naturality_apply, ← δ_naturality_apply]
      refine ((congrArg (fun t => R.app _ ((B.δ 1 (B.δ 2 S)).1, t))
        (SSet.stdSimplex.ext (B.δ 1 (B.δ 2 S)).2 (endSimplex (op ⦋0⦌) 0) fun j => ?_)).trans
          (congrArg (fun φ : (∂Δ[n + 2] : SSet.{u}) ⟶ C => φ.app _ (B.δ 1 (B.δ 2 S)).1) R₀)).trans
          (SSet.const_app_vertex _ _)
      obtain rfl := Subsingleton.elim (α := Fin 1) j 0
      exact hr₀)
  have hlift' : ∀ d < n + 2, HasArmLift v' (cospanFirst h') d := fun d _ => by
    obtain _ | d := d
    · exact hasArmLift_zero hzF hsub
    · exact hasArmLift_succ h' h₀' hh' hzS hsub (hfill' _)
  obtain ⟨F', F₀, F₁, hF⟩ := arrowsFill_add_two hzF hlift' R' R'₀ R'₁
  refine ⟨F' ≫ (nullArrows v).ι ≫ fst _ _, ?_, ?_, ?_⟩
  · rw [← Category.assoc, F₀, const_comp]
    exact congrArg (fun t => SSet.const t.1) hv'
  · rw [← Category.assoc, F₁, const_comp]
    rfl
  · rw [← Category.assoc, hF, ← Category.assoc, hR', lift_fst]

end LanglandsTheory

end
