import Canon.Lemmas.InfinityCat.SimplexContractions
import Canon.Lemmas.InfinityCat.SmallModelHomotopy
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# Fillers in a quasicategory with small mapping spaces

A simplicial set has small cells when every map of the boundary of a simplex has a small set of
fillers that meets every class of fillers under homotopy relative to the boundary.  If all mapping
spaces of a quasicategory have small cells, then the quasicategory has small fillers: a filler
`τ` of a boundary with first vertex `x` is determined, up to homotopy, by the cylinder of edges
out of `x` on its face opposite `x`, and these cylinders are moved along the contraction of that
face onto its last vertex to cells of a mapping space.

## Main definitions and results

* `InfinityCat.HasSmallCells X`: small fillers up to homotopy in every dimension.
* `InfinityCat.hasSmallFillers_of_homSpace`: mapping spaces with small cells give small fillers.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}}

/-- Every map of the boundary of a simplex has a `w`-small set of fillers that meets every class of
fillers under homotopy relative to the boundary. -/
def HasSmallCells (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n] : SSet.{u}) ⟶ X),
    HasSmallExtensions.{w} (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) σ

/-- The boundary of the prism on a simplex. -/
abbrev prismBoundary (n : ℕ) : (Δ[1] ⊗ Δ[n] : SSet.{u}).Subcomplex :=
  (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)

/-- The ends of the interval lie in its boundary. -/
theorem endSimplex_mem_boundary (d : SimplexCategoryᵒᵖ) (i : Fin 2) :
    endSimplex.{u} d i ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d :=
  (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])

/-- A simplex of the prism at an end lies in its boundary. -/
theorem endSimplex_mem_prismBoundary (n : ℕ) (d : SimplexCategoryᵒᵖ) (i : Fin 2)
    (b : (Δ[n] : SSet.{u}).obj d) : (endSimplex d i, b) ∈ (prismBoundary.{u} n).obj d :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (endSimplex_mem_boundary d i))

/-- The boundary of the prism has all its vertices. -/
theorem prismBoundary_vertices (n : ℕ) (z : (Δ[1] ⊗ Δ[n] : SSet.{u}) _⦋0⦌) :
    z ∈ (prismBoundary.{u} n).obj (op ⦋0⦌) :=
  (Subcomplex.mem_unionProd_iff _ _ z).2 (Or.inr (by simp [boundary_obj_eq_univ]))

/-- A simplex of the prism outside its boundary starts at the first vertex of the first end and
ends at the last vertex of the second. -/
theorem prism_vertices {n m : ℕ} {z : (Δ[1] ⊗ Δ[n] : SSet.{u}) _⦋m⦌}
    (hz : z ∉ (prismBoundary.{u} n).obj (op ⦋m⦌)) :
    (Δ[1] ⊗ Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z =
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) ∧
      (Δ[1] ⊗ Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op z =
        (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  have hz' := not_or.1 fun e => hz ((Subcomplex.mem_unionProd_iff _ _ z).2 e)
  have h : ∀ {k : ℕ} (v : (Δ[k] : SSet.{u}) _⦋m⦌),
      v ∉ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) →
      stdSimplex.asOrderHom v 0 = 0 ∧ stdSimplex.asOrderHom v (Fin.last m) = Fin.last k := by
    intro k v hv
    obtain ⟨i, hi⟩ := not_not.1 hv 0
    obtain ⟨j, hj⟩ := not_not.1 hv (Fin.last k)
    exact ⟨le_antisymm (hi ▸ (stdSimplex.asOrderHom v).monotone (Fin.zero_le i)) (Fin.zero_le _),
      le_antisymm (Fin.le_last _) (hj ▸ (stdSimplex.asOrderHom v).monotone (Fin.le_last j))⟩
  exact ⟨Prod.ext (stdSimplex.ext _ _ fun _ => (h _ hz'.2).1)
      (stdSimplex.ext _ _ fun _ => (h _ hz'.1).1),
    Prod.ext (stdSimplex.ext _ _ fun _ => (h _ hz'.2).2)
      (stdSimplex.ext _ _ fun _ => (h _ hz'.1).2)⟩

/-- At the first end the collapse is constant. -/
theorem fromFirstVertex_zero (n : ℕ) (d : SimplexCategoryᵒᵖ) (b : (Δ[n] : SSet.{u}).obj d) :
    (fromFirstVertex n).app d (endSimplex d 0, b) =
      (Δ[n] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0) :=
  stdSimplex.ext _ _ fun l => (if_pos rfl :
    (if stdSimplex.asOrderHom (endSimplex.{u} d 0) l = 0 then (0 : Fin (n + 1))
      else stdSimplex.asOrderHom b l) = 0)

/-- At the second end the collapse is the identity. -/
theorem fromFirstVertex_one (n : ℕ) (d : SimplexCategoryᵒᵖ) (b : (Δ[n] : SSet.{u}).obj d) :
    (fromFirstVertex n).app d (endSimplex d 1, b) = b :=
  stdSimplex.ext _ _ fun l => (if_neg (by decide : (1 : Fin 2) ≠ 0) :
    (if stdSimplex.asOrderHom (endSimplex.{u} d 1) l = 0 then (0 : Fin (n + 1))
      else stdSimplex.asOrderHom b l) = stdSimplex.asOrderHom b l)

/-- Mapping spaces with small cells give small extensions from the boundary of the prism with
constant ends. -/
theorem hasSmallExtensions_prism_of_const {n : ℕ} {x y : X _⦋0⦌}
    (hcells : HasSmallCells.{w} (homSpace X x y))
    (a : (prismBoundary.{u} n : SSet.{u}) ⟶ X)
    (hx : ∀ d (q : (prismBoundary.{u} n : SSet.{u}).obj d), q.1.1 = endSimplex d 0 →
      a.app d q = X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x)
    (hy : ∀ d (q : (prismBoundary.{u} n : SSet.{u}).obj d), q.1.1 = endSimplex d 1 →
      a.app d q = X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y) :
    HasSmallExtensions.{w} (prismBoundary.{u} n) a := by
  let side : Δ[1] ⊗ (∂Δ[n] : SSet.{u}) ⟶ (prismBoundary.{u} n : SSet.{u}) :=
    Subcomplex.unionProd.ι₁ _ _
  obtain ⟨σ, hσ⟩ := exists_homSpaceCylinder_eq (x := x) (y := y) (side ≫ a)
    (by
      ext d b
      exact hx d _ rfl) (by
      ext d b
      exact hy d _ rfl)
  have key : ∀ f : Δ[1] ⊗ Δ[n] ⟶ X, (prismBoundary.{u} n).ι ≫ f = a →
      ∃ k : Δ[n] ⟶ homSpace X x y, ∂Δ[n].ι ≫ k = σ ∧ homSpaceCylinder k = f := by
    intro f hf
    obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq (x := x) (y := y) f (by
      ext d b
      exact (congrArg (fun φ => φ.app d ⟨(endSimplex d 0, b),
        endSimplex_mem_prismBoundary n d 0 b⟩) hf).trans (hx d _ rfl)) (by
      ext d b
      exact (congrArg (fun φ => φ.app d ⟨(endSimplex d 1, b),
        endSimplex_mem_prismBoundary n d 1 b⟩) hf).trans (hy d _ rfl))
    refine ⟨k, homSpaceCylinder_injective ?_, hk⟩
    rw [homSpaceCylinder_comp, hk, hσ, ← hf]
    rfl
  obtain ⟨R, hR, hRσ, hcov⟩ := hcells n σ
  let T : Set R := {r | (prismBoundary.{u} n).ι ≫ homSpaceCylinder r.1 = a}
  refine ⟨Set.range fun r : T => homSpaceCylinder r.1.1, small_range _, ?_, fun f hf => ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact r.2
  obtain ⟨k, hk, hkf⟩ := key f hf
  obtain ⟨r, hr, H, H₀, H₁, HA⟩ := hcov k hk
  let H' : (Δ[1] ⊗ Δ[n]) ⊗ Δ[1] ⟶ X :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) ≫ homSpaceCylinder H
  have h₀ : ι₀ ≫ H' = f := by
    rw [← hkf, ← H₀, homSpaceCylinder_comp]
    rfl
  have h₁ : ι₁ ≫ H' = homSpaceCylinder r := by
    rw [← H₁, homSpaceCylinder_comp]
    rfl
  have hA : ((prismBoundary.{u} n).ι ▷ Δ[1]) ≫ H' =
      fst (prismBoundary.{u} n : SSet.{u}) Δ[1] ≫ (prismBoundary.{u} n).ι ≫ f := by
    ext d ⟨⟨⟨t, b⟩, hb⟩, s⟩
    change (homSpaceCylinder H).app d (t, (b, s)) = f.app d (t, b)
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hb with hb' | ht
    · have h := congrArg (fun φ => φ.app d (t, (⟨b, hb'⟩, s))) (congrArg homSpaceCylinder HA)
      simp only [homSpaceCylinder_comp] at h
      exact h.trans (congrArg (fun φ => φ.app d (t, b)) hkf)
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact (congrArg (fun φ : Δ[n] ⊗ Δ[1] ⟶ X => φ.app d (b, s))
          (lift_const_zero_homSpaceCylinder H)).trans
          ((congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ X => φ.app d b)
            (lift_const_zero_homSpaceCylinder k)).symm.trans
            (congrArg (fun φ => φ.app d (endSimplex d 0, b)) hkf))
      · exact (congrArg (fun φ : Δ[n] ⊗ Δ[1] ⟶ X => φ.app d (b, s))
          (lift_const_one_homSpaceCylinder H)).trans
          ((congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ X => φ.app d b)
            (lift_const_one_homSpaceCylinder k)).symm.trans
            (congrArg (fun φ => φ.app d (endSimplex d 1, b)) hkf))
  have hmem : (prismBoundary.{u} n).ι ≫ homSpaceCylinder r = a :=
    (RelHomotopic.comp_eq ⟨H', h₀, h₁, hA⟩).trans hf
  exact ⟨_, ⟨⟨⟨r, hr⟩, hmem⟩, rfl⟩, H', h₀, h₁, hA⟩

/-- The part of the boundary of the prism at the two ends. -/
abbrev prismEnds (n : ℕ) : (prismBoundary.{u} n : SSet.{u}).Subcomplex :=
  (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage ((prismBoundary.{u} n).ι ≫ fst _ _)

/-- The cylinder on the ends of the prism that is constant at `x` at the first end and contracts
`ρ` onto its last vertex at the second. -/
noncomputable def contractEnds {n : ℕ} (x : X _⦋0⦌) (ρ : Δ[n] ⟶ X) :
    (prismEnds.{u} n : SSet.{u}) ⊗ Δ[1] ⟶ X :=
  lift (fst _ _ ≫ Subcomplex.lift
      ((prismEnds n).ι ≫ (prismBoundary.{u} n).ι ≫ fst Δ[1] Δ[n]) (by
        rintro d _ ⟨q, rfl⟩
        exact q.2))
    (lift (fst _ _ ≫ (prismEnds n).ι ≫ (prismBoundary.{u} n).ι ≫ snd Δ[1] Δ[n]) (snd _ _)) ≫
      HomSpaceKan.ends (SSet.const x) (toLastVertex n ≫ ρ)

/-- The cylinder on the ends at the first end. -/
theorem contractEnds_zero {n : ℕ} (x : X _⦋0⦌) (ρ : Δ[n] ⟶ X) {d : SimplexCategoryᵒᵖ}
    (p : ((prismEnds.{u} n : SSet.{u}) ⊗ Δ[1]).obj d) (hp : p.1.1.1.1 = endSimplex d 0) :
    (contractEnds x ρ).app d p = X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x :=
  if_pos (congrArg (fun t => stdSimplex.asOrderHom t 0) hp)

/-- The cylinder on the ends at the second end. -/
theorem contractEnds_one {n : ℕ} (x : X _⦋0⦌) (ρ : Δ[n] ⟶ X) {d : SimplexCategoryᵒᵖ}
    (p : ((prismEnds.{u} n : SSet.{u}) ⊗ Δ[1]).obj d) (hp : p.1.1.1.1 = endSimplex d 1) :
    (contractEnds x ρ).app d p = ρ.app d ((toLastVertex n).app d (p.1.1.1.2, p.2)) :=
  if_neg fun e => (by decide : (1 : Fin 2) ≠ 0)
    ((congrArg (fun t => stdSimplex.asOrderHom t 0) hp).symm.trans e)

variable [Quasicategory X]

/-- Mapping spaces with small cells give small extensions from the boundary of the prism whose
first end is constant. -/
theorem hasSmallExtensions_prism {n : ℕ}
    (hcells : ∀ x y : X _⦋0⦌, HasSmallCells.{w} (homSpace X x y))
    (a : (prismBoundary.{u} n : SSet.{u}) ⟶ X) {x : X _⦋0⦌} (ρ : Δ[n] ⟶ X)
    (hx : ∀ d (q : (prismBoundary.{u} n : SSet.{u}).obj d), q.1.1 = endSimplex d 0 →
      a.app d q = X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x)
    (hρ : ∀ d (q : (prismBoundary.{u} n : SSet.{u}).obj d), q.1.1 = endSimplex d 1 →
      a.app d q = ρ.app d q.1.2) :
    HasSmallExtensions.{w} (prismBoundary.{u} n) a := by
  let y : X _⦋0⦌ := ρ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n))
  let ends : (prismBoundary.{u} n : SSet.{u}).Subcomplex := prismEnds n
  have hends : ∀ {d} (q : (prismBoundary.{u} n : SSet.{u}).obj d), q ∈ ends.obj d →
      ∃ i, q.1.1 = endSimplex d i := fun q hq => exists_eq_endSimplex_of_mem_boundary hq
  let g : (ends : SSet.{u}) ⊗ Δ[1] ⟶ X := contractEnds x ρ
  have hzero : ∀ (d : SimplexCategoryᵒᵖ) (b : (Δ[n] : SSet.{u}).obj d),
      (toLastVertex n).app d (b, endSimplex d 0) = b := fun d b =>
    stdSimplex.ext _ _ fun l => (if_pos rfl :
      (if stdSimplex.asOrderHom (endSimplex.{u} d 0) l = 0 then stdSimplex.asOrderHom b l
        else Fin.last n) = stdSimplex.asOrderHom b l)
  obtain ⟨G, hG, hG₀⟩ := exists_cylinder_zero ends
    (fun q => show q.1.1 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ by
      simp [boundary_obj_eq_univ]) g a (by
    ext d ⟨⟨⟨t, b⟩, hb⟩, hq⟩
    obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := hends ⟨(t, b), hb⟩ hq
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · change g.app d (⟨⟨(endSimplex d 0, b), hb⟩, hq⟩, endSimplex d 0) =
        a.app d ⟨(endSimplex d 0, b), hb⟩
      exact (contractEnds_zero x ρ _ rfl).trans (hx d ⟨(_, b), hb⟩ rfl).symm
    · change g.app d (⟨⟨(endSimplex d 1, b), hb⟩, hq⟩, endSimplex d 0) =
        a.app d ⟨(endSimplex d 1, b), hb⟩
      refine (contractEnds_one x ρ _ rfl).trans ?_
      exact (congrArg (ρ.app d) (hzero d b)).trans (hρ d ⟨(_, b), hb⟩ rfl).symm) fun m q hq => by
    refine ⟨x, (contractEnds_zero x ρ _ ?_).trans ?_⟩
    · refine stdSimplex.ext _ _ fun _ => ?_
      obtain ⟨i, hi⟩ := not_not.1 hq (0 : Fin 2)
      exact le_antisymm (hi ▸ (stdSimplex.asOrderHom q.1.1).monotone (Fin.zero_le i))
        (Fin.zero_le _)
    · exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map φ.op x)
        (Subsingleton.elim _ _)
  have hGA : ∀ d (q : (prismBoundary.{u} n : SSet.{u}).obj d) (hq : q ∈ ends.obj d)
      (s : (Δ[1] : SSet.{u}).obj d), G.app d (q, s) = g.app d (⟨q, hq⟩, s) :=
    fun d q hq s => congrArg (fun φ => φ.app d (⟨q, hq⟩, s)) hG
  have hmem : ∀ d (q : (prismBoundary.{u} n : SSet.{u}).obj d) (i : Fin 2),
      q.1.1 = endSimplex d i → q ∈ ends.obj d := fun d q i h =>
    show q.1.1 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d from h ▸ endSimplex_mem_boundary d i
  rw [← hG₀]
  refine HasSmallExtensions.of_cylinder (prismBoundary_vertices n) G ?_ ?_
    (hasSmallExtensions_prism_of_const (hcells x y) _ ?_ ?_)
  · intro m z hz
    refine ⟨x, (hGA _ _ (hmem _ _ 0 ?_) _).trans ((contractEnds_zero x ρ _ ?_).trans ?_)⟩
    · exact congrArg ((Δ[1] : SSet.{u}).map _) (congrArg Prod.fst (prism_vertices hz).1)
    · exact congrArg ((Δ[1] : SSet.{u}).map _) (congrArg Prod.fst (prism_vertices hz).1)
    · exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map φ.op x)
        (Subsingleton.elim _ _)
  · intro m z hz
    have hfst := congrArg Prod.fst (prism_vertices hz).2
    have hsnd := congrArg Prod.snd (prism_vertices hz).2
    refine nonempty_invStruct_of_eq (z := y) ((hGA _ _ (hmem _ _ 1 ?_) _).trans
      ((contractEnds_one x ρ _ ?_).trans ?_))
    · exact congrArg ((Δ[1] : SSet.{u}).map _) hfst
    · exact congrArg ((Δ[1] : SSet.{u}).map _) hfst
    · refine Eq.trans (congrArg (ρ.app _) (stdSimplex.ext _ _ fun l => ?_))
        (NatTrans.naturality_apply ρ (SimplexCategory.σ (0 : Fin 1)).op _)
      have hb := congrArg (fun v : (Δ[n] : SSet.{u}) _⦋0⦌ => stdSimplex.asOrderHom v 0) hsnd
      change (if _ = 0 then stdSimplex.asOrderHom z.2 (Fin.last (m + 1)) else Fin.last n) =
        Fin.last n
      split_ifs
      exacts [hb, rfl]
  · intro d q hq
    exact (hGA d q (hmem d q 0 hq) _).trans (contractEnds_zero x ρ _ hq)
  · intro d q hq
    refine (hGA d q (hmem d q 1 hq) _).trans
      ((contractEnds_one x ρ _ hq).trans ?_)
    refine Eq.trans (congrArg (ρ.app d) (stdSimplex.ext _ _ fun l => ?_))
      (NatTrans.naturality_apply ρ (SimplexCategory.const d.unop ⦋0⦌ 0).op _)
    change (if (1 : Fin 2) = 0 then stdSimplex.asOrderHom q.1.2 l else Fin.last n) = Fin.last n
    exact if_neg (by decide)

/-- A quasicategory whose mapping spaces have small cells has small fillers. -/
theorem hasSmallFillers_of_homSpace
    (hcells : ∀ x y : X _⦋0⦌, HasSmallCells.{w} (homSpace X x y)) : HasSmallFillers.{w} X := by
  intro n σ
  let x : X _⦋0⦌ := σ.app _ (boundaryVertex n 0)
  let r : Δ[1] ⊗ Δ[n] ⟶ (Δ[n + 1] : SSet.{u}) :=
    (Δ[1] ◁ stdSimplex.δ 0) ≫ fromFirstVertex (n + 1)
  have hr : Subcomplex.range ((prismBoundary.{u} n).ι ≫ r) ≤
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) := by
    rintro d _ ⟨⟨⟨t, b⟩, hb⟩, rfl⟩ hsurj
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hb with hb' | ht
    · refine hb' fun j => ?_
      obtain ⟨l, hl⟩ := hsurj j.succ
      refine ⟨l, ?_⟩
      change (if stdSimplex.asOrderHom t l = 0 then 0
        else Fin.succAbove 0 (stdSimplex.asOrderHom b l)) = j.succ at hl
      split_ifs at hl
      · exact absurd hl.symm (Fin.succ_ne_zero j)
      · exact Fin.succ_injective _ ((Fin.succAbove_zero_apply _).symm.trans hl)
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · obtain ⟨l, hl⟩ := hsurj (Fin.last (n + 1))
        change (if stdSimplex.asOrderHom (endSimplex.{u} d 0) l = 0 then (0 : Fin (n + 2))
          else Fin.succAbove 0 (stdSimplex.asOrderHom b l)) = Fin.last (n + 1) at hl
        exact Fin.last_pos.ne ((if_pos rfl).symm.trans hl)
      · obtain ⟨l, hl⟩ := hsurj 0
        change (if stdSimplex.asOrderHom (endSimplex.{u} d 1) l = 0 then (0 : Fin (n + 2))
          else Fin.succAbove 0 (stdSimplex.asOrderHom b l)) = 0 at hl
        exact Fin.succAbove_ne 0 _ ((if_neg (show (1 : Fin 2) ≠ 0 by decide)).symm.trans hl)
  let a : (prismBoundary.{u} n : SSet.{u}) ⟶ X := Subcomplex.lift _ hr ≫ σ
  let d₀ : Δ[n] ⟶ (∂Δ[n + 1] : SSet.{u}) := Subcomplex.lift (stdSimplex.δ 0) (by
    rintro d _ ⟨b, rfl⟩ hsurj
    obtain ⟨l, hl⟩ := hsurj 0
    exact Fin.succAbove_ne 0 _ hl)
  have hsmall : HasSmallExtensions.{w} (prismBoundary.{u} n) a := by
    refine hasSmallExtensions_prism hcells a (x := x) (d₀ ≫ σ) ?_ ?_
    · rintro d ⟨⟨t, b⟩, hb⟩ (rfl : t = endSimplex d 0)
      refine Eq.trans (congrArg (σ.app d) (Subtype.ext ?_))
        (NatTrans.naturality_apply σ (SimplexCategory.const d.unop ⦋0⦌ 0).op _)
      exact fromFirstVertex_zero _ d _
    · rintro d ⟨⟨t, b⟩, hb⟩ (rfl : t = endSimplex d 1)
      exact congrArg (σ.app d) (Subtype.ext (fromFirstVertex_one _ d _))
  refine HasSmallExtensions.of_injective (prismBoundary_vertices n) hsmall
    (fun τ _ => r ≫ τ) (fun τ hτ => ?_) fun τ τ' hτ hτ' hΦ => ?_
  · rw [← Category.assoc, ← Subcomplex.lift_ι ((prismBoundary.{u} n).ι ≫ r) hr, Category.assoc,
      hτ]
  obtain ⟨H, H₀, H₁, HA⟩ := hΦ
  have hf : ∀ d (b : (Δ[n + 1] : SSet.{u}).obj d) (hb : b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj d),
      τ.app d b = τ'.app d b := fun d b hb =>
    congrArg (fun φ => φ.app d ⟨b, hb⟩) (hτ.trans hτ'.symm)
  -- the part of the square on the boundary
  let pred : Δ[n + 1] ⟶ (Δ[n] : SSet.{u}) := stdSimplex.σ 0
  have hδσ : ∀ d (b : (Δ[n + 1] : SSet.{u}).obj d), (∀ l, stdSimplex.asOrderHom b l ≠ 0) →
      (stdSimplex.δ 0).app d (pred.app d b) = b := fun d b hb => stdSimplex.ext _ _ fun l => by
    change Fin.succAbove 0 (Fin.predAbove 0 (stdSimplex.asOrderHom b l)) = _
    rw [Fin.succAbove_zero_apply, Fin.predAbove_zero_of_ne_zero (hb l), Fin.succ_pred]
    rfl
  let GA : ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X :=
    { app := fun d => ↾fun q => if ∀ l, stdSimplex.asOrderHom q.1.1.1 l ≠ 0 then
          H.app d ((q.2, pred.app d q.1.1.1), q.1.2)
        else τ.app d ((fromFirstVertex (n + 1)).app d (q.2, q.1.1.1))
      naturality := fun d d' φ => by
        ext ⟨⟨⟨b, hb⟩, t⟩, s⟩
        change (if ∀ l, stdSimplex.asOrderHom b (φ.unop.toOrderHom l) ≠ 0 then
          H.app d' (((Δ[1] : SSet.{u}).map φ s, pred.app d' ((Δ[n + 1] : SSet.{u}).map φ b)),
            (Δ[1] : SSet.{u}).map φ t) else _) = X.map φ (if _ then _ else _)
        by_cases h : ∀ l, stdSimplex.asOrderHom b l ≠ 0
        · rw [if_pos fun l => h _, if_pos h, NatTrans.naturality_apply pred φ b]
          exact NatTrans.naturality_apply H φ (((s, pred.app d b), t) :
            ((Δ[1] ⊗ Δ[n]) ⊗ Δ[1] : SSet.{u}).obj d)
        rw [if_neg h]
        refine Eq.trans ?_ (NatTrans.naturality_apply τ φ _)
        refine Eq.trans ?_ (congrArg (τ.app d') (NatTrans.naturality_apply (fromFirstVertex (n + 1)) φ
          ((s, b) : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).obj d)))
        by_cases h' : ∀ l, stdSimplex.asOrderHom b (φ.unop.toOrderHom l) ≠ 0
        · rw [if_pos h']
          have hbd : pred.app d' ((Δ[n + 1] : SSet.{u}).map φ b) ∈
              (∂Δ[n] : Subcomplex.{u} _).obj d' := fun hsurj => by
            obtain ⟨j, hj⟩ : ∃ j, ∀ l, stdSimplex.asOrderHom b l ≠ j :=
              (not_forall.1 hb).imp fun j hj l e => hj ⟨l, e⟩
            push Not at h
            obtain ⟨l₀, hl₀⟩ := h
            have hj0 : j ≠ 0 := fun e => hj l₀ (hl₀.trans e.symm)
            obtain ⟨l, hl⟩ := hsurj (Fin.predAbove 0 j)
            refine hj (φ.unop.toOrderHom l) ?_
            change Fin.predAbove 0 (stdSimplex.asOrderHom b (φ.unop.toOrderHom l)) = _ at hl
            rw [Fin.predAbove_zero_of_ne_zero (h' l), Fin.predAbove_zero_of_ne_zero hj0] at hl
            exact Fin.pred_inj.1 hl
          refine Eq.trans (congrArg (fun ψ => ψ.app d'
            (⟨((Δ[1] : SSet.{u}).map φ s, pred.app d' ((Δ[n + 1] : SSet.{u}).map φ b)),
              (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hbd)⟩,
              (Δ[1] : SSet.{u}).map φ t)) HA) ?_
          exact congrArg (fun v => τ.app d' ((fromFirstVertex (n + 1)).app d'
            ((Δ[1] : SSet.{u}).map φ s, v))) (hδσ d' _ h')
        · rw [if_neg h']
          rfl }
  obtain ⟨L, hLA, hL₀, hL₁, -⟩ := exists_square_zero
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) GA
    (lift (snd _ _) (fst _ _) ≫ fromFirstVertex (n + 1) ≫ τ)
    (lift (snd _ _) (fst _ _) ≫ fromFirstVertex (n + 1) ≫ τ')
    (SSet.const x) (by
      ext d ⟨⟨b, hb⟩, s⟩
      change (if _ then _ else _) = τ.app d ((fromFirstVertex (n + 1)).app d (s, b))
      split_ifs with h
      · refine (congrArg (fun φ => φ.app d (s, pred.app d b)) H₀).trans ?_
        exact congrArg (fun v => τ.app d ((fromFirstVertex (n + 1)).app d (s, v))) (hδσ d b h)
      · rfl)
    (by
      ext d ⟨⟨b, hb⟩, s⟩
      change (if _ then _ else _) = τ'.app d ((fromFirstVertex (n + 1)).app d (s, b))
      split_ifs with h
      · refine (congrArg (fun φ => φ.app d (s, pred.app d b)) H₁).trans ?_
        exact congrArg (fun v => τ'.app d ((fromFirstVertex (n + 1)).app d (s, v))) (hδσ d b h)
      · refine hf d _ fun hsurj => ?_
        obtain ⟨j, hj⟩ : ∃ j, ∀ l, stdSimplex.asOrderHom b l ≠ j :=
          (not_forall.1 hb).imp fun j hj l e => hj ⟨l, e⟩
        push Not at h
        obtain ⟨l₀, hl₀⟩ := h
        obtain ⟨l, hl⟩ := hsurj j
        change (if stdSimplex.asOrderHom s l = 0 then 0 else stdSimplex.asOrderHom b l) = j at hl
        split_ifs at hl
        exacts [hj l₀ (hl₀.trans hl), hj l hl])
    (by
      ext d ⟨⟨b, hb⟩, t⟩
      change (if _ then _ else _) = X.map _ x
      split_ifs with h
      · refine (congrArg (fun ψ => ψ.app d (⟨(endSimplex d 0, pred.app d b),
          endSimplex_mem_prismBoundary n d 0 _⟩, t)) HA).trans ?_
        refine Eq.trans (congrArg (τ.app d) (fromFirstVertex_zero _ d _)) ?_
        exact (NatTrans.naturality_apply τ _ _).trans
          (congrArg _ (congrArg (fun φ => φ.app _ (boundaryVertex n 0)) hτ))
      · refine Eq.trans (congrArg (τ.app d) (fromFirstVertex_zero _ d _)) ?_
        exact (NatTrans.naturality_apply τ _ _).trans
          (congrArg _ (congrArg (fun φ => φ.app _ (boundaryVertex n 0)) hτ)))
    (by
      ext d b
      change X.map _ x = τ.app d ((fromFirstVertex (n + 1)).app d (endSimplex d 0, b))
      rw [fromFirstVertex_zero]
      exact ((NatTrans.naturality_apply τ _ _).trans
        (congrArg _ (congrArg (fun φ => φ.app _ (boundaryVertex n 0)) hτ))).symm)
    (by
      ext d b
      change X.map _ x = τ'.app d ((fromFirstVertex (n + 1)).app d (endSimplex d 0, b))
      rw [fromFirstVertex_zero]
      exact ((NatTrans.naturality_apply τ' _ _).trans
        (congrArg _ (congrArg (fun φ => φ.app _ (boundaryVertex n 0)) hτ'))).symm)
    fun m b hb => ⟨x, by
      obtain ⟨i, hi⟩ := not_not.1 hb 0
      refine Eq.trans ?_ (congrArg (X.map (SimplexCategory.σ (0 : Fin 1)).op)
        (congrArg (fun φ => φ.app _ (boundaryVertex n 0)) hτ))
      refine Eq.trans ?_ (NatTrans.naturality_apply τ (SimplexCategory.σ (0 : Fin 1)).op _)
      refine congrArg (τ.app _) (stdSimplex.ext _ _ fun l => ?_)
      change (if _ = 0 then (0 : Fin (n + 2)) else stdSimplex.asOrderHom b 0) = 0
      split_ifs
      · rfl
      · exact le_antisymm (hi ▸ (stdSimplex.asOrderHom b).monotone (Fin.zero_le i))
          (Fin.zero_le _)⟩
  refine ⟨ι₁ ≫ L, ?_, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hL₀]
    ext d b
    exact congrArg (τ.app d) (fromFirstVertex_one _ d b)
  · rw [← ι₁_comp_assoc, hL₁]
    ext d b
    exact congrArg (τ'.app d) (fromFirstVertex_one _ d b)
  · rw [← ι₁_comp_assoc, hLA]
    ext d ⟨⟨b, hb⟩, t⟩
    change (if _ then _ else _) = τ.app d b
    split_ifs with h
    · refine (congrArg (fun ψ => ψ.app d (⟨(endSimplex d 1, pred.app d b),
        endSimplex_mem_prismBoundary n d 1 _⟩, t)) HA).trans ?_
      refine Eq.trans (congrArg (τ.app d) (fromFirstVertex_one _ d _)) ?_
      exact congrArg (τ.app d) (hδσ d b h)
    · exact congrArg (τ.app d) (fromFirstVertex_one _ d b)

end InfinityCat
