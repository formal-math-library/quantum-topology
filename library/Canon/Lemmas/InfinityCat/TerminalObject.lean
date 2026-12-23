import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Existence of final vertices

Let `E` be a quasicategory with colimits of boundaries of simplices, `w` a vertex that receives
an edge from every vertex, and `j : K ⟶ E` a diagram constant at `w` on vertices, with a vertex
`k₀`, such that every transformation from `j` to the constant diagram at `w` is homotopic, with
fixed ends, to the image of a homotopy from the identity of `K` to the constant map at `k₀`
(this holds when `j` is a small model of the full subcategory on `w`).  Then the colimit of `j`
is strongly final.

Indeed, whiskering the colimit cocone with the homotopy that a given edge `a` from the colimit to
`w` makes shows that `a` followed by the leg at `k₀` is the identity in the homotopy category.
A boundary with last vertex at the colimit `u` then has a transformation to the constant diagram
at `u`, through its own colimit, whose component at the last vertex is invertible, and this
transformation extends backwards to the simplex.

The argument is that of Nguyen, Raptis and Schrade, *Adjoint functor theorems for
∞-categories*.

## Main results

* `InfinityCat.exists_edge_colimit`: a diagram carried by a transformation into `j` has an edge
  from its colimit to that of `j`.
* `InfinityCat.homMk_comp_homMk_eq_id`: maps to `w` split the leg.
* `InfinityCat.isStronglyFinal_of_weaklyFinal`: the colimit of `j` is strongly final.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls component)
open SSet.Truncated (HomotopyCategory)

variable {E K : SSet.{u}} [Quasicategory E]

omit [Quasicategory E] in
/-- The component of the homotopy of an edge is that edge. -/
theorem component_constEdge_edge {x z : E _⦋0⦌} (a : Edge x z) (k : K _⦋0⦌) :
    (component (constEdge K a) (ι₀_constEdge a) (ι₁_constEdge a) k).edge = a.edge := by
  change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ snd K Δ[1] ≫
    SSet.yonedaEquiv.symm a.edge) = a.edge
  rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- A diagram with a transformation to one that factors through `j` has an edge from its colimit
to that of `j`. -/
theorem exists_edge_colimit {L : SSet.{u}} {j : K ⟶ E} {P : K ⊗ Δ[1] ⟶ E} {u : E _⦋0⦌}
    (hP₀ : ι₀ ≫ P = j) (hP₁ : ι₁ ≫ P = SSet.const u) {h : L ⊗ Δ[1] ⟶ E} {x : E _⦋0⦌}
    (hh : IsColimitCocone h x) (g : L ⟶ K) (H : L ⊗ Δ[1] ⟶ E) (hH₀ : ι₀ ≫ H = ι₀ ≫ h)
    (hH₁ : ι₁ ≫ H = g ≫ j) : Nonempty (Edge x u) := by
  have hQ₀ : ι₀ ≫ (g ▷ Δ[1]) ≫ P = g ≫ j := by rw [ι₀_comp_assoc, hP₀]
  have hQ₁ : ι₁ ≫ (g ▷ Δ[1]) ≫ P = SSet.const u := by rw [ι₁_comp_assoc, hP₁, comp_const]
  obtain ⟨hx, -⟩ := id hh
  obtain ⟨a, -⟩ := hh.exists_cls_comp_constCls_eq rfl hx
    (cls H hH₀ hH₁ ≫ cls ((g ▷ Δ[1]) ≫ P) hQ₀ hQ₁)
  exact ⟨a⟩

variable {j : K ⟶ E} {w u : E _⦋0⦌} {k₀ : K _⦋0⦌} {P : K ⊗ Δ[1] ⟶ E}

/-- An edge `a` from the colimit `u` to `w` followed by the leg of the colimit at `k₀` is the
identity of `u` in the homotopy category. -/
theorem homMk_comp_homMk_eq_id (hP : IsColimitCocone P u) (hP₀ : ι₀ ≫ P = j)
    (hP₁ : ι₁ ≫ P = SSet.const u) (hk₀ : j.app _ k₀ = w)
    (hdef : ∀ q : K ⊗ Δ[1] ⟶ E, ι₀ ≫ q = j → ι₁ ≫ q = SSet.const w →
      ∃ (Q : K ⊗ Δ[1] ⟶ K) (H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ E),
        ι₀ ≫ Q = 𝟙 K ∧ ι₁ ≫ Q = SSet.const k₀ ∧ ι₀ ≫ H = q ∧ ι₁ ≫ H = Q ≫ j ∧
          (ι₀ ▷ Δ[1]) ≫ H = fst K Δ[1] ≫ j ∧ (ι₁ ▷ Δ[1]) ≫ H = fst K Δ[1] ≫ SSet.const w)
    (a : Edge u w) (l : Edge w u) (hl : l.edge = (component P hP₀ hP₁ k₀).edge) :
    HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk l.toTruncated = 𝟙 _ := by
  obtain ⟨q, q₀, q₁, hq⟩ := MapEdge.exists_cls_eq (cls P hP₀ hP₁ ≫ constCls K a)
  obtain ⟨Q, H, Q₀, Q₁, H₀, H₁, Hs, Ht⟩ := hdef q q₀ q₁
  have r₀ : ι₀ ≫ Q ≫ j = j := by rw [← Category.assoc, Q₀, Category.id_comp]
  have r₁ : ι₁ ≫ Q ≫ j = SSet.const w := by rw [← Category.assoc, Q₁, const_comp, hk₀]
  have e₁ : cls q q₀ q₁ = cls (Q ≫ j) r₀ r₁ := by
    have h := MapEdge.cls_square H q (fst K Δ[1] ≫ SSet.const w) (fst K Δ[1] ≫ j) (Q ≫ j)
      q₀ q₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) r₀ r₁
      H₀ Ht Hs H₁
    rwa [MapEdge.cls_fst, MapEdge.cls_fst, Category.comp_id, Category.id_comp] at h
  have hleg : (ι₁ ▷ Δ[1]) ≫ (Q ▷ Δ[1]) ≫ P = constEdge K l := by
    have e : (SSet.const k₀ : K ⟶ K) ▷ Δ[1] = snd K Δ[1] ≫ lift (SSet.const k₀) (𝟙 Δ[1]) := by
      ext : 1 <;> simp
    rw [← comp_whiskerRight_assoc, Q₁, e, Category.assoc, constEdge, hl]
    exact congrArg (snd K Δ[1] ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _).symm
  have e₂ : cls (Q ≫ j) r₀ r₁ ≫ constCls K l = cls P hP₀ hP₁ := by
    have h := MapEdge.cls_square ((Q ▷ Δ[1]) ≫ P) (Q ≫ j) (constEdge K l) P
      (fst K Δ[1] ≫ SSet.const u) r₀ r₁ (ι₀_constEdge l) (ι₁_constEdge l) hP₀ hP₁
      (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (by rw [ι₀_comp_assoc, hP₀]) hleg
      (by rw [← comp_whiskerRight_assoc, Q₀, id_whiskerRight, Category.id_comp])
      (by rw [ι₁_comp_assoc, hP₁, comp_const, comp_const])
    rwa [MapEdge.cls_fst, Category.comp_id] at h
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk l.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a l c).2 hc.symm
  refine hc.symm.trans ((hP.homMk_eq_of_cls_comp_eq hP₀ hP₁ c (Edge.id u) ?_).trans
    (HomotopyCategory.homMk_id _))
  rw [constCls_id, Category.comp_id, ← constCls_comp s, ← Category.assoc, ← hq, e₁, e₂]

/-- **Existence of final vertices.**  If `E` has colimits of boundaries, every vertex has an edge
to `w`, and transformations from `j` to `w` deform into `K`, the colimit of `j` is strongly
final. -/
theorem isStronglyFinal_of_weaklyFinal
    (hE : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) E)
    (hw : ∀ x : E _⦋0⦌, Nonempty (Edge x w)) (hP : IsColimitCocone P u) (hP₀ : ι₀ ≫ P = j)
    (hP₁ : ι₁ ≫ P = SSet.const u) (hk₀ : j.app _ k₀ = w)
    (hdef : ∀ q : K ⊗ Δ[1] ⟶ E, ι₀ ≫ q = j → ι₁ ≫ q = SSet.const w →
      ∃ (Q : K ⊗ Δ[1] ⟶ K) (H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ E),
        ι₀ ≫ Q = 𝟙 K ∧ ι₁ ≫ Q = SSet.const k₀ ∧ ι₀ ≫ H = q ∧ ι₁ ≫ H = Q ≫ j ∧
          (ι₀ ▷ Δ[1]) ≫ H = fst K Δ[1] ≫ j ∧ (ι₁ ▷ Δ[1]) ≫ H = fst K Δ[1] ≫ SSet.const w) :
    IsStronglyFinal u := by
  intro n σ hσ
  obtain ⟨h, v, h₀, hh⟩ := hE n σ
  obtain ⟨h₁, -⟩ := id hh
  obtain ⟨b⟩ := hw v
  let l : Edge w u := (component P hP₀ hP₁ k₀).ofEq hk₀ (InitialVertex.const_app_zero u k₀)
  obtain ⟨G₁, g₀, g₁, hG₁⟩ := MapEdge.exists_cls_eq (cls h h₀ h₁ ≫ constCls _ b)
  obtain ⟨G, G₀, G₁', hG⟩ := MapEdge.exists_cls_eq (cls G₁ g₀ g₁ ≫ constCls _ l)
  let last := boundaryVertex.{u} n (Fin.last (n + 1))
  let a : Edge u w := (component G₁ g₀ g₁ last).ofEq hσ (InitialVertex.const_app_zero w last)
  let e : Edge u u := (component G G₀ G₁' last).ofEq hσ (InitialVertex.const_app_zero u last)
  obtain ⟨σ', s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hG.symm
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := g₀) (a₁ := g₁)
    (b₀ := ι₀_constEdge l) (b₁ := ι₁_constEdge l) (c₀ := G₀) (c₁ := G₁') s₂ s₀ s₁ last
  let s' : Edge.CompStruct a l e := s.ofEq rfl (component_constEdge_edge l last) rfl
  have he : HomotopyCategory.homMk e.toTruncated = 𝟙 _ :=
    (HomotopyCategory.homMk_comp_homMk s'.toTruncated).symm.trans
      (homMk_comp_homMk_eq_id hP hP₀ hP₁ hk₀ hdef a l rfl)
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e (by rw [he]; infer_instance)
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ x : (Δ[n + 1] : SSet.{u}) _⦋0⦌, x ∈ A.obj (op ⦋0⦌) := fun x => by
    change x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨φ, hφ, -⟩ := exists_cylinder_extension A hA G (SSet.const u)
    (G₁'.trans (comp_const _ _).symm) fun m c _ hc => by
      refine ⟨I.ofEq (congrArg (fun k => (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)))
        (Subtype.ext (stdSimplex.ext _ _ fun _ => ?_)))⟩
      have hs : Function.Surjective (stdSimplex.asOrderHom c) := by
        by_contra h
        exact hc h
      obtain ⟨i, hi⟩ := hs (Fin.last (n + 1))
      exact le_antisymm
        (hi.symm.le.trans ((stdSimplex.asOrderHom c).monotone (Fin.le_last i))) (Fin.le_last _)
  refine ⟨ι₀ ≫ φ, ?_⟩
  rw [← G₀, ← hφ, ← Category.assoc, ← Category.assoc]
  rfl

end InfinityCat
