import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianThree
import Canon.Lemmas.InfinityCat.CompletionLifting
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Classes of edges in the fibre at the end of a coCartesian edge

Two edges of a fibre that become homotopic after composition with a coCartesian edge differ by an
automorphism of the end of that edge in the fibre: a homotopy in the total space lies over a loop of
the base, which acts on the fibre.

## Main results

* `InfinityCat.IsCoCartesianEdge.exists_compStruct_of_homMk`: factorisations through coCartesian
  edges.
* `InfinityCat.exists_edge_fibre`: edges over the class of an identity.
* `InfinityCat.IsCoCartesianEdge.exists_iso_fibre`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- An edge over the constant one lies in the fibre. -/
theorem edge_mem_fibre_of_eq {s : S _⦋0⦌} {x : X _⦋1⦌} (h : p.app _ x = S.σ 0 s) :
    x ∈ (fibre p s).obj (op ⦋1⦌) :=
  (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨SimplexCategory.σ 0, h.symm⟩

/-- An edge of the fibre lies over the constant one. -/
theorem fibre_edge_eq {s : S _⦋0⦌} (x : (fibre p s : SSet.{u}) _⦋1⦌) :
    p.app _ x.1 = S.σ 0 s := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff s _).1 x.2
  obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
  exact hf.symm

/-- A triangle over the constant one lies in the fibre. -/
theorem triangle_mem_fibre_of_eq {s : S _⦋0⦌} {x : X _⦋2⦌} (h : p.app _ x = S.σ 1 (S.σ 0 s)) :
    x ∈ (fibre p s).obj (op ⦋2⦌) :=
  (Subcomplex.mem_ofSimplex_obj_iff s _).2
    ⟨SimplexCategory.σ 1 ≫ SimplexCategory.σ 0, (Functor.map_comp_apply S _ _ s).trans h.symm⟩

/-- Edges factor through coCartesian edges as their classes in the base do. -/
theorem IsCoCartesianEdge.exists_compStruct_of_homMk [Quasicategory S] {x x' z : X _⦋0⦌}
    {E : Edge x x'} (hE : IsCoCartesianEdge p E.edge) (γ : Edge x z)
    (k : Edge (p.app _ x') (p.app _ z))
    (h : HomotopyCategory.homMk (E.map p).toTruncated ≫ HomotopyCategory.homMk k.toTruncated =
      HomotopyCategory.homMk (γ.map p).toTruncated) :
    ∃ γ' : Edge x' z, γ'.map p = k ∧ Nonempty (Edge.CompStruct E γ' γ) := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  obtain ⟨g, hg₂, hg₁, hg⟩ := hE.exists_two_simplex γ.edge (γ.src_eq.trans E.src_eq.symm) s.simplex
    s.d₂ s.d₁
  refine ⟨Edge.mk (X.δ 0 g) ?_ ?_, Edge.ext ?_, ⟨Edge.CompStruct.mk g hg₂ rfl hg₁⟩⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) g).symm.trans
      ((congrArg (X.δ 0) hg₂).trans E.tgt_eq)
  · exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) g).trans
      ((congrArg (X.δ 0) hg₁).trans γ.tgt_eq)
  · exact (δ_naturality_apply p 0 g).trans ((congrArg (S.δ 0) hg).trans s.d₀)

/-- The class of a degenerate edge is an identity. -/
theorem homMk_edge_id (x : X _⦋0⦌) :
    HomotopyCategory.homMk (Edge.id x).toTruncated = 𝟙 (hoObj x) :=
  HomotopyCategory.homMk_id _

/-- The identity in the base, between the images of two objects of a fibre. -/
def baseEdge {s : S _⦋0⦌} (x y : (fibre p s : SSet.{u}) _⦋0⦌) :
    Edge (p.app _ x.1) (p.app _ y.1) :=
  Edge.mk (S.σ 0 s) ((δ_comp_σ_succ_apply (n := 0) 0 s).trans
    ((vertex_mem_fibre_iff p s _).1 x.2).symm) ((δ_comp_σ_self_apply (n := 0) 0 s).trans
      ((vertex_mem_fibre_iff p s _).1 y.2).symm)

/-- It is the identity, up to the equalities of the images. -/
theorem homMk_baseEdge_comp {s : S _⦋0⦌} (x y : (fibre p s : SSet.{u}) _⦋0⦌) :
    HomotopyCategory.homMk (baseEdge x y).toTruncated ≫
        eqToHom (congrArg hoObj ((vertex_mem_fibre_iff p s _).1 y.2)) =
      eqToHom (congrArg hoObj ((vertex_mem_fibre_iff p s _).1 x.2)) := by
  have key {a b : S _⦋0⦌} (ha : a = s) (hb : b = s) (e : Edge a b) (he : e.edge = S.σ 0 s) :
      HomotopyCategory.homMk e.toTruncated ≫ eqToHom (congrArg hoObj hb) =
        eqToHom (congrArg hoObj ha) := by
    subst ha hb
    obtain rfl : e = Edge.id b := Edge.ext he
    exact (Category.comp_id _).trans (homMk_edge_id b)
  exact key ((vertex_mem_fibre_iff p s _).1 x.2) ((vertex_mem_fibre_iff p s _).1 y.2)
    (baseEdge x y) rfl

/-- Edges of the fibre lie over the identity. -/
theorem map_fibre_edge {s : S _⦋0⦌} {x y : (fibre p s : SSet.{u}) _⦋0⦌} (v : Edge x y) :
    (v.map (fibre p s).ι).map p = baseEdge x y :=
  Edge.ext (fibre_edge_eq v.edge)

/-- An edge over the class of the identity is homotopic to one in the fibre. -/
theorem exists_edge_fibre [Quasicategory S] (hp : IsCoCartesianFibration p) {s : S _⦋0⦌}
    {x y : (fibre p s : SSet.{u}) _⦋0⦌} (e : Edge x.1 y.1)
    (h : HomotopyCategory.homMk (baseEdge x y).toTruncated =
      HomotopyCategory.homMk (e.map p).toTruncated) :
    ∃ v : Edge x y, HomotopyCategory.homMk (v.map (fibre p s).ι).toTruncated =
      HomotopyCategory.homMk e.toTruncated := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨γ, hγ, ⟨t⟩⟩ := IsCoCartesianEdge.exists_compStruct_of_homMk (E := Edge.id x.1)
    (Straightening.isCoCartesianEdge_degenerateEdge hp x.1) e (baseEdge x y) (by
      have h₀ : (Edge.id x.1).map p = Edge.id (p.app _ x.1) :=
        Edge.ext (σ_naturality_apply p 0 x.1)
      rw [h₀, ← h]
      rw [homMk_edge_id]
      exact Category.id_comp _)
  refine ⟨Edge.mk ⟨γ.edge, edge_mem_fibre_of_eq (congrArg Edge.edge hγ)⟩ (Subtype.ext γ.src_eq)
    (Subtype.ext γ.tgt_eq), ?_⟩
  have ht := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩
  rw [homMk_edge_id] at ht
  exact (Category.id_comp _).symm.trans ht

/-- **Edges of a fibre with homotopic composites** with a coCartesian edge differ by an
automorphism. -/
theorem IsCoCartesianEdge.exists_iso_fibre [Quasicategory S] (hp : InnerFibration p) {s : S _⦋0⦌}
    {x : X _⦋0⦌} {c d : (fibre p s : SSet.{u}) _⦋0⦌} {κ : Edge x c.1}
    (hκ : IsCoCartesianEdge p κ.edge)
    {b b' : HomotopyCategory.mk (V := (truncation 2).obj (fibre p s : SSet.{u})) c ⟶
      HomotopyCategory.mk d}
    (h : HomotopyCategory.homMk κ.toTruncated ≫ (mapHo (fibre p s).ι).map b =
      HomotopyCategory.homMk κ.toTruncated ≫ (mapHo (fibre p s).ι).map b') :
    ∃ γ : HomotopyCategory.mk (V := (truncation 2).obj (fibre p s : SSet.{u})) c ≅
      HomotopyCategory.mk c, γ.hom ≫ b = b' := by
  have := hp
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory (fibre p s : SSet.{u}) := quasicategory_fibre p s
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq b
  obtain ⟨b', rfl⟩ := TwoCells.exists_homMk_eq b'
  let ι := (fibre p s).ι
  have hu : S.δ 0 (p.app _ κ.edge) = s := by
    rw [← δ_naturality_apply, κ.tgt_eq]
    exact (vertex_mem_fibre_iff p s _).1 c.2
  obtain ⟨t, ht₂, ht₀, ht⟩ := exists_triangle_over p κ.edge b.edge.1
    (κ.tgt_eq.trans (congrArg Subtype.val b.src_eq).symm) (S.σ 1 (p.app _ κ.edge))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans
      ((congrArg (S.σ 0) hu).trans (fibre_edge_eq b.edge).symm))
  let e : Edge x d.1 := Edge.mk (X.δ 1 t)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm.trans
      ((congrArg (X.δ 1) ht₂).trans κ.src_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) t).symm.trans
      ((congrArg (X.δ 0) ht₀).trans (congrArg Subtype.val b.tgt_eq)))
  let st : Edge.CompStruct κ (b.map ι) e := Edge.CompStruct.mk t ht₂ ht₀ rfl
  obtain ⟨t'⟩ := (TwoCells.nonempty_compStruct_iff κ (b'.map ι) e).2
    (h.symm.trans (HomotopyCategory.homMk_comp_homMk st.toTruncated))
  have he : p.app _ e.edge = p.app _ κ.edge := by
    change p.app _ (X.δ 1 t) = _
    rw [δ_naturality_apply, ht]
    exact δ_comp_σ_self_apply 1 _
  obtain ⟨g, hg₂, hg₁, hg⟩ := hκ.exists_two_simplex κ.edge rfl (p.app _ t'.simplex)
    (by rw [← δ_naturality_apply, t'.d₂]) (by rw [← δ_naturality_apply, t'.d₁]; exact he)
  have hτ₀ : S.δ 0 (p.app _ t'.simplex) = S.σ 0 s := by
    rw [← δ_naturality_apply, t'.d₀]
    exact fibre_edge_eq b'.edge
  have hγ : p.app _ (X.δ 0 g) = S.σ 0 s := by
    rw [δ_naturality_apply, hg, hτ₀]
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, hρ⟩ := hκ.exists_three_simplex t t'.simplex g hg₂
    (t'.d₂.trans hg₂.symm) (ht₂.trans hg₁.symm) t'.d₁.symm (S.σ 2 (p.app _ t'.simplex))
    ((δ_comp_σ_of_le_apply (i := 1) (j := 1) le_rfl _).trans ((congrArg (S.σ 1)
      (by rw [← δ_naturality_apply, t'.d₁]; exact he)).trans ht.symm))
    (δ_comp_σ_self_apply 2 _) ((δ_comp_σ_succ_apply 2 _).trans hg.symm)
  have hρ₀ : X.δ 0 ρ ∈ (fibre p s).obj (op ⦋2⦌) := triangle_mem_fibre_of_eq (by
    rw [δ_naturality_apply, hρ]
    exact (δ_comp_σ_of_le_apply (i := 0) (j := 1) (Fin.zero_le _) _).trans
      (congrArg (S.σ 1) hτ₀))
  let γ : Edge c c := Edge.mk ⟨X.δ 0 g, edge_mem_fibre_of_eq hγ⟩
    (Subtype.ext ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) g).symm.trans
      ((congrArg (X.δ 0) hg₂).trans κ.tgt_eq)))
    (Subtype.ext ((δ_comp_δ_self_apply (i := (0 : Fin 2)) g).trans
      ((congrArg (X.δ 0) hg₁).trans κ.tgt_eq)))
  let w : Edge.CompStruct γ b b' := Edge.CompStruct.mk ⟨X.δ 0 ρ, hρ₀⟩
    (Subtype.ext ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 2) (Fin.zero_le _) ρ).symm.trans
      (congrArg (X.δ 0) hρ₃)))
    (Subtype.ext ((δ_comp_δ_self_apply (i := (0 : Fin 3)) ρ).trans
      ((congrArg (X.δ 0) hρ₁).trans ht₀)))
    (Subtype.ext ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (Fin.zero_le _) ρ).symm.trans
      ((congrArg (X.δ 0) hρ₂).trans t'.d₀)))
  obtain ⟨i⟩ := IsCoCartesianEdge.invStruct_fibre γ
    (IsCoCartesianEdge.second_of_triangle hp g (by rw [hg₂]; exact hκ) (by rw [hg₁]; exact hκ))
  have := isIso_homMk_of_invStruct i
  exact ⟨asIso (HomotopyCategory.homMk γ.toTruncated),
    HomotopyCategory.homMk_comp_homMk w.toTruncated⟩

end InfinityCat

end
