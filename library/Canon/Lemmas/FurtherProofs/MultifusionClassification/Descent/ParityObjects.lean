import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.ParityQuotient
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.SplitMonads
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.TrivialParity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Turn

/-!
# Coherent sections over the orbits of an involution

Let an involution `τ` of the identity functor of `P` act without fixed points on the morphisms. Then
every coherent section over `P` is a summand of one over the orbits.

## Main results

* `TwoDiagram.exists_section_of_parity`: a coherent section with a trivial parity comes from the
  orbits;
* `TwoDiagram.exists_section_of_orbits`: every coherent section is a summand of one over the orbits.
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion TensorCat

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp)
open MultifusionClassification hiding arr cell

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {τ : IdInvolution P}

namespace TwoDiagram

variable (D : TwoDiagram.{w, u} k (Orbits τ))

theorem actsTrivially_restrict : (D.restrict (Orbits.proj τ)).ActsTrivially τ := fun p _ _ _ _ η =>
  (D.heq_act₂_congr (Orbits.proj_map_app τ p) η).trans (heq_act₂_id η)

variable {D} {x : (D.restrict (Orbits.proj τ)).Section}

variable (x) in
/-- The comparisons along representatives of the orbits. -/
noncomputable def orbitMap {p q : P} (φ : (Orbits.proj τ).obj p ⟶ (Orbits.proj τ).obj q) :
    D.onObj φ (x.obj p) ⟶ x.obj q :=
  eqToHom (congrArg (fun u => D.onObj u (x.obj p)) ((Orbits.proj τ).map_preimage φ).symm) ≫
    x.map ((Orbits.proj τ).preimage φ)

variable (hτ : ∀ {p q : P} (u : p ⟶ q), u ≫ τ.app q ≠ u)
  (t : x.parity D.actsTrivially_restrict ≅ 𝟙 x)
  (ht : x.parity D.actsTrivially_restrict ◁ t.hom ≫ (ρ_ _).hom ≫ t.hom =
    (x.parityComp D.actsTrivially_restrict).hom)

include hτ ht

/-- All comparisons are isomorphic to those along representatives, compatibly. -/
theorem exists_iso_orbitMap : ∃ S : ∀ {p q : P} (u : p ⟶ q),
    x.map u ≅ orbitMap x ((Orbits.proj τ).map u), ∀ {p q : P} (u : p ⟶ q),
      cell (S (u ≫ τ.app q)).hom = cell (Section.orbitIso t u).hom * cell (S u).hom := by
  let l {p q : P} (φ : (Orbits.proj τ).obj p ⟶ (Orbits.proj τ).obj q) : p ⟶ q :=
    (Orbits.proj τ).preimage φ
  have hl {p q : P} (φ : (Orbits.proj τ).obj p ⟶ (Orbits.proj τ).obj q) :
      (Orbits.proj τ).map (l φ) = φ := (Orbits.proj τ).map_preimage φ
  have hm {p q : P} (φ : (Orbits.proj τ).obj p ⟶ (Orbits.proj τ).obj q) :
      arr (orbitMap x φ) = arr (x.map (l φ)) := arr_eqToHom_comp _ _
  have hu {p q : P} (u : p ⟶ q) (h : u ≠ l ((Orbits.proj τ).map u)) :
      u = l ((Orbits.proj τ).map u) ≫ τ.app q :=
    ((Orbits.proj_map_eq_iff τ _ _).1 (hl ((Orbits.proj τ).map u)).symm).resolve_left h
  have hS {p q : P} (u : p ⟶ q) : ∃ S : x.map u ≅ orbitMap x ((Orbits.proj τ).map u),
      (u = l ((Orbits.proj τ).map u) → cell S.hom = 1) ∧
        (u ≠ l ((Orbits.proj τ).map u) →
          cell S.hom = cell (Section.orbitIso t (l ((Orbits.proj τ).map u))).hom) := by
    by_cases h : u = l ((Orbits.proj τ).map u)
    · exact ⟨castIso rfl ((hm _).trans (x.arr_map_congr h.symm)) (Iso.refl (x.map u)),
        fun _ => (cell_castIso _ _ _).trans (cell_id _), fun h' => (h' h).elim⟩
    · exact ⟨castIso ((x.arr_map_congr (hu u h)).trans (arr_eqToHom_comp _ _).symm) (hm _)
        (Section.orbitIso t (l ((Orbits.proj τ).map u))), fun h' => (h h').elim,
          fun _ => cell_castIso _ _ _⟩
  choose S hS₁ hS₂ using @hS
  refine ⟨S, fun {p q} u => ?_⟩
  have h₀ : (Orbits.proj τ).map (u ≫ τ.app q) = (Orbits.proj τ).map u :=
    (Orbits.proj_map_eq_iff τ _ _).2 (.inr rfl)
  by_cases h : u = l ((Orbits.proj τ).map u)
  · rw [hS₁ u h, mul_one, hS₂, h₀, ← h]
    rw [h₀, ← h]
    exact hτ u
  · have h₁ {v : p ⟶ q} (h : u = v) :
        cell (Section.orbitIso t u).hom = cell (Section.orbitIso t v).hom := by
      subst h; rfl
    rw [hS₂ u h, h₁ (hu u h), Section.cell_orbitIso_mul t _ ht]
    have h₂ (v : p ⟶ q) : (v ≫ τ.app q) ≫ τ.app q = v := by
      rw [Category.assoc, τ.square, Category.comp_id]
    exact hS₁ _ (((congrArg (fun v => v ≫ τ.app q) (hu u h)).trans (h₂ _)).trans
      (congrArg l h₀.symm))

/-- **A coherent section with a trivial parity comes from the orbits.** -/
theorem exists_section_of_parity :
    ∃ y : D.Section, (fun p => y.obj ((Orbits.proj τ).obj p)) = x.obj := by
  obtain ⟨S, hS⟩ := exists_iso_orbitMap hτ t ht
  let s {p q : P} (u : p ⟶ q) : (D.restrict (Orbits.proj τ)).act u (𝟙 (x.obj p)) ≫ x.map u ≅
      orbitMap x ((Orbits.proj τ).map u) ≫ 𝟙 (x.obj q) :=
    castIso (by rw [act_id, Bicategory.Strict.id_comp]) (by rw [Bicategory.Strict.comp_id]) (S u)
  have hs {p q : P} (u : p ⟶ q) : GrayCategories.cell (s u).hom = GrayCategories.cell (S u).hom :=
    castIso_heq _ _ _
  let Q {p q r : P} (u : p ⟶ q) (v : q ⟶ r) (c : Cells (D.cat ((Orbits.proj τ).obj r))) : Prop :=
    cell (x.comp u v).hom * cell (S (u ≫ v)).hom =
      right (x.map v) (cell ((D.restrict (Orbits.proj τ)).act₂ v (S u).hom)) *
        left ((D.restrict (Orbits.proj τ)).act v (orbitMap x ((Orbits.proj τ).map u)))
          (cell (S v).hom) * c
  have hQ {p q r : P} (u : p ⟶ q) (v : q ⟶ r) : ∃ ξ : (D.restrict (Orbits.proj τ)).act v
      (orbitMap x ((Orbits.proj τ).map u)) ≫ orbitMap x ((Orbits.proj τ).map v) ≅
        eqToHom ((D.restrict (Orbits.proj τ)).onObj_comp u v (x.obj p)).symm ≫
          orbitMap x ((Orbits.proj τ).map (u ≫ v)), Q u v (cell ξ.hom) := by
    obtain ⟨ξ, h⟩ := exists_comp x (fun p => 𝟙 (x.obj p)) u v (.id _) (s u) (s v) (s (u ≫ v))
    refine ⟨ξ, ?_⟩
    rw [cell_of_cell (hs _), cell_of_cell (hs _), cell_of_cell (cell_act₂_congr _ v (hs u)),
      act_id, act_id, left_id_cell, right_id_cell] at h
    exact h
  have hS' {p q : P} {u v : p ⟶ q} (h : u = v) : cell (S u).hom = cell (S v).hom := by
    subst h; rfl
  have h₀ {p q : P} (u : p ⟶ q) :
      (Orbits.proj τ).map (u ≫ τ.app q) = (Orbits.proj τ).map u :=
    (Orbits.proj_map_eq_iff τ _ _).2 (.inr rfl)
  have hQ₁ {p q r : P} (u : p ⟶ q) (v : q ⟶ r) (c) (h : Q u v c) : Q (u ≫ τ.app q) v c := by
    have e₁ : cell (S ((u ≫ τ.app q) ≫ v)).hom =
        cell (Section.orbitIso t (u ≫ v)).hom * cell (S (u ≫ v)).hom :=
      (hS' (by rw [Category.assoc, Category.assoc, τ.naturality])).trans (hS (u ≫ v))
    have e₂ := Section.right_orbitIso t u v
    change _ * _ = _ * _ at h ⊢
    rw [← mapFun_fn_cell] at e₂ h ⊢
    rw [e₁, hS, map_mul, map_mul, h₀, ← mul_assoc, ← e₂, mul_assoc, h]
    simp only [mul_assoc]
  have hQ₂ {p q r : P} (u : p ⟶ q) (v : q ⟶ r) (c) (h : Q u v c) : Q u (v ≫ τ.app r) c := by
    have e₁ : cell (S (u ≫ v ≫ τ.app r)).hom =
        cell (Section.orbitIso t (u ≫ v)).hom * cell (S (u ≫ v)).hom :=
      (hS' (Category.assoc _ _ _).symm).trans (hS (u ≫ v))
    have e₂ := Section.left_orbitIso t u v
    have e₃ := exchange ((D.restrict (Orbits.proj τ)).act₂ v (S u).hom) (Section.orbitIso t v).hom
    have e₄ : cell ((D.restrict (Orbits.proj τ)).act₂ (v ≫ τ.app r) (S u).hom) =
        cell ((D.restrict (Orbits.proj τ)).act₂ v (S u).hom) :=
      cell_of_cell (heq_act₂_congr D (h₀ v) _)
    have e₅ (f : D.onObj ((Orbits.proj τ).map u) (x.obj p) ⟶ x.obj q) :
        left ((D.restrict (Orbits.proj τ)).act (v ≫ τ.app r) f) =
          left ((D.restrict (Orbits.proj τ)).act v f) := left_arr (arr_act_of_eq (h₀ v) _)
    change _ * _ = _ * _ at h ⊢
    rw [right_eqToHom_comp] at e₃
    rw [e₁, hS, map_mul, e₄, e₅, ← mul_assoc, ← e₂, mul_assoc, h]
    simp only [mul_assoc]
    exact mul_mul_eq e₃ _
  have hξ {p q r : P} (φ : (Orbits.proj τ).obj p ⟶ (Orbits.proj τ).obj q)
      (ψ : (Orbits.proj τ).obj q ⟶ (Orbits.proj τ).obj r) :
      ∃ ξ : D.act ψ (orbitMap x φ) ≫ orbitMap x ψ ≅
          eqToHom (D.onObj_comp φ ψ (x.obj p)).symm ≫ orbitMap x (φ ≫ ψ),
        ∀ (u : p ⟶ q) (v : q ⟶ r), (Orbits.proj τ).map u = φ → (Orbits.proj τ).map v = ψ →
          Q u v (cell ξ.hom) := by
    obtain ⟨u, rfl⟩ := (Orbits.proj τ).map_surjective φ
    obtain ⟨v, rfl⟩ := (Orbits.proj τ).map_surjective ψ
    obtain ⟨ξ, h⟩ := hQ u v
    refine ⟨ξ, fun u' v' hu hv => ?_⟩
    obtain rfl | rfl := (Orbits.proj_map_eq_iff τ _ _).1 hu <;>
      obtain rfl | rfl := (Orbits.proj_map_eq_iff τ _ _).1 hv
    exacts [h, hQ₂ _ _ _ h, hQ₁ _ _ _ h, hQ₁ _ _ _ (hQ₂ _ _ _ h)]
  choose ξ hξ using @hξ
  let y : PreSection D :=
    { obj := fun e => x.obj e.as
      map := fun {p q} φ => orbitMap x (p := p.as) (q := q.as) φ
      comp := fun {p q r} φ ψ => ξ (p := p.as) (q := q.as) (r := r.as) φ ψ }
  let y' : PreSection (D.restrict (Orbits.proj τ)) :=
    { obj := x.obj
      map := fun u => orbitMap x ((Orbits.proj τ).map u)
      comp := fun u v => ξ ((Orbits.proj τ).map u) ((Orbits.proj τ).map v) }
  let F : PreSection.Hom y' x :=
    { app := fun p => 𝟙 (x.obj p)
      naturality := s
      comp := fun {p q r} u v => by
        have h := hξ _ _ u v rfl rfl
        rw [cell_of_cell (hs _), cell_of_cell (hs _), cell_of_cell (cell_act₂_congr _ v (hs u)),
          act_id, act_id, left_id_cell, right_id_cell]
        exact h }
  have hy' := F.isCoherent fun p => .id _
  have hy : y.IsCoherent := by
    intro p q r o φ ψ χ
    obtain ⟨u, rfl⟩ := (Orbits.proj τ).map_surjective (X := p.as) (Y := q.as) φ
    obtain ⟨v, rfl⟩ := (Orbits.proj τ).map_surjective (X := q.as) (Y := r.as) ψ
    obtain ⟨w, rfl⟩ := (Orbits.proj τ).map_surjective (X := r.as) (Y := o.as) χ
    exact hy' u v w
  refine ⟨y.toSection hy fun {p q} φ => ?_, rfl⟩
  exact (isEquivalence_eqToHom _).comp
    (x.isEquivalence ((Orbits.proj τ).preimage (X := p.as) (Y := q.as) φ))

end TwoDiagram

/-- **Every coherent section over `P` is a summand of one over the orbits.** -/
theorem TwoDiagram.exists_section_of_orbits (D : TwoDiagram.{w, u} k (Orbits τ)) (h2 : (2 : k) ≠ 0)
    (hτ : ∀ {p q : P} (u : p ⟶ q), u ≫ τ.app q ≠ u)
    (h : ∀ p (x y : D.cat p), HasFiniteBiproducts (x ⟶ y) ∧ IsIdempotentComplete (x ⟶ y))
    (h' : ∀ p, SeparableMonadsSplit (D.cat p)) (L : (D.restrict (Orbits.proj τ)).Section) :
    ∃ x : D.Section, ∀ p, ∃ (i : L.obj p ⟶ x.obj ((Orbits.proj τ).obj p))
      (r : x.obj ((Orbits.proj τ).obj p) ⟶ L.obj p), Nonempty (Retract (𝟙 (L.obj p)) (i ≫ r)) := by
  obtain ⟨x, l, r, t, ht, ⟨R⟩⟩ := L.exists_trivialParity D.actsTrivially_restrict h2
    (fun p a b => (h _ a b).1) ((D.restrict (Orbits.proj τ)).separableMonadsSplit
      (fun p a b => (h _ a b).2) fun p => h' _)
  obtain ⟨y, hy⟩ := exists_section_of_parity hτ t ht
  refine ⟨y, fun p => ?_⟩
  rw [show y.obj ((Orbits.proj τ).obj p) = x.obj p from congrFun hy p]
  exact ⟨l.app p, r.app p, ⟨R.i.app p, R.r.app p,
    congrArg (fun η => Section.Hom₂.app η p) R.retract⟩⟩

end FurtherProofs.CoherentSections
