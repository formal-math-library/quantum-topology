import Canon.Lemmas.InfinityCat.CompactObjects.FiniteFactor
import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.OverSliceRightFibration

/-!
# Spheres of morphisms to a lifted colimit

Let `q : R ⟶ C` lift homotopies from the end `1`, let `σ` be a cocone with vertex `u` on a small
filtered diagram in `R` whose image in `C` is a colimit cocone, and let `g` be a vertex over a
compact object.  If every finite diagram of morphisms from `g` to a value of the diagram,
followed by the leg there, is homotopic to a fixed morphism `g ⟶ u`, then the space of morphisms
from `g` to `u` is contractible: a sphere in it factors through a leg over `C`, and the
factorisation lifts to `R`.

## Main results

* `InfinityCat.exists_filler_of_cls_eq`: a sphere homotopic to a constant one has a filler.
* `InfinityCat.exists_filler_over_compact`: spheres fill.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {R C : SSet.{u}}

/-- The coordinates of the homotopy made from a triangle with a degenerate last edge. -/
def triangleHomotopyCoords : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app _ := ↾fun z => stdSimplex.objMk
    ⟨fun i => if stdSimplex.asOrderHom z.1 i = 0 then 0 else
      if stdSimplex.asOrderHom z.2 i = 0 then 1 else 2, fun i j h => by
      have h₁ := (stdSimplex.asOrderHom z.1).monotone h
      have h₂ := (stdSimplex.asOrderHom z.2).monotone h
      dsimp only
      generalize stdSimplex.asOrderHom z.1 i = a at *
      generalize stdSimplex.asOrderHom z.1 j = b at *
      generalize stdSimplex.asOrderHom z.2 i = c at *
      generalize stdSimplex.asOrderHom z.2 j = e at *
      revert a b c e
      decide⟩
  naturality _ _ _ := rfl

/-- A family of morphisms from `g` to `u` on a simplicial subset that is homotopic, relative to
the two ends, to a constant one extends to the whole simplicial set. -/
theorem exists_filler_of_cls_eq [Quasicategory R] {B : SSet.{u}} (A : B.Subcomplex)
    {g u : R _⦋0⦌} (e : Edge g u)
    (f : (A : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u))
    (s₀ : ι₀ ≫ f ▷ Δ[1] ≫ altSliceOver.cocone u = SSet.const g)
    (s₁ : ι₁ ≫ f ▷ Δ[1] ≫ altSliceOver.cocone u = SSet.const u)
    (h : MapEdge.cls (f ▷ Δ[1] ≫ altSliceOver.cocone u) s₀ s₁ =
      MapEdge.cls (constEdge (A : SSet.{u}) e) (ι₀_constEdge e) (ι₁_constEdge e)) :
    ∃ F : B ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
      A.ι ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const g := by
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (MapEdge.cls_comp_cls_iff (f ▷ Δ[1] ≫ altSliceOver.cocone u)
    (fst _ _ ≫ SSet.const u) (constEdge (A : SSet.{u}) e) s₀ s₁ (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) (ι₀_constEdge e) (ι₁_constEdge e)).1
    (by rw [MapEdge.cls_fst, Category.comp_id]; exact h)
  let H : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ R :=
    CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ triangleHomotopyCoords) ≫ σ
  have hH₀ : ι₀ ≫ H = SSet.const g := by
    rw [← comp_const ((fst (A : SSet.{u}) Δ[1])) g, ← ι₀_constEdge (K := (A : SSet.{u})) e,
      ← hσ₁]
    ext d ⟨x, r⟩
    refine congrArg (σ.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
    rfl
  have hH₁ : ι₁ ≫ H = SSet.const u := by
    have e₁ : (ι₁ : (A : SSet.{u}) ⊗ Δ[1] ⟶ _) ≫ H = (A : SSet.{u}) ◁ stdSimplex.δ 0 ≫ σ := by
      ext d ⟨x, r⟩
      refine congrArg (σ.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
      change (if (1 : Fin 2) = 0 then (0 : Fin 3) else
        if stdSimplex.asOrderHom r i = 0 then 1 else 2) =
        (0 : Fin 3).succAbove (stdSimplex.asOrderHom r i)
      generalize stdSimplex.asOrderHom r i = t
      fin_cases t <;> rfl
    rw [e₁, hσ₀, comp_const]
  have hH₀' : (ι₀ : (A : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ H = f ▷ Δ[1] ≫ altSliceOver.cocone u := by
    rw [← hσ₂]
    ext d ⟨x, t⟩
    refine congrArg (σ.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
    change (if stdSimplex.asOrderHom t i = 0 then (0 : Fin 3) else
      if (0 : Fin 2) = 0 then 1 else 2) = (2 : Fin 3).succAbove (stdSimplex.asOrderHom t i)
    generalize stdSimplex.asOrderHom t i = s
    fin_cases s <;> rfl
  have hH₁' : (ι₁ : (A : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ H = constEdge (A : SSet.{u}) e := by
    rw [← hσ₁]
    ext d ⟨x, t⟩
    refine congrArg (σ.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
    change (if stdSimplex.asOrderHom t i = 0 then (0 : Fin 3) else
      if (1 : Fin 2) = 0 then 1 else 2) = (1 : Fin 3).succAbove (stdSimplex.asOrderHom t i)
    generalize stdSimplex.asOrderHom t i = s
    fin_cases s <;> rfl
  obtain ⟨l, hl, hlf⟩ := exists_lift_of_cocone _ H hH₀ hH₁
  obtain ⟨E, hE, hEf⟩ := exists_lift_of_cocone _ (constEdge B e) (ι₀_constEdge e) (ι₁_constEdge e)
  have hl₁ : ι₁ ≫ l = A.ι ≫ E := by
    refine altSliceOver.hom_ext_cocone ?_
    rw [comp_whiskerRight_assoc, hl, comp_whiskerRight_assoc, hE, hH₁']
    simp [constEdge]
  obtain ⟨L, hLA, -, hL⟩ := LiftsHomotopiesFromOne.altSliceOver_forget u A (SSet.const g) l E
    (by rw [hlf, comp_const]) (by rw [hEf, comp_const]) hl₁
  refine ⟨ι₀ ≫ L, ?_, by rw [Category.assoc, hL, comp_const]⟩
  rw [← ι₀_comp_assoc, hLA]
  refine altSliceOver.hom_ext_cocone ?_
  rw [comp_whiskerRight_assoc, hl, hH₀']

variable [Quasicategory C] [Quasicategory R] {q : R ⟶ C} {κ : Cardinal.{w}} {K : SSet.{u}}
  {σ : K ⊗ Δ[1] ⟶ R} {g u : R _⦋0⦌}

/-- **Spheres of morphisms to a lifted colimit fill.**  The cocone `σ` has vertex `u` and goes to
a colimit cocone in `C`, the vertex `g` lies over a compact object, and every finite family `a` of
morphisms from `g` to a value of the diagram has a square to the constant family at `u` with
sides the edge `e` and the leg. -/
theorem exists_filler_over_compact (hq : LiftsHomotopiesFromOne q) (hκ : Cardinal.aleph0 ≤ κ)
    [∀ n, Small.{w} (K.obj n)] (hK : SSet.IsCardinalFiltered.{w} κ K) (hσ₁ : ι₁ ≫ σ = SSet.const u)
    (hσ : IsColimitCocone (σ ≫ q) (q.app _ u)) (hg : SSet.IsCardinalCompact.{w} κ (q.app _ g))
    (e : Edge g u)
    (hext : ∀ (N : SSet.{u}) [N.Finite] (a : N ⊗ Δ[1] ⟶ R) (k : K _⦋0⦌),
      ι₀ ≫ a = SSet.const g → ι₁ ≫ a = SSet.const ((ι₀ ≫ σ).app _ k) →
        ∃ T : (N ⊗ Δ[1]) ⊗ Δ[1] ⟶ R, ι₀ ≫ T = a ∧ ι₁ ≫ T = SSet.const u ∧
          (ι₀ : N ⟶ _) ▷ Δ[1] ≫ T = constEdge N e ∧
          (ι₁ : N ⟶ _) ▷ Δ[1] ≫ T =
            snd N Δ[1] ≫ CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫ σ)
    {m : ℕ} (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u))
    (hf : f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const g) :
    ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
      ∂Δ[m].ι ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const g := by
  let N : SSet.{u} := (∂Δ[m] : SSet.{u})
  let s : N ⊗ Δ[1] ⟶ R := f ▷ Δ[1] ≫ altSliceOver.cocone u
  have s₀ : ι₀ ≫ s = SSet.const g := by rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hf]
  have s₁ : ι₁ ≫ s = SSet.const u := by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  obtain ⟨k, Ψ, hΨs, hΨ₀, hΨ₁⟩ := hg.exists_square hκ hK hσ (s ≫ q)
    (by rw [← Category.assoc, s₀, const_comp]) (by rw [← Category.assoc, s₁, const_comp])
  let leg : Δ[1] ⟶ R := CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫ σ
  -- the homotopy over `C`, read from its end `1`, with both sides lifted
  let sw : (N ⊗ Δ[1]) ⊗ Δ[1] ⟶ (N ⊗ Δ[1]) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _))
      (fst _ _ ≫ snd _ _)
  let A : (N ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    (⊥ : N.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  obtain ⟨f', hf'₀, hf'₁, -⟩ := exists_glueEnds (⊥ : (N ⊗ Δ[1] : SSet.{u}).Subcomplex)
    (fst _ Δ[1] ≫ Subcomplex.isInitialBot.to R) (SSet.const g) (snd N Δ[1] ≫ leg)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  have hsw : Subcomplex.range (A.ι ▷ Δ[1] ≫ sw) ≤
      (⊥ : (N ⊗ Δ[1] : SSet.{u}).Subcomplex).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) := by
    rintro d _ ⟨⟨⟨z, hz⟩, r⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hz
    exacts [h, h.elim]
  let gA : (A : SSet.{u}) ⊗ Δ[1] ⟶ R := Subcomplex.lift _ hsw ≫ f'
  have hgA : ∀ d (x : N.obj d) (i : Fin 2) (r : (Δ[1] : SSet.{u}).obj d)
      (h : (x, endSimplex d i) ∈ A.obj d),
      gA.app d (⟨(x, endSimplex d i), h⟩, r) =
        if i = 0 then (SSet.const g : N ⊗ Δ[1] ⟶ R).app d (x, r) else leg.app d r := by
    intro d x i r h
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hf'₀ d _ rfl
    · exact hf'₁ d _ rfl
  obtain ⟨L, hLA, hL₁, hL⟩ := hq A (sw ≫ Ψ) gA s (by
      ext d ⟨⟨⟨x, t⟩, h⟩, r⟩
      obtain ht | ht := (Subcomplex.mem_unionProd_iff _ _ _).1 h
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        refine (congrArg (q.app d) (hgA d x i r h)).trans ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [if_pos rfl]
          exact (congrArg (fun φ : N ⊗ Δ[1] ⟶ C => φ.app d (x, r)) (const_comp g q)).trans
            (congrArg (fun φ : N ⊗ Δ[1] ⟶ C => φ.app d (x, r)) hΨ₀).symm
        · exact (congrArg (fun φ : N ⊗ Δ[1] ⟶ C => φ.app d (x, r)) hΨ₁).symm
      · exact ht.elim)
    (by rw [← hΨs]; rfl)
    (by
      ext d ⟨⟨x, t⟩, h⟩
      obtain ht | ht := (Subcomplex.mem_unionProd_iff _ _ _).1 h
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        refine (hgA d x i _ h).trans ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact (congrArg (fun φ : N ⟶ R => φ.app d x) s₀).symm
        · exact (congrArg (fun φ : K ⟶ R => φ.app d ((SSet.const k : Δ[1] ⟶ K).app d
            (endSimplex d 1))) hσ₁).trans (congrArg (fun φ : N ⟶ R => φ.app d x) s₁).symm
      · exact ht.elim)
  have hend : ∀ d (x : N.obj d) (i : Fin 2), (x, endSimplex d i) ∈ A.obj d := fun d x i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hL₀' : (ι₀ : N ⟶ _) ▷ Δ[1] ≫ L = fst N Δ[1] ≫ SSet.const g := by
    ext d ⟨x, r⟩
    exact ((congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ R =>
      φ.app d (⟨(x, endSimplex d 0), hend d x 0⟩, r)) hLA).trans (hgA d x 0 r _))
  have hL₁' : (ι₁ : N ⟶ _) ▷ Δ[1] ≫ L = snd N Δ[1] ≫ leg := by
    ext d ⟨x, r⟩
    exact ((congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ R =>
      φ.app d (⟨(x, endSimplex d 1), hend d x 1⟩, r)) hLA).trans (hgA d x 1 r _))
  -- the factorisation through the leg, and its comparison with the given squares
  let a : N ⊗ Δ[1] ⟶ R := ι₀ ≫ L
  have a₀ : ι₀ ≫ a = SSet.const g := by
    change ι₀ ≫ ι₀ ≫ L = _
    rw [← ι₀_comp_assoc, hL₀', ι₀_fst_assoc]
  have hk : ∀ i : Fin 2, (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1])).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm i) =
        ((lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i))) : K ⟶ K ⊗ Δ[1]).app (op ⦋0⦌) k :=
    fun i => Prod.ext (const_app_zero k (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌))
      (const_app_zero (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) k).symm
  have leg₀ : ι₀ ≫ snd N Δ[1] ≫ leg = SSet.const ((ι₀ ≫ σ).app _ k) := by
    rw [ι₀_snd_assoc, const_comp]
    exact congrArg SSet.const (congrArg (σ.app _) (hk 0))
  have leg₁ : ι₁ ≫ snd N Δ[1] ≫ leg = SSet.const u := by
    rw [ι₁_snd_assoc, const_comp]
    refine congrArg SSet.const ?_
    exact (congrArg (σ.app _) (hk 1)).trans
      ((congrArg (fun φ : K ⟶ R => φ.app _ k) hσ₁).trans (const_app_zero _ _))
  have a₁ : ι₁ ≫ a = SSet.const ((ι₀ ≫ σ).app _ k) := by
    change ι₁ ≫ ι₀ ≫ L = _
    rw [← ι₀_comp_assoc, hL₁', leg₀]
  obtain ⟨T, hT₀, hT₁, hTl, hTr⟩ := hext N a k a₀ a₁
  have eL := MapEdge.cls_square L a (snd N Δ[1] ≫ leg) (fst N Δ[1] ≫ SSet.const g) s
    a₀ a₁ leg₀ leg₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) s₀ s₁ rfl hL₁' hL₀' hL₁
  have eT := MapEdge.cls_square T a (snd N Δ[1] ≫ leg) (constEdge N e) (fst N Δ[1] ≫ SSet.const u)
    a₀ a₁ leg₀ leg₁ (ι₀_constEdge e) (ι₁_constEdge e) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) hT₀
    hTr hTl (by rw [hT₁, comp_const])
  rw [MapEdge.cls_fst, Category.id_comp] at eL
  rw [MapEdge.cls_fst, Category.comp_id] at eT
  exact exists_filler_of_cls_eq ∂Δ[m] e f s₀ s₁ (eL.symm.trans eT)

end InfinityCat
