import Canon.Lemmas.FoundationalLemmas.MaxOrder.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# Families of truth values whose members are all equal

In the category of finite families of truth values, with the join as tensor product, let only
the families with all members equal be objects.  Over `N(Fin_*)` the inert maps still have
coCartesian lifts, an object over `⟨n⟩` is still the relative product of its members, and over
each `⟨n⟩` there are objects with coCartesian edges over all the maps `ρ^i`; but no object over
`⟨2⟩` has the colours `false` and `true`.

## Main definitions and results

* `FoundationalLemmas.InfinityOperad.constantProj`: the map to `N(Fin_*)` of these families.
* `FoundationalLemmas.InfinityOperad.not_exists_mixed_projections`: the mixed pair is missing.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat
open FoundationalLemmas.MaxOrder

noncomputable section

namespace FoundationalLemmas.InfinityOperad

/-- The families of truth values whose members are all equal. -/
def constantVertices : Set ((total Bool) _⦋0⦌) :=
  {x | ∀ i j, (x.down.obj 0).val i = (x.down.obj 0).val j}

/-- The full simplicial subset of the families of truth values spanned by those whose members
are all equal. -/
abbrev constantFamilies : SSet.{0} := InfinityCat.fullSubcomplex (total Bool) constantVertices

/-- The map of the families of truth values to `N(Fin_*)`. -/
def familiesProj : total Bool ⟶ NFin.{0} := proj Bool ≫ nfinIso.inv

/-- The map of the families with all members equal to `N(Fin_*)`. -/
def constantProj : constantFamilies ⟶ NFin.{0} :=
  (InfinityCat.fullSubcomplex (total Bool) constantVertices).ι ≫ familiesProj

/-- The map to `N(Fin_*)` is the map to `N(Fin∗)`, read through the isomorphism of the bases. -/
theorem refl_hom_comp_proj :
    (Iso.refl (total Bool)).hom ≫ proj Bool = familiesProj ≫ nfinIso.hom := by
  simp [familiesProj]

/-- Over a simplex of `N(Fin_*)`, a simplex of families lies over the corresponding simplex of
`N(Fin∗)`. -/
theorem proj_app_of_familiesProj {m : SimplexCategoryᵒᵖ} {z : (total Bool).obj m}
    {t : NFin.{0}.obj m} (h : familiesProj.app m z = t) :
    (proj Bool).app m z = nfinIso.hom.app m t := by
  rw [← h]
  exact (hom_inv_app nfinIso _).symm

/-- The edge of a morphism between two families with all members equal. -/
def constantEdge {x y : Family Bool} (f : x ⟶ y) (hx : ∀ i j, x.val i = x.val j)
    (hy : ∀ i j, y.val i = y.val j) : constantFamilies _⦋1⦌ :=
  ⟨edge f, fun v i j => by
    obtain ⟨a, rfl⟩ : ∃ a, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ a :=
      ⟨_, SimplexCategory.eq_const_of_zero v⟩
    fin_cases a
    · exact hx i j
    · exact hy i j⟩

/-- The vertex of a family with all members equal. -/
def constantVertex (x : Family Bool) (hx : ∀ i j, x.val i = x.val j) : constantFamilies _⦋0⦌ :=
  ⟨(ULift.up (ComposableArrows.mk₀ x) : (total Bool) _⦋0⦌),
    (vertex_mem_fullSubcomplex_iff _).2 hx⟩

/-- Edges coCartesian in all families are coCartesian among the families with all members
equal. -/
theorem isCoCartesianEdge_of_families (e : constantFamilies _⦋1⦌)
    (h : SSet.IsCocartesianEdge (proj Bool) e.1) : IsCoCartesianEdge constantProj e := by
  intro n σ₀ τ hσ₀ he₀
  obtain ⟨τ', h₁, h₂⟩ := isCoCartesianEdge_of_iso (q := familiesProj) (Iso.refl (total Bool))
    nfinIso refl_hom_comp_proj h n
    (σ₀ ≫ (InfinityCat.fullSubcomplex (total Bool) constantVertices).ι) τ
    (by rw [Category.assoc]; exact hσ₀) (congrArg Subtype.val he₀)
  obtain ⟨σ, h₃, h₄⟩ := isCoCartesianEdge_fullSubcomplex_ι _ _ n σ₀ τ' h₁.symm he₀
  exact ⟨σ, h₃, (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ familiesProj) h₄).trans h₂)⟩

/-- An edge whose target has a single member and which is coCartesian among the families with
all members equal is coCartesian in all families. -/
theorem families_of_isCoCartesianEdge (e : constantFamilies _⦋1⦌)
    (h : IsCoCartesianEdge constantProj e) {x : Family Bool} {b : Fin (FinPointed.of 1) → Bool}
    (f : x ⟶ ⟨FinPointed.of 1, b⟩) (hf : e.1 = edge f) :
    SSet.IsCocartesianEdge (proj Bool) e.1 := by
  have hx : ∀ i j, x.val i = x.val j := by
    have h0 := e.2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    rw [hf] at h0
    exact h0
  have hone : ∀ i j : Fin (FinPointed.of 1), push f.1 x.val i = push f.1 x.val j := fun i j =>
    congrArg _ (Subsingleton.elim (α := Fin 1) i j)
  let e' := constantEdge (toPush f.1 x.val) hx hone
  have hsame : constantProj.app _ e' = constantProj.app _ e := by
    change nfinIso.inv.app _ ((proj Bool).app _ (edge (toPush f.1 x.val))) =
      nfinIso.inv.app _ ((proj Bool).app _ e.1)
    rw [hf, proj_edge, proj_edge]
    rfl
  have hsrc : constantFamilies.δ 1 e' = constantFamilies.δ 1 e := Subtype.ext (by
    change (total Bool).δ 1 (edge (toPush f.1 x.val)) = (total Bool).δ 1 e.1
    rw [hf]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  obtain ⟨σ, h2, h1, hσ⟩ := h.exists_two_simplex e' hsrc
    (NFin.{0}.σ 1 (constantProj.app _ e)) (SSet.δ_comp_σ_succ_apply (n := 1) (i := 1) _)
    ((SSet.δ_comp_σ_self_apply (n := 1) (i := 1) _).trans hsame.symm)
  rw [hf, isCocartesianEdge_edge_iff]
  funext j
  refine le_antisymm ?_ ((push_le_iff f.1 x.val b).2 f.2 j)
  have v1 : σ.1.down.obj 1 = ⟨FinPointed.of 1, b⟩ :=
    congrArg (fun z : (total Bool) _⦋1⦌ => z.down.obj 1) ((congrArg Subtype.val h2).trans hf)
  have v2 : σ.1.down.obj 2 = ⟨FinPointed.of 1, push f.1 x.val⟩ :=
    congrArg (fun z : (total Bool) _⦋1⦌ => z.down.obj 1) (congrArg Subtype.val h1)
  let g : (⟨FinPointed.of 1, b⟩ : Family Bool) ⟶ ⟨FinPointed.of 1, push f.1 x.val⟩ :=
    eqToHom v1.symm ≫ σ.1.down.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) ≫ eqToHom v2
  have hg : g.1 = 𝟙 _ := by
    have hp : (proj Bool).app _ σ.1 = nfinIso.hom.app _ (NFin.{0}.σ 1 (constantProj.app _ e)) :=
      proj_app_of_familiesProj hσ
    have hm := CategoryTheory.Functor.congr_hom (congrArg ULift.down hp)
      (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
    change (σ.1.down.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))).1 = _ at hm
    have hdeg : ∀ t : NFin.{0} _⦋1⦌,
        (nfinIso.hom.app _ (NFin.{0}.σ 1 t)).down.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) =
          eqToHom (show (nfinIso.hom.app _ (NFin.{0}.σ 1 t)).down.obj 1 =
            (nfinIso.hom.app _ (NFin.{0}.σ 1 t)).down.obj 2 from rfl) := fun t => by
      refine Eq.trans ?_ (eqToHom_refl _ rfl).symm
      change FinPtd.toFinPointed.map
        ((t : ComposableArrows FinPtd.{0} 1).map (homOfLE (le_refl (1 : Fin 2)))) = _
      exact (congrArg FinPtd.toFinPointed.map ((t : ComposableArrows FinPtd.{0} 1).map_id 1)).trans
        (FinPtd.toFinPointed.map_id _)
    simp only [g, comp_val, eqToHom_val, hm, hdeg, eqToHom_trans]
    erw [eqToHom_trans, eqToHom_trans]
    rfl
  refine g.2 j j ?_
  rw [hg]
  rfl

/-- The source is an ∞-category. -/
theorem quasicategory_constantFamilies : Quasicategory constantFamilies :=
  inferInstance

/-- Inert maps have coCartesian lifts among the families with all members equal. -/
theorem exists_lift_constant (x : constantFamilies _⦋0⦌) (g : NFin.{0} _⦋1⦌)
    (hg : NFin.IsInertEdge g) (hx : NFin.δ 1 g = constantProj.app _ x) :
    ∃ e : constantFamilies _⦋1⦌, constantFamilies.δ 1 e = x ∧ constantProj.app _ e = g ∧
      IsCoCartesianEdge constantProj e := by
  obtain ⟨⟨x⟩, hmem⟩ := x
  obtain ⟨⟨X, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have ha : ∀ i j, a i = a j := (vertex_mem_fullSubcomplex_iff _).1 hmem
  have hi := (inert_nfinIso_hom_iff g).2 hg
  have hsrc : finPointedNerve.{0}.δ 1 (nfinIso.hom.app _ g) =
      (proj Bool).app _
        (ULift.up (ComposableArrows.mk₀ (⟨X, a⟩ : Family Bool)) : (total Bool) _⦋0⦌) := by
    rw [← δ_naturality_apply, hx]
    exact (proj_app_of_familiesProj rfl).symm
  generalize hG : nfinIso.hom.app _ g = G at hi hsrc
  obtain ⟨G⟩ := G
  obtain ⟨B, C, φ, rfl⟩ := ComposableArrows.mk₁_surjective G
  obtain rfl : B = X := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hsrc
  have hpush : ∀ i j, push φ a i = push φ a j := by
    have key : ∀ j, ∃ i, push φ a j = a i := fun j => by
      obtain ⟨p, hp, -⟩ := (show FinPointed.inert φ from hi) j
      rcases p with _ | i
      · rw [show φ.hom.toFun none = none from φ.hom.map_point] at hp
        exact absurd hp (by simp)
      · exact ⟨i, le_antisymm (Finset.sup_le fun l _ => (ha l i).le)
          (Finset.le_sup (f := a) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩))⟩
    intro i j
    obtain ⟨k, hk⟩ := key i
    obtain ⟨l, hl⟩ := key j
    rw [hk, hl]
    exact ha k l
  refine ⟨constantEdge (toPush φ a) ha hpush, Subtype.ext ?_, ?_,
    isCoCartesianEdge_of_families _ ((isCocartesianEdge_edge_iff _).2 rfl)⟩
  · exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  · change nfinIso.inv.app _ ((proj Bool).app _ (edge (toPush φ a))) = g
    rw [proj_edge]
    exact (congrArg (fun z => nfinIso.inv.app _ z) hG.symm).trans (inv_hom_app nfinIso g)

/-- A family with all members equal is the product, relative to `N(Fin_*)`, of its images along
coCartesian edges over the maps `ρ^i`. -/
theorem isDiscreteRelativeLimit_constantProj (n : ℕ) (x : constantFamilies _⦋0⦌)
    (e : Fin n → constantFamilies _⦋1⦌) (hx : constantProj.app _ x = NFin.pt n)
    (he : ∀ i, constantFamilies.δ 1 (e i) = x ∧
      constantProj.app _ (e i) = (NFin.rho n i).edge ∧ IsCoCartesianEdge constantProj (e i)) :
    IsDiscreteRelativeLimit constantProj x e := by
  have hedge : ∀ i, (proj Bool).app _ (e i).1 = finStarEdge (FinPointed.proj n i) := fun i =>
    (proj_app_of_familiesProj (he i).2.1).trans (nfinIso_hom_rho n i)
  have hco : ∀ i, SSet.IsCocartesianEdge (proj Bool) (e i).1 := fun i => by
    obtain ⟨a, b, f, -, hf⟩ := exists_edge_eq _ _ (hedge i)
    exact families_of_isCoCartesianEdge (e i) (he i).2.2 f hf
  have hlim := (isDiscreteRelativeLimit_iff_of_iso (q := familiesProj) (Iso.refl (total Bool))
    nfinIso refl_hom_comp_proj x.1 fun i => (e i).1).2
    (isDiscreteRelativeLimit_proj n x.1 (fun i => (e i).1)
      ((proj_app_of_familiesProj hx).trans (nfinIso_hom_pt n))
      fun i => ⟨congrArg Subtype.val (he i).1, hedge i, hco i⟩)
  intro k ω₀ σ τ₀ τ h1 h2 h3 h4 h5 h6
  let j := (InfinityCat.fullSubcomplex (total Bool) constantVertices).ι
  obtain ⟨ω, hω1, hω2, hσ⟩ := hlim k (ω₀ ≫ j) (fun i => σ i ≫ j) τ₀ τ
    (fun v hv => congrArg Subtype.val (h1 v hv)) (fun i => congrArg Subtype.val (h2 i))
    (fun i m s t ht => congrArg Subtype.val (h3 i m s t ht))
    (by rw [Category.assoc]; exact h4) (fun i => by rw [Category.assoc]; exact h5 i) h6
  have hω : SSet.Subcomplex.range ω ≤ InfinityCat.fullSubcomplex (total Bool) constantVertices :=
    range_le_fullSubcomplex _ fun y => by
      have hy : y ∈ (SSet.boundary (k + 1)).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (k + 1) (by omega)]; trivial
      rw [← show (ω₀.app _ ⟨y, hy⟩).1 = ω.app _ y from
        congrArg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) hω1.symm]
      exact (vertex_mem_fullSubcomplex_iff _).1 (ω₀.app _ ⟨y, hy⟩).2
  refine ⟨SSet.Subcomplex.lift ω hω, ?_, ?_, fun i => ?_⟩
  · rw [← cancel_mono j, Category.assoc, SSet.Subcomplex.lift_ι, hω1]
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ familiesProj) (SSet.Subcomplex.lift_ι ω hω)).trans hω2)
  obtain ⟨σ', hσ1, hσ2, hσ3⟩ := hσ i
  have hσ' : SSet.Subcomplex.range σ' ≤ InfinityCat.fullSubcomplex (total Bool) constantVertices :=
    range_le_fullSubcomplex _ fun y => by
      have hy : y ∈ (SSet.horn (k + 2) (Fin.last (k + 2))).obj (op ⦋0⦌) := by
        rw [horn_obj_zero]; trivial
      rw [← show ((σ i).app _ ⟨y, hy⟩).1 = σ'.app _ y from
        congrArg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) hσ1.symm]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((σ i).app _ ⟨y, hy⟩).2
  refine ⟨SSet.Subcomplex.lift σ' hσ', ?_, ?_, ?_⟩
  · rw [← cancel_mono j, Category.assoc, SSet.Subcomplex.lift_ι, hσ1]
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ familiesProj) (SSet.Subcomplex.lift_ι σ' hσ')).trans hσ2)
  · rw [← cancel_mono j, Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, hσ3]

/-- Over every `⟨n⟩` there is a family with all members equal that has coCartesian edges over
all the maps `ρ^i`. -/
theorem exists_constant_projections (n : ℕ) :
    ∃ (x : constantFamilies _⦋0⦌) (e : Fin n → constantFamilies _⦋1⦌),
      constantProj.app _ x = NFin.pt n ∧ ∀ i, constantFamilies.δ 1 (e i) = x ∧
        constantProj.app _ (e i) = (NFin.rho n i).edge ∧ IsCoCartesianEdge constantProj (e i) := by
  refine ⟨constantVertex ⟨FinPointed.of n, fun _ => false⟩ fun _ _ => rfl,
    fun i => constantEdge (toPush (FinPointed.proj n i) fun _ => false) (fun _ _ => rfl)
      (fun _ _ => congrArg _ (Subsingleton.elim (α := Fin 1) _ _)), ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · exact (congrArg (fun z => nfinIso.inv.app _ z) (ULift.ext _ _ (ComposableArrows.ext₀ rfl) :
      (proj Bool).app _ _ = finStarVertex n)).trans (nfinIso_inv_finStarVertex n)
  · exact Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  · exact (congrArg (fun z => nfinIso.inv.app _ z) (proj_edge _)).trans
      (nfinIso_inv_finStarEdge_proj n i)
  · exact isCoCartesianEdge_of_families _ ((isCocartesianEdge_edge_iff _).2 rfl)

/-- Every family of colours is reached by edges over the maps `ρ^i`, coCartesian or not: from the
family whose members are all `false`. -/
theorem exists_constant_edges (n : ℕ) (c : Fin n → constantFamilies _⦋0⦌)
    (hc : ∀ i, constantProj.app _ (c i) = NFin.pt 1) :
    ∃ (x : constantFamilies _⦋0⦌) (e : Fin n → constantFamilies _⦋1⦌),
      constantProj.app _ x = NFin.pt n ∧ ∀ i, constantFamilies.δ 1 (e i) = x ∧
        constantFamilies.δ 0 (e i) = c i ∧ constantProj.app _ (e i) = (NFin.rho n i).edge := by
  let z : Family Bool := ⟨FinPointed.of n, fun _ => false⟩
  have key : ∀ i, ∃ e : constantFamilies _⦋1⦌,
      constantFamilies.δ 1 e = constantVertex z (fun _ _ => rfl) ∧
        constantFamilies.δ 0 e = c i ∧ constantProj.app _ e = (NFin.rho n i).edge := fun i => by
    have hY : ((c i).1.down.obj 0).card = FinPointed.of 1 :=
      congrArg (fun t : finPointedNerve.{0} _⦋0⦌ => t.down.obj 0)
        ((proj_app_of_familiesProj (hc i)).trans (nfinIso_hom_pt 1))
    obtain ⟨Y, hYeq⟩ : ∃ Y : Family Bool, (c i).1.down.obj 0 = Y := ⟨_, rfl⟩
    obtain ⟨Y, b⟩ := Y
    rw [hYeq] at hY
    obtain rfl : Y = FinPointed.of 1 := hY
    let f : z ⟶ (⟨FinPointed.of 1, b⟩ : Family Bool) :=
      ⟨FinPointed.proj n i, fun _ j _ => Bool.false_le (b j)⟩
    refine ⟨constantEdge f (fun _ _ => rfl)
      (fun j k => congrArg b (Subsingleton.elim (α := Fin 1) j k)),
      Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl)),
      Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ hYeq.symm)),
      (congrArg (fun t => nfinIso.inv.app _ t) (proj_edge f)).trans
        (nfinIso_inv_finStarEdge_proj n i)⟩
  choose e he using key
  exact ⟨_, e, (congrArg (fun t => nfinIso.inv.app _ t) (ULift.ext _ _ (ComposableArrows.ext₀ rfl) :
    (proj Bool).app _ _ = finStarVertex n)).trans (nfinIso_inv_finStarVertex n), he⟩

/-- No family with all members equal has coCartesian edges over `ρ^1` and `ρ^2` to the colours
`false` and `true`: the pair of colours is not realised. -/
theorem not_exists_mixed_projections :
    ∃ c : Fin 2 → constantFamilies _⦋0⦌, (∀ i, constantProj.app _ (c i) = NFin.pt 1) ∧
      ¬ ∃ (x : constantFamilies _⦋0⦌) (e : Fin 2 → constantFamilies _⦋1⦌),
        constantProj.app _ x = NFin.pt 2 ∧ ∀ i, constantFamilies.δ 1 (e i) = x ∧
          constantFamilies.δ 0 (e i) = c i ∧
          constantProj.app _ (e i) = (NFin.rho 2 i).edge ∧
            IsCoCartesianEdge constantProj (e i) := by
  refine ⟨fun i => constantVertex ⟨FinPointed.of 1, fun _ => decide (i = 1)⟩ fun _ _ => rfl,
    fun i => (congrArg (fun z => nfinIso.inv.app _ z) (ULift.ext _ _ (ComposableArrows.ext₀ rfl) :
      (proj Bool).app _ _ = finStarVertex 1)).trans (nfinIso_inv_finStarVertex 1), ?_⟩
  rintro ⟨x, e, -, he⟩
  have key : ∀ i, ∃ a : Fin 2 → Bool, x.1.down.obj 0 = ⟨FinPointed.of 2, a⟩ ∧
      a i = decide (i = 1) := by
    intro i
    obtain ⟨h1, h0, h2, h3⟩ := he i
    obtain ⟨a, b, f, hf1, hf⟩ := exists_edge_eq _ _
      ((proj_app_of_familiesProj h2).trans (nfinIso_hom_rho 2 i))
    have hb := (isCocartesianEdge_edge_iff f).1 (hf ▸ families_of_isCoCartesianEdge _ h3 f hf)
    have hv1 := congrArg Subtype.val h1
    have hv0 := congrArg Subtype.val h0
    replace hv1 : (total Bool).δ 1 (edge f) = x.1 :=
      (congrArg ((total Bool).δ 1) hf.symm).trans hv1
    replace hv0 : (total Bool).δ 0 (edge f) =
        (constantVertex ⟨FinPointed.of 1, fun _ => decide (i = 1)⟩ fun _ _ => rfl).1 :=
      (congrArg ((total Bool).δ 0) hf.symm).trans hv0
    have hbi : b = fun _ => decide (i = 1) := eq_of_heq (Family.mk.inj
      (congrArg (fun z : (total Bool) _⦋0⦌ => z.down.obj 0) hv0)).2
    refine ⟨a, by rw [← hv1]; rfl, ?_⟩
    rw [hf1, push_proj] at hb
    exact (congrFun hb (0 : Fin 1)).symm.trans (congrFun hbi (0 : Fin 1))
  obtain ⟨a, hxa, ha⟩ := key 0
  obtain ⟨a', hxa', ha'⟩ := key 1
  obtain rfl : a = a' := eq_of_heq (Family.mk.inj (hxa.symm.trans hxa')).2
  have hx := (vertex_mem_fullSubcomplex_iff _).1 x.2
  change ∀ i j, (x.1.down.obj 0).val i = (x.1.down.obj 0).val j at hx
  rw [hxa] at hx
  exact absurd ((ha.symm.trans (hx (0 : Fin 2) (1 : Fin 2))).trans ha') (by decide)

end FoundationalLemmas.InfinityOperad
