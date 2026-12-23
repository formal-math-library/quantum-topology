import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Descent.LeftPush
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.InfinityCat.StronglyInitial

/-!
# Initial arrows out of a section, fibre by fibre

For a section `d` and a family `ev : A ⊗ I ⟶ X` over `ι : I ⟶ S`, the arrows out of `d i` into
the values `ev(-, i)` are the fibre over `i` of all the arrows from `d` into `ev`, so an arrow
that is strongly initial among them is initial in this fibre, and conversely.  At a vertex at
which the objects are determined by their values, the identity is such an arrow (compare Lurie,
*Higher topos theory*, Proposition 4.3.1.9).

## Main results

* `InfinityCat.vertArrows.exists_outFibreMap`: the arrows out at one vertex, as a fibre, with
  `isFibrewiseInitialOver_of_isStronglyInitial` and
  `isStronglyInitial_of_isFibrewiseInitialOver`.
* `InfinityCat.vertArrows.isFibrewiseInitialOver_of_identity`: the identity at such a vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace vertArrows

variable {A I S X : SSet.{u}} {p : X ⟶ S} {ι : I ⟶ S} {ev : A ⊗ I ⟶ X} {d : I ⟶ X}

/-- The arrows out at one vertex, as the fibre over it of all the arrows out. -/
theorem exists_outFibreMap [Mono ι] (hev : ev ≫ p = snd A I ≫ ι) (hd : d ≫ p = ι)
    (i : I _⦋0⦌) :
    ∃ m : vertArrows p (SSet.const (d.app _ i) : Δ[0] ⟶ X) (lift (𝟙 A) (SSet.const i) ≫ ev) ⟶
        vertArrows p d ev,
      m ≫ π₁ p d ev = lift (π₁ p _ _) (SSet.const i) ∧ arrow m = arrow (𝟙 _) ∧ Mono m ∧
        ∀ {T : SSet.{u}} (r : T ⟶ vertArrows p d ev),
          r ≫ π₁ p d ev ≫ snd A I = SSet.const i → ∃ r', r' ≫ m = r := by
  let V := vertArrows p (SSet.const (d.app _ i) : Δ[0] ⟶ X) (lift (𝟙 A) (SSet.const i) ≫ ev)
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := p) (f₀ := d) (f₁ := ev) (T := V)
    (SSet.const i) (lift (π₁ p _ _) (SSet.const i)) (arrow (𝟙 V))
    (by rw [endIncl_zero_arrow, Category.id_comp, comp_const, const_comp])
    (by
      rw [endIncl_one_arrow, Category.id_comp, ← Category.assoc, comp_lift, Category.comp_id,
        comp_const])
    (by
      rw [arrow_comp_proj, Category.id_comp]
      simp only [const_comp, comp_const, NatTrans.comp_app_apply])
  refine ⟨m, hm₁, hma, ⟨fun {T} r r' h => hom_ext ?_ ?_ ?_⟩, fun {T} r hr => ?_⟩
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · have h' := h =≫ (π₁ p d ev ≫ fst A I)
    simp only [Category.assoc] at h'
    rw [← Category.assoc m, hm₁, lift_fst] at h'
    exact h'
  · have h' := congrArg arrow h
    rwa [arrow_comp r m, arrow_comp r' m, hma, ← arrow_comp, ← arrow_comp, Category.comp_id,
      Category.comp_id] at h'
  have hr₀ : r ≫ π₀ p d ev = SSet.const i := by rw [π₀_eq_comp_snd hev hd, hr]
  have hr₁ : r ≫ π₁ p d ev = lift (r ≫ π₁ p d ev ≫ fst A I) (SSet.const i) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]
    · rw [lift_snd, Category.assoc, hr]
  obtain ⟨r', -, hr'₁, hr'a⟩ := exists_lift (q := p) (f₀ := (SSet.const (d.app _ i) : Δ[0] ⟶ X))
    (f₁ := lift (𝟙 A) (SSet.const i) ≫ ev) (stdSimplex.isTerminalObj₀.from T)
    (r ≫ π₁ p d ev ≫ fst A I) (arrow r)
    (by rw [endIncl_zero_arrow, reassoc_of% hr₀, comp_const, const_comp])
    (by rw [endIncl_one_arrow, reassoc_of% hr₁, comp_lift_assoc, Category.comp_id, comp_const])
    (by
      rw [arrow_comp_proj, reassoc_of% hr₀]
      simp only [const_comp, comp_const, NatTrans.comp_app_apply])
  refine ⟨r', hom_ext ?_ ?_ ?_⟩
  · rw [π₀_eq_comp_snd hev hd, π₀_eq_comp_snd hev hd, Category.assoc, reassoc_of% hm₁, lift_snd,
      comp_const, hr]
  · rw [Category.assoc, hm₁, comp_lift, hr'₁, comp_const, ← hr₁]
  · rw [arrow_comp, hma, ← arrow_comp, Category.comp_id, hr'a]

/-- A strongly initial arrow out at a vertex is initial in the fibre over it. -/
theorem isFibrewiseInitialOver_of_isStronglyInitial {i : I _⦋0⦌} {V : SSet.{u}}
    {m : V ⟶ vertArrows p d ev} [Mono m] (hm : m ≫ π₁ p d ev ≫ snd A I = SSet.const i)
    (hfac : ∀ {T : SSet.{u}} (r : T ⟶ vertArrows p d ev),
      r ≫ π₁ p d ev ≫ snd A I = SSet.const i → ∃ r', r' ≫ m = r)
    {w : V _⦋0⦌} (hw : IsStronglyInitial w) :
    IsFibrewiseInitialOver (π₁ p d ev ≫ snd A I) (𝟙 I) (m.app _ w) := by
  intro n σ τ hστ hσw hτ
  have hτ' : τ = SSet.const i := by
    rw [Category.comp_id, ← NatTrans.comp_app_apply m (π₁ p d ev ≫ snd A I), hm] at hτ
    rw [hτ]
    exact congrArg SSet.const (const_app_vertex i w)
  obtain ⟨σ', hσ'm⟩ := hfac σ (by rw [hστ, hτ', comp_const])
  obtain ⟨l, hl⟩ := hw n σ' ((mono_iff_injective (m.app _)).1 inferInstance (by
    rw [← NatTrans.comp_app_apply, hσ'm, hσw]))
  refine ⟨l ≫ m, by rw [reassoc_of% hl, hσ'm], ?_⟩
  rw [Category.assoc, hm, comp_const, hτ']

/-- An arrow out at a vertex that is initial in the fibre over it is strongly initial. -/
theorem isStronglyInitial_of_isFibrewiseInitialOver {i : I _⦋0⦌} {V : SSet.{u}}
    {m : V ⟶ vertArrows p d ev} [Mono m] (hm : m ≫ π₁ p d ev ≫ snd A I = SSet.const i)
    (hfac : ∀ {T : SSet.{u}} (r : T ⟶ vertArrows p d ev),
      r ≫ π₁ p d ev ≫ snd A I = SSet.const i → ∃ r', r' ≫ m = r)
    {w : V _⦋0⦌} (hw : IsFibrewiseInitialOver (π₁ p d ev ≫ snd A I) (𝟙 I) (m.app _ w)) :
    IsStronglyInitial w := by
  intro n σ hσ
  obtain ⟨l, hl, hl₁⟩ := hw n (σ ≫ m) (SSet.const i)
    (by rw [Category.assoc, hm, comp_const, comp_const])
    (by rw [NatTrans.comp_app_apply, hσ])
    (by
      rw [Category.comp_id, ← NatTrans.comp_app_apply m (π₁ p d ev ≫ snd A I), hm]
      exact congrArg SSet.const (const_app_vertex i w).symm)
  obtain ⟨l', rfl⟩ := hfac l hl₁
  exact ⟨l', (cancel_mono m).1 (by rw [Category.assoc, hl])⟩

/-- The identity is initial at a vertex at which the objects are determined by their values. -/
theorem isFibrewiseInitialOver_of_identity [InnerFibration p] [Quasicategory S] [Mono ι]
    (hev : ev ≫ p = snd A I ≫ ι) (hd : d ≫ p = ι) (k : I _⦋0⦌)
    (htriv : ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ A) (w : Δ[n + 1] ⟶ X),
      lift σ (SSet.const k) ≫ ev = ∂Δ[n + 1].ι ≫ w → w ≫ p = SSet.const (ι.app _ k) →
        ∃ l, ∂Δ[n + 1].ι ≫ l = σ ∧ lift l (SSet.const k) ≫ ev = w)
    (z : Δ[0] ⟶ vertArrows p d ev) (hz₁ : z ≫ π₁ p d ev ≫ snd A I = SSet.const k)
    (hza : arrow z = SSet.const (d.app _ k)) :
    IsFibrewiseInitialOver (π₁ p d ev ≫ snd A I) (𝟙 I)
      (z.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  intro n σ τ hστ hσz hτ
  have hτ' : τ = SSet.const k := by
    rw [Category.comp_id, ← NatTrans.comp_app_apply z (π₁ p d ev ≫ snd A I), hz₁,
      const_app_vertex] at hτ
    exact hτ
  have hσs : σ ≫ π₁ p d ev ≫ snd A I = SSet.const k := by rw [hστ, hτ', comp_const]
  have hσ₀ : σ ≫ π₀ p d ev = SSet.const k := by rw [π₀_eq_comp_snd hev hd, hσs]
  have hσ₁ : σ ≫ π₁ p d ev = lift (σ ≫ π₁ p d ev ≫ fst A I) (SSet.const k) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]
    · rw [lift_snd, Category.assoc, hσs]
  let p₀ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
  have hfirst : (SSet.const p₀ : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u})) ≫ σ = z := by
    rw [const_comp, hσz]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const]
    exact congrArg (z.app _) (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  have hdk : p.app _ (d.app _ k) = (ι.app _ k : S _⦋0⦌) := by
    rw [← NatTrans.comp_app_apply, hd]
  have hvert : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨L, hLσ, hL₀, hLp⟩ := exists_lift_homotopy_zero (p := p) ∂Δ[n + 1] hvert (arrow σ)
    (SSet.const (d.app _ k)) (SSet.const (ι.app _ k))
    (by
      change endIncl 0 _ ≫ arrow σ = _
      rw [endIncl_zero_arrow, reassoc_of% hσ₀, const_comp, comp_const])
    (by rw [arrow_comp_proj, hd, reassoc_of% hσ₀, const_comp, comp_const, comp_const])
    (by rw [const_comp, comp_const, hdk])
    (fun m b _ hb => by
      have e : (⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hvert _⟩ :
            (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = p₀ := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
          by_contra h
          exact hb h
        obtain ⟨l, hl⟩ := hs 0
        refine Subtype.ext (asOrderHom_injective fun i => le_antisymm ?_ (Fin.zero_le _))
        exact ((stdSimplex.asOrderHom b).monotone (Fin.zero_le l)).trans hl.le
      refine (congrArg (fun z => IsCoCartesianEdge p (cylinderEdge (arrow σ) z)) e).mpr ?_
      have h : cylinderEdge (arrow σ) p₀ = X.σ 0 (d.app _ k) := by
        have h' : (Δ[1] : SSet.{u}) ◁ (SSet.const p₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ arrow σ =
            snd _ _ ≫ SSet.const (d.app _ k) := by
          rw [← arrow_comp, hfirst, hza, comp_const]
        have h'' := congrArg (fun f => cylinderEdge f (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) h'
        rw [cylinderEdge_whiskerLeft, cylinderEdge_snd, const_app_vertex, const_app_vertex] at h''
        exact h''
      rw [h]
      exact isCoCartesianEdge_σ inferInstance _)
  change endIncl 0 _ ≫ L = _ at hL₀
  obtain ⟨l₁, hl₁σ, hl₁w⟩ := htriv n (σ ≫ π₁ p d ev ≫ fst A I) (endIncl 1 _ ≫ L)
    (by
      rw [endIncl_naturality_assoc, hLσ, endIncl_one_arrow]
      exact ((congrArg (· ≫ ev) hσ₁).symm).trans (Category.assoc _ _ _))
    (by rw [Category.assoc, hLp, comp_const])
  obtain ⟨l, hl₀', hl₁', hla⟩ := exists_lift (q := p) (f₀ := d) (f₁ := ev)
    (SSet.const k) (lift l₁ (SSet.const k)) L (by rw [hL₀, const_comp]) hl₁w.symm
    (by rw [hLp, hd, const_comp, comp_const])
  refine ⟨l, hom_ext ?_ ?_ ?_, by rw [reassoc_of% hl₁', lift_snd, hτ']⟩
  · rw [Category.assoc, hl₀', comp_const, hσ₀]
  · rw [Category.assoc, hl₁', comp_lift, hl₁σ, comp_const, ← hσ₁]
  · rw [arrow_comp, hla, hLσ]

end vertArrows

end InfinityCat
