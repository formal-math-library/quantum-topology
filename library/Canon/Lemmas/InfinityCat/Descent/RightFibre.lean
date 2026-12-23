import Canon.Lemmas.InfinityCat.Descent.RightPush

/-!
# Final arrows, fibre by fibre

For a family `ev : A ⊗ I ⟶ X` of coCartesian sections of a coCartesian fibration over `ι` and a
section `d`, a boundary of arrows `ev(a, -) ⟶ d` over a simplex of `I` is moved to the last vertex
along coCartesian edges, the objects being kept, filled there and moved back (Lurie, *Higher
topos theory*, Proposition 4.3.1.9).  So an arrow that is final among the arrows at its vertex is
final over `I`.  At an initial vertex, where the objects are determined by their values, the
identity is such an arrow.

## Main results

* `InfinityCat.vertArrows.isFinalOver_of_fibrewise`: finality in the fibre gives finality.
* `InfinityCat.vertArrows.exists_fibreMap`: the arrows at one vertex, as a fibre, with
  `isFibrewiseFinalOver_of_isStronglyFinal` and `isStronglyFinal_of_isFinalOver`.
* `InfinityCat.vertArrows.isFinalOver_of_identity`: the identity at an initial vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace vertArrows

variable {A I S X : SSet.{u}} {p : X ⟶ S} {ι : I ⟶ S} {ev : A ⊗ I ⟶ X} {d : I ⟶ X}

/-- **Finality in the fibre gives finality over the parameters**, for families of coCartesian
sections. -/
theorem isFinalOver_of_fibrewise [Quasicategory I] [InnerFibration p]
    (hp : IsCoCartesianFibration p) [Mono ι] [InnerFibration (ev ≫ p)] (hev : ev ≫ p = snd A I ≫ ι)
    (hevc : ∀ (a : A _⦋0⦌) (f : I _⦋1⦌), IsCoCartesianEdge p (ev.app _ (A.σ 0 a, f)))
    (hd : d ≫ p = ι) (hdc : ∀ f : I _⦋1⦌, IsCoCartesianEdge p (d.app _ f))
    {z : (vertArrows p ev d) _⦋0⦌} (hz : IsFibrewiseFinalOver (π₁ p ev d) (𝟙 I) z) :
    IsFinalOver (π₁ p ev d) z := by
  intro n σ τ hστ hσz
  have := innerFibration_π₁ (q := p) (f₀ := ev) (f₁ := d)
  let pL : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let jL : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) := SSet.const pL
  let L₀ : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))
  let C : Δ[1] ⊗ Δ[n + 1] ⟶ Δ[n + 1] := contractToLast.{u} (n + 1)
  let t : (∂Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 1] := ∂Δ[n + 1].ι
  let a : (∂Δ[n + 1] : SSet.{u}) ⟶ A := σ ≫ π₀ p ev d ≫ fst A I
  let ev' : A ⊗ Δ[n + 1] ⟶ X := A ◁ τ ≫ ev
  have hev' : ev' ≫ p = snd A Δ[n + 1] ≫ τ ≫ ι := by
    rw [Category.assoc, hev, whiskerLeft_snd_assoc]
  have hd' : (τ ≫ d) ≫ p = τ ≫ ι := by rw [Category.assoc, hd]
  have hσ₀ : σ ≫ π₀ p ev d = lift a (t ≫ τ) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]
    · rw [lift_snd, Category.assoc, π₀_comp_snd hev hd, hστ]
  have hC₀ : endIncl 0 Δ[n + 1] ≫ C = 𝟙 _ := by
    ext e y
    exact contractToLast_app_zero (n + 1) e y
  have hC₁ : endIncl 1 Δ[n + 1] ≫ C = SSet.const L₀ := by
    ext e y
    exact contractToLast_app_one (n + 1) e y
  have hjt : jL ≫ t = SSet.const L₀ := const_comp _ _
  have hCL : (Δ[1] : SSet.{u}) ◁ (jL ≫ t) ≫ C = snd _ _ ≫ SSet.const L₀ := by
    rw [hjt, comp_const]
    ext e ⟨s, y⟩
    exact contractToLast_app_last (n + 1) e _ (fun l => rfl) s
  let c : Δ[1] ⊗ (Δ[1] ⊗ Δ[0]) ⟶ X := snd _ _ ≫ arrow (jL ≫ σ)
  have hjσ₀ : (jL ≫ σ) ≫ π₀ p ev d = lift (jL ≫ a) (SSet.const L₀ ≫ τ) := by
    rw [Category.assoc, hσ₀, comp_lift, ← Category.assoc jL t, hjt]
  have hjσ₁ : (jL ≫ σ) ≫ π₁ p ev d = SSet.const L₀ ≫ τ := by
    rw [Category.assoc, hστ, ← Category.assoc, hjt]
  have hc : IsPushSquare p (τ ≫ ι) ev' (τ ≫ d) C (jL ≫ a) (jL ≫ t)
      ((Δ[1] : SSet.{u}) ◁ jL ≫ arrow σ) c := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lift_snd_assoc, Category.id_comp, ← arrow_comp]
    · rw [whiskerLeft_snd_assoc, endIncl_zero_arrow, Category.assoc jL σ, reassoc_of% hjσ₀,
        pushSource, hCL,
        ← comp_lift_assoc, lift_whiskerLeft_assoc]
    · rw [whiskerLeft_snd_assoc, endIncl_one_arrow, Category.assoc jL σ, reassoc_of% hjσ₁,
        pushTarget,
        reassoc_of% hCL]
    · rw [Category.assoc, arrow_comp_q hd, Category.assoc jL σ, reassoc_of% hjσ₁, reassoc_of% hCL,
        ← Category.assoc ((Δ[1] : SSet.{u}) ◁ snd _ _), whiskerLeft_snd]
      simp only [Category.assoc]
  obtain ⟨L, ⟨hL₀, hLs, hLt, hLp⟩, hLc⟩ := exists_isPushSquare hp hev' hd' hC₀
    (fun a f => hevc a (τ.app _ f)) (fun f => hdc (τ.app _ f)) a t (arrow σ)
    (by rw [endIncl_zero_arrow, reassoc_of% hσ₀, lift_whiskerLeft_assoc])
    (by rw [endIncl_one_arrow, reassoc_of% hστ])
    (by rw [arrow_comp_q hd, reassoc_of% hστ]) jL c hc
  -- the cylinder of families
  let x₁ : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ I := (Δ[1] : SSet.{u}) ◁ t ≫ C ≫ τ
  obtain ⟨cZ, hcZ₀, hcZ₁, hcZa⟩ := exists_lift (q := p) (f₀ := ev) (f₁ := d)
    (lift (snd _ _ ≫ a) x₁) x₁ (squareSwap _ ≫ L)
    (by
      rw [← Category.assoc, endIncl_squareSwap, hLs, pushSource, lift_whiskerLeft_assoc,
        Category.assoc])
    (by
      rw [← Category.assoc, endIncl_squareSwap, hLt, pushTarget]
      simp only [x₁, Category.assoc])
    (by
      rw [Category.assoc, hLp, hev, lift_snd_assoc, ← Category.assoc]
      simp only [x₁, Category.assoc]
      rw [← Category.assoc (squareSwap _)]
      refine congrArg (· ≫ (Δ[1] : SSet.{u}) ◁ t ≫ C ≫ τ ≫ ι) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)
  have hcZe : ∀ ε, arrow (endIncl ε _ ≫ cZ) = endIncl ε _ ≫ L := fun ε => by
    rw [arrow_comp, hcZa, ← Category.assoc, whiskerLeft_endIncl_squareSwap]
  have hstart : endIncl 0 _ ≫ cZ = σ := by
    refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hcZ₀, comp_lift, lift_snd_assoc, Category.id_comp, hσ₀,
        ← endIncl_naturality_assoc, reassoc_of% hC₀]
    · rw [Category.assoc, hcZ₁, hστ, ← endIncl_naturality_assoc, reassoc_of% hC₀]
    · rw [hcZe, hL₀]
  have hlast : (Δ[1] : SSet.{u}) ◁ jL ≫ cZ = snd _ _ ≫ jL ≫ σ := by
    refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hcZ₀, comp_lift, whiskerLeft_snd_assoc, Category.assoc, Category.assoc,
        hσ₀, comp_lift, comp_lift, ← whiskerLeft_comp_assoc, reassoc_of% hCL,
        ← Category.assoc jL t τ, hjt]
    · rw [Category.assoc, hcZ₁, ← whiskerLeft_comp_assoc, reassoc_of% hCL, Category.assoc,
        Category.assoc, hστ, ← Category.assoc jL t τ, hjt]
    · rw [arrow_comp, hcZa, ← Category.assoc, squareSwap_naturality, Category.assoc, hLc,
        arrow_comp, ← Category.assoc]
      refine congrArg (· ≫ arrow (jL ≫ σ)) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have hLz : (endIncl 1 _ ≫ cZ).app _ pL = z := by
    have h : jL ≫ endIncl 1 _ ≫ cZ = jL ≫ σ := by
      rw [endIncl_naturality_assoc, hlast, lift_snd_assoc, Category.id_comp]
    have h' := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ vertArrows p ev d =>
      f.app _ (stdSimplex.obj₀Equiv.symm 0)) h
    rw [const_comp, const_comp, const_app_vertex, const_app_vertex] at h'
    exact h'.trans hσz
  have hτL : τ.app _ L₀ = (π₁ p ev d).app _ z := by
    rw [← hσz, ← NatTrans.comp_app_apply, hστ]
    rfl
  obtain ⟨l', hl'σ, hl'τ⟩ := hz n (endIncl 1 _ ≫ cZ) (SSet.const (τ.app _ L₀))
    (by rw [Category.assoc, hcZ₁, ← endIncl_naturality_assoc, reassoc_of% hC₁, const_comp])
    hLz (by rw [Category.comp_id, hτL]; rfl)
  -- the filler moved back
  have hvert : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨l, hl₁, -, hl₃⟩ := exists_lift_homotopy_one (p := π₁ p ev d) ∂Δ[n + 1] hvert cZ l'
    (C ≫ τ) hl'σ.symm hcZ₁
    (by
      rw [hl'τ]
      change SSet.const (τ.app _ L₀) = endIncl 1 _ ≫ C ≫ τ
      rw [reassoc_of% hC₁, const_comp])
    (fun m b _ hb => by
      have e : (⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, hvert _⟩ :
            (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = pL := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
          by_contra h
          exact hb h
        obtain ⟨l, hl⟩ := hs (Fin.last (n + 1))
        refine Subtype.ext (asOrderHom_injective fun i => le_antisymm (Fin.le_last _) ?_)
        exact hl.ge.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last l))
      refine (congrArg (fun z => Nonempty (Edge.mk' (cylinderEdge cZ z)).InvStruct) e).mpr ?_
      have h : cylinderEdge cZ pL = (vertArrows p ev d).σ 0 (σ.app _ pL) := by
        have h' := congrArg (fun f => cylinderEdge f (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) hlast
        rw [cylinderEdge_whiskerLeft, cylinderEdge_snd, NatTrans.comp_app_apply, const_app_vertex]
          at h'
        exact h'
      exact ⟨(Edge.InvStruct.invStructId (σ.app _ pL)).ofEq h.symm⟩)
  refine ⟨endIncl 0 _ ≫ l, ?_, ?_⟩
  · rw [endIncl_naturality_assoc, hl₁, hstart]
  · rw [Category.assoc, hl₃, reassoc_of% hC₀]

/-- A boundary of arrows in the fibre over a vertex lies over it. -/
theorem eq_const_of_isFibrewise {n : ℕ} {σ : (∂Δ[n + 1] : SSet.{u}) ⟶ vertArrows p ev d}
    {τ : Δ[n + 1] ⟶ I} [Mono ι] (hev : ev ≫ p = snd A I ≫ ι) (hd : d ≫ p = ι) (i : I _⦋0⦌)
    (hστ : σ ≫ π₁ p ev d = ∂Δ[n + 1].ι ≫ τ) (hτ : τ = SSet.const i) :
    σ ≫ π₀ p ev d = lift (σ ≫ π₀ p ev d ≫ fst A I) (SSet.const i) ∧
      σ ≫ π₁ p ev d = SSet.const i := by
  have h : σ ≫ π₁ p ev d = SSet.const i := by rw [hστ, hτ, comp_const]
  refine ⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, h⟩
  · rw [lift_fst, Category.assoc]
  · rw [lift_snd, Category.assoc, π₀_comp_snd hev hd, h]

/-- The arrows at one vertex, as the fibre over it of all the arrows. -/
theorem exists_fibreMap [Mono ι] (hev : ev ≫ p = snd A I ≫ ι) (hd : d ≫ p = ι) (i : I _⦋0⦌) :
    ∃ m : vertArrows p (lift (𝟙 A) (SSet.const i) ≫ ev) (SSet.const (d.app _ i) : Δ[0] ⟶ X) ⟶
        vertArrows p ev d,
      m ≫ π₀ p ev d = lift (π₀ p _ _) (SSet.const i) ∧ m ≫ π₁ p ev d = SSet.const i ∧
        arrow m = arrow (𝟙 _) ∧ Mono m ∧
          ∀ {T : SSet.{u}} (r : T ⟶ vertArrows p ev d), r ≫ π₁ p ev d = SSet.const i →
            ∃ r', r' ≫ m = r := by
  let V := vertArrows p (lift (𝟙 A) (SSet.const i) ≫ ev) (SSet.const (d.app _ i) : Δ[0] ⟶ X)
  have hπ : ∀ {T : SSet.{u}} (r : T ⟶ V),
      r ≫ π₁ p _ _ ≫ (SSet.const (d.app _ i) : Δ[0] ⟶ X) = SSet.const i ≫ d := fun r => by
    rw [comp_const, comp_const, const_comp]
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := p) (f₀ := ev) (f₁ := d) (T := V)
    (lift (π₀ p _ _) (SSet.const i)) (SSet.const i) (arrow (𝟙 V))
    (by
      rw [endIncl_zero_arrow, Category.id_comp, ← Category.assoc, comp_lift, Category.comp_id,
        comp_const])
    (by rw [endIncl_one_arrow, hπ])
    (by
      rw [arrow_comp_proj, Category.id_comp, Category.assoc, hev, lift_snd_assoc, lift_snd_assoc,
        ← Category.assoc (π₀ p _ _), comp_const])
  refine ⟨m, hm₀, hm₁, hma, ⟨fun {T} r r' h => hom_ext ?_ ?_ ?_⟩, fun {T} r hr => ?_⟩
  · have h' := h =≫ (π₀ p ev d ≫ fst A I)
    simp only [Category.assoc] at h'
    rw [← Category.assoc m, hm₀, lift_fst] at h'
    exact h'
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · have h' := congrArg arrow h
    rwa [arrow_comp r m, arrow_comp r' m, hma, ← arrow_comp, ← arrow_comp, Category.comp_id,
      Category.comp_id] at h'
  have hr₀ : r ≫ π₀ p ev d = lift (r ≫ π₀ p ev d ≫ fst A I) (SSet.const i) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]
    · rw [lift_snd, Category.assoc, π₀_comp_snd hev hd, hr]
  obtain ⟨r', hr'₀, -, hr'a⟩ := exists_lift (q := p) (f₀ := lift (𝟙 A) (SSet.const i) ≫ ev)
    (f₁ := (SSet.const (d.app _ i) : Δ[0] ⟶ X)) (r ≫ π₀ p ev d ≫ fst A I)
    (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (arrow r)
    (by rw [endIncl_zero_arrow, reassoc_of% hr₀, comp_lift_assoc, Category.comp_id, comp_const])
    (by rw [endIncl_one_arrow, reassoc_of% hr, comp_const, const_comp])
    (by
      rw [arrow_comp_proj, reassoc_of% hr₀]
      simp only [comp_lift_assoc, Category.assoc, Category.comp_id, comp_const])
  refine ⟨r', hom_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, hm₀, comp_lift, hr'₀, comp_const, ← hr₀]
  · rw [Category.assoc, hm₁, comp_const, hr]
  · rw [arrow_comp, hma, ← arrow_comp, Category.comp_id, hr'a]

/-- A strongly final arrow at a vertex is final in the fibre over it. -/
theorem isFibrewiseFinalOver_of_isStronglyFinal {i : I _⦋0⦌} {V : SSet.{u}}
    {m : V ⟶ vertArrows p ev d} [Mono m] (hm : m ≫ π₁ p ev d = SSet.const i)
    (hfac : ∀ {T : SSet.{u}} (r : T ⟶ vertArrows p ev d), r ≫ π₁ p ev d = SSet.const i →
      ∃ r', r' ≫ m = r)
    {w : V _⦋0⦌} (hw : IsStronglyFinal w) :
    IsFibrewiseFinalOver (π₁ p ev d) (𝟙 I) (m.app _ w) := by
  intro n σ τ hστ hσw hτ
  have hτ' : τ = SSet.const i := by
    rw [Category.comp_id, ← NatTrans.comp_app_apply m (π₁ p ev d), hm] at hτ
    rw [hτ]
    exact congrArg SSet.const (const_app_vertex i w)
  obtain ⟨σ', hσ'm⟩ := hfac σ (by rw [hστ, hτ', comp_const])
  obtain ⟨l, hl⟩ := hw n σ' ((mono_iff_injective (m.app _)).1 inferInstance (by
    rw [← NatTrans.comp_app_apply, hσ'm, hσw]))
  refine ⟨l ≫ m, by rw [reassoc_of% hl, hσ'm], ?_⟩
  rw [Category.assoc, hm, comp_const, hτ']

/-- An arrow at a vertex that is final over the parameters is strongly final among those at it. -/
theorem isStronglyFinal_of_isFinalOver {i : I _⦋0⦌} {V : SSet.{u}}
    {m : V ⟶ vertArrows p ev d} [Mono m] (hm : m ≫ π₁ p ev d = SSet.const i)
    (hfac : ∀ {T : SSet.{u}} (r : T ⟶ vertArrows p ev d), r ≫ π₁ p ev d = SSet.const i →
      ∃ r', r' ≫ m = r)
    {w : V _⦋0⦌} (hw : IsFinalOver (π₁ p ev d) (m.app _ w)) : IsStronglyFinal w := by
  intro n σ hσ
  obtain ⟨l, hl, hl₁⟩ := hw n (σ ≫ m) (SSet.const i)
    (by rw [Category.assoc, hm, comp_const, comp_const])
    (by rw [NatTrans.comp_app_apply, hσ])
  obtain ⟨l', rfl⟩ := hfac l hl₁
  exact ⟨l', (cancel_mono m).1 (by rw [Category.assoc, hl])⟩

/-- The identity is final at a vertex at which the objects are determined by their values. -/
theorem isFinalOver_of_identity [Quasicategory I] [Quasicategory S] [InnerFibration p]
    (hp : IsCoCartesianFibration p)
    [Mono ι] [InnerFibration (ev ≫ p)] (hev : ev ≫ p = snd A I ≫ ι)
    (hevc : ∀ (a : A _⦋0⦌) (f : I _⦋1⦌), IsCoCartesianEdge p (ev.app _ (A.σ 0 a, f)))
    (hd : d ≫ p = ι) (hdc : ∀ f : I _⦋1⦌, IsCoCartesianEdge p (d.app _ f)) (k : I _⦋0⦌)
    (htriv : ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ A) (w : Δ[n + 1] ⟶ X),
      lift σ (SSet.const k) ≫ ev = ∂Δ[n + 1].ι ≫ w → w ≫ p = SSet.const (ι.app _ k) →
        ∃ l, ∂Δ[n + 1].ι ≫ l = σ ∧ lift l (SSet.const k) ≫ ev = w)
    (z : Δ[0] ⟶ vertArrows p ev d) (hz₁ : z ≫ π₁ p ev d = SSet.const k)
    (hza : arrow z = SSet.const (d.app _ k)) :
    IsFinalOver (π₁ p ev d) (z.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  refine isFinalOver_of_fibrewise hp hev hevc hd hdc fun n σ τ hστ hσz hτ => ?_
  have hzk : (π₁ p ev d).app _ (z.app _ (stdSimplex.obj₀Equiv.symm 0)) = k := by
    rw [← NatTrans.comp_app_apply, hz₁, const_app_vertex]
  have hτ' : τ = SSet.const k := by
    rw [Category.comp_id, hzk] at hτ
    exact hτ
  obtain ⟨hσ₀, hσ₁⟩ := eq_const_of_isFibrewise hev hd k hστ hτ'
  let pL : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  have hlast : (SSet.const pL : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u})) ≫ σ = z := by
    rw [const_comp, hσz]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const]
    exact congrArg (z.app _) (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  have hdk : (ι.app _ k : S _⦋0⦌) = p.app _ (d.app _ k) := by
    rw [← NatTrans.comp_app_apply, hd]
  have hvert : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨L, hLσ, hL₁, hLp⟩ := exists_lift_homotopy_one (p := p) ∂Δ[n + 1] hvert (arrow σ)
    (SSet.const (d.app _ k)) (SSet.const (ι.app _ k))
    (by
      change endIncl 1 _ ≫ arrow σ = _
      rw [endIncl_one_arrow, reassoc_of% hσ₁, const_comp, comp_const])
    (by rw [arrow_comp_q hd, reassoc_of% hσ₁, const_comp, comp_const, comp_const])
    (by rw [const_comp, comp_const, hdk])
    (fun m b _ hb => by
      have e : (⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, hvert _⟩ :
            (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = pL := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
          by_contra h
          exact hb h
        obtain ⟨l, hl⟩ := hs (Fin.last (n + 1))
        refine Subtype.ext (asOrderHom_injective fun i => le_antisymm (Fin.le_last _) ?_)
        exact hl.ge.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last l))
      refine (congrArg (fun z => Nonempty (Edge.mk' (cylinderEdge (arrow σ) z)).InvStruct) e).mpr ?_
      have h : cylinderEdge (arrow σ) pL = X.σ 0 (d.app _ k) := by
        have h' : (Δ[1] : SSet.{u}) ◁ (SSet.const pL : (Δ[0] : SSet.{u}) ⟶ _) ≫ arrow σ =
            snd _ _ ≫ SSet.const (d.app _ k) := by
          rw [← arrow_comp, hlast, hza, comp_const]
        have h'' := congrArg (fun f => cylinderEdge f (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) h'
        rw [cylinderEdge_whiskerLeft, cylinderEdge_snd, const_app_vertex, const_app_vertex] at h''
        exact h''
      exact ⟨(Edge.InvStruct.invStructId (d.app _ k)).ofEq h.symm⟩)
  change endIncl 1 _ ≫ L = _ at hL₁
  obtain ⟨l₀, hl₀σ, hl₀w⟩ := htriv n (σ ≫ π₀ p ev d ≫ fst A I) (endIncl 0 _ ≫ L)
    (by
      rw [endIncl_naturality_assoc, hLσ, endIncl_zero_arrow]
      exact ((congrArg (· ≫ ev) hσ₀).symm).trans (Category.assoc _ _ _))
    (by rw [Category.assoc, hLp, comp_const])
  obtain ⟨l, hl₀', hl₁', hla⟩ := exists_lift (q := p) (f₀ := ev) (f₁ := d)
    (lift l₀ (SSet.const k)) (SSet.const k) L hl₀w.symm (by rw [hL₁, const_comp])
    (by rw [hLp, hev, lift_snd_assoc, const_comp, comp_const])
  refine ⟨l, hom_ext ?_ ?_ ?_, by rw [hl₁', hτ']⟩
  · rw [Category.assoc, hl₀', comp_lift, hl₀σ, comp_const, ← hσ₀]
  · rw [Category.assoc, hl₁', comp_const, hσ₁]
  · rw [arrow_comp, hla, hLσ]

end vertArrows

end InfinityCat
