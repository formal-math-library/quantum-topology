import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Colimits of idempotents are retracts

The shape `Idem` of an idempotent, the nerve of the monoid `(ℤ/2, ·)`, retracts onto the constant
diagram at its vertex by the idempotent itself.  So a diagram of this shape has a cocone at the
value of the vertex, and the map it induces from a colimit, followed by the coprojection, is the
identity of the colimit (Lurie, *Higher topos theory*, 4.4.5.14).  A full subcategory closed
under retracts of an idempotent complete ∞-category is idempotent complete.

## Main results

* `InfinityCat.nonempty_retract_of_isColimitCocone_idem`
* `InfinityCat.isIdempotentComplete_fullSubcomplex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat


/-- The shape of an idempotent: the nerve of the monoid `(ℤ/2, ·)`. -/
abbrev idemShape : SSet.{u} := nerve (SingleObj (ULift.{u} (ZMod 2)))

/-- The shape of an idempotent has finitely many simplices in each degree. -/
instance finite_idemShape_obj (d : SimplexCategoryᵒᵖ) : Finite (idemShape.{u}.obj d) :=
  Finite.of_injective
    (fun (F : Fin (d.unop.len + 1) ⥤ SingleObj (ULift.{u} (ZMod 2))) (ij :
        {ij : Fin (d.unop.len + 1) × Fin (d.unop.len + 1) // ij.1 ≤ ij.2}) =>
      ((show ULift.{u} (ZMod 2) from F.map (homOfLE ij.2)).down))
    fun F G h => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun i j f => by
      have := congrFun h ⟨(i, j), leOfHom f⟩
      simp only [Category.id_comp, Category.comp_id, eqToHom_refl]
      exact ULift.ext _ _ this

/-- The functor on `(ℤ/2, ·)` and the interval that is the identity at `0`, constant at `1`, and
the idempotent in between. -/
def idemCollapseFunctor :
    SingleObj (ULift.{u} (ZMod 2)) × Fin 2 ⥤ SingleObj (ULift.{u} (ZMod 2)) where
  obj _ := SingleObj.star _
  map {p q} f :=
    if q.2 = 0 then f.1 else if p.2 = 1 then (1 : ULift.{u} (ZMod 2)) else (0 : ULift.{u} (ZMod 2))
  map_id p := by
    obtain ⟨_, t⟩ := p
    fin_cases t <;> rfl
  map_comp {p q r} f g := by
    obtain ⟨_, a⟩ := p
    obtain ⟨_, b⟩ := q
    obtain ⟨_, c⟩ := r
    have h₁ : a ≤ b := leOfHom f.2
    have h₂ : b ≤ c := leOfHom g.2
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first
      | exact absurd h₁ (by decide)
      | exact absurd h₂ (by decide)
      | rfl
      | exact (mul_one (0 : ULift.{u} (ZMod 2))).symm
      | exact (one_mul (0 : ULift.{u} (ZMod 2))).symm
      | exact (mul_one (1 : ULift.{u} (ZMod 2))).symm
      | exact (zero_mul (_ : ULift.{u} (ZMod 2))).symm

/-- The retraction of `Idem` onto its constant diagram, by the idempotent. -/
def idemCollapse : idemShape.{u} ⊗ Δ[1] ⟶ idemShape.{u} where
  app _ := ↾fun x => Functor.prod' x.1 (stdSimplex.asOrderHom x.2).monotone.functor ⋙
    idemCollapseFunctor
  naturality _ _ _ := rfl

/-- The retraction is the identity at `0`. -/
theorem idemCollapse_app_zero {d : SimplexCategoryᵒᵖ} (g : idemShape.{u}.obj d)
    (t : (Δ[1] : SSet.{u}).obj d) (ht : ∀ l, stdSimplex.asOrderHom t l = 0) :
    idemCollapse.app d (g, t) = g := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun i j f => ?_
  change (if stdSimplex.asOrderHom t j = 0 then (show ULift.{u} (ZMod 2) from g.map f) else
    if stdSimplex.asOrderHom t i = 1 then (1 : ULift.{u} (ZMod 2)) else 0) = _
  rw [if_pos (ht j)]
  simp

/-- The retraction is constant at `1`. -/
theorem idemCollapse_app_one {d : SimplexCategoryᵒᵖ} (g : idemShape.{u}.obj d)
    (t : (Δ[1] : SSet.{u}).obj d) (ht : ∀ l, stdSimplex.asOrderHom t l = 1) :
    idemCollapse.app d (g, t) = idemShape.{u}.map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (nerveEquiv.symm (SingleObj.star (ULift.{u} (ZMod 2)))) := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun i j f => ?_
  change (if stdSimplex.asOrderHom t j = 0 then (show ULift.{u} (ZMod 2) from g.map f) else
    if stdSimplex.asOrderHom t i = 1 then (1 : ULift.{u} (ZMod 2)) else 0) = _
  rw [if_neg (by rw [ht]; decide)]
  rw [if_pos (ht i)]
  simp
  rfl

/-- **The vertex of a colimit of an idempotent is a retract of the object of the idempotent.** -/
theorem nonempty_retract_of_isColimitCocone_idem {C : SSet.{u}} [Quasicategory C]
    {h : idemShape.{u} ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x) :
    Nonempty (Retract (hoObj x)
      (hoObj ((ι₀ ≫ h).app _ (nerveEquiv.symm (SingleObj.star (ULift.{u} (ZMod 2))))))) := by
  obtain ⟨hx, hs⟩ := hh
  let mins : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] :=
    mapOfPair ⟨fun p => min p.1 p.2, fun p q hpq => min_le_min hpq.1 hpq.2⟩
  let pt : idemShape.{u} _⦋0⦌ := nerveEquiv.symm (SingleObj.star (ULift.{u} (ZMod 2)))
  -- the cocone at the object, and its composite with the coprojection
  let G₂ : (idemShape.{u} ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ idemCollapse)
      (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ mins) ≫ h
  let G₃ : (idemShape.{u} ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    lift (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ mins) ≫ idemCollapse)
      (snd _ _) ≫ h
  have hmin₀ : ∀ {d : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj d),
      mins.app d (s, endSimplex d 0) = endSimplex d 0 := fun s =>
    SSet.stdSimplex.ext _ _ fun l => min_eq_right (Fin.zero_le _)
  have hmin₁ : ∀ {d : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj d),
      mins.app d (s, endSimplex d 1) = s := fun s =>
    SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.le_last _)
  let a : (Δ[1] : SSet.{u}) ⟶ C := lift (SSet.const pt) (𝟙 _) ≫ h
  have hG₂₀ : ι₀ ≫ G₂ = fst _ _ ≫ ι₀ ≫ h := by
    ext d ⟨g, s⟩
    exact congrArg (h.app d) (Prod.ext (idemCollapse_app_zero g _ fun l => rfl) (hmin₀ s))
  have hG₂₁ : ι₁ ≫ G₂ = snd _ _ ≫ a := by
    ext d ⟨g, s⟩
    exact congrArg (h.app d) (Prod.ext (idemCollapse_app_one g _ fun l => rfl) (hmin₁ s))
  have hG₃₀ : ι₀ ≫ G₃ = fst _ _ ≫ ι₀ ≫ h := by
    ext d ⟨g, s⟩
    refine congrArg (h.app d) (Prod.ext (idemCollapse_app_zero g _ fun l => ?_) rfl)
    exact congrArg (fun t => stdSimplex.asOrderHom t l) (hmin₀ s)
  have hG₃₁ : ι₁ ≫ G₃ = snd _ _ ≫ SSet.const x := by
    ext d ⟨g, s⟩
    exact congrArg (fun φ : idemShape.{u} ⟶ C => φ.app d _) hx
  let e₂ : (altSlice (ι₀ ≫ h)) _⦋1⦌ := ⟨⟨G₂, a⟩, hG₂₀, hG₂₁⟩
  let e₃ : (altSlice (ι₀ ≫ h)) _⦋1⦌ := ⟨⟨G₃, SSet.const x⟩, hG₃₀, hG₃₁⟩
  have h₀ : (altSlice (ι₀ ≫ h)).δ 1 e₃ = altSlice.coconeVertex h x hx := by
    refine Subtype.ext (Prod.ext ?_ (comp_const _ _))
    ext d ⟨⟨g, s⟩, r⟩
    refine congrArg (h.app d) (Prod.ext (idemCollapse_app_zero g _ fun l => ?_) rfl)
    exact (by decide : ∀ (z : Fin 1) (a : Fin 2), min ((1 : Fin 2).succAbove z) a = 0)
      (stdSimplex.asOrderHom s l) (stdSimplex.asOrderHom r l)
  have h₁ : (altSlice (ι₀ ≫ h)).δ 0 e₃ = (altSlice (ι₀ ≫ h)).δ 0 e₂ := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext d ⟨⟨g, s⟩, r⟩
      have hr : mins.app d ((stdSimplex.δ (0 : Fin 2)).app d s, r) = r :=
        SSet.stdSimplex.ext _ _ fun l =>
          (by decide : ∀ (z : Fin 1) (a : Fin 2), min ((0 : Fin 2).succAbove z) a = a)
            (stdSimplex.asOrderHom s l) (stdSimplex.asOrderHom r l)
      exact congrArg (h.app d) (Prod.ext (congrArg (fun t => idemCollapse.app d (g, t)) hr) hr.symm)
    · ext d s
      have key : (stdSimplex.δ (0 : Fin 2)).app d s = endSimplex d 1 :=
        SSet.stdSimplex.ext _ _ fun l =>
          (by decide : ∀ z : Fin 1, (0 : Fin 2).succAbove z = 1) (stdSimplex.asOrderHom s l)
      let k := idemShape.{u}.map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op pt
      exact ((congrArg (fun v => h.app d (k, v)) key).trans
        (congrArg (fun φ : idemShape.{u} ⟶ C => φ.app d k)
          hx)).symm
  -- the map out of the colimit
  obtain ⟨σ, σ₀, σ₁⟩ := exists_boundary_one (altSlice.coconeVertex h x hx)
    ((altSlice (ι₀ ≫ h)).δ 1 e₂)
  obtain ⟨e₁⟩ := (boundary_one_extension_iff σ).1 (hs 0 σ σ₀)
  rw [σ₀, σ₁] at e₁
  let E₂ : Edge ((altSlice (ι₀ ≫ h)).δ 1 e₂) ((altSlice (ι₀ ≫ h)).δ 0 e₂) := Edge.mk e₂ rfl rfl
  let E₃ : Edge (altSlice.coconeVertex h x hx) ((altSlice (ι₀ ≫ h)).δ 0 e₂) := Edge.mk e₃ h₀ h₁
  obtain ⟨τ, hτ₀, hτ⟩ := exists_boundary_two e₁ E₂ E₃
  obtain ⟨t⟩ := hτ.1 (hs 1 τ hτ₀)
  let F := altSlice.forget (ι₀ ≫ h)
  have hc : F.app _ (altSlice.coconeVertex h x hx) = x := yonedaEquiv_const x
  have hm : F.app _ ((altSlice (ι₀ ≫ h)).δ 1 e₂) = (ι₀ ≫ h).app _ pt := by
    refine (SSet.δ_naturality_apply F (1 : Fin 2) e₂).trans ?_
    change C.δ 1 (SSet.yonedaEquiv a) = _
    refine (SSet.δ_naturality_apply _ _ _).symm.trans ?_
    exact congrArg (h.app _) (Prod.ext (const_app_vertex pt
        ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have hr : F.app _ ((altSlice (ι₀ ≫ h)).δ 0 e₂) = x := by
    rw [← h₁]
    refine (SSet.δ_naturality_apply F (0 : Fin 2) e₃).trans ?_
    change C.δ 0 (SSet.yonedaEquiv (SSet.const x)) = _
    exact (SSet.δ_naturality_apply (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) (0 : Fin 2)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm.trans (const_app_vertex x _)
  refine ⟨{ i := Truncated.HomotopyCategory.homMk ((e₁.map F).ofEq hc hm).toTruncated
            r := Truncated.HomotopyCategory.homMk ((E₂.map F).ofEq hm hr).toTruncated
            retract := ?_ }⟩
  refine (Truncated.HomotopyCategory.homMk_comp_homMk (((t.map F).ofEq rfl rfl rfl :
      Edge.CompStruct ((e₁.map F).ofEq hc hm) ((E₂.map F).ofEq hm hr)
        ((E₃.map F).ofEq hc hr))).toTruncated
    (e₀₂ := ((E₃.map F).ofEq hc hr).toTruncated)).trans ?_
  refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id _)
  refine congrArg (fun e : Edge x x => Truncated.HomotopyCategory.homMk e.toTruncated)
    (Edge.ext ?_ : (E₃.map F).ofEq hc hr = Edge.id x)
  exact const_app_edge x (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))

/-- **A full subcategory closed under retracts of an idempotent complete ∞-category is idempotent
complete.** -/
theorem isIdempotentComplete_fullSubcomplex {X : SSet.{u}} [Quasicategory X]
    (hX : SSet.IsIdempotentComplete X) {P : Set (X _⦋0⦌)}
    (hP : ∀ {x y : X _⦋0⦌}, Retract (hoObj x) (hoObj y) → y ∈ P → x ∈ P) :
    SSet.IsIdempotentComplete (fullSubcomplex X P : SSet.{u}) := by
  intro p
  obtain ⟨c, hc⟩ := hX (p ≫ (fullSubcomplex X P).ι)
  obtain ⟨r⟩ := nonempty_retract_of_isColimitCocone_idem (isColimitCocone_of_sset hc)
  rw [ι₀_coconeCylinder] at r
  have hx : coconeApex c ∈ P :=
    hP r ((vertex_mem_fullSubcomplex_iff _).1 (p.app _ _).2)
  obtain ⟨c₀, -, -, hc₀⟩ := (isFullInclusion_infinityCat_fullSubcomplex P).exists_isColimitCocone
    p hc (x := ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hx⟩) rfl
  exact ⟨c₀, hc₀⟩

end InfinityCat

end
