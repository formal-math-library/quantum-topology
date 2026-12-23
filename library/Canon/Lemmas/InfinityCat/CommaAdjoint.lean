import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.KanHomotopy

/-!
# A functor with strongly final vertices over all objects has a right adjoint

If for every vertex `d` of `D` the simplicial set `F / d` of objects over `d` has a strongly
final vertex, the chosen vertices are final over `D` in the simplicial set of arrows out of
values of `F`, so they form a section: a functor `G` with a transformation `G ≫ F ⟶ 𝟙`.  The
unit and the triangle identities are obtained by extending prisms of arrows from their ends.
(Compare Lurie, *Higher topos theory*, Proposition 5.2.4.2.)

## Main results

* `InfinityCat.arrowsFrom.exists_section`: the section.
* `InfinityCat.arrowsFrom.exists_prism_extension`: extension of prisms of arrows.
* `InfinityCat.arrowsFrom.exists_unit_prism`, `exists_left_prism`, `exists_right_prism`: the unit
  and the triangle identities.
* `InfinityCat.exists_prism_of_square`: the prism of a square with two identity sides.
* `InfinityCat.nonempty_adjunction_of_section`,
  `InfinityCat.exists_adjunction_of_overObjects`: the adjunction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

namespace arrowsFrom

variable {C D : SSet.{u}} [Quasicategory D] {F : C ⟶ D}

/-- An arrow out of a value of `F` with the object and the family of a strongly final object over
its target is final over `D`. -/
theorem isFinalOver_of_isStronglyFinal {e : D _⦋0⦌} (w : (overObjects F e) _⦋0⦌)
    (m : (arrowsFrom F) _⦋0⦌) (he : (π F).app _ m = e) (hw : IsStronglyFinal w)
    (hb : SSet.yonedaEquiv.symm m ≫ base F = SSet.yonedaEquiv.symm w ≫ overObjects.base F e)
    (hh : homotopy (SSet.yonedaEquiv.symm m) = overObjects.homotopy (SSet.yonedaEquiv.symm w)) :
    IsFinalOver (π F) m := by
  subst he
  refine isFinalOver_π m ?_
  have : overObjects.ofArrow m = w := by
    rw [overObjects.ofArrow, ← SSet.yonedaEquiv.eq_symm_apply]
    refine overObjects.hom_ext ?_ ?_
    · rw [overObjects.mk_base, hb]
    · rw [overObjects.homotopy_mk, hh]
  rwa [this]

/-- A strongly final object over `d` gives an arrow to `d` that is final over `D`. -/
theorem exists_isFinalOver {d : D _⦋0⦌} (u : (overObjects F d) _⦋0⦌) (hu : IsStronglyFinal u) :
    ∃ m : (arrowsFrom F) _⦋0⦌, (π F).app _ m = d ∧ IsFinalOver (π F) m := by
  let f := SSet.yonedaEquiv.symm u
  let g := mk (f ≫ overObjects.base F d) (overObjects.homotopy f) (overObjects.ι₀_homotopy f)
  have hm : (π F).app _ (SSet.yonedaEquiv g) = d := by
    rw [← SSet.yonedaEquiv_comp, ← ι₁_homotopy, homotopy_mk, overObjects.ι₁_homotopy,
      ← Equiv.eq_symm_apply, SSet.yonedaEquiv_symm_zero]
  refine ⟨_, hm, isFinalOver_of_isStronglyFinal u _ hm hu ?_ ?_⟩
  · rw [Equiv.symm_apply_apply, mk_base]
  · rw [Equiv.symm_apply_apply, homotopy_mk]

/-- If every `F / d` has a strongly final vertex, `arrowsFrom F` has a section over `D` whose
values are final over `D`. -/
theorem exists_section (h : ∀ d, ∃ u : (overObjects F d) _⦋0⦌, IsStronglyFinal u) :
    ∃ s : D ⟶ arrowsFrom F, s ≫ π F = 𝟙 D ∧ ∀ d, IsFinalOver (π F) (s.app _ d) := by
  choose u hu using h
  choose m hm hfin using fun d => exists_isFinalOver (u d) (hu d)
  obtain ⟨s, hs, hsπ⟩ := IsFinalOver.exists_extension_vertices m (𝟙 D) hm fun _ _ _ => hfin _
  exact ⟨s, hsπ, fun d => (hs d).symm ▸ hfin d⟩

omit [Quasicategory D] in
/-- A prism of arrows given on the boundary extends over a given prism of targets if its values
at the last vertex are final over the base. -/
theorem exists_prism_extension {B Z S : SSet.{u}} {p : Z ⟶ S} {n : ℕ}
    (f : B ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ Z) (v : B ⊗ Δ[n + 1] ⟶ S)
    (hfv : f ≫ p = (B ◁ ∂Δ[n + 1].ι) ≫ v)
    (hf : ∀ b, IsFinalOver p (f.app (op ⦋0⦌) (b, boundaryVertex n (Fin.last (n + 1))))) :
    ∃ W : B ⊗ Δ[n + 1] ⟶ Z, (B ◁ ∂Δ[n + 1].ι) ≫ W = f ∧ W ≫ p = v := by
  let A : (B ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage (snd B Δ[n + 1])
  have hA : ∀ x, x ∈ A.obj (op ⦋0⦌) := fun x => by
    change x.2 ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
    simp [boundary_obj_eq_univ]
  let e : (A : SSet.{u}) ⟶ B ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro k _ ⟨x, rfl⟩
      exact x.2))
  obtain ⟨W, hW, hWp⟩ := IsFinalOver.exists_extension A hA (e ≫ f) v (by
      rw [Category.assoc, hfv]
      rfl) fun m b _ hbA => by
    have hlast : b.2 (Fin.last (m + 1)) = Fin.last (n + 1) := by
      have hsurj : Function.Surjective (stdSimplex.asOrderHom b.2) := by
        by_contra h
        exact hbA h
      obtain ⟨i, hi⟩ := hsurj (Fin.last (n + 1))
      exact le_antisymm (Fin.le_last _)
        (hi.symm.le.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last i)))
    refine Eq.mpr (congrArg (IsFinalOver p) ?_)
      (hf (B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1))
    exact congrArg (fun q => f.app (op ⦋0⦌) q) (Prod.ext rfl
      (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => hlast)))
  refine ⟨W, ?_, hWp⟩
  have hle : Subfunctor.range (B ◁ ∂Δ[n + 1].ι) ≤ A := by
    rintro k _ ⟨x, rfl⟩
    exact x.2.2
  exact congrArg (fun g => (Subcomplex.lift (B ◁ ∂Δ[n + 1].ι) hle : _ ⟶ (A : SSet.{u})) ≫ g) hW

/-- The identity arrows on the values of `F`. -/
noncomputable def idArrow (F : C ⟶ D) : C ⟶ arrowsFrom F :=
  mk (𝟙 C) (fst _ _ ≫ F) (by rw [ι₀_fst_assoc, Category.id_comp])

omit [Quasicategory D] in
/-- An identity arrow lies at its object of `C`. -/
theorem idArrow_base : idArrow F ≫ base F = 𝟙 C :=
  mk_base _ _ _

omit [Quasicategory D] in
/-- An identity arrow has constant homotopy. -/
theorem homotopy_idArrow : homotopy (idArrow F) = fst _ _ ≫ F :=
  homotopy_mk _ _ _

omit [Quasicategory D] in
/-- An identity arrow ends at the value of `F`. -/
theorem idArrow_π : idArrow F ≫ π F = F := by
  rw [← ι₁_homotopy, homotopy_idArrow, ι₁_fst_assoc]

variable {s : D ⟶ arrowsFrom F}

omit [Quasicategory D] in
/-- For a section with final values there is a prism from any map to the values of the section
at its base. -/
theorem exists_prism_to_section {B Z S : SSet.{u}} {p : Z ⟶ S} {s : S ⟶ Z} (hsp : s ≫ p = 𝟙 S)
    (hfin : ∀ x, IsFinalOver p (s.app _ x)) (a : B ⟶ Z) :
    ∃ W : B ⊗ Δ[1] ⟶ Z, ι₀ ≫ W = a ∧ ι₁ ≫ W = (a ≫ p) ≫ s ∧ W ≫ p = fst _ _ ≫ a ≫ p := by
  obtain ⟨σ₁, hσ₁⟩ := boundary.exists_desc₁ (X := (ihom B).obj Z)
    ![curry (fst _ _ ≫ (a ≫ p) ≫ s), curry (fst _ _ ≫ a)]
  have hW' : ∀ i, (B ◁ boundary.ι i) ≫ uncurry σ₁ =
      fst _ _ ≫ ![(a ≫ p) ≫ s, a] i := fun i => by
    rw [← uncurry_natural_left, hσ₁]
    fin_cases i <;> exact uncurry_curry _
  obtain ⟨W, hW, hWp⟩ := exists_prism_extension (p := p) (uncurry σ₁)
    (fst B Δ[1] ≫ a ≫ p) (by
      refine curry_injective (boundary.hom_ext fun i => ?_)
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry ?_
      rw [← Category.assoc, hW', Category.assoc, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
      fin_cases i
      · change fst _ _ ≫ ((a ≫ p) ≫ s) ≫ p = _
        rw [Category.assoc (a ≫ p), hsp, Category.comp_id]
      · rfl)
    fun b => by
      have hb := congrArg (fun g : B ⊗ (Δ[0] : SSet.{u}) ⟶ _ =>
        g.app (op ⦋0⦌) (b, stdSimplex.obj₀Equiv.symm 0)) (hW' 0)
      refine Eq.mpr (congrArg (IsFinalOver _) ?_) (hfin ((a ≫ p).app _ b))
      refine Eq.trans ?_ hb
      exact congrArg (fun q => (uncurry σ₁).app (op ⦋0⦌) (b, q))
        (boundary_ι_app_vertex 0 0 0).symm
  have hW₀ : ι₀ ≫ W = a := by
    have := congrArg (fun g => lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      (B ◁ boundary.ι 1) ≫ g) hW
    simp only [hW'] at this
    rw [lift_fst_assoc, Category.id_comp, ← whiskerLeft_comp_assoc, boundary.ι_ι,
      SSet.KanHomotopy.whiskerLeft_δ_one, Category.assoc, lift_fst_assoc, Category.id_comp] at this
    exact this
  have hW₁ : ι₁ ≫ W = (a ≫ p) ≫ s := by
    have := congrArg (fun g => lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      (B ◁ boundary.ι 0) ≫ g) hW
    simp only [hW'] at this
    rw [lift_fst_assoc, Category.id_comp, ← whiskerLeft_comp_assoc, boundary.ι_ι,
      SSet.KanHomotopy.whiskerLeft_δ_zero, Category.assoc, lift_fst_assoc, Category.id_comp] at this
    exact this
  exact ⟨W, hW₀, hW₁, hWp⟩

omit [Quasicategory D] in
/-- For a section with values final over `D` there is a prism from the identity arrows to the
values of the section at the values of `F`. -/
theorem exists_unit_prism (hsπ : s ≫ π F = 𝟙 D) (hfin : ∀ d, IsFinalOver (π F) (s.app _ d)) :
    ∃ W : C ⊗ Δ[1] ⟶ arrowsFrom F, ι₀ ≫ W = idArrow F ∧ ι₁ ≫ W = F ≫ s ∧
      W ≫ π F = fst _ _ ≫ F := by
  obtain ⟨W, hW₀, hW₁, hWπ⟩ := exists_prism_to_section hsπ hfin (idArrow F)
  rw [idArrow_π] at hW₁ hWπ
  exact ⟨W, hW₀, hW₁, hWπ⟩

omit [Quasicategory D] in
/-- A prism of identity arrows and values of a section gives the triangle identity of the right
adjoint. -/
theorem exists_right_prism (hsπ : s ≫ π F = 𝟙 D) (hfin : ∀ d, IsFinalOver (π F) (s.app _ d))
    {W : C ⊗ Δ[1] ⟶ arrowsFrom F} (hW₀ : ι₀ ≫ W = idArrow F) (hW₁ : ι₁ ≫ W = F ≫ s)
    (hWπ : W ≫ π F = fst _ _ ≫ F) :
    ∃ τ : D ⊗ Δ[2] ⟶ C, (D ◁ SSet.stdSimplex.δ 2) ≫ τ = ((s ≫ base F) ▷ Δ[1]) ≫ W ≫ base F ∧
      (D ◁ SSet.stdSimplex.δ 0) ≫ τ = homotopy s ≫ s ≫ base F ∧
      (D ◁ SSet.stdSimplex.δ 1) ≫ τ = fst D Δ[1] ≫ s ≫ base F := by
  let G : D ⟶ C := s ≫ base F
  let ε : D ⊗ Δ[1] ⟶ D := homotopy s
  let p : C ⟶ arrowsFrom F := idArrow F
  have ε₀ : ι₀ ≫ ε = G ≫ F := ι₀_homotopy s
  have ε₁ : ι₁ ≫ ε = 𝟙 D := (ι₁_homotopy s).trans hsπ
  let R : (D ⊗ Δ[1]) ⊗ Δ[1] ⟶ D :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
      mapOfPair ⟨fun x => min x.1 x.2, fun _ _ h => min_le_min h.1 h.2⟩) ≫ ε
  have hR₀ : ι₀ ≫ R = (fst _ _ ≫ G) ≫ F := by
    rw [Category.assoc, ← ε₀]
    ext ⟨⟨q⟩⟩ ⟨x, t⟩
    exact congrArg (fun y => ε.app _ (x, y))
      (SSet.stdSimplex.ext _ _ fun l => min_eq_right (Fin.zero_le (t l)))
  let Q : D ⊗ Δ[1] ⟶ arrowsFrom F := arrowsFrom.mk (fst _ _ ≫ G) R hR₀
  have hQπ : Q ≫ arrowsFrom.π F = ε := by
    rw [← arrowsFrom.ι₁_homotopy, homotopy_mk]
    ext ⟨⟨q⟩⟩ ⟨x, t⟩
    exact congrArg (fun y => ε.app _ (x, y))
      (SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.le_last (t l)))
  have hQ₀ : ι₀ ≫ Q = G ≫ p := by
    refine arrowsFrom.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, mk_base, idArrow_base,
        ι₀_fst_assoc, Category.comp_id]
    · rw [homotopy_comp, homotopy_comp, homotopy_mk,
        homotopy_idArrow, whiskerRight_fst_assoc, ← ε₀]
      ext ⟨⟨q⟩⟩ ⟨x, t⟩
      exact congrArg (fun y => ε.app _ (x, y))
        (SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.zero_le (t l)))
  have hQ₁ : ι₁ ≫ Q = s := by
    refine arrowsFrom.hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, ι₁_fst_assoc]
    · rw [homotopy_comp, homotopy_mk]
      ext ⟨⟨q⟩⟩ ⟨x, t⟩
      exact congrArg (fun y => ε.app _ (x, y))
        (SSet.stdSimplex.ext _ _ fun l => min_eq_right (Fin.le_last (t l)))
  let a : D ⊗ Δ[1] ⟶ arrowsFrom F := (G ▷ Δ[1]) ≫ W
  let b : D ⊗ Δ[1] ⟶ arrowsFrom F := ε ≫ s
  have face : ∀ {g : D ⊗ Δ[1] ⟶ arrowsFrom F} (i : Fin 2) {k : D ⟶ _},
      (![ι₁, ι₀] i : D ⟶ D ⊗ Δ[1]) ≫ g = k →
      (D ◁ stdSimplex.δ (n := 0) i) ≫ g = fst _ _ ≫ k := fun {g} i {k} hk => by
    rw [← hk, ← Category.assoc]
    refine congrArg (· ≫ g) ?_
    fin_cases i
    exacts [SSet.KanHomotopy.whiskerLeft_δ_zero, SSet.KanHomotopy.whiskerLeft_δ_one]
  have ha₁ : ι₁ ≫ a = G ≫ F ≫ s := by rw [ι₁_comp_assoc, hW₁]
  have ha₀ : ι₀ ≫ a = G ≫ p := by rw [ι₀_comp_assoc, hW₀]
  have hb₁ : ι₁ ≫ b = s := by rw [← Category.assoc, ε₁, Category.id_comp]
  have hb₀ : ι₀ ≫ b = G ≫ F ≫ s := by rw [← Category.assoc, ε₀, Category.assoc]
  obtain ⟨σ₂, hσ₂⟩ := boundary.exists_desc (X := (ihom D).obj (arrowsFrom F)) (n := 0)
    ![curry b, curry Q, curry a] (by
      intro j k hjk
      fin_cases j <;> fin_cases k <;> first | exact absurd hjk (by decide) | skip
      all_goals refine (curry_natural_left _ _).symm.trans (Eq.trans ?_ (curry_natural_left _ _))
      · exact congrArg curry ((face 0 hb₁).trans (face 0 hQ₁).symm)
      · exact congrArg curry ((face 1 hb₀).trans (face 0 ha₁).symm)
      · exact congrArg curry ((face 1 hQ₀).trans (face 1 ha₀).symm))
  have hσ₂' : ∀ i, (D ◁ boundary.ι i) ≫ uncurry σ₂ = ![b, Q, a] i := fun i => by
    rw [← uncurry_natural_left, hσ₂]
    fin_cases i <;> exact uncurry_curry _
  obtain ⟨T, hT, -⟩ := arrowsFrom.exists_prism_extension (p := arrowsFrom.π F)
    (uncurry σ₂) ((D ◁ stdSimplex.σ (n := 1) 0) ≫ ε) (by
      refine curry_injective (boundary.hom_ext fun i => ?_)
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry ?_
      rw [← Category.assoc, hσ₂', ← Category.assoc, ← whiskerLeft_comp, boundary.ι_ι]
      fin_cases i
      · change b ≫ _ = _
        rw [Category.assoc, hsπ, Category.comp_id]
        ext ⟨⟨q⟩⟩ ⟨x, t⟩
        exact congrArg (fun y => ε.app _ (x, y)) (SSet.stdSimplex.ext _ _ fun l => ((by decide :
          ∀ r : Fin 2, Fin.predAbove 0 ((0 : Fin 3).succAbove r) = r) (t l)).symm)
      · change Q ≫ _ = _
        rw [hQπ]
        ext ⟨⟨q⟩⟩ ⟨x, t⟩
        exact congrArg (fun y => ε.app _ (x, y)) (SSet.stdSimplex.ext _ _ fun l => ((by decide :
          ∀ r : Fin 2, Fin.predAbove 0 ((1 : Fin 3).succAbove r) = r) (t l)).symm)
      · change a ≫ _ = _
        rw [Category.assoc, hWπ, whiskerRight_fst_assoc, ← ε₀]
        ext ⟨⟨q⟩⟩ ⟨x, t⟩
        exact congrArg (fun y => ε.app _ (x, y)) (SSet.stdSimplex.ext _ _ fun l => ((by decide :
          ∀ r : Fin 2, Fin.predAbove 0 ((2 : Fin 3).succAbove r) = 0) (t l)).symm))
    fun x => by
      have hb := congrArg (fun g : D ⊗ (Δ[1] : SSet.{u}) ⟶ _ =>
        g.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 1)) (hσ₂' 0)
      refine Eq.mpr (congrArg (IsFinalOver _) ?_) (hfin x)
      refine Eq.trans ?_ (hb.trans (congrArg (fun g => g.app _ x) hb₁))
      exact congrArg (fun q => (uncurry σ₂).app (op ⦋0⦌) (x, q))
        (boundary_ι_app_vertex 1 0 1).symm
  have hT' : ∀ i, (D ◁ stdSimplex.δ i) ≫ T = ![b, Q, a] i := fun i => by
    rw [← hσ₂', ← hT, ← Category.assoc, ← whiskerLeft_comp, boundary.ι_ι]
  refine ⟨T ≫ arrowsFrom.base F, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hT' 2]
    exact Category.assoc _ _ _
  · rw [← Category.assoc, hT' 0]
    exact Category.assoc _ _ _
  · rw [← Category.assoc, hT' 1]
    exact mk_base _ _ hR₀


end arrowsFrom

/-- A square of transformations with two identity sides gives a prism with the other two sides
and an identity as faces. -/
theorem exists_prism_of_square {C D : SSet.QCat.{u}} {F g : C ⟶ D}
    (H : (C.obj ⊗ Δ[1]) ⊗ Δ[1] ⟶ D.obj) {a b : C.obj ⊗ Δ[1] ⟶ D.obj}
    (ha : ι₀ ≫ H = a) (hb : (ι₁ ▷ Δ[1]) ≫ H = b) (hleft : (ι₀ ▷ Δ[1]) ≫ H = fst _ _ ≫ F.hom)
    (htop : ι₁ ≫ H = fst _ _ ≫ F.hom) (a₀ : ι₀ ≫ a = F.hom) (a₁ : ι₁ ≫ a = g.hom)
    (b₀ : ι₀ ≫ b = g.hom) (b₁ : ι₁ ≫ b = F.hom) :
    ∃ σ : C.obj ⊗ Δ[2] ⟶ D.obj, (C.obj ◁ SSet.stdSimplex.δ 2) ≫ σ = a ∧
      (C.obj ◁ SSet.stdSimplex.δ 0) ≫ σ = b ∧
      (C.obj ◁ SSet.stdSimplex.δ 1) ≫ σ = fst C.obj Δ[1] ≫ F.hom := by
  let half : Fin 2 → (C.obj ⊗ Δ[2] ⟶ (C.obj ⊗ Δ[1]) ⊗ Δ[1]) := fun i =>
    lift (lift (fst _ _) (snd _ _ ≫ stdSimplex.σ i)) (snd _ _ ≫ stdSimplex.σ (1 - i))
  let c : C.obj ⊗ Δ[1] ⟶ D.obj := lift (𝟙 _) (snd _ _) ≫ H
  have c₀ : ι₀ ≫ c = F.hom := by
    refine Eq.trans ?_ ((congrArg (ι₀ ≫ ·) ha).trans a₀)
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have c₁ : ι₁ ≫ c = F.hom := by
    refine Eq.trans ?_ ((congrArg (ι₁ ≫ ·) htop).trans (ι₁_fst_assoc _ _))
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have h₀ : (C.obj ◁ stdSimplex.δ (n := 1) 2) ≫ half 1 ≫ H = a := by
    rw [← ha]
    ext ⟨⟨q⟩⟩ ⟨x, t⟩
    refine congrArg (fun y => H.app _ y) (Prod.ext (Prod.ext rfl ?_) ?_) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_
    · exact (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((2 : Fin 3).succAbove r) = r) (t l)
    · exact (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((2 : Fin 3).succAbove r) = 0) (t l)
  have h₁ : (C.obj ◁ stdSimplex.δ (n := 1) 0) ≫ half 1 ≫ H = b := by
    rw [← hb]
    ext ⟨⟨q⟩⟩ ⟨x, t⟩
    refine congrArg (fun y => H.app _ y) (Prod.ext (Prod.ext rfl ?_) ?_) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_
    · exact (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((0 : Fin 3).succAbove r) = 1) (t l)
    · exact (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((0 : Fin 3).succAbove r) = r) (t l)
  have h₀' : (C.obj ◁ stdSimplex.δ (n := 1) 2) ≫ half 0 ≫ H = fst _ _ ≫ F.hom := by
    rw [← hleft]
    ext ⟨⟨q⟩⟩ ⟨x, t⟩
    refine congrArg (fun y => H.app _ y) (Prod.ext (Prod.ext rfl ?_) ?_) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_
    · exact (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((2 : Fin 3).succAbove r) = 0) (t l)
    · exact (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((2 : Fin 3).succAbove r) = r) (t l)
  have h₁' : (C.obj ◁ stdSimplex.δ (n := 1) 0) ≫ half 0 ≫ H = fst _ _ ≫ F.hom := by
    rw [← htop]
    ext ⟨⟨q⟩⟩ ⟨x, t⟩
    refine congrArg (fun y => H.app _ y) (Prod.ext (Prod.ext rfl ?_) ?_) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_
    · exact (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((0 : Fin 3).succAbove r) = r) (t l)
    · exact (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((0 : Fin 3).succAbove r) = 1) (t l)
  have hdiag : ∀ i : Fin 2, (C.obj ◁ stdSimplex.δ (n := 1) 1) ≫ half i ≫ H = c := fun i => by
    ext ⟨⟨q⟩⟩ ⟨x, t⟩
    refine congrArg (fun y => H.app _ y) (Prod.ext (Prod.ext rfl ?_) ?_) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_
    · exact (by decide : ∀ (i r : Fin 2), Fin.predAbove i ((1 : Fin 3).succAbove r) = r) i (t l)
    · exact (by decide : ∀ (i r : Fin 2),
        Fin.predAbove (1 - i) ((1 : Fin 3).succAbove r) = r) i (t l)
  let : Category (C ⟶ D) := TwoCells.homCategoryQCat C D
  refine (TwoCells.twoCell_comp_twoCell_iff (g := g) a
    b (fst _ _ ≫ F.hom) a₀ a₁ b₀ b₁ (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _)).1 ?_
  rw [(TwoCells.twoCell_comp_twoCell_iff _ _ c a₀ a₁ b₀ b₁ c₀ c₁).2
      ⟨half 1 ≫ H, h₀, h₁, hdiag 1⟩,
    ← (TwoCells.twoCell_comp_twoCell_iff (g := F) (fst _ _ ≫ F.hom) (fst _ _ ≫ F.hom) c
        (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) c₀ c₁).2
      ⟨half 0 ≫ H, h₀', h₁', hdiag 0⟩, TwoCells.twoCell_fst, Category.id_comp]

namespace arrowsFrom

/-- A prism of identity arrows and values of a section gives the triangle identity of the left
adjoint. -/
theorem exists_left_prism {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    {s : D.obj ⟶ arrowsFrom F.hom} (hsπ : s ≫ π F.hom = 𝟙 D.obj)
    (hG : G.hom = s ≫ base F.hom) {W : C.obj ⊗ Δ[1] ⟶ arrowsFrom F.hom}
    (hW₀ : ι₀ ≫ W = idArrow F.hom) (hW₁ : ι₁ ≫ W = F.hom ≫ s)
    (hWπ : W ≫ π F.hom = fst _ _ ≫ F.hom) :
    ∃ σ : C.obj ⊗ Δ[2] ⟶ D.obj, (C.obj ◁ SSet.stdSimplex.δ 2) ≫ σ = (W ≫ base F.hom) ≫ F.hom ∧
      (C.obj ◁ SSet.stdSimplex.δ 0) ≫ σ = (F.hom ▷ Δ[1]) ≫ homotopy s ∧
      (C.obj ◁ SSet.stdSimplex.δ 1) ≫ σ = fst C.obj Δ[1] ≫ F.hom := by
  refine exists_prism_of_square (g := F ≫ G ≫ F) (homotopy W) (ι₀_homotopy W) ?_ ?_
    ((ι₁_homotopy W).trans hWπ) ?_ ?_ ?_ ?_
  · rw [← homotopy_comp, hW₁, homotopy_comp]
  · rw [← homotopy_comp, hW₀, homotopy_idArrow]
  · rw [← Category.assoc, ← Category.assoc, hW₀, idArrow_base, Category.id_comp]
  · rw [← Category.assoc, ← Category.assoc, hW₁, Category.assoc F.hom, ← hG]
    exact Category.assoc _ _ _
  · rw [ι₀_comp_assoc, ι₀_homotopy, ← hG]
    rfl
  · rw [ι₁_comp_assoc, ι₁_homotopy, hsπ, Category.comp_id]

end arrowsFrom

/-- A section of `arrowsFrom F` over `D` with values final over `D` gives an adjunction. -/
theorem nonempty_adjunction_of_section {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    {s : D.obj ⟶ arrowsFrom F.hom} (hsπ : s ≫ arrowsFrom.π F.hom = 𝟙 D.obj)
    (hfin : ∀ d, IsFinalOver (arrowsFrom.π F.hom) (s.app _ d))
    (hG : G.hom = s ≫ arrowsFrom.base F.hom) : Nonempty (Adjunction F G) := by
  obtain ⟨W, hW₀, hW₁, hWπ⟩ := arrowsFrom.exists_unit_prism hsπ hfin
  exact ⟨{
    unit := W ≫ arrowsFrom.base F.hom
    counit := arrowsFrom.homotopy s
    ι₀_unit := by rw [← Category.assoc, hW₀, arrowsFrom.idArrow_base]
    ι₁_unit := by rw [← Category.assoc, hW₁, Category.assoc, ← hG]
    ι₀_counit := (arrowsFrom.ι₀_homotopy s).trans (congrArg (· ≫ F.hom) hG.symm)
    ι₁_counit := (arrowsFrom.ι₁_homotopy s).trans hsπ
    left_triangle := arrowsFrom.exists_left_prism hsπ hG hW₀ hW₁ hWπ
    right_triangle := by
      rw [hG]
      exact arrowsFrom.exists_right_prism hsπ hfin hW₀ hW₁ hWπ }⟩

/-- A functor `F` for which every `F / d` has a strongly final vertex has a right adjoint. -/
theorem exists_adjunction_of_overObjects {C D : SSet.QCat.{u}} (F : C ⟶ D)
    (h : ∀ d, ∃ u : (overObjects F.hom d) _⦋0⦌, IsStronglyFinal u) :
    ∃ G : D ⟶ C, Nonempty (Adjunction F G) := by
  have : Quasicategory D.obj := D.property
  obtain ⟨s, hsπ, hfin⟩ := arrowsFrom.exists_section h
  exact ⟨ObjectProperty.homMk (s ≫ arrowsFrom.base F.hom),
    nonempty_adjunction_of_section hsπ hfin rfl⟩

end InfinityCat
