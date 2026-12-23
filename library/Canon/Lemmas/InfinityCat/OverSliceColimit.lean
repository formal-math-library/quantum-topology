import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.OverSliceSquare
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# Colimits in the fat slice over a diagram

For a quasicategory `C`, a diagram `t : Y ⟶ C` and a diagram `p : K ⟶ C // t`, the colimits of
`p` are created by the projection `C // t ⟶ C` (Joyal; Lurie, Proposition 1.2.13.8).

* `InfinityCat.IsColimitCocone.of_comp_forget`: a cocone in the slice that projects to a colimit
  cocone is a colimit cocone.
* `InfinityCat.altSliceOver.exists_isColimitCocone`: a diagram whose projection has a colimit
  has a colimit lying over it.
* `InfinityCat.altSliceOver.isColimitCocone_comp_forget`: the projection preserves the colimit
  of such a diagram.
* `InfinityCat.HasColimitsOfShape.altSliceOver`,
  `InfinityCat.HasColimitsOfShape.preservesColimitsOfShape_forget`: the two statements for all
  diagrams of a shape.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K Y C : SSet.{u}} {t : Y ⟶ C}

/-- The simplicial subset of a product of maps to `Δ[1]` where `f` is at most `g`. -/
def leSubcomplex {X : SSet.{u}} (f g : X ⟶ Δ[1]) : X.Subcomplex where
  obj d := {x | ∀ k, (stdSimplex.objEquiv (f.app d x)).toOrderHom k ≤
    (stdSimplex.objEquiv (g.app d x)).toOrderHom k}
  map φ x hx k := by
    rw [NatTrans.naturality_apply f, NatTrans.naturality_apply g]
    exact hx _

/-- The sum `Δ[1] ⊗ Δ[1] ⟶ Δ[2]`. -/
def addOne : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun x ↦ ⟨x.1.val + x.2.val, by omega⟩, fun _ _ h ↦
    Fin.mk_le_mk.2 (Nat.add_le_add h.1 h.2)⟩

namespace altSliceOver

variable [Quasicategory C]

/-- Maps to the slice of `C // t` under `p` extend over a map to the slice of `C` under the
projection of `p` when the latter starts at a strongly initial vertex outside the subset. -/
theorem exists_lift_altSlice (p : K ⟶ altSliceOver t) {Z : SSet.{u}} {A : Z.Subcomplex}
    (σ : (A : SSet.{u}) ⟶ altSlice p) (u : Z ⟶ altSlice (p ≫ forget t))
    (hσu : A.ι ≫ u = σ ≫ altSlice.postcomp (forget t) rfl)
    {x : (altSlice (p ≫ forget t)) _⦋0⦌} (hx : IsStronglyInitial x)
    (hu : ∀ (m : ℕ) (z : Z _⦋m⦌), z ∉ A.obj (op ⦋m⦌) →
      u.app _ (Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z) = x) :
    ∃ τ : Z ⟶ altSlice p, A.ι ≫ τ = σ ∧ τ ≫ altSlice.postcomp (forget t) rfl = u := by
  obtain ⟨U, v, hU₀, hU₁, rfl⟩ := altSlice.exists_lift_eq u
  obtain ⟨G, g, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  rw [altSlice.comp_lift, altSlice.lift_postcomp] at hσu
  obtain ⟨hGU, hgv⟩ := altSlice.eq_of_lift_eq hσu
  let P : (K ⊗ Y) ⊗ Δ[1] ⟶ C := (p ▷ Y ▷ Δ[1]) ≫ eval t
  let H : (((K ⊗ (A : SSet.{u})) ⊗ Δ[1]) ⊗ Y) ⊗ Δ[1] ⟶ C := (G ▷ Y ▷ Δ[1]) ≫ eval t
  let ga : ((A : SSet.{u}) ⊗ Y) ⊗ Δ[1] ⟶ C := (g ▷ Y ▷ Δ[1]) ≫ eval t
  have hev₀ : ∀ d (q : (altSliceOver t).obj d) (y : Y.obj d),
      (eval t).app d ((q, y), endSimplex d 0) = (forget t).app d q :=
    fun d q y ↦ congrArg (fun f ↦ f.app d (q, y)) (ι₀_eval t)
  have hev₁ : ∀ d (q : (altSliceOver t).obj d) (y : Y.obj d),
      (eval t).app d ((q, y), endSimplex d 1) = t.app d y :=
    fun d q y ↦ congrArg (fun f ↦ f.app d (q, y)) (ι₁_eval t)
  have hP₀ : ∀ d k y, P.app d ((k, y), endSimplex d 0) = (p ≫ forget t).app d k :=
    fun d k y ↦ hev₀ d _ y
  have hP₁ : ∀ d k y, P.app d ((k, y), endSimplex d 1) = t.app d y := fun d k y ↦ hev₁ d _ y
  have hHs₀ : ∀ d k a y r, H.app d ((((k, a), endSimplex d 0), y), r) = P.app d ((k, y), r) :=
    fun d k a y r ↦ congrArg (fun q ↦ (eval t).app d ((q, y), r))
      (congrArg (fun f ↦ f.app d (k, a)) hG₀)
  have hHs₁ : ∀ d k a y r, H.app d ((((k, a), endSimplex d 1), y), r) = ga.app d ((a, y), r) :=
    fun d k a y r ↦ congrArg (fun q ↦ (eval t).app d ((q, y), r))
      (congrArg (fun f ↦ f.app d (k, a)) hG₁)
  have hHr₀ : ∀ d k (a : (A : SSet.{u}).obj d) y s,
      H.app d ((((k, a), s), y), endSimplex d 0) = U.app d ((k, a.1), s) :=
    fun d k a y s ↦ (hev₀ d _ y).trans (congrArg (fun f ↦ f.app d ((k, a), s)) hGU).symm
  have hHr₁ : ∀ d k a y s, H.app d ((((k, a), s), y), endSimplex d 1) = t.app d y :=
    fun d k a y s ↦ hev₁ d _ y
  have hga₀ : ∀ d (a : (A : SSet.{u}).obj d) y,
      ga.app d ((a, y), endSimplex d 0) = v.app d a.1 :=
    fun d a y ↦ (hev₀ d _ y).trans (congrArg (fun f ↦ f.app d a) hgv).symm
  have hga₁ : ∀ d a y, ga.app d ((a, y), endSimplex d 1) = t.app d y :=
    fun d a y ↦ hev₁ d _ y
  obtain ⟨T, hT, hT₀₁, hT₁₂⟩ := exists_lowerTriangle (Z := Z) hP₁ hHs₀ hHr₁
  obtain ⟨Φ, φ, hΦc₀, hΦc₁, hΦe₀, hΦe₁, hΦA, hφ₀, hφ₁, hφA⟩ :=
    exists_upperPath (hU₀ := hU₀) (hU₁ := hU₁) hx hu hP₀ hHs₀ hHs₁ hHr₀ hga₀ hga₁ hT hT₀₁ hT₁₂
  obtain ⟨S, hS, hS₀₁, hS₁₂, hS₀₂⟩ :=
    exists_matchingTriangle hP₀ hT hT₀₁ hT₁₂ hΦc₀ hΦe₁ hΦA
  let Q : SSet.{u} := (((K ⊗ Z) ⊗ Δ[1]) ⊗ Y) ⊗ Δ[1]
  let sC : Q ⟶ Δ[1] := fst _ _ ≫ fst _ _ ≫ snd _ _
  let rC : Q ⟶ Δ[1] := snd _ _
  let PA : Q.Subcomplex := A.preimage (fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ snd K Z)
  let Up : Q.Subcomplex := leSubcomplex rC sC
  let Lo : Q.Subcomplex := leSubcomplex sC rC
  let up : Q ⟶ C := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ fst K Z)
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
        (fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ snd K Z) (fst _ _ ≫ snd _ _)) rC)) sC ≫ Φ
  let lo : Q ⟶ C := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _))
    (CartesianMonoidalCategory.lift rC sC ≫ addOne) ≫ S
  have hF : ∀ d q, (Up.obj d q ∨ Lo.obj d q) := fun d q ↦
    Classical.or_iff_not_imp_left.2 fun h ↦ by
      obtain ⟨⟨m⟩⟩ := d
      obtain ⟨⟨⟨⟨k, z⟩, s⟩, y⟩, r⟩ := q
      intro j
      change s j ≤ r j
      by_contra hj
      refine h fun i ↦ ?_
      change r i ≤ s i
      by_contra hi
      have key : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
      obtain ⟨hsi, hri⟩ := key _ _ (not_le.1 hi)
      obtain ⟨hrj, hsj⟩ := key _ _ (not_le.1 hj)
      rcases le_total i j with hij | hij
      · exact absurd ((stdSimplex.objEquiv r).toOrderHom.monotone hij)
          (not_le.2 (show r j < r i by rw [hrj, hri]; decide))
      · exact absurd ((stdSimplex.objEquiv s).toOrderHom.monotone hij)
          (not_le.2 (show s i < s j by rw [hsi, hsj]; decide))
  obtain ⟨F, hFU, hFL⟩ := exists_glue Up Lo ⊤ (fun d q _ ↦ hF d q)
    (Up.ι ≫ up) (Lo.ι ≫ lo) (by
    rintro ⟨⟨m⟩⟩ ⟨⟨⟨⟨k, z⟩, s⟩, y⟩, r⟩ hU hL
    obtain rfl : r = s := stdSimplex.ext _ _ fun j ↦ le_antisymm (hU j) (hL j)
    change Φ.app _ ((k, ((z, y), r)), r) = S.app _ (((k, z), y), addOne.app _ (r, r))
    have hmem : ∀ i : Fin 2, (⟨i.val + i.val, by omega⟩ : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by
      decide
    refine Eq.trans ?_ (hS₀₂ _ k z y _ ((stdSimplex.mem_face_iff _ _).2 fun j ↦ hmem (r j))).symm
    have hr : (stdSimplex.map (SimplexCategory.σ 0)).app _ (addOne.app _ (r, r)) = r :=
      stdSimplex.ext _ _ fun j ↦ by
        have key : ∀ i : Fin 2,
            Fin.predAbove 0 (⟨i.val + i.val, by omega⟩ : Fin 3) = i := by decide
        exact key (r j)
    rw [hr])
  let N : Q ⟶ C := (Subcomplex.topIso Q).inv ≫ F
  have hNU : ∀ d q, q ∈ Up.obj d → N.app d q = up.app d q := fun d q h ↦ hFU d q trivial h
  have hNL : ∀ d q, q ∈ Lo.obj d → N.app d q = lo.app d q := fun d q h ↦ hFL d q trivial h
  have hN₀ : ι₀ ≫ N = fst _ Y ≫ U := by
    ext ⟨⟨m⟩⟩ ⟨⟨⟨k, z⟩, s⟩, y⟩
    exact (hNU _ ((((k, z), s), y), endSimplex _ 0) fun j ↦ Fin.zero_le _).trans
      (hΦe₀ _ k z y s)
  have hN₁ : ι₁ ≫ N = snd _ Y ≫ t := by
    ext ⟨⟨m⟩⟩ ⟨⟨⟨k, z⟩, s⟩, y⟩
    refine (hNL _ ((((k, z), s), y), endSimplex _ 1) fun j ↦ Fin.le_last _).trans ?_
    have hmem : ∀ i : Fin 2, (⟨1 + i.val, by omega⟩ : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by
      decide
    exact hS₁₂ _ k z y _ ((stdSimplex.mem_face_iff _ _).2 fun j ↦ hmem (s j))
  have hφ₀' : ι₀ ≫ φ = fst Z Y ≫ v := by
    ext d ⟨z, y⟩
    exact hφ₀ d z y
  have hφ₁' : ι₁ ≫ φ = snd Z Y ≫ t := by
    ext d ⟨z, y⟩
    exact hφ₁ d z y
  let G' : (K ⊗ Z) ⊗ Δ[1] ⟶ altSliceOver t := lift N U hN₀ hN₁
  let g' : Z ⟶ altSliceOver t := lift φ v hφ₀' hφ₁'
  have hG'₀ : ι₀ ≫ G' = fst K Z ≫ p := by
    refine hom_ext ?_ ?_
    · rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight, Category.assoc,
        lift_eval]
      ext ⟨⟨m⟩⟩ ⟨⟨⟨k, z⟩, y⟩, r⟩
      refine (hNL _ ((((k, z), endSimplex _ 0), y), r) fun j ↦ Fin.zero_le _).trans ?_
      have hmem : ∀ i : Fin 2, (⟨i.val + 0, by omega⟩ : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by
        decide
      refine (hS₀₁ _ k z y _ ((stdSimplex.mem_face_iff _ _).2 fun j ↦ hmem (r j))).trans ?_
      refine congrArg (fun r ↦ P.app _ ((k, y), r)) (stdSimplex.ext _ _ fun j ↦ ?_)
      have key : ∀ i : Fin 2, Fin.predAbove 1 (⟨i.val + 0, by omega⟩ : Fin 3) = i := by decide
      exact key (r j)
    · rw [Category.assoc, lift_forget, hU₀, Category.assoc]
  have hG'₁ : ι₁ ≫ G' = snd K Z ≫ g' := by
    refine hom_ext ?_ ?_
    · simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, G', g', lift_eval]
      ext ⟨⟨m⟩⟩ ⟨⟨⟨k, z⟩, y⟩, r⟩
      exact (hNU _ ((((k, z), endSimplex _ 1), y), r) fun j ↦ Fin.le_last _).trans
        (hΦc₁ _ k _)
    · rw [Category.assoc, Category.assoc, lift_forget, lift_forget, hU₁]
  refine ⟨altSlice.lift G' g' hG'₀ hG'₁, ?_, ?_⟩
  · rw [altSlice.comp_lift]
    congr 1
    · refine hom_ext ?_ ?_
      · simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, G', lift_eval]
        ext ⟨⟨m⟩⟩ ⟨⟨⟨⟨k, z⟩, s⟩, y⟩, r⟩
        rcases hF _ (((((k, z.1), s), y), r)) with h | h
        · refine (hNU _ _ h).trans ((hΦA _ k z y r s).trans ?_)
          refine congrArg (fun r ↦ H.app _ ((((k, z), s), y), r)) (stdSimplex.ext _ _ fun j ↦ ?_)
          exact min_eq_left (h j)
        · refine (hNL _ _ h).trans ((hS _ k z y _).trans ?_)
          have key₀ : ∀ a b : Fin 2, b ≤ a →
              Fin.predAbove 0 (⟨a.val + b.val, by omega⟩ : Fin 3) = b := by decide
          have key₁ : ∀ a b : Fin 2, b ≤ a →
              Fin.predAbove 1 (⟨a.val + b.val, by omega⟩ : Fin 3) = a := by decide
          refine congrArg (H.app _) (Prod.ext (Prod.ext (Prod.ext rfl
            (stdSimplex.ext _ _ fun j ↦ key₀ _ _ (h j))) rfl)
            (stdSimplex.ext _ _ fun j ↦ key₁ _ _ (h j)))
      · rw [Category.assoc, lift_forget, hGU]
    · refine hom_ext ?_ ?_
      · simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, g', lift_eval]
        ext d ⟨⟨a, y⟩, r⟩
        exact hφA d a y r
      · rw [Category.assoc, lift_forget, hgv]
  · rw [altSlice.lift_postcomp]
    congr 1
    · exact lift_forget N U hN₀ hN₁
    · exact lift_forget φ v hφ₀' hφ₁'

end altSliceOver


namespace altSlice

/-- Composition with a map sends the vertex of a cocone to that of its composite. -/
theorem postcomp_app_coconeVertexOf {K C D : SSet.{u}} (F : C ⟶ D) {p : K ⟶ C}
    (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (hp : ι₀ ≫ h = p) (hx : ι₁ ≫ h = const x) :
    (postcomp F (rfl : p ≫ F = _)).app _ (coconeVertexOf h x hp hx) =
      coconeVertexOf (h ≫ F) (F.app _ x) (by rw [← Category.assoc, hp])
        (ι₁_comp_comp_eq_const F hx) :=
  Subtype.ext (Prod.ext (Category.assoc _ _ _) (const_comp x F))

/-- Every vertex of the slice is the vertex of a cocone. -/
theorem exists_eq_coconeVertexOf {K C : SSet.{u}} {p : K ⟶ C} (s : (altSlice p) _⦋0⦌) :
    ∃ (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (hp : ι₀ ≫ h = p) (hx : ι₁ ≫ h = const x),
      s = coconeVertexOf h x hp hx := by
  let i : K ⟶ K ⊗ Δ[0] :=
    CartesianMonoidalCategory.lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0))
  have hi : fst K Δ[0] ≫ i = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.id_comp]
    · ext
  have hv : s.1.2 = const (yonedaEquiv s.1.2) :=
    yonedaEquiv.injective (yonedaEquiv_const _).symm
  refine ⟨(i ▷ Δ[1]) ≫ s.1.1, yonedaEquiv s.1.2, ?_, ?_, Subtype.ext (Prod.ext ?_ hv)⟩
  · rw [ι₀_comp_assoc, s.2.1, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [ι₁_comp_assoc, s.2.2, hv, CartesianMonoidalCategory.lift_snd_assoc, const_comp,
      const_app_vertex, yonedaEquiv_const]
  · change s.1.1 = (fst K Δ[0] ▷ Δ[1]) ≫ (i ▷ Δ[1]) ≫ s.1.1
    rw [← comp_whiskerRight_assoc, hi, MonoidalCategory.id_whiskerRight, Category.id_comp]

end altSlice

variable [Quasicategory C]

/-- A cocone in the fat slice that projects to a colimit cocone is a colimit cocone. -/
theorem IsColimitCocone.of_comp_forget {h : K ⊗ Δ[1] ⟶ altSliceOver t}
    {x : (altSliceOver t) _⦋0⦌} (hx : ι₁ ≫ h = const x)
    (hh : IsColimitCocone (h ≫ altSliceOver.forget t) ((altSliceOver.forget t).app _ x)) :
    IsColimitCocone h x := by
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x rfl hx).2 fun n σ hσ ↦ ?_
  let π := altSlice.postcomp (p := ι₀ ≫ h) (altSliceOver.forget t) rfl
  have hv := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf
    (h ≫ altSliceOver.forget t) ((altSliceOver.forget t).app _ x) (Category.assoc _ _ _).symm
    (ι₁_comp_comp_eq_const _ hx)).1 hh
  rw [← altSlice.postcomp_app_coconeVertexOf (altSliceOver.forget t) h x rfl hx] at hv
  obtain ⟨u, hu⟩ := hv n (σ ≫ π) (congrArg (π.app _) hσ)
  obtain ⟨τ, hτ, -⟩ := altSliceOver.exists_lift_altSlice (ι₀ ≫ h) σ u hu hv fun m z hz ↦ by
    have hz0 : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z =
        (boundaryVertex n 0).1 := by
      refine stdSimplex.ext _ _ fun j ↦ ?_
      have h0 : (0 : Fin (n + 2)) ∈ Set.range z := by
        by_contra h0
        exact hz ((mem_boundary_iff_notMem_range z).2 ⟨0, h0⟩)
      obtain ⟨i, hi⟩ := h0
      exact le_antisymm (((stdSimplex.objEquiv z).toOrderHom.monotone (Fin.zero_le i)).trans_eq hi)
        (Fin.zero_le _)
    rw [hz0]
    exact (congrArg (fun f ↦ f.app _ (boundaryVertex n 0)) hu).trans (congrArg (π.app _) hσ)
  exact ⟨τ, hτ⟩

namespace altSliceOver

/-- A diagram in the fat slice whose projection has a colimit has a colimit lying over it. -/
theorem exists_isColimitCocone (p : K ⟶ altSliceOver t) {h₀ : K ⊗ Δ[1] ⟶ C} {x₀ : C _⦋0⦌}
    (hp₀ : ι₀ ≫ h₀ = p ≫ forget t) (hh₀ : IsColimitCocone h₀ x₀) :
    ∃ (h : K ⊗ Δ[1] ⟶ altSliceOver t) (x : (altSliceOver t) _⦋0⦌), ι₀ ≫ h = p ∧
      IsColimitCocone h x ∧ h ≫ forget t = h₀ ∧ (forget t).app _ x = x₀ := by
  obtain ⟨hx₀, -⟩ := id hh₀
  let v := altSlice.coconeVertexOf h₀ x₀ hp₀ hx₀
  obtain ⟨τ, -, hτ⟩ := exists_lift_altSlice p (A := (⊥ : (Δ[0] : SSet.{u}).Subcomplex))
    { app := fun _ ↦ ↾fun z ↦ z.2.elim
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.elim }
    (yonedaEquiv.symm v) (by ext d z; exact z.2.elim)
    ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf h₀ x₀ hp₀ hx₀).1 hh₀) fun m z _ ↦ by
      refine Eq.trans ?_ (yonedaEquiv.apply_symm_apply v)
      refine congrArg ((yonedaEquiv.symm v).app _) (stdSimplex.objEquiv.injective ?_)
      exact SimplexCategory.isTerminalZero.hom_ext _ _
  obtain ⟨h, x, hp, hx, hs⟩ := altSlice.exists_eq_coconeVertexOf (yonedaEquiv τ)
  have hv : (altSlice.postcomp (forget t) (rfl : p ≫ forget t = _)).app _
      (altSlice.coconeVertexOf h x hp hx) = v := by
    rw [← hs, ← yonedaEquiv_comp, hτ, Equiv.apply_symm_apply]
  rw [altSlice.postcomp_app_coconeVertexOf] at hv
  have hh : h ≫ forget t = h₀ := by
    have h' := congrArg (fun s : (altSlice (p ≫ forget t)) _⦋0⦌ ↦
      ((CartesianMonoidalCategory.lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) :
        K ⟶ K ⊗ Δ[0]) ▷ Δ[1]) ≫ s.1.1) hv
    simpa only [altSlice.coconeVertexOf, v, ← comp_whiskerRight_assoc,
      CartesianMonoidalCategory.lift_fst, MonoidalCategory.id_whiskerRight, Category.id_comp]
      using h'
  have hxx : (forget t).app _ x = x₀ :=
    (yonedaEquiv_const _).symm.trans ((congrArg (fun s : (altSlice (p ≫ forget t)) _⦋0⦌ ↦ SSet.yonedaEquiv s.1.2) hv).trans
      (yonedaEquiv_const _))
  refine ⟨h, x, hp, IsColimitCocone.of_comp_forget hx ?_, hh, hxx⟩
  rw [hh, hxx]
  exact hh₀

/-- The projection carries a colimit in the fat slice to a colimit when the projected diagram
has one. -/
theorem isColimitCocone_comp_forget {h : K ⊗ Δ[1] ⟶ altSliceOver t}
    {x : (altSliceOver t) _⦋0⦌} (hh : IsColimitCocone h x) {h₀ : K ⊗ Δ[1] ⟶ C} {x₀ : C _⦋0⦌}
    (hp₀ : ι₀ ≫ h₀ = (ι₀ ≫ h) ≫ forget t) (hh₀ : IsColimitCocone h₀ x₀) :
    IsColimitCocone (h ≫ forget t) ((forget t).app _ x) := by
  obtain ⟨h', x', hp', hh', hh'₀, hx'₀⟩ := exists_isColimitCocone (ι₀ ≫ h) hp₀ hh₀
  obtain ⟨hx, -⟩ := id hh
  obtain ⟨hx', -⟩ := id hh'
  obtain ⟨e, ⟨I⟩⟩ := IsStronglyInitial.exists_invStruct
    ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf h' x' hp' hx').1 hh')
    ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x rfl hx).1 hh)
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (Category.assoc _ _ _).symm
    (ι₁_comp_comp_eq_const _ hx)).2 ?_
  rw [← altSlice.postcomp_app_coconeVertexOf (forget t) h x rfl hx]
  refine IsStronglyInitial.of_invStruct ?_ (I.map (altSlice.postcomp (forget t) rfl))
  rw [altSlice.postcomp_app_coconeVertexOf (forget t) h' x' hp' hx']
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ _ _).1 ?_
  rw [hh'₀, hx'₀]
  exact hh₀

end altSliceOver

/-- If a quasicategory has colimits of a shape, so do its fat slices. -/
theorem HasColimitsOfShape.altSliceOver (hC : HasColimitsOfShape K C) (t : Y ⟶ C) :
    HasColimitsOfShape K (altSliceOver t) := fun p ↦ by
  obtain ⟨h₀, x₀, hp₀, hh₀⟩ := hC (p ≫ altSliceOver.forget t)
  obtain ⟨h, x, hp, hh, -, -⟩ := altSliceOver.exists_isColimitCocone p hp₀ hh₀
  exact ⟨h, x, hp, hh⟩

/-- If a quasicategory has colimits of a shape, the projection of its fat slices preserves
them. -/
theorem HasColimitsOfShape.preservesColimitsOfShape_forget (hC : HasColimitsOfShape K C)
    (t : Y ⟶ C) : PreservesColimitsOfShape K (altSliceOver.forget t) := fun h x hh ↦ by
  obtain ⟨h₀, x₀, hp₀, hh₀⟩ := hC ((ι₀ ≫ h) ≫ altSliceOver.forget t)
  exact altSliceOver.isColimitCocone_comp_forget hh hp₀ hh₀

end InfinityCat
