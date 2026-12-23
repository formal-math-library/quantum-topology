import Canon.Lemmas.InfinityCat.VerticalPrecomposition
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Postcomposition with pointwise invertible families of arrows

Identity arrows are units for the composition of families of vertical arrows.  So postcomposition
with a family of arrows that has inverses at a point is a weak equivalence of the fibres at that
point, and it has them as soon as its arrow there is invertible.

## Main results

* `InfinityCat.sectionArrows.isComposite_identity_left`, `isComposite_identity_right`: units.
* `InfinityCat.sectionArrows.exists_inverse_arrows`: the arrow of an invertible transformation
  at a vertex has inverses.
* `InfinityCat.sectionArrows.isWeakEquivalence_fibre_postcomposition`: inverses give weak
  equivalences of fibres.
* `InfinityCat.sectionArrows.isWeakEquivalence_fibre_postcomposition_of_invertible`: the case of
  an invertible transformation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {E S Z L : SSet.{u}}

/-- The faces of the triangle that repeats the last vertex of an edge. -/
theorem stdSimplex_δ_σ_one :
    (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 1 = 𝟙 _ ∧
      (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 1 = 𝟙 _ ∧
      (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 1 =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine SSet.yonedaEquiv.injective (asOrderHom_injective fun i => ?_) <;>
    fin_cases i <;> rfl

/-- The faces of the triangle that repeats the first vertex of an edge. -/
theorem stdSimplex_δ_σ_zero :
    (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 0 = 𝟙 _ ∧
      (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 0 = 𝟙 _ ∧
      (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 0 =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine SSet.yonedaEquiv.injective (asOrderHom_injective fun i => ?_) <;>
    fin_cases i <;> rfl

/-- A constant coordinate of a cylinder. -/
theorem whiskerLeft_const_eq_fst_comp (L : SSet.{u}) {X Y : SSet.{u}} (y : Y _⦋0⦌) :
    L ◁ (SSet.const y : X ⟶ Y) = fst L X ≫ lift (𝟙 L) (SSet.const y) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])

namespace sectionArrows

variable {q : E ⟶ S} {a b c : Z ⟶ E}

/-- Identity arrows exist. -/
theorem exists_identity (x : L ⟶ Z) :
    ∃ i : L ⟶ sectionArrows q a a, i ≫ proj q a a = x ∧ cylinder i = fst _ _ ≫ x ≫ a :=
  exists_lift_cylinder x _ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (by simp only [Category.assoc])

/-- Identity arrows are units on the right. -/
theorem isComposite_identity_right (m : L ⟶ sectionArrows q a b) {i : L ⟶ sectionArrows q b b}
    (hi : i ≫ proj q b b = m ≫ proj q a b)
    (hi' : cylinder i = fst _ _ ≫ (m ≫ proj q a b) ≫ b) : IsComposite m i m := by
  obtain ⟨h₂, h₁, h₀⟩ := stdSimplex_δ_σ_one.{u}
  refine ⟨hi, rfl, L ◁ stdSimplex.σ 1 ≫ cylinder m, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, cylinder_comp_proj, whiskerLeft_fst_assoc]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₂, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₀, whiskerLeft_const_eq_fst_comp, hi',
      Category.assoc, Category.assoc]
    exact congrArg (fst L Δ[1] ≫ ·) (ι₁_cylinder m)
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₁, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]

/-- Identity arrows are units on the left. -/
theorem isComposite_identity_left (m : L ⟶ sectionArrows q a b) {i : L ⟶ sectionArrows q a a}
    (hi : i ≫ proj q a a = m ≫ proj q a b)
    (hi' : cylinder i = fst _ _ ≫ (m ≫ proj q a b) ≫ a) : IsComposite i m m := by
  obtain ⟨h₀, h₁, h₂⟩ := stdSimplex_δ_σ_zero.{u}
  refine ⟨hi.symm, hi.symm, L ◁ stdSimplex.σ 0 ≫ cylinder m, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, cylinder_comp_proj, whiskerLeft_fst_assoc, reassoc_of% hi]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₂, whiskerLeft_const_eq_fst_comp, hi',
      Category.assoc, Category.assoc]
    exact congrArg (fst L Δ[1] ≫ ·) (ι₀_cylinder m)
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₀, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₁, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]

variable (z : Z _⦋0⦌)

/-- The arrows from `a` to `b` at a vertex. -/
abbrev fibreAt (q : E ⟶ S) (a b : Z ⟶ E) (z : Z _⦋0⦌) : SSet.{u} :=
  pullback (proj q a b) (SSet.const z : Δ[0] ⟶ Z)

/-- The points of the arrows at a vertex. -/
theorem fibreAt_fst_proj :
    pullback.fst (proj q a b) (SSet.const z : Δ[0] ⟶ Z) ≫ proj q a b =
      stdSimplex.isTerminalObj₀.from (fibreAt q a b z) ≫ SSet.const z := by
  rw [pullback.condition, stdSimplex.isTerminalObj₀.hom_ext (pullback.snd _ _)
    (stdSimplex.isTerminalObj₀.from _)]

/-- A self-map of the arrows at a vertex that is homotopic to the identity over the vertex has
the homotopy class of the identity. -/
theorem homotopyClass_eq_id_of_homotopy {u : fibreAt q a b z ⟶ fibreAt q a b z}
    (H : Δ[1] ⊗ fibreAt q a b z ⟶ sectionArrows q a b)
    (hH : H ≫ proj q a b = snd _ _ ≫ stdSimplex.isTerminalObj₀.from _ ≫ SSet.const z)
    (h₀ : endIncl 0 (fibreAt q a b z) ≫ H = u ≫ pullback.fst _ _)
    (h₁ : endIncl 1 (fibreAt q a b z) ≫ H = pullback.fst _ _) :
    HigherCat.HomotopyClass.mk u = HigherCat.HomotopyClass.mk (𝟙 (fibreAt q a b z)) := by
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy
    { h := pullback.lift ((β_ (fibreAt q a b z) Δ[1]).hom ≫ H)
        (fst _ _ ≫ stdSimplex.isTerminalObj₀.from _) (by
          rw [Category.assoc, hH, braiding_hom_snd_assoc, Category.assoc])
      h₀ := pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      h₁ := pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rel := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.1.2 : False).elim }
  · rw [Category.assoc, pullback.lift_fst, SSet.ι₀, ← Category.assoc, lift_braiding_hom]
    exact h₀
  · rw [Category.assoc, pullback.lift_fst, SSet.ι₁, ← Category.assoc, lift_braiding_hom]
    exact h₁.trans (Category.id_comp _).symm

variable [InnerFibration q]

/-- An arrow at a vertex acts on the arrows at that vertex by postcomposition. -/
theorem exists_fibre_postcomposition (hab : a ≫ q = b ≫ q) {η : Δ[0] ⟶ sectionArrows q b c}
    (hη : η ≫ proj q b c = SSet.const z) :
    ∃ g : fibreAt q a b z ⟶ fibreAt q a c z,
      IsComposite (pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _ ≫ η)
        (g ≫ pullback.fst _ _) := by
  obtain ⟨r, hr⟩ := exists_isComposite hab (pullback.fst (proj q a b) (SSet.const z : Δ[0] ⟶ Z))
    (stdSimplex.isTerminalObj₀.from (fibreAt q a b z) ≫ η)
    (by rw [Category.assoc, hη, fibreAt_fst_proj])
  refine ⟨pullback.lift r (stdSimplex.isTerminalObj₀.from _) (by
    rw [hr.proj_comp, fibreAt_fst_proj]), ?_⟩
  rw [pullback.lift_fst]
  exact hr

/-- Two successive postcompositions with inverse arrows are homotopic to the identity. -/
theorem homotopyClass_comp_eq_id (hab : a ≫ q = b ≫ q) {η : Δ[0] ⟶ sectionArrows q b c}
    {θ : Δ[0] ⟶ sectionArrows q c b} {i : Δ[0] ⟶ sectionArrows q b b}
    (hi : i ≫ proj q b b = SSet.const z) (hi' : cylinder i = fst _ _ ≫ SSet.const z ≫ b)
    (h : IsComposite η θ i) {f : fibreAt q a b z ⟶ fibreAt q a c z}
    {g : fibreAt q a c z ⟶ fibreAt q a b z}
    (hf : IsComposite (pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _ ≫ η)
      (f ≫ pullback.fst _ _))
    (hg : IsComposite (pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _ ≫ θ)
      (g ≫ pullback.fst _ _)) :
    HigherCat.HomotopyClass.mk (f ≫ g) = HigherCat.HomotopyClass.mk (𝟙 (fibreAt q a b z)) := by
  let X := fibreAt q a b z
  let t : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X
  have hfg : IsComposite (f ≫ pullback.fst _ _) (t ≫ θ) ((f ≫ g) ≫ pullback.fst _ _) := by
    have h' := hg.comp f
    rw [← Category.assoc f (stdSimplex.isTerminalObj₀.from _) θ,
      stdSimplex.isTerminalObj₀.hom_ext (f ≫ stdSimplex.isTerminalObj₀.from _) t] at h'
    rwa [Category.assoc]
  have hunit : IsComposite (pullback.fst (proj q a b) (SSet.const z : Δ[0] ⟶ Z))
      (t ≫ i) (pullback.fst _ _) :=
    isComposite_identity_right _ (by rw [Category.assoc, hi, fibreAt_fst_proj])
      (by rw [cylinder_comp, hi', whiskerRight_fst_assoc, fibreAt_fst_proj, Category.assoc])
  obtain ⟨H, hH, h₀, h₁⟩ :=
    (hf.assoc' hab (h.comp t) hfg).exists_homotopy_of_eq hab hunit
  exact homotopyClass_eq_id_of_homotopy z H (hH.trans (by rw [fibreAt_fst_proj])) h₀ h₁

/-- **Postcomposition with a family that has inverses at a vertex** is a weak equivalence of the
fibres at that vertex. -/
theorem isWeakEquivalence_fibre_postcomposition (hab : a ≫ q = b ≫ q) (hbc : b ≫ q = c ≫ q)
    (η : Z ⟶ sectionArrows q b c) (hη : η ≫ proj q b c = 𝟙 Z)
    {f : sectionArrows q a b ⟶ sectionArrows q a c} (hf : f ≫ proj q a c = proj q a b)
    (hfη : IsComposite (𝟙 _) (proj q a b ≫ η) f)
    {θ θ' : Δ[0] ⟶ sectionArrows q c b} {i : Δ[0] ⟶ sectionArrows q b b}
    {i' : Δ[0] ⟶ sectionArrows q c c}
    (hi : i ≫ proj q b b = SSet.const z) (hi' : cylinder i = fst _ _ ≫ SSet.const z ≫ b)
    (hic : i' ≫ proj q c c = SSet.const z) (hic' : cylinder i' = fst _ _ ≫ SSet.const z ≫ c)
    (hθ : IsComposite (SSet.const z ≫ η) θ i) (hθ' : IsComposite θ' (SSet.const z ≫ η) i') :
    HigherCat.IsWeakEquivalence
      (pullback.map (proj q a b) (SSet.const z : Δ[0] ⟶ Z) (proj q a c) (SSet.const z) f (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let ψ := pullback.map (proj q a b) (SSet.const z : Δ[0] ⟶ Z) (proj q a c) (SSet.const z) f (𝟙 _)
    (𝟙 _) ((Category.comp_id _).trans hf.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hηz : ((SSet.const z : Δ[0] ⟶ Z) ≫ η) ≫ proj q b c = SSet.const z := by
    rw [Category.assoc, hη, Category.comp_id]
  have hψ : IsComposite (pullback.fst (proj q a b) (SSet.const z : Δ[0] ⟶ Z))
      (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const z ≫ η) (ψ ≫ pullback.fst _ _) := by
    have h := hfη.comp (pullback.fst (proj q a b) (SSet.const z : Δ[0] ⟶ Z))
    rw [Category.comp_id, ← Category.assoc, fibreAt_fst_proj, Category.assoc] at h
    rwa [show ψ ≫ pullback.fst _ _ = pullback.fst (proj q a b) (SSet.const z : Δ[0] ⟶ Z) ≫ f from
      pullback.lift_fst _ _ _]
  obtain ⟨g, hg⟩ := exists_fibre_postcomposition (a := a) z (hab.trans hbc)
    (hθ.proj_snd.trans hηz)
  obtain ⟨l, hl⟩ := exists_fibre_postcomposition (a := a) z (hab.trans hbc)
    (hθ'.proj_snd.symm.trans hηz)
  have h₁ := homotopyClass_comp_eq_id z hab hi hi' hθ hψ hg
  have h₂ := homotopyClass_comp_eq_id z (hab.trans hbc) hic hic' hθ' hl hψ
  intro W _
  have b₁ := HigherCat.HomotopyClass.precomp_eq_of_mk_eq h₁ W
  have b₂ := HigherCat.HomotopyClass.precomp_eq_of_mk_eq h₂ W
  rw [HigherCat.HomotopyClass.precomp_comp, HigherCat.HomotopyClass.precomp_id] at b₁ b₂
  exact ⟨(Function.LeftInverse.injective (congrFun b₂)),
    fun x => ⟨_, congrFun b₁ x⟩⟩

/-- **The arrow of an invertible transformation at a vertex has inverses** among the vertical
arrows at that vertex. -/
theorem exists_inverse_arrows (hbc : b ≫ q = c ≫ q) (η : Z ⟶ sectionArrows q b c)
    (hη : η ≫ proj q b c = 𝟙 Z) (hinv : IsInvertibleTransformation (cylinder η)) :
    ∃ (θ θ' : Δ[0] ⟶ sectionArrows q c b) (i : Δ[0] ⟶ sectionArrows q b b)
      (i' : Δ[0] ⟶ sectionArrows q c c),
      i ≫ proj q b b = SSet.const z ∧ cylinder i = fst _ _ ≫ SSet.const z ≫ b ∧
        i' ≫ proj q c c = SSet.const z ∧ cylinder i' = fst _ _ ≫ SSet.const z ≫ c ∧
        IsComposite (SSet.const z ≫ η) θ i ∧ IsComposite θ' (SSet.const z ≫ η) i' := by
  let H : Δ[1] ⟶ E := lift (SSet.const z) (𝟙 Δ[1]) ≫ cylinder η
  let s : S _⦋0⦌ := (b ≫ q).app _ z
  let hz := SSet.const (X := (Δ[0] : SSet.{u})) z
  have hzH : cylinder (hz ≫ η) = snd _ _ ≫ H := by
    rw [cylinder_comp, show snd (Δ[0] : SSet.{u}) Δ[1] ≫ H =
      (snd (Δ[0] : SSet.{u}) Δ[1] ≫ lift (SSet.const z) (𝟙 Δ[1])) ≫ cylinder η from
        (Category.assoc _ _ _).symm]
    refine congrArg (· ≫ cylinder η) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [hz, comp_const]) (by simp)
  have hs : q.app _ (SSet.yonedaEquiv H) = S.σ 0 s := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, cylinder_comp_proj, reassoc_of% hη,
      lift_fst_assoc, const_comp]
    exact yonedaEquiv_const_one _
  obtain ⟨g, l, σ, τ, hσ, hτ⟩ := exists_inverses_over q (hinv z) hs
  have hsrc : (Edge.mk' (SSet.yonedaEquiv H)).edge = SSet.yonedaEquiv H := rfl
  let x := E.δ 1 (SSet.yonedaEquiv H)
  let y := E.δ 0 (SSet.yonedaEquiv H)
  have hsnd : ∀ (ε : Fin 2) (e : E _⦋1⦌),
      (lift (𝟙 Δ[0]) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ≫
        snd _ _ ≫ SSet.yonedaEquiv.symm e =
      SSet.const ((SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm ε)) := fun ε e => by
    rw [lift_snd_assoc, const_comp]
  have hx : SSet.const x = hz ≫ b := by
    have h := ι₀_cylinder (hz ≫ η)
    rw [hzH, Category.assoc, reassoc_of% hη, ← SSet.yonedaEquiv.symm_apply_apply H, SSet.ι₀,
      hsnd, yonedaEquiv_symm_app_vertex_zero] at h
    exact h
  have hy : SSet.const y = hz ≫ c := by
    have h := ι₁_cylinder (hz ≫ η)
    rw [hzH, Category.assoc, reassoc_of% hη, ← SSet.yonedaEquiv.symm_apply_apply H, SSet.ι₁,
      hsnd, yonedaEquiv_symm_app_vertex_one] at h
    exact h
  have hcs : hz ≫ c ≫ q = SSet.const s := by rw [← hbc, const_comp]
  have hbs : hz ≫ b ≫ q = SSet.const s := const_comp _ _
  have hs₁ : SSet.yonedaEquiv.symm (S.σ 0 s) = SSet.const s :=
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, yonedaEquiv_const_one])
  have hs₂ : SSet.yonedaEquiv.symm (S.σ 0 (S.σ 0 s)) = SSet.const s :=
    SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact (Functor.map_comp_apply S _ _ s).symm.trans
        (congrArg (fun φ : ⦋2⦌ ⟶ ⦋0⦌ => S.map φ.op s) (Subsingleton.elim _ _)))
  have hid : ∀ v : E _⦋0⦌, SSet.yonedaEquiv.symm (Edge.id v).edge = SSet.const v := fun v =>
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, Edge.id_edge, yonedaEquiv_const_one])
  -- edges in the fibre as families over a point
  have hpt : ∀ e : Edge y x, q.app _ e.edge = S.σ 0 s →
      ∃ m : Δ[0] ⟶ sectionArrows q c b, m ≫ proj q c b = hz ∧
        cylinder m = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := fun e he => by
    refine exists_lift_cylinder hz _ ?_ ?_ ?_
    · rw [SSet.ι₀, hsnd, yonedaEquiv_symm_app_vertex_zero, e.src_eq, hy]
    · rw [SSet.ι₁, hsnd, yonedaEquiv_symm_app_vertex_one, e.tgt_eq, hx]
    · rw [Category.assoc, yonedaEquiv_symm_app, he, hs₁, hcs, comp_const, comp_const]
  have hface : ∀ (j : Fin 3) (ρ : E _⦋2⦌),
      ((Δ[0] : SSet.{u}) ◁ stdSimplex.δ j) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm ρ =
        snd _ _ ≫ SSet.yonedaEquiv.symm (E.δ j ρ) := fun j ρ => by
    rw [whiskerLeft_snd_assoc, yonedaEquiv_symm_δ]
  have hprism : ∀ ρ : E _⦋2⦌, q.app _ ρ = S.σ 0 (S.σ 0 s) →
      (snd (Δ[0] : SSet.{u}) Δ[2] ≫ SSet.yonedaEquiv.symm ρ) ≫ q = SSet.const s := fun ρ hρ => by
    rw [Category.assoc, yonedaEquiv_symm_app, hρ]
    rw [hs₂, comp_const]
  have hdeg : ∀ ρ : E _⦋2⦌, q.app _ ρ = S.σ 0 (S.σ 0 s) → ∀ j : Fin 3,
      q.app _ (E.δ j ρ) = S.σ 0 s := fun ρ hρ j => by
    rw [δ_naturality_apply, hρ]
    exact SSet.yonedaEquiv.symm.injective (by rw [← yonedaEquiv_symm_δ, hs₂, hs₁, comp_const])
  obtain ⟨θ, hθp, hθ⟩ := hpt g (σ.d₀ ▸ hdeg _ hσ 0)
  obtain ⟨θ', hθ'p, hθ'⟩ := hpt l (τ.d₂ ▸ hdeg _ hτ 2)
  obtain ⟨i, hi, hi'⟩ := exists_identity (q := q) (a := b) hz
  obtain ⟨i', hic, hic'⟩ := exists_identity (q := q) (a := c) hz
  have hηp : (hz ≫ η) ≫ proj q b c = hz := by rw [Category.assoc, hη, Category.comp_id]
  refine ⟨θ, θ', i, i', hi, hi', hic, hic',
    ⟨hθp.trans hηp.symm, hi.trans hηp.symm, snd _ _ ≫ SSet.yonedaEquiv.symm σ.simplex,
      ?_, ?_, ?_, ?_⟩,
    ⟨hηp.trans hθ'p.symm, hic.trans hθ'p.symm, snd _ _ ≫ SSet.yonedaEquiv.symm τ.simplex,
      ?_, ?_, ?_, ?_⟩⟩
  · rw [hprism _ hσ]
    exact ((congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b ≫ q) hηp).trans hbs))).trans (comp_const _ _)).symm
  · rw [hface, σ.d₂, hzH, hsrc, Equiv.symm_apply_apply]
  · rw [hface, σ.d₀, hθ]
  · rw [hface, σ.d₁, hid, hi', comp_const, ← hx, comp_const]
  · rw [hprism _ hτ, reassoc_of% hθ'p, hcs, comp_const]
  · rw [hface, τ.d₂, hθ']
  · rw [hface, τ.d₀, hzH, hsrc, Equiv.symm_apply_apply]
  · rw [hface, τ.d₁, hid, hic', comp_const, ← hy, comp_const]

/-- **Postcomposition with an invertible transformation** is a weak equivalence of fibres. -/
theorem isWeakEquivalence_fibre_postcomposition_of_invertible (hab : a ≫ q = b ≫ q)
    (hbc : b ≫ q = c ≫ q) (η : Z ⟶ sectionArrows q b c) (hη : η ≫ proj q b c = 𝟙 Z)
    {f : sectionArrows q a b ⟶ sectionArrows q a c} (hf : f ≫ proj q a c = proj q a b)
    (hfη : IsComposite (𝟙 _) (proj q a b ≫ η) f)
    (hinv : IsInvertibleTransformation (cylinder η)) :
    HigherCat.IsWeakEquivalence
      (pullback.map (proj q a b) (SSet.const z : Δ[0] ⟶ Z) (proj q a c) (SSet.const z) f (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  obtain ⟨θ, θ', i, i', hi, hi', hic, hic', hθ, hθ'⟩ := exists_inverse_arrows z hbc η hη hinv
  exact isWeakEquivalence_fibre_postcomposition z hab hbc η hη hf hfη hi hi' hic hic' hθ hθ'

end sectionArrows

end InfinityCat
