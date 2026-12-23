import Canon.Lemmas.InfinityCat.CompactObjects.FiniteFactor
import Canon.Lemmas.InfinityCat.CompactObjects.Spans
import Canon.Lemmas.InfinityCat.CompactObjects.Transport
import Canon.Lemmas.InfinityCat.LeftClasses.FiniteSupport
import Canon.Lemmas.InfinityCat.LeftClasses.RestrictedCone
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.SSet.CoconeApexFixed

/-!
# Morphisms into filtered colimits factor through a leg

A finite shape in a filtered diagram has a cone to one value, and the class of the colimit cocone
over that shape is the class of this cone followed by the leg.  So a morphism with finite support
factors through a leg.

## Main results

* `InfinityCat.LeftClass.cls_comp_of_square`: a square of cocones composes classes.
* `InfinityCat.LeftClass.cls_restrict_eq_comp_leg`: classes over a finite shape factor through a leg.
* `InfinityCat.LeftClass.exists_factor_leg`: morphisms to a filtered colimit factor through a leg.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.LeftClass

open altSlice

variable {C : SSet.{u}} [Quasicategory C]

omit [Quasicategory C] in
/-- The end of a map to the slice given by a cylinder, at a constant end of the interval. -/
theorem app_lift_eq_coconeVertexOf {A : SSet.{u}} {q : A ⟶ C} (G : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    (v : Δ[1] ⟶ C) (h₀ : ι₀ ≫ G = fst A _ ≫ q) (h₁ : ι₁ ≫ G = snd A _ ≫ v) (i : Fin 2)
    {d : A ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hd : ι₀ ≫ d = q) (hd' : ι₁ ≫ d = const x)
    (e : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst A Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)))
      (snd A Δ[1]) ≫ G = d) (ev : v.app _ (stdSimplex.obj₀Equiv.symm i) = x) :
    (altSlice.lift G v h₀ h₁).app _ (stdSimplex.obj₀Equiv.symm i) =
      coconeVertexOf d x hd hd' := by
  have hc : ((yonedaEquiv (n := ⦋0⦌)).symm (stdSimplex.obj₀Equiv.symm i) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) = SSet.const (stdSimplex.obj₀Equiv.symm i) :=
    yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (yonedaEquiv_const _).symm)
  refine altSlice.obj_ext ?_ ?_
  · change ((A ◁ (yonedaEquiv (n := ⦋0⦌)).symm (stdSimplex.obj₀Equiv.symm i)) ▷ Δ[1]) ≫ G =
      (fst A Δ[0] ▷ Δ[1]) ≫ d
    rw [hc, ← e, ← Category.assoc]
    refine congrArg (· ≫ G) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · simp
  · change (yonedaEquiv (n := ⦋0⦌)).symm (stdSimplex.obj₀Equiv.symm i) ≫ v = SSet.const x
    rw [hc, SSet.const_comp, ev]

/-- **Squares of cocones.**  A square between two cocones over an edge of apexes composes the
class of the first with the class of the edge. -/
theorem cls_comp_of_square {A : SSet.{u}} {q : A ⟶ C} {cA : (altSlice q) _⦋0⦌}
    (hcA : IsStronglyInitial cA) {x y : C _⦋0⦌} (f : Edge x y) {d d' : A ⊗ Δ[1] ⟶ C}
    (hd₀ : ι₀ ≫ d = q) (hd₁ : ι₁ ≫ d = const x) (hd₀' : ι₀ ≫ d' = q) (hd₁' : ι₁ ≫ d' = const y)
    (G : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ G = fst A _ ≫ q)
    (h₁ : ι₁ ≫ G = snd A _ ≫ f.toMap)
    (e₀ : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst A Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
      (snd A Δ[1]) ≫ G = d)
    (e₁ : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst A Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
      (snd A Δ[1]) ≫ G = d') :
    cls hcA (forget_coconeVertexOf d' y hd₀' hd₁') =
      cls hcA (forget_coconeVertexOf d x hd₀ hd₁) ≫ edgeClass f := by
  let L := altSlice.lift G f.toMap h₀ h₁
  have hf₀ : f.toMap.app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
    have h := congrArg SSet.yonedaEquiv (δ_one_toMap f)
    rwa [yonedaEquiv_const, stdSimplex.δ_one_eq_const, const_comp, yonedaEquiv_const] at h
  have hf₁ : f.toMap.app _ (stdSimplex.obj₀Equiv.symm 1) = y := by
    have h := congrArg SSet.yonedaEquiv (δ_zero_toMap f)
    rwa [yonedaEquiv_const, stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_const] at h
  let e : Edge (coconeVertexOf d x hd₀ hd₁) (coconeVertexOf d' y hd₀' hd₁') :=
    (unitEdge.map L).ofEq (app_lift_eq_coconeVertexOf G _ h₀ h₁ 0 hd₀ hd₁ e₀ hf₀)
      (app_lift_eq_coconeVertexOf G _ h₀ h₁ 1 hd₀' hd₁' e₁ hf₁)
  refine cls_comp (leftFibrations_forget q) hcA _ _ e f ?_
  change (forget q).app _ (L.app _ unitEdge.edge) = f.edge
  have hu : unitEdge.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := rfl
  have hL : L ≫ forget q = f.toMap := lift_forget' G _ h₀ h₁
  rw [hu, ← yonedaEquiv_comp, Category.id_comp, ← yonedaEquiv_comp, hL]
  exact Equiv.apply_symm_apply _ _

section Squares

open InitialVertex

variable {A K : SSet.{u}} (H : A ⊗ Δ[1] ⟶ K)

/-- The side of a square over a vertex of the first interval. -/
noncomputable abbrev side (A : SSet.{u}) (i : Fin 2) : A ⊗ Δ[1] ⟶ (A ⊗ Δ[1]) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst A Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)))
    (snd A Δ[1])

/-- The minimum of the two interval coordinates of a square. -/
noncomputable abbrev sideMin (A : SSet.{u}) : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[1] :=
  CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ minMap

omit [Quasicategory C] in
/-- The minimum on the start. -/
theorem ι₀_sideMin : ι₀ ≫ sideMin A = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [sideMin, comp_lift_assoc, ι₀_fst_assoc, ι₀_snd]
  exact lift_comp_minMap_const_zero _

omit [Quasicategory C] in
/-- The minimum on the end. -/
theorem ι₁_sideMin : ι₁ ≫ sideMin A = snd A Δ[1] := by
  rw [sideMin, comp_lift_assoc, ι₁_fst_assoc, ι₁_snd]
  exact lift_comp_minMap_const_one _

omit [Quasicategory C] in
/-- The minimum on the first side. -/
theorem side_zero_sideMin : side A 0 ≫ sideMin A = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [sideMin, comp_lift_assoc, lift_fst_assoc, lift_snd, lift_snd]
  exact lift_const_zero_comp_minMap _

omit [Quasicategory C] in
/-- The minimum on the second side. -/
theorem side_one_sideMin : side A 1 ≫ sideMin A = snd A Δ[1] := by
  rw [sideMin, comp_lift_assoc, lift_fst_assoc, lift_snd, lift_snd]
  exact lift_const_one_comp_minMap _

omit [Quasicategory C] in
/-- The first coordinates on a side. -/
theorem side_whiskerRight_fst (i : Fin 2) : side A i ≫ fst A Δ[1] ▷ Δ[1] = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- The square from a cone to the diagonal cocone. -/
noncomputable abbrev coneSquare : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (fst A Δ[1] ▷ Δ[1] ≫ H) (sideMin A)

/-- The square from a restriction to the diagonal cocone. -/
noncomputable abbrev legSquare : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (sideMin A) ≫ H) (snd _ _)

variable {H} {k : A ⟶ K} (hH₀ : ι₀ ≫ H = k) {v : K _⦋0⦌} (hH₁ : ι₁ ≫ H = const v)

omit [Quasicategory C] in
include hH₀ in
/-- The start of the first square. -/
theorem ι₀_coneSquare : ι₀ ≫ coneSquare H = fst A Δ[1] ≫ k ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, ι₀_comp_assoc, hH₀, Category.assoc, Category.assoc, ι₀_fst,
      Category.comp_id]
  · rw [Category.assoc, lift_snd, ι₀_sideMin, Category.assoc, Category.assoc, ι₀_snd, comp_const,
      comp_const]

omit [Quasicategory C] in
include hH₁ in
/-- The end of the first square. -/
theorem ι₁_coneSquare : ι₁ ≫ coneSquare H =
    snd A Δ[1] ≫ CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, ι₁_comp_assoc, hH₁, Category.assoc, lift_fst, comp_const,
      comp_const]
  · rw [Category.assoc, lift_snd, ι₁_sideMin, Category.assoc, lift_snd, Category.comp_id]

omit [Quasicategory C] in
/-- The sides of the first square. -/
theorem side_zero_coneSquare : side A 0 ≫ coneSquare H = H ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, reassoc_of% side_whiskerRight_fst, Category.assoc, ι₀_fst,
      Category.comp_id]
  · rw [Category.assoc, lift_snd, side_zero_sideMin, Category.assoc, ι₀_snd, comp_const]

omit [Quasicategory C] in
/-- The sides of the first square. -/
theorem side_one_coneSquare :
    side A 1 ≫ coneSquare H = CartesianMonoidalCategory.lift H (snd A Δ[1]) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, reassoc_of% side_whiskerRight_fst, lift_fst]
  · rw [Category.assoc, lift_snd, side_one_sideMin, lift_snd]

omit [Quasicategory C] in
include hH₀ in
/-- The start of the second square. -/
theorem ι₀_legSquare : ι₀ ≫ legSquare H = fst A Δ[1] ≫ k ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, comp_lift_assoc, ι₀_fst_assoc, ι₀_sideMin, ← hH₀,
      Category.assoc, Category.assoc, ι₀_fst, Category.comp_id, ← Category.assoc]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · rw [Category.assoc, lift_snd, ι₀_snd, Category.assoc, Category.assoc, ι₀_snd, comp_const,
      comp_const]

omit [Quasicategory C] in
/-- The end of the second square. -/
theorem ι₁_legSquare : ι₁ ≫ legSquare H = H ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, comp_lift_assoc, ι₁_fst_assoc, ι₁_sideMin, lift_fst_snd,
      Category.id_comp, Category.assoc, ι₁_fst, Category.comp_id]
  · rw [Category.assoc, lift_snd, ι₁_snd, Category.assoc, ι₁_snd, comp_const]

omit [Quasicategory C] in
include hH₀ in
/-- The sides of the second square. -/
theorem side_zero_legSquare : side A 0 ≫ legSquare H = k ▷ Δ[1] := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc, lift_fst, side_zero_sideMin,
      whiskerRight_fst, ← hH₀, ← Category.assoc]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · rw [Category.assoc, lift_snd, lift_snd, whiskerRight_snd]

omit [Quasicategory C] in
/-- The sides of the second square. -/
theorem side_one_legSquare :
    side A 1 ≫ legSquare H = CartesianMonoidalCategory.lift H (snd A Δ[1]) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, comp_lift_assoc, lift_fst_assoc, lift_fst, side_one_sideMin,
      lift_fst_snd, Category.id_comp, lift_fst]
  · rw [Category.assoc, lift_snd, lift_snd, lift_snd]

omit [Quasicategory C] in
include hH₁ in
/-- The diagonal cocone ends at the apex. -/
theorem ι₁_lift_snd :
    ι₁ ≫ CartesianMonoidalCategory.lift H (snd A Δ[1]) = (SSet.const v : A ⟶ K) ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, hH₁, Category.assoc, ι₁_fst, Category.comp_id]
  · rw [Category.assoc, lift_snd, ι₁_snd, Category.assoc, ι₁_snd, comp_const]

omit [Quasicategory C] in
include hH₀ in
/-- The diagonal cocone starts at the diagram. -/
theorem ι₀_lift_snd : ι₀ ≫ CartesianMonoidalCategory.lift H (snd A Δ[1]) = k ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, hH₀, Category.assoc, ι₀_fst, Category.comp_id]
  · rw [Category.assoc, lift_snd, ι₀_snd, Category.assoc, ι₀_snd, comp_const]

end Squares

/-- **A leg.**  The class of the restriction of a cocone to a shape with a cone to `v` is the
class of the cone followed by the leg at `v`. -/
theorem cls_restrict_eq_comp_leg {A K : SSet.{u}} (k : A ⟶ K) (h : K ⊗ Δ[1] ⟶ C) {y : C _⦋0⦌}
    (hy : ι₁ ≫ h = const y) {pA : A ⟶ C} (hk : k ≫ ι₀ ≫ h = pA) {cA : (altSlice pA) _⦋0⦌}
    (hcA : IsStronglyInitial cA) (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K) (hH₀ : ι₀ ≫ H = k)
    (hH₁ : ι₁ ≫ H = const v) (ℓ : Edge ((ι₀ ≫ h).app _ v) y)
    (hℓ : ℓ.toMap = CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ h) :
    cls hcA ((app_map (restrictTo k hk) (restrictTo_forget k hk) _).trans
        (forget_coconeVertexOf h y rfl hy)) =
      cls hcA (forget_coconeVertexOf (H ≫ ι₀ ≫ h) ((ι₀ ≫ h).app _ v)
        (by rw [← Category.assoc, hH₀, hk]) (by rw [← Category.assoc, hH₁, const_comp])) ≫
        edgeClass ℓ := by
  subst hk
  -- the diagonal cocone
  let d' : A ⊗ Δ[1] ⟶ C := CartesianMonoidalCategory.lift H (snd A Δ[1]) ≫ h
  have hd₀' : ι₀ ≫ d' = k ≫ ι₀ ≫ h := by
    rw [← Category.assoc, ι₀_lift_snd hH₀, Category.assoc]
  have hd₁' : ι₁ ≫ d' = const y := by
    rw [← Category.assoc, ι₁_lift_snd hH₁, Category.assoc, hy, comp_const]
  have E₁ := cls_comp_of_square hcA ℓ (d := H ≫ ι₀ ≫ h) (d' := d')
    (by rw [← Category.assoc, hH₀]) (by rw [← Category.assoc, hH₁, const_comp]) hd₀' hd₁'
    (coneSquare H ≫ h)
    (by rw [← Category.assoc, ι₀_coneSquare hH₀, Category.assoc, Category.assoc])
    (by rw [← Category.assoc, ι₁_coneSquare hH₁, hℓ, Category.assoc])
    (by rw [← Category.assoc, side_zero_coneSquare, Category.assoc])
    (by rw [← Category.assoc, side_one_coneSquare])
  have hk₀ : ι₀ ≫ k ▷ Δ[1] ≫ h = k ≫ ι₀ ≫ h := ι₀_comp_assoc _ _
  have hk₁ : ι₁ ≫ k ▷ Δ[1] ≫ h = const y := by rw [ι₁_comp_assoc, hy, comp_const]
  have E₂ := cls_comp_of_square hcA (Edge.id y) hk₀ hk₁ hd₀' hd₁' (legSquare H ≫ h)
    (by rw [← Category.assoc, ι₀_legSquare hH₀, Category.assoc, Category.assoc])
    (by rw [Edge.toMap_id, comp_const, ← Category.assoc, ι₁_legSquare, Category.assoc, hy, comp_const])
    (by rw [← Category.assoc, side_zero_legSquare hH₀])
    (by rw [← Category.assoc, side_one_legSquare])
  refine (cls_congr hcA (restrictTo_coconeVertexOf k rfl h y rfl hy) _
    (forget_coconeVertexOf (k ▷ Δ[1] ≫ h) y hk₀ hk₁)).trans ?_
  rw [← E₁, E₂]
  exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)).symm

omit [Quasicategory C] in
/-- A class followed to an equal apex. -/
theorem comp_cls_transport {T : SSet.{u}} {π : T ⟶ C} {c : T _⦋0⦌} (hc : IsStronglyInitial c)
    {t : T _⦋0⦌} {y y' : C _⦋0⦌} (ht : π.app _ t = y') (e : y' = y) {x : C _⦋0⦌}
    (β : hoObj x ⟶ hoObj (π.app _ c)) (f : Edge x y)
    (hβ : β ≫ cls hc ht = edgeClass (f.ofEq rfl e.symm)) :
    β ≫ cls hc (ht.trans e) = edgeClass f := by
  subst e
  exact hβ

variable [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory]
  {o : C _⦋0⦌} (ho : IsStronglyInitial o) (ho' : IsZero (hoObj o))
  (hcoprod : ∀ (J : Type u) [Small.{w} J],
    Limits.HasColimitsOfShape (Discrete J) ((truncation 2).obj C).HomotopyCategory)
  (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C,
    ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c)
  (hcolim : ∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)] (p : K ⟶ C),
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)

include ho ho' hcoprod hpush hcolim in
/-- **Morphisms into a filtered colimit factor through a leg**, out of an object that meets
coproducts finitely and lifts along maps. -/
theorem exists_factor_leg [Small.{w} (ULift.{u} ℕ)] {K : SSet.{u}}
    (hKs : ∀ n, Small.{w} (K.obj n)) (hK : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K)
    (h : K ⊗ Δ[1] ⟶ C) {y : C _⦋0⦌} (hh : IsColimitCocone h y) {x : C _⦋0⦌}
    (hX : MeetsFinitely.{w} (hoObj x)) (hX' : LiftsAlong (hoObj x)) (f : Edge x y) :
    ∃ (k : K _⦋0⦌) (g : Edge x ((ι₀ ≫ h).app _ k)) (ℓ : Edge ((ι₀ ≫ h).app _ k) y),
      ℓ.edge = SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ h) ∧
      edgeClass g ≫ edgeClass ℓ = edgeClass f := by
  obtain ⟨hy, -⟩ := id hh
  have hc := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h y rfl hy).1 hh
  have hfc := forget_coconeVertexOf h y rfl hy
  obtain ⟨A, hA, k, hk, hlift⟩ := exists_finite_lift ho ho' hcoprod hpush hcolim hX hX' K
    (ι₀ ≫ h) hc (edgeClass (f.ofEq rfl hfc.symm))
  have : ∀ n, Small.{w} (A.obj n) := fun n => small_of_injective
    (β := K.obj n) (f := k.app n) ((mono_iff_injective (k.app n)).1 inferInstance)
  obtain ⟨cA, hcA⟩ := hcolim A (k ≫ ι₀ ≫ h)
  obtain ⟨β, hβ⟩ := hlift _ rfl cA hcA
  obtain ⟨v, H, hH₀, hH₁⟩ := hK.exists_homotopy_const le_rfl A k
  have hv : ∀ i : Fin 2, (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))).app _
      (stdSimplex.obj₀Equiv.symm i) =
        ((v, stdSimplex.obj₀Equiv.symm i) : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :=
    fun i => Prod.ext (const_app_zero v (stdSimplex.obj₀Equiv.symm i)) rfl
  have hv₀ : (ι₀ : K ⟶ K ⊗ Δ[1]).app _ v =
      ((v, stdSimplex.obj₀Equiv.symm 0) : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :=
    Prod.ext rfl (const_app_zero (stdSimplex.obj₀Equiv.symm 0) v)
  have hv₁ : (ι₁ : K ⟶ K ⊗ Δ[1]).app _ v =
      ((v, stdSimplex.obj₀Equiv.symm 1) : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :=
    Prod.ext rfl (const_app_zero (stdSimplex.obj₀Equiv.symm 1) v)
  let ℓ : Edge ((ι₀ ≫ h).app _ v) y := (unitEdge.map
    (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ h)).ofEq
      (congrArg (h.app _) ((hv 0).trans hv₀.symm))
      ((congrArg (h.app _) ((hv 1).trans hv₁.symm)).trans
        ((congrArg (fun φ : K ⟶ C => φ.app _ v) hy).trans (const_app_zero _ _)))
  have hℓ : ℓ.edge =
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ h) := by
    rw [← Category.id_comp (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ h),
      yonedaEquiv_comp]
    rfl
  have hℓm : ℓ.toMap = CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ h := by
    rw [Edge.toMap, hℓ, Equiv.symm_apply_apply]
  have E := cls_restrict_eq_comp_leg k h hy rfl hcA v H hH₀ hH₁ ℓ hℓm
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (β ≫ cls hcA (forget_coconeVertexOf (H ≫ ι₀ ≫ h)
    ((ι₀ ≫ h).app _ v) (by rw [← Category.assoc, hH₀]) (by rw [← Category.assoc, hH₁, const_comp])))
  refine ⟨v, g, ℓ, hℓ, ?_⟩
  rw [show edgeClass g = _ from hg, Category.assoc, ← E]
  exact comp_cls_transport hcA _ hfc β f hβ

end InfinityCat.LeftClass
