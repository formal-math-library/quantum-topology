import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# Left fibrations with a strongly initial vertex

A left fibration with a strongly initial vertex is corepresented by it: maps out of it over the
base are given by the image of that vertex, two of them with the same image are naturally
equivalent, and a map to another such fibration which preserves the vertices is an equivalence.

## Main results

* `SSet.leftFibrations.exists_map_of_isStronglyInitial`.
* `SSet.leftFibrations.isEquivalence_of_isStronglyInitial`.
* `InfinityCat.IsEquivalence.isStronglyInitial_app`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- An equivalence preserves strongly initial vertices. -/
theorem IsEquivalence.isStronglyInitial_app {f : X ⟶ Y} (hf : IsEquivalence f) {x : X _⦋0⦌}
    (hx : IsStronglyInitial x) : IsStronglyInitial (f.app _ x) := by
  obtain ⟨hX, hY, G, ⟨h, h₀, h₁, hh⟩, hG⟩ := hf
  have hH : AreNaturallyEquivalent (𝟙 X) (f ≫ G) := ⟨h, h₀, h₁, hh⟩
  have hG' : IsEquivalence G := ⟨hY, hX, f, hG.symm, hH.symm⟩
  refine hG'.isStronglyInitial_of_app ?_
  let e : X _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)
  have hend : ∀ j : Fin 2, X.δ j.rev e =
      (lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ h).app _ x := fun j => by
    refine (δ_naturality_apply h j.rev _).symm.trans (congrArg (h.app _) (Prod.ext ?_ ?_))
    · exact (Functor.map_comp_apply X _ _ x).symm.trans
        ((congrArg (fun φ => X.map φ x) (Quiver.Hom.unop_inj
          (SimplexCategory.isTerminalZero.hom_ext _ _))).trans (Functor.map_id_apply X _ x))
    · refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
      funext i
      fin_cases j <;> fin_cases i <;> rfl
  have e₀ : X.δ 1 e = x :=
    (hend 0).trans (congrArg (fun φ : X ⟶ X => φ.app _ x) h₀)
  have e₁ : X.δ 0 e = G.app _ (f.app _ x) :=
    (hend 1).trans (congrArg (fun φ : X ⟶ X => φ.app _ x) h₁)
  obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hh x)
  exact hx.of_invStruct (I.ofEq (hom' := Edge.mk e e₀ e₁) rfl)

end InfinityCat

namespace SSet.leftFibrations

variable {S B X : SSet.{u}} {q : X ⟶ S} {b : B _⦋0⦌}

/-- A map over the base out of a simplicial set with a strongly initial vertex can take any
value over it. -/
theorem exists_map_of_isStronglyInitial (hq : leftFibrations q) (p : B ⟶ S)
    (hb : InfinityCat.IsStronglyInitial b) (x : X _⦋0⦌) (hx : q.app _ x = p.app _ b) :
    ∃ f : B ⟶ X, f ≫ q = p ∧ f.app _ b = x := by
  have := hb.leftAnodyne q hq
  have sq : CommSq (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm b) q p := ⟨by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hx]⟩
  refine ⟨sq.lift, sq.fac_right, ?_⟩
  have := congrArg SSet.yonedaEquiv sq.fac_left
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-- Maps over the base that agree at a strongly initial vertex are homotopic over it. -/
theorem exists_homotopy_of_isStronglyInitial (hq : leftFibrations q)
    (hb : InfinityCat.IsStronglyInitial b) (f g : B ⟶ X) (hfg : f ≫ q = g ≫ q)
    (h : f.app _ b = g.app _ b) :
    ∃ H : B ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ H ≫ q = fst B _ ≫ f ≫ q := by
  have : Mono (SSet.yonedaEquiv.symm b) := by
    have : ∀ m, Mono ((SSet.yonedaEquiv.symm b).app m) := fun m => (mono_iff_injective _).2
      fun a a' _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  obtain ⟨H, h₀, h₁, hH, -⟩ := hq.exists_homotopy_of_leftAnodyne (SSet.yonedaEquiv.symm b)
    hb.leftAnodyne f g (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h]) hfg
  exact ⟨H, h₀, h₁, hH⟩

/-- A homotopy over a constant homotopy of the base is a natural equivalence. -/
theorem areNaturallyEquivalent_of_homotopy [Quasicategory S] (hq : leftFibrations q)
    (H : B ⊗ Δ[1] ⟶ X) {p : B ⟶ S} (hH : H ≫ q = fst B _ ≫ p) {f g : B ⟶ X} (h₀ : ι₀ ≫ H = f)
    (h₁ : ι₁ ≫ H = g) : InfinityCat.AreNaturallyEquivalent f g := by
  have := hq.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration q
  refine ⟨H, h₀, h₁, fun k => (InfinityCat.isInvertibleEdge_iff_edge _).2
    (hq.isInvertibleEdge_of_map ?_)⟩
  have hc : q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) =
      S.σ 0 (p.app _ k) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_fst_assoc, SSet.const_comp]
    exact congrArg (fun φ => S.map φ _) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact hc ▸ ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- Maps over the base that agree at a strongly initial vertex are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isStronglyInitial [Quasicategory S] (hq : leftFibrations q)
    (hb : InfinityCat.IsStronglyInitial b) (f g : B ⟶ X) (hfg : f ≫ q = g ≫ q)
    (h : f.app _ b = g.app _ b) : InfinityCat.AreNaturallyEquivalent f g := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_of_isStronglyInitial hq hb f g hfg h
  exact areNaturallyEquivalent_of_homotopy hq H hH h₀ h₁

/-- A map over the base of left fibrations with strongly initial vertices which preserves them
is an equivalence. -/
theorem isEquivalence_of_isStronglyInitial [Quasicategory S] {p : B ⟶ S} (hp : leftFibrations p)
    (hq : leftFibrations q) (f : B ⟶ X) (w : f ≫ q = p) (hb : InfinityCat.IsStronglyInitial b)
    (hx : InfinityCat.IsStronglyInitial (f.app _ b)) : InfinityCat.IsEquivalence f := by
  have := hp.innerFibration
  have := hq.innerFibration
  obtain ⟨g, hg, hgx⟩ := exists_map_of_isStronglyInitial hp q hx b
    (congrArg (fun φ => φ.app _ b) w).symm
  refine ⟨quasicategory_of_innerFibration p, quasicategory_of_innerFibration q, g,
    areNaturallyEquivalent_of_isStronglyInitial hp hb _ _ ?_ hgx.symm,
    areNaturallyEquivalent_of_isStronglyInitial hq hx _ _ ?_ (congrArg (f.app _) hgx)⟩
  · rw [Category.id_comp, Category.assoc, hg, w]
  · rw [Category.assoc, w, hg, Category.id_comp]

/-- The two composites to the base of a fibre product of left fibrations are left fibrations. -/
theorem fst_comp_pullback {X₁ X₂ : SSet.{u}} {q₁ : X₁ ⟶ S} {q₂ : X₂ ⟶ S}
    (h₁ : leftFibrations q₁) (h₂ : leftFibrations q₂) :
    leftFibrations (pullback.fst q₁ q₂ ≫ q₁) :=
  MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback q₁ q₂).flip h₂) h₁

/-- Maps over the base between left fibrations corepresented by vertices over the same vertices
carry a strongly initial vertex of the fibre product to one of the other. -/
theorem exists_maps_isStronglyInitial_pullback [Quasicategory S] {A₁ A₂ X₁ X₂ : SSet.{u}}
    {p₁ : A₁ ⟶ S} {p₂ : A₂ ⟶ S} {q₁ : X₁ ⟶ S} {q₂ : X₂ ⟶ S} (hp₁ : leftFibrations p₁)
    (hp₂ : leftFibrations p₂) (hq₁ : leftFibrations q₁) (hq₂ : leftFibrations q₂)
    {a₁ : A₁ _⦋0⦌} {a₂ : A₂ _⦋0⦌} {x₁ : X₁ _⦋0⦌} {x₂ : X₂ _⦋0⦌}
    (ha₁ : InfinityCat.IsStronglyInitial a₁) (ha₂ : InfinityCat.IsStronglyInitial a₂)
    (hx₁ : InfinityCat.IsStronglyInitial x₁) (hx₂ : InfinityCat.IsStronglyInitial x₂)
    (e₁ : q₁.app _ x₁ = p₁.app _ a₁) (e₂ : q₂.app _ x₂ = p₂.app _ a₂)
    {w : (pullback p₁ p₂) _⦋0⦌} (hw : InfinityCat.IsStronglyInitial w) :
    ∃ (f₁ : A₁ ⟶ X₁) (f₂ : A₂ ⟶ X₂) (h₁ : f₁ ≫ q₁ = p₁) (h₂ : f₂ ≫ q₂ = p₂),
      f₁.app _ a₁ = x₁ ∧ f₂.app _ a₂ = x₂ ∧
        InfinityCat.IsStronglyInitial ((pullback.lift (f := q₁) (g := q₂)
          (pullback.fst p₁ p₂ ≫ f₁) (pullback.snd p₁ p₂ ≫ f₂)
          (by rw [Category.assoc, Category.assoc, h₁, h₂, pullback.condition])).app _ w) := by
  obtain ⟨f₁, hf₁, hfa₁⟩ := exists_map_of_isStronglyInitial hq₁ p₁ ha₁ x₁ e₁
  obtain ⟨f₂, hf₂, hfa₂⟩ := exists_map_of_isStronglyInitial hq₂ p₂ ha₂ x₂ e₂
  obtain ⟨g₁, hg₁, hgx₁⟩ := exists_map_of_isStronglyInitial hp₁ q₁ hx₁ a₁ e₁.symm
  obtain ⟨g₂, hg₂, hgx₂⟩ := exists_map_of_isStronglyInitial hp₂ q₂ hx₂ a₂ e₂.symm
  obtain ⟨H₁, b₁, c₁, d₁⟩ := exists_homotopy_of_isStronglyInitial hp₁ ha₁ (𝟙 _) (f₁ ≫ g₁)
    (by rw [Category.id_comp, Category.assoc, hg₁, hf₁])
    ((congrArg (g₁.app _) hfa₁).trans hgx₁).symm
  obtain ⟨H₂, b₂, c₂, d₂⟩ := exists_homotopy_of_isStronglyInitial hp₂ ha₂ (𝟙 _) (f₂ ≫ g₂)
    (by rw [Category.id_comp, Category.assoc, hg₂, hf₂])
    ((congrArg (g₂.app _) hfa₂).trans hgx₂).symm
  obtain ⟨K₁, k₁, l₁, m₁⟩ := exists_homotopy_of_isStronglyInitial hq₁ hx₁ (g₁ ≫ f₁) (𝟙 _)
    (by rw [Category.id_comp, Category.assoc, hf₁, hg₁])
    ((congrArg (f₁.app _) hgx₁).trans hfa₁)
  obtain ⟨K₂, k₂, l₂, m₂⟩ := exists_homotopy_of_isStronglyInitial hq₂ hx₂ (g₂ ≫ f₂) (𝟙 _)
    (by rw [Category.id_comp, Category.assoc, hf₂, hg₂])
    ((congrArg (f₂.app _) hgx₂).trans hfa₂)
  rw [Category.id_comp] at d₁ d₂
  rw [Category.assoc, hf₁, hg₁] at m₁
  rw [Category.assoc, hf₂, hg₂] at m₂
  let F : pullback p₁ p₂ ⟶ pullback q₁ q₂ := pullback.lift (pullback.fst _ _ ≫ f₁)
    (pullback.snd _ _ ≫ f₂) (by rw [Category.assoc, Category.assoc, hf₁, hf₂, pullback.condition])
  let G : pullback q₁ q₂ ⟶ pullback p₁ p₂ := pullback.lift (pullback.fst _ _ ≫ g₁)
    (pullback.snd _ _ ≫ g₂) (by rw [Category.assoc, Category.assoc, hg₁, hg₂, pullback.condition])
  let H : pullback p₁ p₂ ⊗ Δ[1] ⟶ pullback p₁ p₂ :=
    pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ H₁) (pullback.snd _ _ ▷ Δ[1] ≫ H₂) (by
      rw [Category.assoc, Category.assoc, d₁, d₂, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        pullback.condition])
  let K : pullback q₁ q₂ ⊗ Δ[1] ⟶ pullback q₁ q₂ :=
    pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ K₁) (pullback.snd _ _ ▷ Δ[1] ≫ K₂) (by
      rw [Category.assoc, Category.assoc, m₁, m₂, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        pullback.condition])
  have hp := fst_comp_pullback hp₁ hp₂
  have hq := fst_comp_pullback hq₁ hq₂
  have := hp.innerFibration
  have := hq.innerFibration
  have hF : InfinityCat.IsEquivalence F := by
    refine ⟨quasicategory_of_innerFibration (pullback.fst p₁ p₂ ≫ p₁),
      quasicategory_of_innerFibration (pullback.fst q₁ q₂ ≫ q₁), G,
      areNaturallyEquivalent_of_homotopy hp H (p := pullback.fst p₁ p₂ ≫ p₁) ?_ ?_ ?_,
      areNaturallyEquivalent_of_homotopy hq K (p := pullback.fst q₁ q₂ ≫ q₁) ?_ ?_ ?_⟩
    · rw [pullback.lift_fst_assoc, Category.assoc, d₁, whiskerRight_fst_assoc]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, b₁, Category.comp_id,
          Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, ι₀_comp_assoc, b₂, Category.comp_id,
          Category.id_comp]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, c₁, Category.assoc,
          pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, ι₁_comp_assoc, c₂, Category.assoc,
          pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc]
    · rw [pullback.lift_fst_assoc, Category.assoc, m₁, whiskerRight_fst_assoc]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, k₁, Category.assoc,
          pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, ι₀_comp_assoc, k₂, Category.assoc,
          pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, l₁, Category.comp_id,
          Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, ι₁_comp_assoc, l₂, Category.comp_id,
          Category.id_comp]
  exact ⟨f₁, f₂, hf₁, hf₂, hfa₁, hfa₂, hF.isStronglyInitial_app hw⟩

/-- Fibre products of left fibrations corepresented by vertices over the same vertices of the
base are corepresented over the same vertex. -/
theorem exists_isStronglyInitial_pullback [Quasicategory S] {A₁ A₂ X₁ X₂ : SSet.{u}}
    {p₁ : A₁ ⟶ S} {p₂ : A₂ ⟶ S} {q₁ : X₁ ⟶ S} {q₂ : X₂ ⟶ S} (hp₁ : leftFibrations p₁)
    (hp₂ : leftFibrations p₂) (hq₁ : leftFibrations q₁) (hq₂ : leftFibrations q₂)
    {a₁ : A₁ _⦋0⦌} {a₂ : A₂ _⦋0⦌} {x₁ : X₁ _⦋0⦌} {x₂ : X₂ _⦋0⦌}
    (ha₁ : InfinityCat.IsStronglyInitial a₁) (ha₂ : InfinityCat.IsStronglyInitial a₂)
    (hx₁ : InfinityCat.IsStronglyInitial x₁) (hx₂ : InfinityCat.IsStronglyInitial x₂)
    (e₁ : q₁.app _ x₁ = p₁.app _ a₁) (e₂ : q₂.app _ x₂ = p₂.app _ a₂)
    {w : (pullback p₁ p₂) _⦋0⦌} (hw : InfinityCat.IsStronglyInitial w) :
    ∃ z : (pullback q₁ q₂) _⦋0⦌, InfinityCat.IsStronglyInitial z ∧
      (pullback.fst q₁ q₂ ≫ q₁).app _ z = (pullback.fst p₁ p₂ ≫ p₁).app _ w := by
  obtain ⟨f₁, f₂, h₁, h₂, -, -, hz⟩ :=
    exists_maps_isStronglyInitial_pullback hp₁ hp₂ hq₁ hq₂ ha₁ ha₂ hx₁ hx₂ e₁ e₂ hw
  refine ⟨_, hz, congrArg (fun φ : pullback p₁ p₂ ⟶ S => φ.app _ w)
    ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_))⟩
  rw [h₁]

end SSet.leftFibrations
