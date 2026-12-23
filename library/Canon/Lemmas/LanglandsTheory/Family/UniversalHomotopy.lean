import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.LanglandsTheory.Family.CrossingUniversal

/-!
# Homotopic sections have the same universal values

Two sections on the points over the parts of a chain that are joined by a homotopy over the base
have, along a map of parts, values in a commutative square with the values of the homotopy at the
two parts.  These are invertible when the components of the homotopy there are coCartesian, and
then one value is universal exactly when the other is.

## Main results

* `LanglandsTheory.isUniversalOver_iff_of_square`: universality along a square of isomorphisms.
* `LanglandsTheory.isUniversalValue_iff_of_homotopy`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

section Category

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] {P : C ⥤ D} {P' : C' ⥤ D}
  {R : C' ⥤ C} {a b c : D} {φ : a ⟶ b} {ψ : b ⟶ c} {x₀ x₁ : C} {y₀ y₁ : C'}
  {θ₀ : x₀ ⟶ R.obj y₀} {θ₁ : x₁ ⟶ R.obj y₁}

/-- An arrow in a square with a universal one and two isomorphisms over identities is universal. -/
theorem IsUniversalOver.of_square (i : x₀ ⟶ x₁) [IsIso i] [P.IsHomLift (𝟙 a) i] (j : y₀ ⟶ y₁)
    [IsIso j] [P'.IsHomLift (𝟙 b) j] (w : θ₀ ≫ R.map j = i ≫ θ₁)
    (h : IsUniversalOver P P' R φ ψ θ₀) : IsUniversalOver P P' R φ ψ θ₁ := by
  intro W g hg
  have := hg
  obtain ⟨f, ⟨hf, hfg⟩, huniq⟩ := h (i ≫ g) inferInstance
  refine ⟨inv j ≫ f, ⟨?_, ?_⟩, fun f' ⟨hf', hf'g⟩ => ?_⟩
  · have := hf
    have : P'.IsHomLift (𝟙 b ≫ ψ) (inv j ≫ f) := by
      have : P'.IsHomLift (inv (𝟙 b)) (inv j) := inferInstance
      rw [IsIso.inv_id] at this
      infer_instance
    rwa [Category.id_comp] at this
  · have e : θ₁ = inv i ≫ θ₀ ≫ R.map j := by rw [w, IsIso.inv_hom_id_assoc]
    rw [e, Category.assoc, Category.assoc, ← R.map_comp, IsIso.hom_inv_id_assoc, hfg,
      IsIso.inv_hom_id_assoc]
  · have := hf'
    have : P'.IsHomLift ψ (j ≫ f') := by
      have : P'.IsHomLift (𝟙 b ≫ ψ) (j ≫ f') := inferInstance
      rwa [Category.id_comp] at this
    rw [← huniq (j ≫ f') ⟨this, by rw [R.map_comp, reassoc_of% w, hf'g]⟩,
      IsIso.inv_hom_id_assoc]

/-- **Universality along a square** with isomorphisms over identities. -/
theorem isUniversalOver_iff_of_square (i : x₀ ⟶ x₁) [IsIso i] [P.IsHomLift (𝟙 a) i] (j : y₀ ⟶ y₁)
    [IsIso j] [P'.IsHomLift (𝟙 b) j] (w : θ₀ ≫ R.map j = i ≫ θ₁) :
    IsUniversalOver P P' R φ ψ θ₀ ↔ IsUniversalOver P P' R φ ψ θ₁ := by
  refine ⟨IsUniversalOver.of_square i j w, fun h => ?_⟩
  have hi : P.IsHomLift (inv (𝟙 a)) (inv i) := inferInstance
  have hj : P'.IsHomLift (inv (𝟙 b)) (inv j) := inferInstance
  rw [IsIso.inv_id] at hi hj
  refine IsUniversalOver.of_square (inv i) (inv j) ?_ h
  rw [Functor.map_inv, IsIso.comp_inv_eq, Category.assoc, w, IsIso.inv_hom_id_assoc]

end Category

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {s₀ s₁ : partPoints ω σ ⟶ E} (hs₀ : IsCorrespondenceSection ω β p σ s₀)
  (hs₁ : IsCorrespondenceSection ω β p σ s₁) (c : partPoints ω σ ⊗ Δ[1] ⟶ E)

section Value

variable (hc : c ≫ p = fst _ _ ≫ partPoints.base ω β σ) (c₀ : ι₀ ≫ c = s₀) (c₁ : ι₁ ≫ c = s₁)

include hc c₀ c₁ in
/-- The homotopy at a part is an edge between the values there, invertible when its components are
coCartesian. -/
theorem exists_edge_of_sections [Quasicategory B] (hp : InnerFibration p) (x : SubOperation π σ)
    (h : ∀ v : (partSpace ω x) _⦋0⦌, IsCoCartesianEdge p
      (c.app _ ((toPoints ω σ x).app _ ((partSpace ω x).σ 0 v), SSet.yonedaEquiv (𝟙 Δ[1])))) :
    ∃ e : Edge (SSet.yonedaEquiv (partValue x hs₀)) (SSet.yonedaEquiv (partValue x hs₁)),
      (coCartesianSectionsProj p (partSpace.base ω β x ▷ NFin.{w})).app _ e.edge =
        SSet.yonedaEquiv (SSet.const (positionsVertex x) : (Δ[1] : SSet.{w}) ⟶ NFin.{w}) ∧
      edgeFamily e.edge = toPoints ω σ x ▷ Δ[1] ≫ c ∧
      IsIso (HomotopyCategory.homMk e.toTruncated) := by
  have hι : ∀ (u : partPoints ω σ ⟶ partPoints ω σ ⊗ (Δ[1] : SSet.{w}))
      (u' : partSpace ω x ⟶ partSpace ω x ⊗ (Δ[1] : SSet.{w})),
      u' ≫ toPoints ω σ x ▷ Δ[1] = toPoints ω σ x ≫ u →
      u' ≫ toPoints ω σ x ▷ Δ[1] ≫ c = toPoints ω σ x ≫ u ≫ c := fun u u' h => by
    rw [reassoc_of% h]
  obtain ⟨e, he, hef⟩ := exists_edgeBetween (p := p) (a := partSpace.base ω β x)
    (y := SSet.yonedaEquiv (partValue x hs₀)) (z := SSet.yonedaEquiv (partValue x hs₁))
    (toPoints ω σ x ▷ Δ[1] ≫ c) (SSet.const (positionsVertex x))
    (by
      rw [Category.assoc, hc, whiskerRight_fst_assoc, toPoints_base]
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      simp [SSet.comp_const])
    (by rw [familyAt_partValue, hι ι₀ ι₀ (by ext : 1 <;> simp), c₀])
    (by rw [familyAt_partValue, hι ι₁ ι₁ (by ext : 1 <;> simp), c₁])
    (by rw [pointedSetAt_partValue]; simp)
    (by rw [pointedSetAt_partValue]; simp)
  refine ⟨e, he, hef, isIso_homMk_of_coCartesian hp e (m := positionsVertex x)
    (he.trans (const_app_one (A := (Δ[1] : SSet.{w})) (positionsVertex x)
      (SSet.yonedaEquiv (𝟙 _)))) fun v => ?_⟩
  rw [hef]
  exact h v

include hc c₀ c₁ in
/-- **Homotopic sections have the same universal values** along a map of parts at whose ends the
components of the homotopy are coCartesian. -/
theorem isUniversalValue_iff_of_homotopy [Quasicategory B] (hp : InnerFibration p)
    {x y : SubOperation π σ} (f : x ⟶ y)
    (hx : ∀ v : (partSpace ω x) _⦋0⦌, IsCoCartesianEdge p
      (c.app _ ((toPoints ω σ x).app _ ((partSpace ω x).σ 0 v), SSet.yonedaEquiv (𝟙 Δ[1]))))
    (hy : ∀ v : (partSpace ω y) _⦋0⦌, IsCoCartesianEdge p
      (c.app _ ((toPoints ω σ y).app _ ((partSpace ω y).σ 0 v), SSet.yonedaEquiv (𝟙 Δ[1]))))
    {m : FinPtd.{w}} (ψ : (SubOperation.toFinPtd σ).obj y ⟶ m) :
    IsUniversalValue hs₀ f ψ ↔ IsUniversalValue hs₁ f ψ := by
  have := hp
  have := quasicategory_tensor_NFin B
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have := quasicategory_coCartesianSections_of_innerFibration p
    (partSpace.base ω β x ▷ NFin.{w})
  refine exists_congr fun h => ?_
  obtain ⟨kx, hkxn, hkxf, hkxi⟩ := exists_edge_of_sections hs₀ hs₁ c hc c₀ c₁ hp x hx
  obtain ⟨ky, hkyn, hkyf, hkyi⟩ := exists_edge_of_sections hs₀ hs₁ c hc c₀ c₁ hp y hy
  have hlx : (PartSections.index ω β p x).IsHomLift (𝟙 ((SubOperation.toFinPtd σ).obj x))
      (HomotopyCategory.homMk kx.toTruncated) := by
    refine isHomLift_id_of_proj_eq kx ?_
    rw [hkxn, positionsVertex_eq]
  have hly : (PartSections.index ω β p y).IsHomLift (𝟙 ((SubOperation.toFinPtd σ).obj y))
      (HomotopyCategory.homMk ky.toTruncated) := by
    refine isHomLift_id_of_proj_eq ky ?_
    rw [hkyn, positionsVertex_eq]
  refine isUniversalOver_iff_of_square
    (HomotopyCategory.homMk kx.toTruncated :
      valueObj hs₀ x ⟶ valueObj hs₁ x)
    (HomotopyCategory.homMk ky.toTruncated : valueObj hs₀ y ⟶ valueObj hs₁ y) ?_
  -- the square
  let Z := partsPoints (partEdge f) h.path h.path_toOperation
  let κ : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ NFin.{w} := snd _ _ ≫ partsPositions (partEdge f)
  let Φ : partSpace ω x ⊗ ((Δ[1] : SSet.{w}) ⊗ Δ[1]) ⟶ E :=
    lift (partSpace ω x ◁ snd _ _ ≫ Z) (snd _ _ ≫ fst _ _) ≫ c
  have hΦ : Φ ≫ p = partSpace ω x ◁ κ ≫ partSpace.base ω β x ▷ NFin.{w} := by
    rw [Category.assoc, hc, lift_fst_assoc, Category.assoc,
      partsPoints_base (β := β) _ _ h.path_toOperation _ h.path_base,
      MonoidalCategory.whiskerLeft_comp_assoc]
  obtain ⟨V, hV, hVn⟩ := exists_hom_coCartesianFamilies (q := p)
    (g := partSpace.base ω β x ▷ NFin.{w}) Φ κ hΦ fun e u => by
      obtain ⟨u₁, u₂⟩ := u
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective u₁
      let z := Z.app _ (e, (Δ[1] : SSet.{w}).σ 0 u₂)
      change IsCoCartesianEdge p
        (c.app _ (z, (Δ[1] : SSet.{w}).σ 0 (stdSimplex.obj₀Equiv.symm i)))
      rw [← const_app_one (A := partPoints ω σ) (stdSimplex.obj₀Equiv.symm i) z]
      have hz : z ∈ levelEdges ω σ := by
        refine (congrArg SubOperation.IsLevelEdge (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.lift_fst (f := nerveMap (SubOperation.toOperation σ))
            (g := ω) (snd _ (Δ[1] : SSet.{w}) ≫ partEdge f) h.path _) (op ⦋1⦌))
          ((e, (Δ[1] : SSet.{w}).σ 0 u₂) : (partSpace ω x ⊗ Δ[1]) _⦋1⦌))).mpr ?_
        change SubOperation.level _ = SubOperation.level _
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective u₂
        rfl
      fin_cases i
      · exact (congrArg (fun s : partPoints ω σ ⟶ E => IsCoCartesianEdge p (s.app _ z)) c₀).mpr
          (hs₀.2 z hz)
      · exact (congrArg (fun s : partPoints ω σ ⟶ E => IsCoCartesianEdge p (s.app _ z)) c₁).mpr
          (hs₁.2 z hz)
  rw [uncurry_eq_familiesMap] at hV
  have hside : ∀ {a b : (sectionsOn p (partSpace.base ω β x)) _⦋0⦌} (e : Edge a b)
      (side : (Δ[1] : SSet.{w}) ⟶ Δ[1] ⊗ Δ[1]),
      (coCartesianSectionsProj p (partSpace.base ω β x ▷ NFin.{w})).app _ e.edge =
        SSet.yonedaEquiv (side ≫ κ) →
      edgeFamily e.edge = partSpace ω x ◁ side ≫ Φ → e.edge = SSet.yonedaEquiv (side ≫ V) := by
    intro a b e side hn hfam
    refine edgeFamily_ext (hn.trans ?_) (hfam.trans ?_)
    · rw [← hVn, ← Category.assoc, SSet.yonedaEquiv_comp]
    · rw [edgeFamily, Equiv.symm_apply_apply, whiskerLeft_comp_assoc, hV]
  let v₀ : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hpos : ∀ (v : (Δ[1] : SSet.{w}) _⦋0⦌) (z : SubOperation π σ),
      (partEdge f).app _ v = nerveEquiv.symm z →
      (lift (𝟙 (Δ[1] : SSet.{w})) (SSet.const v) : (Δ[1] : SSet.{w}) ⟶ _) ≫ κ =
        SSet.const (positionsVertex z) := fun v z hz => by
    rw [lift_snd_assoc]
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    exact congrArg ((nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app _) hz
  have hZ : ∀ (i : Fin 2) (z : SubOperation π σ) (r : partSpace ω x ⟶ partSpace ω z),
      (partEdge f).app _ (stdSimplex.obj₀Equiv.symm i) = nerveEquiv.symm z →
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h.path = r ≫ pullback.snd _ _ →
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Z = r ≫ toPoints ω σ z :=
    fun i z r hi hr => pullback.hom_ext
      (by
        rw [Category.assoc, Category.assoc, pullback.lift_fst, toPoints, pullback.lift_fst,
          lift_snd_assoc, SSet.const_comp, hi]
        exact (SSet.comp_const _ _).symm)
      (by rw [Category.assoc, Category.assoc, pullback.lift_snd, toPoints, pullback.lift_snd, hr])
  have htop : (h.valueEdge hs₀).edge =
      SSet.yonedaEquiv (lift (SSet.const v₀) (𝟙 _) ≫ V) := by
    refine hside _ _ ((proj_valueEdge hs₀ h).trans (by rw [lift_snd_assoc, Category.id_comp])) ?_
    rw [edgeFamily_valueEdge, ← c₀]
    ext d z
    rfl
  have hbot : (h.valueEdge hs₁).edge =
      SSet.yonedaEquiv (lift (SSet.const v₁) (𝟙 _) ≫ V) := by
    refine hside _ _ ((proj_valueEdge hs₁ h).trans (by rw [lift_snd_assoc, Category.id_comp])) ?_
    rw [edgeFamily_valueEdge, ← c₁]
    ext d z
    rfl
  have hleft : kx.edge = SSet.yonedaEquiv (lift (𝟙 _) (SSet.const v₀) ≫ V) := by
    refine hside _ _ (hkxn.trans ?_) (hkxf.trans ?_)
    · rw [hpos v₀ x ((yonedaEquiv_symm_app_zero _).trans (nerve.edgeMk f).src_eq)]
    · have e := hZ 0 x (𝟙 _) ((yonedaEquiv_symm_app_zero _).trans (nerve.edgeMk f).src_eq)
        (by rw [Category.id_comp]; exact h.ι₀_path)
      rw [Category.id_comp] at e
      rw [← e]
      ext d z
      rfl
  have hright : (ky.map (h.restrict p)).edge =
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const v₁) ≫ V) := by
    refine hside _ _ ((proj_sectionsPullback h.target h.target_base ky.edge).trans (hkyn.trans ?_))
      ((edgeFamily_sectionsPullback h.target h.target_base ky.edge).trans ?_)
    · rw [hpos v₁ y ((yonedaEquiv_symm_app_one _).trans (nerve.edgeMk f).tgt_eq)]
    · rw [hkyf, ← MonoidalCategory.comp_whiskerRight_assoc,
        ← hZ 1 y h.target ((yonedaEquiv_symm_app_one _).trans (nerve.edgeMk f).tgt_eq) h.ι₁_path]
      ext d z
      rfl
  let D : Edge (SSet.yonedaEquiv (partValue x hs₀))
      ((h.restrict p).app _ (SSet.yonedaEquiv (partValue y hs₁))) :=
    Edge.mk (SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ V)) (by
      refine Eq.trans ?_ (h.valueEdge hs₀).src_eq
      rw [htop, LanglandsSpectral.δ_one_yonedaEquiv, LanglandsSpectral.δ_one_yonedaEquiv]
      simp only [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
      rfl) (by
      refine Eq.trans ?_ (h.valueEdge hs₁).tgt_eq
      rw [hbot, LanglandsSpectral.δ_zero_yonedaEquiv, LanglandsSpectral.δ_zero_yonedaEquiv]
      simp only [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
      rfl)
  obtain ⟨h₁, h₂⟩ := SSet.homMk_square V kx (h.valueEdge hs₁) (h.valueEdge hs₀)
    (ky.map (h.restrict p)) D hleft hbot htop hright rfl
  exact h₂.trans h₁.symm

end Value

end LanglandsTheory

end
