import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DG.ZeroFamily
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepFibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartLevels
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.ZeroTransport

/-!
# A lift of a section on kept parts that is zero on the other parts

Over a chain of one operation, a section on the kept parts extends to all parts by zero on the
parts with no kept output, when the section at the start is equivalent to zero and the points over
kept parts alone are kept points.

## Main results

* `LanglandsSpectral.exists_section_keep_eq`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {O O' : Type (u + 1)} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{u + 1}}
  {π' : O' ⥤ FinPtd.{u + 1}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π')

/-- The output of the part is kept. -/
def IsKeptPart {n : ℕ} {σ : ComposableArrows O n} (x : SubOperation π σ) : Prop :=
  ∃ a, ι.toFun _ a = x.root

variable {ι}

/-- A part of a part with kept output has kept output. -/
theorem IsKeptPart.map {n : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ} (f : x ⟶ y)
    (hx : IsKeptPart ι x) : IsKeptPart ι y := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨a, ha, -⟩ := (ι.map_eq_some _ y.root b).1 (f.map_root.trans (congrArg some hb.symm))
  exact ⟨a, ha⟩

/-- A part with the same last level as a kept part of it has kept output. -/
theorem IsKeptPart.of_last_eq {n : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ}
    (f : x ⟶ y) (hy : IsKeptPart ι y) (h : y.last = x.last) : IsKeptPart ι x := by
  obtain ⟨f₁, f₂, f₃, hr⟩ := f
  obtain ⟨fx, lx, ax, h₁, h₂, rx⟩ := x
  obtain ⟨fy, ly, ay, h₁', h₂', ry⟩ := y
  obtain rfl : ay = ax := h
  have e : positionMap π (σ.map (homOfLE f₃)) ry = some ry :=
    (congrArg (fun g => positionMap π g ry) (σ.map_id ay)).trans (congrFun (positionMap_id π _) ry)
  obtain rfl : ry = rx := Option.some_injective _ (e.symm.trans hr)
  exact hy

variable (ι) {k : Type u} [CommRing k] {W W' : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ DGAlgebra k}
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') (σ : ComposableArrows O 1)

/-- The points none of whose parts has kept output at the end. -/
def lowerPoints : (partPoints ω σ).Subcomplex where
  obj _ := {x | ∀ j, IsKeptPart ι (partAt ω σ x j) → (partAt ω σ x j).last = 0}
  map φ x hx j := by
    rw [partAt_map]
    exact hx _

variable {ι σ}

/-- A point is lower or all its parts have kept output. -/
theorem mem_lowerPoints_or_forall_isKeptPart {d : SimplexCategoryᵒᵖ}
    (x : (partPoints ω σ).obj d) :
    x ∈ (lowerPoints ι σ (ω := ω)).obj d ∨ ∀ j, IsKeptPart ι (partAt ω σ x j) := by
  refine or_iff_not_imp_left.2 fun h i => ?_
  obtain ⟨j, hj, hl⟩ : ∃ j, IsKeptPart ι (partAt ω σ x j) ∧ (partAt ω σ x j).last ≠ 0 := by
    by_contra hc
    exact h fun j hj => by_contra fun hl => hc ⟨j, hj, hl⟩
  rcases le_total j i with hle | hle
  · exact hj.map (((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d x).map
      (homOfLE hle))
  · refine hj.of_last_eq (((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d x).map
      (homOfLE hle)) ?_
    have h₁ := ((((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d x).map
      (homOfLE hle)) : partAt ω σ x i ⟶ partAt ω σ x j).last_le
    exact (show ∀ a b : Fin 2, a ≠ 0 → a ≤ b → a = b by decide) _ _ hl h₁

/-- A lower kept point is kept from the start. -/
theorem exists_restrict_keep_eq {d : SimplexCategoryᵒᵖ} (b : (partPoints ω' (σ ⋙ Φ)).obj d)
    (hb : (partPoints.keep ι α hω σ).app d b ∈ (lowerPoints ι σ).obj d) :
    ∃ a, (partPoints.restrict ω' (σ ⋙ Φ) (OrderHom.const (Fin 1) (0 : Fin 2))).app d a = b := by
  refine exists_restrict_eq ω' _ (fun a a' _ => Subsingleton.elim (α := Fin 1) a a') ?_
  have h₀ : ∀ j, (partAt ω' (σ ⋙ Φ) b j).last = 0 := fun j => by
    have h := hb j (by rw [partAt_keep]; exact ⟨_, rfl⟩)
    rwa [partAt_keep] at h
  refine (levelsOf_subset_iff ω' _ _ _).2 fun j => ?_
  have hl := (partAt ω' (σ ⋙ Φ) b j).le_last
  have hf := (partAt ω' (σ ⋙ Φ) b j).first_le
  rw [h₀ j] at hl
  have e : ∀ a : Fin 2, a ≤ 0 → a ∈ Set.range (OrderHom.const (Fin 1) (0 : Fin 2)) :=
    fun a ha => ⟨0, (le_antisymm ha (Fin.zero_le _)).symm⟩
  exact ⟨e _ (hf.trans hl), e _ hl, e _ (h₀ j).le⟩

variable [Algebra ℚ k] [Mono α]

/-- The kept points from the start. -/
abbrev keepStart : partPoints ω' (ComposableArrows.whiskerLeft (σ ⋙ Φ)
    (OrderHom.const (Fin 1) (0 : Fin 2)).monotone.functor) ⟶ partPoints ω σ :=
  partPoints.restrict ω' (σ ⋙ Φ) (OrderHom.const (Fin 1) (0 : Fin 2)) ≫
    partPoints.keep ι α hω σ

omit [Algebra ℚ k] in
/-- The kept points from the start are injective and lower. -/
theorem keepStart_spec : Mono (keepStart α hω (σ := σ)) ∧
    Subcomplex.range (keepStart α hω (σ := σ)) ≤ lowerPoints ι σ := by
  refine ⟨?_, ?_⟩
  · rw [NatTrans.mono_iff_mono_app]
    exact fun d => (mono_iff_injective _).2 ((keep_app_injective ι α hω σ d).comp
      (restrict_app_injective ω' _ (fun a a' _ => Subsingleton.elim (α := Fin 1) a a') d))
  · rintro d _ ⟨a, rfl⟩ j -
    rw [keepStart, NatTrans.comp_app_apply, partAt_keep]
    exact congrArg SubOperation.last (partAt_restrict ω' _ _ a j)

variable {α hω}

include hβ in
/-- **A section on kept parts extends by zero** to all parts. -/
theorem exists_section_keep_eq
    (hrange : ∀ d (x : (partPoints ω σ).obj d), (∀ j, IsKeptPart ι (partAt ω σ x j)) →
      x ∈ (Subcomplex.range (partPoints.keep ι α hω σ)).obj d)
    {r : partPoints ω' (σ ⋙ Φ) ⟶ moduleFamily k}
    (hr : IsCorrespondenceSection ω' β' (moduleFamilyProj k) (σ ⋙ Φ) r)
    (h : partPoints ω' (ComposableArrows.whiskerLeft (σ ⋙ Φ)
      (OrderHom.const (Fin 1) (0 : Fin 2)).monotone.functor) ⊗ Δ[1] ⟶ moduleFamily k)
    (hh : h ≫ moduleFamilyProj k = fst _ _ ≫ partPoints.base ω' β' _)
    (h₀ : SSet.ι₀ ≫ h = partPoints.base ω' β' _ ≫ zeroTuples k)
    (h₁ : SSet.ι₁ ≫ h = partPoints.restrict ω' (σ ⋙ Φ) _ ≫ r)
    (hE : ∀ c, IsCoCartesianEdge (moduleFamilyProj k) (h.app _
      ((partPoints ω' (ComposableArrows.whiskerLeft (σ ⋙ Φ)
        (OrderHom.const (Fin 1) (0 : Fin 2)).monotone.functor)).σ 0 c,
        stdSimplex.objEquiv.symm (𝟙 _)))) :
    ∃ s : partPoints ω σ ⟶ moduleFamily k,
      IsCorrespondenceSection ω β (moduleFamilyProj k) σ s ∧
        partPoints.keep ι α hω σ ≫ s = r ∧
          ∀ d (x : (partPoints ω σ).obj d), (∀ j, ¬ IsKeptPart ι (partAt ω σ x j)) →
            s.app d x = (partPoints.base ω β σ ≫ zeroTuples k).app d x := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨hmono, hle⟩ := keepStart_spec α hω (σ := σ)
  let K := lowerPoints ι σ (ω := ω)
  let j₀ := Subcomplex.lift (keepStart α hω (σ := σ)) hle
  have : Mono j₀ := mono_of_mono_fac (Subcomplex.lift_ι _ _)
  let U := Subcomplex.range j₀
  let V : (K : SSet.{u + 1}).Subcomplex :=
    { obj := fun _ => {x | ∀ j, ¬ IsKeptPart ι (partAt ω σ x.1 j)}
      map := fun φ x hx j => by
        refine fun hj => hx (φ.unop.toOrderHom j) ?_
        rwa [← partAt_map ω σ φ x.1 j] }
  have hb : keepStart α hω (σ := σ) ≫ partPoints.base ω β σ = partPoints.base ω' β' _ := by
    rw [keepStart, Category.assoc, partPoints.keep_base ι α hω hβ, partPoints.restrict_base]
  have hinv : inv (Subcomplex.toRange j₀) ≫ keepStart α hω (σ := σ) = U.ι ≫ K.ι := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, Subcomplex.toRange_ι, Subcomplex.lift_ι]
  have hbase : inv (Subcomplex.toRange j₀) ≫ partPoints.base ω' β' _ =
      U.ι ≫ K.ι ≫ partPoints.base ω β σ :=
    (congrArg (inv (Subcomplex.toRange j₀) ≫ ·) hb.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hinv).trans (Category.assoc _ _ _)))
  obtain ⟨s₁, hs₁, hs₁U, hs₁V, hs₁E⟩ := exists_section_deformed
    (isCoCartesianFibration_moduleFamilyProj (k := k)) (innerFibration_moduleFamilyProj k) U V
    (by
      rintro d _ ⟨a, rfl⟩ hV
      refine hV 0 ?_
      rw [show (j₀.app d a).1 = (partPoints.keep ι α hω σ).app d _ from rfl, partAt_keep]
      exact ⟨_, rfl⟩)
    (K.ι ≫ partPoints.base ω β σ) (K.ι ≫ partPoints.base ω β σ ≫ zeroTuples k)
    (by rw [Category.assoc, Category.assoc, zeroTuples_proj, Category.comp_id])
    (inv (Subcomplex.toRange j₀) ▷ Δ[1] ≫ h)
    (by rw [Category.assoc, hh, whiskerRight_fst_assoc, hbase])
    (by rw [SSet.ι₀_comp_assoc, h₀, reassoc_of% hbase])
    (fun c => by
      refine Eq.mp (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_)
        (hE ((inv (Subcomplex.toRange j₀)).app _ c))
      exact congrArg (fun z => h.app _ (z, stdSimplex.objEquiv.symm (𝟙 _)))
        (σ_naturality_apply (inv (Subcomplex.toRange j₀)) 0 c).symm)
  let R := Subcomplex.range (partPoints.keep ι α hω σ)
  have hmk : Mono (partPoints.keep ι α hω σ) := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun d => (mono_iff_injective _).2 (keep_app_injective ι α hω σ d)
  let r₁ : (R : SSet.{u + 1}) ⟶ moduleFamily k :=
    inv (Subcomplex.toRange (partPoints.keep ι α hω σ)) ≫ r
  have hr₁ : ∀ d b (hx : (partPoints.keep ι α hω σ).app d b ∈ R.obj d),
      r₁.app d ⟨_, hx⟩ = r.app d b := fun d b _ =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (show Subcomplex.toRange (partPoints.keep ι α hω σ) ≫ r₁ = r from
        IsIso.hom_inv_id_assoc _ _) d) b)
  have hU : j₀ ≫ s₁ = partPoints.restrict ω' (σ ⋙ Φ) _ ≫ r := by
    rw [← Subcomplex.toRange_ι j₀, Category.assoc, hs₁U, SSet.ι₁_comp_assoc, h₁,
      IsIso.hom_inv_id_assoc]
  obtain ⟨G, hG₁, hG₂⟩ := exists_desc_sup K R s₁ r₁ fun d x hK hR => by
    obtain ⟨b, rfl⟩ := hR
    obtain ⟨a, rfl⟩ := exists_restrict_keep_eq α hω b hK
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hU d) a).trans (hr₁ d _ _).symm
  have htop : ∀ d (x : (partPoints ω σ).obj d), x ∈ (K ⊔ R).obj d := fun d x =>
    (mem_lowerPoints_or_forall_isKeptPart x).imp id (hrange d x)
  refine ⟨Subcomplex.lift (𝟙 _) (by rintro d x -; exact htop d x) ≫ G, ⟨?_, fun e he => ?_⟩,
    ?_, fun d x hx => ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    rcases htop d x with hK | ⟨b, rfl⟩
    · exact (congrArg ((moduleFamilyProj k).app d) (hG₁ d x hK)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hs₁ d) (⟨x, hK⟩ : (K : SSet.{u + 1}).obj d))
    · refine (congrArg ((moduleFamilyProj k).app d) ((hG₂ d _ ⟨b, rfl⟩).trans (hr₁ d b _))).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hr.1 d) b).trans ?_)
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (partPoints.keep_base ι α hω hβ σ) d) b).symm
  · rcases htop _ e with hK | ⟨b, rfl⟩
    · exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (hG₁ _ e hK)).mpr
        (hs₁E ⟨e, hK⟩ ((isCorrespondenceSection_zero ω β σ).2 e he))
    · exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
        ((hG₂ _ _ ⟨b, rfl⟩).trans (hr₁ _ b _))).mpr
          (hr.2 b ((keep_mem_levelEdges_iff ι α hω σ b).1 he))
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun b => ?_
    exact (hG₂ d _ ⟨b, rfl⟩).trans (hr₁ d b _)
  · have hK : x ∈ K.obj d := fun j hj => absurd hj (hx j)
    exact (hG₁ d x hK).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hs₁V d)
      (⟨⟨x, hK⟩, hx⟩ : (V : SSet.{u + 1}).obj d))

end LanglandsSpectral

end
