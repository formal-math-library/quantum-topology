import Canon.Lemmas.InfinityCat.LocallyCoCartesian
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartLevels

/-!
# Edges of a family on correspondences that are universal on triangles

A horn at the first vertex of a family on correspondences is a section on the points over the
parts with levels in one of its faces.  Such sections extend to all parts as soon as sections
extend from the spine of every chain, and, for the chains of two operators that occur, from the
parts over `{0, 1}` and `{0, 2}` to all when the part over `{0, 1}` is the given edge.  So an edge
with the latter property fills these horns.

## Main results

* `LanglandsSpectral.exists_horn_filler`: the filler of a horn.
* `LanglandsSpectral.isCoCartesianEdge_of_extends`: for triangles over all chains the edge is
  coCartesian.
* `LanglandsSpectral.fillsHornsOverEdge_of_extends`: for the degenerate chain over the edge it
  fills the horns over its image.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})

/-- Sections over every chain extend from its spine. -/
abbrev ExtendsFromSpines : Prop :=
  ∀ (m : ℕ) (τ : ComposableArrows O m), 0 < m →
    ExtendsFixing p (partPoints.base ω β τ) (levelEdges ω τ)
      (SSet.Subcomplex.isInitialBot.to E) ((partLevels ω τ).spine Finset.univ) ⊤

/-- Sections over a chain of two operators whose first is the edge `e` extend from the parts over
`{0, 1}` and `{0, 2}`, when they are those of `e` over `{0, 1}`. -/
abbrev ExtendsFromEdge (e : (correspondenceFamily ω β p) _⦋1⦌) (τ : ComposableArrows O 2) :
    Prop :=
  ∀ s, (⟨τ.whiskerLeft (SimplexCategory.δ 2).toOrderHom.monotone.functor, s⟩ :
      (correspondenceFamily ω β p).obj (op ⦋1⦌)) = e →
    ∀ d : ((partLevels ω τ).part {0, 1} : SSet.{w}) ⟶ E,
      (∀ (Δ : SimplexCategoryᵒᵖ) (a : _)
        (h : (partPoints.restrict ω τ (SimplexCategory.δ 2).toOrderHom).app Δ a ∈
          ((partLevels ω τ).part {0, 1}).obj Δ),
        d.app Δ ⟨_, h⟩ = s.1.app Δ a) →
      ExtendsFixing p (partPoints.base ω β τ) (levelEdges ω τ) d
        ((partLevels ω τ).part {0, 1} ⊔ (partLevels ω τ).part {0, 2}) ⊤

variable {ω β p} {n : ℕ}

/-- The image of a union is the union of the images. -/
theorem image_sup {X Y : SSet.{w}} (P Q : X.Subcomplex) (φ : X ⟶ Y) :
    (P ⊔ Q).image φ = P.image φ ⊔ Q.image φ :=
  Subfunctor.ext (funext fun _ => Set.image_union _ _ _)

/-- Restriction along an injective map of levels carries the spine of a chain to the spine of
its image. -/
theorem image_spine {m : ℕ} (σ : ComposableArrows O n) {θ : Fin (m + 1) →o Fin (n + 1)}
    (hθ : Function.Injective θ) :
    ((partLevels ω (σ.whiskerLeft θ.monotone.functor)).spine Finset.univ).image
      (partPoints.restrict ω σ θ) = (partLevels ω σ).spine (Finset.univ.image θ) := by
  have hs : StrictMono θ := θ.monotone.strictMono_of_injective hθ
  refine le_antisymm ((Subcomplex.image_le_iff _ _ _).2 ?_) ?_
  · refine LevelParts.spine_le _ fun a _ b _ hab h => (Subcomplex.image_le_iff _ _ _).1 ?_
    rw [image_partPoints_restrict ω σ hθ, Finset.image_insert, Finset.image_singleton]
    refine LevelParts.part_le_spine _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hs hab) ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, hs.lt_iff_lt]
    exact fun c => h c (Finset.mem_univ c)
  · refine LevelParts.spine_le _ fun x hx y hy hxy h => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    rw [← Finset.image_singleton, ← Finset.image_insert, ← image_partPoints_restrict ω σ hθ]
    exact fun Δ => Set.image_mono (LevelParts.part_le_spine _ (Finset.mem_univ a)
      (Finset.mem_univ b) (hs.lt_iff_lt.1 hxy)
      (fun c _ hc => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))
        ⟨hs hc.1, hs hc.2⟩) Δ)

/-- Sections extend from the spine of every set of levels. -/
theorem extendsFixing_spine_part (hspine : ExtendsFromSpines ω β p) (σ : ComposableArrows O n)
    (A : Finset (Fin (n + 1))) (hA : 2 ≤ A.card) :
    ExtendsFixing p (partPoints.base ω β σ) (levelEdges ω σ)
      (SSet.Subcomplex.isInitialBot.to E) ((partLevels ω σ).spine A)
      ((partLevels ω σ).part A) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := A.card) (by omega)
  let θ : Fin (m + 1) →o Fin (n + 1) := (A.orderEmbOfFin hm).toOrderHom
  have hθ : Function.Injective θ := (A.orderEmbOfFin hm).injective
  have hA' : Finset.univ.image θ = A := by
    simp [θ]
  rw [← hA', ← image_spine σ hθ, ← image_partPoints_restrict ω σ hθ, partLevels_univ]
  refine ExtendsFixing.of_restrict ω β σ hθ bot_le ?_
    (hspine m (σ.whiskerLeft θ.monotone.functor) (by omega))
  exact fun _ _ hx => False.elim hx

/-- The first edge, two later levels of a chain. -/
def edgeAndLevel (b : Fin (n + 3)) (hb : 1 < b) : Fin 3 →o Fin (n + 3) where
  toFun := ![0, 1, b]
  monotone' := Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i
    · exact Fin.zero_le _
    · exact hb.le

/-- The levels `0`, `1` and `b` are distinct. -/
theorem edgeAndLevel_injective {b : Fin (n + 3)} (hb : 1 < b) :
    Function.Injective (edgeAndLevel b hb) := by
  refine StrictMono.injective (Fin.strictMono_iff_lt_succ.2 fun i => ?_)
  fin_cases i
  · exact Fin.zero_lt_one
  · exact hb

/-- The parts over the faces of a horn at the first vertex. -/
theorem partsOver_horn_zero (σ : ComposableArrows O (n + 2)) :
    partsOver ω σ Λ[n + 2, 0] = (partLevels ω σ).part {0, 1} ⊔
      (Finset.univ.erase 0).sup fun i => (partLevels ω σ).part (Finset.univ.erase i) := by
  apply le_antisymm
  · rintro Δ z hz
    obtain ⟨m, θ, hθ, hzθ⟩ := hz
    rw [mem_horn_iff] at hθ
    obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem _).1 hθ
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at hi
    refine Or.inr (Finset.le_sup (f := fun i => (partLevels ω σ).part (Finset.univ.erase i))
      (Finset.mem_erase.2 ⟨hi.2, Finset.mem_univ i⟩) Δ ?_)
    rw [mem_partLevels]
    intro l hl
    obtain ⟨a, rfl⟩ := hzθ hl
    exact Finset.mem_erase.2 ⟨hi.1 a, Finset.mem_univ _⟩
  · have key : ∀ (i : Fin (n + 3)), i ≠ 0 → ∀ A : Finset (Fin (n + 3)), i ∉ A →
        (partLevels ω σ).part A ≤ partsOver ω σ Λ[n + 2, 0] := fun i hi A hA Δ z hz => by
      rw [mem_partLevels] at hz
      refine ⟨n + 1, (SimplexCategory.δ i).toOrderHom, (horn.face 0 i hi).2, fun l hl => ?_⟩
      exact Fin.range_succAbove i ▸ fun h : l = i => hA (h ▸ hz hl)
    refine sup_le (key 2 ?_ _ ?_) (Finset.sup_le fun i hi =>
      key i (Finset.ne_of_mem_erase hi) _ (Finset.notMem_erase _ _))
    · simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
    · simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]

variable [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
  (hspine : ExtendsFromSpines ω β p)

include hp hspine in
/-- **The filler of a horn** whose first edge extends along the triangles of its chain. -/
theorem exists_horn_filler {σ : ComposableArrows O (n + 2)}
    (f : (Λ[n + 2, 0] : SSet.{w}) ⟶ correspondenceFamily ω β p)
    (hf : f ≫ correspondenceFamily.proj ω β p = Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm σ)
    (htri : ∀ (b : Fin (n + 3)) (hb : 1 < b),
      ExtendsFromEdge ω β p (f.app _ (hornInitialEdge n))
        (σ.whiskerLeft (edgeAndLevel b hb).monotone.functor)) :
    ∃ x : Δ[n + 2] ⟶ correspondenceFamily ω β p, Λ[n + 2, 0].ι ≫ x = f ∧
      x ≫ correspondenceFamily.proj ω β p = SSet.yonedaEquiv.symm σ := by
  let L := partLevels ω σ
  obtain ⟨k, hkp, hkM, hk⟩ := exists_section_partsOver ω β p σ hf
  have h01 : L.part {0, 1} ≤ partsOver ω σ Λ[n + 2, 0] :=
    (partsOver_horn_zero σ).symm ▸ le_sup_left
  let d : (L.part {0, 1} : SSet.{w}) ⟶ E := Subcomplex.homOfLE h01 ≫ k
  have htri' : ∀ b, 1 < b → ExtendsFixing p (partPoints.base ω β σ) (levelEdges ω σ) d
      (L.part {0, 1} ⊔ L.part {0, b}) (L.part {0, 1, b}) := fun b hb => by
    let θ := edgeAndLevel b hb
    let ε : Fin 2 →o Fin 3 := (SimplexCategory.δ 2).toOrderHom
    have hθ : Function.Injective θ := edgeAndLevel_injective hb
    have himg : ∀ A : Finset (Fin 3), L.part (A.image θ) =
        ((partLevels ω (σ.whiskerLeft θ.monotone.functor)).part A).image
          (partPoints.restrict ω σ θ) := fun A => (image_partPoints_restrict ω σ hθ A).symm
    have e01 : ({0, 1} : Finset (Fin 3)).image θ = {0, 1} := by simp [θ, edgeAndLevel]
    have e02 : ({0, 2} : Finset (Fin 3)).image θ = {0, b} := by simp [θ, edgeAndLevel]
    have e012 : (Finset.univ : Finset (Fin 3)).image θ = {0, 1, b} := by
      rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
      simp [θ, edgeAndLevel]
    have hA : simplexOf (θ.comp ε) ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{w}).Subcomplex).obj
        (op ⦋1⦌) := by
      rw [show simplexOf (θ.comp ε) = (hornInitialEdge n).1 from
        stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl]
      exact (hornInitialEdge n).2
    obtain ⟨s, hs⟩ := exists_value ω β p σ hf (θ.comp ε) hA
    have hse : f.app _ (hornInitialEdge n) =
        ⟨(σ.whiskerLeft θ.monotone.functor).whiskerLeft ε.monotone.functor, s⟩ :=
      (congrArg (f.app _) (Subtype.ext
        (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))).trans hs
    let d' : ((partLevels ω (σ.whiskerLeft θ.monotone.functor)).part {0, 1} : SSet.{w}) ⟶ E :=
      Subcomplex.lift (Subcomplex.ι _ ≫ partPoints.restrict ω σ θ) (by
        rintro Δ _ ⟨x, rfl⟩
        exact e01 ▸ (himg _).ge Δ ⟨x.1, x.2, rfl⟩) ≫ d
    have h := htri b hb s hse.symm d' fun Δ a ha => by
      refine Eq.trans ?_ (hk 1 (θ.comp ε) (hθ.comp Fin.succAbove_right_injective) hA s hs Δ a)
      refine congrArg (fun z => k.app Δ z) (Subtype.ext ?_)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (partPoints.restrict_comp ω σ ε θ) Δ) a).symm
    have h' := h.of_restrict ω β σ hθ (d := d)
      (by rw [image_sup, ← himg, e01]; exact le_sup_left)
      (fun Δ x hx => ⟨e01 ▸ (himg _).ge Δ ⟨x, hx, rfl⟩, rfl⟩)
    rwa [image_sup, ← himg, ← himg, ← partLevels_univ, ← himg, e01, e02, e012] at h'
  have hall : ExtendsFixing p (partPoints.base ω β σ) (levelEdges ω σ) d
      (partsOver ω σ Λ[n + 2, 0]) ⊤ := by
    rw [partsOver_horn_zero, ← partLevels_univ ω σ]
    exact L.extendsFixing_faces hp (extendsFixing_spine_part hspine σ) htri' Finset.univ
      (Finset.mem_univ _) (Finset.mem_univ _) ⟨Fin.last _, Finset.mem_univ _, by simp [Fin.lt_def]⟩
      _ subset_rfl (by simp)
  obtain ⟨F, hF, hFp, hFM⟩ := hall.exists_extension_of_isFixedOn k hkp hkM fun _ _ _ => rfl
  refine ⟨SSet.yonedaEquiv.symm
    (⟨σ, F, hFp, hFM⟩ : (correspondenceFamily ω β p).obj (op ⦋_⦌)),
    horn_ι_comp_eq ω β p hf hk ⟨F, hFp, hFM⟩ hF, SSet.yonedaEquiv.injective ?_⟩
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  refine (congrArg ((correspondenceFamily.proj ω β p).app _)
    (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
  exact ((SSet.yonedaEquiv (X := nerve O) (n := ⦋n + 2⦌)).apply_symm_apply σ).symm

include hp hspine in
/-- **An edge universal on all triangles is coCartesian.** -/
theorem isCoCartesianEdge_of_extends {e : (correspondenceFamily ω β p) _⦋1⦌}
    (htri : ∀ τ, ExtendsFromEdge ω β p e τ) :
    IsCoCartesianEdge (correspondenceFamily.proj ω β p) e := by
  intro n f τ hf he
  obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  exact exists_horn_filler hp hspine f hf fun _ _ => he ▸ htri _

include hp hspine in
/-- **An edge universal on the triangle that is constant at its end fills the horns over its
image.** -/
theorem fillsHornsOverEdge_of_extends {e : (correspondenceFamily ω β p) _⦋1⦌}
    (htri : ExtendsFromEdge ω β p e
      (e.1.whiskerLeft (SimplexCategory.σ 1).toOrderHom.monotone.functor)) :
    FillsHornsOverEdge (correspondenceFamily.proj ω β p) e := by
  intro n f hf he
  have hbase : stdSimplex.map (collapseFirst n) ≫
      SSet.yonedaEquiv.symm ((correspondenceFamily.proj ω β p).app _ e) =
        (SSet.yonedaEquiv (X := nerve O) (n := ⦋n + 2⦌)).symm
          (e.1.whiskerLeft (collapseFirst n).toOrderHom.monotone.functor) :=
    (SSet.yonedaEquiv_symm_naturality_left _ _).trans rfl
  obtain ⟨x, hx, hxp⟩ := exists_horn_filler hp hspine (σ := e.1.whiskerLeft _) f
    (hf.trans (congrArg (_ ≫ ·) hbase)) fun b hb => by
      have h : (collapseFirst n).toOrderHom.comp (edgeAndLevel b hb) =
          (SimplexCategory.σ 1).toOrderHom :=
        OrderHom.ext _ _ (funext fun i => by
          have hb0 : b ≠ 0 := Fin.ne_zero_of_lt hb
          fin_cases i
          · rfl
          · rfl
          · exact if_neg hb0)
      rw [he]
      change ExtendsFromEdge ω β p e
        (e.1.whiskerLeft ((collapseFirst n).toOrderHom.comp (edgeAndLevel b hb)).monotone.functor)
      rw [h]
      exact htri
  exact ⟨x, hx, hxp.trans hbase.symm⟩

end LanglandsSpectral
