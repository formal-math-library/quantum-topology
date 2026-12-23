import Canon.Lemmas.InfinityCat.FinalOverCalculus
import Canon.Lemmas.InfinityCat.MarkedDescent.Equivalence
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.GlueUnion
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SquareFibrations
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FinalUnique

/-!
# Pointwise final objects over the simplices of the base

An object of the comma category over `σ : L ⟶ K` is pointwise final when it restricts to a
strongly final object at every point of `L`.  Such objects are final over restriction to the
boundary of a simplex, and if final objects at the start of an edge propagate to its end they
extend from the boundary to the simplex: this is the induction over the simplices of `K` behind
pointwise right Kan extensions (Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main definitions and results

* `InfinityCat.LocalComma.IsPointwiseFinal`.
* `InfinityCat.LocalComma.isFinalOver_map_boundary`.
* `InfinityCat.LocalComma.exists_map_boundary_eq`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

namespace MarkedPair

variable {X S C K : SSet.{u}} {q : X ⟶ S}

/-- Restriction along a monomorphism is an inner fibration. -/
theorem innerFibration_restriction [InnerFibration q] {u : C ⟶ S} {v : K ⟶ S} (r : C ⟶ K) [Mono r]
    (hu : r ≫ v = u) : InnerFibration (restriction q r hu) := by
  subst hu
  exact innerFibration_restrict (whiskerRight_fst_assoc _ _ _) (restriction_family r rfl)

/-- Restriction along a monomorphism is an isofibration. -/
theorem isIsofibration_restriction [Quasicategory S] (hq : IsCoCartesianFibration q) {u : C ⟶ S}
    {v : K ⟶ S} (r : C ⟶ K) [Mono r] (hu : r ≫ v = u) : IsIsofibration (restriction q r hu) := by
  subst hu
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  exact isIsofibration_restrict hq (whiskerRight_fst_assoc _ _ _) (restriction_family r rfl)

end MarkedPair

open MarkedPair

namespace LocalComma

variable {X S K Z L L' : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K}
  {d : (sectionsOver q (z ≫ v)) _⦋0⦌}

/-- An object over `σ` is pointwise final if it is strongly final at every point of `L`. -/
def IsPointwiseFinal {σ : L ⟶ K} (w : (comma q v z d σ) _⦋0⦌) : Prop :=
  ∀ (x : L _⦋0⦌) (σx : Δ[0] ⟶ K) (h : (SSet.yonedaEquiv.symm x) ≫ σ = σx),
    IsStronglyFinal ((map q v z d (SSet.yonedaEquiv.symm x) h).app _ w)

/-- Pointwise finality passes to restrictions. -/
theorem IsPointwiseFinal.map {σ : L ⟶ K} {w : (comma q v z d σ) _⦋0⦌} (hw : IsPointwiseFinal w)
    (k : L' ⟶ L) {σ' : L' ⟶ K} (hk : k ≫ σ = σ') :
    IsPointwiseFinal ((map q v z d k hk).app _ w) := by
  intro x σx h
  have hx : (SSet.yonedaEquiv.symm (k.app _ x)) ≫ σ = σx := by
    rw [← h, ← hk, ← SSet.yonedaEquiv_symm_comp x k, Category.assoc]
  have e := map_comp (q := q) (v := v) (z := z) (d := d) (SSet.yonedaEquiv.symm x) k h hk hx
    (SSet.yonedaEquiv_symm_comp _ _)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e _) w) ▸ hw _ _ hx

/-- Pointwise finality can be tested on the image of a map that reaches all points. -/
theorem IsPointwiseFinal.of_map {σ : L ⟶ K} {w : (comma q v z d σ) _⦋0⦌} (k : L' ⟶ L)
    {σ' : L' ⟶ K} (hk : k ≫ σ = σ') (hw : IsPointwiseFinal ((LocalComma.map q v z d k hk).app _ w))
    (hsurj : ∀ x : L _⦋0⦌, ∃ x', k.app _ x' = x) : IsPointwiseFinal w := by
  intro x σx h
  obtain ⟨x', rfl⟩ := hsurj x
  have hx : (SSet.yonedaEquiv.symm x') ≫ σ' = σx := by
    rw [← h, ← hk, ← SSet.yonedaEquiv_symm_comp x' k, Category.assoc]
  have e := map_comp (q := q) (v := v) (z := z) (d := d) (SSet.yonedaEquiv.symm x') k hx hk h
    (SSet.yonedaEquiv_symm_comp _ _)
  rw [← e]
  exact hw _ _ hx

/-- Restriction along a monomorphism is an inner fibration. -/
theorem innerFibration_map (hq : InnerFibration q) (k : L' ⟶ L) [Mono k] {σ : L ⟶ K}
    {σ' : L' ⟶ K} (hk : k ≫ σ = σ') : InnerFibration (LocalComma.map q v z d k hk) := by
  have := hq
  have := mono_arrowTriplesMap k hk (𝟙 K)
  have := mono_arrowTriplesMap k hk z
  have : InnerFibration (sliceMap q v k hk) := innerFibration_restriction _ _
  have : InnerFibration (tripleMap q v z k hk) := innerFibration_restriction _ _
  exact overObjects.innerFibration_mapSquare

/-- The face opposite to the first vertex, in the boundary. -/
abbrev lastFace (m : ℕ) : (Δ[m] : SSet.{u}) ⟶ (∂Δ[m + 1] : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.δ (0 : Fin (m + 2))) (by
    rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
    refine (mem_boundary_iff_notMem_range _).2 ⟨0, ?_⟩
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero (x i) hi)

/-- The left horn in the boundary. -/
abbrev hornPart (m : ℕ) :
    ((Λ[m + 1, 0] : (Δ[m + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ (∂Δ[m + 1] : SSet.{u}) :=
  Subcomplex.homOfLE (fun ⟨⟨_⟩⟩ x hx => (mem_boundary_iff_notMem_range x).2
    (let ⟨j, _, hj⟩ := (mem_horn_iff_notMem_range x 0).1 hx; ⟨j, hj⟩))

/-- The horn in the boundary is the horn in the simplex. -/
theorem hornPart_ι (m : ℕ) : hornPart.{u} m ≫ ∂Δ[m + 1].ι =
    (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι :=
  rfl

/-- The face opposite to the first vertex of the boundary of the last face lies in the horn. -/
theorem lastFace_mem_horn {m k : ℕ} (x : (Δ[m] : SSet.{u}) _⦋k⦌) :
    (stdSimplex.δ (0 : Fin (m + 2))).app _ x ∈
        (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj _ ↔
      x ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj _ := by
  rw [mem_horn_iff_notMem_range, mem_boundary_iff_notMem_range]
  constructor
  · rintro ⟨j, hj, hjr⟩
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
    exact ⟨j', fun ⟨i, hi⟩ => hjr ⟨i, congrArg Fin.succ hi⟩⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.succ, Fin.succ_ne_zero j, fun ⟨i, hi⟩ => hj ⟨i, Fin.succ_injective _ hi⟩⟩

/-- The boundary of the last face, in the horn. -/
abbrev faceBoundary (m : ℕ) :
    (∂Δ[m] : SSet.{u}) ⟶ ((Λ[m + 1, 0] : (Δ[m + 1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  Subcomplex.lift (∂Δ[m].ι ≫ stdSimplex.δ (0 : Fin (m + 2))) (by
    rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
    exact (lastFace_mem_horn x.1).2 x.2)

/-- The boundary of the last face in the boundary, along the horn and along the face. -/
theorem faceBoundary_hornPart (m : ℕ) :
    faceBoundary.{u} m ≫ hornPart m = ∂Δ[m].ι ≫ lastFace m := by
  rw [← cancel_mono ∂Δ[m + 1].ι, Category.assoc, Category.assoc, hornPart_ι, Subcomplex.lift_ι,
    Subcomplex.lift_ι]

/-- The boundary is covered by the horn and the last face. -/
theorem boundary_cover {m k : ℕ} (x : (∂Δ[m + 1] : SSet.{u}) _⦋k⦌) :
    (∃ x₁, (hornPart m).app _ x₁ = x) ∨ ∃ x₂, (lastFace m).app _ x₂ = x := by
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x.1).1 x.2
  by_cases hj0 : j = 0
  · subst hj0
    refine Or.inr ⟨(SSet.stdSimplex.map (SimplexCategory.σ 0)).app _ x.1, Subtype.ext ?_⟩
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change Fin.succ ((0 : Fin (m + 1)).predAbove (x.1 i)) = x.1 i
    obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 fun h : x.1 i = 0 => hj ⟨i, h⟩
    rw [← hl]
    exact congrArg Fin.succ (Fin.predAbove_zero_succ)
  · exact Or.inl ⟨⟨x.1, (mem_horn_iff_notMem_range x.1 0).2 ⟨j, hj0, hj⟩⟩, rfl⟩

instance mono_hornPart (m : ℕ) : Mono (hornPart.{u} m) :=
  mono_of_mono_fac (hornPart_ι m)

instance mono_lastFace (m : ℕ) : Mono (lastFace.{u} m) :=
  mono_of_mono_fac (Subcomplex.lift_ι _ _)

section Step

variable {m : ℕ} {τ : Δ[m] ⟶ K}
  {σb : (∂Δ[m + 1] : SSet.{u}) ⟶ K}

/-- Pointwise final objects on a boundary are final over restriction to the horn when those on
the last face are final over restriction to its boundary. -/
theorem isFinalOver_map_hornPart (hτ : lastFace m ≫ σb = τ)
    (hface : ∀ z' : (comma q v z d τ) _⦋0⦌, IsPointwiseFinal z' →
      IsFinalOver (LocalComma.map q v z d ∂Δ[m].ι (σ' := ∂Δ[m].ι ≫ τ) rfl) z')
    {w : (comma q v z d σb) _⦋0⦌} (hw : IsPointwiseFinal w) :
    IsFinalOver (LocalComma.map q v z d (hornPart m) (σ' := hornPart m ≫ σb) rfl) w := by
  intro n s t hst hlast
  have hj : faceBoundary m ≫ hornPart m ≫ σb = ∂Δ[m].ι ≫ τ := by
    rw [← hτ, ← Category.assoc, faceBoundary_hornPart, Category.assoc]
  have hcomp : LocalComma.map q v z d (lastFace m) hτ ≫
        LocalComma.map q v z d ∂Δ[m].ι (σ' := ∂Δ[m].ι ≫ τ) rfl =
      LocalComma.map q v z d (hornPart m) rfl ≫ LocalComma.map q v z d (faceBoundary m) hj := by
    have hk : (faceBoundary m ≫ hornPart m) ≫ σb = ∂Δ[m].ι ≫ τ := by rw [Category.assoc, hj]
    exact (map_comp _ _ _ _ hk (faceBoundary_hornPart m).symm).trans
      (map_comp _ _ _ _ hk rfl).symm
  obtain ⟨l, hl, hlt⟩ := hface _ (hw.map (lastFace m) hτ) n
    (s ≫ LocalComma.map q v z d (lastFace m) hτ) (t ≫ LocalComma.map q v z d (faceBoundary m) hj)
    (by rw [Category.assoc, hcomp, reassoc_of% hst])
    (by rw [NatTrans.comp_app_apply, hlast])
  obtain ⟨G, hG₁, hG₂⟩ := exists_glue_union (k₁ := hornPart m) (k₂ := lastFace m) (hk₁ := rfl)
    (hk₂ := hτ) (fun _ => boundary_cover) t l fun k x₁ x₂ hx σx h₁ h₂ => by
      have hval : x₁.1 = (stdSimplex.δ (0 : Fin (m + 2))).app _ x₂ := congrArg Subtype.val hx
      let x₀ : (∂Δ[m] : SSet.{u}) _⦋k⦌ := ⟨x₂, (lastFace_mem_horn x₂).1 (hval ▸ x₁.2)⟩
      have e₁ : (SSet.yonedaEquiv.symm x₀) ≫ faceBoundary m = (SSet.yonedaEquiv.symm x₁) := by
        rw [SSet.yonedaEquiv_symm_comp]
        exact congrArg _ (Subtype.ext hval.symm)
      have e₂ : (SSet.yonedaEquiv.symm x₀) ≫ ∂Δ[m].ι = (SSet.yonedaEquiv.symm x₂) :=
        SSet.yonedaEquiv_symm_comp _ _
      have h₀ : (SSet.yonedaEquiv.symm x₀) ≫ ∂Δ[m].ι ≫ τ = σx := by rw [← Category.assoc, e₂, h₂]
      rw [← map_comp (SSet.yonedaEquiv.symm x₀) (faceBoundary m) h₀ hj h₁ e₁,
        ← map_comp (SSet.yonedaEquiv.symm x₀) ∂Δ[m].ι h₀ rfl h₂ e₂, ← Category.assoc, ←
          Category.assoc, hlt]
  refine ⟨G, hom_ext_union (k₁ := hornPart m) (k₂ := lastFace m) (hk₁ := rfl) (hk₂ := hτ)
    (fun _ => boundary_cover) ?_ ?_, hG₁⟩
  · rw [Category.assoc, hG₁, hst]
  · rw [Category.assoc, hG₂, hl]

end Step

/-- The boundary of a point has no simplices. -/
theorem false_of_mem_boundary_zero {k : SimplexCategoryᵒᵖ}
    (x : (∂Δ[0] : SSet.{u}).obj k) : False := by
  obtain ⟨x, hx⟩ := x
  simp [boundary_zero] at hx

/-- Objects over the empty boundary of a point have only one map from anywhere. -/
theorem hom_ext_boundary_zero {A : SSet.{u}} {σ : (∂Δ[0] : SSet.{u}) ⟶ K}
    (F F' : A ⟶ comma q v z d σ) : F = F' := by
  exact hom_ext_simplices fun n x => (false_of_mem_boundary_zero x).elim

variable [Quasicategory S] [Quasicategory K]

/-- **Pointwise final objects are final over restriction to the boundary.** -/
theorem isFinalOver_map_boundary (hq : IsCoCartesianFibration q) :
    ∀ {m : ℕ} {σ : Δ[m] ⟶ K} {w : (comma q v z d σ) _⦋0⦌}, IsPointwiseFinal w →
      IsFinalOver (LocalComma.map q v z d ∂Δ[m].ι (σ' := ∂Δ[m].ι ≫ σ) rfl) w := by
  intro m
  induction m with
  | zero =>
    intro σ w hw n s t _ hlast
    let x : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
    have hx : (SSet.yonedaEquiv.symm x) = 𝟙 (Δ[0] : SSet.{u}) := Equiv.symm_apply_apply _ _
    have hs : IsStronglyFinal w := by
      have := hw x σ (by rw [hx, Category.id_comp])
      rwa [map_eq_id _ _ hx] at this
    obtain ⟨l, hl⟩ := hs n s hlast
    exact ⟨l, hl, hom_ext_boundary_zero _ _⟩
  | succ m ih =>
    intro σ w hw
    have := hq.1
    have := quasicategory_comma (v := v) (z := z) (d := d) hq.1 (∂Δ[m + 1].ι ≫ σ)
    have := innerFibration_map (v := v) (z := z) (d := d) hq.1 ∂Δ[m + 1].ι
      (σ' := ∂Δ[m + 1].ι ≫ σ) rfl
    refine IsFinalOver.of_comp (ρ := LocalComma.map q v z d (hornPart m)
      (σ' := hornPart m ≫ ∂Δ[m + 1].ι ≫ σ) rfl) ?_
      (isFinalOver_map_hornPart rfl (fun _ => ih) (hw.map _ rfl))
    rw [map_comp (hornPart m) ∂Δ[m + 1].ι rfl rfl
      (k'' := (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι)
      (by rw [← Category.assoc, hornPart_ι]) (hornPart_ι m)]
    exact isFinalOver_of_hasLiftingProperty (fun n =>
      trivialFibrations_map_horn hq (0 : Fin (m + 2)) (Fin.last_pos) _ _
        (MorphismProperty.monomorphisms.infer_property _)) w

/-- A pointwise final object over a positive-dimensional boundary extends to the simplex, if
final objects at the start of an edge propagate to its end. -/
theorem exists_map_boundary_eq (hq : IsCoCartesianFibration q)
    (hedge : ∀ (σ : Δ[1] ⟶ K) (w : (comma q v z d σ) _⦋0⦌),
      IsStronglyFinal ((LocalComma.map q v z d
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])
        (σ' := SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ σ) rfl).app _ w) →
      IsPointwiseFinal w)
    {m : ℕ} {σ : Δ[m + 1] ⟶ K} (w' : (comma q v z d (∂Δ[m + 1].ι ≫ σ)) _⦋0⦌)
    (hw' : IsPointwiseFinal w') :
    ∃ w : (comma q v z d σ) _⦋0⦌,
      (LocalComma.map q v z d ∂Δ[m + 1].ι (σ' := ∂Δ[m + 1].ι ≫ σ) rfl).app _ w = w' := by
  have := hq.1
  let Q := LocalComma.map q v z d ∂Δ[m + 1].ι (σ' := ∂Δ[m + 1].ι ≫ σ) rfl
  let R := LocalComma.map q v z d (hornPart m) (σ' := hornPart m ≫ ∂Δ[m + 1].ι ≫ σ) rfl
  have hQR : Q ≫ R = LocalComma.map q v z d (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι
      (σ' := hornPart m ≫ ∂Δ[m + 1].ι ≫ σ) (by rw [← Category.assoc, hornPart_ι]) :=
    map_comp _ _ _ _ _ (hornPart_ι m)
  have : HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (Q ≫ R) := by
    rw [hQR]
    exact trivialFibrations_map_horn hq (0 : Fin (m + 2)) (Fin.last_pos) _ _
      (MorphismProperty.monomorphisms.infer_property _)
  -- a lift of the restriction to the horn
  let em : (∂Δ[0] : SSet.{u}) ⟶ comma q v z d σ :=
    { app := fun k => TypeCat.ofHom fun x => (false_of_mem_boundary_zero x).elim
      naturality := fun k k' f =>
        ConcreteCategory.hom_ext _ _ fun x => (false_of_mem_boundary_zero x).elim }
  have sq : CommSq em (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (Q ≫ R)
      (SSet.yonedaEquiv.symm w' ≫ R) := ⟨SSet.hom_ext fun k =>
        ConcreteCategory.hom_ext _ _ fun x => (false_of_mem_boundary_zero x).elim⟩
  let w₀ : (comma q v z d σ) _⦋0⦌ := SSet.yonedaEquiv sq.lift
  have hw₀R : R.app _ (Q.app _ w₀) = R.app _ w' := by
    have := congrArg SSet.yonedaEquiv sq.fac_right
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      NatTrans.comp_app_apply] at this
  -- it is pointwise final
  have hw₀ : IsPointwiseFinal w₀ := by
    obtain _ | m := m
    · refine hedge σ w₀ ?_
      let y : ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ :=
        ⟨stdSimplex.obj₀Equiv.symm 0, (mem_horn_iff_notMem_range _ 0).2
          ⟨1, by decide, fun ⟨i, hi⟩ => absurd hi (show (0 : Fin 2) ≠ 1 by decide)⟩⟩
      have hy : (SSet.yonedaEquiv.symm ((hornPart 0).app _ y)) ≫ ∂Δ[1].ι =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
        rfl
      have h' : (SSet.yonedaEquiv.symm ((hornPart 0).app _ y)) ≫ ∂Δ[1].ι ≫ σ =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ σ := by
        rw [← Category.assoc, hy]
      have h'' : (SSet.yonedaEquiv.symm y) ≫ hornPart 0 ≫ ∂Δ[1].ι ≫ σ =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ σ := by
        rw [← Category.assoc, SSet.yonedaEquiv_symm_comp, h']
      have e := map_comp (q := q) (v := v) (z := z) (d := d) (SSet.yonedaEquiv.symm y) (hornPart 0)
        h'' rfl
        (σ := ∂Δ[1].ι ≫ σ) h' (SSet.yonedaEquiv_symm_comp _ _)
      have e' := map_comp (q := q) (v := v) (z := z) (d := d)
        (SSet.yonedaEquiv.symm ((hornPart 0).app _ y)) ∂Δ[1].ι h'
        rfl (σ := σ) (rfl : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ σ = _) hy
      rw [← e', NatTrans.comp_app_apply, ← e, NatTrans.comp_app_apply]
      erw [hw₀R]
      rw [← NatTrans.comp_app_apply, e]
      exact hw' _ _ h'
    · have hsurj : ∀ x : (Δ[m + 2] : SSet.{u}) _⦋0⦌, ∃ x',
          ((Λ[m + 2, 0] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι).app _ x' = x := fun x =>
        ⟨⟨x, by rw [horn_obj_zero]; exact Set.mem_univ _⟩, rfl⟩
      refine IsPointwiseFinal.of_map (σ' := hornPart (m + 1) ≫ ∂Δ[m + 2].ι ≫ σ) _
        (by rw [← Category.assoc, hornPart_ι]) ?_ hsurj
      rw [← hQR, NatTrans.comp_app_apply]
      erw [hw₀R]
      exact hw'.map _ rfl
  -- the restriction is connected to the given object by an invertible edge
  have hfin₀ := isFinalOver_map_hornPart (σb := ∂Δ[m + 1].ι ≫ σ) rfl
    (fun _ => isFinalOver_map_boundary hq) (hw₀.map ∂Δ[m + 1].ι rfl)
  have hfin₁ := isFinalOver_map_hornPart (σb := ∂Δ[m + 1].ι ≫ σ) rfl
    (fun _ => isFinalOver_map_boundary hq) hw'
  obtain ⟨g, hg⟩ := IsFinalOver.exists_edge_over (π := R) hfin₁ hw₀R
  have := quasicategory_comma (v := v) (z := z) (d := d) hq.1 (∂Δ[m + 1].ι ≫ σ)
  obtain ⟨I⟩ := (IsFinalOver.isInvertibleEdge (π := R) hfin₀ hfin₁ g
    (by rw [hg]; exact congrArg _ hw₀R.symm)).nonempty_invStruct
  -- lift it
  let b := overObjects.base (localRestrict q v z (∂Δ[m + 1].ι ≫ σ))
    (localValue q v z d (∂Δ[m + 1].ι ≫ σ))
  let c := overObjects.base (localRestrict q v z σ) (localValue q v z d σ)
  have := mono_arrowTriplesMap ∂Δ[m + 1].ι (rfl : ∂Δ[m + 1].ι ≫ σ = _) (𝟙 K)
  have := mono_arrowTriplesMap ∂Δ[m + 1].ι (rfl : ∂Δ[m + 1].ι ≫ σ = _) z
  have hbase : (sliceMap q v ∂Δ[m + 1].ι (rfl : ∂Δ[m + 1].ι ≫ σ = _)).app _ (c.app _ w₀) =
      b.app _ (Q.app _ w₀) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (overObjects.comp_mapSquare_base (𝟙 _)) _) w₀).symm
  obtain ⟨-, -, -, hlift⟩ := isIsofibration_restriction hq
    (arrowTriplesMap ∂Δ[m + 1].ι (rfl : ∂Δ[m + 1].ι ≫ σ = _) (𝟙 K))
    (v := tripleEnd σ (𝟙 K) ≫ v) (by rw [← Category.assoc, arrowTriplesMap_end])
  obtain ⟨x, e, ⟨Ie⟩, he⟩ := hlift (c.app _ w₀) _
    (Edge.mk (b.app _ g.edge) (by rw [hbase]; exact (g.map b).src_eq) rfl)
    ⟨(I.map b).ofEq rfl⟩
  have := innerFibration_restriction (q := q)
    (arrowTriplesMap ∂Δ[m + 1].ι (rfl : ∂Δ[m + 1].ι ≫ σ = _) z)
    (v := tripleEnd σ z ≫ z ≫ v) (by rw [← Category.assoc, arrowTriplesMap_end])
  have := quasicategory_sectionsOver hq.1 (tripleEnd (∂Δ[m + 1].ι ≫ σ) z ≫ z ≫ v)
  obtain ⟨w, hw⟩ := overObjects.exists_vertex_lift (SSet.yonedaEquiv.symm w₀)
    (e' := SSet.yonedaEquiv.symm g.edge) (by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_const]
      exact (yonedaEquiv_symm_app_zero g.edge).trans g.src_eq)
    (SSet.yonedaEquiv.symm e.edge) (by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_const]
      exact (yonedaEquiv_symm_app_zero e.edge).trans e.src_eq)
    (by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact he)
    ⟨(Ie.map _).ofEq (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)⟩
  refine ⟨SSet.yonedaEquiv w, ?_⟩
  refine ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hw)).trans ?_
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact (yonedaEquiv_symm_app_one g.edge).trans g.tgt_eq

end LocalComma

end InfinityCat
