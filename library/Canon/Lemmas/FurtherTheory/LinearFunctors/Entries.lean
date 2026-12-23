import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.FreeLinear.FillSquare
import Canon.Lemmas.InfinityCat.FreeLinear.LeftTensoredEdges
import Canon.Lemmas.InfinityCat.LinearTransform.Spans
import Canon.Lemmas.InfinityCat.SectionKan.Chart
import Canon.Lemmas.InfinityCat.BarContraction.Decalage
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored

/-!
# Families of a tensored infinity-category as scalars and an entry

Let `M` be tensored over the monoidal infinity-category `A`.  A family of `M` over `[n + 1]`, that
is a tuple `(a₀, …, aₙ, m)`, amounts to the scalars `(a₀, …, aₙ)` and its last entry `m`, uniformly
in `n`.  So there are tensors of any family of scalars with the objects of `M`.

## Main results

* `FurtherTheory.UnitValue.Entries`: the families as pairs of scalars and an entry.
* `FurtherTheory.UnitValue.nonempty_entries`
* `FurtherTheory.UnitValue.Entries.exists_vertical`: tensors with equivalent entries.
* `FurtherTheory.UnitValue.Entries.exists_tensors`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SectionKan
open InfinityCat.HomInitial (endMap)
open MonoidalClosed (uncurry curry)

namespace FurtherTheory.UnitValue

variable {A M K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- Two homotopies with coCartesian components over the same homotopy have ends that are
equivalent over the base when their starts are. -/
theorem exists_vertical_end [InnerFibration r] [Quasicategory A] (l l' : Δ[1] ⊗ K ⟶ M)
    (hl : l' ≫ r = l ≫ r) (θ : K ⊗ Δ[1] ⟶ M) (θ₀ : ι₀ ≫ θ = endMap 0 K ≫ l)
    (θ₁ : ι₁ ≫ θ = endMap 0 K ≫ l') (hθ : θ ≫ r = fst _ _ ≫ endMap 0 K ≫ l ≫ r)
    (hθi : IsInvertibleTransformation θ)
    (hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge r (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l)))
    (hc' : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge r (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l'))) :
    ∃ η : K ⊗ Δ[1] ⟶ M, ι₀ ≫ η = endMap 1 K ≫ l ∧ ι₁ ≫ η = endMap 1 K ≫ l' ∧
      η ≫ r = fst _ _ ≫ endMap 1 K ≫ l ≫ r ∧ IsInvertibleTransformation η := by
  have : Quasicategory M := quasicategory_of_innerFibration r
  have hbot : ∀ {X Y Z : SSet.{u}} (a b : X ⊗ (Y ⊗ ((⊥ : K.Subcomplex) : SSet.{u})) ⟶ Z),
      a = b := fun a b => by
    ext d ⟨x, y, z⟩
    exact z.2.elim
  have hbot' : ∀ {X Z : SSet.{u}} (a b : X ⊗ ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ Z),
      a = b := fun a b => by
    ext d ⟨x, z⟩
    exact z.2.elim
  let w : Δ[1] ⊗ K ⟶ M := (β_ Δ[1] K).hom ≫ θ
  have hw : ∀ i : Fin 2, endMap i K ≫ w = endMap 0 K ≫ ![l, l'] i := fun i => by
    fin_cases i
    · exact (by ext d k; rfl : endMap 0 K ≫ w = ι₀ ≫ θ).trans θ₀
    · exact (by ext d k; rfl : endMap 1 K ≫ w = ι₁ ≫ θ).trans θ₁
  let v : Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ A := Δ[1] ◁ snd _ _ ≫ l ≫ r
  have hv : ∀ i : Fin 2, ![l, l'] i ≫ r = Δ[1] ◁ endMap i K ≫ v := fun i => by
    have e : Δ[1] ◁ endMap i K ≫ v = l ≫ r := by
      simp only [v, endMap]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, lift_snd, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    rw [e]
    fin_cases i
    exacts [rfl, hl]
  obtain ⟨L, hL, hL₀, hLi, -⟩ := exists_fill_square (r := r) (⊥ : K.Subcomplex) v w ![l, l']
    (Δ[1] ◁ (Δ[1] ◁ (⊥ : K.Subcomplex).ι) ≫ Δ[1] ◁ w ≫ snd _ _)
    (by
      change (β_ Δ[1] K).hom ≫ θ ≫ r = _
      rw [hθ]
      ext d x
      rfl)
    hv (fun i => (hw i).symm) (hbot _ _) (hbot' _ _) (fun i => hbot' _ _) hc
  have hη : ∀ k : K _⦋0⦌, IsCoCartesianEdge r
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ endMap 1 _ ≫ L)) := fun k =>
    isCoCartesianEdge_fourth_side inferInstance L k
      (by
        rw [hL₀]
        refine (congrArg (IsCoCartesianEdge r) (congrArg SSet.yonedaEquiv ?_)).mpr
          (isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _)
            ((isInvertibleEdge_iff_edge _).1 (hθi k)))
        ext d x
        rfl)
      fun i => by
        rw [hLi]
        fin_cases i
        exacts [hc k, hc' k]
  refine ⟨(β_ K Δ[1]).hom ≫ endMap 1 _ ≫ L, ?_, ?_, ?_, fun k => ?_⟩
  · exact (by ext d k; rfl : _ = endMap 1 K ≫ Δ[1] ◁ endMap 0 K ≫ L).trans
      (congrArg (endMap 1 K ≫ ·) (hLi 0))
  · exact (by ext d k; rfl : _ = endMap 1 K ≫ Δ[1] ◁ endMap 1 K ≫ L).trans
      (congrArg (endMap 1 K ≫ ·) (hLi 1))
  · rw [Category.assoc, Category.assoc, hL]
    ext d x
    rfl
  · obtain ⟨I⟩ := (hη k).invStruct_of_degenerate (s := (endMap 1 K ≫ l ≫ r).app _ k) (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hL]
      have e : endMap 1 (Δ[1] ⊗ K) ≫ v = snd _ _ ≫ endMap 1 K ≫ l ≫ r := by
        ext d x
        rfl
      rw [e, lift_snd_assoc, const_comp]
      exact SSet.yonedaEquiv_const_one _)
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv ?_)
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
    ext d x
    rfl

/-- The Segal condition at an edge given by a last vertex. -/
theorem exists_segal (hM : IsLeftTensored p r) {a : (NDelta.{u} 1) _⦋0⦌}
    (f : Edge a (NDelta.pt fun _ => ⦋0⦌)) (n : ℕ) (hf : f.edge = (NDelta.lastVertexEdge n).edge) :
    ∃ F : (fibre (r ≫ p) a : SSet.{u}) ⟶ tensoredUnderlying p r,
      IsAssociatedFunctor (r ≫ p) f F ∧
        InfinityCat.IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl a) F) := by
  obtain rfl : a = NDelta.pt fun _ => ⦋n⦌ :=
    f.src_eq.symm.trans ((congrArg ((NDelta.{u} 1).δ 1) hf).trans (Edge.src_eq _))
  obtain rfl := Edge.ext hf
  exact hM.segal n

variable (p r) in
/-- The families of `M` over `[n + 1]`, regarded over `[n]`. -/
noncomputable abbrev shift : SSet.{u} :=
  pullback (r ≫ p) NDelta.addMarked.{u}

variable (p r) in
/-- The families of `M` over `[n + 1]` as the pairs of their scalars and their last entry. -/
structure Entries where
  /-- The scalars of a family. -/
  scalars : shift p r ⟶ pullback p NDelta.addMarked.{u}
  scalars_fst : scalars ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r
  scalars_snd : scalars ≫ pullback.snd _ _ = pullback.snd _ _
  isIsofibration : InfinityCat.IsIsofibration scalars
  /-- The last entry of a family. -/
  last : shift p r ⟶ (tensoredUnderlying p r : SSet.{u})
  /-- The transport of a family to its last entry. -/
  transport : shift p r ⊗ Δ[1] ⟶ M
  transport_comp : transport ≫ r ≫ p =
    (pullback.snd (r ≫ p) NDelta.addMarked.{u} ▷ Δ[1]) ≫ nerveHomotopy DeltaN.lastVertex.{u}
  transport_zero : ι₀ ≫ transport = pullback.fst _ _
  transport_one : ι₁ ≫ transport = last ≫ (tensoredUnderlying p r).ι
  isCoCartesianEdge : ∀ k, IsCoCartesianEdge (r ≫ p)
    (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ transport))
  isEquivalence : InfinityCat.IsEquivalence (lift scalars last)

/-- A family of a tensored infinity-category is the pair of its scalars and its last entry. -/
theorem nonempty_entries (hM : IsLeftTensored p r) : Nonempty (Entries p r) := by
  have := quasicategory_nDelta_one.{u}
  let π : A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := p
  let j : NDelta.{u} 1 ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := NDelta.addMarked.{u}
  obtain ⟨Ψ, g, h₁, h₂, h₃, h₄, -, h₅⟩ := exists_isEquivalence_endpoint (D := (DeltaN.{u} 1)ᵒᵖ)
    (T := NDelta.{u} 1) (p := π) (r := r) (j := j)
    hM.isDeltaMonoidal.isCoCartesianFibration hM.isCoCartesianFibration hM.isCoCartesianEdge_map
    (o := NDelta.pt fun _ : Fin 1 => ⦋0⦌) (nerveHomotopy DeltaN.lastVertex.{u})
    (ι₀_nerveHomotopy _) ((ι₁_nerveHomotopy _).trans (nerveMap_const _)) (fun t => by
      obtain ⟨n, rfl⟩ := NDelta.exists_pt_eq t
      have he : SSet.yonedaEquiv (lift (SSet.const (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) (𝟙 Δ[1]) ≫
          nerveHomotopy DeltaN.lastVertex.{u}) = (NDelta.lastVertexEdge (n + 1)).edge :=
        (component_nerveHomotopy DeltaN.lastVertex.{u} (op (DeltaN.of fun _ => ⦋n⦌))).trans rfl
      obtain ⟨F, hF, hFe⟩ := exists_segal hM (Edge.mk _
        ((congrArg ((NDelta.{u} 1).δ 1) he).trans ((Edge.src_eq _).trans
          (LanglandsTheory.RankOne.addMarked_app_pt n).symm))
        ((congrArg ((NDelta.{u} 1).δ 0) he).trans (Edge.tgt_eq _))) (n + 1) he
      exact ⟨_, F, rfl, hF, hFe⟩)
  have hr₁ : baseChangeMap π r j ≫ pullback.snd π j = pullback.snd (r ≫ π) j :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hr₀ : baseChangeMap π r j ≫ pullback.fst π j = pullback.fst (r ≫ π) j ≫ r :=
    pullback.lift_fst _ _ _
  have sq : IsPullback (pullback.fst (r ≫ π) j) (baseChangeMap π r j) r (pullback.fst π j) :=
    IsPullback.of_bot (by rw [hr₁]; exact IsPullback.of_hasPullback (r ≫ π) j) hr₀.symm
      (IsPullback.of_hasPullback π j)
  have : InnerFibration π := hM.isDeltaMonoidal.isCoCartesianFibration.1
  have : InnerFibration (pullback.snd π j) :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback π j) inferInstance
  have : Quasicategory (pullback π j : SSet.{u}) := quasicategory_of_innerFibration
    (pullback.snd π j)
  have hiso : InfinityCat.IsIsofibration (baseChangeMap π r j) :=
    hM.isIsofibration.of_isPullback sq
  exact ⟨⟨baseChangeMap π r j, hr₀, hr₁, hiso, Ψ, g, h₁, h₂, h₃, h₄, h₅⟩⟩

variable (E : Entries p r)

namespace Entries

/-- The last entry is determined by any coCartesian homotopy. -/
theorem areNaturallyEquivalent_last (hq : IsCoCartesianFibration (r ≫ p))
    (B : K ⟶ shift p r) (e : K ⊗ Δ[1] ⟶ M) (he : e ≫ r ≫ p = B ▷ Δ[1] ≫ E.transport ≫ r ≫ p)
    (he₀ : ι₀ ≫ e = B ≫ pullback.fst _ _) {m : K ⟶ (tensoredUnderlying p r : SSet.{u})}
    (he₁ : ι₁ ≫ e = m ≫ (tensoredUnderlying p r).ι)
    (hec : ∀ k, IsCoCartesianEdge (r ≫ p)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ e))) :
    AreNaturallyEquivalent (B ≫ E.last) m := by
  have := quasicategory_nDelta_one.{u}
  have := hq.1
  obtain ⟨c, c₀, c₁, cp, hc⟩ := hq.exists_invertible_between_ends
    (B ▷ Δ[1] ≫ E.transport) e (by rw [he, Category.assoc])
    (by rw [he₀, ι₀_comp_assoc, E.transport_zero]) (fun k => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact E.isCoCartesianEdge _) hec
  have hBg : ι₁ ≫ B ▷ Δ[1] ≫ E.transport = (B ≫ E.last) ≫ (tensoredUnderlying p r).ι := by
    rw [ι₁_comp_assoc, E.transport_one, Category.assoc]
  refine areNaturallyEquivalent_lift_fibre c (c₀.trans hBg) (c₁.trans he₁) ?_ hc
  rw [cp, ← Category.assoc ι₁, hBg, Category.assoc, fibre_ι_comp, comp_const, comp_const]

/-- Tensors with equivalent last entries are equivalent. -/
theorem exists_vertical [InnerFibration r] [Quasicategory A] {l l' : Δ[1] ⊗ K ⟶ M}
    (hl : l' ≫ r = l ≫ r)
    (hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge r (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l)))
    (hc' : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge r (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l')))
    {B B' : K ⟶ shift p r} (hB : B ≫ pullback.fst _ _ = endMap 0 K ≫ l)
    (hB' : B' ≫ pullback.fst _ _ = endMap 0 K ≫ l')
    (hBs : B' ≫ pullback.snd _ _ = B ≫ pullback.snd _ _)
    (h : AreNaturallyEquivalent (B ≫ E.last) (B' ≫ E.last)) :
    ∃ η : K ⊗ Δ[1] ⟶ M, ι₀ ≫ η = endMap 1 K ≫ l ∧ ι₁ ≫ η = endMap 1 K ≫ l' ∧
      η ≫ r = fst _ _ ≫ endMap 1 K ≫ l ≫ r ∧ IsInvertibleTransformation η := by
  obtain ⟨_, _, _, -⟩ := id E.isIsofibration
  have : Quasicategory M := quasicategory_of_innerFibration r
  obtain ⟨θ, θ₀, θ₁, θr, hθ⟩ := E.isEquivalence.exists_vertical_homotopy B B' (pullback.hom_ext
    (by rw [Category.assoc, Category.assoc, E.scalars_fst, reassoc_of% hB, reassoc_of% hB', hl])
    (by rw [Category.assoc, Category.assoc, E.scalars_snd, hBs])) h
  refine exists_vertical_end l l' hl (θ ≫ pullback.fst _ _) (by rw [← Category.assoc, θ₀, hB])
    (by rw [← Category.assoc, θ₁, hB']) ?_ (IsInvertibleTransformation.image hθ _)
    hc hc'
  rw [Category.assoc, ← E.scalars_fst, ← Category.assoc, θr]
  simp only [Category.assoc, E.scalars_fst]
  rw [reassoc_of% hB]

/-- The tensors of the scalars `τ` with the objects of `M`. -/
theorem exists_tensors (hM : IsLeftTensored p r) {Z : SSet.{u}}
    (τ : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj A) (b : Z ⟶ NDelta.{u} 1)
    (hb : τ ≫ (ihom (Δ[1] : SSet.{u})).map p = b ≫ NDelta.markedArrow.{u})
    (hτ : ∀ z, IsCoCartesianEdge p (ihomEdge (τ.app _ z))) :
    ∃ (B : Z ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶ shift p r)
      (l : Δ[1] ⊗ (Z ⊗ (tensoredUnderlying p r : SSet.{u})) ⟶ M),
      B ≫ E.scalars ≫ pullback.fst _ _ = fst _ _ ≫ τ ≫ arrowEnd A 0 ∧
      B ≫ pullback.snd _ _ = fst _ _ ≫ b ∧
      AreNaturallyEquivalent (B ≫ E.last) (snd _ _) ∧
      endMap 0 _ ≫ l = B ≫ pullback.fst _ _ ∧ l ≫ r = Δ[1] ◁ fst _ _ ≫ uncurry τ ∧
      ∀ k, IsCoCartesianEdge (r ≫ p) (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l)) := by
  obtain ⟨_, _, _, -⟩ := id hM.isIsofibration
  have := hM.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre _ _
  let a : Z ⟶ pullback p NDelta.addMarked.{u} := pullback.lift (τ ≫ arrowEnd A 0) b (by
    rw [Category.assoc, ← map_arrowEnd, reassoc_of% hb, NDelta.markedArrow_arrowEnd_zero])
  obtain ⟨B, hB, hBl⟩ := E.isEquivalence.exists_map_over E.isIsofibration a
  have hBf : B ≫ E.scalars ≫ pullback.fst _ _ = fst _ _ ≫ τ ≫ arrowEnd A 0 := by
    rw [reassoc_of% hB, pullback.lift_fst]
  let N : SSet.{u} := Z ⊗ (tensoredUnderlying p r : SSet.{u})
  have hBr : B ≫ pullback.fst _ _ ≫ r = fst _ _ ≫ τ ≫ arrowEnd A 0 := by
    rw [← E.scalars_fst, hBf]
  have hB₀ : endMap 0 N ≫ Δ[1] ◁ fst _ _ ≫ uncurry τ = (B ≫ pullback.fst _ _) ≫ r := by
    rw [Category.assoc, hBr, ← InfinityCat.lift_const_uncurry]
    rfl
  obtain ⟨l, hl, -, hl₀, hlc⟩ := exists_coCartesian_lift_homotopy_of_mono (p := r)
    (⊥ : N.Subcomplex).ι (B ≫ pullback.fst _ _) (Δ[1] ◁ fst _ _ ≫ uncurry τ)
    (snd _ _ ≫ (⊥ : N.Subcomplex).ι ≫ B ≫ pullback.fst _ _) hB₀
    (by ext d ⟨x, z⟩; exact z.2.elim) (by ext d z; exact z.2.elim) (fun k => k.2.elim)
    fun k _ => by
      obtain ⟨f, hf₁, hf, hfr, -⟩ := hM.exists_isCoCartesianEdge_lift
        ((B ≫ pullback.fst _ _).app _ k) (ihomEdge (τ.app _ k.1)) ((ihomEdge_δ τ k.1).1.trans
          (congrArg (fun φ => φ.app _ k) hBr).symm) (hτ k.1)
      refine ⟨f, hf₁, hfr, hf.trans ?_⟩
      rw [ihomEdge_app, lift_whiskerLeft_assoc, const_comp]
      rfl
  refine ⟨B, l, hBf, by rw [← E.scalars_snd, reassoc_of% hB, pullback.lift_snd], hBl, hl₀, hl,
    fun k => (hM.isCoCartesianEdge_iff _).2 ⟨hlc k, ?_⟩⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hl, lift_whiskerLeft_assoc, const_comp]
  exact (congrArg (IsCoCartesianEdge p) (ihomEdge_app τ k.1)).mp (hτ k.1)

/-- The tensors with an object are coCartesian over coCartesian edges of scalars. -/
theorem isCoCartesianEdge_tensors (hM : IsLeftTensored p r) {Z : SSet.{u}} [Quasicategory Z]
    {a : Z ⟶ A}
    {B : Z ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶ shift p r}
    {l : Δ[1] ⊗ (Z ⊗ (tensoredUnderlying p r : SSet.{u})) ⟶ M}
    (hB : B ≫ E.scalars ≫ pullback.fst _ _ = fst _ _ ≫ a)
    (hBl : AreNaturallyEquivalent (B ≫ E.last) (snd _ _))
    (hl₀ : endMap 0 _ ≫ l = B ≫ pullback.fst _ _)
    (hlc : ∀ k, IsCoCartesianEdge (r ≫ p)
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l)))
    {e : Z _⦋1⦌} (he : IsCoCartesianEdge p (a.app _ e))
    (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge (r ≫ p)
      ((endMap 1 _ ≫ l).app _ (e, (tensoredUnderlying p r : SSet.{u}).σ 0 m)) := by
  have := quasicategory_nDelta_one.{u}
  obtain ⟨_, _, _, -⟩ := id E.isIsofibration
  have hq := hM.isCoCartesianFibration
  have hp := hM.isDeltaMonoidal.isCoCartesianFibration
  have := hq.1
  let M₀ : SSet.{u} := tensoredUnderlying p r
  have : Quasicategory M₀ := quasicategory_fibre _ _
  have : Quasicategory (Z ⊗ M₀ : SSet.{u}) := quasicategory_tensorObj Z M₀
  let ε : Edge (X := (Z ⊗ M₀ : SSet.{u})) (Z.δ 1 e, m) (Z.δ 0 e, m) :=
    Edge.mk (e, M₀.σ 0 m) (Prod.ext rfl (δ_comp_σ_succ_apply (i := (0 : Fin 1)) m))
      (Prod.ext rfl (δ_comp_σ_self_apply (i := (0 : Fin 1)) m))
  have h₁ : IsCoCartesianEdge E.scalars (B.app _ ε.edge) :=
    isCoCartesianEdge_of_isEquivalence_lift E.isEquivalence ((isInvertibleEdge_iff_edge _).1
      ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent hBl ε).2
        (isInvertibleEdge_of_edge_eq (f := Edge.id m) rfl (isInvertibleEdge_id _))))
  have h₂ : IsCoCartesianEdge (pullback.snd (r ≫ p) NDelta.addMarked.{u}) (B.app _ ε.edge) := by
    rw [← E.scalars_snd]
    refine h₁.comp_of_app (IsCoCartesianEdge.of_isPullback
      (IsPullback.of_hasPullback p NDelta.addMarked.{u}) ?_)
    exact (congrArg (fun φ : Z ⊗ M₀ ⟶ A => IsCoCartesianEdge p (φ.app _ ε.edge)) hB).mpr he
  have h₃ : IsCoCartesianEdge (r ≫ p) ((endMap 0 _ ≫ l).app _ ε.edge) := by
    rw [hl₀]
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
      (IsPullback.of_hasPullback (r ≫ p) NDelta.addMarked.{u}) _).2 h₂
  have h₄ := isCoCartesianEdge_arrowEnd_one hq.1 (g := curry l) (e := ε.edge) (fun x => by
    rw [ihomEdge_app, MonoidalClosed.uncurry_curry]
    exact hlc x)
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, curry_arrowEnd, curry_arrowEnd] at h₄
  exact h₄ h₃

end Entries

end FurtherTheory.UnitValue
