/-
The infinity-category of the action of a monoidal infinity-category on itself.
-/
import Canon.InfinityCat.LeftModuleObject
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Lifting in `LC^⊗`

For a coCartesian fibration `p : C ⟶ N(Δᵒᵖ)` a map into `selfTensored p` extends along a
monomorphism, over a given map to `N(Δᵒᵖ)`, as soon as its family of marked sources extends
(`InfinityCat.selfTensored.exists_extension`).  Consequently an edge of `LC^⊗` whose marked
source is `p`-coCartesian is coCartesian over the base, and `LC^⊗` is a coCartesian fibration
over the base.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

/-- Evaluation of edges at a vertex is natural in the simplicial set. -/
theorem map_arrowEnd {X Y : SSet.{u}} (g : X ⟶ Y) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u})).map g ≫ arrowEnd Y i = arrowEnd X i ≫ g := by
  rw [arrowEnd, arrowEnd, Category.assoc, ← ihom.ev_naturality, comp_lift_assoc,
    lift_whiskerLeft_assoc, comp_const, Category.comp_id, Category.id_comp]

/-- Evaluation at a vertex of the map into the edges that corresponds to a homotopy is the end
of the homotopy. -/
theorem curry_arrowEnd {X Y : SSet.{u}} (k : Δ[1] ⊗ Y ⟶ X) (i : Fin 2) :
    curry k ≫ arrowEnd X i = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ k := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (curry k) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Y) ≫ (Δ[1] : SSet.{u}) ◁ curry k := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [arrowEnd, comp_lift_assoc, comp_const, Category.comp_id, h]
  refine (Category.assoc _ _ _).trans ?_
  rw [whiskerLeft_curry_ihom_ev_app]

/-- The end at `i` of a map into the edges, as the end of the corresponding homotopy. -/
theorem lift_const_uncurry {X Y : SSet.{u}} (k : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ uncurry k = k ≫ arrowEnd X i := by
  rw [← curry_arrowEnd, curry_uncurry]

namespace NDelta

/-- The target of the marked edge of a vertex is the vertex. -/
theorem markedArrow_arrowEnd_one : markedArrow.{u} ≫ arrowEnd _ 1 = 𝟙 _ := by
  rw [markedArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact (ι₁_nerveHomotopy
    (NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _)).trans rfl

/-- The source of the marked edge of a vertex adds the marked vertex. -/
theorem markedArrow_arrowEnd_zero :
    markedArrow.{u} ≫ arrowEnd _ 0 = addMarked.{u} := by
  rw [markedArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₀_nerveHomotopy
    (NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _)

end NDelta

namespace selfTensored

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- The edges in `LC^⊗` lie over the marked edges of their images in the base. -/
theorem ι_map : (selfTensored p).ι ≫ (ihom (Δ[1] : SSet.{u})).map p =
    toBase p ≫ NDelta.markedArrow := by
  ext Δ x
  exact x.2.2

/-- The marked source lies over the base with the marked vertex added. -/
theorem source_comp : source p ≫ p = toBase p ≫ NDelta.addMarked.{u} := by
  rw [source, Category.assoc, ← map_arrowEnd, ← Category.assoc, ι_map, Category.assoc,
    NDelta.markedArrow_arrowEnd_zero]

/-- Maps into the edges of `C` with coCartesian values over the marked edges of their targets
take values in `LC^⊗`. -/
theorem range_le {Y : SSet.{u}} (k : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₁ : k ≫ (ihom (Δ[1] : SSet.{u})).map p = (k ≫ arrowEnd C 1 ≫ p) ≫ NDelta.markedArrow)
    (h₂ : ∀ y : Y _⦋0⦌, IsCoCartesianEdge p (ihomEdge (k.app _ y))) :
    Subcomplex.range k ≤ selfTensored p := by
  refine le_inf (range_le_fullSubcomplex k h₂) ?_
  rintro Δ _ ⟨y, rfl⟩
  exact congrArg (fun φ => φ.app Δ y) h₁

/-- The vertices of `LC^⊗` are coCartesian edges. -/
theorem isCoCartesianEdge_vertex (x : (selfTensored p : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge p (ihomEdge x.1) :=
  (vertex_mem_fullSubcomplex_iff _).1 x.2.1

/-- A map into `LC^⊗` extends along a monomorphism over a map to the base if its marked source
extends. -/
theorem exists_extension (hp : IsCoCartesianFibration p) {A K : SSet.{u}} (i : A ⟶ K) [Mono i]
    (σ : A ⟶ (selfTensored p : SSet.{u})) (τ : K ⟶ NDelta.{u} 1) (a : K ⟶ C)
    (hσ : σ ≫ toBase p = i ≫ τ) (ha : a ≫ p = τ ≫ NDelta.addMarked.{u})
    (hia : i ≫ a = σ ≫ source p) :
    ∃ σ' : K ⟶ (selfTensored p : SSet.{u}),
      i ≫ σ' = σ ∧ σ' ≫ toBase p = τ ∧ σ' ≫ source p = a := by
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := hp.exists_transport_of_mono i a
    (uncurry (τ ≫ NDelta.markedArrow)) (uncurry (σ ≫ (selfTensored p).ι))
    (by rw [lift_const_uncurry, Category.assoc, NDelta.markedArrow_arrowEnd_zero, ha])
    (by rw [← uncurry_natural_right, Category.assoc, ι_map, ← Category.assoc, hσ,
      Category.assoc, uncurry_natural_left])
    (by rw [lift_const_uncurry, Category.assoc, hia, source])
    (fun k => by
      rw [← ihomEdge_app]
      exact isCoCartesianEdge_vertex (σ.app _ k))
  have hmap : curry l ≫ (ihom (Δ[1] : SSet.{u})).map p = τ ≫ NDelta.markedArrow := by
    rw [← curry_natural_right, hl₁, curry_uncurry]
  have htarget : curry l ≫ arrowEnd C 1 ≫ p = τ := by
    rw [← map_arrowEnd, ← Category.assoc, hmap, Category.assoc,
      NDelta.markedArrow_arrowEnd_one, Category.comp_id]
  have hle : Subcomplex.range (curry l) ≤ selfTensored p :=
    range_le (curry l) (by rw [hmap, htarget]) fun k => by
      rw [ihomEdge_app, uncurry_curry]
      exact hl₄ k
  refine ⟨Subcomplex.lift (curry l) hle, ?_, ?_, ?_⟩
  · rw [← cancel_mono (selfTensored p).ι, Category.assoc, Subcomplex.lift_ι,
      ← curry_natural_left, hl₂, curry_uncurry]
  · rw [toBase, toOperad, Category.assoc, ← Category.assoc _ (selfTensored p).ι,
      Subcomplex.lift_ι, htarget]
  · rw [source, ← Category.assoc, Subcomplex.lift_ι, curry_arrowEnd, hl₃]

/-- An edge of `LC^⊗` whose marked source is `p`-coCartesian is coCartesian over the base. -/
theorem isCoCartesianEdge_toBase (hp : IsCoCartesianFibration p)
    {e : (selfTensored p : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge p ((source p).app _ e)) :
    IsCoCartesianEdge (toBase p) e := fun n σ₀ τ hσ h01 => by
  obtain ⟨a, ha, ha'⟩ := he n (σ₀ ≫ source p) (τ ≫ NDelta.addMarked.{u})
    (by rw [Category.assoc, source_comp, ← Category.assoc, hσ, Category.assoc])
    (congrArg ((source p).app _) h01)
  obtain ⟨σ', h₁, h₂, -⟩ := exists_extension hp _ σ₀ τ a hσ ha' ha
  exact ⟨σ', h₁, h₂⟩

/-- An edge of `C` out of the marked source of an object is the marked source of an edge out of
that object over the given edge of the base. -/
theorem exists_edge_source (hp : IsCoCartesianFibration p)
    (x : (selfTensored p : SSet.{u}) _⦋0⦌) (f : (NDelta.{u} 1) _⦋1⦌)
    (hf : (NDelta.{u} 1).δ 1 f = (toBase p).app _ x) (a : C _⦋1⦌)
    (ha₁ : C.δ 1 a = (source p).app _ x) (ha₂ : p.app _ a = (NDelta.addMarked.{u}).app _ f) :
    ∃ e, (selfTensored p : SSet.{u}).δ 1 e = x ∧ (toBase p).app _ e = f ∧
      (source p).app _ e = a := by
  obtain ⟨σ', h₁, h₂, h₃⟩ := exists_extension hp (stdSimplex.δ (1 : Fin 2))
    (yonedaEquiv.symm x) (yonedaEquiv.symm f) (yonedaEquiv.symm a)
    (by rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, hf])
    (by rw [yonedaEquiv_symm_comp, ha₂]
        exact (yonedaEquiv_symm_comp f (NDelta.addMarked.{u})).symm)
    (by rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, ha₁])
  refine ⟨yonedaEquiv σ', ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₃, Equiv.apply_symm_apply]

/-- An edge of the base with a given lift of its source has a lift whose marked source is
`p`-coCartesian. -/
theorem exists_isCoCartesianEdge_source (hp : IsCoCartesianFibration p)
    (x : (selfTensored p : SSet.{u}) _⦋0⦌) (f : (NDelta.{u} 1) _⦋1⦌)
    (hf : (NDelta.{u} 1).δ 1 f = (toBase p).app _ x) :
    ∃ e, (selfTensored p : SSet.{u}).δ 1 e = x ∧ (toBase p).app _ e = f ∧
      IsCoCartesianEdge p ((source p).app _ e) := by
  obtain ⟨a, ha₁, ha₂, ha₃⟩ := hp.2 ((source p).app _ x)
    ((NDelta.addMarked.{u}).app _ f)
    (by rw [← δ_naturality_apply, hf]
        exact (congrArg (fun φ => φ.app _ x) source_comp).symm)
  obtain ⟨e, he₁, he₂, he₃⟩ := exists_edge_source hp x f hf a ha₁ ha₂
  exact ⟨e, he₁, he₂, he₃ ▸ ha₃⟩

/-- The map from `LC^⊗` to the base is a coCartesian fibration. -/
theorem isCoCartesianFibration_toBase (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration (toBase p) := by
  refine ⟨⟨?_⟩, fun x f hf => ?_⟩
  · rintro _ _ _ ⟨i, h0, hn⟩
    refine ⟨fun {t b} sq => ?_⟩
    have := hp.1
    have hlift : HasLiftingProperty (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι p :=
      mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions h0 hn)
    have sq' : CommSq (t ≫ source p) (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι p
        (b ≫ NDelta.addMarked.{u}) :=
      ⟨by rw [Category.assoc, source_comp, ← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨σ', h₁, h₂, -⟩ := exists_extension hp _ t b sq'.lift sq.w sq'.fac_right sq'.fac_left
    exact ⟨⟨⟨σ', h₁, h₂⟩⟩⟩
  · obtain ⟨e, he₁, he₂, he₃⟩ := exists_isCoCartesianEdge_source hp x f hf
    exact ⟨e, he₁, he₂, isCoCartesianEdge_toBase hp he₃⟩

end selfTensored

end InfinityCat
