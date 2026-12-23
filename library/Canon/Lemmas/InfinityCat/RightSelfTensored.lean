/-
Lifting in the infinity-category of the right action of a monoidal infinity-category on itself.
-/
import Canon.InfinityCat.RightSelfTensored
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# Lifting for the right action of a monoidal infinity-category on itself

For a coCartesian fibration `p : C ⟶ N(Δᵒᵖ)` a map into `rightSelfTensored p` extends along a
monomorphism, over a given map to `N(Δᵒᵖ)`, as soon as its family of marked sources extends.
Consequently `rightSelfTensored p` is a coCartesian fibration over the base.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

namespace NDelta

/-- The map of `N(Δᵒᵖ)` to itself that adds a marked first vertex. -/
def addMarkedFirst : NDelta.{u} 1 ⟶ NDelta.{u} 1 :=
  nerveMap DeltaN.addMarkedFirst.{u}.op

/-- The target of the marked edge of a vertex is the vertex. -/
theorem markedFirstArrow_arrowEnd_one : markedFirstArrow.{u} ≫ arrowEnd _ 1 = 𝟙 _ := by
  rw [markedFirstArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact (ι₁_nerveHomotopy
    (NatTrans.op DeltaN.skipMarkedFirst.{u} : DeltaN.addMarkedFirst.op ⟶ 𝟭 _)).trans rfl

/-- The source of the marked edge of a vertex adds the marked vertex. -/
theorem markedFirstArrow_arrowEnd_zero :
    markedFirstArrow.{u} ≫ arrowEnd _ 0 = addMarkedFirst.{u} := by
  rw [markedFirstArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₀_nerveHomotopy
    (NatTrans.op DeltaN.skipMarkedFirst.{u} : DeltaN.addMarkedFirst.op ⟶ 𝟭 _)

end NDelta

namespace rightSelfTensored

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- The edges in `LC^⊗` lie over the marked edges of their images in the base. -/
theorem ι_map : (rightSelfTensored p).ι ≫ (ihom (Δ[1] : SSet.{u})).map p =
    toBase p ≫ NDelta.markedFirstArrow := by
  ext Δ x
  exact x.2.2

/-- The marked source lies over the base with the marked vertex added. -/
theorem source_comp : source p ≫ p = toBase p ≫ NDelta.addMarkedFirst.{u} := by
  rw [source, Category.assoc, ← map_arrowEnd, ← Category.assoc, ι_map, Category.assoc,
    NDelta.markedFirstArrow_arrowEnd_zero]

/-- Maps into the edges of `C` with coCartesian values over the marked edges of their targets
take values in `LC^⊗`. -/
theorem range_le {Y : SSet.{u}} (k : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₁ : k ≫ (ihom (Δ[1] : SSet.{u})).map p = (k ≫ arrowEnd C 1 ≫ p) ≫ NDelta.markedFirstArrow)
    (h₂ : ∀ y : Y _⦋0⦌, IsCoCartesianEdge p (ihomEdge (k.app _ y))) :
    Subcomplex.range k ≤ rightSelfTensored p := by
  refine le_inf (range_le_fullSubcomplex k h₂) ?_
  rintro Δ _ ⟨y, rfl⟩
  exact congrArg (fun φ => φ.app Δ y) h₁

/-- The vertices of `LC^⊗` are coCartesian edges. -/
theorem isCoCartesianEdge_vertex (x : (rightSelfTensored p : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge p (ihomEdge x.1) :=
  (vertex_mem_fullSubcomplex_iff _).1 x.2.1

/-- A map into `LC^⊗` extends along a monomorphism over a map to the base if its marked source
extends. -/
theorem exists_extension (hp : IsCoCartesianFibration p) {A K : SSet.{u}} (i : A ⟶ K) [Mono i]
    (σ : A ⟶ (rightSelfTensored p : SSet.{u})) (τ : K ⟶ NDelta.{u} 1) (a : K ⟶ C)
    (hσ : σ ≫ toBase p = i ≫ τ) (ha : a ≫ p = τ ≫ NDelta.addMarkedFirst.{u})
    (hia : i ≫ a = σ ≫ source p) :
    ∃ σ' : K ⟶ (rightSelfTensored p : SSet.{u}),
      i ≫ σ' = σ ∧ σ' ≫ toBase p = τ ∧ σ' ≫ source p = a := by
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := hp.exists_transport_of_mono i a
    (uncurry (τ ≫ NDelta.markedFirstArrow)) (uncurry (σ ≫ (rightSelfTensored p).ι))
    (by rw [lift_const_uncurry, Category.assoc, NDelta.markedFirstArrow_arrowEnd_zero, ha])
    (by rw [← uncurry_natural_right, Category.assoc, ι_map, ← Category.assoc, hσ,
      Category.assoc, uncurry_natural_left])
    (by rw [lift_const_uncurry, Category.assoc, hia, source])
    (fun k => by
      rw [← ihomEdge_app]
      exact isCoCartesianEdge_vertex (σ.app _ k))
  have hmap : curry l ≫ (ihom (Δ[1] : SSet.{u})).map p = τ ≫ NDelta.markedFirstArrow := by
    rw [← curry_natural_right, hl₁, curry_uncurry]
  have htarget : curry l ≫ arrowEnd C 1 ≫ p = τ := by
    rw [← map_arrowEnd, ← Category.assoc, hmap, Category.assoc,
      NDelta.markedFirstArrow_arrowEnd_one, Category.comp_id]
  have hle : Subcomplex.range (curry l) ≤ rightSelfTensored p :=
    range_le (curry l) (by rw [hmap, htarget]) fun k => by
      rw [ihomEdge_app, uncurry_curry]
      exact hl₄ k
  refine ⟨Subcomplex.lift (curry l) hle, ?_, ?_, ?_⟩
  · rw [← cancel_mono (rightSelfTensored p).ι, Category.assoc, Subcomplex.lift_ι,
      ← curry_natural_left, hl₂, curry_uncurry]
  · rw [toBase, toOperad, Category.assoc, ← Category.assoc _ (rightSelfTensored p).ι,
      Subcomplex.lift_ι, htarget]
  · rw [source, ← Category.assoc, Subcomplex.lift_ι, curry_arrowEnd, hl₃]

/-- An edge of `LC^⊗` whose marked source is `p`-coCartesian is coCartesian over the base. -/
theorem isCoCartesianEdge_toBase (hp : IsCoCartesianFibration p)
    {e : (rightSelfTensored p : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge p ((source p).app _ e)) :
    IsCoCartesianEdge (toBase p) e := fun n σ₀ τ hσ h01 => by
  obtain ⟨a, ha, ha'⟩ := he n (σ₀ ≫ source p) (τ ≫ NDelta.addMarkedFirst.{u})
    (by rw [Category.assoc, source_comp, ← Category.assoc, hσ, Category.assoc])
    (congrArg ((source p).app _) h01)
  obtain ⟨σ', h₁, h₂, -⟩ := exists_extension hp _ σ₀ τ a hσ ha' ha
  exact ⟨σ', h₁, h₂⟩

/-- An edge of `C` out of the marked source of an object is the marked source of an edge out of
that object over the given edge of the base. -/
theorem exists_edge_source (hp : IsCoCartesianFibration p)
    (x : (rightSelfTensored p : SSet.{u}) _⦋0⦌) (f : (NDelta.{u} 1) _⦋1⦌)
    (hf : (NDelta.{u} 1).δ 1 f = (toBase p).app _ x) (a : C _⦋1⦌)
    (ha₁ : C.δ 1 a = (source p).app _ x) (ha₂ : p.app _ a = (NDelta.addMarkedFirst.{u}).app _ f) :
    ∃ e, (rightSelfTensored p : SSet.{u}).δ 1 e = x ∧ (toBase p).app _ e = f ∧
      (source p).app _ e = a := by
  obtain ⟨σ', h₁, h₂, h₃⟩ := exists_extension hp (stdSimplex.δ (1 : Fin 2))
    (yonedaEquiv.symm x) (yonedaEquiv.symm f) (yonedaEquiv.symm a)
    (by rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, hf])
    (by rw [yonedaEquiv_symm_comp, ha₂]
        exact (yonedaEquiv_symm_comp f (NDelta.addMarkedFirst.{u})).symm)
    (by rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, ha₁])
  refine ⟨yonedaEquiv σ', ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₃, Equiv.apply_symm_apply]

/-- An edge of the base with a given lift of its source has a lift whose marked source is
`p`-coCartesian. -/
theorem exists_isCoCartesianEdge_source (hp : IsCoCartesianFibration p)
    (x : (rightSelfTensored p : SSet.{u}) _⦋0⦌) (f : (NDelta.{u} 1) _⦋1⦌)
    (hf : (NDelta.{u} 1).δ 1 f = (toBase p).app _ x) :
    ∃ e, (rightSelfTensored p : SSet.{u}).δ 1 e = x ∧ (toBase p).app _ e = f ∧
      IsCoCartesianEdge p ((source p).app _ e) := by
  obtain ⟨a, ha₁, ha₂, ha₃⟩ := hp.2 ((source p).app _ x)
    ((NDelta.addMarkedFirst.{u}).app _ f)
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
        (b ≫ NDelta.addMarkedFirst.{u}) :=
      ⟨by rw [Category.assoc, source_comp, ← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨σ', h₁, h₂, -⟩ := exists_extension hp _ t b sq'.lift sq.w sq'.fac_right sq'.fac_left
    exact ⟨⟨⟨σ', h₁, h₂⟩⟩⟩
  · obtain ⟨e, he₁, he₂, he₃⟩ := exists_isCoCartesianEdge_source hp x f hf
    exact ⟨e, he₁, he₂, isCoCartesianEdge_toBase hp he₃⟩

end rightSelfTensored

end InfinityCat
