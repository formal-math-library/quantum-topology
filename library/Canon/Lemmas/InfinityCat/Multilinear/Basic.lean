import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PresentableTensor.Universal

/-!
# Maps out of finite products that preserve colimits in each variable

For a family `X` of quasicategories and a quasicategory `E` with small colimits, the maps
`piSSet X ⟶ E` that preserve small colimits separately in each variable are closed under small
colimits of functors.  So they form a quasicategory with small colimits, which can serve as a
target of such maps again.

## Main definitions

* `InfinityCat.multilinearMaps X E`: these maps, as a set of vertices of the functors.
* `InfinityCat.RestrictsToEquivalence φ P Q`: restriction along `φ` is an equivalence from the
  full part on `P` to the full part on `Q`.
* `InfinityCat.IsUniversalMultilinear r`: restriction along `r : piSSet X ⟶ piSSet Y` is an
  equivalence of multilinear maps for every target with small colimits.

## Main results

* `InfinityCat.hasColimitsOfShape_multilinearMaps`: multilinear maps form a quasicategory with
  small colimits.
* `InfinityCat.RestrictsToEquivalence.comp`, `InfinityCat.IsUniversalMultilinear.comp`: composites.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- A product of quasicategories is a quasicategory. -/
instance quasicategory_piSSet {ι : Type} {X : ι → SSet.{u}} [∀ i, Quasicategory (X i)] :
    Quasicategory (piSSet X) where
  hornFilling' n i σ₀ h0 hn := by
    choose σ hσ using fun j => Quasicategory.hornFilling' (σ₀ ≫ piSSetProj j) h0 hn
    exact ⟨piSSetLift σ, piSSet_hom_ext fun j => by rw [hσ, Category.assoc, piSSetLift_proj]⟩

section Restriction

variable {A B B' E : SSet.{u}}

/-- The vertex of a restricted map. -/
theorem homOfVertex_pre (φ : A ⟶ B) (v : ((ihom B).obj E) _⦋0⦌) :
    homOfVertex (((pre φ).app E).app _ v) = φ ≫ homOfVertex v := by
  conv_lhs => rw [← SSet.diagramVertex_homOfVertex_eq v, SSet.pre_app_diagramVertex]
  exact SSet.homOfVertex_diagramVertex_eq _

/-- Restriction along a map carries colimit cocones of functors to colimit cocones, when the
target has the colimits. -/
theorem isColimitCocone_comp_pre [Quasicategory E] {K : SSet.{u}} (hE : HasColimitsOfShape K E)
    (φ : A ⟶ B) {h : K ⊗ Δ[1] ⟶ (ihom B).obj E} {x : ((ihom B).obj E) _⦋0⦌}
    (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ (pre φ).app E) (((pre φ).app E).app _ x) := by
  refine isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hh.1) fun a => ?_
  have e : (pre φ).app E ≫ SSet.evalAt E a = SSet.evalAt E (φ.app _ a) := by
    rw [comp_evalAt, MonoidalClosed.uncurry_pre, lift_whiskerRight_assoc, SSet.const_comp]
    rfl
  rw [← NatTrans.comp_app_apply, Category.assoc, e]
  exact hh.evalAt (fun b => hE _) _

/-- Restriction along `φ` is an equivalence from the full part on `P` to that on `Q`. -/
def RestrictsToEquivalence (φ : A ⟶ B) (P : Set (((ihom B).obj E) _⦋0⦌))
    (Q : Set (((ihom A).obj E) _⦋0⦌)) : Prop :=
  ∃ R : (fullSubcomplex _ P : SSet.{u}) ⟶ (fullSubcomplex _ Q : SSet.{u}),
    R ≫ (fullSubcomplex _ Q).ι = (fullSubcomplex _ P).ι ≫ (pre φ).app E ∧ IsEquivalence R

/-- Restrictions that are equivalences compose. -/
theorem RestrictsToEquivalence.comp {φ : A ⟶ B} {ψ : B ⟶ B'}
    {P : Set (((ihom B').obj E) _⦋0⦌)} {Q : Set (((ihom B).obj E) _⦋0⦌)}
    {S : Set (((ihom A).obj E) _⦋0⦌)} (h : RestrictsToEquivalence ψ P Q)
    (h' : RestrictsToEquivalence φ Q S) : RestrictsToEquivalence (φ ≫ ψ) P S := by
  obtain ⟨R, hR, hR'⟩ := h
  obtain ⟨T, hT, hT'⟩ := h'
  refine ⟨R ≫ T, ?_, hR'.comp hT'⟩
  rw [Category.assoc, hT, ← Category.assoc, hR, Category.assoc, MonoidalClosed.pre_map,
    NatTrans.comp_app]

/-- Restriction along an isomorphism is an equivalence between classes that correspond. -/
theorem restrictsToEquivalence_of_isIso [Quasicategory E] (φ : A ⟶ B) [IsIso φ]
    {P : Set (((ihom B).obj E) _⦋0⦌)} {Q : Set (((ihom A).obj E) _⦋0⦌)}
    (h : ∀ v, ((pre φ).app E).app _ v ∈ Q ↔ v ∈ P) : RestrictsToEquivalence φ P Q := by
  have h₁ : (pre φ).app E ≫ (pre (inv φ)).app E = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id, MonoidalClosed.pre_id]
    rfl
  have h₂ : (pre (inv φ)).app E ≫ (pre φ).app E = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id, MonoidalClosed.pre_id]
    rfl
  let f := (fullSubcomplex _ P).ι ≫ (pre φ).app E
  let g := (fullSubcomplex _ Q).ι ≫ (pre (inv φ)).app E
  have hf : ∀ v, f.app _ v ∈ Q := fun v => by
    exact (h v.1).2 ((vertex_mem_fullSubcomplex_iff _).1 v.2)
  have hg : ∀ v, g.app _ v ∈ P := fun v => by
    refine (h _).1 ?_
    rw [show ((pre φ).app E).app _ (g.app _ v) = v.1 from
      congrArg (fun k : (ihom A).obj E ⟶ (ihom A).obj E => k.app _ v.1) h₂]
    exact (vertex_mem_fullSubcomplex_iff _).1 v.2
  let F := Subcomplex.lift f (range_le_fullSubcomplex f hf)
  let G := Subcomplex.lift g (range_le_fullSubcomplex g hg)
  have : IsIso F := by
    refine ⟨G, ?_, ?_⟩ <;> rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.id_comp]
    · rw [Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc, h₁,
        Category.comp_id]
    · rw [Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc, h₂,
        Category.comp_id]
  exact ⟨F, Subcomplex.lift_ι _ _, isEquivalence_of_isIso F⟩

/-- A restriction followed by one along a compatible isomorphism is an equivalence only if it
is one. -/
theorem RestrictsToEquivalence.of_comp_isIso [Quasicategory E] {φ : A ⟶ B} {ψ : B ⟶ B'}
    [IsIso ψ] {P : Set (((ihom B').obj E) _⦋0⦌)} {Q : Set (((ihom B).obj E) _⦋0⦌)}
    {S : Set (((ihom A).obj E) _⦋0⦌)} (hψ : ∀ v, ((pre ψ).app E).app _ v ∈ Q ↔ v ∈ P)
    (h : RestrictsToEquivalence (φ ≫ ψ) P S) : RestrictsToEquivalence φ Q S := by
  have hinv : RestrictsToEquivalence (inv ψ) Q P := restrictsToEquivalence_of_isIso _ fun v => by
    rw [← hψ, ← NatTrans.comp_app_apply, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      IsIso.hom_inv_id, MonoidalClosed.pre_id]
    rfl
  have := hinv.comp h
  rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this

end Restriction

section Multilinear

variable {ι κ τ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] {X : ι → SSet.{u}}
  {Y : κ → SSet.{u}} {Z : τ → SSet.{u}} {E : SSet.{u}}

variable (X E) in
/-- The maps from the product of a family that preserve small colimits separately in each
variable, as a set of vertices. -/
def multilinearMaps : Set (((ihom (piSSet X)).obj E) _⦋0⦌) :=
  {v | PreservesColimitsSeparately.{w} (homOfVertex v)}

variable [∀ i, Quasicategory (X i)] [Quasicategory E]

/-- Multilinear maps are closed under small colimits of functors. -/
theorem multilinearMaps_closed
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ (ihom (piSSet X)).obj E)
    (x : ((ihom (piSSet X)).obj E) _⦋0⦌) (hh : IsColimitCocone h x)
    (hk : ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ multilinearMaps.{w} X E) :
    x ∈ multilinearMaps.{w} X E := by
  intro i z
  rw [← homOfVertex_pre]
  refine preservesSmallColimits_of_isColimitCocone hE hK
    (isColimitCocone_comp_pre (hE K hK) _ hh) fun k => ?_
  rw [← Category.assoc, NatTrans.comp_app_apply, homOfVertex_pre]
  exact hk k i z

/-- Multilinear maps to a quasicategory with small colimits form one. -/
theorem hasColimitsOfShape_multilinearMaps
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) :
    HasColimitsOfShape K (fullSubcomplex _ (multilinearMaps.{w} X E) : SSet.{u}) :=
  hasColimitsOfShape_fullSubcomplex (hasColimitsOfShape_functors (hE K hK))
    (multilinearMaps_closed hE K hK)

omit [∀ i, Quasicategory (X i)] [Quasicategory E]

/-- Restriction along `r` is an equivalence of multilinear maps to every quasicategory with small
colimits. -/
def IsUniversalMultilinear (r : piSSet X ⟶ piSSet Y) : Prop :=
  ∀ (E : SSet.{u}) [Quasicategory E],
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
      RestrictsToEquivalence r (multilinearMaps.{w} Y E) (multilinearMaps.{w} X E)

/-- Universal maps compose. -/
theorem IsUniversalMultilinear.comp {r : piSSet X ⟶ piSSet Y} {s : piSSet Y ⟶ piSSet Z}
    (hr : IsUniversalMultilinear.{w} r) (hs : IsUniversalMultilinear.{w} s) :
    IsUniversalMultilinear.{w} (r ≫ s) :=
  fun E _ hE => (hs E hE).comp (hr E hE)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Reindexing along a bijection is an isomorphism. -/
theorem isIso_piSSetLift_proj {σ : κ → ι} (hσ : Function.Bijective σ) :
    IsIso (piSSetLift (X := fun q => X (σ q)) fun q => piSSetProj (X := X) (σ q)) := by
  let e := Equiv.ofBijective σ hσ
  let g := Equiv.piCongrLeft (fun i => (piSSet fun q => X (σ q)) ⟶ X i) e
    fun q => piSSetProj (X := fun q => X (σ q)) q
  have hg : ∀ q, g (σ q) = piSSetProj (X := fun q => X (σ q)) q := fun q =>
    Equiv.piCongrLeft_apply_apply _ e _ q
  refine ⟨piSSetLift g, piSSet_hom_ext fun i => ?_, piSSet_hom_ext fun q => ?_⟩
  · obtain ⟨q, rfl⟩ := hσ.2 i
    rw [Category.assoc, piSSetLift_proj, hg, Category.id_comp, piSSetLift_proj]
  · rw [Category.assoc, piSSetLift_proj, Category.id_comp]
    exact hg q

/-- Reindexing along a bijection preserves and reflects multilinearity. -/
theorem mem_multilinearMaps_reindex_iff {σ : κ → ι} (hσ : Function.Bijective σ)
    (v : ((ihom (piSSet fun q => X (σ q))).obj E) _⦋0⦌) :
    ((pre (piSSetLift fun q => piSSetProj (X := X) (σ q))).app E).app _ v ∈
        multilinearMaps.{w} X E ↔
      v ∈ multilinearMaps.{w} (fun q => X (σ q)) E := by
  change PreservesColimitsSeparately.{w} (homOfVertex _) ↔
    PreservesColimitsSeparately.{w} (homOfVertex v)
  rw [homOfVertex_pre]
  constructor
  · intro h q z
    let e := Equiv.ofBijective σ hσ
    let x := Equiv.piCongrLeft (fun i' => i' ≠ σ q → (X i') _⦋0⦌) e
      fun q' hq' => z q' fun e' => hq' (congrArg σ e')
    have := h (σ q) x
    rw [← Category.assoc, piSSetInsert_comp_reindex σ hσ.1] at this
    refine cast (congrArg (fun f => PreservesSmallColimits.{w} (piSSetInsert q f ≫ homOfVertex v))
      (funext fun q' => funext fun hq' => ?_)) this
    exact congrFun (Equiv.piCongrLeft_apply_apply (fun i' => i' ≠ σ q → (X i') _⦋0⦌) e
      (fun q' hq' => z q' fun e' => hq' (congrArg σ e')) q') _
  · intro h i x
    obtain ⟨q, rfl⟩ := hσ.2 i
    rw [← Category.assoc, piSSetInsert_comp_reindex σ hσ.1]
    exact h q _

/-- Reindexing along a bijection is universal. -/
theorem isUniversalMultilinear_reindex {σ : κ → ι} (hσ : Function.Bijective σ) :
    IsUniversalMultilinear.{w}
      (piSSetLift (X := fun q => X (σ q)) fun q => piSSetProj (X := X) (σ q)) := by
  intro E _ _
  have := isIso_piSSetLift_proj (X := X) hσ
  exact restrictsToEquivalence_of_isIso _ (mem_multilinearMaps_reindex_iff hσ)

end Multilinear

end InfinityCat
