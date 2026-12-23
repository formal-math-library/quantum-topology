import Canon.Lemmas.InfinityCat.MarkedDescent.Arrows
import Canon.Lemmas.InfinityCat.MarkedDescent.Cylinder
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# Descent of coCartesian sections is local on the base

Let `r : B ⟶ K` be a map to a quasicategory.  The arrows from a vertex `x` to the cylinder of `r`
form the cylinder of the pullback of `r` to the slice under `x`.  So sections descend along `r`
as soon as they descend along all these pullbacks.

## Main results

* `InfinityCat.MarkedPair.descends_of_forall_slice`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.MarkedPair

variable {X S B K : SSet.{u}} {q : X ⟶ S}

/-- The arrows carried by the slice under a vertex, with its universal property. -/
theorem exists_slice_arrows (x : K _⦋0⦌) :
    ∃ G : ((Δ[0] : SSet.{u}) ⊗ altSlice (const x : Δ[0] ⟶ K)) ⊗ Δ[1] ⟶ K,
      ∃ h₀ : ι₀ ≫ G = fst _ _ ≫ (const x : Δ[0] ⟶ K),
      ∃ h₁ : ι₁ ≫ G = snd _ _ ≫ altSlice.forget (const x : Δ[0] ⟶ K),
        altSlice.lift G (altSlice.forget _) h₀ h₁ = 𝟙 _ := by
  obtain ⟨G, v, h₀, h₁, h⟩ := altSlice.exists_lift_eq (𝟙 (altSlice (const x : Δ[0] ⟶ K)))
  obtain rfl : v = altSlice.forget _ := by
    ext Δ z
    refine Eq.trans ?_ (congrArg (fun φ : altSlice (const x : Δ[0] ⟶ K) ⟶ _ =>
      (altSlice.forget (const x : Δ[0] ⟶ K)).app Δ (φ.app Δ z)) h)
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
    exact congrArg (v.app Δ) ((SSet.yonedaEquiv (n := Δ.unop)).apply_symm_apply z).symm
  exact ⟨G, h₀, h₁, h⟩

/-- The slice component of an arrow from `x`, as a map to the slice. -/
theorem exists_slice_component {Z : SSet.{u}} (π : Z ⟶ K) (x : K _⦋0⦌) :
    ∃ κ : (simplexPart (arrowFamily.start π) x : SSet.{u}) ⟶ altSlice (const x : Δ[0] ⟶ K),
      κ ≫ altSlice.forget _ =
        simplexPartFst (arrowFamily.start π) x ≫ arrowFamily.endObject π ≫ π ∧
      ∀ (G : ((Δ[0] : SSet.{u}) ⊗ altSlice (const x : Δ[0] ⟶ K)) ⊗ Δ[1] ⟶ K)
        (v : altSlice (const x : Δ[0] ⟶ K) ⟶ K) (h₀ : ι₀ ≫ G = fst _ _ ≫ (const x : Δ[0] ⟶ K))
        (h₁ : ι₁ ≫ G = snd _ _ ≫ v), altSlice.lift G v h₀ h₁ = 𝟙 _ →
        simplexPartFst (arrowFamily.start π) x ≫ (arrowFamily π).ι ≫ fst _ _ =
          κ ≫ MonoidalClosed.curry
            (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (snd _ _)) (fst _ _) ≫ G) := by
  let W : SSet.{u} := simplexPart (arrowFamily.start π) x
  let GW : ((Δ[0] : SSet.{u}) ⊗ W) ⊗ Δ[1] ⟶ K :=
    lift (snd _ _) (fst _ _ ≫ snd _ _ ≫ simplexPartFst (arrowFamily.start π) x) ≫
      arrowFamily.arrow π
  let vW : W ⟶ K := simplexPartFst (arrowFamily.start π) x ≫ arrowFamily.endObject π ≫ π
  have hGW₀ : ι₀ ≫ GW = fst _ _ ≫ (const x : Δ[0] ⟶ K) := by
    ext Δ ⟨p, w⟩
    refine (show (arrowFamily.start π).app Δ w.1.1 = _ from w.2).trans ?_
    exact congrArg (fun θ => K.map θ x) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  have hGW₁ : ι₁ ≫ GW = snd _ _ ≫ vW := by
    have e : ι₁ ≫ lift (snd _ _) (fst _ _ ≫ snd (Δ[0] : SSet.{u}) W ≫
        simplexPartFst (arrowFamily.start π) x) = (snd (Δ[0] : SSet.{u}) W ≫
          simplexPartFst (arrowFamily.start π) x) ≫
            lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
      rw [comp_lift, comp_lift, ι₁_snd, ι₁_fst_assoc, SSet.comp_const, Category.comp_id]
    simp only [GW, vW]
    rw [reassoc_of% e, arrowFamily.arrow_one]
    rfl
  refine ⟨altSlice.lift GW vW hGW₀ hGW₁, ?_, fun G v h₀ h₁ hG => ?_⟩
  · ext Δ w
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    exact congrArg (vW.app Δ) ((SSet.yonedaEquiv (n := Δ.unop)).apply_symm_apply w)
  obtain ⟨κ, hκ⟩ : ∃ κ, altSlice.lift GW vW hGW₀ hGW₁ = κ := ⟨_, rfl⟩
  rw [hκ]
  have h : altSlice.lift ((Δ[0] ◁ κ) ▷ Δ[1] ≫ G) (κ ≫ v)
      (by rw [ι₀_comp_assoc, h₀, whiskerLeft_fst_assoc])
      (by rw [ι₁_comp_assoc, h₁, whiskerLeft_snd_assoc]) = altSlice.lift GW vW hGW₀ hGW₁ := by
    rw [← altSlice.comp_lift κ G v h₀ h₁, hG, Category.comp_id, hκ]
  obtain ⟨h', -⟩ := altSlice.eq_of_lift_eq h
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left κ,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
  refine Eq.trans ?_ (congrArg (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (snd _ _))
    (fst _ _) ≫ ·) h'.symm)
  rfl

/-- A map to `Z` and to the slice that is a pullback is identified with the arrows from `x`. -/
theorem exists_iso_simplexPart {D Z : SSet.{u}} (π : Z ⟶ K) (x : K _⦋0⦌) (c : D ⟶ Z)
    (β : D ⟶ altSlice (const x : Δ[0] ⟶ K)) (hc : c ≫ π = β ≫ altSlice.forget _)
    (hsep : ∀ (Δ : SimplexCategoryᵒᵖ) (d d' : D.obj Δ),
      c.app Δ d = c.app Δ d' → β.app Δ d = β.app Δ d' → d = d')
    (hex : ∀ (Δ : SimplexCategoryᵒᵖ) (z : Z.obj Δ) (s : (altSlice (const x : Δ[0] ⟶ K)).obj Δ),
      π.app Δ z = (altSlice.forget (const x : Δ[0] ⟶ K)).app Δ s →
        ∃ d, c.app Δ d = z ∧ β.app Δ d = s) :
    ∃ φ : D ⟶ (simplexPart (arrowFamily.start π) x : SSet.{u}),
      IsIso φ ∧ φ ≫ simplexPartFst _ x ≫ arrowFamily.endObject π = c := by
  obtain ⟨G, h₀, h₁, hG⟩ := exists_slice_arrows x
  obtain ⟨κ, hy, hκ⟩ := exists_slice_component π x
  have harr := hκ G _ h₀ h₁ hG
  let y := altSlice.forget (const x : Δ[0] ⟶ K)
  let A : altSlice (const x : Δ[0] ⟶ K) ⟶ (ihom (Δ[1] : SSet.{u})).obj K :=
    MonoidalClosed.curry
      (lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (snd _ _)) (fst _ _) ≫ G)
  have hpt : ∀ {Δ} (a b : (Δ[0] : SSet.{u}).obj Δ), a = b := fun a b =>
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  let φ : D ⟶ (simplexPart (arrowFamily.start π) x : SSet.{u}) :=
    Subcomplex.lift (lift (Subcomplex.lift (lift (β ≫ A) c) (by
      rintro Δ _ ⟨d, rfl⟩
      refine (ev_app_curry _ _ (β.app Δ d)).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ)
        ((_, β.app Δ d) : ((Δ[0] : SSet.{u}) ⊗ altSlice (const x : Δ[0] ⟶ K)).obj Δ)).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hc Δ) d).symm))
      (const (stdSimplex.obj₀Equiv.symm 0))) (by
      rintro Δ _ ⟨d, rfl⟩
      change ((ihom.ev (Δ[1] : SSet.{u})).app K).app Δ
        (endSimplex Δ 0, A.app Δ (β.app Δ d)) = _
      refine (ev_app_curry _ _ (β.app Δ d)).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ Δ)
        ((_, β.app Δ d) : ((Δ[0] : SSet.{u}) ⊗ altSlice (const x : Δ[0] ⟶ K)).obj Δ)).trans ?_
      exact congrArg (fun θ => K.map θ x) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
  have hφ : φ ≫ simplexPartFst (arrowFamily.start π) x ≫ arrowFamily.endObject π = c := rfl
  refine ⟨φ, ?_, hφ⟩
  have hφκ : φ ≫ κ = β := by
    rw [← Category.comp_id (φ ≫ κ), ← Category.comp_id β, ← hG, altSlice.comp_lift,
      altSlice.comp_lift]
    congr 1
    · have e : φ ≫ κ ≫ A = β ≫ A := by
        rw [← harr]
        rfl
      ext Δ ⟨⟨p, d⟩, s⟩
      have e₂ : MonoidalClosed.uncurry (φ ≫ κ ≫ A) = MonoidalClosed.uncurry (β ≫ A) :=
        congrArg (fun f : D ⟶ (ihom (Δ[1] : SSet.{u})).obj K => MonoidalClosed.uncurry f) e
      simp only [A, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at e₂
      have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e₂ Δ)
        ((s, d) : ((Δ[1] : SSet.{u}) ⊗ D).obj Δ)
      rw [hpt p _]
      exact e'
    · rw [Category.assoc, hy, ← hc, ← hφ]
      rfl
  have hbij : ∀ Δ, Function.Bijective (φ.app Δ) := fun Δ => by
    constructor
    · intro d d' h
      refine hsep Δ d d' (congrArg (fun w : (simplexPart (arrowFamily.start π) x :
        SSet.{u}).obj Δ => w.1.1.1.2) h) ?_
      rw [← hφκ]
      exact congrArg (κ.app Δ) h
    · intro w
      obtain ⟨d, hd₁, hd₂⟩ := hex Δ w.1.1.1.2 (κ.app Δ w)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hy Δ) w).symm
      refine ⟨d, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ hd₁)) (hpt _ _))⟩
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app harr Δ) w).symm
      exact congrArg (A.app Δ) hd₂
  have : ∀ Δ, IsIso (φ.app Δ) := fun Δ => (isIso_iff_bijective _).2 (hbij Δ)
  exact NatIso.isIso_of_isIso_app _

/-- Extendability passes along an isomorphism onto a part of the arrows. -/
theorem extends_of_iso {D W Z : SSet.{u}} (φ : D ⟶ W) [IsIso φ] (e : W ⟶ Z) (A : Z.Subcomplex)
    (c : D ⟶ Z) (hc : φ ≫ e = c) (v : Z ⟶ S) {v' : D ⟶ S} (hv : c ≫ v = v')
    (h : Extends q v' (A.preimage c) ⊤) : Extends q (e ≫ v) (A.preimage e) ⊤ := by
  subst hc hv
  refine Extends.of_retract (inv φ) φ (IsIso.inv_hom_id φ) ?_
  rw [Category.assoc] at h
  exact h

open MappingFamily in
/-- The end `1` pulls back to the end `1` along maps of cylinders. -/
theorem top_preimage_cylinderMap {B' K' : SSet.{u}} (r : B ⟶ B') (y : K ⟶ B') (g : K' ⟶ K) :
    (top r y).preimage (cylinderMap r y g) = top r (g ≫ y) := by
  ext Δ d
  rcases eq_inl_or_eq_inr d with ⟨z, rfl⟩ | ⟨k, rfl⟩
  · exact ((congrArg (fun c => c ∈ (top r y).obj Δ) (cylinderMap_app_inl r y g z)).to_iff).trans
      ((inl_mem_top _).trans (inl_mem_top z).symm)
  · refine ((congrArg (fun c => c ∈ (top r y).obj Δ) (cylinderMap_app_inr r y g k)).to_iff).trans ?_
    exact iff_of_false (inr_notMem_top _) (inr_notMem_top _)

/-- Extendability on the part over `x` of the arrows from that on a pullback to the slice. -/
theorem extends_simplexPart_of_pullback {D Z : SSet.{u}} (π : Z ⟶ K) (x : K _⦋0⦌) (c : D ⟶ Z)
    (β : D ⟶ altSlice (const x : Δ[0] ⟶ K)) (hc : c ≫ π = β ≫ altSlice.forget _)
    (hsep : ∀ (Δ : SimplexCategoryᵒᵖ) (d d' : D.obj Δ),
      c.app Δ d = c.app Δ d' → β.app Δ d = β.app Δ d' → d = d')
    (hex : ∀ (Δ : SimplexCategoryᵒᵖ) (z : Z.obj Δ) (s : (altSlice (const x : Δ[0] ⟶ K)).obj Δ),
      π.app Δ z = (altSlice.forget (const x : Δ[0] ⟶ K)).app Δ s →
        ∃ d, c.app Δ d = z ∧ β.app Δ d = s)
    (A : Z.Subcomplex) (v : Z ⟶ S) {v' : D ⟶ S} (hv : c ≫ v = v')
    (h : Extends q v' (A.preimage c) ⊤) :
    Extends q (simplexPartFst (arrowFamily.start π) x ≫ arrowFamily.endObject π ≫ v)
      (A.preimage (simplexPartFst (arrowFamily.start π) x ≫ arrowFamily.endObject π)) ⊤ := by
  obtain ⟨φ, hφ, hφc⟩ := exists_iso_simplexPart π x c β hc hsep hex
  rw [← Category.assoc]
  exact extends_of_iso φ _ A c hφc v hv h

open MappingFamily in
/-- The cylinder criterion on the part over `x` of the arrows into the cylinder. -/
theorem extends_simplexPart_cylinder [Quasicategory S] (hq : IsCoCartesianFibration q)
    {w : K ⟶ S} (r : B ⟶ K) (x : K _⦋0⦌)
    (h : Descends q (altSlice.forget (const x : Δ[0] ⟶ K) ≫ w)
      (toBase r (altSlice.forget (const x : Δ[0] ⟶ K)))) :
    Extends q (simplexPartFst (arrowFamily.start (cylinderBase r (𝟙 K))) x ≫
        arrowFamily.endObject (cylinderBase r (𝟙 K)) ≫ cylinderBase r (𝟙 K) ≫ w)
      ((top r (𝟙 K)).preimage (simplexPartFst (arrowFamily.start (cylinderBase r (𝟙 K))) x ≫
        arrowFamily.endObject (cylinderBase r (𝟙 K)))) ⊤ := by
  have hc := cylinderMap_cylinderBase r (𝟙 K) (altSlice.forget (const x : Δ[0] ⟶ K))
  refine extends_simplexPart_of_pullback _ x _ _ hc (fun _ d d' => eq_of_cylinderMap_eq r _ _ d d')
    (fun _ z s => exists_cylinderMap_eq r _ _ z s) _ _ rfl ?_
  rw [top_preimage_cylinderMap, ← Category.assoc, hc, Category.assoc]
  have hy : ∀ y', y' = altSlice.forget (const x : Δ[0] ⟶ K) →
      Extends q (cylinderBase r y' ≫ altSlice.forget (const x : Δ[0] ⟶ K) ≫ w) (top r y') ⊤ := by
    rintro _ rfl
    exact (descends_iff_extends_top r _ hq _).1 h
  exact hy _ (Category.comp_id _)

open MappingFamily in
/-- Descent along a map from descent along its graph. -/
theorem descends_of_toBase_id [Quasicategory S] (hq : InnerFibration q) {w : K ⟶ S} (r : B ⟶ K)
    (h : Descends q w (toBase r (𝟙 K))) : Descends q w r := by
  obtain ⟨e, he₁, he₂, he⟩ : ∃ e : B ⟶ (family r (𝟙 K) : SSet.{u}),
      e ≫ toFamily r (𝟙 K) = 𝟙 B ∧ toFamily r (𝟙 K) ≫ e = 𝟙 _ ∧ e ≫ toBase r (𝟙 K) = r := by
    refine ⟨Subcomplex.lift (lift (𝟙 B) r) ?_, rfl, ?_, rfl⟩
    · rintro Δ _ ⟨b, rfl⟩
      rfl
    · ext Δ ⟨⟨b, k⟩, hb⟩
      exact Subtype.ext (Prod.ext rfl hb)
  have : IsIso e := ⟨_, he₁, he₂⟩
  have := h.comp (descends_of_isIso (v := toBase r (𝟙 K) ≫ w) hq e)
  rwa [he] at this

open MappingFamily in
/-- **Descent is local on the base**: sections descend along `r : B ⟶ K` if they descend along
its pullbacks to the slices of the quasicategory `K` under its vertices. -/
theorem descends_of_forall_slice [Quasicategory S] [Quasicategory K]
    (hq : IsCoCartesianFibration q) {w : K ⟶ S} (r : B ⟶ K)
    (h : ∀ x : K _⦋0⦌, Descends q (altSlice.forget (const x : Δ[0] ⟶ K) ≫ w)
      (toBase r (altSlice.forget (const x : Δ[0] ⟶ K)))) :
    Descends q w r :=
  descends_of_toBase_id hq.1 r ((descends_iff_extends_top r (𝟙 K) hq w).2
    (Extends.of_forall_under hq _ _ fun x => extends_simplexPart_cylinder hq r x (h x)))

end InfinityCat.MarkedPair
