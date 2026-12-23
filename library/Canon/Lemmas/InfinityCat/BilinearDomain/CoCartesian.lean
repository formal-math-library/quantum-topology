import Canon.Lemmas.InfinityCat.BilinearDomain.Basic
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.ModuleUnit.LiftsOverAlgebra
import Canon.Lemmas.InfinityCat.ModuleUnit.MarkedMaps
import Canon.Lemmas.InfinityCat.ModuleUnit.ModuleHomotopies
import Canon.Lemmas.InfinityCat.Straightening.CylinderFibration

/-!
# The bilinear domain as a coCartesian fibration

Let `(sN, rN)` and `(sM, rM)` be modules over a symmetric monoidal infinity-category `q`.  The
bilinear domain is the base change of the map of `M` to the algebra along that of the first
variable.  So it is a coCartesian fibration over the sets with two marked points, and its
coCartesian edges are the edges with both variables coCartesian.  In particular a map of the
first modules that preserves coCartesian edges gives a map of domains that does.

Only a coCartesian fibration with a map to the algebra that preserves coCartesian edges is used
of the first module.

## Main results

* `InfinityCat.bilinearDomain.isPullback_variables`: the base change.
* `InfinityCat.bilinearDomain.isCoCartesianFibration_toBase`.
* `InfinityCat.bilinearDomain.isCoCartesianEdge_toBase_iff`: the componentwise criterion.
* `InfinityCat.bilinearDomain.isCoCartesianEdge_mapFst`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.bilinearDomain

variable {V N M N' : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {sN' : N' ⟶ NMarked.{u} Unit} {rN' : N' ⟶ V}

/-- What the second variable lies over, from the first. -/
noncomputable def algebraOfFirst (hN : rN ≫ q = sN ≫ NMarked.collapse) :
    pullback sN (NMarked.relabel NMarked.keepFst) ⟶ algebraOverMarked q Unit :=
  pullback.lift (pullback.fst _ _ ≫ rN) (pullback.snd _ _ ≫ NMarked.relabel NMarked.keepSnd) (by
    rw [Category.assoc, hN, pullback.condition_assoc, Category.assoc]
    refine congrArg (pullback.snd _ _ ≫ ·) ?_
    exact congrArg nerveMap ((MarkedFin.relabel_collapse NMarked.keepFst).trans
      (MarkedFin.relabel_collapse NMarked.keepSnd).symm))

/-- The domain is the base change of the map of the second module to the algebra. -/
theorem isPullback_variables (hN : rN ≫ q = sN ≫ NMarked.collapse)
    (hM : IsCommutativeModule q sM rM) :
    IsPullback (sndVar sN rN sM rM)
      (pullback.fst _ _ :
        modulePairs sN rN sM rM ⟶ pullback sN (NMarked.relabel NMarked.keepFst))
      hM.toAlgebraOver (algebraOfFirst hN) := by
  refine IsPullback.mk' ?_ (fun T φ φ' h₁ h₂ => ?_) fun T a b hab => ?_
  · apply pullback.hom_ext
    · simp only [algebraOfFirst, Category.assoc, pullback.lift_fst]
      exact (sndVar_comp_algebra sN rN sM rM).trans (Category.assoc _ _ _)
    · simp only [algebraOfFirst, Category.assoc, pullback.lift_snd]
      exact (sndVar_comp sN rN sM rM).trans (Category.assoc _ _ _)
  · have e₁ := congrArg (· ≫ pullback.fst sN (NMarked.relabel NMarked.keepFst)) h₂
    have e₃ := congrArg (· ≫ pullback.snd sN (NMarked.relabel NMarked.keepFst)) h₂
    simp only [Category.assoc] at e₁ e₃
    exact hom_ext e₁ h₁ e₃
  · have hr : a ≫ rM = b ≫ pullback.fst _ _ ≫ rN :=
      ((congrArg (a ≫ ·) (pullback.lift_fst rM sM hM.comp_eq)).symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst q NMarked.collapse)
          hab).trans ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) (pullback.lift_fst _ _ _))))))
    have hs : a ≫ sM = b ≫ pullback.snd _ _ ≫ NMarked.relabel NMarked.keepSnd :=
      ((congrArg (a ≫ ·) (pullback.lift_snd rM sM hM.comp_eq)).symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd q NMarked.collapse)
          hab).trans ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) (pullback.lift_snd _ _ _))))))
    refine ⟨pair (b ≫ pullback.fst _ _) a (b ≫ pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition, Category.assoc]) (by rw [hs, Category.assoc])
      (by rw [hr, Category.assoc]), pair_sndVar, ?_⟩
    exact pullback.hom_ext ((Category.assoc _ _ _).trans pair_fstVar)
      ((Category.assoc _ _ _).trans pair_toBase)

/-- An edge of the domain with both variables coCartesian is coCartesian. -/
theorem isCoCartesianEdge_of_variables (hN : rN ≫ q = sN ≫ NMarked.collapse)
    (hM : IsCommutativeModule q sM rM) {e : (modulePairs sN rN sM rM) _⦋1⦌}
    (h₁ : IsCoCartesianEdge sN ((fstVar sN rN sM rM).app _ e))
    (h₂ : IsCoCartesianEdge sM ((sndVar sN rN sM rM).app _ e)) :
    IsCoCartesianEdge (toBase sN rN sM rM) e :=
  IsCoCartesianEdge.comp_of_app
    (IsCoCartesianEdge.of_isPullback (isPullback_variables hN hM)
      (hM.isCoCartesianEdge_toAlgebraOver_of_base h₂))
    (IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) h₁)

variable (hNs : rN ≫ q = sN ≫ NMarked.collapse) (hNc : IsCoCartesianFibration sN)
  (hNr : ∀ e : N _⦋1⦌, IsCoCartesianEdge sN e → IsCoCartesianEdge q (rN.app _ e))
  (hM : IsCommutativeModule q sM rM)

include hNs hNc hNr hM

/-- Over a morphism of sets with two marked points there is, from every object over its source,
an edge of the domain with both variables coCartesian. -/
theorem exists_edge_lift_variables (x : (modulePairs sN rN sM rM) _⦋0⦌)
    (f : (NMarked.{u} (Fin 2)) _⦋1⦌)
    (hf : (NMarked.{u} (Fin 2)).δ 1 f = (toBase sN rN sM rM).app _ x) :
    ∃ e : (modulePairs sN rN sM rM) _⦋1⦌, (modulePairs sN rN sM rM).δ 1 e = x ∧
      (toBase sN rN sM rM).app _ e = f ∧ IsCoCartesianEdge sN ((fstVar sN rN sM rM).app _ e) ∧
        IsCoCartesianEdge sM ((sndVar sN rN sM rM).app _ e) := by
  have hN' := IsCoCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback sN (NMarked.relabel NMarked.keepFst)) hNc
  obtain ⟨e₁, h₁, hf₁, he₁⟩ := hN'.2
    ((pullback.fst _ _ :
      modulePairs sN rN sM rM ⟶ pullback sN (NMarked.relabel NMarked.keepFst)).app _ x)
    f hf
  have hco : IsCoCartesianEdge sN
      ((pullback.fst sN (NMarked.relabel NMarked.keepFst)).app _ e₁) :=
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback hNc
      (IsPullback.of_hasPullback _ _) e₁).2 he₁
  obtain ⟨e₂, h₂, hw, -, he₂⟩ := hM.exists_edge_lift ((sndVar sN rN sM rM).app _ x)
    ((algebraOfFirst hNs).app _ e₁) (by
      refine (δ_naturality_apply (algebraOfFirst hNs) 1 e₁).symm.trans ?_
      rw [h₁]
      exact (congrArg (fun φ : modulePairs sN rN sM rM ⟶ _ => φ.app _ x)
        (isPullback_variables hNs hM).w).symm)
    ((congrArg (fun φ : pullback sN (NMarked.relabel NMarked.keepFst) ⟶ V =>
        IsCoCartesianEdge q (φ.app _ e₁))
      (pullback.lift_fst _ _ _)).mpr (hNr _ hco))
  obtain ⟨e, hes, hef⟩ := exists_app_of_isPullback (isPullback_variables hNs hM) e₂ e₁ hw
  refine ⟨e, app_ext_of_isPullback (isPullback_variables hNs hM) ?_ ?_, ?_, ?_, hes ▸ he₂⟩
  · rw [δ_naturality_apply, hes, h₂]
  · rw [δ_naturality_apply, hef, h₁]
  · exact (congrArg (fun z => (pullback.snd sN (NMarked.relabel NMarked.keepFst)).app _ z)
      hef).trans hf₁
  · exact (congrArg (fun z => IsCoCartesianEdge sN
      ((pullback.fst sN (NMarked.relabel NMarked.keepFst)).app _ z)) hef).mpr hco

/-- **The domain is a coCartesian fibration over the sets with two marked points.** -/
theorem isCoCartesianFibration_toBase : IsCoCartesianFibration (toBase sN rN sM rM) := by
  have hN' := IsCoCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback sN (NMarked.relabel NMarked.keepFst)) hNc
  have hi : InnerFibration
      (pullback.fst _ _ :
        modulePairs sN rN sM rM ⟶ pullback sN (NMarked.relabel NMarked.keepFst)) :=
    ⟨MorphismProperty.of_isPullback (isPullback_variables hNs hM)
      hM.isIsofibration.2.2.1.mem⟩
  refine ⟨⟨innerFibrations.comp_mem _ _ hi.mem hN'.1.mem⟩, fun x f hf => ?_⟩
  obtain ⟨e, hx, he, h₁, h₂⟩ := exists_edge_lift_variables hNs hNc hNr hM x f hf
  exact ⟨e, hx, he, isCoCartesianEdge_of_variables hNs hM h₁ h₂⟩

/-- A map over the bases sends every coCartesian edge of the domain to a coCartesian edge as soon
as it does so for those with both variables coCartesian. -/
theorem isCoCartesianEdge_app_of_variables {X S : SSet.{u}} {p : X ⟶ S} {g : NMarked.{u} (Fin 2) ⟶ S}
    (hp : IsCoCartesianFibration p) (φ : modulePairs sN rN sM rM ⟶ X)
    (hφ : φ ≫ p = toBase sN rN sM rM ≫ g)
    (h : ∀ e, IsCoCartesianEdge sN ((fstVar sN rN sM rM).app _ e) →
      IsCoCartesianEdge sM ((sndVar sN rN sM rM).app _ e) → IsCoCartesianEdge p (φ.app _ e))
    {e : (modulePairs sN rN sM rM) _⦋1⦌} (he : IsCoCartesianEdge (toBase sN rN sM rM) e) :
    IsCoCartesianEdge p (φ.app _ e) := by
  obtain ⟨e', hx, hb, h₁, h₂⟩ := exists_edge_lift_variables hNs hNc hNr hM
    ((modulePairs sN rN sM rM).δ 1 e) ((toBase sN rN sM rM).app _ e)
    (δ_naturality_apply (toBase sN rN sM rM) 1 e).symm
  let ψ : modulePairs sN rN sM rM ⟶ pullback p g := pullback.lift φ (toBase sN rN sM rM) hφ
  have hψ : ψ ≫ pullback.snd p g = toBase sN rN sM rM := pullback.lift_snd _ _ _
  have hval : ∀ z, (pullback.fst p g).app (op ⦋1⦌) (ψ.app _ z) = φ.app _ z := fun z =>
    congrArg (fun k : modulePairs sN rN sM rM ⟶ X => k.app (op ⦋1⦌) z)
      (pullback.lift_fst φ (toBase sN rN sM rM) hφ)
  rw [← hval, Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
    (IsPullback.of_hasPullback p g)]
  refine Straightening.isCoCartesianEdge_app_of_same_source
    (isCoCartesianFibration_toBase hNs hNc hNr hM)
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback p g) hp) ψ hψ
    (isCoCartesianEdge_of_variables hNs hM h₁ h₂) he hx hb ?_
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback p g) ?_
  rw [hval]
  exact h e' h₁ h₂

/-- **An edge of the domain is coCartesian exactly when both of its variables are.** -/
theorem isCoCartesianEdge_toBase_iff (e : (modulePairs sN rN sM rM) _⦋1⦌) :
    IsCoCartesianEdge (toBase sN rN sM rM) e ↔
      IsCoCartesianEdge sN ((fstVar sN rN sM rM).app _ e) ∧
        IsCoCartesianEdge sM ((sndVar sN rN sM rM).app _ e) :=
  ⟨fun he => ⟨isCoCartesianEdge_app_of_variables hNs hNc hNr hM hNc _
      (fstVar_comp sN rN sM rM) (fun _ h _ => h) he,
    isCoCartesianEdge_app_of_variables hNs hNc hNr hM hM.isCoCartesianFibration _
      (sndVar_comp sN rN sM rM) (fun _ _ h => h) he⟩,
    fun h => isCoCartesianEdge_of_variables hNs hM h.1 h.2⟩

/-- A map of the first modules that preserves coCartesian edges gives a map of domains that
does. -/
theorem isCoCartesianEdge_mapFst {F : N ⟶ N'} (hs : F ≫ sN' = sN) (hr : F ≫ rN' = rN)
    (hN' : rN' ≫ q = sN' ≫ NMarked.collapse)
    (hF : ∀ e : N _⦋1⦌, IsCoCartesianEdge sN e → IsCoCartesianEdge sN' (F.app _ e))
    {e : (modulePairs sN rN sM rM) _⦋1⦌} (he : IsCoCartesianEdge (toBase sN rN sM rM) e) :
    IsCoCartesianEdge (toBase sN' rN' sM rM) ((mapFst sM rM F hs hr).app _ e) := by
  rw [isCoCartesianEdge_toBase_iff hNs hNc hNr hM] at he
  refine isCoCartesianEdge_of_variables hN' hM ?_ ?_
  · exact (congrArg (fun φ : modulePairs sN rN sM rM ⟶ N' =>
      IsCoCartesianEdge sN' (φ.app _ e)) (mapFst_fstVar sM rM F hs hr)).mpr (hF _ he.1)
  · exact (congrArg (fun φ : modulePairs sN rN sM rM ⟶ M =>
      IsCoCartesianEdge sM (φ.app _ e)) (mapFst_sndVar sM rM F hs hr)).mpr he.2

end InfinityCat.bilinearDomain
