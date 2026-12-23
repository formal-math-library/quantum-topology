import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.TensorExact
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# Loops of symmetric monoidal functors on tensor products

A homotopy from a symmetric monoidal functor to itself, over pointed finite sets, acts on the
values of the functor in the homotopy category, compatibly with tensor products.  So for a stable
target whose tensor product preserves colimits in each variable it acts on a tensor product by
minus one if it does so on one factor and fixes the other.

## Main results

* `InfinityCat.Operators.exists_monoidalPreadditive`: the tensor product is additive on homotopy
  categories.
* `InfinityCat.Operators.hoNatTrans_app_eq_neg_id`: the action on a tensor product.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace CategoryTheory

/-- A monoidal transformation that is minus one on an object and one on another is minus one on
their tensor product. -/
theorem NatTrans.IsMonoidal.app_eq_neg_id {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]
    {F : C ⥤ D} [F.Monoidal] (θ : F ⟶ F) [θ.IsMonoidal] {a b s : C} (i : s ≅ a ⊗ b)
    (ha : θ.app a = -𝟙 _) (hb : θ.app b = 𝟙 _) : θ.app s = -𝟙 _ := by
  have h : θ.app (a ⊗ b) = -𝟙 _ := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ F a b), NatTrans.IsMonoidal.tensor, ha, hb,
      tensorHom_id, show (-𝟙 (F.obj a)) ▷ F.obj b = -𝟙 _ from
        (MonoidalCategory.tensorRight (F.obj b)).map_neg.trans
          (congrArg _ ((MonoidalCategory.tensorRight (F.obj b)).map_id _))]
    simp
  rw [← cancel_mono (F.map i.hom), ← θ.naturality, h]
  simp

end CategoryTheory

namespace InfinityCat.Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}}

/-- The monoidal homotopy category of a cocomplete stable tensor category is additive, with an
additive tensor product. -/
theorem exists_monoidalPreadditive [UnivLE.{w, u}] (hst : IsStableCategory (underlyingSSet D))
    (hco : SSet.IsCocomplete.{w} (underlyingSSet D))
    (hD : ∀ T, D.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T) :
    letI := hoPreadditive hst
    ∃ (_ : Preadditive (Colours (isOperatorCategory_homotopyIndex D)))
      (_ : MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex D)))
      (L : hoFunctor.obj (underlyingSSet D) ⥤ Colours (isOperatorCategory_homotopyIndex D)),
      L = underlyingToColours D ∧ L.Additive := by
  have := hst.quasicategory
  let _ : HasShift (hoFunctor.obj (underlyingSSet D)) ℤ := suspensionHasShift hst
  let _ : Preadditive (hoFunctor.obj (underlyingSSet D)) := hoPreadditive hst
  have := hasZeroObject_hoFunctor hst.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet D)) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hst n
  let φ := suspensionShiftIso hst
  let _ : Pretriangulated (hoFunctor.obj (underlyingSSet D)) := cofiberPretriangulated hst φ
  obtain ⟨_, _, _, _, _, hm, _, L, _, hL, hLt, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hco hD hst.exists_zero φ fun _ => Iff.rfl
  exact ⟨_, hm, L, hL, inferInstance⟩

variable {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
  {Φ : C.total ⊗ Δ[1] ⟶ D.total} (h₀ : ι₀ ≫ Φ = f) (h₁ : ι₁ ≫ Φ = f)
  (hΦ : Φ ≫ D.proj = fst _ _ ≫ C.proj)

/-- The transformation of homotopy categories of a loop of a symmetric monoidal functor. -/
def loopOperatorTrans : (ofSymMon hf).functor ⟶ (ofSymMon hf).functor :=
  transOfHomotopy Φ h₀ h₁

include hΦ in
/-- The transformation of a loop over pointed finite sets is vertical. -/
theorem map_loopOperatorTrans (a : ((truncation 2).obj C.total).HomotopyCategory) :
    (homotopyIndex D.proj).map ((loopOperatorTrans hf h₀ h₁).app a) =
      eqToHom (((ofSymMon hf).obj_eq a).trans ((ofSymMon hf).obj_eq a).symm) :=
  map_transOfHomotopy Φ h₀ h₁ hΦ a _

/-- The transformation of monoidal homotopy categories of a loop of a symmetric monoidal
functor, monoidal by inference. -/
abbrev loopTrans : colourMap hf ⟶ colourMap hf :=
  colourTrans _ _ (loopOperatorTrans hf h₀ h₁) (map_loopOperatorTrans hf h₀ h₁ hΦ)

variable [Quasicategory (underlyingSSet D)] {Ψ : underlyingSSet C ⊗ Δ[1] ⟶ underlyingSSet D}
  (hΨ : Ψ ≫ (underlying D.proj).ι = (underlying C.proj).ι ▷ Δ[1] ≫ Φ)
  (g₀ : ι₀ ≫ Ψ = underlyingMap f hf.1) (g₁ : ι₁ ≫ Ψ = underlyingMap f hf.1)

include hΨ in
/-- On single objects it is the transformation of the homotopy category. -/
theorem loopTrans_app (x : (underlyingSSet C) _⦋0⦌) :
    (loopTrans hf h₀ h₁ hΦ).app (objColour x) =
      (underlyingToColours D).map ((hoNatTrans Ψ g₀ g₁).app (hoObj x)) := by
  refine Subtype.ext (congrArg (fun e => Truncated.HomotopyCategory.homMk (Edge.toTruncated e))
    (Edge.ext ?_ : homotopyEdge Φ h₀ h₁ x.1 =
      (MapEdge.component Ψ g₀ g₁ x).map (underlying D.proj).ι))
  refine (congrArg SSet.yonedaEquiv ?_ : SSet.yonedaEquiv (lift (SSet.const x.1) (𝟙 _) ≫ Φ) =
    SSet.yonedaEquiv ((lift (SSet.const x) (𝟙 _) ≫ Ψ) ≫ (underlying D.proj).ι))
  rw [Category.assoc, hΨ, lift_whiskerRight_assoc, SSet.const_comp]
  rfl

include hΨ h₀ h₁ hΦ in
/-- **The action of a loop on a tensor product** is minus one if it is minus one on a factor and
the identity on the other. -/
theorem hoNatTrans_app_eq_neg_id [UnivLE.{w, u}] (hst : IsStableCategory (underlyingSSet D))
    (hco : SSet.IsCocomplete.{w} (underlyingSSet D))
    (hD : ∀ T, D.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    {x y t : (underlyingSSet C) _⦋0⦌} (ht : IsTensorOf C.proj ![x.1, y.1] t.1)
    (hx : letI := hoPreadditive hst; (hoNatTrans Ψ g₀ g₁).app (hoObj x) = -𝟙 _)
    (hy : (hoNatTrans Ψ g₀ g₁).app (hoObj y) = 𝟙 _) :
    letI := hoPreadditive hst
    (hoNatTrans Ψ g₀ g₁).app (hoObj t) = -𝟙 _ := by
  let _ := hoPreadditive hst
  obtain ⟨_, _, L, hL, _⟩ := exists_monoidalPreadditive hst hco hD
  obtain ⟨i⟩ := isTensorOf_pair_iff.1 ht
  have hneg (z : (underlyingSSet C) _⦋0⦌) :
      (underlyingToColours D).map (-𝟙 (hoObj ((underlyingMap f hf.1).app _ z))) = -𝟙 _ := by
    have h := (L.map_neg (f := 𝟙 (hoObj ((underlyingMap f hf.1).app _ z)))).trans
      (congrArg _ (L.map_id _))
    subst hL
    exact h
  have key := loopTrans_app hf h₀ h₁ hΦ hΨ g₀ g₁
  refine (underlyingToColours D).map_injective ((key t).symm.trans (Eq.trans ?_ (hneg t).symm))
  exact NatTrans.IsMonoidal.app_eq_neg_id (loopTrans hf h₀ h₁ hΦ) i
    ((key x).trans ((congrArg _ hx).trans (hneg x)))
    ((key y).trans ((congrArg _ hy).trans ((underlyingToColours D).map_id _)))

end InfinityCat.Operators

end
