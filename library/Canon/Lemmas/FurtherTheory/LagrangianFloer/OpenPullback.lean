/-
Pull back and restriction of cones of odd cochains.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ConeRestriction
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PullbackGerm

/-!
# Pull back and restriction of cones of odd cochains

Pull back of cones of odd cochains over open sets is compatible with the restriction to smaller ones.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal CochainComplex Topology

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (spaceOverMap stalkComplexMap oddPartNat oddConeNat oddPartNat_ι
  oddPartNat_oddPartMap cochainFunctor)

/-- Maps of cones with equal parts are equal. -/
theorem mappingCone_map_congr {C : Type*} [Category C] [Abelian C] {K L K' L' : CochainComplex C ℤ}
    {φ : K ⟶ L} {φ' : K' ⟶ L'} {a a' : K ⟶ K'} {b b' : L ⟶ L'} (ha : a = a') (hb : b = b')
    (h : φ ≫ b = a ≫ φ') (h' : φ ≫ b' = a' ≫ φ') :
    mappingCone.map φ φ' a b h = mappingCone.map φ φ' a' b' h' := by
  subst ha hb
  rfl

variable {k : Type} [Field k] {U P : TopCat.{0}} {f : U → ℂ} {i : P ⟶ U} {q : Over U} {τ : q ⟶ q}

section Pullback

variable {U' : TopCat.{0}} {G : U' ⟶ U} {q' : Over U'} {τ' : q' ⟶ q'}
  (m : (Over.map G).obj q' ⟶ q) (hm : (Over.map G).map τ' ≫ m = m ≫ τ)

/-- Pull back of restricted odd cochains. -/
theorem oddPartNat_oddPullback {V W : Opens U} (h : V ≤ W) {V' : Opens U'}
    (hV : Set.MapsTo G V' V) (hW : Set.MapsTo G V' W) :
    oddPartNat (cochainsOverRes k h) q τ ≫ oddPullback k hV m hm = oddPullback k hW m hm := by
  rw [← cancel_mono (kernel.ι _)]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (oddPullback_ι k hV m hm)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (oddPartNat_ι _ q τ)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (oddPullback_ι k hW m hm).symm)
  exact congrArg (_ ≫ ·) ((cochainFunctor k).map_comp _ _).symm

/-- Restriction of pulled back odd cochains. -/
theorem oddPullback_oddPartNat {W : Opens U} {V' W' : Opens U'} (h : V' ≤ W')
    (hW : Set.MapsTo G W' W) (hV : Set.MapsTo G V' W) :
    oddPullback k hW m hm ≫ oddPartNat (cochainsOverRes k h) q' τ' = oddPullback k hV m hm := by
  rw [← cancel_mono (kernel.ι _)]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (oddPartNat_ι _ q' τ')).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (oddPullback_ι k hW m hm)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (oddPullback_ι k hV m hm).symm)
  exact congrArg (_ ≫ ·) ((cochainFunctor k).map_comp _ _).symm

variable {f' : U' → ℂ} (hf : ∀ u, f' u = f (G u))

/-- Pull back of restricted cones. -/
theorem coneRes_conePullback {V W : Opens U} (h : V ≤ W) {V' : Opens U'}
    (hV : Set.MapsTo G V' V) (hW : Set.MapsTo G V' W) :
    coneRes k f τ h ≫ logConePullback k hV m hm hf = logConePullback k hW m hm hf := by
  have h₁ := oddPartNat_oddPullback (k := k) m hm h hV hW
  have h₂ := oddPartNat_oddPullback (k := k) (logCoverMap hf m) (logCoverMap_comm hf m hm) h hV hW
  rw [coneRes, oddConeNat, logConePullback, conePullback, ← mappingCone.map_comp]
  exact mappingCone_map_congr h₁ h₂ _ _

/-- Restriction of pulled back cones. -/
theorem conePullback_coneRes {W : Opens U} {V' W' : Opens U'} (h : V' ≤ W')
    (hW : Set.MapsTo G W' W) (hV : Set.MapsTo G V' W) :
    logConePullback k hW m hm hf ≫ coneRes k f' τ' h = logConePullback k hV m hm hf :=
  (mappingCone.map_comp _ _ _ _ _ _ _ _ (oddPartNat_oddPartMap (cochainsOverRes k h) _
    ((logProjection f').naturality τ')).symm).symm.trans
      (mappingCone_map_congr (oddPullback_oddPartNat (k := k) m hm h hW hV)
        (oddPullback_oddPartNat (k := k) (logCoverMap hf m) (logCoverMap_comm hf m hm) h hW hV) _ _)

end Pullback

end FurtherTheory.LagrangianFloer

end
