import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionFunctorSheaf
import Canon.Lemmas.ClassicalLanglands.VectorField.Displacement
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.TorsorFunctions

/-!
# Gluing one combination of commuting derivatives

Let an invertible module `M` on `A × B` have commuting derivatives along an invariant frame over
the members of a cover of `B`. If the differences of these on the overlaps, combined with constant
coefficients, form the coboundary of some functions, the same combination of the derivatives,
corrected by these functions, is a derivative of `M` on all of `A × B`.

## Main results

* `LanglandsSpectral.RankOne.exists_combined_derivative`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral.RankOne

attribute [local instance] sectionsAlgebra

/-- An equation between pulled back sections and a multiple of one pulls back along a further
map.  Stated for any schemes, so that the products at hand are not unfolded. -/
theorem res_pullbackSection_eq_smul {Y₀ Y Z : Scheme.{u}} {a : Y₀ ⟶ Y} {b : Y ⟶ Z} {c : Y₀ ⟶ Z}
    (h : a ≫ b = c) (M : Z.Modules) {U U' : Z.Opens} {W : Y.Opens} (hU : W ≤ b ⁻¹ᵁ U)
    (hU' : W ≤ b ⁻¹ᵁ U') (hle : c ⁻¹ᵁ U ≤ a ⁻¹ᵁ (b ⁻¹ᵁ U))
    (hle' : c ⁻¹ᵁ U' ≤ a ⁻¹ᵁ (b ⁻¹ᵁ U')) (hW : a ⁻¹ᵁ W ≤ c ⁻¹ᵁ U) (hW' : a ⁻¹ᵁ W ≤ c ⁻¹ᵁ U')
    (s : Γ(M, U)) (s' : Γ(M, U')) (r : Γ(Y, W))
    (hr : ((Scheme.Modules.pullback b).obj M).res hU'
        (Scheme.Modules.pullbackSectionHom b M (le_refl (b ⁻¹ᵁ U')) s') =
      r • ((Scheme.Modules.pullback b).obj M).res hU
        (Scheme.Modules.pullbackSectionHom b M (le_refl (b ⁻¹ᵁ U)) s)) :
    ((Scheme.Modules.pullback c).obj M).res hW'
        (Scheme.Modules.pullbackSectionHom c M (le_refl (c ⁻¹ᵁ U')) s') =
      a.app W r • ((Scheme.Modules.pullback c).obj M).res hW
        (Scheme.Modules.pullbackSectionHom c M (le_refl (c ⁻¹ᵁ U)) s) := by
  have e := congrArg (Scheme.Modules.pushApp a (Scheme.Modules.transitionHom h M) W) hr
  rw [Scheme.Modules.app_smul_pushforward,
    Scheme.Modules.pushApp_transitionHom_res h M hU' hle' hW' s',
    Scheme.Modules.pushApp_transitionHom_res h M hU hle hW s] at e
  exact e

variable {k : Type u} [Field k] {A B : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The combination with constant coefficients `t` of the derivations of the lifted frame. -/
def combinedDerivation (F : InvariantFrame A) (T : Over (Spec (CommRingCat.of k)))
    (t : Fin F.rank → k) (W : (A ⊗ T).left.Opens) : Γ((A ⊗ T).left, W) →+ Γ((A ⊗ T).left, W) :=
  ∑ s, (AddMonoidHom.mulLeft (algebraMap k Γ((A ⊗ T).left, W) (t s))).comp
    (globalDerivation (F.lift T s) W)

/-- The combined derivation, evaluated. -/
theorem combinedDerivation_apply (F : InvariantFrame A) (T : Over (Spec (CommRingCat.of k)))
    (t : Fin F.rank → k) (W : (A ⊗ T).left.Opens) (r : Γ((A ⊗ T).left, W)) :
    combinedDerivation F T t W r =
      ∑ s, algebraMap k Γ((A ⊗ T).left, W) (t s) * globalDerivation (F.lift T s) W r := by
  simp [combinedDerivation, AddMonoidHom.finsetSum_apply]

/-- It is a derivation of the structure sheaf. -/
theorem isSheafDerivation_combinedDerivation (F : InvariantFrame A)
    (T : Over (Spec (CommRingCat.of k))) (t : Fin F.rank → k) :
    Scheme.Modules.IsSheafDerivation (combinedDerivation F T t) where
  res {W W'} h r := by
    simp only [combinedDerivation_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun s _ => congrArg₂ _ ?_
      ((isSheafDerivation_globalDerivation (F.lift T s)).res h r)
    exact AlgHom.commutes (restrictSections (A ⊗ T) h) (t s)
  leibniz W r r' := by
    rw [combinedDerivation_apply, combinedDerivation_apply, combinedDerivation_apply,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(isSheafDerivation_globalDerivation (F.lift T s)).leibniz W r r']
    ring

variable [IsCommMonObj A] (F : InvariantFrame A) {M : (A ⊗ B).left.Modules}
  (hM : Scheme.Modules.IsInvertible M) [IsAlgClosed k] [IsAbelianVariety A]

set_option maxHeartbeats 1000000 in
-- the products are slow to unify
/-- Derivatives over a cover whose differences, combined with coefficients `t`, form a coboundary
give a derivative on the whole product along the combination of the frame. -/
theorem exists_combined_derivative {κ : Type u} (U : κ → B.left.Opens) (hcov : ⨆ i, U i = ⊤)
    (a : ∀ i, (connectionFunctor F hM).obj (op (openOver (U i)))) (t : Fin F.rank → k)
    (x : ∀ i, Γ((U i).toScheme, ⊤))
    (hx : ∀ (i j : κ) (c : Fin F.rank → Γ((U i ⊓ U j).toScheme, ⊤)),
      FrameDerivative.translate (restrictDerivatives F hM (openOverHom inf_le_left) (a i)) c =
        restrictDerivatives F hM (openOverHom inf_le_right) (a j) →
      (B.left.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).appTop (x j) =
        (B.left.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).appTop (x i) +
          ∑ s, (U i ⊓ U j).ι.appTop (algebraMap k Γ(B.left, ⊤) (t s)) * c s) :
    ∃ nabla, Scheme.Modules.IsDerivativeAlong (combinedDerivation F B t)
      ((Scheme.Modules.pullback (A ◁ 𝟙 B).left).obj M) nabla := by
  let V := fun l => (Over.map B.hom).obj (openOver (U l))
  let g : ∀ l, V l ⟶ B := fun l => point (openOver (U l))
  have hg : ∀ l, g l ≫ 𝟙 B = g l := fun l => Category.comp_id _
  have : ∀ l, IsOpenImmersion (g l).left := fun l => inferInstanceAs (IsOpenImmersion (U l).ι)
  have hcov' : ⨆ l, (g l).left.opensRange = ⊤ := by
    simpa [g, point, openOver] using hcov
  let G := fun l => (A ◁ g l).left
  have hG : ⨆ l, (G l).opensRange = ⊤ := iSup_opensRange_whiskerLeft g hcov'
  let D' := fun l => combinedDerivation F (V l) t
  have hpull : ∀ {Y Z : Over (Spec (CommRingCat.of k))} (p : Y ⟶ Z) {O : Z.left.Opens}
      {O' : Y.left.Opens} (h : O' ≤ p.left ⁻¹ᵁ O) (r : k),
      p.left.appLE O O' h (algebraMap k Γ(Z.left, O) r) = algebraMap k Γ(Y.left, O') r :=
    fun p _ _ h r => AlgHom.commutes (pullSectionAlgHom p h) r
  have happ : ∀ {Y Z : Over (Spec (CommRingCat.of k))} (p : Y ⟶ Z) (O : Z.left.Opens) (r : k),
      p.left.app O (algebraMap k Γ(Z.left, O) r) = algebraMap k Γ(Y.left, p.left ⁻¹ᵁ O) r :=
    fun p O r => (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE _) _).trans
      (hpull p le_rfl r)
  have hDD : ∀ l (W : (A ⊗ B).left.Opens) (r : Γ((A ⊗ B).left, W)),
      D' l (G l ⁻¹ᵁ W) ((G l).app W r) = (G l).app W (combinedDerivation F B t W r) :=
    fun l W r => by
    simp only [D', combinedDerivation_apply, map_sum, map_mul]
    exact Finset.sum_congr rfl fun s _ => congrArg₂ _ (happ (A ◁ g l) W (t s)).symm
      ((F.isLiftedField_lift B s).app_whiskerLeft (F.isLiftedField_lift (V l) s) (g l) W r)
  -- all generators of `M`, and the corrected combinations on their pullbacks
  let P := Σ O : (A ⊗ B).left.Opens, {e : Γ(M, O) // Scheme.Modules.IsGenerator M e}
  choose c hc using fun l (i : Fin F.rank) (π : P) =>
    exists_eq_smul_pulledSection (y := g l) hM (a l) i π.2.2
  let d : ∀ l (π : P), Γ((A ⊗ V l).left, (A ◁ g l).left ⁻¹ᵁ π.1) := fun l π =>
    ∑ s, algebraMap k _ (t s) * c l s π - pullGlobal _ (x l)
  have hglue : ∀ π : P, ∃ c₀ : Γ((A ⊗ B).left, (A ◁ 𝟙 B).left ⁻¹ᵁ π.1), ∀ l,
      (G l).appLE _ _ (preimage_whiskerLeft_eq (hg l) π.1).le c₀ = d l π := by
    intro π
    refine Scheme.exists_appLE_eq_of_iSup_opensRange G hG
      (fun l => preimage_whiskerLeft_eq (hg l) π.1) (fun l => d l π) fun i j => ?_
    let W := U i ⊓ U j
    let p : openOver W ⟶ openOver (U i) := openOverHom inf_le_left
    let q : openOver W ⟶ openOver (U j) := openOverHom inf_le_right
    let p' := (Over.map B.hom).map p
    let q' := (Over.map B.hom).map q
    let z := point (openOver W)
    have hp : p' ≫ g i = z := map_comp_point p
    have hq : q' ≫ g j = z := map_comp_point q
    have : IsOpenImmersion p'.left :=
      inferInstanceAs (IsOpenImmersion (B.left.homOfLE (inf_le_left : W ≤ U i)))
    refine ⟨_, (A ◁ p').left, (A ◁ q').left, inferInstance, ?_, ?_, fun hle => ?_⟩
    · simp only [G, ← Over.comp_left, ← whiskerLeft_comp, hp, hq]
    · intro y hy
      have : IsOpenImmersion z.left := inferInstanceAs (IsOpenImmersion W.ι)
      change y ∈ Set.range ((A ◁ p').left ≫ (A ◁ g i).left)
      rw [whiskerLeft_comp_left hp]
      change y ∈ (A ◁ z).left.opensRange
      rw [opensRange_whiskerLeft_left]
      simp only [G, opensRange_whiskerLeft_left] at hy
      change (snd A B).left y ∈ W.ι.opensRange
      rw [Scheme.Opens.opensRange_ι]
      exact ⟨(Scheme.Opens.opensRange_ι (U i)).le hy.1, (Scheme.Opens.opensRange_ι (U j)).le hy.2⟩
    · obtain ⟨γ, hγ⟩ := (FrameDerivative.bijective_translate (hM.pullback _)
        (restrictDerivatives F hM p (a i))).2 (restrictDerivatives F hM q (a j))
      have hN := isGenerator_pulledSection (y := z) hM π.2.2
      let O := (A ◁ z).left ⁻¹ᵁ π.1
      have hcoef : ∀ s, (A ◁ q').left.appLE _ O (preimage_le_preimage_whiskerLeft hq π.1)
          (c j s π) = (A ◁ p').left.appLE _ O (preimage_le_preimage_whiskerLeft hp π.1)
            (c i s π) + pullGlobal O (γ s) := fun s => by
        refine eq_of_smul_pulledSection_eq (y := z) hM π.2.2 ?_
        rw [add_smul]
        refine (isPullbackDerivative_restrictDerivatives F hM q (a j) s π.1 π.2.1 π.2.2 _
          (hc j s π)).symm.trans ?_
        rw [← hγ]
        exact (FrameDerivative.translate_apply _ _ _ _ _).trans (congrArg (· + _)
          (isPullbackDerivative_restrictDerivatives F hM p (a i) s π.1 π.2.1 π.2.2 _ (hc i s π)))
      have key : (A ◁ p').left.appLE _ O (preimage_le_preimage_whiskerLeft hp π.1) (d i π) =
          (A ◁ q').left.appLE _ O (preimage_le_preimage_whiskerLeft hq π.1) (d j π) := by
        have hnat : ∀ {Y Z : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Z)
            {O₁ : (A ⊗ Y).left.Opens} {O₂ : (A ⊗ Z).left.Opens} (h : O₁ ≤ (A ◁ f).left ⁻¹ᵁ O₂)
            (r : Γ(Z.left, ⊤)), (A ◁ f).left.appLE O₂ O₁ h (pullGlobal O₂ r) =
              pullGlobal O₁ (f.left.appTop r) := fun {Y Z} f O₁ O₂ h r => by
          have e₁ : (A ◁ f).left ≫ (snd A Z).left = (snd A Y).left ≫ f.left := by
            rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
          change ((snd A Z).left.appLE ⊤ O₂ _ ≫ (A ◁ f).left.appLE O₂ O₁ _) r =
            (f.left.appTop ≫ (snd A Y).left.appLE ⊤ O₁ _) r
          simp only [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, e₁]
          exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _) r).symm
        have hval : ∀ {Y Z : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Z)
            {O₁ : (A ⊗ Y).left.Opens} {O₂ : (A ⊗ Z).left.Opens} (h : O₁ ≤ (A ◁ f).left ⁻¹ᵁ O₂)
            (w : Fin F.rank → Γ((A ⊗ Z).left, O₂)) (r : Γ(Z.left, ⊤)),
            (A ◁ f).left.appLE O₂ O₁ h (∑ s, algebraMap k _ (t s) * w s - pullGlobal O₂ r) =
              ∑ s, algebraMap k _ (t s) * (A ◁ f).left.appLE O₂ O₁ h (w s) -
                pullGlobal O₁ (f.left.appTop r) := fun {Y Z} f O₁ O₂ h w r => by
          simp only [map_sub, map_sum, map_mul, hpull (A ◁ f), hnat]
        have hγx := hx i j γ hγ
        refine (hval p' _ (fun s => c i s π) (x i)).trans
          (Eq.trans ?_ (hval q' _ (fun s => c j s π) (x j)).symm)
        simp only [hcoef, mul_add, Finset.sum_add_distrib]
        have e := congrArg (pullGlobal O) hγx
        simp only [map_add, map_sum, map_mul] at e
        have et : ∀ s, pullGlobal O ((U i ⊓ U j).ι.appTop (algebraMap k Γ(B.left, ⊤) (t s))) =
            algebraMap k _ (t s) := fun s =>
          (congrArg (pullGlobal O) (happ z ⊤ (t s))).trans (hpull (snd A _) _ (t s))
        simp only [et] at e
        change _ - pullGlobal O ((B.left.homOfLE inf_le_left).appTop (x i)) =
          _ - pullGlobal O ((B.left.homOfLE inf_le_right).appTop (x j))
        rw [e]
        ring
      have h := congrArg ((A ⊗ (Over.map B.hom).obj (openOver W)).left.presheaf.map
        (homOfLE (preimage_whiskerLeft_eq hp π.1).ge).op) key
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map,
        Scheme.Hom.appLE_map] at h
      exact h
  choose c₀ hc₀ using hglue
  let N := (Scheme.Modules.pullback (A ◁ 𝟙 B).left).obj M
  let gen : ∀ π : P, Γ(N, (A ◁ 𝟙 B).left ⁻¹ᵁ π.1) := fun π =>
    Scheme.Modules.pullbackSectionHom (A ◁ 𝟙 B).left M le_rfl π.2.1
  have hle : ∀ l (π : P) {W : (A ⊗ B).left.Opens}, W ≤ (A ◁ 𝟙 B).left ⁻¹ᵁ π.1 →
      G l ⁻¹ᵁ W ≤ (A ◁ g l).left ⁻¹ᵁ π.1 := fun l π {W} h =>
    ((G l).preimage_mono h).trans (preimage_whiskerLeft_eq (hg l) π.1).ge
  -- the glued values obey the rule for a change of generator
  obtain ⟨nabla, hnabla, -⟩ := Scheme.Modules.exists_isDerivativeAlong (M := N)
    (isSheafDerivation_combinedDerivation F B t) (fun π : P => (A ◁ 𝟙 B).left ⁻¹ᵁ π.1)
    (fun y => by
      obtain ⟨O, hyO, e, he⟩ := hM.exists_isGenerator ((A ◁ 𝟙 B).left y)
      exact ⟨⟨O, e, he⟩, hyO⟩)
    gen (fun π => isGenerator_pulledSection hM (𝟙 B) π.2.2) c₀ fun π ρ W hπ hρ r hr => by
      refine Scheme.eq_of_app_eq_of_iSup_opensRange G hG fun l => ?_
      have hcmap : ∀ (π : P) (h : W ≤ (A ◁ 𝟙 B).left ⁻¹ᵁ π.1),
          (G l).app W ((A ⊗ B).left.presheaf.map (homOfLE h).op (c₀ π)) =
            (A ⊗ V l).left.presheaf.map (homOfLE (hle l π h)).op (d l π) := fun π h => by
        rw [← hc₀ π l, Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply,
          ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
      simp only [map_add, map_mul, hcmap, ← hDD]
      have h := res_pullbackSection_eq_smul (whiskerLeft_comp_left (A := A) (hg l)) M hπ hρ
        (preimage_whiskerLeft_eq (hg l) π.1).le (preimage_whiskerLeft_eq (hg l) ρ.1).le
        (hle l π hπ) (hle l ρ hρ) π.2.1 ρ.2.1 r hr
      -- the rule for each field, with the functions of the base constant
      have hrule : ∀ s, (A ⊗ V l).left.presheaf.map (homOfLE (hle l ρ hρ)).op (c l s ρ) *
          (G l).app W r = globalDerivation (F.lift (V l) s) _ ((G l).app W r) +
            (G l).app W r * (A ⊗ V l).left.presheaf.map (homOfLE (hle l π hπ)).op (c l s π) :=
        fun s => by
        refine ((isGenerator_pulledSection hM (g l) π.2.2).res (hle l π hπ) _ le_rfl).1 ?_
        simp only [Scheme.Modules.res_self]
        rw [mul_smul, ← h, ← Scheme.Modules.res_smul, ← hc l s ρ,
          ((a l).isDerivativeAlong s).res, h, ((a l).isDerivativeAlong s).smul,
          ← ((a l).isDerivativeAlong s).res, hc l s π, Scheme.Modules.res_smul, smul_smul,
          add_smul]
      have hres : ∀ {O O' : (A ⊗ V l).left.Opens} (h : O' ≤ O) (r : k),
          (A ⊗ V l).left.presheaf.map (homOfLE h).op (algebraMap k _ r) = algebraMap k _ r :=
        fun h r => AlgHom.commutes (restrictSections (A ⊗ V l) h) r
      simp only [d, D', combinedDerivation_apply, map_sub, map_sum, map_mul, hres, map_pullGlobal,
        sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
      rw [← add_sub_assoc, ← Finset.sum_add_distrib]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun s _ => ?_) (mul_comm _ _)
      rw [_root_.mul_assoc, hrule s]
      ring
  exact ⟨nabla, hnabla⟩

end LanglandsSpectral.RankOne

end
