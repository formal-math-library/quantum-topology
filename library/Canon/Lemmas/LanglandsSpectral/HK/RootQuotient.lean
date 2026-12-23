import Canon.LanglandsStatement.StackLine.Operations
import Canon.Lemmas.LanglandsSpectral.HK.RootQuotientAlgebra
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush

/-!
# Pairs of roots with a given product

Let the tensor product of two lines be the inverse image of a third line.  Pairs of roots of the
two lines then map to roots of the third.  Over a given map of products a map of pairs is the
same as a map of the second roots, and every root of the third line at the image of a point is
the product of a pair with any given second root there.

## Main definitions

* `LanglandsSpectral.productTo`

## Main results

* `LanglandsSpectral.rootPairsHom_ext`, `LanglandsSpectral.exists_rootPairsHom`
* `LanglandsSpectral.exists_rootPairs`
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement
open LanglandsStatement.rootPairs (fstRoot sndRoot pointIso homFst homSnd)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- A map of modules semilinear over equal algebras is semilinear. -/
theorem smul_of_transportMap_smul {R R' S S' : CommAlgCat.{u} k} (h : R = R') (h' : S = S')
    {M : ModuleCat.{u} R'} {N : ModuleCat.{u} S'}
    (Φ : transportModule h M →+ transportModule h' N) {g : R ⟶ S} {g' : R' ⟶ S'}
    (hg : g' = eqToHom h.symm ≫ g ≫ eqToHom h') (hΦ : ∀ r x, Φ (r • x) = g.hom r • Φ x)
    (r : R') (x : M) :
    (show N from Φ (show transportModule h M from r • x)) = g'.hom r • (show N from Φ x) := by
  subst h h' hg
  have key : ∀ {T : CommAlgCat.{u} k} (M : ModuleCat.{u} T) (s : T) (y : M),
      (show transportModule (rfl : T = T) M from s • y) =
        s • (show transportModule (rfl : T = T) M from y) := fun M s y =>
    (transportModule_smul_self M s y).symm
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (congrArg Φ (key M r x)).trans ((hΦ r x).trans (transportModule_smul_self N _ _))

variable {Y W : ClassicalPrestack k} {L M : StackLine Y} {L₀ : StackLine W}
  (F : Y.toBasedCategory ⥤ᵇ W.toBasedCategory) (φ : StackLine.Iso (L.tensor M) (L₀.pullback F))

/-- The root of the third line given by the product of a pair. -/
abbrev productTo : (rootPairs L M).toBasedCategory ⥤ᵇ (squareRootGerbe L₀).toBasedCategory :=
  (squareRootGerbeTensor L M).comp (squareRootGerbeMap F φ)

/-- A root of the third line that is the product of a pair. -/
abbrev productPoint (P : (rootPairs L M).obj) : SquareRootPoint L₀ := (productTo F φ).obj P

/-- The pairing of a product in terms of the pairings of the factors. -/
theorem productPoint_square (P : (rootPairs L M).obj)
    (u v : (fstRoot P).root ⊗[Y.p.obj (fstRoot P).point]
      transportModule (rootPairs.base_eq P) (sndRoot P).root) :
    (productPoint F φ P).square u v = φ.app (fstRoot P).point (rootPairs.squareMap P (u ⊗ₜ v)) :=
  rfl

variable {F φ}

/-- The carried pairing commutes with morphisms of pairs. -/
theorem map_sndSquare {P Q : (rootPairs L M).obj} (χ : (fstRoot P).point ⟶ (fstRoot Q).point)
    (n : sndRoot P ⟶ sndRoot Q) (hw : χ ≫ (pointIso Q).hom = (pointIso P).hom ≫ n.point)
    (c c' : (sndRoot P).root) :
    M.map χ (rootPairs.sndSquare P c c') =
      rootPairs.sndSquare Q (n.root c) (n.root c') := by
  change M.map χ (M.map (pointIso P).inv ((sndRoot P).square c c')) =
    M.map (pointIso Q).inv ((sndRoot Q).square (n.root c) (n.root c'))
  have w : (pointIso P).inv ≫ χ = n.point ≫ (pointIso Q).inv :=
    (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 hw).trans (Category.assoc _ _ _))
  rw [← n.map_square, ← M.map_comp, ← M.map_comp, w]

/-- **A map of pairs over a map of products is determined by its second component.** -/
theorem rootPairsHom_ext {P Q : (rootPairs L M).obj} {ψ ψ' : P ⟶ Q} (h₂ : homSnd ψ = homSnd ψ')
    {P' : SquareRootPoint L₀} (m : P' ⟶ productPoint F φ P)
    (hm : m ≫ (productTo F φ).map ψ = m ≫ (productTo F φ).map ψ') : ψ = ψ' := by
  have hp : (homFst ψ).point = (homFst ψ').point := by
    rw [← cancel_mono (pointIso Q).hom, rootPairs.comp_pointIso, rootPairs.comp_pointIso, h₂]
  refine ClassicalPrestack.FiberProductPoint.Hom.ext ?_ h₂
  refine SquareRootPoint.Hom.ext hp ?_
  have hroot : ((productTo F φ).map ψ : productPoint F φ P ⟶ _).root =
      ((productTo F φ).map ψ' : productPoint F φ P ⟶ _).root := by
    let Ψ : productPoint F φ P ⟶ productPoint F φ Q := (productTo F φ).map ψ
    let Ψ' : productPoint F φ P ⟶ productPoint F φ Q := (productTo F φ).map ψ'
    have hΨ : Ψ'.point = Ψ.point := congrArg F.map hp.symm
    refine semilinear_ext (τ := (W.p.map Ψ.point).hom.toRingHom) m.span_range_root
      Ψ.root_smul (fun a y => hΨ ▸ Ψ'.root_smul a y) ?_
    rintro _ ⟨x, rfl⟩
    exact congrArg (fun z : P' ⟶ productPoint F φ Q => z.root x) hm
  refine AddMonoidHom.ext fun a => ?_
  have := invertible_transportModule (rootPairs.base_eq Q) (sndRoot Q).root
  refine eq_of_tmul_eq_tmul (R := Y.p.obj (fstRoot Q).point)
    (span_transportModule_eq_top (rootPairs.base_eq Q) _ (homSnd ψ).span_range_root)
    (fun y hy => ?_)
  obtain ⟨c, rfl⟩ := hy
  have h := DFunLike.congr_fun hroot
    (show (productPoint F φ P).root from a ⊗ₜ[Y.p.obj (fstRoot P).point]
      (show transportModule (rootPairs.base_eq P) (sndRoot P).root from c))
  refine Eq.trans (show _ = _ from h) ?_
  rw [h₂]
  rfl

/-- **A map of second roots gives a map of pairs over any map of products.** -/
theorem exists_rootPairsHom {P Q : (rootPairs L M).obj}
    (χ : (fstRoot P).point ⟶ (fstRoot Q).point) (n : sndRoot P ⟶ sndRoot Q)
    (hw : χ ≫ (pointIso Q).hom = (pointIso P).hom ≫ n.point) {P' : SquareRootPoint L₀}
    (m : P' ⟶ productPoint F φ P) (m' : P' ⟶ productPoint F φ Q)
    (hpt : m.point ≫ F.map χ = m'.point) :
    ∃ ψ : P ⟶ Q, (homFst ψ).point = χ ∧ homSnd ψ = n ∧ m ≫ (productTo F φ).map ψ = m' := by
  let RP := Y.p.obj (fstRoot P).point
  let RQ := Y.p.obj (fstRoot Q).point
  let NP := (fstRoot P).root ⊗[RP] transportModule (rootPairs.base_eq P) (sndRoot P).root
  let NQ := (fstRoot Q).root ⊗[RQ] transportModule (rootPairs.base_eq Q) (sndRoot Q).root
  let τ : W.p.obj (productPoint F φ P).point →+* W.p.obj (productPoint F φ Q).point :=
    (W.p.map (F.map χ)).hom.toRingHom
  have hσ : ∀ r, (W.p.map m'.point).hom r = τ ((W.p.map m.point).hom r) := fun r => by
    rw [← hpt, W.p.map_comp]
    rfl
  obtain ⟨Θ₀, ⟨hΘ₀, hΘm⟩, -⟩ := existsUnique_semilinear_factor
    (σ := (W.p.map m.point).hom.toRingHom) (τ := τ) m.root m.root_smul m.span_range_root m'.root
    (fun r x => (m'.root_smul r x).trans (congrArg (· • m'.root x) (hσ r)))
  let Φ : NP →+ NQ := Θ₀
  have hΦ : ∀ (r : RP) (z : NP), Φ (r • z) = (Y.p.map χ).hom.toRingHom r • Φ z := fun r z =>
    smul_of_transportMap_smul (F.w_obj (fstRoot P).point) (F.w_obj (fstRoot Q).point) Θ₀
      (g' := Y.p.map χ) (map_eq_conj F χ) hΘ₀ r z
  let g := transportMap (rootPairs.base_eq P) (rootPairs.base_eq Q) n.root
  have hn : Y.p.map n.point = eqToHom (rootPairs.base_eq P).symm ≫ Y.p.map χ ≫
      eqToHom (rootPairs.base_eq Q) := by
    have hQ : Y.p.map (pointIso Q).hom = eqToHom (rootPairs.base_eq Q) := by
      have := rootPairs.map_inv Q
      rw [← cancel_mono (Y.p.map (pointIso Q).inv), ← Y.p.map_comp, Iso.hom_inv_id, this]
      simp
    rw [← hQ, ← Y.p.map_comp, hw, Y.p.map_comp, ← rootPairs.map_inv P, ← Y.p.map_comp_assoc,
      Iso.inv_hom_id, Y.p.map_id, Category.id_comp]
  have hg := transportMap_smul (rootPairs.base_eq P) (rootPairs.base_eq Q) n.root hn n.root_smul
  have := invertible_transportModule (rootPairs.base_eq P) (sndRoot P).root
  have := invertible_transportModule (rootPairs.base_eq Q) (sndRoot Q).root
  obtain ⟨f, hf, hfg⟩ := exists_left_factor (σ := (Y.p.map χ).hom.toRingHom) g hg
    (span_transportModule_eq_top (rootPairs.base_eq Q) _ n.span_range_root) Φ hΦ
  have hsq₀ : ∀ u v : (productPoint F φ P).root,
      L₀.map (F.map χ) ((productPoint F φ P).square u v) =
        (productPoint F φ Q).square (Θ₀ u) (Θ₀ v) := by
    intro u v
    have hu : u ∈ Submodule.span _ (Set.range m.root) := m.span_range_root ▸ Submodule.mem_top
    have hv : v ∈ Submodule.span _ (Set.range m.root) := m.span_range_root ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨y, rfl⟩ := hv
        rw [hΘm, hΘm, ← m.map_square, ← m'.map_square, ← hpt, L₀.map_comp]
        rfl
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, ha, hb]
      | smul r a _ ha => simp only [map_smul, hΘ₀, L₀.map_smul, ha]; rfl
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, hΘ₀, L₀.map_smul, ha]; rfl
  have hsq : ∀ u v : NP, (L.tensor M).map χ (rootPairs.squareMap P (u ⊗ₜ v)) =
      rootPairs.squareMap Q (Φ u ⊗ₜ Φ v) := fun u v => by
    refine (φ.app (fstRoot Q).point).injective ((φ.naturality χ _).trans ?_)
    exact hsq₀ u v
  have hfsq : ∀ a a', L.map χ ((fstRoot P).square a a') = (fstRoot Q).square (f a) (f a') := by
    intro a a'
    refine eq_of_tmul_eq_tmul (R := RQ) (M.span_range_map χ) ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨t, rfl⟩ := rootPairs.sndSquare_surjective P w
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, tmul_add, tmul_add, hx, hy]
    | tmul c c' =>
      have h := hsq (a ⊗ₜ[RP] c) (a' ⊗ₜ[RP] c')
      rw [← hfg, ← hfg] at h
      rw [lift.tmul]
      refine h.trans ?_
      rw [map_sndSquare χ n hw c c']
      rfl
  obtain ⟨μ, hμp, hμr⟩ := exists_squareRootPoint_hom (P := fstRoot P) (Q := fstRoot Q) χ f hf hfsq
  let ψ : P ⟶ Q :=
    { fst := μ
      snd := n
      w := (congrArg (· ≫ (pointIso Q).hom) hμp).trans hw }
  refine ⟨ψ, hμp, rfl, SquareRootPoint.Hom.ext ?_ (AddMonoidHom.ext fun x => ?_)⟩
  · exact (congrArg (fun z => m.point ≫ F.map z) hμp).trans hpt
  · refine Eq.trans ?_ (hΘm x)
    have key : ∀ z : NP, rootPairs.productRoot ψ z = Φ z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a c =>
        refine Eq.trans ?_ (hfg a c)
        change μ.root a ⊗ₜ[RQ] g c = f a ⊗ₜ[RQ] g c
        rw [hμr]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    exact key (m.root x)

/-- The pair of a root of the first line and one of the second at one point. -/
abbrev pairOf {h : Y.obj} (Q₁ : SquareRootPoint L) (Q₂ : SquareRootPoint M) (e₁ : Q₁.point = h)
    (e₂ : Q₂.point = h) : (rootPairs L M).obj where
  fst := Q₁
  snd := Q₂
  iso := eqToIso (e₁.trans e₂.symm)
  isHomLift := by
    obtain ⟨p₁, N₁, i₁, s₁, t₁⟩ := Q₁
    obtain ⟨p₂, N₂, i₂, s₂, t₂⟩ := Q₂
    obtain rfl : p₁ = h := e₁
    obtain rfl : p₂ = p₁ := e₂
    exact IsHomLift.id rfl

variable (F φ)

/-- **Every root of the third line at the image of a point is the product of a pair** with any
given second root there. -/
theorem exists_rootPairs (Q₂ : SquareRootPoint M) (P' : SquareRootPoint L₀)
    (ν : P'.point ⟶ F.obj Q₂.point) :
    ∃ P : (rootPairs L M).obj, ∃ hs : sndRoot P = Q₂,
      ∃ (hf : (fstRoot P).point = Q₂.point) (m : P' ⟶ productPoint F φ P),
        (pointIso P).hom = eqToHom (hf.trans (congrArg SquareRootPoint.point hs).symm) ∧
          m.point ≫ F.map (eqToHom hf) = ν := by
  let h := Q₂.point
  let R := Y.p.obj h
  have e : W.p.obj (F.obj h) = R := F.w_obj h
  obtain ⟨NA, hNA, sqA, hsA, mA, hmA⟩ := exists_squareRootPoint_push P' ν
  let N₂ := transportModule (rfl : R = R) Q₂.root
  have : Module.Invertible R N₂ := invertible_transportModule _ _
  let carry : M.module h →ₗ[R] transportModule (rfl : R = R) (M.module h) :=
    { toFun := fun z => z
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => (transportModule_smul_self (M.module h) r z).symm }
  let sq₂ : N₂ →ₗ[R] N₂ →ₗ[R] M.module h := transportPairing rfl (Q₂.square.compr₂ carry)
  have hs₂ : Function.Surjective (TensorProduct.lift sq₂) :=
    transportPairing_surjective _ _ fun z => by
      obtain ⟨w, hw⟩ := Q₂.square_surjective z
      refine ⟨w, ?_⟩
      rw [show TensorProduct.lift (Q₂.square.compr₂ carry) =
        carry ∘ₗ TensorProduct.lift Q₂.square from TensorProduct.ext' fun _ _ => rfl]
      exact hw
  let NP := transportModule e.symm NA
  have : Module.Invertible R NP := invertible_transportModule _ _
  have hpull : Module.Invertible R ((L₀.pullback F).module h) := (L₀.pullback F).invertible h
  let toPull : L₀.module (F.obj h) →ₗ[W.p.obj (F.obj h)]
      transportModule e ((L₀.pullback F).module h) :=
    { toFun := fun z => z
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => by
        change r • z = (eqToHom e.symm).hom ((eqToHom e).hom r) • z
        rw [← CommAlgCat.comp_apply, eqToHom_trans, eqToHom_refl]
        rfl }
  let sqP : NP →ₗ[R] NP →ₗ[R] (L.tensor M).module h :=
    (transportPairing e.symm (sqA.compr₂ toPull)).compr₂ (φ.app h).symm.toLinearMap
  have hsP : Function.Surjective (TensorProduct.lift sqP) := fun z => by
    obtain ⟨w, hw⟩ := transportPairing_surjective e.symm (sqA.compr₂ toPull) (fun y => by
      obtain ⟨w, hw⟩ := hsA y
      refine ⟨w, ?_⟩
      rw [show TensorProduct.lift (sqA.compr₂ toPull) = toPull ∘ₗ TensorProduct.lift sqA from
        TensorProduct.ext' fun _ _ => rfl]
      exact hw) (φ.app h z)
    refine ⟨w, ?_⟩
    rw [show TensorProduct.lift sqP = (φ.app h).symm.toLinearMap ∘ₗ
      TensorProduct.lift (transportPairing e.symm (sqA.compr₂ toPull)) from
        TensorProduct.ext' fun _ _ => rfl, LinearMap.comp_apply, hw]
    exact (φ.app h).symm_apply_apply z
  obtain ⟨N, hN, sq, hsq, j, hj⟩ :=
    exists_root_quotient (L := L.module h) (M := M.module h) sq₂ hs₂ sqP hsP
  let Q₁ : SquareRootPoint L := ⟨h, N, hN, sq, hsq⟩
  let P : (rootPairs L M).obj := pairOf (h := h) Q₁ Q₂ rfl rfl
  have hsnd : rootPairs.sndSquare P = sq₂ :=
    LinearMap.ext fun c => LinearMap.ext fun d => M.map_id _ _
  let jA : NA →+ (productPoint F φ P).root := j.toAddMonoidHom
  have hjA : ∀ (r : W.p.obj (F.obj h)) (x : NA),
      jA (r • x) = (W.p.map (𝟙 (F.obj h))).hom r • jA x := fun r x => by
    rw [W.p.map_id]
    have h₁ : (show NP from r • x) = (eqToHom e).hom r • (show NP from x) := by
      change r • x = (eqToHom e.symm).hom ((eqToHom e).hom r) • x
      rw [← CommAlgCat.comp_apply, eqToHom_trans, eqToHom_refl]
      rfl
    refine (congrArg j h₁).trans ((j.map_smul _ _).trans ?_)
    rfl
  have hjsq : ∀ x y, L₀.map (𝟙 (F.obj h)) (sqA x y) =
      (productPoint F φ P).square (jA x) (jA y) := fun x y => by
    rw [L₀.map_id, productPoint_square]
    refine ((φ.app h).apply_symm_apply _).symm.trans (congrArg (φ.app h) ?_)
    refine (hj x y).symm.trans ?_
    unfold rootPairs.squareMap
    rw [hsnd]
    rfl
  obtain ⟨μ, hμ, -⟩ := exists_squareRootPoint_hom
    (P := (⟨F.obj h, NA, hNA, sqA, hsA⟩ : SquareRootPoint L₀)) (Q := productPoint F φ P)
    (𝟙 (F.obj h)) jA hjA hjsq
  refine ⟨P, rfl, rfl, mA ≫ μ, rfl, ?_⟩
  change (mA.point ≫ μ.point) ≫ F.map (eqToHom rfl) = ν
  rw [hμ, hmA, eqToHom_refl, F.map_id, Category.comp_id]
  exact Category.comp_id ν

end LanglandsSpectral
