/-
The class maps and the counts of a middle complex glued to the models of `A⁺ₛ`.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.LabelGlue
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ClassModel

/-!
# The glued middle complex and its class maps

Let every label of a middle complex have a map over `F₂[U]` to the knot complex of level at most
the label, bijective on the homology of the hook on a window and bijective onto the hook off it.
Replacing each label of the window by the model of `A⁺ₛ` through the factor of its map gives a
complex whose labels all have maps bijective onto the hook, with a chain map to it bijective on
hat homology after which the coefficients at `w` and at `z` are those of the given maps.

## Main definitions

* `KnotFloer.SurgeryFormula.windowCounts`: the counts of the factors.
* `KnotFloer.SurgeryFormula.classCounts`, `KnotFloer.SurgeryFormula.gluedClassCounts`: the
  coefficients of the maps of all labels, before and after the gluing.
* `KnotFloer.SurgeryFormula.gluedImage`: the map of a glued generator.

## Main results

* `KnotFloer.SurgeryFormula.convolve_glueMap_windowCounts_comm`: the chain map.
* `KnotFloer.SurgeryFormula.isHatBijective_glueMap_windowCounts`: bijective on hat homology.
* `KnotFloer.SurgeryFormula.convolve_glueMap_classCounts`: the coefficients after it.
* `KnotFloer.SurgeryFormula.exists_gluedClassMaps`: the class maps of the glued labels.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {X G G₀ : Type} {C : KnotComplex G} {s : ℤ → ℤ} {lab : X → ℤ} {W : Finset ℤ}

variable (C s) in
/-- The counts of the factor of the map of each label. -/
def windowCounts (Ψ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU)) (x : X) : G → ℤ → ZMod 2 :=
  coeffCounts (hookFactor C.alexander (s (lab x)) (Ψ (lab x))) (Equiv.refl G) (fun _ => 0) ⟨x, rfl⟩

/-- The coefficients of the maps of all labels, read with an offset on each label. -/
def classCounts (Ψ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU)) (e₀ : G₀ ≃ G)
    (e : ℤ → G → ℤ) (x : X) : G₀ → ℤ → ZMod 2 :=
  coeffCounts (Ψ (lab x)) e₀ (e (lab x)) ⟨x, rfl⟩

variable (C s W) in
/-- The same for the glued labels: on the window the coefficients of the inclusions. -/
def gluedClassCounts (Ψ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU)) (e₀ : G₀ ≃ G)
    (e : ℤ → G → ℤ) : GluedLabels lab W G → G₀ → ℤ → ZMod 2 :=
  Sum.elim (fun x => classCounts Ψ e₀ e x.1) fun p =>
    coeffCounts (hookInclusion C.alexander (s p.1)) e₀ (e p.1) p.2

variable (C s W) in
/-- The image of a glued generator under the map of its label. -/
def gluedImage (Ψ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU)) :
    GluedLabels lab W G → G →₀ FU :=
  Sum.elim (fun x => Ψ (lab x.1) (single ⟨x.1, rfl⟩ 1)) fun p =>
    hookInclusion C.alexander (s p.1) (single p.2 1)

/-- A class map carried along a bijection of generators. -/
theorem exists_classMap_congr {X' X'' : Type} {s' : ℤ} (e : X' ≃ X'')
    {f : (X'' →₀ FU) →ₗ[FU] (G →₀ FU)} {δ : (X'' →₀ FU) →ₗ[FU] (X'' →₀ FU)}
    {c : X'' → X'' → ℤ → ZMod 2} (hf : HasLevelLE f C.alexander s')
    (hhook : Function.Bijective (hookPart f C.alexander s'))
    (hδ : ∀ x y (j : ℕ), c x y j = (δ (single x 1) y).coeff (single 0 j))
    (hfd : f ∘ₗ δ = C.differential ∘ₗ f) :
    ∃ (f' : (X' →₀ FU) →ₗ[FU] (G →₀ FU)) (δ' : (X' →₀ FU) →ₗ[FU] (X' →₀ FU)),
      HasLevelLE f' C.alexander s' ∧ Function.Bijective (hookPart f' C.alexander s') ∧
      (∀ x y (j : ℕ), c (e x) (e y) j = (δ' (single x 1) y).coeff (single 0 j)) ∧
      f' ∘ₗ δ' = C.differential ∘ₗ f' ∧ ∀ x, f' (single x 1) = f (single (e x) 1) := by
  set E : (X' →₀ FU) ≃ₗ[FU] (X'' →₀ FU) := Finsupp.domLCongr e
  have hE : ∀ x, E (single x 1) = single (e x) 1 := fun x => Finsupp.domLCongr_single e x 1
  refine ⟨f ∘ₗ E.toLinearMap, E.symm.toLinearMap ∘ₗ δ ∘ₗ E.toLinearMap, fun x v μ hμ => ?_, ?_,
    fun x y j => ?_, ?_, fun x => by rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hE]⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hE] at hμ
    exact hf _ v μ hμ
  · rw [show hookPart (f ∘ₗ E.toLinearMap) C.alexander s' =
        hookPart f C.alexander s' ∘ₗ (Finsupp.domLCongr e : _ ≃ₗ[ZMod 2] _).toLinearMap from
      Counts.ext_entries fun x v => by
        rw [hookPart_single, LinearMap.comp_apply, LinearEquiv.coe_coe, hE, LinearMap.comp_apply,
          LinearEquiv.coe_coe, Finsupp.domLCongr_single, hookPart_single]]
    exact hhook.comp (LinearEquiv.bijective _)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, hE,
      show E.symm (δ (single (e x) 1)) y = δ (single (e x) 1) (e y) by
        simp [E, Finsupp.equivMapDomain_apply]]
    exact hδ _ _ j
  · refine LinearMap.ext fun u => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun hfd (E u)

variable [Finite X] [Finite G] {Ψ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU)}
  {b : X → X → ℤ → ZMod 2} {δ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] ({x // lab x = k} →₀ FU)}

/-- **The chain map to the glued complex.** -/
theorem convolve_glueMap_windowCounts_comm (hb : ∀ x y n, b x y n ≠ 0 → lab x = lab y)
    (hneg : ∀ x y n, n < 0 → b x y n = 0)
    (hlev : ∀ k ∈ W, HasLevelLE (Ψ k) C.alexander (s k))
    (hδ : ∀ k ∈ W, ∀ (x y : {x // lab x = k}) (j : ℕ),
      b x y j = (δ k (single x 1) y).coeff (single 0 j))
    (hfd : ∀ k ∈ W, Ψ k ∘ₗ δ k = C.differential ∘ₗ Ψ k) (x : X)
    (q : GluedLabels lab W G) (n : ℤ) :
    convolve b (glueMap lab W (windowCounts C s Ψ)) x q n =
      convolve (glueMap lab W (windowCounts C s Ψ)) (gluedCoeff lab W b fun k =>
        coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0) x q n := by
  refine convolve_glueMap_comm hb (fun x hx v n => ?_) x q n
  have hkeep : KeepsClass (Subtype.val : {z // lab z = lab x} → X) Subtype.val b :=
    fun z w i h => ⟨⟨w, (hb _ w i h).symm.trans z.2⟩, rfl⟩
  refine ((convolve_comapCoeff (μ := fun v : G => v) Subtype.val_injective (windowCounts C s Ψ)
    hkeep ⟨x, rfl⟩ v n).symm.trans ?_).trans (convolve_hookFactor_comm (hlev _ hx)
      (c := fun y z : {z // lab z = lab x} => b y z) (fun y z => hneg y z) (hδ _ hx) (hfd _ hx)
      ⟨x, rfl⟩ v n)
  refine finsum_congr fun z => Finset.sum_congr rfl fun i _ => congrArg _ ?_
  obtain ⟨z, hz⟩ := z
  have key : ∀ (k : ℤ) (hz : lab z = k),
      coeffCounts (hookFactor C.alexander (s (lab z)) (Ψ (lab z))) (Equiv.refl G) (fun _ => 0)
          ⟨z, rfl⟩ v (n - i) =
        coeffCounts (hookFactor C.alexander (s k) (Ψ k)) (Equiv.refl G) (fun _ => 0)
          ⟨z, hz⟩ v (n - i) := by
    rintro k rfl
    rfl
  exact key _ hz

/-- **It is bijective on hat homology** when the maps of the window are on that of the hook. -/
theorem isHatBijective_glueMap_windowCounts (hb : ∀ x y n, b x y n ≠ 0 → lab x = lab y)
    (hneg : ∀ x y n, n < 0 → b x y n = 0)
    (hlev : ∀ k ∈ W, HasLevelLE (Ψ k) C.alexander (s k))
    (hδ : ∀ k ∈ W, ∀ (x y : {x // lab x = k}) (j : ℕ),
      b x y j = (δ k (single x 1) y).coeff (single 0 j))
    (hfd : ∀ k ∈ W, Ψ k ∘ₗ δ k = C.differential ∘ₗ Ψ k)
    (hhom : ∀ k (hk : k ∈ W), Function.Bijective (homologyMap (hookPart (Ψ k) C.alexander (s k))
      (hookPart_comm (hlev k hk) (hfd k hk)))) :
    IsHatBijective b (gluedCoeff lab W b fun k =>
        coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0)
      (glueMap lab W (windowCounts C s Ψ)) := by
  refine isHatBijective_glueMap hb fun k hk => ?_
  rw [show (fun x : {x // lab x = k} => windowCounts C s Ψ x) =
      coeffCounts (hookFactor C.alexander (s k) (Ψ k)) (Equiv.refl G) fun _ => 0 from
    funext fun ⟨x, hx⟩ => by subst hx; rfl]
  exact isHatBijective_hookFactor (hlev k hk) (fun x y => hneg x y) (hδ k hk) (hfd k hk)
    (hhom k hk)

/-- **The coefficients after the chain map** are those of the given maps, for any offsets at most
those of the hook. -/
theorem convolve_glueMap_classCounts (e₀ : G₀ ≃ G) {e : ℤ → G → ℤ}
    (hlev : ∀ k ∈ W, HasLevelLE (Ψ k) C.alexander (s k))
    (he : ∀ k ∈ W, ∀ v, e k v ≤ ((C.alexander v - s k).toNat : ℤ)) (x : X) (y : G₀) {n : ℤ}
    (hn : 0 ≤ n) :
    convolve (glueMap lab W (windowCounts C s Ψ)) (gluedClassCounts C s W Ψ e₀ e) x y n =
      classCounts Ψ e₀ e x y n := by
  by_cases hx : lab x ∈ W
  · rw [convolve_glueMap_of_mem x hx]
    exact convolve_hookFactor_hookInclusion (hlev _ hx) e₀ (he _ hx) ⟨x, rfl⟩ y n
  · rw [convolve_glueMap_of_notMem x hx y hn]
    rfl

omit [Finite X] [Finite G] in
/-- **The class maps of the glued labels.**  Each label of a set where the given maps have level
at most the label and are bijective onto the hook off the window has such a map with the images
`gluedImage`, with counts the glued differential, and with the coefficients
`gluedClassCounts`. -/
theorem exists_gluedClassMaps (K : Set ℤ)
    (hlev : ∀ k ∈ K, k ∉ W → HasLevelLE (Ψ k) C.alexander (s k))
    (hhook : ∀ k ∈ K, k ∉ W → Function.Bijective (hookPart (Ψ k) C.alexander (s k)))
    (hδ : ∀ k ∈ K, k ∉ W → ∀ (x y : {x // lab x = k}) (j : ℕ),
      b x y j = (δ k (single x 1) y).coeff (single 0 j))
    (hfd : ∀ k ∈ K, k ∉ W → Ψ k ∘ₗ δ k = C.differential ∘ₗ Ψ k) :
    ∃ (f : ∀ k, ({p // gluedLabel lab W (G := G) p = k} →₀ FU) →ₗ[FU] (G →₀ FU))
      (δ' : ∀ k, ({p // gluedLabel lab W (G := G) p = k} →₀ FU) →ₗ[FU]
        ({p // gluedLabel lab W (G := G) p = k} →₀ FU)),
      ∀ k ∈ K, HasLevelLE (f k) C.alexander (s k) ∧
        Function.Bijective (hookPart (f k) C.alexander (s k)) ∧
        (∀ p q (j : ℕ), gluedCoeff lab W b (fun k =>
            coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0) p.1 q.1 j =
          (δ' k (single p 1) q).coeff (single 0 j)) ∧
        f k ∘ₗ δ' k = C.differential ∘ₗ f k ∧
        (∀ p, f k (single p 1) = gluedImage C s W Ψ p.1) ∧
        ∀ {G₀ : Type} (e₀ : G₀ ≃ G) (e : ℤ → G → ℤ) p y j,
          gluedClassCounts C s W Ψ e₀ e p.1 y j = coeffCounts (f k) e₀ (e k) p y j := by
  have hk : ∀ k, ∃ (f : ({p // gluedLabel lab W (G := G) p = k} →₀ FU) →ₗ[FU] (G →₀ FU))
      (δ' : ({p // gluedLabel lab W (G := G) p = k} →₀ FU) →ₗ[FU]
        ({p // gluedLabel lab W (G := G) p = k} →₀ FU)), k ∈ K →
      HasLevelLE f C.alexander (s k) ∧
        Function.Bijective (hookPart f C.alexander (s k)) ∧
        (∀ p q (j : ℕ), gluedCoeff lab W b (fun k =>
            coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0) p.1 q.1 j =
          (δ' (single p 1) q).coeff (single 0 j)) ∧
        f ∘ₗ δ' = C.differential ∘ₗ f ∧ ∀ p, f (single p 1) = gluedImage C s W Ψ p.1 := by
    intro k
    by_cases hKk : k ∈ K
    swap
    · exact ⟨0, 0, fun h => absurd h hKk⟩
    by_cases hW : k ∈ W
    · let e : {p // gluedLabel lab W (G := G) p = k} ≃ G :=
        { toFun := fun
            | ⟨Sum.inl x, h⟩ => absurd (show lab x.1 ∈ W from (show lab x.1 = k from h) ▸ hW) x.2
            | ⟨Sum.inr q, _⟩ => q.2
          invFun := fun v => ⟨Sum.inr (⟨k, hW⟩, v), rfl⟩
          left_inv := by
            rintro ⟨x | ⟨⟨l, hl⟩, v⟩, h⟩
            · exact absurd (show lab x.1 ∈ W from (show lab x.1 = k from h) ▸ hW) x.2
            · obtain rfl : l = k := h
              rfl
          right_inv := fun v => rfl }
      obtain ⟨f', δ', h₁, h₂, h₃, h₄, h₅⟩ := exists_classMap_congr e
        (c := coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0)
        (hasLevelLE_hookInclusion (A := C.alexander) (s := s k))
        (by rw [hookPart_hookInclusion]; exact Function.bijective_id)
        (fun u v j => by simp [coeffCounts]) (hookInclusion_comp_hookDifferential (s k) C)
      refine ⟨f', δ', fun _ => ⟨h₁, h₂, ?_, h₄, ?_⟩⟩
      · rintro ⟨x | ⟨⟨l, hl⟩, u⟩, hp⟩ ⟨y | ⟨⟨l', hl'⟩, v⟩, hq⟩ j
        · exact absurd (show lab x.1 ∈ W from (show lab x.1 = k from hp) ▸ hW) x.2
        · exact absurd (show lab x.1 ∈ W from (show lab x.1 = k from hp) ▸ hW) x.2
        · exact absurd (show lab y.1 ∈ W from (show lab y.1 = k from hq) ▸ hW) y.2
        · obtain rfl : l = k := hp
          obtain rfl : l' = l := hq
          refine Eq.trans ?_ (h₃ _ _ j)
          simp [gluedCoeff, e]
      · rintro ⟨x | ⟨⟨l, hl⟩, v⟩, hp⟩
        · exact absurd (show lab x.1 ∈ W from (show lab x.1 = k from hp) ▸ hW) x.2
        · obtain rfl : l = k := hp
          exact h₅ ⟨_, rfl⟩
    · let e : {p // gluedLabel lab W (G := G) p = k} ≃ {x // lab x = k} :=
        { toFun := fun
            | ⟨Sum.inl x, h⟩ => ⟨x.1, h⟩
            | ⟨Sum.inr q, h⟩ => absurd ((show q.1.1 = k from h) ▸ q.1.2) hW
          invFun := fun x => ⟨Sum.inl ⟨x.1, fun h => hW (x.2 ▸ h)⟩, x.2⟩
          left_inv := by
            rintro ⟨x | ⟨⟨l, hl⟩, v⟩, h⟩
            · rfl
            · exact absurd ((show l = k from h) ▸ hl) hW
          right_inv := fun x => rfl }
      obtain ⟨f', δ', h₁, h₂, h₃, h₄, h₅⟩ := exists_classMap_congr e
        (c := fun x y : {x // lab x = k} => b x y) (hlev k hKk hW) (hhook k hKk hW)
        (hδ k hKk hW) (hfd k hKk hW)
      refine ⟨f', δ', fun _ => ⟨h₁, h₂, ?_, h₄, ?_⟩⟩
      · rintro ⟨x | ⟨⟨l, hl⟩, u⟩, hp⟩ ⟨y | ⟨⟨l', hl'⟩, v⟩, hq⟩ j
        · exact h₃ ⟨_, hp⟩ ⟨_, hq⟩ j
        · exact absurd ((show l' = k from hq) ▸ hl') hW
        all_goals exact absurd ((show l = k from hp) ▸ hl) hW
      · rintro ⟨x | ⟨⟨l, hl⟩, v⟩, hp⟩
        · subst hp
          exact h₅ _
        · exact absurd ((show l = k from hp) ▸ hl) hW
  choose f δ' h using hk
  refine ⟨f, δ', fun k hk => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h k hk
  refine ⟨h₁, h₂, h₃, h₄, h₅, fun {G₀} e₀ e p y j => ?_⟩
  have hp : coeffCounts (f k) e₀ (e k) p y j =
      if 0 ≤ j + e k (e₀ y) then
        (gluedImage C s W Ψ p.1 (e₀ y)).coeff (single 0 (j + e k (e₀ y)).toNat) else 0 := by
    rw [coeffCounts, h₅]
  rw [hp]
  obtain ⟨x | ⟨l, u⟩, rfl⟩ := p <;> rfl

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
