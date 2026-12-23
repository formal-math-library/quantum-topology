import Canon.Lemmas.LanglandsSatake.Fibre.PairDecomposition
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows

/-!
# The decomposition from the transport of families

For one object the data of its family are the classes of the family and of the generic fibre with
their restrictions and the classes of the object there.  For a pair the data are the classes of the
family of pairs, products compatible with the restrictions and a space of classes of the family
that restricts into the classes of both fibres.  These data for a pair and for its first object
with the unit give the decomposition that the classes on windows ask for.

## Main definitions

* `LanglandsSatake.FactorTransport`: the data of one object.
* `LanglandsSatake.PairTransport`: the data of a pair over those of its first object.

## Main results

* `LanglandsSatake.PairTransport.decomposition`: the decomposition at the special fibre.
* `LanglandsSatake.PairingWindows.bottomBox_injective`: the products with bottom classes inject.
* `LanglandsSatake.PairingWindows.decomposition_of_transport`: the same on windows, from some gap
  between the levels on.
-/

noncomputable section

universe t w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

/-- The classes of the family of one object, with the restrictions to the special fibre, whose
classes are `Q₀`, and to the generic one, where `H` gives classes. -/
structure FactorTransport (K : Type t) [Field K] (H : Type*) [AddCommGroup H] [Module K H]
    (Q₀ : Type*) [AddCommGroup Q₀] [Module K Q₀] where
  /-- The classes of the family. -/
  classes : ModuleCat.{w} K
  /-- The classes of the generic fibre. -/
  generic : ModuleCat.{w} K
  /-- The restriction to the special fibre. -/
  res₀ : classes →ₗ[K] Q₀
  /-- The restriction to the generic fibre. -/
  res₁ : classes →ₗ[K] generic
  res₁_surjective : Function.Surjective res₁
  /-- The classes of the object at the generic fibre. -/
  source : H →ₗ[K] generic

variable {K : Type t} [Field K] {HA : Type*} [AddCommGroup HA] [Module K HA] {Q₀ : Type*}
  [AddCommGroup Q₀] [Module K Q₀]

/-- The classes of the family of a pair, compatible with those of its first object, and classes
`V` of the family whose restrictions are classes of the two fibres. -/
structure PairTransport (T : FactorTransport.{t, w} K HA Q₀) {HB : Type*} [AddCommGroup HB]
    [Module K HB] {P₀ : Type*} [AddCommGroup P₀] [Module K P₀] {V : Type*} [AddCommGroup V]
    [Module K V] (box₀ : Q₀ ⊗[K] HB →ₗ[K] P₀) (j₀ : V →ₗ[K] P₀) where
  /-- The classes of the family. -/
  classes : ModuleCat.{w} K
  /-- The classes of the generic fibre. -/
  generic : ModuleCat.{w} K
  /-- The restriction to the special fibre. -/
  res₀ : classes →ₗ[K] P₀
  /-- The restriction to the generic fibre. -/
  res₁ : classes →ₗ[K] generic
  res₀_injective : Function.Injective res₀
  res₁_injective : Function.Injective res₁
  /-- The products in the family. -/
  box : T.classes ⊗[K] HB →ₗ[K] classes
  /-- The products at the generic fibre. -/
  box₁ : T.generic ⊗[K] HB →ₗ[K] generic
  /-- The signs that the restrictions put on the second factor. -/
  sign : HB ≃ₗ[K] HB
  res₀_box : res₀ ∘ₗ box = box₀ ∘ₗ TensorProduct.map T.res₀ sign.toLinearMap
  res₁_box : res₁ ∘ₗ box = box₁ ∘ₗ TensorProduct.map T.res₁ sign.toLinearMap
  /-- The classes of the product as classes of the family. -/
  family : V →ₗ[K] classes
  family_injective : Function.Injective family
  family_mem₀ : ∀ x, res₀ (family x) ∈ j₀.range
  family_mem₁ : ∀ x, res₁ (family x) ∈ (box₁ ∘ₗ T.source.rTensor HB).range
  finrank_le : Module.finrank K (HA ⊗[K] HB) ≤ Module.finrank K V

namespace PairTransport

variable {T : FactorTransport.{t, w} K HA Q₀} {HB : Type*} [AddCommGroup HB] [Module K HB]
  {P₀ : Type*} [AddCommGroup P₀] [Module K P₀] {V : Type*} [AddCommGroup V] [Module K V]
  {box₀ : Q₀ ⊗[K] HB →ₗ[K] P₀} {j₀ : V →ₗ[K] P₀}
  [FiniteDimensional K HA] [FiniteDimensional K HB] [FiniteDimensional K V]

/-- The conditions of the transport of the pair. -/
theorem conditions (S : PairTransport T box₀ j₀) :
    Function.Injective j₀ ∧
      ((S.box₁ ∘ₗ T.source.rTensor HB).range.comap S.res₁).map S.res₀ = j₀.range := by
  obtain ⟨h₀, -, h, -⟩ := transport_conditions (j₁ := S.box₁ ∘ₗ T.source.rTensor HB)
    S.res₀_injective S.res₁_injective S.family_injective S.family_mem₀ S.family_mem₁ le_rfl
    S.finrank_le
  exact ⟨h₀, h⟩

variable {HU : Type*} [AddCommGroup HU] [Module K HU] [FiniteDimensional K HU]
  {PU : Type*} [AddCommGroup PU] [Module K PU] {VU : Type*} [AddCommGroup VU] [Module K VU]
  [FiniteDimensional K VU] {boxU : Q₀ ⊗[K] HU →ₗ[K] PU} {jU : VU →ₗ[K] PU}

/-- **The decomposition at the special fibre**, from the transports of the pair and of its first
object with a line spanned by `one`, on which `j₀` is given by the lift `lA`. -/
theorem decomposition (S : PairTransport T box₀ j₀) (SU : PairTransport T boxU jU) (one : HU)
    (hone : Function.Bijective fun r : K => r • one) (ρ : VU ≃ₗ[K] HA) (lA : HA →ₗ[K] Q₀)
    (hlift : ∀ x, jU (ρ.symm x) = boxU (lA x ⊗ₜ one))
    (hcancel : Function.Injective fun q => boxU (q ⊗ₜ one)) (hbox : Function.Injective box₀) :
    Function.Injective j₀ ∧ Function.Injective (box₀ ∘ₗ lA.rTensor HB) ∧
      (box₀ ∘ₗ lA.rTensor HB).range = j₀.range := by
  let ι : K ≃ₗ[K] HU := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K HU one) hone
  let τ : HA ≃ₗ[K] HA ⊗[K] HU := (TensorProduct.rid K HA).symm ≪≫ₗ ι.lTensor HA
  have hι : ι 1 = one := one_smul K one
  have hτ : ∀ x, τ x = x ⊗ₜ one := fun x => by
    simp [τ, hι]
  let iS := SU.box ∘ₗ (TensorProduct.mk K T.classes HU).flip (SU.sign.symm one)
  let i₀ := boxU ∘ₗ (TensorProduct.mk K Q₀ HU).flip one
  let i₁ := SU.box₁ ∘ₗ (TensorProduct.mk K T.generic HU).flip one
  have hR₀ : SU.res₀ ∘ₗ iS = i₀ ∘ₗ T.res₀ := LinearMap.ext fun x => by
    refine (LinearMap.congr_fun SU.res₀_box (x ⊗ₜ SU.sign.symm one)).trans ?_
    simp [i₀]
  have hR₁ : SU.res₁ ∘ₗ iS = i₁ ∘ₗ T.res₁ := LinearMap.ext fun x => by
    refine (LinearMap.congr_fun SU.res₁_box (x ⊗ₜ SU.sign.symm one)).trans ?_
    simp [i₁]
  obtain ⟨hU, hUimage⟩ := SU.conditions
  have hj₁ : SU.box₁ ∘ₗ T.source.rTensor HU ∘ₗ τ.toLinearMap =
      i₁ ∘ₗ T.source ∘ₗ (LinearEquiv.refl K HA).toLinearMap := LinearMap.ext fun x => by
    simp [i₁, hτ]
  rw [← LinearMap.range_comp_of_range_eq_top (SU.box₁ ∘ₗ T.source.rTensor HU) τ.range,
    LinearMap.comp_assoc, hj₁] at hUimage
  obtain ⟨hlA, ξ, hξ₁, hξ₀⟩ := lift_conditions_of_unit iS i₀ i₁ hcancel SU.res₁_injective
    T.res₁_surjective hR₀ hR₁ ρ (LinearEquiv.refl K HA) (lA := lA)
    (LinearMap.ext fun v => by simpa [i₀] using hlift (ρ v)) rfl hU hUimage
  obtain ⟨hj₀, himage⟩ := S.conditions
  exact pair_decomposition S.box S.sign S.res₁_injective hj₀ himage S.res₀_box S.res₁_box
    (LinearEquiv.refl K _) rfl ξ hξ₁ hξ₀ hbox hlA

end PairTransport

namespace PairingWindows

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] (W : PairingWindows U C) {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k} [∀ A, FiniteDimensional k (F.obj A)]
  (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b)

variable (k) in
/-- The products of classes with the bottom classes of the second object, on tensors. -/
abbrev bottomBox (A B : C) (b c : ℕ) : W.cl k A b c ⊗[k] F.obj B →ₗ[k] W.cl₂ k A B 0 b c :=
  TensorProduct.lift ((W.box k A B 0 b c).compl₂ (bottom B b))

omit [∀ P, EnoughInjectives (M P)] [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ A, FiniteDimensional k (F.obj A)] in
/-- The products with bottom classes inject where the products of classes and the bottom classes
of the second object do. -/
theorem bottomBox_injective (A B : C)
    (hbottom : ∃ n, ∀ b, n ≤ b → Function.Injective (bottom B b))
    (hK : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (TensorProduct.lift (W.box k A B 0 b c))) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective (W.bottomBox k bottom A B b c) := by
  obtain ⟨n₁, h₁⟩ := hbottom
  obtain ⟨n₂, h₂⟩ := hK
  refine ⟨n₁ + n₂, fun b c hb hc => ?_⟩
  rw [bottomBox, show TensorProduct.lift ((W.box k A B 0 b c).compl₂ (bottom B b)) =
      TensorProduct.lift (W.box k A B 0 b c) ∘ₗ (bottom B b).lTensor _ from
    TensorProduct.ext' fun x y => rfl]
  exact (h₂ b c (by omega) (by omega)).comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ (h₁ b (by omega)))

omit [∀ P, EnoughInjectives (M P)] in
/-- **The decomposition on windows**, from transports of the pairs from some gap between the
levels on. -/
theorem decomposition_of_transport (unit : F.obj (𝟙_ C))
    (unit_bijective : Function.Bijective fun r : k => r • unit)
    (lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c)
    (lift_spec : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
        W.box k A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit))
    (cancel_box : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => W.box k A (𝟙_ C) 0 b c x (bottom (𝟙_ C) b unit))
    (box_injective : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (W.bottomBox k bottom A B b c))
    (transport : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      ∃ T : FactorTransport.{t, w} k (F.obj A) (W.cl k A b c),
        Nonempty (PairTransport T (W.bottomBox k bottom A B b c)
          (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) ∧
        Nonempty (PairTransport T (W.bottomBox k bottom A (𝟙_ C) b c)
          (W.pair k A (𝟙_ C) 0 b c ∘ₗ bottom (A ⊗ 𝟙_ C) c)))
    (A B : C) : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c) ∧
        Function.Injective
            (TensorProduct.lift ((W.box k A B 0 b c).compl₁₂ (lift A b c) (bottom B b))) ∧
          LinearMap.range
              (TensorProduct.lift ((W.box k A B 0 b c).compl₁₂ (lift A b c) (bottom B b))) =
            LinearMap.range (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c) := by
  obtain ⟨n₁, h₁⟩ := lift_spec A
  obtain ⟨n₂, h₂⟩ := cancel_box A
  obtain ⟨n₃, h₃⟩ := box_injective A B
  obtain ⟨n₄, h₄⟩ := transport A B
  refine ⟨n₁ + n₂ + n₃ + n₄, fun b c hb hc => ?_⟩
  obtain ⟨T, ⟨S⟩, ⟨SU⟩⟩ := h₄ b c (by omega) (by omega)
  rw [show TensorProduct.lift ((W.box k A B 0 b c).compl₁₂ (lift A b c) (bottom B b)) =
      W.bottomBox k bottom A B b c ∘ₗ (lift A b c).rTensor (F.obj B) from
    TensorProduct.ext' fun x y => rfl]
  exact S.decomposition SU unit unit_bijective (F.mapIso (ρ_ A)).toLinearEquiv (lift A b c)
    (fun x => h₁ b c (by omega) (by omega) x) (h₂ b c (by omega) (by omega))
    (h₃ b c (by omega) (by omega))

end PairingWindows

end LanglandsSatake

end
