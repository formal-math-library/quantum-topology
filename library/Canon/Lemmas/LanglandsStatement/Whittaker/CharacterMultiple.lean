import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterClass
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterExtension
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionMultiple

/-!
# The class of a point as a multiple of the extension of a cocycle

Let `W` be the extension of `O` by `L_α` of a section `c` on the intersection of two opens covering
the curve. A point whose crossed functions on the two pieces differ by `s c` gives the extension
`s W`: a lift `(p₀, p₁, 1)` of `1` goes to the function that is `f i + s p i` on the `i`-th piece.

## Main results

* `LanglandsStatement.HasClass.isExtensionMultiple`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands HopfAlgebra BunUnipotent.Cospan
open scoped TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {Z : Scheme.{u}} {z : Z ⟶ Spec (.of k)}
  {W W₀ W₁ W₀₁ : Z.Opens}

/-- Functions on two opens that agree on their intersection come from one on the union. -/
theorem existsUnique_overSections_glue (h₀ : W₀ ≤ W) (h₁ : W₁ ≤ W) (hcov : W ≤ W₀ ⊔ W₁)
    (k₀ : W₀₁ ≤ W₀) (k₁ : W₀₁ ≤ W₁) (hinter : W₀ ⊓ W₁ ≤ W₀₁)
    (x₀ : overSections z W₀) (x₁ : overSections z W₁)
    (h : overMap (𝟙 Z) (Category.id_comp z) (W' := W₀₁) k₀ x₀ =
      overMap (𝟙 Z) (Category.id_comp z) (W' := W₀₁) k₁ x₁) :
    ∃! x : overSections z W, overMap (𝟙 Z) (Category.id_comp z) (W' := W₀) h₀ x = x₀ ∧
      overMap (𝟙 Z) (Category.id_comp z) (W' := W₁) h₁ x = x₁ := by
  let sO : TopCat.Sheaf CommRingCat.{u} Z := ⟨Z.presheaf, Z.IsSheaf⟩
  rw [overMap_res, overMap_res] at h
  have hr : ∀ {V V' V'' : Z.Opens} (a : V' ≤ V) (b : V'' ≤ V') (x : Γ(Z, V)),
      Z.presheaf.map (homOfLE b).op (Z.presheaf.map (homOfLE a).op x) =
        Z.presheaf.map (homOfLE (b.trans a)).op x := fun a b x ↦
    (ConcreteCategory.congr_hom (Z.presheaf.map_comp (homOfLE a).op (homOfLE b).op) x).symm
  let f : Bool → Z.Opens := fun i ↦ if i then W₀ else W₁
  have h' := congrArg (Z.presheaf.map (homOfLE hinter).op) h
  erw [hr, hr] at h'
  obtain ⟨x, hx, huniq⟩ := sO.existsUnique_gluing' f W
    (fun i ↦ homOfLE (by cases i; exacts [h₁, h₀]))
    (hcov.trans (sup_le (le_iSup f true) (le_iSup f false)))
    (fun i ↦ match i with | true => x₀ | false => x₁) fun i j ↦ by
      cases i <;> cases j
      · rfl
      · have := congrArg (Z.presheaf.map (homOfLE (inf_comm W₁ W₀).le).op) h'.symm
        erw [hr, hr] at this
        exact this
      · exact h'
      · rfl
  refine ⟨x, ⟨(overMap_res h₀ x).trans (hx true), (overMap_res h₁ x).trans (hx false)⟩,
    fun y hy ↦ huniq y fun i ↦ ?_⟩
  cases i
  exacts [(overMap_res h₁ y).symm.trans hy.2, (overMap_res h₀ y).symm.trans hy.1]

/-- Functions that agree on two opens of a cover are equal. -/
theorem overSections_ext₂ (h₀ : W₀ ≤ W) (h₁ : W₁ ≤ W) (hcov : W ≤ W₀ ⊔ W₁)
    {x y : overSections z W}
    (e₀ : overMap (𝟙 Z) (Category.id_comp z) (W' := W₀) h₀ x =
      overMap (𝟙 Z) (Category.id_comp z) (W' := W₀) h₀ y)
    (e₁ : overMap (𝟙 Z) (Category.id_comp z) (W' := W₁) h₁ x =
      overMap (𝟙 Z) (Category.id_comp z) (W' := W₁) h₁ y) : x = y := by
  rw [overMap_res, overMap_res] at e₀ e₁
  exact TopCat.Sheaf.eq_of_locally_eq₂ (⟨Z.presheaf, Z.IsSheaf⟩ : TopCat.Sheaf CommRingCat.{u} Z)
    (homOfLE h₀) (homOfLE h₁) hcov x y e₀ e₁

namespace SchemeTorsor

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}

/-- A function that is crossed on two opens of a cover is crossed. -/
theorem IsCrossed.of_cover {ξ a : H} {U U₀ U₁ : Y.left.Opens} (h₀ : U₀ ≤ U) (h₁ : U₁ ≤ U)
    (hcov : U ≤ U₀ ⊔ U₁) {f : totalSections Y.hom E.proj.left U}
    (hf₀ : E.IsCrossed ξ a U₀ (totalRes Y.hom E.proj.left h₀ f))
    (hf₁ : E.IsCrossed ξ a U₁ (totalRes Y.hom E.proj.left h₁ f)) : E.IsCrossed ξ a U f := by
  have hg : ∀ {V : Y.left.Opens} (h : V ≤ U) (b : H), groupMap (H := H) Y.hom E.proj.left V b =
      productRes Y.hom E.proj.left h (groupMap (H := H) Y.hom E.proj.left U b) := fun h b ↦ by
    refine (Eq.trans (overMap_comp (pullback.snd (E.proj.left ≫ Y.hom) (Spec.map (CommRingCat.ofHom
      (algebraMap k H)))) pullback.condition.symm (𝟙 _) (Category.id_comp _) le_top
      (fun _ hx => h hx) (toSpecSections H b)) ?_).symm
    exact overMap_congr (Category.id_comp _) _ pullback.condition.symm _ _ _
  unfold IsCrossed at *
  rw [actMap_res, projMap_res, hg h₀ ξ, hg h₀ a, ← map_mul, ← map_add] at hf₀
  rw [actMap_res, projMap_res, hg h₁ ξ, hg h₁ a, ← map_mul, ← map_add] at hf₁
  unfold productRes at hf₀ hf₁
  exact overSections_ext₂ (Z := Limits.pullback (E.proj.left ≫ Y.hom)
    (Spec.map (CommRingCat.ofHom (algebraMap k H)))) (fun x hx ↦ h₀ hx) (fun x hx ↦ h₁ hx)
    (fun x hx ↦ hcov hx) hf₀ hf₁

end SchemeTorsor

end AlgebraicGeometry

namespace LanglandsStatement

open Scheme.Modules

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C} (A : BunUnipotentPoint P C F)

/-- Restrictions of functions on the bundle compose. -/
theorem totalRes_totalRes {U V W : C.left.Opens} (h : V ≤ U) (h' : W ≤ V)
    (x : borelFunctions A U) :
    totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h')
        (totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h) x) =
      totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (h'.trans h)) x :=
  (overMap_comp _ _ _ _ _ _ x).trans (overMap_congr (Category.id_comp _) _ _ _ _ x)

variable {α : X} (s : A.borel.algebra)

/-- `s` times the function of a section on the bundle of a point. -/
def scaledFunction (U : C.left.Opens) (p : Γ(F.associatedBundle (FDComod.character k α), U)) :
    borelFunctions A U :=
  scalarFunctions A U s * pullFixed A U (lineFunction p)

/-- It restricts. -/
theorem totalRes_scaledFunction {U V : C.left.Opens} (h : V ≤ U)
    (p : Γ(F.associatedBundle (FDComod.character k α), U)) :
    totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h) (scaledFunction A s U p) =
      scaledFunction A s V (sectionRes _ h p) := by
  unfold scaledFunction
  rw [map_mul, totalRes_scalarFunctions A h, totalRes_pullFixed A h, ← lineFunction_res h p]

/-- It is additive. -/
theorem scaledFunction_add (U : C.left.Opens)
    (p q : Γ(F.associatedBundle (FDComod.character k α), U)) :
    scaledFunction A s U (p + q) = scaledFunction A s U p + scaledFunction A s U q :=
  (congrArg (fun x ↦ scalarFunctions A U s * pullFixed A U x) (lineFunction_add p q)).trans
    ((congrArg (scalarFunctions A U s * ·) (map_add _ _ _)).trans (mul_add _ _ _))

variable {U₀ U₁ : C.left.Opens}
  {c : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)}

/-- The functions of a lift of `1` on the two pieces. -/
def LiftFunctions (f₀ : borelFunctions A U₀) (f₁ : borelFunctions A U₁) (U : C.left.Opens)
    (z : cocycleSections (F.associatedBundle (FDComod.character k α)) U₀ U₁ c U)
    (x : borelFunctions A U) : Prop :=
  totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_left : U ⊓ U₀ ≤ U)) x =
      totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_right : U ⊓ U₀ ≤ U₀)) f₀ +
        scaledFunction A s _ z.1.1 ∧
    totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_left : U ⊓ U₁ ≤ U)) x =
      totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_right : U ⊓ U₁ ≤ U₁)) f₁ +
        scaledFunction A s _ z.1.2.1

/-- The pieces of the curve give pieces of the bundle. -/
theorem preimageOpen_le_sup (hcov : U₀ ⊔ U₁ = ⊤) (U : C.left.Opens) :
    preimageOpen A U ≤ preimageOpen A (U ⊓ U₀) ⊔ preimageOpen A (U ⊓ U₁) := fun x hx ↦ by
  have : (fst C (affineBase A.borel.algebra)).left x ∈ U₀ ⊔ U₁ := by rw [hcov]; trivial
  rcases this with h | h
  exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]

variable {f₀ : borelFunctions A U₀} {f₁ : borelFunctions A U₁}
  (hf : totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) f₀ -
      totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) f₁ =
    scalarFunctions A (U₀ ⊓ U₁) s * pullFixed A (U₀ ⊓ U₁) (lineFunction c))

include hf in
/-- A lift of `1` has exactly one function. -/
theorem existsUnique_liftFunctions (hcov : U₀ ⊔ U₁ = ⊤) (U : C.left.Opens)
    (z : cocycleSections (F.associatedBundle (FDComod.character k α)) U₀ U₁ c U)
    (hz : z.1.2.2 = 1) : ∃! x, LiftFunctions A s f₀ f₁ U z x := by
  let L := F.associatedBundle (FDComod.character k α)
  let E := A.borel.torsor
  have h₀ : U ⊓ (U₀ ⊓ U₁) ≤ U ⊓ U₀ := inf_le_inf_left U inf_le_left
  have h₁ : U ⊓ (U₀ ⊓ U₁) ≤ U ⊓ U₁ := inf_le_inf_left U inf_le_right
  have h₀₁ : U ⊓ (U₀ ⊓ U₁) ≤ U₀ ⊓ U₁ := inf_le_right
  refine existsUnique_overSections_glue (W := E.proj.left ⁻¹ᵁ preimageOpen A U)
    (W₀ := E.proj.left ⁻¹ᵁ preimageOpen A (U ⊓ U₀))
    (W₁ := E.proj.left ⁻¹ᵁ preimageOpen A (U ⊓ U₁))
    (W₀₁ := E.proj.left ⁻¹ᵁ preimageOpen A (U ⊓ (U₀ ⊓ U₁)))
    _ _ (fun x hx ↦ preimageOpen_le_sup A hcov U hx)
    (fun x hx ↦ preimageOpen_mono A h₀ hx) (fun x hx ↦ preimageOpen_mono A h₁ hx)
    (fun x hx ↦ ⟨hx.1.1, hx.1.2, hx.2.2⟩) _ _ ?_
  have hz' : sectionRes L h₁ z.1.2.1 = sectionRes L h₀ z.1.1 + sectionRes L h₀₁ c := by
    refine eq_add_of_sub_eq' (Eq.trans z.2 ?_)
    rw [hz, map_one]
    exact one_smul _ _
  have hd : totalRes _ E.proj.left (preimageOpen_mono A (h₀₁.trans inf_le_left)) f₀ -
      totalRes _ E.proj.left (preimageOpen_mono A (h₀₁.trans inf_le_right)) f₁ =
        scaledFunction A s _ (sectionRes L h₀₁ c) := by
    rw [← totalRes_scaledFunction A s h₀₁, ← totalRes_totalRes A (inf_le_left : U₀ ⊓ U₁ ≤ U₀) h₀₁,
      ← totalRes_totalRes A (inf_le_right : U₀ ⊓ U₁ ≤ U₁) h₀₁, ← map_sub, hf]
    rfl
  have hx₀ := totalRes_totalRes A (inf_le_right : U ⊓ U₀ ≤ U₀) h₀ f₀
  have hx₁ := totalRes_totalRes A (inf_le_right : U ⊓ U₁ ≤ U₁) h₁ f₁
  change totalRes _ E.proj.left (preimageOpen_mono A h₀) (_ + _) =
    totalRes _ E.proj.left (preimageOpen_mono A h₁) (_ + _)
  rw [map_add, map_add, hx₀, hx₁, totalRes_scaledFunction A s h₀, totalRes_scaledFunction A s h₁,
    hz', scaledFunction_add]
  linear_combination hd

/-- Adding a section moves the function by its multiple. -/
theorem LiftFunctions.add {U : C.left.Opens}
    {z z' : cocycleSections (F.associatedBundle (FDComod.character k α)) U₀ U₁ c U}
    {x : borelFunctions A U} (hx : LiftFunctions A s f₀ f₁ U z x)
    (p : Γ(F.associatedBundle (FDComod.character k α), U))
    (e₀ : z'.1.1 = z.1.1 + sectionRes _ inf_le_left p)
    (e₁ : z'.1.2.1 = z.1.2.1 + sectionRes _ inf_le_left p) :
    LiftFunctions A s f₀ f₁ U z' (x + scaledFunction A s U p) := by
  constructor
  · rw [map_add, hx.1, totalRes_scaledFunction A s inf_le_left, e₀, scaledFunction_add, add_assoc]
  · rw [map_add, hx.2, totalRes_scaledFunction A s inf_le_left, e₁, scaledFunction_add, add_assoc]

/-- The functions restrict. -/
theorem LiftFunctions.res {U V : C.left.Opens} (h : V ≤ U)
    {z : cocycleSections (F.associatedBundle (FDComod.character k α)) U₀ U₁ c U}
    {x : borelFunctions A U} (hx : LiftFunctions A s f₀ f₁ U z x) :
    LiftFunctions A s f₀ f₁ V (cocycleRes h z)
      (totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h) x) := by
  constructor
  · have e := congrArg
      (totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_inf_right U₀ h))) hx.1
    rw [map_add, totalRes_totalRes A inf_le_left (inf_le_inf_right U₀ h),
      totalRes_totalRes A inf_le_right (inf_le_inf_right U₀ h),
      totalRes_scaledFunction A s (inf_le_inf_right U₀ h)] at e
    exact (totalRes_totalRes A h (inf_le_left : V ⊓ U₀ ≤ V) x).trans e
  · have e := congrArg
      (totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_inf_right U₁ h))) hx.2
    rw [map_add, totalRes_totalRes A inf_le_left (inf_le_inf_right U₁ h),
      totalRes_totalRes A inf_le_right (inf_le_inf_right U₁ h),
      totalRes_scaledFunction A s (inf_le_inf_right U₁ h)] at e
    exact (totalRes_totalRes A h (inf_le_left : V ⊓ U₁ ≤ V) x).trans e

variable {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel}
  (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {a : H ⧸ P.borel}

include hinj hr in
/-- The function of a lift of `1` is crossed. -/
theorem LiftFunctions.isCrossed (hcov : U₀ ⊔ U₁ = ⊤)
    (hf₀ : A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₀) f₀)
    (hf₁ : A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U₁) f₁)
    {U : C.left.Opens} {z : cocycleSections (F.associatedBundle (FDComod.character k α)) U₀ U₁ c U}
    {x : borelFunctions A U} (hx : LiftFunctions A s f₀ f₁ U z x) :
    A.borel.torsor.IsCrossed (r (AddMonoidAlgebra.single α 1)) a (preimageOpen A U) x := by
  have key : ∀ (V : C.left.Opens) (p : Γ(F.associatedBundle (FDComod.character k α), V)),
      A.borel.torsor.IsTwisted (r (AddMonoidAlgebra.single α 1)) (preimageOpen A V)
        (scaledFunction A s V p) := fun V p ↦ by
    unfold scaledFunction
    rw [scalarFunctions_eq_toTotal]
    exact (isTwisted_pullFixed_lineFunction A hinj hr _).toTotal_mul _
  refine SchemeTorsor.IsCrossed.of_cover (preimageOpen_mono A inf_le_left)
    (preimageOpen_mono A inf_le_left) (preimageOpen_le_sup A hcov U) ?_ ?_
  · rw [hx.1]
    exact (hf₀.res (preimageOpen_mono A inf_le_right)).add_twisted (key _ _)
  · rw [hx.2]
    exact (hf₁.res (preimageOpen_mono A inf_le_right)).add_twisted (key _ _)

omit f₀ f₁ hf in
include hinj hr in
/-- **A point with class `s` gives `s` times the extension.** -/
theorem HasClass.isExtensionMultiple (hcov : U₀ ⊔ U₁ = ⊤)
    (hs : HasClass (r (AddMonoidAlgebra.single α 1)) a U₀ U₁ c A s) :
    IsExtensionMultiple A (r (AddMonoidAlgebra.single α 1)) a
      (cocycleExtensionι (F.associatedBundle (FDComod.character k α)) U₀ U₁ c)
      (cocycleExtensionπ (F.associatedBundle (FDComod.character k α)) U₀ U₁ c) s := by
  obtain ⟨f₀, f₁, hf₀, hf₁, hf⟩ := hs
  choose G hG huniq using existsUnique_liftFunctions (f₀ := f₀) (f₁ := f₁) A s hf hcov
  refine ⟨fun U w ↦ G U _ w.2,
    fun U w ↦ LiftFunctions.isCrossed A s hinj hr hcov hf₀ hf₁ (hG U _ w.2),
    fun U w w' p hw ↦ ?_, fun U V h w w' hw ↦ ?_⟩
  · refine (huniq U _ w'.2 _
      (LiftFunctions.add A s (hG U _ w.2) p ?_ ?_)).symm
    · exact congrArg (fun z : cocycleSections _ U₀ U₁ c U ↦ z.1.1) hw
    · exact congrArg (fun z : cocycleSections _ U₀ U₁ c U ↦ z.1.2.1) hw
  · refine (huniq V _ w'.2 _ ?_).symm
    have e := LiftFunctions.res A s h (hG U _ w.2)
    exact hw.symm ▸ e

end LanglandsStatement
