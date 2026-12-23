import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.FlagMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.FlagMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SequenceOperators

/-!
# Maps from a sequence of complexes to the constant sheaf

Let `K 0`, `K 1`, ... be complexes on a quotient stack `S`. The maps from them to the direct images
of the twists of the constant sheaf, for smooth quotient stacks over `S`, have inverse images,
composites with maps between neighbouring complexes, and products with Chern classes. If the powers
of a Chern class are a basis of the classes for a map over `S`, then a product of differences with
this class determines the maps before the inverse image.

## Main definitions

* `FurtherNotions.WebsterWilliamson.mulNext K c χ`: the products with a Chern class.
* `FurtherNotions.WebsterWilliamson.wholePull`: the inverse images.
* `FurtherNotions.WebsterWilliamson.toImages hP`: maps from inverse images as maps to direct images.

## Main results

* `FurtherNotions.WebsterWilliamson.eq_zero_of_step`: the products of differences for a map.
* `FurtherNotions.WebsterWilliamson.eq_zero_of_chain_comp_map`: the same for maps between the inverse
  images of the complexes that agree with the Chern classes for some maps.
-/

open CategoryTheory DerivedCategory Limits Abelian WebsterWilliamson QuotientStack
open MvPolynomial (X)
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- If an exact functor is bijective on the extensions by a member of a family, then the maps from
images to the image of this member come from unique maps. -/
theorem isImageBasis_twistIso {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasExt.{w} A] [HasExt.{w} B] [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives B]
    {U : A ⥤ B} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] {G : B ⥤ A}
    [G.Additive] (adj : U ⊣ G) {O : ℤ → A} {O' : ℤ → B} (e : ∀ b, U.obj (O b) ≅ O' b) (b : ℤ)
    (h : ∀ (X : A) (m : ℕ), Function.Bijective (U.mapExtAddHom X (O b) m)) :
    IsImageBasis U.mapDerivedPlus fun _ : Unit ↦ (twistIso e b).hom := by
  have h₁ (X : A) (m : ℕ) : IsExtBasis U (fun _ : Unit ↦ Ext.mk₀ (e b).hom) X m := by
    intro z
    have key (y : Unit → 0 ≤ m → Ext X (O b) (m - 0)) :
        ∑ i, extTerm U (fun _ : Unit ↦ Ext.mk₀ (e b).hom) i (y i) =
          (U.mapExtAddHom X (O b) m (y () (Nat.zero_le m))).comp (Ext.mk₀ (e b).hom) (add_zero m) :=
      (Fintype.sum_unique _).trans (dif_pos (Nat.zero_le m))
    obtain ⟨y, hy⟩ := (h X m).2 (z.comp (Ext.mk₀ (e b).inv) (add_zero m))
    refine ⟨fun _ _ ↦ y, (key _).trans ?_, fun y' hy' ↦ funext fun _ ↦ funext fun _ ↦ (h X m).1 ?_⟩
    · rw [hy, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
    · rw [hy, ← hy', key, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
        Ext.comp_mk₀_id]
  have h₂ := isImageBasis_extBasis adj (fun _ : Unit ↦ Ext.mk₀ (e b).hom) (s := fun _ ↦ 2 * b)
    (s' := 2 * b) (fun _ ↦ add_zero _) h₁
  exact (congrArg (IsImageBasis _) (funext fun _ ↦
    (congrArg (_ ≫ ·) (extShift_mk₀ _ _)).symm)).mpr h₂

open Charts ClosedOver

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {S : QuotientStack k} {P Q V : ClosedOver S}

/-- Without conditions, the restriction to the closed part is an isomorphism. -/
theorem isIso_toClosed (hP : P.IsWhole) (M : Plus (WeilSheaf P.source F ℤ_[ℓ])) :
    IsIso ((toClosed F ℤ_[ℓ] P.closed).app M) :=
  @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (isIso_fromSupport hP.hasFullSupport _).inv_isIso
    (isIso_toSections hP M)

variable [NeZero (ℓ : k)] {K : ℕ → Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}

/-- The inverse images for a composite of two maps. -/
theorem toFamily_toFamily (g : Hom Q V) (f : Hom P Q) (e : Hom P V)
    (h : g.toMap.comp f.toMap = e.toMap) (v : ∀ n b, K n ⟶ V.image F ℓ b) :
    toFamily (fun b ↦ f.pull F ℓ b) (toFamily (fun b ↦ g.pull F ℓ b) v) =
      toFamily (fun b ↦ e.pull F ℓ b) v :=
  funext fun _ ↦ funext fun b ↦ (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (g.pull_comp_pull f e h b))

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

section Whole

variable {f : P.Hom Q} (hP : P.IsWhole) (hQ : Q.IsWhole)

include hP hQ

/-- Affine bundles do not change the maps to the constant sheaf. -/
theorem mono_pull_of_isAffineBundle [IsAlgClosed F] {ι : Type} [Finite ι]
    (hf : f.toMap.IsAffineBundle ι) (b : ℤ) : Mono (f.pull F ℓ b) := by
  have h₁ := isImageBasis_twistIso (.ofIsLeftAdjoint (inverseImage (F := F) hf.isSmooth ℤ_[ℓ]))
    (constantIso F hf.isSmooth ℓ) b fun X m ↦ bijective_mapExtAddHom_constantSheaf hf X ∅ b m
  have h₂ := f.isImageBasis_sectionsMap (F := F) (ℓ := ℓ)
    (fun A _ _ x h ↦
      have := hQ.hasFullSupport A _ h
      OpenPart.mem_of_subsingleton _ _)
    (fun A _ _ x h ↦
      have := hP.subsingleton A _ h
      OpenPart.mem_of_subsingleton _ _) h₁
    (have := isIso_toClosed hP (constantTwist F ℓ P.source b)
    Functor.map_isIso (closedPart F ℤ_[ℓ] Q.closed false)
      ((inverseImage (F := F) f.isSmooth ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map _))
  exact (isImageBasis_adjunctMap (Q.directAdjunction F ℓ) (P.directAdjunction F ℓ)
    (derivedPlusCompIso (compositeIso F ℓ Q.isSmooth f.isSmooth P.isSmooth f.comp_toMap)) h₂).mono
      ()

/-- If the powers of a Chern class are a basis of the extensions, then they are one for the direct
images. The sources are given by equations. -/
theorem isSplit_of_isWhole (c : ChernClasses.{w} k F ℓ) {T T' : QuotientStack k}
    (eP : P.source = T) (eQ : Q.source = T') {φ : Map T T'} (hφ : φ.IsSmooth) (e : HEq f.toMap φ)
    {χ : Character P.source} {χ' : Character T} (eχ : HEq χ χ') {d : ℕ}
    (h : ∀ (b : ℤ) (X : Sheaf (etaleTopology T' F) (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ),
      IsExtBasis (inverseImage hφ ℤ_[ℓ])
        (fun i : Fin (d + 1) ↦ c.inverseImagePow χ' hφ b i) X m) : f.IsSplit c χ d := by
  subst eP eQ
  obtain rfl := eq_of_heq e
  obtain rfl := eq_of_heq eχ
  refine fun b t ht ↦ f.isImageBasis_pull c ht
    (fun A _ _ x h ↦
      have := hQ.hasFullSupport A _ h
      OpenPart.mem_of_subsingleton _ _)
    (fun A _ _ x h ↦
      have := hP.subsingleton A _ h
      OpenPart.mem_of_subsingleton _ _) χ (h b) ?_
  have := isIso_toClosed hP (constantTwist F ℓ P.source b)
  exact Functor.map_isIso (closedPart F ℤ_[ℓ] Q.closed false)
    ((inverseImage (F := F) f.isSmooth ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map _)

end Whole

variable (c : ChernClasses.{w} k F ℓ)

variable (K) in
/-- The products with a Chern class, for the maps from a sequence of complexes. -/
def mulNext (χ : Character P.source) : Module.End ℤ (∀ n b, K n ⟶ P.image F ℓ b) :=
  toNext fun b b' h ↦ mulPow c χ (show b + (1 : ℕ) = b' from h)

/-- The products with a power of a Chern class. -/
theorem mulNext_pow_apply (χ : Character P.source) (i : ℕ) (v : ∀ n b, K n ⟶ P.image F ℓ b) (n : ℕ)
    {b b' : ℤ} (h : b + i = b') : (mulNext K c χ ^ i) v n b' = v n b ≫ mulPow c χ h := by
  induction i generalizing v b with
  | zero =>
    obtain rfl : b = b' := by simpa using h
    have h₁ : mulPow (P := P) c χ h = 𝟙 _ := by
      rw [mulPow, chernPow_zero, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rfl
    rw [h₁, Category.comp_id]
    rfl
  | succ i ih =>
    have h₁ : b + 1 + i = b' := by push_cast at h; lia
    have h₂ : mulPow (P := P) c χ h = mulPow c χ (show b + (1 : ℕ) = b + 1 from rfl) ≫
        mulPow c χ h₁ := by
      rw [mulPow, mulPow, mulPow, chernPow_succ c χ h rfl h₁, Functor.map_comp, Functor.map_comp,
        chernPow_succ c χ _ rfl (by simp), chernPow_zero, Category.comp_id]
      rfl
    rw [pow_succ, Module.End.mul_apply, ih _ h₁, h₂]
    exact (congrArg (· ≫ _) (toNext_apply v rfl n)).trans (Category.assoc _ _ _)

theorem toFamily_mulNext (f : P.Hom Q) {χ : Character Q.source} {χ' : Character P.source}
    (hχ : χ.pullback f.toMap = χ') (v : ∀ n b, K n ⟶ Q.image F ℓ b) :
    toFamily (fun b ↦ f.pull F ℓ b) (mulNext K c χ v) =
      mulNext K c χ' (toFamily (fun b ↦ f.pull F ℓ b) v) :=
  toFamily_toNext (x := fun b b' h ↦ mulPow c χ (show b + (1 : ℕ) = b' from h))
    (x' := fun b b' h ↦ mulPow c χ' (show b + (1 : ℕ) = b' from h))
    (fun b b' h ↦ f.mulPow_comp_pull c hχ (show b + (1 : ℕ) = b' from h)) v

theorem commute_fromNext_mulNext (t : ∀ n, K n ⟶ K (n + 1)) (χ : Character P.source) :
    Commute (fromNext t) (mulNext K c χ) :=
  commute_fromNext_toNext

/-- Let the powers of a Chern class be a basis up to some exponent. Then a product of as many
differences with it is injective on inverse images. -/
theorem eq_zero_of_prod_apply {N : ℕ} {f : P.Hom Q} {χ : Character P.source} {I : Finset (Fin N)}
    (hf : f.IsSplit c χ I.card) {e : Fin N → ∀ n, K n ⟶ K (n + 1)}
    (he : ∀ i j n, e i n ≫ e j (n + 1) = e j n ≫ e i (n + 1))
    {Φ : MvPolynomial (Fin N ⊕ Unit) ℤ →ₐ[ℤ] Module.End ℤ (∀ n b, K n ⟶ P.image F ℓ b)}
    (h₁ : ∀ i, Φ (X (.inl i)) = fromNext (e i)) (h₂ : Φ (X (.inr ())) = mulNext K c χ)
    {v : ∀ n b, K n ⟶ Q.image F ℓ b} {n : ℕ}
    (hv : Φ (∏ i ∈ I, (X (.inr ()) - X (.inl i))) (toFamily (fun b ↦ f.pull F ℓ b) v) n = 0) :
    v n = 0 := by
  obtain ⟨Φ', h'⟩ := exists_algHom_of_commute (k := ℤ)
    (c := fun i ↦ fromNext (M := fun b ↦ Q.image F ℓ b) (e i)) fun i j ↦ commute_fromNext (he i j)
  obtain ⟨y, rfl, hy⟩ := exists_prod_sub_apply_eq_sum (Φ := Φ') (Φ' := Φ)
    (f := toFamily fun b ↦ f.pull F ℓ b) (σ := .inl)
    (fun i v ↦ by rw [h', h₁, toFamily_fromNext]) (.inr ()) I v
  rw [hy, h₂] at hv
  exact eq_zero_of_sum_pow_toFamily (q := fun i _ _ h ↦ mulPow c χ h)
    (fun i v n b b' h ↦ mulNext_pow_apply c χ i v n h) hf hv (Nat.lt_succ_self _)

variable [IsAlgClosed F]

theorem commute_mulNext (χ χ' : Character P.source) :
    Commute (mulNext K c χ) (mulNext K c χ') :=
  commute_toNext fun _ _ _ _ _ ↦ mulPow_comp_mulPow c χ χ' _ _ _ _

/-- The action of polynomials on the maps from a sequence of complexes to direct images. -/
theorem exists_polynomialAction {α β : Type*} {e : α → ∀ n, K n ⟶ K (n + 1)}
    (he : ∀ i j n, e i n ≫ e j (n + 1) = e j n ≫ e i (n + 1)) (χ : β → Character P.source) :
    ∃ Φ : MvPolynomial (α ⊕ β) ℤ →ₐ[ℤ] Module.End ℤ (∀ n b, K n ⟶ P.image F ℓ b),
      (∀ i, Φ (X (.inl i)) = fromNext (e i)) ∧ ∀ i, Φ (X (.inr i)) = mulNext K c (χ i) := by
  obtain ⟨Φ, h⟩ := exists_algHom_of_commute (k := ℤ) (σ := α ⊕ β)
    (c := Sum.elim (fun i ↦ fromNext (M := fun b ↦ P.image F ℓ b) (e i))
      fun i ↦ mulNext K c (χ i)) (by
      rintro (i | i) (j | j)
      · exact commute_fromNext (he i j)
      · exact commute_fromNext_mulNext c (e i) (χ j)
      · exact (commute_fromNext_mulNext c (e j) (χ i)).symm
      · exact commute_mulNext c (χ i) (χ j))
  exact ⟨Φ, fun i ↦ h (.inl i), fun i ↦ h (.inr i)⟩

section Maps

variable {T T₁ T' : QuotientStack k} {φ : Map T T'} (hφ : φ.IsSmooth) {ψ : Map T' S}
  (hψ : ψ.IsSmooth) {ψ' : Map T S} (hψ' : ψ'.IsSmooth) (h : ψ.comp φ = ψ')

omit [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [IsAlgClosed F] in
variable (K) in
/-- The inverse images of the maps from a sequence of complexes. -/
def wholePull : (∀ n b, K n ⟶ (whole hψ).image F ℓ b) →ₗ[ℤ] ∀ n b, K n ⟶ (whole hψ').image F ℓ b :=
  toFamily fun b ↦ (wholeHom @hψ' (Q := whole @hψ) (fun _ _ _ _ h ↦ h) @hφ h).pull F ℓ b

/-- For an affine bundle, the inverse images determine the maps. -/
theorem eq_zero_of_wholePull {ι : Type} [Finite ι] (h' : φ.IsAffineBundle ι)
    {v : ∀ n b, K n ⟶ (whole hψ).image F ℓ b} {n : ℕ} (hv : wholePull K @hφ @hψ @hψ' h v n = 0) :
    v n = 0 := by
  funext b
  have := mono_pull_of_isAffineBundle (F := F) (ℓ := ℓ) (f := wholeHom @hψ' (Q := whole @hψ)
    (fun _ _ _ _ h ↦ h) @hφ h) (isWhole_whole @hψ') (isWhole_whole @hψ) h' b
  exact zero_of_comp_mono _ (congrFun hv b)

/-- Let the powers of a Chern class be a basis for a map over `S`. Then the product with all
differences is injective on inverse images, if this holds after those with this class are
removed. -/
theorem eq_zero_of_step {κ : Type} [Fintype κ] {N : ℕ} {g : Map T₁ T'} (hg : g.IsSmooth)
    {θ : Map T T₁} (hθ : θ.IsSmooth) (hc : g.comp θ = φ) {ψ₁ : Map T₁ S} (hψ₁ : ψ₁.IsSmooth)
    (h₁ : ψ.comp g = ψ₁) (h₂ : ψ₁.comp θ = ψ') {B B' : κ × Fin N → Finset (Fin N)} {t : κ × Fin N}
    (h₀ : B' t = ∅) (h₀' : ∀ s ≠ t, B' s = B s) {χ : Character T₁} {χ' : Character T}
    (hχ : χ.pullback θ = χ')
    (hb : ∀ (b : ℤ) (X : Sheaf (etaleTopology T' F) (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ),
      IsExtBasis (inverseImage hg ℤ_[ℓ])
        (fun i : Fin ((B t).card + 1) ↦ c.inverseImagePow χ hg b i) X m)
    {e : κ × Fin N → ∀ n, K n ⟶ K (n + 1)}
    (he : ∀ s t n, e s n ≫ e t (n + 1) = e t n ≫ e s (n + 1))
    {Φ : MvPolynomial ((κ × Fin N) ⊕ (κ × Fin N)) ℤ →ₐ[ℤ]
      Module.End ℤ (∀ n b, K n ⟶ (whole @hψ').image F ℓ b)}
    (hΦ : ∀ s, Φ (X (.inl s)) = fromNext (e s))
    (hΦ' : Φ (X (.inr t)) = mulNext K c (P := whole @hψ') χ') {n : ℕ}
    (ih : ∀ v, Φ (pairProduct B') (wholePull K @hθ @hψ₁ @hψ' h₂ v) n = 0 → v n = 0)
    {v : ∀ n b, K n ⟶ (whole @hψ).image F ℓ b}
    (hv : Φ (pairProduct B) (wholePull K @hφ @hψ @hψ' h v) n = 0) : v n = 0 := by
  obtain ⟨Φ₁, h₁', h₁''⟩ := exists_polynomialAction (P := whole @hψ₁) c (e := fun i ↦ e (t.1, i))
    (fun i j ↦ he _ _) fun _ : Unit ↦ χ
  refine eq_zero_of_prod_apply c (f := wholeHom @hψ₁ (Q := whole @hψ) (fun _ _ _ _ h ↦ h) @hg h₁)
    (isSplit_of_isWhole (isWhole_whole @hψ₁) (isWhole_whole @hψ) c (T := T₁) (T' := T') rfl rfl @hg
      .rfl .rfl hb)
    (e := fun i ↦ e (t.1, i)) (fun i j ↦ he _ _) h₁' (h₁'' ()) (ih _ ?_)
  have h₄ : wholePull K @hθ @hψ₁ @hψ' h₂ (wholePull K @hg @hψ @hψ₁ h₁ v) =
      wholePull K @hφ @hψ @hψ' h v := toFamily_toFamily _ _ _ hc v
  rw [← h₄] at hv
  refine (congrFun (pairProduct_apply h₀ h₀' (Φ := Φ₁) (Φ' := Φ) (fun i v ↦ ?_) (fun v ↦ ?_) _)
    n).trans hv
  · rw [h₁', hΦ]
    exact toFamily_fromNext v
  · rw [h₁'', hΦ']
    exact toFamily_mulNext c (wholeHom @hψ' (Q := whole @hψ₁) (fun _ _ _ _ h ↦ h) @hθ h₂) hχ v

end Maps

section Adjuncts

variable (hP : P.IsWhole) {y : ∀ n b, (inverseImage P.isSmooth ℤ_[ℓ]).mapDerivedPlus.obj (K n) ⟶
  constantTwist F ℓ P.source b}

omit [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [IsAlgClosed F] in
/-- The maps from inverse images to the twists of the constant sheaf as maps to the direct
images. -/
def toImages : (∀ n b, (inverseImage P.isSmooth ℤ_[ℓ]).mapDerivedPlus.obj (K n) ⟶
    constantTwist F ℓ P.source b) →ₗ[ℤ] ∀ n b, K n ⟶ P.image F ℓ b :=
  AddMonoidHom.toIntLinearMap (.mk' (fun y n b ↦ (P.directAdjunction F ℓ).homEquiv _ _
    (y n b ≫ toSections hP.hasFullSupport _)) fun _ _ ↦ funext fun _ ↦ funext fun _ ↦
      (congrArg _ (Preadditive.add_comp ..)).trans
        (map_add ((P.directAdjunction F ℓ).homAddEquiv _ _) _ _))

variable {hP}

omit [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [IsAlgClosed F] in
theorem toImages_apply_eq_zero {n : ℕ} (h : y n = 0) : toImages hP y n = 0 := by
  funext b
  have h₁ : y n b ≫ toSections hP.hasFullSupport _ = 0 := by
    rw [h]
    exact zero_comp
  exact (congrArg ((P.directAdjunction F ℓ).homAddEquiv _ _) h₁).trans (map_zero _)

omit [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [IsAlgClosed F] in
theorem toImages_fromNext (e : ∀ n, K n ⟶ K (n + 1)) :
    toImages hP (fromNext (fun n ↦ (inverseImage P.isSmooth ℤ_[ℓ]).mapDerivedPlus.map (e n)) y) =
      fromNext e (toImages hP y) :=
  funext fun _ ↦ funext fun _ ↦ (congrArg _ (Category.assoc _ _ _)).trans
    ((P.directAdjunction F ℓ).homEquiv_naturality_left _ _)

omit [IsAlgClosed F] in
theorem toImages_chernMap (χ : Character P.source) :
    toImages hP (toNext (fun _ _ ↦ chernMap c χ) y) = mulNext K c χ (toImages hP y) := by
  funext n b
  have h₁ : mulPow (P := P) c χ (show b - 1 + (1 : ℕ) = b from sub_add_cancel b 1) =
      (P.direct F ℓ).map ((P.sections F ℓ).map (chernMap c χ (sub_add_cancel b 1))) := by
    rw [mulPow, chernPow_succ c χ _ (sub_add_cancel b 1) (by simp), chernPow_zero, Category.comp_id]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h₁.symm)
  refine Eq.trans ?_ ((P.directAdjunction F ℓ).homEquiv_naturality_right _ _)
  refine congrArg ((P.directAdjunction F ℓ).homEquiv _ _)
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  exact congrArg (_ ≫ ·) (toSections_naturality hP.hasFullSupport _).symm

omit [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [IsAlgClosed F] in
/-- The inverse images of maps to the twists of the constant sheaf. -/
theorem toImages_map (x : ∀ n b, K n ⟶ constantTwist F ℓ S b) :
    toImages hP (fun n b ↦ (inverseImage P.isSmooth ℤ_[ℓ]).mapDerivedPlus.map (x n b) ≫
      (twistIso (constantIso F P.isSmooth ℓ) b).hom) =
        toFamily (fun b ↦ ClosedOver.unit hP.hasFullSupport b) x :=
  funext fun _ ↦ funext fun _ ↦ (congrArg ((P.directAdjunction F ℓ).homEquiv _ _)
    (Category.assoc _ _ _)).trans ((P.directAdjunction F ℓ).homEquiv_naturality_left _ _)

/-- For an affine bundle, the inverse images determine the maps to the twists of the constant
sheaf. -/
theorem eq_zero_of_comp_unit {ι : Type} [Finite ι] (h : P.map.IsAffineBundle ι) {b : ℤ}
    {X : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))} {x : X ⟶ constantTwist F ℓ S b}
    (hx : x ≫ ClosedOver.unit hP.hasFullSupport b = 0) : x = 0 := by
  have h₁ := isImageBasis_twistIso (.ofIsLeftAdjoint (inverseImage (F := F) h.isSmooth ℤ_[ℓ]))
    (constantIso F h.isSmooth ℓ) b fun X m ↦ bijective_mapExtAddHom_constantSheaf h X ∅ b m
  have := isIso_toSections hP (constantTwist F ℓ P.source b)
  have h₂ : (inverseImage P.isSmooth ℤ_[ℓ]).mapDerivedPlus.map x ≫
      (twistIso (constantIso F P.isSmooth ℓ) b).hom = 0 := by
    refine zero_of_comp_mono (toSections hP.hasFullSupport (constantTwist F ℓ P.source b)) ?_
    refine ((P.directAdjunction F ℓ).homAddEquiv _ _).injective (Eq.trans ?_ (map_zero _).symm)
    exact (congrArg ((P.directAdjunction F ℓ).homEquiv _ _) (Category.assoc _ _ _)).trans
      (((P.directAdjunction F ℓ).homEquiv_naturality_left _ _).trans hx)
  exact congrFun ((h₁ X 0).unique (y₁ := fun _ ↦ x) (y₂ := 0) ((Fintype.sum_unique _).trans h₂)
    (by simp)) ()

/-- Let a product of differences of Chern classes and maps between neighbouring complexes determine
the maps before the inverse image. On the inverse images of the complexes, let there be maps that
agree with the Chern classes for the maps `x` to the constant sheaf. If the composite with the same
product for these maps is zero, then `x` is zero. The source of `P` is given by an equation. -/
theorem eq_zero_of_chain_comp_map {κ : Type*} {f : P.Hom Q} (hP : P.IsWhole) (hQ : Q.IsWhole)
    {ι : Type} [Finite ι] (hQ' : Q.map.IsAffineBundle ι) {T : QuotientStack k} (eP : P.source = T)
    {φ : Map T S} (hφ : φ.IsSmooth) (e' : HEq P.map φ) {η : κ → Character P.source}
    {η' : κ → Character T} (eη : HEq η η') {e : κ → ∀ n, K n ⟶ K (n + 1)}
    {Φ : MvPolynomial (κ ⊕ κ) ℤ →ₐ[ℤ] Module.End ℤ (∀ n b, K n ⟶ P.image F ℓ b)}
    (h₁ : ∀ s, Φ (X (.inl s)) = fromNext (e s)) (h₂ : ∀ s, Φ (X (.inr s)) = mulNext K c (η s))
    {m : ℕ} {p : Fin m → κ × κ} (hp : ∀ v, Φ (∏ i, (X (.inr (p i).1) - X (.inl (p i).2)))
      (toFamily (fun b ↦ f.pull F ℓ b) v) 0 = 0 → v 0 = 0)
    {a : κ → ∀ n, (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus.obj (K n) ⟶
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (K (n + 1))}
    (ha : ∀ s t n, a s n ≫ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (e t (n + 1)) =
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (e t n) ≫ a s (n + 1))
    {x : ∀ n b, K n ⟶ constantTwist F ℓ S b} (hx : ∀ s n (b b' : ℤ) (h : b + 1 = b'),
      a s n ≫ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (x (n + 1) b') ≫
          (twistIso (constantIso F hφ ℓ) b').hom =
        ((inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (x n b) ≫
          (twistIso (constantIso F hφ ℓ) b).hom) ≫ chernMap c (η' s) h)
    (h : ∀ b, chain (fun i n ↦ a (p i).1 n - (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map
      (e (p i).2 n)) ≫ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (x m b) = 0) : x 0 = 0 := by
  subst eP
  obtain rfl := eq_of_heq e'
  obtain rfl := eq_of_heq eη
  obtain ⟨v', h₃, h₄⟩ := exists_map_eq_prod_apply (f := toImages (F := F) (ℓ := ℓ) (K := K) hP)
    (Φ := Φ) (x := fun s _ _ ↦ chernMap c (η s)) (fun s v ↦ by rw [h₁, toImages_fromNext])
    (fun s v ↦ by rw [h₂, toImages_chernMap]) ha
    (fun s s' _ _ _ h h' ↦ chernMap_comp_chernMap c (η s) (η s') h h') p
    (v := fun n b ↦ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (x n b) ≫
      (twistIso (constantIso F hφ ℓ) b).hom)
    fun s ↦ funext fun n ↦ funext fun b ↦ hx s n _ _ (sub_add_cancel b 1)
  have h₅ : toFamily (fun b ↦ f.pull F ℓ b) (toFamily (fun b ↦ ClosedOver.unit hQ.hasFullSupport
      b) x) = toFamily (fun b ↦ ClosedOver.unit hP.hasFullSupport b) x :=
    funext fun n ↦ funext fun b ↦ (Category.assoc _ _ _).trans
      (congrArg (x n b ≫ ·) (ClosedOver.unit_comp_pull hP.hasFullSupport f hQ.hasFullSupport b))
  have h₆ := hp (toFamily (fun b ↦ ClosedOver.unit hQ.hasFullSupport b) x) (by
    rw [h₅, ← toImages_map (hP := hP) x, ← h₄]
    refine toImages_apply_eq_zero (funext fun b ↦ (h₃ b).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h b)).trans zero_comp))
  exact funext fun b ↦ eq_zero_of_comp_unit (hP := hQ) hQ' (congrFun h₆ b)

end Adjuncts

end FurtherNotions.WebsterWilliamson
