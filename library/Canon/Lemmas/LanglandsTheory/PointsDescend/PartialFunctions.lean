import Canon.Lemmas.LanglandsTheory.PointsDescend.NodeDiscAffine
import Canon.Lemmas.LanglandsStatement.Hecke.BandIdeal
import Canon.Lemmas.LanglandsStatement.Hecke.DiscBand

/-!
# Functions on partly punctured discs among those on the punctured disc

The disc of a tuple off the graphs of some of its points is affine, the functions that vanish on
these graphs generate the unit ideal there, and a power of each of them carries every function
there into those on the disc.  So whether a function on the punctured disc comes from a partly
punctured one can be decided over larger parameters.

## Main results

* `LanglandsTheory.PointsDescend.map_prod_pointDiscIdeal_eq_top`
* `LanglandsTheory.PointsDescend.exists_pow_mul_mem_range_toPuncturedAt`
* `LanglandsTheory.PointsDescend.injective_discFunctionsMap_punctured`
* `LanglandsTheory.PointsDescend.mem_range_discFunctionsMap_of_injective`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open BeilinsonDrinfeldGrassmannian (IsBandIdeal)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.PointsDescend

section Abstract

variable {O B K : Type u} [CommRing O] [CommRing B] [CommRing K] (φ : O →+* B) (ψ : B →+* K)
  {J : Ideal O}

/-- An ideal that contains a power of the image of each element of an ideal generating the unit
ideal is the unit ideal. -/
theorem eq_top_of_pow_map_mem (hJ : J.map φ = ⊤) {𝔠 : Ideal B}
    (h : ∀ t ∈ J, ∃ N : ℕ, φ t ^ N ∈ 𝔠) : 𝔠 = ⊤ :=
  Ideal.radical_eq_top.1 (top_unique (hJ.ge.trans (Ideal.map_le_iff_le_comap.2 fun t ht =>
    Ideal.mem_radical_iff.2 (h t ht))))

/-- An element is in the image when so are its multiples by powers of such elements. -/
theorem mem_range_of_pow_mul_mem (hJ : J.map φ = ⊤) {κ : K}
    (h : ∀ t ∈ J, ∃ N : ℕ, ψ (φ t) ^ N * κ ∈ ψ.range) : κ ∈ ψ.range := by
  let _ : Algebra B K := ψ.toAlgebra
  let 𝔠 : Ideal B :=
    (LinearMap.range (Algebra.linearMap B K)).comap (LinearMap.toSpanSingleton B K κ)
  have h𝔠 : (1 : B) ∈ 𝔠 := by
    rw [eq_top_of_pow_map_mem φ hJ (𝔠 := 𝔠) fun t ht => ?_]
    · trivial
    obtain ⟨N, b, hb⟩ := h t ht
    exact ⟨N, b, hb.trans (by rw [← map_pow]; rfl)⟩
  obtain ⟨b, hb⟩ := h𝔠
  exact ⟨b, hb.trans (one_smul _ _)⟩

/-- A map is injective when it is so on the elements into which powers of such elements carry
all. -/
theorem injective_of_pow_mul_mem (hJ : J.map φ = ⊤)
    (h : ∀ t ∈ J, ∀ b, ∃ (N : ℕ) (a : O), φ t ^ N * b = φ a)
    (hinj : Function.Injective fun a => ψ (φ a)) : Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  refine (one_mul b).symm.trans ?_
  have h1 : (1 : B) ∈ LinearMap.ker (LinearMap.toSpanSingleton B B b) := by
    rw [eq_top_of_pow_map_mem φ hJ (𝔠 := LinearMap.ker (LinearMap.toSpanSingleton B B b))
      fun t ht => ?_]
    · trivial
    obtain ⟨N, a, ha⟩ := h t ht b
    have h0 : a = 0 := hinj (by
      show ψ (φ a) = ψ (φ 0)
      rw [← ha, map_mul, hb, mul_zero, map_zero, map_zero])
    exact ⟨N, ha.trans (h0.symm ▸ map_zero φ)⟩
  exact h1

end Abstract

/-- On an affine scheme a power of a function whose non-vanishing locus lies in an affine open
carries every function there into the global ones. -/
theorem exists_pow_mul_eq_res {Y : Scheme.{u}} [IsAffine Y] {U : Y.Opens} (hU : IsAffineOpen U)
    (f : Γ(Y, ⊤)) (hf : Y.basicOpen f ≤ U) (b : Γ(Y, U)) :
    ∃ (N : ℕ) (a : Γ(Y, ⊤)), (Y.presheaf.map (homOfLE le_top).op).hom f ^ N * b =
      (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom a := by
  let ρ := (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  let V : Y.Opens := Y.basicOpen f
  have hV : V = Y.basicOpen (ρ f) := by
    show V = Y.basicOpen ((Y.presheaf.map (homOfLE le_top).op).hom f)
    rw [Scheme.basicOpen_res]
    exact (inf_eq_right.2 hf).symm
  let iU : V ⟶ U := homOfLE hf
  let iT : V ⟶ ⊤ := homOfLE le_top
  let _ : Algebra Γ(Y, U) Γ(Y, V) := (Y.presheaf.map iU.op).hom.toAlgebra
  let _ : Algebra Γ(Y, ⊤) Γ(Y, V) := (Y.presheaf.map iT.op).hom.toAlgebra
  have : IsLocalization.Away (ρ f) Γ(Y, V) := hU.isLocalization_of_eq_basicOpen _ iU hV
  have : IsLocalization.Away f Γ(Y, V) :=
    (isAffineOpen_top Y).isLocalization_of_eq_basicOpen f iT rfl
  have hres : ∀ a, algebraMap Γ(Y, U) Γ(Y, V) (ρ a) = algebraMap Γ(Y, ⊤) Γ(Y, V) a := fun a => by
    show (Y.presheaf.map iU.op).hom ((Y.presheaf.map _).hom a) = (Y.presheaf.map iT.op).hom a
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f (algebraMap Γ(Y, U) Γ(Y, V) b)
  rw [← hres, ← hres] at ha
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (S := Γ(Y, V)) (x := ρ f)
    (a := ρ f ^ n * b) (b := ρ a)
    ((map_mul _ _ _).trans ((congrArg (· * _) (map_pow _ _ _)).trans ((mul_comm _ _).trans ha)))
  refine ⟨m + n, f ^ m * a, ?_⟩
  show ρ f ^ (m + n) * b = ρ (f ^ m * a)
  rw [map_mul, map_pow, pow_add, mul_assoc]
  exact hm

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]

section Tuple

variable (x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)) (P : Set I) [Fintype P]

omit [IsAlgClosed k] in
/-- The product of the ideals of the graphs of some of the points lies in each. -/
theorem prod_pointDiscIdeal_le_of_mem {i : I} (hi : i ∈ P) :
    ∏ p : P, pointDiscIdeal x p ≤ pointDiscIdeal x i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨i, hi⟩ : P))]
  exact Ideal.mul_le_left

/-- **Functions that vanish on some of the graphs generate the unit ideal off them.** -/
theorem map_prod_pointDiscIdeal_eq_top :
    (∏ p : P, pointDiscIdeal x p).map (toPuncturedAt x P).hom = ⊤ := by
  have hU := (isDiscInclusion_discInclusion x).isAffineOpen_puncturedAt P
  have hV : hU.fromSpec = Spec.map (toPuncturedAt x P) := by
    refine ((isAffineOpen_top (Spec (discRing x))).map_fromSpec hU
      (homOfLE le_top).op).symm.trans ?_
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
    exact (Spec.map_comp _ _).symm
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  let p : Spec (puncturedAtFunctions x P) := ⟨𝔪, h𝔪.isPrime⟩
  have hmem : Spec.map (toPuncturedAt x P) p ∈ puncturedAt x P :=
    hV ▸ (hU.opensRange_fromSpec.le ⟨p, rfl⟩)
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_le (h𝔪.isPrime.comap (toPuncturedAt x P).hom)).1
    (Ideal.map_le_iff_le_comap.1 hle)
  exact hmem (Set.mem_iUnion₂.2 ⟨i, i.2, fun t ht => hi ht⟩)

omit [Fintype P] in
/-- **A power of a function that vanishes on some of the graphs carries a function off them into
those on the disc.** -/
theorem exists_pow_mul_mem_range_toPuncturedAt {t : discRing x}
    (ht : ∀ i ∈ P, t ∈ pointDiscIdeal x i) (b : puncturedAtFunctions x P) :
    ∃ (N : ℕ) (a : discRing x),
      (toPuncturedAt x P).hom t ^ N * b = (toPuncturedAt x P).hom a := by
  let f := (Scheme.ΓSpecIso (discRing x)).inv.hom t
  have hf : (Spec (discRing x)).basicOpen f ≤ puncturedAt x P := by
    intro q hq hmem
    obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.1 hmem
    have hq' : q ∈ PrimeSpectrum.basicOpen t := (basicOpen_eq_of_affine t).le hq
    exact hq' (hz (ht i hi))
  obtain ⟨N, a, ha⟩ := exists_pow_mul_eq_res
    ((isDiscInclusion_discInclusion x).isAffineOpen_puncturedAt P) f hf b
  obtain ⟨a, rfl⟩ : ∃ a', (Scheme.ΓSpecIso (discRing x)).inv.hom a' = a :=
    ⟨_, (Scheme.ΓSpecIso (discRing x)).commRingCatIsoToRingEquiv.symm_apply_apply a⟩
  exact ⟨N, a, ha⟩

end Tuple

section Change

variable {A : Type u} [CommRing A] [Algebra k A] {g : R →ₐ[k] A}
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}

/-- **A function on the punctured disc that over larger parameters comes from the disc comes from
it.** -/
theorem mem_range_discRing_of_injective (hy : ∀ j, y j = algHomEquivSpec g ≫ x j)
    (hg : Function.Injective g) {κ : puncturedRing x}
    (h : puncturedHom hy κ ∈ (algebraMap (discRing y) (puncturedRing y)).range) :
    κ ∈ (algebraMap (discRing x) (puncturedRing x)).range := by
  let _ : Algebra R A := g.toRingHom.toAlgebra
  let _ : Algebra (discRing x) (discRing y) := (discHom hy).toRingHom.toAlgebra
  obtain ⟨𝔞, h𝔞⟩ := (isBandIdeal_discKer x).exists_ideal_mem_range_iff κ
  have hθ : ∀ e : ℕ, ∃ θ : A ⊗[R] (discRing x ⧸ discKer x 0 ^ e) →+ discRing y ⧸ discKer y 0 ^ e,
      Function.Injective θ ∧ ∀ s, θ (1 ⊗ₜ Ideal.Quotient.mk _ s) =
        Ideal.Quotient.mk _ (algebraMap (discRing x) (discRing y) s) := fun e => by
    obtain ⟨θ, hθb, hθe⟩ := exists_quotient_change_discHom hy e
    refine ⟨θ, hθb.1, fun s => (hθe 1 s).trans (congrArg _ ?_)⟩
    rw [map_one, one_mul]
    rfl
  have hbot : 𝔞 = ⊥ := le_bot_iff.1 (((h𝔞 A (discRing y) (puncturedRing y) (discKer y 0)
    (puncturedHom hy).toRingHom (isBandIdeal_discKer y) (map_discKer_discHom hy)
    (fun s => puncturedHom_algebraMap hy s) hθ).1 h).trans
      ((RingHom.injective_iff_ker_eq_bot _).1 hg).le)
  refine (h𝔞 R (discRing x) (puncturedRing x) (discKer x 0) (RingHom.id _)
    (isBandIdeal_discKer x) (Ideal.map_id _) (fun _ => rfl) (fun e =>
      ⟨(TensorProduct.lid R (discRing x ⧸ discKer x 0 ^ e)).toLinearMap.toAddMonoidHom,
        (TensorProduct.lid R _).injective, fun s => by simp⟩)).2 (by rw [hbot]; exact bot_le)

end Change

/-- A disc with other punctured points. -/
abbrev puncture (D : PuncturedDiscData X) (p : Finset (testScheme D.algebra ⟶ X))
    (hp : p ⊆ D.points) : PuncturedDiscData X where
  algebra := D.algebra
  points := D.points
  punctured := p
  punctured_subset := hp

variable {D D' : PuncturedDiscData X} {p : Finset (testScheme D.algebra ⟶ X)} {hp : p ⊆ D.points}

omit [IsAlgClosed k] in
/-- With the algebra unchanged the restrictions are those from the disc. -/
theorem discFunctionsMap_toPuncturedAt (f : D ⟶ puncture D p hp) (hf : f.map = 𝟙 D.algebra)
    (s : discRing D.tuple) :
    discFunctionsMap f ((toPuncturedAt D.tuple D.puncturedLabels).hom s) =
      (toPuncturedAt D.tuple (puncture D p hp).puncturedLabels).hom s := by
  have h : toPuncturedAt D.tuple D.puncturedLabels ≫ PuncturedDiscData.functionsMap f =
      toPuncturedAt D.tuple (puncture D p hp).puncturedLabels := by
    refine (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap
      (PuncturedDiscData.puncturedAt_le f)).trans ?_
    rw [(PuncturedDiscData.isSubtuple f).discMap_id
      ((congrArg testHom hf).trans (PuncturedDiscData.testHom_id D.algebra))]
    exact Category.id_comp _
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) s

omit [IsAlgClosed k] in
/-- Composites of restrictions. -/
theorem discFunctionsMap_comp {D₁ D₂ D₃ : PuncturedDiscData X} (f : D₁ ⟶ D₂)
    (g : D₂ ⟶ D₃) (h : D₁ ⟶ D₃) (e : f.map ≫ g.map = h.map) (s : discFunctions D₁) :
    discFunctionsMap g (discFunctionsMap f s) = discFunctionsMap h s := by
  obtain rfl : f ≫ g = h := PuncturedDiscData.Hom.ext e
  rw [discFunctionsMap, discFunctionsMap, discFunctionsMap, Functor.map_comp]
  rfl

/-- **The functions on a partly punctured disc are functions on the punctured disc.** -/
theorem injective_discFunctionsMap_punctured (hD : D.punctured = ∅) (v : D ⟶ puncture D p hp)
    (hv : v.map = 𝟙 D.algebra) (w : puncture D p hp ⟶ punctureAll D) (hw : w.map = 𝟙 D.algebra) :
    Function.Injective (discFunctionsMap w) := by
  classical
  obtain ⟨χ, χK, hχ, hK, hsq, -⟩ := exists_discFunctions_iso (D := D) (x := D.tuple) hD
    Subtype.val_injective (fun i => i.2) fun q hq => ⟨⟨q, hq⟩, rfl⟩
  have hinj : Function.Injective (discFunctionsMap (toPunctureAll D)) := fun a b e =>
    hχ.1 ((isBandIdeal_discKer D.tuple).injective (by
      rw [← hsq, ← hsq, e]))
  have hJ := map_prod_pointDiscIdeal_eq_top D.tuple (puncture D p hp).puncturedLabels
  refine injective_of_pow_mul_mem (toPuncturedAt D.tuple _).hom (discFunctionsMap w).toRingHom hJ
    (fun t ht b => exists_pow_mul_mem_range_toPuncturedAt D.tuple _ (fun i hi =>
      prod_pointDiscIdeal_le_of_mem _ _ hi ht) b) fun a₁ a₂ e => ?_
  refine (LanglandsSpectral.bijective_toPuncturedAt hD).1 (hinj ?_)
  have h : ∀ a, discFunctionsMap w ((toPuncturedAt D.tuple _).hom a) =
      discFunctionsMap (toPunctureAll D)
        ((toPuncturedAt D.tuple D.puncturedLabels).hom a) := fun a =>
    (congrArg (discFunctionsMap w) (discFunctionsMap_toPuncturedAt v hv a)).symm.trans
      (discFunctionsMap_comp v w _ (by rw [hv, hw]; exact Category.id_comp _) _)
  exact (h a₁).symm.trans (e.trans (h a₂))

variable {p' : Finset (testScheme D'.algebra ⟶ X)} {hp' : p' ⊆ D'.points}

/-- **A function on the punctured disc that over larger parameters comes from a partly punctured
disc comes from it.** -/
theorem mem_range_discFunctionsMap_of_injective (hD : D.punctured = ∅) (hD' : D'.punctured = ∅)
    (f : D ⟶ D') (hf : Function.Injective f.map.hom)
    {x : I → ((Spec (.of D.algebra)).asOver (Spec (.of k)) ⟶ X)} (hx : Function.Injective x)
    (hmem : ∀ i, x i ∈ D.points) (hall : ∀ q ∈ D.points, ∃ i, x i = q)
    {y : I → ((Spec (.of D'.algebra)).asOver (Spec (.of k)) ⟶ X)} (hy' : Function.Injective y)
    (hmem' : ∀ i, y i ∈ D'.points) (hall' : ∀ q ∈ D'.points, ∃ i, y i = q)
    (hy : ∀ j, y j = algHomEquivSpec f.map.hom ≫ x j)
    (hpp : ∀ q' ∈ p', ∃ q ∈ p, testHom f.map ≫ q = q')
    (v : D ⟶ puncture D p hp) (hv : v.map = 𝟙 D.algebra)
    (w : puncture D p hp ⟶ punctureAll D) (hw : w.map = 𝟙 D.algebra)
    (v' : D' ⟶ puncture D' p' hp') (hv' : v'.map = 𝟙 D'.algebra)
    (w' : puncture D' p' hp' ⟶ punctureAll D') (hw' : w'.map = 𝟙 D'.algebra)
    (fK : punctureAll D ⟶ punctureAll D') (hfK : fK.map = f.map)
    {κ : discFunctions (punctureAll D)}
    (h : discFunctionsMap fK κ ∈ (discFunctionsMap w').range) :
    κ ∈ (discFunctionsMap w).range := by
  classical
  obtain ⟨χ, χK, hχ, hK, hsq, hχe⟩ := exists_discFunctions_iso hD hx hmem hall
  obtain ⟨χ', χK', hχ', hK', hsq', hχe'⟩ := exists_discFunctions_iso hD' hy' hmem' hall'
  have hnat := puncturedFunctions_natural hχ hK hsq hsq' fK hfK hy
    (discFunctions_natural hD hx hmem hy' hmem' hχe hχe' f hy)
  obtain ⟨b', hb'⟩ := h
  have hJ := map_prod_pointDiscIdeal_eq_top D.tuple (puncture D p hp).puncturedLabels
  refine mem_range_of_pow_mul_mem (toPuncturedAt D.tuple _).hom (discFunctionsMap w).toRingHom hJ
    fun t ht => ?_
  -- over the larger parameters a power of the function carries the given one into the disc
  let t' := (PuncturedDiscData.isSubtuple f).discMap.hom t
  have ht' : ∀ i ∈ (puncture D' p' hp').puncturedLabels, t' ∈ pointDiscIdeal D'.tuple i := by
    intro i hi
    obtain ⟨q, hq, e⟩ := hpp i.1 hi
    rw [← (PuncturedDiscData.isSubtuple f).map_pointDiscIdeal (i := ⟨q, hp hq⟩) e]
    exact Ideal.mem_map_of_mem _
      (prod_pointDiscIdeal_le_of_mem D.tuple (puncture D p hp).puncturedLabels (i := ⟨q, hp hq⟩)
        hq ht)
  obtain ⟨N, a', ha'⟩ := exists_pow_mul_mem_range_toPuncturedAt D'.tuple _ ht' b'
  refine ⟨N, ?_⟩
  let s := (toPuncturedAt D.tuple D.puncturedLabels).hom t
  have hs : discFunctionsMap f s = (toPuncturedAt D'.tuple D'.puncturedLabels).hom t' :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap
        (PuncturedDiscData.puncturedAt_le f))) t
  have hto : ∀ b, discFunctionsMap w' (discFunctionsMap v' b) =
      discFunctionsMap (toPunctureAll D') b := fun b =>
    discFunctionsMap_comp v' w' _ (by rw [hv', hw']; exact Category.id_comp _) b
  have hto₀ : ∀ b, discFunctionsMap w (discFunctionsMap v b) =
      discFunctionsMap (toPunctureAll D) b := fun b =>
    discFunctionsMap_comp v w _ (by rw [hv, hw]; exact Category.id_comp _) b
  have hr : discFunctionsMap fK (discFunctionsMap (toPunctureAll D) s ^ N * κ) =
      discFunctionsMap (toPunctureAll D')
        ((toPuncturedAt D'.tuple D'.puncturedLabels).hom a') := by
    have e : discFunctionsMap fK (discFunctionsMap (toPunctureAll D) s) =
        discFunctionsMap (toPunctureAll D') (discFunctionsMap f s) :=
      (discFunctionsMap_comp _ fK (toPunctureAll D ≫ fK) rfl s).trans
        (discFunctionsMap_comp f (toPunctureAll D') (toPunctureAll D ≫ fK)
          ((Category.comp_id _).trans (hfK.symm.trans (Category.id_comp _).symm)) s).symm
    have e₁ : discFunctionsMap (toPunctureAll D') (discFunctionsMap f s) =
        discFunctionsMap w' ((toPuncturedAt D'.tuple _).hom t') :=
      (congrArg _ hs).trans ((hto _).symm.trans
        (congrArg (discFunctionsMap w') (discFunctionsMap_toPuncturedAt v' hv' t')))
    rw [map_mul, map_pow, e, e₁, ← hb']
    refine ((congrArg (· * discFunctionsMap w' b') (map_pow (discFunctionsMap w') _ N).symm).trans
      (map_mul (discFunctionsMap w') _ _).symm).trans ?_
    exact (congrArg (discFunctionsMap w') ha').trans
      ((congrArg (discFunctionsMap w') (discFunctionsMap_toPuncturedAt v' hv' a')).symm.trans
        (hto _))
  obtain ⟨a, ha⟩ := mem_range_discRing_of_injective hy hf
    (κ := χK (discFunctionsMap (toPunctureAll D) s ^ N * κ))
    ⟨χ' ((toPuncturedAt D'.tuple D'.puncturedLabels).hom a'),
      (hsq' _).symm.trans ((congrArg χK' hr).symm.trans (hnat _))⟩
  obtain ⟨a, rfl⟩ := hχ.2 a
  refine ⟨discFunctionsMap v a, (hto₀ a).trans ?_⟩
  refine (hK.1 ((hsq a).trans ha)).trans (congrArg (fun z => z ^ N * κ) ?_)
  exact (hto₀ s).symm.trans
    (congrArg (discFunctionsMap w) (discFunctionsMap_toPuncturedAt v hv t))

end LanglandsTheory.PointsDescend
