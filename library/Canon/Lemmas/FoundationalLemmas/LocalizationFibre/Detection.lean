import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Basic
import Canon.Lemmas.FoundationalLemmas.MaxOrder.Localization
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Which edges every localization inverts

Every edge that a localization `C^⊗ ⟶ C[W⁻¹]^⊗` inverts is inverted by every map of `C^⊗` into a
quasicategory that inverts `W^⊗`. For `(ℕ, ≤, max)` and the class `W` of inequalities with equal
supports this gives, for every localization, that an edge over `id_⟨n⟩` is inverted exactly when
all its components lie in `W`, and that the fibre over `⟨1⟩` is the localization at `W`.

## Main results

* `FoundationalLemmas.LocalizationFibre.isInvertibleEdge_app_of_loc`: the detection.
* `FoundationalLemmas.LocalizationFibre.isInvertibleEdge_loc_sameSupport_iff`: the edges inverted by
  every localization of `(ℕ, ≤, max)^⊗`.
* `FoundationalLemmas.LocalizationFibre.isLocalizationAt_underlyingMap_sameSupport`: the fibre over
  `⟨1⟩` of every localization of `(ℕ, ≤, max)^⊗`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open CobordismGeneral.Localisation InfinityCat.RelativeLocalization

noncomputable section

namespace FoundationalLemmas.LocalizationFibre

/-- An edge inverted by a localization is inverted by every map that inverts `W^⊗`. -/
theorem isInvertibleEdge_app_of_loc {O E : SSet.{u}} [Quasicategory O] [Quasicategory E]
    {p : O ⟶ finPointedNerve.{u}} {W : (underlyingCategory p) _⦋1⦌ → Prop}
    (L : SymmetricMonoidalLocalization p W) (g : O ⟶ E)
    (hg : ∀ e, IsTensorWeakEquivalence p W e → E.IsInvertibleEdge (g.app _ e)) {e : O _⦋1⦌}
    (he : L.total.IsInvertibleEdge (L.loc.app _ e)) : E.IsInvertibleEdge (g.app _ e) := by
  have : Quasicategory L.total :=
    SSet.quasicategory_of_innerFibrations_finPointedNerve L.proj L.isIsofibration.1
  obtain ⟨T, hT⟩ := exists_extension L.isLocalization inferInstance g hg
  have h : InfinityCat.IsInvertibleEdge ((Edge.mk' e).map (L.loc ≫ T)) :=
    (InfinityCat.isInvertibleEdge_iff_edge _).2
      (InfinityCat.LocalizationExistence.isInvertibleEdge_app T he)
  exact (InfinityCat.isInvertibleEdge_iff_edge _).1
    ((InfinityCat.isInvertibleEdge_map_iff_of_areNaturallyEquivalent
      (areNaturallyEquivalent_of_natEquiv hT) (Edge.mk' e)).1 h)

open MaxOrder

/-- Every localization of `(ℕ, ≤, max)^⊗` at the inequalities with equal supports inverts an
inequality of families over `id_⟨n⟩` exactly when all of its components lie in that class. -/
theorem isInvertibleEdge_loc_sameSupport_iff
    (L : SymmetricMonoidalLocalization (proj ℕ) SameSupport) {n : ℕ} {a b : Fin n → ℕ}
    (h : a ≤ b) :
    L.total.IsInvertibleEdge (L.loc.app _ (edge (idHom h))) ↔ ∀ i, (0 < a i ↔ 0 < b i) := by
  have := quasicategory_of_innerFibrations_finPointedNerve _ (innerFibrations_proj ℕ)
  have := quasicategory_of_innerFibrations_finPointedNerve _ (innerFibrations_proj Bool)
  exact ⟨fun he => (isInvertibleEdge_loc_idHom_iff h).1
      (isInvertibleEdge_app_of_loc L supportMap (fun _ => isInvertibleEdge_supportMap) he),
    fun hab => L.isLocalization.1 _ ((isTensorWeakEquivalence_idHom_iff h).2 hab)⟩

/-- Families have coCartesian lifts of pointed maps: the joins over the fibres. -/
theorem exists_isStronglyCocartesian_forget (d : Family ℕ) {i : FinPointed}
    (f : (forget ℕ).obj d ⟶ i) :
    ∃ (d' : Family ℕ) (φ : d ⟶ d'), (forget ℕ).IsStronglyCocartesian f φ := by
  refine ⟨⟨i, push f d.val⟩, toPush f d.val, ?_⟩
  refine { toIsHomLift := IsHomLift.map (forget ℕ) (toPush f d.val),
           universal_property' := fun {c} g φ' hφ' => ?_ }
  have hc : φ'.1 = f ≫ g := by
    have := IsHomLift.eq_of_isHomLift (forget ℕ) (f ≫ g) φ'
    exact this.symm
  have hle : ∀ j k, g.hom.toFun (some j) = some k → push f d.val j ≤ c.val k := fun j k hjk =>
    Finset.sup_le fun l hl => φ'.2 l k (by
      rw [hc]
      change g.hom.toFun (f.hom.toFun (some l)) = _
      rw [(Finset.mem_filter.1 hl).2, hjk])
  refine ⟨⟨g, hle⟩, ⟨IsHomLift.map (forget ℕ) (⟨g, hle⟩ : (⟨i, push f d.val⟩ : Family ℕ) ⟶ c),
    Subtype.ext hc.symm⟩, fun h ⟨hh, _⟩ => Subtype.ext ?_⟩
  exact (IsHomLift.eq_of_isHomLift (forget ℕ) g h).symm

/-- A morphism of families is in `W^⊗` exactly when it lies over an identity and keeps the
supports. -/
theorem tensorClass_sameSupport_iff {x y : Family ℕ} (f : x ⟶ y) :
    tensorClass (forget ℕ) SameSupport f ↔
      (forget ℕ).IsHomLift (𝟙 x.card) f ∧
        ∀ i j, f.1.hom.toFun (some i) = some j → (0 < x.val i ↔ 0 < y.val j) := by
  constructor
  · intro hf
    obtain ⟨n, hn, -⟩ := id hf
    obtain ⟨a, b, g, hg, he⟩ := exists_edge_eq _ _ hn
    have h : a ≤ b := fun i => g.2 i i (by rw [hg]; rfl)
    obtain rfl : g = idHom h := Subtype.ext hg
    obtain ⟨rfl, rfl, hfg⟩ := (InfinityCat.mk₁_eq_mk₁_iff f (idHom h)).1 (congrArg ULift.down he)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hfg
    subst hfg
    refine ⟨IsHomLift.map (forget ℕ) (idHom h), fun i j hij => ?_⟩
    obtain rfl : i = j := Option.some_injective _ hij
    exact (isTensorWeakEquivalence_idHom_iff h).1 hf i
  · rintro ⟨hf, hs⟩
    obtain ⟨X, a⟩ := x
    obtain ⟨Y, b⟩ := y
    obtain rfl : Y = X := IsHomLift.codomain_eq (forget ℕ) (𝟙 X) f
    have hf1 : f.1 = 𝟙 Y := (IsHomLift.eq_of_isHomLift (forget ℕ) (𝟙 Y) f).symm
    have h : a ≤ b := fun i => f.2 i i (by rw [hf1]; rfl)
    obtain rfl : f = idHom h := Subtype.ext hf1
    exact (isTensorWeakEquivalence_idHom_iff h).2 fun i => hs i i rfl

/-- The class `W^⊗` of families is stable. -/
theorem isStableVertical_sameSupport :
    IsStableVertical (forget ℕ) (tensorClass (forget ℕ) SameSupport) where
  vertical a b f hf := ((tensorClass_sameSupport_iff f).1 hf).1
  iso a b f _ hf := by
    refine (tensorClass_sameSupport_iff f).2 ⟨hf, fun i j hij => ⟨fun h => h.trans_le (f.2 i j hij),
      fun h => h.trans_le ((inv f).2 j i ?_)⟩⟩
    have e := congrArg (fun g => g.1.hom.toFun (some i)) (IsIso.hom_inv_id f)
    change (inv f).1.hom.toFun (f.1.hom.toFun (some i)) = some i at e
    rwa [hij] at e
  comp a b d f g hf hg := by
    obtain ⟨hf₁, hf₂⟩ := (tensorClass_sameSupport_iff f).1 hf
    obtain ⟨hg₁, hg₂⟩ := (tensorClass_sameSupport_iff g).1 hg
    refine (tensorClass_sameSupport_iff _).2 ⟨?_, fun i k hik => ?_⟩
    · obtain ⟨A, va⟩ := a
      obtain ⟨B, vb⟩ := b
      obtain rfl : B = A := IsHomLift.codomain_eq (forget ℕ) (𝟙 A) f
      exact IsHomLift.comp_lift_id_right' (forget ℕ) (𝟙 B) f B g
    · change g.1.hom.toFun (f.1.hom.toFun (some i)) = some k at hik
      cases hij : f.1.hom.toFun (some i) with
      | none =>
        rw [hij, show g.1.hom.toFun none = none from g.1.hom.map_point] at hik
        exact absurd hik (by simp)
      | some j => exact (hf₂ i j hij).trans (hg₂ j k (by rwa [hij] at hik))
  transport a a' b b' i j f φ φ' w w' hφ hφ' hw' e hw := by
    obtain ⟨hv, hs⟩ := (tensorClass_sameSupport_iff w).1 hw
    obtain ⟨A, va⟩ := a
    obtain ⟨B, vb⟩ := b
    obtain ⟨A', va'⟩ := a'
    obtain ⟨B', vb'⟩ := b'
    obtain rfl : B = A := IsHomLift.codomain_eq (forget ℕ) (𝟙 A) w
    have hw1 : w.1 = 𝟙 B := (IsHomLift.eq_of_isHomLift (forget ℕ) (𝟙 B) w).symm
    obtain rfl : A' = j := IsHomLift.codomain_eq (forget ℕ) f φ
    obtain rfl : B = i := IsHomLift.domain_eq (forget ℕ) f φ
    obtain rfl : B' = A' := IsHomLift.codomain_eq (forget ℕ) (𝟙 A') w'
    have hφ1 : φ.1 = f := (IsHomLift.eq_of_isHomLift (forget ℕ) f φ).symm
    have hφ1' : φ'.1 = f := (IsHomLift.eq_of_isHomLift (forget ℕ) f φ').symm
    refine (tensorClass_sameSupport_iff w').2 ⟨hw', fun k l hkl => ?_⟩
    rw [show w'.1 = 𝟙 B' from (IsHomLift.eq_of_isHomLift (forget ℕ) (𝟙 B') w').symm] at hkl
    obtain rfl : k = l := Option.some_injective _ hkl
    have key : ∀ {v : Fin B → ℕ} {v' : Fin B' → ℕ}
        (ψ : (⟨B, v⟩ : Family ℕ) ⟶ ⟨B', v'⟩), (forget ℕ).IsStronglyCocartesian f ψ →
        (0 < v' k ↔ ∃ i, f.hom.toFun (some i) = some k ∧ 0 < v i) := by
      intro v v' ψ hψ
      have hψ1 : ψ.1 = f := (IsHomLift.eq_of_isHomLift (forget ℕ) f ψ).symm
      have : (forget ℕ).IsHomLift (f ≫ 𝟙 B') (toPush f v) := by
        rw [Category.comp_id]
        exact IsHomLift.map (forget ℕ) (toPush f v)
      obtain ⟨χ, ⟨hχ, -⟩, -⟩ := hψ.universal_property' (𝟙 B') (toPush f v)
      have hle : v' k ≤ push f v k :=
        χ.2 k k (by
          rw [show χ.1 = 𝟙 B' from (IsHomLift.eq_of_isHomLift (forget ℕ) (𝟙 B') χ).symm]; rfl)
      refine ⟨fun h => ?_, fun ⟨l, hl, h⟩ => h.trans_le (ψ.2 l k (by rw [hψ1]; exact hl))⟩
      obtain ⟨l, hl, h'⟩ := Finset.lt_sup_iff.1 (h.trans_le hle)
      exact ⟨l, (Finset.mem_filter.1 hl).2, h'⟩
    refine (key φ hφ).trans (Iff.trans ?_ (key φ' hφ').symm)
    exact exists_congr fun l => and_congr_right fun _ => hs l l (by rw [hw1]; rfl)

/-- The fibre over `⟨1⟩` of every localization of `(ℕ, ≤, max)^⊗` at the inequalities with equal
supports is the localization of `(ℕ, ≤)` at them. -/
theorem isLocalizationAt_underlyingMap_sameSupport
    (L : SymmetricMonoidalLocalization (proj ℕ) SameSupport) :
    IsLocalizationAt SameSupport (underlyingMap L.loc L.loc_proj) :=
  isLocalizationAt_underlyingMap (fun d _ f => exists_isStronglyCocartesian_forget d f)
    isStableVertical_sameSupport L

end FoundationalLemmas.LocalizationFibre
