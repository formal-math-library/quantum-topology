import Canon.Lemmas.Skein.CharacterRing.Unknot
import Canon.Lemmas.Skein.Homotopy.TraceTriple
import Mathlib.Topology.UrysohnsLemma

/-!
# The sign of a framed link under a map

Let `f : M → B` be a continuous map from a Hausdorff manifold to a path-connected Hausdorff space,
and let `ε` be a homomorphism from the fundamental group of `B` to `{1, -1}`, a class of
`H¹(B; ℤ/2)`.  A framed link `L` of `M` has a sign: the product of the values of `ε` on the images
of its components.  The sign is invariant under isotopy, the three links of a skein triple have the
same sign, and a further trivial component does not change it.

## Main definitions and results

* `Skein.FramedLink.mapSign f ε L`: the sign.
* `Skein.FramedLink.HasCores.mapSign_eq`: it is a product over any family of core curves.
* `Skein.FramedLink.mapSign_eq_of_isotopic`, `mapSign_skeinTriple`, `mapSign_trivialUnion`.
* `Skein.FramedLink.mapSign_one`, `mapSign_mul`: dependence on `ε`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.FramedLink

open FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {B : Type*} [TopologicalSpace B] [PathConnectedSpace B] {b : B}

/-- A framed link has core curves, and elements of the fundamental group of `B` that represent
their images. -/
theorem exists_hasCores_map (f : C(M, B)) (b : B) (L : FramedLink I M) :
    ∃ (n : ℕ) (γ : Fin n → FundamentalGroup B b) (c : Fin n → C(Circle, M)),
      L.HasCores c ∧ ∀ i, RepresentsLoop (γ i) (f.comp (c i)) := by
  obtain ⟨n, c, hc⟩ := L.exists_hasCores
  choose γ hγ using fun i => exists_representsLoop b (f.comp (c i))
  exact ⟨n, γ, c, hc, hγ⟩

/-- The **sign of the framed link `L` under the map `f`**, for a homomorphism `ε` from the
fundamental group of the target to `{1, -1}`: the product of the values of `ε` on elements that
represent the images of the core curves of `L`. -/
def mapSign (f : C(M, B)) (ε : FundamentalGroup B b →* ℤˣ) (L : FramedLink I M) : ℤˣ :=
  ∏ i, ε ((L.exists_hasCores_map f b).choose_spec.choose i)

variable {f : C(M, B)} {ε ε' : FundamentalGroup B b →* ℤˣ}

omit [PathConnectedSpace B] in
/-- Corresponding families of curves have the same product of signs. -/
theorem prod_eq_of_homotopic {n n' : ℕ} {c : Fin n → C(Circle, M)} {c' : Fin n' → C(Circle, M)}
    {γ : Fin n → FundamentalGroup B b} {γ' : Fin n' → FundamentalGroup B b}
    (h : ∃ e : Fin n ≃ Fin n', ∀ i, (c i).Homotopic (c' (e i)) ∨
      (c i).Homotopic ((c' (e i)).comp Circle.invMap))
    (hγ : ∀ i, RepresentsLoop (γ i) (f.comp (c i)))
    (hγ' : ∀ i, RepresentsLoop (γ' i) (f.comp (c' i))) : ∏ i, ε (γ i) = ∏ i, ε (γ' i) := by
  obtain ⟨e, he⟩ := h
  have hconj : ∀ {g g' : FundamentalGroup B b}, IsConj g g' → ε g = ε g' := fun hg => by
    obtain ⟨a, ha⟩ := isConj_iff.1 hg
    rw [← ha, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  rw [← Equiv.prod_comp e fun j => ε (γ' j)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases he i with hi | hi
  · exact hconj (((hγ i).of_homotopic ((ContinuousMap.Homotopic.refl f).comp hi)).isConj
      (hγ' (e i)))
  · have h1 : RepresentsLoop (γ i)⁻¹ (f.comp (c' (e i))) :=
      ((hγ i).of_homotopic ((ContinuousMap.Homotopic.refl f).comp hi)).inv fun z => by simp
    rw [← hconj (h1.isConj (hγ' (e i))), map_inv, Int.units_inv_eq_self]

/-- The sign is the product over any family of core curves, for any choice of elements that
represent their images. -/
theorem HasCores.mapSign_eq [T2Space M] {L : FramedLink I M} {n : ℕ} {c : Fin n → C(Circle, M)}
    (hc : L.HasCores c) {γ : Fin n → FundamentalGroup B b}
    (hγ : ∀ i, RepresentsLoop (γ i) (f.comp (c i))) : L.mapSign f ε = ∏ i, ε (γ i) := by
  obtain ⟨c', hc', hγ'⟩ := (L.exists_hasCores_map f b).choose_spec.choose_spec
  exact prod_eq_of_homotopic (hc'.exists_equiv_homotopic hc) hγ' hγ

/-- Isotopic framed links have the same sign. -/
theorem mapSign_eq_of_isotopic [T2Space M] {L L' : FramedLink I M} (h : L.IsotopicB L')
    (f : C(M, B)) (ε : FundamentalGroup B b →* ℤˣ) : L.mapSign f ε = L'.mapSign f ε := by
  obtain ⟨n, γ, c, hc, hγ⟩ := L.exists_hasCores_map f b
  obtain ⟨n', γ', c', hc', hγ'⟩ := L'.exists_hasCores_map f b
  rw [hc.mapSign_eq hγ, hc'.mapSign_eq hγ']
  exact prod_eq_of_homotopic (hc.exists_equiv_homotopic_of_isotopic h hc') hγ hγ'

/-- The sign for the trivial homomorphism is `1`. -/
theorem mapSign_one (f : C(M, B)) (b : B) (L : FramedLink I M) :
    L.mapSign f (1 : FundamentalGroup B b →* ℤˣ) = 1 :=
  Finset.prod_eq_one fun _ _ => rfl

/-- The sign is multiplicative in the homomorphism. -/
theorem mapSign_mul (f : C(M, B)) (ε ε' : FundamentalGroup B b →* ℤˣ) (L : FramedLink I M) :
    L.mapSign f (ε * ε') = L.mapSign f ε * L.mapSign f ε' :=
  Finset.prod_mul_distrib

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A further trivial component does not change the sign. -/
theorem mapSign_trivialUnion [T2Space M] {L L' : FramedLink I M} (h : IsTrivialUnion o L L')
    (f : C(M, B)) (ε : FundamentalGroup B b →* ℤˣ) : L'.mapSign f ε = L.mapSign f ε := by
  obtain ⟨n, γ, c, hc, hγ⟩ := L.exists_hasCores_map f b
  obtain ⟨c₀, hc₀, hc'⟩ := h.exists_hasCores hc
  have h₀ : RepresentsLoop (1 : FundamentalGroup B b) (f.comp c₀) :=
    representsLoop_one_iff.2 ⟨PathConnectedSpace.joined _ _, hc₀.comp_right f⟩
  rw [hc'.mapSign_eq (γ := Fin.cons 1 γ) (Fin.cases h₀ hγ), hc.mapSign_eq hγ, Fin.prod_univ_succ,
    Fin.cons_zero, map_one, one_mul]
  rfl

/-- The points of a finite-dimensional Hausdorff manifold are separated by its continuous
functions. -/
theorem _root_.Manifold.injective_evalMap [FiniteDimensional ℝ E] [T2Space M]
    (I : ModelWithCorners ℝ E H) : Injective fun (x : M) (g : C(M, ℝ)) => g x := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  intro x y hxy
  by_contra hne
  obtain ⟨g, hg, hg', -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x))
    (isClosed_singleton (x := y)) (Set.disjoint_singleton.2 hne)
  have := congrFun hxy g
  simp only [hg rfl, hg' rfl] at this
  exact one_ne_zero this

/-- Three signs whose sum is divisible by three are equal. -/
theorem _root_.Int.units_eq_of_add_add_eq_zero {u v w : ℤˣ}
    (h : ((u : ℤ) : ZMod 3) + ((v : ℤ) : ZMod 3) + ((w : ℤ) : ZMod 3) = 0) : v = u ∧ w = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    rcases Int.units_eq_one_or w with rfl | rfl <;> revert h <;> decide

/-- The three links of a skein triple have the same sign. -/
theorem mapSign_skeinTriple [T2Space M] [T2Space B] {L L₀ L₁ : FramedLink I M}
    (h : IsSkeinTriple o L L₀ L₁) (f : C(M, B)) (ε : FundamentalGroup B b →* ℤˣ) :
    L₀.mapSign f ε = L.mapSign f ε ∧ L₁.mapSign f ε = L.mapSign f ε := by
  have hfin : FiniteDimensional ℝ E := by
    obtain ⟨φ, ⟨-, hφ, -⟩, -⟩ := h
    obtain ⟨e, -, -⟩ := hφ 0
    have e' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := e
    exact e'.finiteDimensional
  -- `M` is embedded in a path-connected space on which `ε` lives
  let j : C(M, (C(M, ℝ) → ℝ) × B) := ⟨fun x => (fun g => g x, f x), by fun_prop⟩
  have hj : Injective j := fun x y hxy => Manifold.injective_evalMap I (congrArg Prod.fst hxy)
  obtain ⟨n, κ, φ, i₁, i₂, t₁, c₁, t₂, c₂, d, n₀, a, n₁, a', hst, hd, hL, hL₀, hL₁, ha, ha'⟩ :=
    h.exists_isCrossingCores
  have hst' : Homotopy.IsCrossingCores (fun i => j.comp (κ i)) (j.comp φ) i₁ i₂ t₁ c₁ t₂ c₂ :=
    ⟨fun i s => congrArg j (hst.1 i s), fun i i' s s' he => hst.2 i i' s s' (hj he),
      hj.injOn.comp hst.3 (mapsTo_univ _ _), hst.4, hst.5, fun x hx => congrArg j (hst.6 x hx),
      fun x hx => congrArg j (hst.7 x hx), fun i s p hp he => hst.8 i s p hp (hj he)⟩
  let x₀ : (C(M, ℝ) → ℝ) × B := (0, b)
  let p : FundamentalGroup _ x₀ →* FundamentalGroup B b := FundamentalGroup.map ContinuousMap.snd x₀
  have hrep : ∀ {g : FundamentalGroup _ x₀} {c : C(Circle, M)}, RepresentsLoop g (j.comp c) →
      RepresentsLoop (p g) (f.comp c) := fun hg => hg.map ContinuousMap.snd
  choose δ hδ using fun i => exists_representsLoop x₀ (j.comp (d i))
  choose α hα using fun i => exists_representsLoop x₀ (j.comp (a i))
  choose β hβ using fun i => exists_representsLoop x₀ (j.comp (a' i))
  let F : FundamentalGroup _ x₀ → ZMod 3 := fun g => -((ε (p g) : ℤ) : ZMod 3)
  have himage : ∀ {m : ℕ} {c : Fin m → C(Circle, M)} {V : Set _},
      ⋃ i, range (c i) = (⋃ i, range (κ i)) \ φ '' standardBall ∪ φ '' V →
      ⋃ i, range (j.comp (c i)) =
        (⋃ i, range (j.comp (κ i))) \ j.comp φ '' standardBall ∪ j.comp φ '' V := by
    intro m c V hV
    simp only [ContinuousMap.coe_comp, range_comp, image_comp, ← image_iUnion, hV, image_union,
      image_sdiff hj]
  have hdisj : ∀ {m : ℕ} {L' : FramedLink I M} {c : Fin m → C(Circle, M)}, L'.HasCores c →
      Pairwise (Disjoint on fun i => range (j.comp (c i))) := fun hc i i' hii' => by
    simpa only [onFun, ContinuousMap.coe_comp, range_comp, disjoint_image_iff hj] using
      hc.disjoint_range hii'
  have hconj : ∀ a g, F (a * g * a⁻¹) = F g := fun a g => by
    simp only [F, map_mul, map_inv, mul_inv_cancel_comm]
  have hinv : ∀ g, F g⁻¹ = F g := fun g => by simp only [F, map_inv, Int.units_inv_eq_self]
  have hrel : ∀ g h, F g * F h = F (g * h) + F (g * h⁻¹) := fun g h => by
    simp only [F, map_mul, map_inv, Int.units_inv_eq_self]
    rcases Int.units_eq_one_or (ε (p g)) with hg | hg <;>
      rcases Int.units_eq_one_or (ε (p h)) with hh | hh <;> rw [hg, hh] <;> decide
  have key := hst'.prod_add_prod_add_prod_eq_zero hconj hinv hrel
    (fun i s => congrArg j (hd i s)) hδ (fun i => hj.comp (hL₀.injective i))
    (hdisj hL₀) (himage ha) hα (fun i => hj.comp (hL₁.injective i))
    (hdisj hL₁) (himage ha') hβ
  rw [hL.mapSign_eq fun i => hrep (hδ i), hL₀.mapSign_eq fun i => hrep (hα i),
    hL₁.mapSign_eq fun i => hrep (hβ i)]
  refine Int.units_eq_of_add_add_eq_zero ?_
  simpa [F] using key

end Skein.FramedLink
