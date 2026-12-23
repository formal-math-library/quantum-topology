/-
Homotopies between products, read at a cycle in one corner.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.HomotopicCoefficients

/-!
# Products with a cycle in one corner

Coefficients with three corners whose convolutions with the three differentials cancel are a
product.  Read at a cycle of the middle corner they are a chain map, two homotopic products give
homotopic maps, and so do two homologous cycles.

## Main definitions

* `FurtherProofs.FloerNaturality.productBoundary`: the convolutions with the differentials.
* `FurtherProofs.FloerNaturality.HasProductFlavour`: products that act in a flavour.

## Main results

* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_cornerSum`: homotopic products.
* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_cornerSum_sub`: homologous cycles.
* `FurtherProofs.FloerNaturality.convolve_cornerSum_comm`: the chain map.
* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_square`: maps of the corners.
-/

open HeegaardFloer FloerAnalysis FloerTheory.TriangleEdges
open FurtherTheory.FloerNaturality.Associativity (HasFlavour convolve_cornerSum_left
  convolve_cornerSum_right cornerSum_levelMap)
open FloerAnalysis.FlavourLevels (convolve levelMap_apply isSummable_of_finite RespectsBlock
  restrictCoeff)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {R : Type*} [CommRing R] {A B V : Type*} {f : Flavour}

/-- The sum of the convolutions of coefficients with three corners with those of the differentials
of the corners. -/
def productBoundary (a : A → A → ℤ → R) (b : B → B → ℤ → R) (d : V → V → ℤ → R)
    (t : A → B → V → ℤ → R) (x : A) (y : B) (v : V) (n : ℤ) : R :=
  convolve a (fun x' v => t x' y v) x v n + convolve b (fun y' v => t x y' v) y v n +
    convolve (fun x v' => t x y v') d x v n

/-- Coefficients with three corners act in the flavour. -/
abbrev HasProductFlavour (f : Flavour) (t : A → B → V → ℤ → R) : Prop :=
  HasFlavour f fun (q : A × B) v => t q.1 q.2 v

/-- The first two corners may be exchanged. -/
theorem HasProductFlavour.swap {t : A → B → V → ℤ → R} (h : HasProductFlavour f t) :
    HasProductFlavour f fun y x v => t x y v :=
  ⟨fun q => h.neg q.swap, fun hm q => h.finite hm q.swap⟩

/-- The first two corners may be exchanged in the convolutions with the differentials. -/
theorem productBoundary_swap (a : A → A → ℤ → R) (b : B → B → ℤ → R) (d : V → V → ℤ → R)
    (t : A → B → V → ℤ → R) (x : A) (y : B) (v : V) (n : ℤ) :
    productBoundary b a d (fun y x v => t x y v) y x v n = productBoundary a b d t x y v n :=
  congrArg (· + _) (add_comm _ _)

/-- The convolutions with the differentials between sets of generators that these respect.  Only
the coefficients of multiplicities up to `n` matter for the convolutions at `n`. -/
theorem productBoundary_restrict {a : A → A → ℤ → R} {b : B → B → ℤ → R} {d : V → V → ℤ → R}
    {S₁ : Set A} {S₂ : Set B} {S₃ : Set V} (ha : RespectsBlock a S₁ S₁) (hb : RespectsBlock b S₂ S₂)
    (hd : RespectsBlock d S₃ S₃) {t t' : A → B → V → ℤ → R} {n : ℤ}
    (h : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ v ∈ S₃, ∀ k ≤ n, t' x y v k = t x y v k) (x : S₁) (y : S₂) (v : S₃) :
    productBoundary (restrictCoeff a S₁ S₁) (restrictCoeff b S₂ S₂) (restrictCoeff d S₃ S₃)
      (fun (x : S₁) (y : S₂) (v : S₃) => t x y v) x y v n = productBoundary a b d t' x y v n := by
  have hl : ∀ {k}, k ∈ Finset.Icc 0 n → k ≤ n ∧ n - k ≤ n := fun {k} hk => by
    rw [Finset.mem_Icc] at hk
    omega
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Eq.trans ?_ (convolve_subtype (G := S₁) (a := a) (b := fun x' v => t' x' y v) x.1 v.1
      (fun q hq => .inl fun k => ha.eq_zero_of_mem k x.2 hq) n).symm
    exact finsum_congr fun q => Finset.sum_congr rfl fun k hk =>
      congrArg _ (h q q.2 y y.2 v v.2 _ (hl hk).2).symm
  · refine Eq.trans ?_ (convolve_subtype (G := S₂) (a := b) (b := fun y' v => t' x y' v) y.1 v.1
      (fun q hq => .inl fun k => hb.eq_zero_of_mem k y.2 hq) n).symm
    exact finsum_congr fun q => Finset.sum_congr rfl fun k hk =>
      congrArg _ (h x x.2 q q.2 v v.2 _ (hl hk).2).symm
  · refine Eq.trans ?_ (convolve_subtype (G := S₃) (a := fun x v' => t' x y v') (b := d) x.1 v.1
      (fun q hq => .inr fun k => hd.eq_zero_of_notMem k hq v.2) n).symm
    exact finsum_congr fun q => Finset.sum_congr rfl fun k hk =>
      congrArg (· * _) (h x x.2 y y.2 q q.2 _ (hl hk).1).symm

/-- Maps of two corners, between sets of generators that these respect. -/
theorem convolve_convolve_restrict {s₁ : A → A → ℤ → R} {s₂ : B → B → ℤ → R} {S₁ : Set A}
    {S₂ : Set B} {S₃ : Set V} (h₁ : RespectsBlock s₁ S₁ S₁) (h₂ : RespectsBlock s₂ S₂ S₂)
    (t : A → B → V → ℤ → R) (x : S₁) (y : S₂) (v : S₃) (n : ℤ) :
    convolve (restrictCoeff s₂ S₂ S₂) (fun (y : S₂) (v : S₃) =>
      convolve (restrictCoeff s₁ S₁ S₁) (fun (x : S₁) (v : S₃) => t x y v) x v) y v n =
        convolve s₂ (fun y v => convolve s₁ (fun x v => t x y v) x v) y v n := by
  have e : ∀ y : B, convolve (restrictCoeff s₁ S₁ S₁) (fun (x : S₁) (v : S₃) => t x y v) =
      restrictCoeff (convolve s₁ fun x v => t x y v) S₁ S₃ := fun y =>
    FlavourLevels.convolve_restrictCoeff h₁ fun x v => t x y v
  simp only [e]
  exact congrFun (congrFun₂ (FlavourLevels.convolve_restrictCoeff (S'' := S₃) h₂
    fun y v => convolve s₁ (fun x v => t x y v) x v) y v) n

/-- A cycle of the levels `i ≤ 0`, read at each generator and level. -/
theorem sum_eq_zero_of_levelDifferential [Finite B] {b : B → B → ℤ → R}
    (hb : HasFlavour .minus b) {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R}
    (hθ : levelDifferential b (Set.Iic 0) θ = 0) (y : B) (l : ℤ) (hl : l ≤ 0) :
    θ.sum (fun q r => r * b q.1 y ((q.2 : ℤ) - l)) = 0 := by
  have hs := isSummable_of_finite (hb.finite (by simp [Flavour.minus])) (Set.Iic (0 : ℤ))
  exact (levelMap_apply hs θ y ⟨l, hl⟩).symm.trans (congrArg (fun u => u (y, ⟨l, hl⟩)) hθ)

/-- A chain in the corner of a product gives a map in the flavour. -/
theorem HasProductFlavour.cornerSum {t : A → B → V → ℤ → R} (h : HasProductFlavour f t)
    (θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R) : HasFlavour f (cornerSum t θ) :=
  HasFlavour.cornerSum θ (fun x y => h.neg (x, y)) fun hm x v q _ => h.finite hm (x, q.1) v

variable [Finite A] [Finite B] [Finite V] {a : A → A → ℤ → R} {b : B → B → ℤ → R}
  {d : V → V → ℤ → R} (ha : ∀ x x' n, n < 0 → a x x' n = 0) (hb : HasFlavour .minus b)
  (hd : ∀ v v' n, n < 0 → d v v' n = 0) {t t' h : A → B → V → ℤ → R}

include ha hb hd

/-- **Homotopic products** are homotopic maps at a cycle in the corner. -/
theorem areHomotopicCoefficients_cornerSum (hh : HasProductFlavour f h)
    (he : ∀ x y v n, t x y v n + t' x y v n + productBoundary a b d h x y v n = 0)
    {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential b (Set.Iic 0) θ = 0) :
    AreHomotopicCoefficients f a d (cornerSum t θ) (cornerSum t' θ) := by
  refine ⟨cornerSum h θ, hh.cornerSum θ, fun x v n => ?_⟩
  have e := cornerSum_homotopy (c := t + t') (fun x y => hh.neg (x, y)) ha hb.neg hd θ (x := x)
    (v := v) (sum_eq_zero_of_levelDifferential hb hθ) (N := n) (fun q _ k _ => by
      rw [← he x q.1 v k]
      simp only [productBoundary, Pi.add_apply]
      ring) le_rfl
  rw [← e]
  simp only [cornerSum, Pi.add_apply, mul_add, Finsupp.sum_add]

/-- **Homologous cycles** in the corner of a product give homotopic maps. -/
theorem areHomotopicCoefficients_cornerSum_sub [CharP R 2] (ht : HasProductFlavour f t)
    (he : ∀ x y v n, productBoundary a b d t x y v n = 0) {θ θ' : B × ↥(Set.Iic (0 : ℤ)) →₀ R}
    (h : θ - θ' ∈ LinearMap.range (levelDifferential b (Set.Iic 0))) :
    AreHomotopicCoefficients f a d (cornerSum t θ) (cornerSum t θ') := by
  obtain ⟨η, hη⟩ := h
  refine ⟨cornerSum t η, ht.cornerSum η, fun x v n => ?_⟩
  have e := cornerSum_boundary (fun x y => ht.neg (x, y)) ha hb.neg hd η (x := x) (v := v)
    (fun q _ => hb.finite (by simp [Flavour.minus]) q.1) (fun q _ k => he x q.1 v k) n
  have hsub : cornerSum t (θ - θ') x v n = cornerSum t θ x v n - cornerSum t θ' x v n :=
    Finsupp.sum_sub_index fun q r r' => sub_mul r r' _
  rw [hη, hsub] at e
  linear_combination e + cornerSum t θ' x v n * (CharTwo.two_eq_zero (R := R))

omit ha hd in
/-- **A product at a cycle in the corner** commutes with the differentials. -/
theorem convolve_cornerSum_comm [CharP R 2] (ht : HasProductFlavour f t)
    (he : ∀ x y v n, productBoundary a b d t x y v n = 0) {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R}
    (hθ : levelDifferential b (Set.Iic 0) θ = 0) :
    convolve a (cornerSum t θ) = convolve (cornerSum t θ) d :=
  convolve_cornerSum (fun x y => ht.neg (x, y)) θ hb.neg (sum_eq_zero_of_levelDifferential hb hθ)
    fun x v q _ n => (CharTwo.add_eq_zero).1 (he x q.1 v n)

/-- **Maps of the corners.**  Let maps of the three corners take one product to another one up to
homotopy.  At a cycle in the middle corner this is a square of maps, with the image of the cycle in
the corner of the other product. -/
theorem areHomotopicCoefficients_square (ht : HasProductFlavour f t) (ht' : HasProductFlavour f t')
    {s₁ : A → A → ℤ → R} {s₂ : B → B → ℤ → R} {s₃ : V → V → ℤ → R}
    (h₁ : ∀ x x' n, n < 0 → s₁ x x' n = 0) (h₂ : HasFlavour .minus s₂)
    (h₃ : ∀ v v' n, n < 0 → s₃ v v' n = 0) (hh : HasProductFlavour f h)
    (he : ∀ x y v n, convolve (fun x v => t x y v) s₃ x v n +
      convolve s₂ (fun y v => convolve s₁ (fun x v => t' x y v) x v) y v n +
        productBoundary a b d h x y v n = 0)
    {θ : B × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential b (Set.Iic 0) θ = 0) :
    AreHomotopicCoefficients f a d (convolve (cornerSum t θ) s₃)
      (convolve s₁ (cornerSum t' (levelMap s₂ (Set.Iic 0) θ))) := by
  have e := areHomotopicCoefficients_cornerSum ha hb hd
    (t := fun x y => convolve (fun x v => t x y v) s₃ x)
    (t' := fun x => convolve s₂ (fun y v => convolve s₁ (fun x v => t' x y v) x v)) hh he hθ
  have e₁ : convolve (cornerSum t θ) s₃ =
      cornerSum (fun x y => convolve (fun x v => t x y v) s₃ x) θ := funext₃ fun x v n =>
    convolve_cornerSum_left (fun x y => ht.neg (x, y)) h₃ θ x v n
  have e₂ : convolve s₁ (cornerSum t' (levelMap s₂ (Set.Iic 0) θ)) =
      cornerSum (fun x => convolve s₂ (fun y v => convolve s₁ (fun x v => t' x y v) x v)) θ :=
    funext₃ fun x v n => by
      rw [convolve_cornerSum_right h₁ fun x y => ht'.neg (x, y)]
      exact cornerSum_levelMap (c₄ := fun x y v => convolve s₁ (fun x v => t' x y v) x v) θ h₂.neg
        (isSummable_of_finite (h₂.finite (by simp [Flavour.minus])) _) (fun x y v n hn => by
          simp [convolve, Finset.Icc_eq_empty (by omega : ¬(0 : ℤ) ≤ n)]) x v n
  rwa [e₁, e₂]

section Maps

variable {G G' : Type*} [Finite G] [Finite G'] {u : G → G → ℤ → R} {u' : G' → G' → ℤ → R}
  {F F' : G → G' → ℤ → R} (hu : HasFlavour f u) (hu' : HasFlavour f u')

omit ha hb hd [Finite A] [Finite B] [Finite V]
include hu hu'

/-- Coefficients that commute with those of the differentials give a chain map. -/
theorem isEquivariantChainMap_levelMap (hF : HasFlavour f F) (e : convolve u F = convolve F u') :
    IsEquivariantChainMap (lowerLevel R G f.levels) (levelDifferential u f.levels)
      (lowerLevel R G' f.levels) (levelDifferential u' f.levels) (levelMap F f.levels) :=
  ⟨hF.levelMap_lowerLevel, (hu.levelMap_comp hF).trans ((congrArg (levelMap · f.levels) e).trans
    (hF.levelMap_comp hu').symm)⟩

/-- Homotopic coefficients of chain maps give homotopic maps. -/
theorem AreHomotopicCoefficients.areEquivariantlyHomotopic [CharP R 2]
    (h : AreHomotopicCoefficients f u u' F F') (hF : HasFlavour f F) (hF' : HasFlavour f F')
    (e : convolve u F = convolve F u') (e' : convolve u F' = convolve F' u') :
    AreEquivariantlyHomotopic (lowerLevel R G f.levels) (levelDifferential u f.levels)
      (lowerLevel R G' f.levels) (levelDifferential u' f.levels) (levelMap F f.levels)
        (levelMap F' f.levels) :=
  ⟨isEquivariantChainMap_levelMap hu hu' hF e, isEquivariantChainMap_levelMap hu hu' hF' e',
    h.exists_sub_eq hF' hu hu'⟩

end Maps

omit ha hb hd in
/-- **Triangle maps and maps of the corners.**  In the square of the maps of two products at
homologous cycles, up to a map of the middle corner, the two composites are homotopic. -/
theorem areEquivariantlyHomotopic_square [CharP R 2] {a' : A → A → ℤ → R} {b' : B → B → ℤ → R}
    {d' : V → V → ℤ → R} (ha : HasFlavour f a) (hb : HasFlavour .minus b) (hd : HasFlavour f d)
    (ha' : HasFlavour f a') (hb' : HasFlavour .minus b') (hd' : HasFlavour f d')
    (ht : HasProductFlavour f t) (et : ∀ x y v n, productBoundary a b d t x y v n = 0)
    (ht' : HasProductFlavour f t') (et' : ∀ x y v n, productBoundary a' b' d' t' x y v n = 0)
    {s₁ : A → A → ℤ → R} {s₂ : B → B → ℤ → R} {s₃ : V → V → ℤ → R} (h₁ : HasFlavour f s₁)
    (h₂ : HasFlavour .minus s₂) (h₃ : HasFlavour f s₃)
    (e₁ : IsEquivariantChainMap (lowerLevel R A f.levels) (levelDifferential a f.levels)
      (lowerLevel R A f.levels) (levelDifferential a' f.levels) (levelMap s₁ f.levels))
    (e₃ : IsEquivariantChainMap (lowerLevel R V f.levels) (levelDifferential d f.levels)
      (lowerLevel R V f.levels) (levelDifferential d' f.levels) (levelMap s₃ f.levels))
    (hh : HasProductFlavour f h) (he : ∀ x y v n, convolve (fun x v => t x y v) s₃ x v n +
      convolve s₂ (fun y v => convolve s₁ (fun x v => t' x y v) x v) y v n +
        productBoundary a b d' h x y v n = 0)
    {θ θ' : B × ↥(Set.Iic (0 : ℤ)) →₀ R} (hθ : levelDifferential b (Set.Iic 0) θ = 0)
    (hθ' : levelDifferential b' (Set.Iic 0) θ' = 0)
    (hθθ' : levelMap s₂ (Set.Iic 0) θ - θ' ∈ LinearMap.range (levelDifferential b' (Set.Iic 0))) :
    AreEquivariantlyHomotopic (lowerLevel R A f.levels) (levelDifferential a f.levels)
      (lowerLevel R V f.levels) (levelDifferential d' f.levels)
      (levelMap s₃ f.levels ∘ₗ levelMap (cornerSum t θ) f.levels)
      (levelMap (cornerSum t' θ') f.levels ∘ₗ levelMap s₁ f.levels) := by
  obtain ⟨K, hK, eK⟩ := (areHomotopicCoefficients_square ha.neg hb hd'.neg ht ht' h₁.neg h₂ h₃.neg
    hh he hθ).exists_sub_eq (h₁.convolve (ht'.cornerSum _)) ha hd'
  obtain ⟨L, hL, eL⟩ := (areHomotopicCoefficients_cornerSum_sub ha'.neg hb' hd'.neg ht' et'
    hθθ').exists_sub_eq (ht'.cornerSum _) ha' hd'
  refine ⟨e₃.comp (isEquivariantChainMap_levelMap ha hd (ht.cornerSum θ)
    (convolve_cornerSum_comm hb ht et hθ)), (isEquivariantChainMap_levelMap ha' hd'
      (ht'.cornerSum θ') (convolve_cornerSum_comm hb' ht' et' hθ')).comp e₁,
        K + L ∘ₗ levelMap s₁ f.levels, ?_, ?_⟩
  · rw [LinearMap.add_comp, LinearMap.comp_add, hK, LinearMap.comp_assoc, e₁.1,
      ← LinearMap.comp_assoc, hL, LinearMap.comp_assoc]
  · rw [← (ht.cornerSum θ).levelMap_comp h₃, ← h₁.levelMap_comp (ht'.cornerSum _)] at eK
    rw [← sub_add_sub_cancel _ (levelMap (cornerSum t' (levelMap s₂ (Set.Iic 0) θ)) f.levels ∘ₗ
      levelMap s₁ f.levels), eK, ← LinearMap.sub_comp, eL]
    rw [LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_comp, LinearMap.comp_assoc,
      LinearMap.comp_assoc, LinearMap.comp_assoc, e₁.2]
    exact add_add_add_comm _ _ _ _

end FurtherProofs.FloerNaturality
