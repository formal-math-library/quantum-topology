/-
A naturality square of a twisted surgery triangle restricted to one class of generators.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.InfinityMap
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedClass
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturality

/-!
# One class of a naturality square

A twisted triangle and a square out of its cone only use their counts below a level, so they hold
as well for any counts that agree there.  When all counts of a square keep a class, the square
restricts to it along injections of index types, and when also nothing outside a class is counted
into it the maps bijective on hat homology stay so.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedTriangle.congr`: counts equal below the level.
* `KnotFloer.SurgeryFormula.IsNaturalitySquare.congr`: the same for a square.
* `KnotFloer.SurgeryFormula.IsNaturalitySquare.comap`: the square of a class.
* `KnotFloer.SurgeryFormula.isHatBijective_comapCoeff`: bijectivity on hat homology in a class.
* `KnotFloer.SurgeryFormula.isHatBijective_of_classes`: bijectivity from that in every class.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace KnotFloer.SurgeryFormula

/-- Composites below a level only use counts below it. -/
theorem convolve_congr_of_lt {X Y Z : Type*} {a a' : X → Y → ℤ → ZMod 2}
    {b b' : Y → Z → ℤ → ZMod 2} {n : ℕ} {j : ℤ} (hj : j < n)
    (ha : ∀ x y i, i < (n : ℤ) → a x y i = a' x y i)
    (hb : ∀ y z i, i < (n : ℤ) → b y z i = b' y z i) (x : X) (z : Z) :
    convolve a b x z j = convolve a' b' x z j :=
  convolve_congr_of_nonneg (fun x y i _ h => ha x y i (lt_of_le_of_lt h hj))
    (fun y z i _ h => hb y z i (lt_of_le_of_lt h hj)) x z

section Triangle

variable {G₁ G₂ Q P : Type*} [LinearOrder P] {n : ℕ} {g : G₁ ⊕ Q ≃ G₂}
  {c₁ c₁' : G₁ → G₁ → ℤ → ZMod 2} {c₂ c₂' : G₂ → G₂ → ℤ → ZMod 2} {cQ cQ' : Q → Q → ℤ → ZMod 2}
  {f₁ f₁' : G₁ → G₂ → ℤ → ZMod 2} {f₂ f₂' : G₂ → Q → ℤ → ZMod 2}
  {H H' : G₁ → Q → ℤ → ZMod 2} {A : G₂ → P}

/-- **A twisted triangle below a level only sees the counts there.** -/
theorem IsTwistedTriangle.congr
    (T : IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁ c₂ cQ f₁ f₂ H A) (hn : 0 < n)
    (h₁ : ∀ x y j, j < (n : ℤ) → c₁ x y j = c₁' x y j)
    (h₂ : ∀ x y j, j < (n : ℤ) → c₂ x y j = c₂' x y j)
    (hQ : ∀ x y j, j < (n : ℤ) → cQ x y j = cQ' x y j)
    (hf₁ : ∀ x y j, j < (n : ℤ) → f₁ x y j = f₁' x y j)
    (hf₂ : ∀ x y j, j < (n : ℤ) → f₂ x y j = f₂' x y j)
    (hH : ∀ x y j, j < (n : ℤ) → H x y j = H' x y j) :
    IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁' c₂' cQ' f₁' f₂' H' A where
  neg₁ x y j hj := (h₁ x y j (by omega)).symm.trans (T.neg₁ x y j hj)
  neg₂ x y j hj := (h₂ x y j (by omega)).symm.trans (T.neg₂ x y j hj)
  negQ x y j hj := (hQ x y j (by omega)).symm.trans (T.negQ x y j hj)
  neg_first x y j hj := (hf₁ x y j (by omega)).symm.trans (T.neg_first x y j hj)
  neg_second x y j hj := (hf₂ x y j (by omega)).symm.trans (T.neg_second x y j hj)
  neg_null x y j hj := (hH x y j (by omega)).symm.trans (T.neg_null x y j hj)
  sq₁ x y j hj := (convolve_congr_of_lt hj h₁ h₁ x y).symm.trans (T.sq₁ x y j hj)
  sq₂ x y j hj := (convolve_congr_of_lt hj h₂ h₂ x y).symm.trans (T.sq₂ x y j hj)
  sqQ x y j hj := (convolve_congr_of_lt hj hQ hQ x y).symm.trans (T.sqQ x y j hj)
  comm_first x y j hj := by
    rw [← convolve_congr_of_lt hj h₁ hf₁ x y, ← convolve_congr_of_lt hj hf₁ h₂ x y]
    exact T.comm_first x y j hj
  comm_second x y j hj := by
    rw [← convolve_congr_of_lt hj h₂ hf₂ x y, ← convolve_congr_of_lt hj hf₂ hQ x y]
    exact T.comm_second x y j hj
  null x y j hj := by
    rw [← convolve_congr_of_lt hj hf₁ hf₂ x y, ← convolve_congr_of_lt hj h₁ hH x y,
      ← convolve_congr_of_lt hj hH hQ x y]
    exact T.null x y j hj
  lead_first x := (hf₁ _ _ _ (by omega)).symm.trans (T.lead_first x)
  lower_first x x' hne h := T.lower_first x x' hne (by rwa [hf₁ _ _ _ (by omega)])
  first_le x q h := T.first_le x q (by rwa [hf₁ _ _ _ (by omega)])
  lead_second q := (hf₂ _ _ _ (by omega)).symm.trans (T.lead_second q)
  lower_second q q' hne h := T.lower_second q q' hne (by rwa [hf₂ _ _ _ (by omega)])
  lower_middle q x h := T.lower_middle q x (by rwa [h₂ _ _ _ (by omega)])
  middle_le q q' h := T.middle_le q q' (by rwa [h₂ _ _ _ (by omega)])
  null_le x q h := T.null_le x q (by rwa [hH _ _ _ (by omega)])

end Triangle

section Square

variable {G G' Q Q' X X' Y Y' : Type*} {c : G → G → ℤ → ZMod 2} {d : Q → Q → ℤ → ZMod 2}
  {f : G → Q → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} {d' : Q' → Q' → ℤ → ZMod 2}
  {f' : G' → Q' → ℤ → ZMod 2} {g : G → G' → ℤ → ZMod 2} {k : Q → Q' → ℤ → ZMod 2}
  {H : G → Q' → ℤ → ZMod 2}

/-- **A square below a level only sees the counts there.** -/
theorem IsNaturalitySquare.congr {n : ℕ} {c₁ : G → G → ℤ → ZMod 2} {d₁ : Q → Q → ℤ → ZMod 2}
    {f₁ : G → Q → ℤ → ZMod 2} {c₁' : G' → G' → ℤ → ZMod 2} {d₁' : Q' → Q' → ℤ → ZMod 2}
    {f₁' : G' → Q' → ℤ → ZMod 2} {g₁ : G → G' → ℤ → ZMod 2} {k₁ : Q → Q' → ℤ → ZMod 2}
    {H₁ : G → Q' → ℤ → ZMod 2}
    (S : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} c d f c' d' f' g k H)
    (hc : ∀ x y j, j < (n : ℤ) → c x y j = c₁ x y j)
    (hd : ∀ x y j, j < (n : ℤ) → d x y j = d₁ x y j)
    (hf : ∀ x y j, j < (n : ℤ) → f x y j = f₁ x y j)
    (hc' : ∀ x y j, j < (n : ℤ) → c' x y j = c₁' x y j)
    (hd' : ∀ x y j, j < (n : ℤ) → d' x y j = d₁' x y j)
    (hf' : ∀ x y j, j < (n : ℤ) → f' x y j = f₁' x y j)
    (hg : ∀ x y j, j < (n : ℤ) → g x y j = g₁ x y j)
    (hk : ∀ x y j, j < (n : ℤ) → k x y j = k₁ x y j)
    (hH : ∀ x y j, j < (n : ℤ) → H x y j = H₁ x y j) :
    IsNaturalitySquare {j : ℤ | j < (n : ℤ)} c₁ d₁ f₁ c₁' d₁' f₁' g₁ k₁ H₁ where
  neg_source p q j hj := by
    have hlt : j < (n : ℤ) := by omega
    refine Eq.trans ?_ (S.neg_source p q j hj)
    rcases p with x | x <;> rcases q with y | y <;>
      simp [coneCoeff, hc _ _ j hlt, hf _ _ j hlt, hd _ _ j hlt]
  neg_target p q j hj := by
    have hlt : j < (n : ℤ) := by omega
    refine Eq.trans ?_ (S.neg_target p q j hj)
    rcases p with x | x <;> rcases q with y | y <;>
      simp [coneCoeff, hc' _ _ j hlt, hf' _ _ j hlt, hd' _ _ j hlt]
  neg_square p q j hj := by
    have hlt : j < (n : ℤ) := by omega
    refine Eq.trans ?_ (S.neg_square p q j hj)
    rcases p with x | x <;> rcases q with y | y <;>
      simp [squareCoeff, hg _ _ j hlt, hH _ _ j hlt, hk _ _ j hlt]
  comm_source x q j hj := by
    rw [← convolve_congr_of_lt hj hc hf x q, ← convolve_congr_of_lt hj hf hd x q]
    exact S.comm_source x q j hj
  comm_target x q j hj := by
    rw [← convolve_congr_of_lt hj hc' hf' x q, ← convolve_congr_of_lt hj hf' hd' x q]
    exact S.comm_target x q j hj
  comm_left x y j hj := by
    rw [← convolve_congr_of_lt hj hc hg x y, ← convolve_congr_of_lt hj hg hc' x y]
    exact S.comm_left x y j hj
  comm_right q q' j hj := by
    rw [← convolve_congr_of_lt hj hd hk q q', ← convolve_congr_of_lt hj hk hd' q q']
    exact S.comm_right q q' j hj
  null x q j hj := by
    rw [← convolve_congr_of_lt hj hg hf' x q, ← convolve_congr_of_lt hj hf hk x q,
      ← convolve_congr_of_lt hj hc hH x q, ← convolve_congr_of_lt hj hH hd' x q]
    exact S.null x q j hj

/-- **The square of one class.** -/
theorem IsNaturalitySquare.comap {D : Set ℤ} (S : IsNaturalitySquare D c d f c' d' f' g k H)
    {ι : X → G} {κ : Y → Q} {ι' : X' → G'} {κ' : Y' → Q'} (hι : Function.Injective ι)
    (hκ : Function.Injective κ) (hι' : Function.Injective ι') (hκ' : Function.Injective κ')
    (kc : KeepsClass ι ι c) (kd : KeepsClass κ κ d) (kf : KeepsClass ι κ f)
    (kc' : KeepsClass ι' ι' c') (kf' : KeepsClass ι' κ' f') (kg : KeepsClass ι ι' g)
    (kk : KeepsClass κ κ' k) (kH : KeepsClass ι κ' H) :
    IsNaturalitySquare D (comapCoeff ι ι c) (comapCoeff κ κ d) (comapCoeff ι κ f)
      (comapCoeff ι' ι' c') (comapCoeff κ' κ' d') (comapCoeff ι' κ' f') (comapCoeff ι ι' g)
      (comapCoeff κ κ' k) (comapCoeff ι κ' H) where
  neg_source p q j hj := by
    have := S.neg_source (Sum.map ι κ p) (Sum.map ι κ q) j hj
    rcases p with x | x <;> rcases q with y | y <;> exact this
  neg_target p q j hj := by
    have := S.neg_target (Sum.map ι' κ' p) (Sum.map ι' κ' q) j hj
    rcases p with x | x <;> rcases q with y | y <;> exact this
  neg_square p q j hj := by
    have := S.neg_square (Sum.map ι κ p) (Sum.map ι' κ' q) j hj
    rcases p with x | x <;> rcases q with y | y <;> exact this
  comm_source x q j hj := by
    rw [convolve_comapCoeff hι _ kc, convolve_comapCoeff hκ _ kf]
    exact S.comm_source _ _ j hj
  comm_target x q j hj := by
    rw [convolve_comapCoeff hι' _ kc', convolve_comapCoeff hκ' _ kf']
    exact S.comm_target _ _ j hj
  comm_left x y j hj := by
    rw [convolve_comapCoeff hι _ kc, convolve_comapCoeff hι' _ kg]
    exact S.comm_left _ _ j hj
  comm_right q q' j hj := by
    rw [convolve_comapCoeff hκ _ kd, convolve_comapCoeff hκ' _ kk]
    exact S.comm_right _ _ j hj
  null x q j hj := by
    rw [convolve_comapCoeff hι' _ kg, convolve_comapCoeff hκ _ kf, convolve_comapCoeff hι _ kc,
      convolve_comapCoeff hκ' _ kH]
    exact S.null _ _ j hj

end Square

section Hat

variable {X X' Y Y' : Type*}

/-- Sums of counts on the hat level are finite. -/
theorem isSummable_hat (c : X → Y → ℤ → ZMod 2) : IsSummable c Flavour.hat.levels :=
  fun _ _ _ _ => (Set.finite_singleton (0 : ℤ)).subset fun _ h => h.1

/-- The hat chains of a class placed among all. -/
private def classPlace (ι : X' → X) :
    (X' × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2] (X × Flavour.hat.levels →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) (Prod.map ι id)

/-- The part in a class of hat chains. -/
private def classPart {ι : X' → X} (hι : Function.Injective ι) :
    (X × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2] (X' × Flavour.hat.levels →₀ ZMod 2) :=
  lcomapDomain (Prod.map ι id) (hι.prodMap Function.injective_id)

private theorem classPart_classPlace {ι : X' → X} (hι : Function.Injective ι)
    (v : X' × Flavour.hat.levels →₀ ZMod 2) : classPart hι (classPlace ι v) = v :=
  comapDomain_mapDomain _ (hι.prodMap Function.injective_id) v

/-- The entries of the part in a class. -/
private theorem classPart_apply {ι : X' → X} (hι : Function.Injective ι)
    (v : X × Flavour.hat.levels →₀ ZMod 2) (p : X' × Flavour.hat.levels) :
    classPart hι v p = v (ι p.1, p.2) := rfl

/-- Counts that keep a class send its chains to its chains. -/
private theorem levelMap_classPlace [Finite Y] [Finite Y'] {ι : X' → X} {κ : Y' → Y}
    (hκ : Function.Injective κ) {c : X → Y → ℤ → ZMod 2} (hc : KeepsClass ι κ c)
    (v : X' × Flavour.hat.levels →₀ ZMod 2) :
    levelMap c Flavour.hat.levels (classPlace ι v) =
      classPlace κ (levelMap (comapCoeff ι κ c) Flavour.hat.levels v) := by
  refine LinearMap.congr_fun (f := levelMap c _ ∘ₗ classPlace ι)
    (g := classPlace κ ∘ₗ levelMap (comapCoeff ι κ c) _) (lhom_ext_one fun ⟨x, i⟩ => ?_) v
  refine Finsupp.ext fun ⟨y, l⟩ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, classPlace, lmapDomain_apply, mapDomain_single,
    Prod.map_apply, levelMap_single_apply (isSummable_hat c), one_mul]
  by_cases hy : y ∈ Set.range κ
  · obtain ⟨y, rfl⟩ := hy
    rw [classPlace, lmapDomain_apply,
      show ((κ y, l) : Y × Flavour.hat.levels) = Prod.map κ id (y, l) from rfl,
      mapDomain_apply (hκ.prodMap Function.injective_id),
      levelMap_single_apply (isSummable_hat _), one_mul]
    rfl
  · rw [classPlace, lmapDomain_apply, mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ =>
      hy ⟨p.1, congrArg Prod.fst hp⟩]
    by_contra h
    exact hy (hc x y _ h)

/-- Counts that lead into a class only from it act on the parts in it. -/
private theorem classPart_levelMap [Finite Y] [Finite Y'] {ι : X' → X} {κ : Y' → Y}
    (hι : Function.Injective ι) (hκ : Function.Injective κ) {c : X → Y → ℤ → ZMod 2}
    (hc : KeepsClass κ ι fun y x j => c x y j) (v : X × Flavour.hat.levels →₀ ZMod 2) :
    classPart hκ (levelMap c Flavour.hat.levels v) =
      levelMap (comapCoeff ι κ c) Flavour.hat.levels (classPart hι v) := by
  refine LinearMap.congr_fun (f := classPart hκ ∘ₗ levelMap c _)
    (g := levelMap (comapCoeff ι κ c) _ ∘ₗ classPart hι) (lhom_ext_one fun ⟨x, i⟩ => ?_) v
  refine Finsupp.ext fun ⟨y, l⟩ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, classPart_apply,
    levelMap_single_apply (isSummable_hat c), one_mul]
  by_cases hx : x ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hx
    rw [show classPart hι (single (ι x, i) 1) = single (x, i) 1 from
      comapDomain_single (f := Prod.map ι id) (a := (x, i)) (m := (1 : ZMod 2)) _,
      levelMap_single_apply (isSummable_hat _), one_mul]
    rfl
  · rw [show classPart hι (single (x, i) 1) = 0 from Finsupp.ext fun p =>
      single_eq_of_ne fun e => hx ⟨p.1, (congrArg Prod.fst e : _)⟩, map_zero, Finsupp.zero_apply]
    by_contra h
    exact hx (hc y x _ h)

/-- **Bijective on hat homology in one class.**  If the counts of both complexes and of the map
keep the class and count nothing into it from outside, a map bijective on hat homology is
bijective on that of the class. -/
theorem isHatBijective_comapCoeff [Finite X] [Finite X'] [Finite Y] [Finite Y'] {ι : X' → X}
    {κ : Y' → Y} (hι : Function.Injective ι) (hκ : Function.Injective κ)
    {c : X → X → ℤ → ZMod 2} {c' : Y → Y → ℤ → ZMod 2} {f : X → Y → ℤ → ZMod 2}
    (h : IsHatBijective c c' f) (kc : KeepsClass ι ι c) (kc' : KeepsClass κ κ c')
    (kf : KeepsClass ι κ f) (ic : KeepsClass ι ι fun y x j => c x y j)
    (ic' : KeepsClass κ κ fun y x j => c' x y j) (i_f : KeepsClass κ ι fun y x j => f x y j) :
    IsHatBijective (comapCoeff ι ι c) (comapCoeff κ κ c') (comapCoeff ι κ f) := by
  refine ⟨fun v hv hr => ?_, fun w hw => ?_⟩
  · obtain ⟨z, hz⟩ := hr
    obtain ⟨u, hu⟩ := h.1 (classPlace ι v) (by rw [levelMap_classPlace hι kc, hv, map_zero])
      ⟨classPlace κ z, by rw [levelMap_classPlace hκ kc', hz, levelMap_classPlace hκ kf]⟩
    refine ⟨classPart hι u, ?_⟩
    rw [← classPart_levelMap hι hι ic, hu, classPart_classPlace]
  · obtain ⟨v, hv, z, hz⟩ := h.2 (classPlace κ w) (by
      rw [levelMap_classPlace hκ kc', hw, map_zero])
    refine ⟨classPart hι v, by rw [← classPart_levelMap hι hι ic, hv, map_zero],
      classPart hκ z, ?_⟩
    rw [← classPart_levelMap hκ hκ ic', hz, map_sub, classPart_levelMap hι hκ i_f,
      classPart_classPlace]

/-- Counts that keep each class of a decomposition lead into a class only from it. -/
private theorem keepsClass_swap {K : Type*} {T T' : K → Type*} {ι : ∀ k, T k → X}
    {κ : ∀ k, T' k → Y} (hι : Function.Bijective fun p : Σ k, T k => ι p.1 p.2)
    (hκ : Function.Bijective fun p : Σ k, T' k => κ p.1 p.2) {c : X → Y → ℤ → ZMod 2}
    (hc : ∀ k, KeepsClass (ι k) (κ k) c) (k : K) :
    KeepsClass (κ k) (ι k) fun y x j => c x y j := fun y x j h => by
  obtain ⟨⟨l, x₀⟩, rfl⟩ := hι.2 x
  obtain ⟨y₀, hy⟩ := hc l x₀ _ j h
  obtain rfl : l = k := congrArg Sigma.fst (hκ.1 (a₁ := ⟨l, y₀⟩) (a₂ := ⟨k, y⟩) hy)
  exact ⟨x₀, rfl⟩

/-- The chain is the sum of its parts in the classes of a decomposition. -/
private theorem sum_classPlace_classPart {K : Type*} [Fintype K] {T : K → Type*}
    {ι : ∀ k, T k → X} (hi : ∀ k, Function.Injective (ι k))
    (hι : Function.Bijective fun p : Σ k, T k => ι p.1 p.2)
    (v : X × Flavour.hat.levels →₀ ZMod 2) :
    ∑ k, classPlace (ι k) (classPart (hi k) v) = v := by
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  obtain ⟨⟨k, x₀⟩, rfl⟩ := hι.2 x
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · rw [classPlace, lmapDomain_apply,
      show ((ι k x₀, i) : X × Flavour.hat.levels) = Prod.map (ι k) id (x₀, i) from rfl,
      mapDomain_apply ((hi k).prodMap Function.injective_id), classPart_apply]
    rfl
  · intro l _ hl
    rw [classPlace, lmapDomain_apply, mapDomain_of_notMem_range]
    rintro ⟨p, hp⟩
    exact hl (congrArg Sigma.fst
      (hι.1 (a₁ := ⟨l, p.1⟩) (a₂ := ⟨k, x₀⟩) (congrArg Prod.fst hp)))
  · exact fun h => absurd (Finset.mem_univ k) h

/-- **Bijective on hat homology from every class.**  If the generators split into classes that all
counts keep, a map bijective on the hat homology of every class is bijective on hat homology. -/
theorem isHatBijective_of_classes [Finite X] [Finite Y] {K : Type*} [Fintype K]
    {T T' : K → Type*} [∀ k, Finite (T k)] [∀ k, Finite (T' k)] {ι : ∀ k, T k → X}
    {κ : ∀ k, T' k → Y} (hι : Function.Bijective fun p : Σ k, T k => ι p.1 p.2)
    (hκ : Function.Bijective fun p : Σ k, T' k => κ p.1 p.2) {c : X → X → ℤ → ZMod 2}
    {c' : Y → Y → ℤ → ZMod 2} {f : X → Y → ℤ → ZMod 2} (kc : ∀ k, KeepsClass (ι k) (ι k) c)
    (kc' : ∀ k, KeepsClass (κ k) (κ k) c') (kf : ∀ k, KeepsClass (ι k) (κ k) f)
    (h : ∀ k, IsHatBijective (comapCoeff (ι k) (ι k) c) (comapCoeff (κ k) (κ k) c')
      (comapCoeff (ι k) (κ k) f)) : IsHatBijective c c' f := by
  have hi : ∀ k, Function.Injective (ι k) := fun k a b e =>
    eq_of_heq (Sigma.mk.inj (hι.1 (a₁ := ⟨k, a⟩) (a₂ := ⟨k, b⟩) e)).2
  have hi' : ∀ k, Function.Injective (κ k) := fun k a b e =>
    eq_of_heq (Sigma.mk.inj (hκ.1 (a₁ := ⟨k, a⟩) (a₂ := ⟨k, b⟩) e)).2
  have pc := fun k v => classPart_levelMap (hi k) (hi k) (keepsClass_swap hι hι kc k) v
  have pc' := fun k v => classPart_levelMap (hi' k) (hi' k) (keepsClass_swap hκ hκ kc' k) v
  have pf := fun k v => classPart_levelMap (hi k) (hi' k) (keepsClass_swap hι hκ kf k) v
  refine ⟨fun v hv hr => ?_, fun w hw => ?_⟩
  · obtain ⟨z, hz⟩ := hr
    choose u hu using fun k => (h k).1 (classPart (hi k) v) (by rw [← pc, hv, map_zero])
      ⟨classPart (hi' k) z, by rw [← pc', hz, pf]⟩
    refine ⟨∑ k, classPlace (ι k) (u k), ?_⟩
    conv_rhs => rw [← sum_classPlace_classPart hi hι v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [levelMap_classPlace (hi k) (kc k), hu k]
  · choose u hu z hz using fun k => (h k).2 (classPart (hi' k) w) (by rw [← pc', hw, map_zero])
    refine ⟨∑ k, classPlace (ι k) (u k), ?_, ∑ k, classPlace (κ k) (z k), ?_⟩
    · rw [map_sum]
      exact Finset.sum_eq_zero fun k _ => by
        rw [levelMap_classPlace (hi k) (kc k), hu k, map_zero]
    · conv_rhs => rw [← sum_classPlace_classPart hi' hκ w]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        rw [levelMap_classPlace (hi' k) (kc' k), hz k, map_sub,
          levelMap_classPlace (hi' k) (kf k)]

end Hat

end KnotFloer.SurgeryFormula

end
