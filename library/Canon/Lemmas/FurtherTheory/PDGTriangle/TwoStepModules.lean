import Canon.Algebra.PDG.Suspension
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Derived.Split
import Canon.Lemmas.PDG.Morita.GroundAlg

/-!
# The string of length two and the connecting map of its sequence

Over a field `k` in degree zero the complexes `V₀`, `V₁{-δ}` and `V₀{-δ}` of the short exact
sequence that has `x = ∂ y` in the middle, the cycle `y - ∂^(p-2) ⊗ x` of the cone of
`V₀ → V₁{-δ}` and the connecting map `y ↦ -∂^(p-2) ⊗ x`.  For odd `p` that map is not homotopic
to its negative, and it is the one that any isomorphism of the sextuple with a standard triangle
sees (`FurtherTheory.PDGTriangle.TwoStep.exists_lift`).
-/

noncomputable section

open CategoryTheory Finset PDG

namespace FurtherTheory.PDGTriangle.TwoStep

universe u

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (δ : ℤ)

/-- The field as a p-DG algebra in degree zero. -/
abbrev K : Alg k p δ :=
  PDG.Ground.alg k p δ

/-- The one-dimensional complex in degree zero. -/
abbrev point : Mod (K k p δ) :=
  Mod.regular (K k p δ)

/-- The one-dimensional complex in degree `-δ`. -/
abbrev low : Mod (K k p δ) :=
  (point k p δ).shift (-δ)

/-- The complex spanned by `y` of degree `-δ` and `x = ∂ y` of degree zero, the pair `(a, b)`
standing for `a y + b x`. -/
abbrev pair : Mod (K k p δ) where
  carrier := (low k p δ).carrier × (point k p δ).carrier
  grading i := ((low k p δ).grading i).prod ((point k p δ).grading i)
  d := (0 : (low k p δ).carrier × (point k p δ).carrier →ₗ[k] (low k p δ).carrier).prod
    (LinearMap.fst k (low k p δ).carrier (point k p δ).carrier)
  isInternal := by
    obtain ⟨hi, ht⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      (low k p δ).isInternal
    obtain ⟨hi', ht'⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      (point k p δ).isInternal
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_def.2 fun e =>
      (Submodule.disjoint_def.2 fun x hx hx' => ?_)) (eq_top_iff.2 ?_)
    · have hle : (⨆ (j) (_ : j ≠ e), ((low k p δ).grading j).prod ((point k p δ).grading j)) ≤
          (⨆ (j) (_ : j ≠ e), (low k p δ).grading j).prod
            (⨆ (j) (_ : j ≠ e), (point k p δ).grading j) :=
        iSup₂_le fun j hj => Submodule.prod_mono
          (le_iSup₂ (f := fun j (_ : j ≠ e) => (low k p δ).grading j) j hj)
          (le_iSup₂ (f := fun j (_ : j ≠ e) => (point k p δ).grading j) j hj)
      exact Prod.ext (Submodule.disjoint_def.1 (hi e) _ hx.1 (hle hx').1)
        (Submodule.disjoint_def.1 (hi' e) _ hx.2 (hle hx').2)
    · intro x _
      have hle : (⨆ e, (low k p δ).grading e).map
            (LinearMap.inl k (low k p δ).carrier (point k p δ).carrier) ⊔
          (⨆ e, (point k p δ).grading e).map
            (LinearMap.inr k (low k p δ).carrier (point k p δ).carrier) ≤
          ⨆ e, ((low k p δ).grading e).prod ((point k p δ).grading e) := by
        rw [Submodule.map_iSup, Submodule.map_iSup]
        exact sup_le
          (iSup_mono fun e => Submodule.map_le_iff_le_comap.2 fun m hm => ⟨hm, zero_mem _⟩)
          (iSup_mono fun e => Submodule.map_le_iff_le_comap.2 fun n hn => ⟨zero_mem _, hn⟩)
      refine hle ?_
      rw [ht, ht', Submodule.map_top, Submodule.map_top, LinearMap.sup_range_inl_inr]
      trivial
  smul_mem i j a x ha hx := ⟨(low k p δ).smul_mem ha hx.1, (point k p δ).smul_mem ha hx.2⟩
  map_mem i x hx := ⟨zero_mem _, by
    have h : x.1 ∈ (K k p δ).grading (i - -δ) := hx.1
    rwa [sub_neg_eq_add] at h⟩
  leibniz a x := by
    change _ = (0 : (K k p δ).carrier) • x + _
    rw [zero_smul, zero_add]
    exact Prod.ext (smul_zero a).symm rfl
  pow_eq_zero := by
    refine pow_eq_zero_of_le (Fact.out : p.Prime).two_le ?_
    rw [pow_two]
    exact LinearMap.ext fun x => rfl

/-- A vector of the target as a vector of a cone. -/
abbrev inCone {A : Alg k p δ} {M N : Mod A} (u : M ⟶ N) :
    N.carrier →ₗ[A.carrier] (Mod.cone u).carrier :=
  LinearMap.inl A.carrier N.carrier (Fin (p - 1) → M.carrier)

/-- The inclusion of the point as `x`. -/
def ι : point k p δ ⟶ pair k p δ where
  toLinearMap := LinearMap.inr (K k p δ).carrier (low k p δ).carrier (point k p δ).carrier
  map_mem _ _ hm := ⟨zero_mem _, hm⟩
  map_d _ := rfl

/-- The coefficient of `y`. -/
def q : pair k p δ ⟶ low k p δ where
  toLinearMap := LinearMap.fst (K k p δ).carrier (low k p δ).carrier (point k p δ).carrier
  map_mem _ _ hm := hm.1
  map_d _ := rfl

/-- The identity, from the shifted point to the point. -/
abbrev idMap : (low k p δ).carrier →ₗ[(K k p δ).carrier] (point k p δ).carrier :=
  LinearMap.id

/-- A vector put in the last component of a suspension. -/
def last : (low k p δ).carrier →ₗ[(K k p δ).carrier] Fin (p - 1) → (point k p δ).carrier :=
  LinearMap.pi fun i => if i.val + 1 = p - 1 then idMap k p δ else 0

/-- The cycle `c y - ∂^(p-2) ⊗ c x` of the cone of `ι`. -/
def s : low k p δ ⟶ Mod.cone (ι k p δ) where
  toLinearMap :=
    (LinearMap.inl (K k p δ).carrier (low k p δ).carrier (point k p δ).carrier).prod (-last k p δ)
  map_mem e c hc := by
    refine Submodule.mem_prod.2 ⟨⟨hc, zero_mem _⟩, Submodule.mem_pi.2 fun i _ => neg_mem ?_⟩
    change (if i.val + 1 = p - 1 then idMap k p δ else 0) c ∈ _
    split_ifs with h
    · change c ∈ (K k p δ).grading (e - -δ) at hc
      change c ∈ (K k p δ).grading (e + ((p : ℤ) - 1 - i) * δ)
      rwa [show e + ((p : ℤ) - 1 - i) * δ = e - -δ by
        rw [show ((i : ℕ) : ℤ) = p - 2 by omega]; ring]
    · exact zero_mem _
  map_d c := by
    refine (map_zero _).trans ?_
    refine Prod.ext ?_ (funext fun i => ?_)
    · change (0 : (pair k p δ).carrier) = (pair k p δ).d (c, 0) +
        ∑ l : Fin (p - 1), if l.val + 1 = p - 1 then
          (ι k p δ).toLinearMap (-(if l.val + 1 = p - 1 then idMap k p δ else 0) c) else 0
      have hp := (Fact.out : p.Prime).two_le
      rw [sum_eq_single ⟨p - 2, by omega⟩ (fun l _ hl => if_neg fun h => hl (Fin.ext
        (by simp only; omega))) (fun h => absurd (mem_univ _) h), if_pos (by simp only; omega)]
      refine Prod.ext (zero_add (0 : (low k p δ).carrier)).symm ?_
      change (0 : (point k p δ).carrier) =
        idMap k p δ c + -((if p - 2 + 1 = p - 1 then idMap k p δ else 0) c)
      rw [if_pos (by omega)]
      exact (add_neg_cancel _).symm
    · change (0 : (point k p δ).carrier) = 0 + if _ : (i : ℕ) = 0 then 0 else
        -((if (i : ℕ) - 1 + 1 = p - 1 then idMap k p δ else 0) c)
      rw [zero_add]
      split_ifs with h
      · rfl
      · omega
      · exact neg_zero.symm

/-- The connecting map, `y ↦ -∂^(p-2) ⊗ x`. -/
def w : low k p δ ⟶ Mod.suspension (point k p δ) where
  toLinearMap := (0 : (low k p δ).carrier →ₗ[(K k p δ).carrier] (Mod.zero (K k p δ)).carrier).prod
    (-last k p δ)
  map_mem e c hc := Submodule.mem_prod.2
    ⟨zero_mem _, (Submodule.mem_prod.1 ((s k p δ).map_mem e c hc)).2⟩
  map_d c := Prod.ext (Subsingleton.elim (α := (Mod.zero (K k p δ)).carrier) _ _)
    (congrArg Prod.snd ((s k p δ).map_d c) :)

/-- The generator `y`. -/
def y : (low k p δ).carrier :=
  (1 : k)

/-- The connecting map takes `y` to minus the last component. -/
theorem w_apply (i : Fin (p - 1)) :
    ((w k p δ).toLinearMap (y k p δ)).2 i =
      if i.val + 1 = p - 1 then -idMap k p δ (y k p δ) else 0 := by
  change -((if i.val + 1 = p - 1 then idMap k p δ else 0) (y k p δ)) = _
  split_ifs
  · rfl
  · exact neg_zero

/-- Up to homotopy the cycle `s` inverts the coefficient of `y`. -/
theorem isNullHomotopic_q_comp_s :
    IsNullHomotopic (K k p δ).carrier (M := pair k p δ) (N := Mod.cone (ι k p δ)) fun x =>
      (s k p δ).toLinearMap ((q k p δ).toLinearMap x) - inCone k p δ (ι k p δ) x := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 2 :=
    ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  let e₀ : (point k p δ).carrier →ₗ[(K k p δ).carrier] (Mod.cone (ι k p δ)).carrier :=
    (LinearMap.inr (K k p δ).carrier (pair k p δ).carrier
      (Fin (p - 1) → (point k p δ).carrier)).comp
      (LinearMap.single (K k p δ).carrier (fun _ => (point k p δ).carrier) ⟨0, by omega⟩)
  have he : ∀ j, ∀ hj : j < p - 1, ∀ c, ((Mod.cone (ι k p δ)).d ^ j) (e₀ c) =
      ((0 : (pair k p δ).carrier), Pi.single ⟨j, hj⟩ c) := by
    intro j
    induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro hj c
      rw [pow_succ', Module.End.mul_apply, ih (by omega)]
      refine Prod.ext ?_ (funext fun i => ?_)
      · refine (congrArg₂ (· + ·) (map_zero (pair k p δ).d) (sum_eq_zero fun l _ => ?_)).trans
          (add_zero _)
        split_ifs with h
        · rw [show ((0 : (pair k p δ).carrier), Pi.single (M := fun _ : Fin (p - 1) =>
              (point k p δ).carrier) ⟨j, by omega⟩ c).2 l = 0 from
            Pi.single_eq_of_ne (fun h' => by rw [h'] at h; simp only at h; omega) _, map_zero]
        · rfl
      · change (0 : (point k p δ).carrier) + (if _ : (i : ℕ) = 0 then 0 else
          Pi.single (M := fun _ : Fin (p - 1) => (point k p δ).carrier) ⟨j, by omega⟩ c
            ⟨i - 1, by omega⟩) =
          Pi.single (M := fun _ : Fin (p - 1) => (point k p δ).carrier) ⟨j + 1, hj⟩ c i
        rw [zero_add]
        by_cases hi : i.val = j + 1
        · rw [dif_neg (by omega), show i = ⟨j + 1, hj⟩ from Fin.ext hi, Pi.single_eq_same,
            show (⟨j + 1 - 1, by omega⟩ : Fin (p - 1)) = ⟨j, by omega⟩ from Fin.ext (by simp),
            Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (fun h' : i = ⟨j + 1, hj⟩ => hi (by rw [h']))]
          split_ifs with h0
          · rfl
          · exact Pi.single_eq_of_ne (fun h' => by
              have := congrArg Fin.val h'; simp only at this; omega) _
  refine ⟨-(e₀.comp (LinearMap.snd (K k p δ).carrier (low k p δ).carrier (point k p δ).carrier)),
    fun i x hx => neg_mem (Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 fun l _ => ?_⟩),
    fun x => ?_⟩
  · change (Pi.single (M := fun _ : Fin (p - 1) => (point k p δ).carrier) ⟨0, by omega⟩ x.2) l ∈ _
    rcases eq_or_ne l ⟨0, by omega⟩ with rfl | hl
    · simpa using hx.2
    · rw [Pi.single_eq_of_ne hl]
      exact zero_mem _
  have hlast : ∀ c : (point k p δ).carrier, ((Mod.cone (ι k p δ)).d ^ (p - 1)) (e₀ c) =
      ((ι k p δ).toLinearMap c, 0) := fun c => by
    rw [show (Mod.cone (ι k p δ)).d ^ (p - 1) = (Mod.cone (ι k p δ)).d * (Mod.cone (ι k p δ)).d ^ n
      from (congrArg (_ ^ ·) (show p - 1 = n + 1 by omega)).trans (pow_succ' _ _),
      Module.End.mul_apply, he n (by omega)]
    refine Prod.ext ?_ (funext fun i => ?_)
    · change (pair k p δ).d 0 + ∑ l : Fin (p - 1), (if l.val + 1 = p - 1 then (ι k p δ).toLinearMap
        (Pi.single (M := fun _ : Fin (p - 1) => (point k p δ).carrier) ⟨n, by omega⟩ c l) else 0) =
          (ι k p δ).toLinearMap c
      rw [map_zero, zero_add, sum_eq_single ⟨n, by omega⟩ (fun l _ hl => if_neg fun h => hl (Fin.ext
        (by simp only; omega))) (fun h => absurd (mem_univ _) h), if_pos (by simp only; omega),
        Pi.single_eq_same]
    · change (0 : (point k p δ).carrier) + (if _ : (i : ℕ) = 0 then 0 else
        Pi.single (M := fun _ : Fin (p - 1) => (point k p δ).carrier) ⟨n, by omega⟩ c
          ⟨i - 1, by omega⟩) = 0
      rw [zero_add]
      split_ifs with h0
      · rfl
      · exact Pi.single_eq_of_ne
          (fun h' => by have := congrArg Fin.val h'; simp only at this; omega) _
  rw [Finset.sum_eq_add (p - 1) (p - 2) (by omega) (fun i hi hne => ?_)
    (fun h => absurd (mem_range.2 (by omega)) h) (fun h => absurd (mem_range.2 (by omega)) h)]
  · rw [Nat.sub_self, pow_zero, Module.End.one_apply, LinearMap.neg_apply, map_neg,
      show p - 1 - (p - 2) = 1 by omega, pow_one, LinearMap.neg_apply, map_neg,
      LinearMap.comp_apply, LinearMap.comp_apply, hlast, he (p - 2) (by omega)]
    refine Prod.ext ?_ (funext fun i => ?_)
    · refine Prod.ext ?_ ?_
      · change x.1 - x.1 = -0 + -0
        simp
      · change (0 : (point k p δ).carrier) - x.2 = -x.2 + -0
        simp
    · change -((if i.val + 1 = p - 1 then idMap k p δ else 0) x.1) - 0 =
        -0 + -(Pi.single (M := fun _ : Fin (p - 1) => (point k p δ).carrier) ⟨p - 2, by omega⟩
          (idMap k p δ x.1) i)
      rw [Pi.single_apply, sub_zero, neg_zero, zero_add]
      by_cases h : i.val + 1 = p - 1
      · rw [if_pos h, if_pos (Fin.ext (by simp only; omega))]
      · rw [if_neg h, if_neg fun h' => h (by simp only [h']; omega)]
        rfl
  · have := mem_range.1 hi
    rw [← Nat.sub_add_cancel (show 2 ≤ p - 1 - i by omega), pow_add, Module.End.mul_apply,
      pow_two, Module.End.mul_apply,
      show (pair k p δ).d ((pair k p δ).d x) = 0 from rfl, map_zero, map_zero, map_zero]

variable {k p δ}

omit [CharP k p] in
/-- A null-homotopic map from a complex with `∂^a = 0` to one with `∂^b = 0`, `a + b ≤ p`, is
zero. -/
theorem homotopySum_eq_zero {M N : Mod (K k p δ)} {a b : ℕ} (hab : a + b ≤ p)
    (hM : M.d ^ a = 0) (hN : N.d ^ b = 0) (h : M.carrier →ₗ[(K k p δ).carrier] N.carrier)
    (m : M.carrier) : Mod.homotopySum h m = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have := mem_range.1 hi
  rcases le_or_gt a (p - 1 - i) with hle | hlt
  · rw [← Nat.sub_add_cancel hle, pow_add, hM, mul_zero, LinearMap.zero_apply, map_zero, map_zero]
  · rw [← Nat.sub_add_cancel (show b ≤ i by omega), pow_add, hN, mul_zero, LinearMap.zero_apply]

omit [CharP k p] in
/-- Morphisms between such complexes that are homotopic are equal. -/
theorem eq_of_toHomotopy_eq {M N : Mod (K k p δ)} {a b : ℕ} (hab : a + b ≤ p)
    (hM : M.d ^ a = 0) (hN : N.d ^ b = 0) {f g : M ⟶ N}
    (h : (toHomotopy _).map f = (toHomotopy _).map g) : f = g := by
  obtain ⟨H, -, he⟩ := (functor_map_eq_iff _ _).1 h
  exact Mod.hom_ext fun m => sub_eq_zero.1 ((he m).trans (homotopySum_eq_zero hab hM hN H m))

variable (k p δ) (hp : p ≠ 2)

include hp in
omit [CharP k p] in
/-- For odd `p` a self-map of the quotient that fixes the coefficient of `y` up to homotopy is the
identity. -/
theorem eq_id {θ : low k p δ ⟶ low k p δ}
    (h : (toHomotopy _).map (q k p δ ≫ θ) = (toHomotopy _).map (q k p δ)) : θ = 𝟙 _ := by
  have h3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hd : (pair k p δ).d ^ 2 = 0 := by
    rw [pow_two]
    exact LinearMap.ext fun x => rfl
  have := eq_of_toHomotopy_eq (a := 2) (b := 1) h3 hd (pow_one _) h
  exact Mod.hom_ext fun c => congrArg (fun f : pair k p δ ⟶ _ => f.toLinearMap (c, 0)) this

include hp in
/-- For odd `p` the connecting map is not homotopic to its negative. -/
theorem w_ne_neg : (toHomotopy _).map (-w k p δ) ≠ (toHomotopy _).map (w k p δ) := fun h => by
  have h2 := (Fact.out : p.Prime).two_le
  have hs : (Mod.suspension (point k p δ)).d ^ (p - 1) = 0 := by
    have hd : (Mod.suspension (point k p δ)).d =
        Mod.coneStep (0 : point k p δ ⟶ Mod.zero (K k p δ)) := LinearMap.ext fun x =>
      Prod.ext (Subsingleton.elim (α := (Mod.zero (K k p δ)).carrier) _ _)
        (funext fun i => zero_add _)
    refine LinearMap.ext fun x =>
      Prod.ext (Subsingleton.elim (α := (Mod.zero (K k p δ)).carrier) _ _) (funext fun i => ?_)
    rw [hd]
    exact Mod.coneStep_pow_snd _ (p - 1) x i i.isLt
  have h1 := eq_of_toHomotopy_eq (a := 1) (b := p - 1) (by omega) (pow_one _) hs h
  have h' := congrArg (fun f : low k p δ ⟶ Mod.suspension (point k p δ) =>
    (f.toLinearMap (y k p δ)).2 ⟨p - 2, by omega⟩) h1
  change -((w k p δ).toLinearMap (y k p δ)).2 _ = ((w k p δ).toLinearMap (y k p δ)).2 _ at h'
  rw [w_apply, if_pos (by simp only; omega)] at h'
  change -(-(1 : k)) = -(1 : k) at h'
  refine hp ?_
  have : ((2 : ℕ) : k) = 0 := by
    push_cast
    linear_combination h'
  rw [CharP.cast_eq_zero_iff k p] at this
  exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this

include hp in
/-- For odd `p`, a triple of morphisms from the sequence to a standard triangle that commutes up
to homotopy in the first two squares, with an invertible last one, is, in the last one, induced by
the first two on the cone. -/
theorem exists_lift {M N : Mod (K k p δ)} {u : M ⟶ N} (a : point k p δ ⟶ M) (b : pair k p δ ⟶ N)
    (c : low k p δ ⟶ Mod.cone u) (hc : IsIso ((toHomotopy _).map c))
    (h1 : (toHomotopy _).map (ι k p δ ≫ b) = (toHomotopy _).map (a ≫ u))
    (h2 : IsNullHomotopic (K k p δ).carrier (M := pair k p δ) (N := Mod.cone u) fun x =>
      c.toLinearMap ((q k p δ).toLinearMap x) - inCone k p δ u (b.toLinearMap x)) :
    ∃ cm : Mod.cone (ι k p δ) ⟶ Mod.cone u,
      (toHomotopy _).map (s k p δ ≫ cm) = (toHomotopy _).map c ∧
        ∀ z i, (cm.toLinearMap z).2 i = a.toLinearMap (z.2 i) := by
  obtain ⟨H, hH, hHe⟩ := (functor_map_eq_iff _ _).1 h1
  let H' := H.comp (LinearMap.snd (K k p δ).carrier (low k p δ).carrier (point k p δ).carrier)
  have hH' : ∀ i, ∀ x ∈ (pair k p δ).grading i, H' x ∈ N.grading (i - ((p : ℤ) - 1) * δ) :=
    fun i x hx => hH i _ hx.2
  obtain ⟨S, hS⟩ := Mod.exists_linearMap_homotopySum (M := pair k p δ) (N := N) H'
    (Mod.homotopySum_smul (M := pair k p δ) (N := N) H')
  let S' : pair k p δ ⟶ N :=
    ⟨S, fun i x hx => hS x ▸ Mod.homotopySum_mem hH' i hx, fun x => by
      rw [hS, hS]
      exact Mod.homotopySum_d (M := pair k p δ) (N := N) (map_zero H') x⟩
  let b' := b - S'
  have hb' : ∀ m, b'.toLinearMap ((ι k p δ).toLinearMap m) = u.toLinearMap (a.toLinearMap m) :=
    fun m => by
      change b.toLinearMap _ - S ((ι k p δ).toLinearMap m) = _
      rw [hS, Mod.homotopySum_comp_right (ι k p δ).map_d]
      exact sub_eq_of_eq_add (eq_add_of_sub_eq' (hHe m))
  let cm : Mod.cone (ι k p δ) ⟶ Mod.cone u :=
    { toLinearMap := b'.toLinearMap.prodMap (a.toLinearMap.compLeft (Fin (p - 1)))
      map_mem := fun e z hz => Submodule.mem_prod.2 ⟨b'.map_mem e _ (Submodule.mem_prod.1 hz).1,
        Submodule.mem_pi.2 fun i hi =>
          a.map_mem _ _ (Submodule.mem_pi.1 (Submodule.mem_prod.1 hz).2 i hi)⟩
      map_d := fun z => by
        refine Prod.ext ?_ (funext fun i => ?_)
        · change b'.toLinearMap ((pair k p δ).d z.1 + ∑ i : Fin (p - 1),
            if i.val + 1 = p - 1 then (ι k p δ).toLinearMap (z.2 i) else 0) =
              N.d (b'.toLinearMap z.1) + ∑ i : Fin (p - 1),
                if i.val + 1 = p - 1 then u.toLinearMap (a.toLinearMap (z.2 i)) else 0
          rw [map_add, map_sum, b'.map_d]
          simp only [apply_ite b'.toLinearMap, map_zero, hb']
        · change a.toLinearMap ((point k p δ).d (z.2 i) +
              if _ : (i : ℕ) = 0 then 0 else z.2 ⟨i - 1, by omega⟩) =
            M.d (a.toLinearMap (z.2 i)) +
              if _ : (i : ℕ) = 0 then 0 else a.toLinearMap (z.2 ⟨i - 1, by omega⟩)
          rw [map_add, a.map_d]
          split_ifs <;> simp }
  refine ⟨cm, ?_, fun _ _ => rfl⟩
  let inclN : N.carrier →ₗ[(K k p δ).carrier] (Mod.cone u).carrier :=
    LinearMap.inl (K k p δ).carrier N.carrier (Fin (p - 1) → M.carrier)
  have hinclN : ∀ n, inclN (N.d n) = (Mod.cone u).d (inclN n) := fun n => by
    refine Prod.ext ?_ (funext fun i => ?_)
    · change N.d n = N.d n + ∑ l : Fin (p - 1), if l.val + 1 = p - 1 then u.toLinearMap 0 else 0
      refine ((add_zero _).symm.trans (congrArg (N.d n + ·) (sum_eq_zero fun l _ => ?_).symm))
      split_ifs
      · exact map_zero u.toLinearMap
      · rfl
    · change (0 : M.carrier) = M.d 0 + if _ : (i : ℕ) = 0 then 0 else 0
      simp
  have key : (toHomotopy _).map (q k p δ ≫ s k p δ ≫ cm) =
      (toHomotopy _).map (q k p δ ≫ c) := by
    rw [functor_map_eq_iff]
    have e1 := (isNullHomotopic_q_comp_s k p δ).comp_left cm.toLinearMap cm.map_mem cm.map_d
    have e2 : IsNullHomotopic (K k p δ).carrier (M := pair k p δ) (N := Mod.cone u) fun x =>
        inclN (S x) :=
      IsNullHomotopic.comp_left (f := fun x => S x) ⟨H', hH', hS⟩ inclN
        (fun i n hn => Submodule.mem_prod.2 ⟨hn, zero_mem _⟩) hinclN
    refine ((e1.sub e2).sub h2).congr fun x => ?_
    have hx : cm.toLinearMap (inCone k p δ (ι k p δ) x) + inclN (S x) =
        inCone k p δ u (b.toLinearMap x) := by
      refine Prod.ext (sub_add_cancel (b.toLinearMap x) (S x)) (funext fun i => ?_)
      exact (add_zero _).trans (map_zero a.toLinearMap)
    change cm.toLinearMap
      ((s k p δ).toLinearMap ((q k p δ).toLinearMap x) - inCone k p δ (ι k p δ) x) -
      inclN (S x) - (c.toLinearMap ((q k p δ).toLinearMap x) - inCone k p δ u (b.toLinearMap x)) = _
    rw [map_sub, ← hx]
    simp only [Mod.comp_toLinearMap, LinearMap.comp_apply]
    abel
  obtain ⟨θ, hθ⟩ := (toHomotopy _).map_surjective
    ((toHomotopy _).map (s k p δ ≫ cm) ≫ inv ((toHomotopy _).map c))
  have h := eq_id k p δ hp (θ := θ) (by
    rw [Functor.map_comp, hθ, ← Category.assoc, ← Functor.map_comp, key, Functor.map_comp,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  rw [h] at hθ
  exact ((IsIso.comp_inv_eq _).1 (hθ.symm.trans ((toHomotopy _).map_id _))).trans
    (Category.id_comp _)

end FurtherTheory.PDGTriangle.TwoStep
