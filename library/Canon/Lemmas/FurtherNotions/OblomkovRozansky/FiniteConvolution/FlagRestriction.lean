import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.FlagSpace

/-!
# Restriction of factorizations to one copy of `GL n × 𝔫`

The points of `𝒳_(ℓ+1)` with `X = 0` where all copies but one are trivial are a copy of
`GL n × 𝔫`.  Only this copy of `B` preserves them, and a factorization restricts to one that is
equivariant for it: its differentials are those of the given one for the roots of this copy.

## Main definitions

* `FurtherNotions.OblomkovRozansky.flagPoint`: the inclusion of the points.
* `FurtherNotions.OblomkovRozansky.restrictForm`: the restriction of forms.
* `FurtherNotions.OblomkovRozansky.flagObj`: the restriction of a factorization.

## Main results

* `FurtherNotions.OblomkovRozansky.restrictForm_total`: the total operators commute with the
  restriction.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.OblomkovRozansky

/-! ### Restriction of forms -/

section Forms

variable {I J : Type*} [LinearOrder I] [LinearOrder J] {e : I ↪ J} {Y Z : Type*} {φ : Y → Z}
  {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V'']

variable (e φ) in
/-- The restriction of forms along an injection of the generators and a map of the points. -/
def restrictForm : (Finset J → Z → V) →ₗ[ℂ] Finset I → Y → V where
  toFun m T y := m (T.map e) (φ y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [LinearOrder I] [LinearOrder J] in
theorem restrictForm_apply (m : Finset J → Z → V) (T : Finset I) (y : Y) :
    restrictForm e φ m T y = m (T.map e) (φ y) :=
  rfl

theorem restrictForm_mul (he : StrictMono e) (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (σ : V →ₗ[ℂ] V)
    (x : Finset J → Z → V) (y : Finset J → Z → V') :
    restrictForm e φ (Forms.mul B σ x y) =
      Forms.mul B σ (restrictForm e φ x) (restrictForm e φ y) := by
  funext T p
  have hpow : (T.map e).powerset = T.powerset.map ⟨Finset.map e, Finset.map_injective _⟩ := by
    ext A
    simp only [Finset.mem_powerset, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.subset_map_iff]
    exact ⟨fun ⟨B, hB, e⟩ => ⟨B, hB, e.symm⟩, fun ⟨B, hB, e⟩ => ⟨B, hB, e.symm⟩⟩
  simp only [restrictForm_apply, Forms.mul, hpow, Finset.sum_map, Function.Embedding.coeFn_mk,
    ← Finset.map_sdiff, Forms.shuffle_map he, Finset.card_map]

theorem restrictForm_ext (he : StrictMono e) (a : I) (m : Finset J → Z → V) :
    restrictForm e φ (Forms.ext (e a) m) = Forms.ext a (restrictForm e φ m) := by
  rw [Forms.ext, restrictForm_mul he]
  congr 1
  funext T p
  by_cases h : T = {a}
  · subst h
    simp [restrictForm_apply, Forms.single_apply_self]
  · rw [restrictForm_apply, Forms.single_apply_ne, Forms.single_apply_ne h]
    · rfl
    · rw [← Finset.map_singleton]
      exact fun h' => h (Finset.map_injective e h')

theorem restrictForm_ext_of_notMem (he : StrictMono e) {b : J} (hb : b ∉ Set.range e)
    (m : Finset J → Z → V) : restrictForm e φ (Forms.ext b m) = 0 := by
  rw [Forms.ext, restrictForm_mul he, show restrictForm e φ (Forms.single {b} fun _ => (1 : ℂ)) = 0
    from ?_, Forms.zero_mul]
  funext T p
  rw [restrictForm_apply, Forms.single_apply_ne]
  · rfl
  · intro h
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 (h ▸ Finset.mem_singleton_self b)
    exact hb ⟨a, ha⟩

theorem restrictForm_int (he : StrictMono e) (a : I) (m : Finset J → Z → V) :
    restrictForm e φ (Forms.int (e a) m) = Forms.int a (restrictForm e φ m) := by
  funext T p
  simp only [restrictForm_apply, Forms.int, Finset.mem_map', Finset.map_insert,
    ← Finset.map_singleton, Forms.shuffle_map he]

end Forms

/-! ### The copy of `GL n × 𝔫` -/

variable {ℓ : ℕ} (n : ℕ) (k : Fin (ℓ + 1))

/-- The copy `k` of `B` with `T_sc`, inside `G × B^(ℓ+1) × T_sc`. -/
def flagHom : EquivGroup Unit n 1 →* EquivGroup (GL (Fin n) ℂ) n (ℓ + 1) where
  toFun h := (1, Pi.mulSingle k (h.2.1 0), h.2.2)
  map_one' := Prod.ext rfl (Prod.ext (Pi.mulSingle_one k) rfl)
  map_mul' _ _ := Prod.ext (one_mul 1).symm (Prod.ext (Pi.mulSingle_mul k _ _) rfl)

/-- The same for the tori. -/
def flagStrong : StrongGroup Unit n 1 →* StrongGroup (GL (Fin n) ℂ) n (ℓ + 1) where
  toFun s := (1, Pi.mulSingle k (s.2.1 0), s.2.2)
  map_one' := Prod.ext rfl (Prod.ext (Pi.mulSingle_one k) rfl)
  map_mul' _ _ := Prod.ext (one_mul 1).symm (Prod.ext (Pi.mulSingle_mul k _ _) rfl)

theorem flagHom_strongIncl (s : StrongGroup Unit n 1) :
    flagHom n k (strongIncl Unit n 1 s) = strongIncl _ n (ℓ + 1) (flagStrong n k s) :=
  Prod.ext rfl (Prod.ext (funext fun j => (Pi.apply_mulSingle (fun _ => borelDiag)
    (fun _ => map_one borelDiag) k (s.2.1 0) j).symm) rfl)

theorem flagHom_rootSubgroup (a : Root n 1) (t : ℂ) :
    flagHom n k (rootSubgroup a t) = rootSubgroup (Root.inner k a) t := by
  have h : ((rootSubgroup a t : EquivGroup Unit n 1).2.1 0) =
      borelTransvection a.row a.col a.row_lt_col t := by
    simp [rootSubgroup, Subsingleton.elim a.copy 0]
  exact Prod.ext rfl (Prod.ext (congrArg (Pi.mulSingle (M := fun _ => borelSubgroup n) k) h) rfl)

theorem monomialWeight_flagStrong (T : Finset (Root n 1)) (s : StrongGroup Unit n 1) :
    monomialWeight _ (T.map (Root.inner k)) (flagStrong n k s) = monomialWeight Unit T s := by
  simp only [monomialWeight, MonoidHom.finsetProd_apply, Finset.prod_map]
  refine Finset.prod_congr rfl fun a _ => ?_
  show Pi.mulSingle (M := fun _ => Fin n → ℂˣ) k (s.2.1 0) k a.col *
    (Pi.mulSingle (M := fun _ => Fin n → ℂˣ) k (s.2.1 0) k a.row)⁻¹ * _ =
      s.2.1 a.copy a.col * (s.2.1 a.copy a.row)⁻¹ * _
  rw [Pi.mulSingle_eq_same, Subsingleton.elim a.copy 0]
  rfl

theorem comp_flagHom_mem {f : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1) → ℂ}
    (hf : f ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n (ℓ + 1)) :
    (fun h => f (flagHom n k h)) ∈ equivGroupRing unitFunctions n 1 := by
  have hc : ∀ c : ℂ, (fun _ => c) ∈ equivGroupRing unitFunctions n 1 := fun c =>
    Subalgebra.algebraMap_mem _ c
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨b, -, rfl⟩ | ⟨⟨j, p⟩, rfl⟩) | ⟨⟨j, p⟩, rfl⟩) | hx
    · exact hc (b 1)
    · obtain rfl | h := eq_or_ne j k
      · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, p), by simp [flagHom]⟩)))
      · simpa [flagHom, Pi.mulSingle_eq_of_ne h] using hc ((1 : Matrix (Fin n) (Fin n) ℂ) p.1 p.2)
    · obtain rfl | h := eq_or_ne j k
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, p), by simp [flagHom]⟩))
      · simpa [flagHom, Pi.mulSingle_eq_of_ne h] using hc 1
    · rcases hx with rfl | rfl | rfl | rfl <;>
        exact Algebra.subset_adjoin (Or.inr (by simp [flagHom]))
  | algebraMap c => exact hc c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The point with vanishing matrices and trivial group elements. -/
def origin (n ℓ : ℕ) : (configurationSpace n ℓ).Point :=
  (⟨0, 1, 0, fun _ _ _ _ => rfl⟩ : ConfigPoint n ℓ)

variable {n} in
/-- The points of the copy `k` over a point. -/
def flagPoint (x : (configurationSpace n ℓ).Point) (y : (flagSpace n).Point) :
    (configurationSpace n (ℓ + 1)).Point :=
  (splitCopy k).symm (x, y)

theorem flagHom_smul_flagPoint (h : EquivGroup Unit n 1) (x : (configurationSpace n ℓ).Point)
    (y : (flagSpace n).Point) : flagHom n k h • flagPoint k x y =
      flagPoint k (((1, 1, h.2.2) : EquivGroup (GL (Fin n) ℂ) n ℓ) • x) (h • y) := by
  refine ((forgetCopy n ℓ k).equiv_symm_smul (flagHom n k h) x y).trans
    (congrArg (splitCopy k).symm (Prod.ext ?_ ?_))
  · exact congrArg (· • x) (Prod.ext rfl (Prod.ext (funext fun j =>
      Pi.mulSingle_eq_of_ne (M := fun _ => borelSubgroup n) (Fin.succAbove_ne k j) _) rfl))
  · refine congrArg (fun g : EquivGroup (GL (Fin n) ℂ) n 1 => SMul.smul (α := flagFibre n) g y)
      (Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl))
    rw [Subsingleton.elim j 0]
    exact Pi.mulSingle_eq_same (M := fun _ => borelSubgroup n) k (h.2.1 0)

theorem flagPoint_smul (h : EquivGroup Unit n 1) (y : (flagSpace n).Point) :
    flagPoint k (origin n ℓ) (h • y) = flagHom n k h • flagPoint k (origin n ℓ) y := by
  rw [flagHom_smul_flagPoint]
  congr 1
  refine (ConfigPoint.ext ?_ (funext fun j => ?_) (funext fun j => ?_)).symm
  · exact (smul_X ..).trans (by simp [origin])
  · exact (smul_g ..).trans (by simp [origin])
  · exact (smul_Y ..).trans (by simp [origin])

theorem rootSubgroup_smul_flagPoint (a : Root n 1) (t : ℂ) (x : (configurationSpace n ℓ).Point)
    (y : (flagSpace n).Point) :
    rootSubgroup (G := GL (Fin n) ℂ) (Root.inner k a) t • flagPoint k x y =
      flagPoint k x (rootSubgroup (G := Unit) a t • y) := by
  rw [← flagHom_rootSubgroup, flagHom_smul_flagPoint]
  exact congrArg (flagPoint k · _) (one_smul _ x)

theorem comp_flagPoint_mem (x : (configurationSpace n ℓ).Point)
    {a : (configurationSpace n (ℓ + 1)).Point → ℂ} (ha : a ∈ (configurationSpace n (ℓ + 1)).ring) :
    (fun y => a (flagPoint k x y)) ∈ (flagSpace n).ring :=
  section_mem_of_mem_prodRing (splitCopy_symm_mem k ha) x

/-! ### The total operators -/

variable {n k} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W}
  {x : (configurationSpace n ℓ).Point}

theorem strictMono_inner : StrictMono (Root.inner (n := n) k) := Root.mapCopy_strictMono _

variable (k x) in
/-- The restriction of forms on `𝒳_(ℓ+1)` to the copy `k` over a point. -/
abbrev restrictFlagForm (W : Type*) [AddCommGroup W] [Module ℂ W] :
    (Finset (Root n (ℓ + 1)) → (configurationSpace n (ℓ + 1)).Point → W) →ₗ[ℂ]
      Finset (Root n 1) → (flagSpace n).Point → W :=
  restrictForm (Root.inner k) (flagPoint k x)

theorem restrictForm_mem {m : Finset (Root n (ℓ + 1)) → (configurationSpace n (ℓ + 1)).Point → W}
    (hm : m ∈ (configurationSpace n (ℓ + 1)).cochains W) :
    restrictFlagForm k x W m ∈ (flagSpace n).cochains W := fun _ =>
  comp_mem_regularMaps (flagPoint k x) (fun _ ha => comp_flagPoint_mem n k x ha) (hm _)

theorem restrictForm_lieForm (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) (a : Root n 1)
    {m : Finset (Root n (ℓ + 1)) → (configurationSpace n (ℓ + 1)).Point → W}
    (hm : m ∈ (configurationSpace n (ℓ + 1)).cochains W) :
    restrictFlagForm k x W ((configurationSpace n (ℓ + 1)).lieForm ρ (Root.inner k a) m) =
      (flagSpace n).lieForm (ρ.comp (flagHom n k)) a (restrictFlagForm k x W m) := by
  funext T
  let L : ((configurationSpace n (ℓ + 1)).Point → W) →ₗ[ℂ] (flagSpace n).Point → W :=
    LinearMap.funLeft ℂ W (flagPoint k x)
  refine (curveDeriv_linearMap L (curve_mem hρ (Root.inner k a)
    (hm (T.map (Root.inner k))))).symm.trans
      (congrArg curveDeriv (funext fun t => funext fun y => ?_))
  show ρ (rootSubgroup (Root.inner k a) t) (m _ ((rootSubgroup (Root.inner k a) t)⁻¹ • _)) =
    ρ (flagHom n k (rootSubgroup a t)) (m _ (flagPoint k x ((rootSubgroup a t)⁻¹ • y)))
  rw [flagHom_rootSubgroup, rootSubgroup_inv, rootSubgroup_inv, rootSubgroup_smul_flagPoint]

/-- The Chevalley–Eilenberg differentials of the copies commute with the restriction. -/
theorem restrictForm_ceOn (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ)
    {K : Finset (Fin (ℓ + 1))} (hk : k ∈ K)
    {m : Finset (Root n (ℓ + 1)) → (configurationSpace n (ℓ + 1)).Point → W}
    (hm : m ∈ (configurationSpace n (ℓ + 1)).cochains W) :
    restrictFlagForm k x W ((configurationSpace n (ℓ + 1)).ceOn ρ K m) =
      (flagSpace n).ce (ρ.comp (flagHom n k)) (restrictFlagForm k x W m) := by
  have he := strictMono_inner (n := n) (k := k)
  simp only [ce, ceOn, Finset.mem_univ, Finset.filter_true, map_sum]
  rw [← Finset.sum_subset (s₁ := Finset.univ.map (Root.inner k)) (fun b hb => ?_) fun b _ hb => ?_,
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sub, restrictForm_ext he, restrictForm_lieForm hρ a hm, bracketForm, map_sum]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
    refine (restrictForm_ext he (Root.mk a.copy a.row j j.2.1) _).trans (congrArg _ ?_)
    refine (restrictForm_ext he (Root.mk a.copy j a.col j.2.2) _).trans (congrArg _ ?_)
    exact restrictForm_int he a m
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
  · have h : ∀ b' : Root n (ℓ + 1), b'.copy = b.copy → b' ∉ Set.range (Root.inner k) := by
      rintro _ h ⟨a, rfl⟩
      obtain ⟨a', ha'⟩ | ⟨a', ha'⟩ := Root.exists_outer_or_inner k b
      · rw [← ha'] at h
        exact Fin.succAbove_ne k a'.copy h.symm
      · exact hb (ha' ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a'))
    rw [map_sub, restrictForm_ext_of_notMem he (h b rfl), bracketForm, map_sum, zero_sub,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact restrictForm_ext_of_notMem he (h (Root.mk b.copy b.row j j.2.1) rfl) _

theorem restrictForm_act (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W')
    (f : (configurationSpace n (ℓ + 1)).Field W W')
    (m : Finset (Root n (ℓ + 1)) → (configurationSpace n (ℓ + 1)).Point → W) :
    restrictFlagForm k x W' ((configurationSpace n (ℓ + 1)).act σ σ' f m) =
      (flagSpace n).act σ σ' (restrictFlagForm k x (W →ₗ[ℂ] W') f) (restrictFlagForm k x W m) :=
  restrictForm_mul strictMono_inner _ _ _ _

variable (k x) in
/-- Each form is a restriction. -/
theorem exists_restrictForm_eq {m : Finset (Root n 1) → (flagSpace n).Point → W}
    (hm : m ∈ (flagSpace n).cochains W) :
    ∃ m' ∈ (configurationSpace n (ℓ + 1)).cochains W, restrictFlagForm k x W m' = m := by
  let π : (configurationSpace n (ℓ + 1)).Point → (flagSpace n).Point := fun z =>
    ((forgetCopy n ℓ k).equiv z).2
  refine ⟨Forms.comap (Root.inner k) π m, Submodule.sum_mem _ fun U _ => single_mem_cochains _ ?_,
    funext fun T => funext fun y => ?_⟩
  · exact comp_mem_regularMaps π (fun a ha =>
      (forgetCopy n ℓ k).mem_ring_of_mem_prodRing (snd_mem_prodRing ha)) (hm U)
  · rw [restrictForm_apply, Forms.comap_apply_map]
    exact congrArg (m T) (congrArg Prod.snd ((forgetCopy n ℓ k).equiv.apply_symm_apply _))

variable {F : (configurationSpace n (ℓ + 1)).Point → ℂ}
  (X : MixedFactorization (configurationSpace n (ℓ + 1)) F)

/-- The total operators commute with the restriction. -/
theorem restrictForm_total {m : Finset (Root n (ℓ + 1)) → (configurationSpace n (ℓ + 1)).Point →
      X.carrier} (hm : m ∈ (configurationSpace n (ℓ + 1)).cochains X.carrier) :
    restrictFlagForm k x X.carrier (X.total m) = (flagSpace n).totalOp (X.rep.comp (flagHom n k))
      X.sign (restrictFlagForm k x (X.carrier →ₗ[ℂ] X.carrier) X.diff)
        (restrictFlagForm k x X.carrier m) := by
  rw [EquivariantFactorization.total, totalOp, totalOp, map_add, ce,
    restrictForm_ceOn X.rational (Finset.mem_univ k) hm, restrictForm_act]

/-- The restriction of a factorization to the copy `k` over the origin. -/
def flagObj (k : Fin (ℓ + 1)) (hF : ∀ y, F (flagPoint k (origin n ℓ) y) = 0) :
    MixedFactorization (flagSpace n) fun _ => 0 where
  carrier := X.carrier
  rep := X.rep.comp (flagHom n k)
  rational w := comp_mem_regularMaps (flagHom n k) (fun _ ha => comp_flagHom_mem n k ha)
    (X.rational w)
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep _ := X.sign_rep _
  diff := restrictFlagForm k (origin n ℓ) (X.carrier →ₗ[ℂ] X.carrier) X.diff
  homogeneous :=
    { regular := fun T w => comp_mem_regularMaps (flagPoint k (origin n ℓ))
        (fun _ ha => comp_flagPoint_mem n k _ ha) (X.homogeneous.regular _ w)
      parity := fun T z w => by
        have h := X.homogeneous.parity (T.map (Root.inner k)) (flagPoint k (origin n ℓ) z) w
        rwa [Finset.card_map] at h
      equivariant := fun s T z w => by
        have h := X.homogeneous.equivariant (flagStrong n k s) (T.map (Root.inner k))
          (flagPoint k (origin n ℓ) z) w
        rw [monomialWeight_flagStrong, ← flagHom_strongIncl, ← flagPoint_smul] at h
        exact h }
  filtered := by
    obtain ⟨N, Φ, h0, hN, hanti, hrep, hsign, hdiff⟩ := X.filtered
    exact ⟨N, Φ, h0, hN, hanti, fun k h w hw => hrep k _ w hw, hsign,
      fun T hT z k w hw => hdiff _ (by simpa using hT) _ k w hw⟩
  total_total m hm := by
    obtain ⟨m', hm', rfl⟩ := exists_restrictForm_eq k (origin n ℓ) hm
    rw [← restrictForm_total X hm', ← restrictForm_total X (X.total_mem_cochains hm')]
    refine (congrArg _ (X.total_total m' hm')).trans (funext fun T => funext fun y => ?_)
    show F (flagPoint k (origin n ℓ) y) • m' _ _ = (0 : ℂ) • m' _ _
    rw [hF]

end FurtherNotions.OblomkovRozansky
